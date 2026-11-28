"use strict";
// ============================================================================
// Движок русских шашек v4 (Web Worker)
// Bitboard-32 + Инкрементальный PST + POPCNT16 LUT + Eval Cache (128K) +
// 2-слотовая Zobrist TT (2M записей) + PVS + Aspiration + ProbCut + Improving +
// Безопасные RFP/Razoring/LMP/LMR + Продление жертв и прорывов +
// Гроссмейстерская позиционная модель (Хацкевич/Соков/Кукуев) +
// Дебютная книга (Литвинович/Негра) + Калиброванный Multi-PV по рейтингу
// ============================================================================

const FILES = "abcdefgh";
const DIRS = [[-1, -1], [-1, 1], [1, -1], [1, 1]];
const INF = 100000;
const WIN_SCORE = 50000;
const WIN_THRESH = 45000;
const EXACT = 1, LOWER = 2, UPPER = 3;

// Битовые коды фигур на 32-клеточной доске (только тёмные клетки)
const EMPTY = 0, WM = 1, WK = 2, BM = 4, BK = 8;
const OWN_MASK = [3, 12];
const ENEMY_MASK = [12, 3];
const PIECE_Z = new Int8Array([-1, 0, 1, -1, 2, -1, -1, -1, 3]);

// Быстрый 16-битный LUT для popcount (в 4 раза быстрее арифметики в JS!)
const POPCNT16 = new Uint8Array(65536);
for (let i = 1; i < 65536; i++) {
  POPCNT16[i] = POPCNT16[i >>> 1] + (i & 1);
}
function popcnt32(x) {
  return POPCNT16[x & 0xFFFF] + POPCNT16[x >>> 16];
}

// Предвычисленная геометрия 32 тёмных клеток: sq32 = (r << 2) | (c >> 1)
const SQ32_R = new Int8Array(32);
const SQ32_C = new Int8Array(32);
const SQ32_STR = new Array(32);
const SQ64_TO_32 = new Int8Array(64).fill(-1);
const NEIGH = new Int8Array(128).fill(-1);
const JUMP = new Int8Array(128).fill(-1);
const IS_MAIN_DIAG = new Uint8Array(32);
const IS_DVOINIK = new Uint8Array(32);
const IS_TROINIK = new Uint8Array(32);
const IS_DOUBLE_CORNER = new Uint8Array(32);
const DIST_TABLE = new Uint8Array(32 * 32);
const PROMO_CONE_W = new Int32Array(32);
const PROMO_CONE_B = new Int32Array(32);
const RAY_LEN = new Uint8Array(128);
const RAY_SQS = new Int8Array(128 * 8).fill(-1);

for (let sq = 0; sq < 32; sq++) {
  const r = sq >> 2;
  const c = ((sq & 3) << 1) | (r & 1);
  SQ32_R[sq] = r;
  SQ32_C[sq] = c;
  SQ32_STR[sq] = FILES[c] + (r + 1);
  SQ64_TO_32[(r << 3) | c] = sq;
  if (r === c) IS_MAIN_DIAG[sq] = 1;
  if (Math.abs(r - c) === 2) IS_DVOINIK[sq] = 1;
  if (r + c === 6 || r + c === 8) IS_TROINIK[sq] = 1;
  // Двойной угол (a7/b8 или g1/h2 — опасная зона ловли дамки)
  if (sq === 24 || sq === 28 || sq === 3 || sq === 7) IS_DOUBLE_CORNER[sq] = 1;
}

for (let sq = 0; sq < 32; sq++) {
  const r = SQ32_R[sq], c = SQ32_C[sq];
  for (let d = 0; d < 4; d++) {
    const nr = r + DIRS[d][0], nc = c + DIRS[d][1];
    if (nr >= 0 && nr < 8 && nc >= 0 && nc < 8) {
      NEIGH[(sq << 2) | d] = SQ64_TO_32[(nr << 3) | nc];
      const lr = nr + DIRS[d][0], lc = nc + DIRS[d][1];
      if (lr >= 0 && lr < 8 && lc >= 0 && lc < 8) {
        JUMP[(sq << 2) | d] = SQ64_TO_32[(lr << 3) | lc];
      }
    }
    // Предвычисление лучей для дамок
    let rr = nr, cc = nc, k = 0;
    const rBase = ((sq << 2) | d) << 3;
    while (rr >= 0 && rr < 8 && cc >= 0 && cc < 8) {
      RAY_SQS[rBase + k] = SQ64_TO_32[(rr << 3) | cc];
      k++;
      rr += DIRS[d][0];
      cc += DIRS[d][1];
    }
    RAY_LEN[(sq << 2) | d] = k;
  }
  let coneW = 0, coneB = 0;
  for (let sq2 = 0; sq2 < 32; sq2++) {
    const r2 = SQ32_R[sq2], c2 = SQ32_C[sq2];
    DIST_TABLE[(sq << 5) | sq2] = Math.max(Math.abs(r - r2), Math.abs(c - c2));
    // Конус перехвата проходной шашки (правило квадрата)
    if (r2 > r && Math.abs(c2 - c) <= (r2 - r) + 1) coneW |= (1 << sq2);
    if (r2 < r && Math.abs(c2 - c) <= (r - r2) + 1) coneB |= (1 << sq2);
  }
  PROMO_CONE_W[sq] = coneW;
  PROMO_CONE_B[sq] = coneB;
}

// 32-битные сдвиги битборда по 4 диагональным направлениям
function shNE(bb) { return (((bb & 0x0F0F0F0F) << 4) | ((bb & 0x00707070) << 5)); }
function shNW(bb) { return (((bb & 0x0E0E0E0E) << 3) | ((bb & 0x00F0F0F0) << 4)); }
function shSE(bb) { return (((bb & 0x0F0F0F00) >>> 4) | ((bb & 0x70707070) >>> 3)); }
function shSW(bb) { return (((bb & 0x0E0E0E00) >>> 5) | ((bb & 0xF0F0F0F0) >>> 4)); }

// Битборд-маски стратегических зон
const BB_LEFT_FLANK  = 0x33333333; // a..d
const BB_RIGHT_FLANK = 0xCCCCCCCC | 0; // e..h
const BB_CENTER_CORE = (1 << 13) | (1 << 14) | (1 << 17) | (1 << 18); // d4, f4, c5, e5
const BB_CENTER_RING = (1 << 9) | (1 << 10) | (1 << 12) | (1 << 19) | (1 << 21) | (1 << 22); // c3, e3, b4, g5, d6, f6
const BB_EDGE_PASSIVE = (1 << 8) | (1 << 15) | (1 << 16) | (1 << 23); // a3, h4, a5, h6
const BB_MAIN_DIAG = (1 << 0) | (1 << 4) | (1 << 9) | (1 << 13) | (1 << 18) | (1 << 22) | (1 << 27) | (1 << 31);
const BB_DVOINIK = (1 << 1) | (1 << 5) | (1 << 10) | (1 << 14) | (1 << 19) | (1 << 23) |
                   (1 << 8) | (1 << 12) | (1 << 17) | (1 << 21) | (1 << 26) | (1 << 30);
const BB_TROINIK = (1 << 3) | (1 << 6) | (1 << 10) | (1 << 13) | (1 << 17) | (1 << 20) | (1 << 24) |
                   (1 << 7) | (1 << 11) | (1 << 14) | (1 << 18) | (1 << 21) | (1 << 25) | (1 << 28);
const BB_RANK_0 = 0x0000000F;
const BB_RANK_1 = 0x000000F0;
const BB_RANK_6 = 0x0F000000;
const BB_RANK_7 = 0xF0000000 | 0;
const BB_W_FWD_Z = 0x00FFF000; // ряды 3,4,5 (b4..h6)
const BB_B_FWD_Z = 0x000FFF00; // ряды 2,3,4 (a3..g5)

// Zobrist 64-bit (пара Int32 без боксинга)
let zSeed = 0x13579BDF;
function rand32() {
  zSeed ^= zSeed << 13;
  zSeed ^= zSeed >>> 17;
  zSeed ^= zSeed << 5;
  return zSeed | 0;
}
const Z_HI = new Int32Array(128);
const Z_LO = new Int32Array(128);
for (let i = 0; i < 128; i++) { Z_HI[i] = rand32(); Z_LO[i] = rand32(); }
const Z_TURN_HI = rand32();
const Z_TURN_LO = rand32();

// 2-слотовая транспозиционная таблица: 2^20 бакетов × 2 слота = 2 097 152 записей!
const TT_BUCKETS = 1 << 20;
const TT_MASK = TT_BUCKETS - 1;
const TT_SLOTS = TT_BUCKETS << 1;
const ttKeyHi = new Int32Array(TT_SLOTS);
const ttKeyLo = new Int32Array(TT_SLOTS);
const ttDepth = new Int8Array(TT_SLOTS).fill(-1);
const ttFlag = new Uint8Array(TT_SLOTS);
const ttAge = new Uint8Array(TT_SLOTS);
const ttScore = new Int32Array(TT_SLOTS);
const ttBestFT = new Uint16Array(TT_SLOTS);
const ttBestCap = new Int32Array(TT_SLOTS);
let searchAge = 1;

// Таблица кэширования статической оценки (131 072 записей) — мощное ускорение на транспозициях!
const EVAL_TT_SIZE = 1 << 17;
const EVAL_TT_MASK = EVAL_TT_SIZE - 1;
const evalKeyHi = new Int32Array(EVAL_TT_SIZE);
const evalKeyLo = new Int32Array(EVAL_TT_SIZE);
const evalVal = new Int16Array(EVAL_TT_SIZE);
const evalStyleTag = new Uint8Array(EVAL_TT_SIZE); // 1=std, 2=belosheev, 3+=noise

function clearTT() {
  ttKeyHi.fill(0); ttKeyLo.fill(0); ttDepth.fill(-1); ttFlag.fill(0); ttAge.fill(0);
  ttBestFT.fill(0); ttBestCap.fill(0);
  evalStyleTag.fill(0);
  searchAge = 1;
}

// ============================================================================
// ГРОССМЕЙСТЕРСКИЕ ПОЗИЦИОННЫЕ ТАБЛИЦЫ (PST) ДЛЯ РУССКИХ ШАШЕК
// Индексы 0..31 для белых (чёрные = 31 - sq):
// r0: 0=a1, 1=c1(золотая!), 2=e1(опора тыла), 3=g1
// r1: 4=b2, 5=d2, 6=f2, 7=h2(спящая!)
// r2: 8=a3, 9=c3, 10=e3, 11=g3
// r3: 12=b4, 13=d4, 14=f4, 15=h4
// r4: 16=a5, 17=c5, 18=e5, 19=g5
// r5: 20=b6, 21=d6, 22=f6, 23=h6
// r6: 24=a7, 25=c7, 26=e7, 27=g7
// r7: 28=b8, 29=d8, 30=f8, 31=h8
// ============================================================================
const PST_MAN_MG = new Int16Array([
  15, 29, 25, 11,
   9, 17, 15, -9,
 -12, 20, 22,  9,
  12, 26, 23,-14,
 -11, 25, 23, 11,
  20, 29, 28, 12,
  56, 68, 68, 58,
   0,  0,  0,  0
]);
const PST_MAN_EG = new Int16Array([
 -14,-10,-10,-14,
  -5,  4,  4, -7,
   4, 16, 16,  6,
  18, 29, 29, 15,
  38, 50, 50, 36,
  72, 84, 84, 68,
 122,134,134,124,
   0,  0,  0,  0
]);
const PST_KING_MG = new Int16Array([
  12,  8,  0,  2,
  24, 12, 16,-16,
  10, 34, 16, 12,
  14, 36, 24,  6,
   6, 24, 36, 14,
  12, 16, 34, 10,
 -16, 16, 12, 24,
   2,  0,  8, 12
]);
const PST_KING_EG = new Int16Array([
  18, 12,  2,  4,
  32, 16, 20,-22,
  14, 46, 24, 14,
  18, 48, 32,  8,
   8, 32, 48, 18,
  14, 24, 46, 14,
 -22, 20, 16, 32,
   4,  2, 12, 18
]);

// Инкрементальные таблицы вклада (piece << 5) | sq -> [MG, EG] со знаком (+белые, -чёрные)
const INC_MG = new Int16Array(9 * 32);
const INC_EG = new Int16Array(9 * 32);
for (let sq = 0; sq < 32; sq++) {
  const msq = 31 - sq;
  INC_MG[(WM << 5) | sq] = 100 + PST_MAN_MG[sq];
  INC_EG[(WM << 5) | sq] = 115 + PST_MAN_EG[sq];
  INC_MG[(WK << 5) | sq] = 350 + PST_KING_MG[sq];
  INC_EG[(WK << 5) | sq] = 400 + PST_KING_EG[sq];
  INC_MG[(BM << 5) | sq] = -(100 + PST_MAN_MG[msq]);
  INC_EG[(BM << 5) | sq] = -(115 + PST_MAN_EG[msq]);
  INC_MG[(BK << 5) | sq] = -(350 + PST_KING_MG[msq]);
  INC_EG[(BK << 5) | sq] = -(400 + PST_KING_EG[msq]);
}

// Преаллоцированный стек ходов (нулевые аллокации в поиске)
const MAX_PLY = 72;
const MAX_MOVES = 128;
const MV_STRIDE = MAX_MOVES;
const mvFrom = new Uint8Array(MAX_PLY * MV_STRIDE);
const mvTo = new Uint8Array(MAX_PLY * MV_STRIDE);
const mvCapMask = new Int32Array(MAX_PLY * MV_STRIDE);
const mvPromo = new Uint8Array(MAX_PLY * MV_STRIDE);
const mvCapCnt = new Uint8Array(MAX_PLY * MV_STRIDE);
const mvCapVal = new Uint16Array(MAX_PLY * MV_STRIDE);
const mvScore = new Int32Array(MAX_PLY * MV_STRIDE);

// Стек отмены хода (unmake) + инкрементальный PST
const undoFrom = new Uint8Array(MAX_PLY);
const undoTo = new Uint8Array(MAX_PLY);
const undoPiece = new Uint8Array(MAX_PLY);
const undoCapCnt = new Uint8Array(MAX_PLY);
const undoCapSq = new Uint8Array(MAX_PLY * 16);
const undoCapPc = new Uint8Array(MAX_PLY * 16);
const undoZHi = new Int32Array(MAX_PLY);
const undoZLo = new Int32Array(MAX_PLY);
const undoWM = new Int32Array(MAX_PLY);
const undoWK = new Int32Array(MAX_PLY);
const undoBM = new Int32Array(MAX_PLY);
const undoBK = new Int32Array(MAX_PLY);
const undoPstMg = new Int32Array(MAX_PLY);
const undoPstEg = new Int32Array(MAX_PLY);

// Стек хешей для детекции повторений и стек статической оценки (improving)
const pathHi = new Int32Array(512);
const pathLo = new Int32Array(512);
const evalStack = new Int32Array(MAX_PLY);
let gameHistLen = 0;

// Эвристики сортировки ходов и предвычисленная таблица LMR (настроена под шашки!)
const killer1 = new Uint16Array(MAX_PLY);
const killer2 = new Uint16Array(MAX_PLY);
const historyTbl = new Int32Array(2 * 1024);
const counterMove = new Uint16Array(2 * 1024);
const quietTried = new Uint16Array(MAX_PLY * 64);

const LMR_TABLE = new Uint8Array(64 * 64);
for (let d = 1; d < 64; d++) {
  for (let m = 1; m < 64; m++) {
    let r = Math.floor(0.55 + (Math.log(d) * Math.log(m)) / 2.45);
    if (r < 1) r = 1;
    if (r > 3) r = 3;
    LMR_TABLE[(d << 6) | m] = r;
  }
}

// Состояние рабочей доски: массив + 4 битборда + инкрементальные PST/материал синхронно
const B = new Uint8Array(32);
let bbWM = 0, bbWK = 0, bbBM = 0, bbBK = 0;
let curZHi = 0, curZLo = 0;
let curMatPstMg = 0, curMatPstEg = 0;
let nodes = 0, ttHits = 0, stopTime = 0, aborted = false;
let curStyle = "standard"; // 'proga' | 'mikhalchenko' | 'belosheev' | 'solid' | 'standard'
let curContempt = 0;
let curEvalNoiseCp = 0;
let curEvalTag = 1;
let curNoiseSeed = 0;

function loadBoard64(b64, turnStr) {
  B.fill(0);
  bbWM = 0; bbWK = 0; bbBM = 0; bbBK = 0;
  curMatPstMg = 0; curMatPstEg = 0;
  for (let sq = 0; sq < 32; sq++) {
    const p = b64[(SQ32_R[sq] << 3) | SQ32_C[sq]];
    const bit = 1 << sq;
    let code = EMPTY;
    if (p === "w") { code = WM; bbWM |= bit; }
    else if (p === "W") { code = WK; bbWK |= bit; }
    else if (p === "b") { code = BM; bbBM |= bit; }
    else if (p === "B") { code = BK; bbBK |= bit; }
    if (code !== EMPTY) {
      B[sq] = code;
      curMatPstMg += INC_MG[(code << 5) | sq];
      curMatPstEg += INC_EG[(code << 5) | sq];
    }
  }
  const turn = turnStr === "b" ? 1 : 0;
  computeHashIntoCur(turn);
  return turn;
}

function computeHashOf(boardArr, turn) {
  let hi = turn ? Z_TURN_HI : 0;
  let lo = turn ? Z_TURN_LO : 0;
  for (let sq = 0; sq < 32; sq++) {
    const p = boardArr[sq];
    if (p) {
      const k = (sq << 2) | PIECE_Z[p];
      hi ^= Z_HI[k]; lo ^= Z_LO[k];
    }
  }
  return [hi | 0, lo | 0];
}

function computeHashIntoCur(turn) {
  let hi = turn ? Z_TURN_HI : 0;
  let lo = turn ? Z_TURN_LO : 0;
  for (let sq = 0; sq < 32; sq++) {
    const p = B[sq];
    if (p) {
      const k = (sq << 2) | PIECE_Z[p];
      hi ^= Z_HI[k]; lo ^= Z_LO[k];
    }
  }
  curZHi = hi | 0;
  curZLo = lo | 0;
}

// ============================================================================
// БИТБОРД-УСКОРЕННАЯ ПРОВЕРКА ВЗЯТИЙ, УГРОЗ ПРОРЫВА И ГЕНЕРАТОР ХОДОВ
// ============================================================================
function getManCapturers(turn) {
  const emp = ~(bbWM | bbWK | bbBM | bbBK);
  if (turn === 0) {
    const en = bbBM | bbBK;
    return (
      (shSW(shSW(emp) & en) | shSE(shSE(emp) & en) | shNW(shNW(emp) & en) | shNE(shNE(emp) & en)) &
      bbWM
    );
  } else {
    const en = bbWM | bbWK;
    return (
      (shSW(shSW(emp) & en) | shSE(shSE(emp) & en) | shNW(shNW(emp) & en) | shNE(shNE(emp) & en)) &
      bbBM
    );
  }
}

function hasAnyCapture(turn) {
  if (getManCapturers(turn) !== 0) return true;
  let kings = turn === 0 ? bbWK : bbBK;
  if (kings === 0) return false;
  const em = ENEMY_MASK[turn];
  while (kings !== 0) {
    const lsb = kings & -kings;
    const sq = 31 - Math.clz32(lsb);
    kings ^= lsb;
    const baseD = sq << 2;
    for (let d = 0; d < 4; d++) {
      const rayKey = baseD | d;
      const len = RAY_LEN[rayKey];
      if (len < 2) continue;
      const rOff = rayKey << 3;
      for (let k = 0; k < len - 1; k++) {
        const s = RAY_SQS[rOff + k];
        const sp = B[s];
        if (sp !== EMPTY) {
          if ((sp & em) && B[RAY_SQS[rOff + k + 1]] === EMPTY) return true;
          break;
        }
      }
    }
  }
  return false;
}

function hasImminentPromo(turn) {
  const emp = ~(bbWM | bbWK | bbBM | bbBK);
  if (turn === 0) {
    return ((bbWM & BB_RANK_6) & (shSE(emp & BB_RANK_7) | shSW(emp & BB_RANK_7))) !== 0;
  }
  return ((bbBM & BB_RANK_1) & (shNE(emp & BB_RANK_0) | shNW(emp & BB_RANK_0))) !== 0;
}

let capOutBase = 0;
let capOutCount = 0;
let capStartSq = 0;
let capStartKing = 0;

function pushCaptureDedup(toSq, capMask, finalKing, capVal) {
  const promo = (!capStartKing && finalKing) ? 1 : 0;
  const end = capOutBase + capOutCount;
  for (let i = capOutBase; i < end; i++) {
    if (mvFrom[i] === capStartSq && mvTo[i] === toSq && mvCapMask[i] === capMask && mvPromo[i] === promo) {
      return;
    }
  }
  if (capOutCount >= MAX_MOVES) return;
  const idx = capOutBase + capOutCount++;
  mvFrom[idx] = capStartSq;
  mvTo[idx] = toSq;
  mvCapMask[idx] = capMask;
  mvPromo[idx] = promo;
  mvCapCnt[idx] = popcnt32(capMask);
  mvCapVal[idx] = capVal;
}

function genCapturesRec(sq, turn, isKing, capMask, capVal) {
  const enemyMask = ENEMY_MASK[turn];
  let foundAny = false;
  if (!isKing) {
    const base = sq << 2;
    for (let d = 0; d < 4; d++) {
      const m = NEIGH[base | d];
      if (m < 0) continue;
      const mp = B[m];
      if (!(mp & enemyMask)) continue;
      const bit = 1 << m;
      if (capMask & bit) continue;
      const l = JUMP[base | d];
      if (l < 0 || B[l] !== EMPTY) continue;
      foundAny = true;
      const nextMask = capMask | bit;
      const nextVal = capVal + ((mp & 10) ? 380 : 100);
      const nextKing = turn === 0 ? (l >= 28 ? 1 : 0) : (l <= 3 ? 1 : 0);
      const subFound = genCapturesRec(l, turn, nextKing, nextMask, nextVal);
      if (!subFound) {
        pushCaptureDedup(l, nextMask, nextKing, nextVal);
      }
    }
  } else {
    const baseD = sq << 2;
    for (let d = 0; d < 4; d++) {
      const rayKey = baseD | d;
      const len = RAY_LEN[rayKey];
      if (len < 2) continue;
      const rOff = rayKey << 3;
      let k = 0;
      while (k < len && B[RAY_SQS[rOff + k]] === EMPTY) k++;
      if (k >= len - 1) continue;
      const s = RAY_SQS[rOff + k];
      const sp = B[s];
      if (!(sp & enemyMask)) continue;
      const bit = 1 << s;
      if (capMask & bit) continue;
      const lStart = k + 1;
      if (B[RAY_SQS[rOff + lStart]] !== EMPTY) continue;
      foundAny = true;
      const nextMask = capMask | bit;
      const nextVal = capVal + ((sp & 10) ? 380 : 100);
      let anyCont = false;
      for (let j = lStart; j < len; j++) {
        const lCur = RAY_SQS[rOff + j];
        if (B[lCur] !== EMPTY) break;
        if (genCapturesRec(lCur, turn, 1, nextMask, nextVal)) anyCont = true;
      }
      if (!anyCont) {
        for (let j = lStart; j < len; j++) {
          const lCur = RAY_SQS[rOff + j];
          if (B[lCur] !== EMPTY) break;
          pushCaptureDedup(lCur, nextMask, 1, nextVal);
        }
      }
    }
  }
  return foundAny;
}

// Генерация ТОЛЬКО взятий (сверхбыстро для Quiescence Search!)
function genCapturesOnly(ply, turn) {
  const base = ply * MV_STRIDE;
  capOutBase = base;
  capOutCount = 0;

  let capMen = getManCapturers(turn);
  while (capMen !== 0) {
    const lsb = capMen & -capMen;
    const sq = 31 - Math.clz32(lsb);
    capMen ^= lsb;
    const p = B[sq];
    B[sq] = EMPTY;
    capStartSq = sq;
    capStartKing = 0;
    genCapturesRec(sq, turn, 0, 0, 0);
    B[sq] = p;
  }
  let kings = turn === 0 ? bbWK : bbBK;
  while (kings !== 0) {
    const lsb = kings & -kings;
    const sq = 31 - Math.clz32(lsb);
    kings ^= lsb;
    const p = B[sq];
    B[sq] = EMPTY;
    capStartSq = sq;
    capStartKing = 1;
    genCapturesRec(sq, turn, 1, 0, 0);
    B[sq] = p;
  }
  return capOutCount;
}

// Тихие превращения в дамки (для Quiescence Search — устраняет эффект горизонта!)
function genQuietPromos(ply, turn) {
  const base = ply * MV_STRIDE;
  const emp = ~(bbWM | bbWK | bbBM | bbBK);
  let cnt = 0;
  if (turn === 0) {
    const empTop = emp & BB_RANK_7;
    if (empTop === 0) return 0;
    let mNW = (bbWM & BB_RANK_6) & shSE(empTop);
    while (mNW !== 0) {
      const lsb = mNW & -mNW;
      const sq = 31 - Math.clz32(lsb);
      mNW ^= lsb;
      const idx = base + cnt++;
      mvFrom[idx] = sq; mvTo[idx] = NEIGH[(sq << 2) | 2]; mvCapMask[idx] = 0;
      mvPromo[idx] = 1; mvCapCnt[idx] = 0; mvCapVal[idx] = 0;
    }
    let mNE = (bbWM & BB_RANK_6) & shSW(empTop);
    while (mNE !== 0) {
      const lsb = mNE & -mNE;
      const sq = 31 - Math.clz32(lsb);
      mNE ^= lsb;
      const idx = base + cnt++;
      mvFrom[idx] = sq; mvTo[idx] = NEIGH[(sq << 2) | 3]; mvCapMask[idx] = 0;
      mvPromo[idx] = 1; mvCapCnt[idx] = 0; mvCapVal[idx] = 0;
    }
  } else {
    const empBot = emp & BB_RANK_0;
    if (empBot === 0) return 0;
    let mSW = (bbBM & BB_RANK_1) & shNE(empBot);
    while (mSW !== 0) {
      const lsb = mSW & -mSW;
      const sq = 31 - Math.clz32(lsb);
      mSW ^= lsb;
      const idx = base + cnt++;
      mvFrom[idx] = sq; mvTo[idx] = NEIGH[(sq << 2) | 0]; mvCapMask[idx] = 0;
      mvPromo[idx] = 1; mvCapCnt[idx] = 0; mvCapVal[idx] = 0;
    }
    let mSE = (bbBM & BB_RANK_1) & shNW(empBot);
    while (mSE !== 0) {
      const lsb = mSE & -mSE;
      const sq = 31 - Math.clz32(lsb);
      mSE ^= lsb;
      const idx = base + cnt++;
      mvFrom[idx] = sq; mvTo[idx] = NEIGH[(sq << 2) | 1]; mvCapMask[idx] = 0;
      mvPromo[idx] = 1; mvCapCnt[idx] = 0; mvCapVal[idx] = 0;
    }
  }
  return cnt;
}

function genMoves(ply, turn) {
  const capCnt = genCapturesOnly(ply, turn);
  if (capCnt > 0) return capCnt;

  const base = ply * MV_STRIDE;
  let cnt = 0;
  const emp = ~(bbWM | bbWK | bbBM | bbBK);
  if (turn === 0) {
    let mNW = bbWM & shSE(emp);
    while (mNW !== 0) {
      const lsb = mNW & -mNW;
      const sq = 31 - Math.clz32(lsb);
      mNW ^= lsb;
      const to = NEIGH[(sq << 2) | 2];
      const idx = base + cnt++;
      mvFrom[idx] = sq; mvTo[idx] = to; mvCapMask[idx] = 0;
      mvPromo[idx] = to >= 28 ? 1 : 0; mvCapCnt[idx] = 0; mvCapVal[idx] = 0;
    }
    let mNE = bbWM & shSW(emp);
    while (mNE !== 0) {
      const lsb = mNE & -mNE;
      const sq = 31 - Math.clz32(lsb);
      mNE ^= lsb;
      const to = NEIGH[(sq << 2) | 3];
      const idx = base + cnt++;
      mvFrom[idx] = sq; mvTo[idx] = to; mvCapMask[idx] = 0;
      mvPromo[idx] = to >= 28 ? 1 : 0; mvCapCnt[idx] = 0; mvCapVal[idx] = 0;
    }
  } else {
    let mSW = bbBM & shNE(emp);
    while (mSW !== 0) {
      const lsb = mSW & -mSW;
      const sq = 31 - Math.clz32(lsb);
      mSW ^= lsb;
      const to = NEIGH[(sq << 2) | 0];
      const idx = base + cnt++;
      mvFrom[idx] = sq; mvTo[idx] = to; mvCapMask[idx] = 0;
      mvPromo[idx] = to <= 3 ? 1 : 0; mvCapCnt[idx] = 0; mvCapVal[idx] = 0;
    }
    let mSE = bbBM & shNW(emp);
    while (mSE !== 0) {
      const lsb = mSE & -mSE;
      const sq = 31 - Math.clz32(lsb);
      mSE ^= lsb;
      const to = NEIGH[(sq << 2) | 1];
      const idx = base + cnt++;
      mvFrom[idx] = sq; mvTo[idx] = to; mvCapMask[idx] = 0;
      mvPromo[idx] = to <= 3 ? 1 : 0; mvCapCnt[idx] = 0; mvCapVal[idx] = 0;
    }
  }

  let qKings = turn === 0 ? bbWK : bbBK;
  while (qKings !== 0) {
    const lsb = qKings & -qKings;
    const sq = 31 - Math.clz32(lsb);
    qKings ^= lsb;
    const baseD = sq << 2;
    for (let d = 0; d < 4; d++) {
      const rayKey = baseD | d;
      const len = RAY_LEN[rayKey];
      const rOff = rayKey << 3;
      for (let k = 0; k < len; k++) {
        const n = RAY_SQS[rOff + k];
        if (B[n] !== EMPTY) break;
        const idx = base + cnt++;
        mvFrom[idx] = sq; mvTo[idx] = n; mvCapMask[idx] = 0;
        mvPromo[idx] = 0; mvCapCnt[idx] = 0; mvCapVal[idx] = 0;
      }
    }
  }
  return cnt;
}

// Генерация детальных ходов (только корень и извлечение PV)
function genDetailedCapturesRec(boardArr, sq, turn, isKing, capMask) {
  const results = [];
  const em = ENEMY_MASK[turn];
  if (!isKing) {
    const nb = sq << 2;
    for (let d = 0; d < 4; d++) {
      const m = NEIGH[nb | d];
      if (m < 0 || !(boardArr[m] & em)) continue;
      const bit = 1 << m;
      if (capMask & bit) continue;
      const l = JUMP[nb | d];
      if (l < 0 || boardArr[l] !== EMPTY) continue;
      const nextMask = capMask | bit;
      const nextKing = turn === 0 ? (l >= 28 ? 1 : 0) : (l <= 3 ? 1 : 0);
      const sub = genDetailedCapturesRec(boardArr, l, turn, nextKing, nextMask);
      if (sub.length > 0) {
        for (let i = 0; i < sub.length; i++) {
          results.push({ tail: [l, ...sub[i].tail], capMask: sub[i].capMask, finalKing: sub[i].finalKing });
        }
      } else {
        results.push({ tail: [l], capMask: nextMask, finalKing: nextKing });
      }
    }
  } else {
    for (let d = 0; d < 4; d++) {
      let s = NEIGH[(sq << 2) | d];
      while (s >= 0 && boardArr[s] === EMPTY) s = NEIGH[(s << 2) | d];
      if (s < 0 || !(boardArr[s] & em)) continue;
      const bit = 1 << s;
      if (capMask & bit) continue;
      const landings = [];
      let l = NEIGH[(s << 2) | d];
      while (l >= 0 && boardArr[l] === EMPTY) {
        landings.push(l);
        l = NEIGH[(l << 2) | d];
      }
      if (landings.length === 0) continue;
      const nextMask = capMask | bit;
      const cont = [];
      for (let k = 0; k < landings.length; k++) {
        const sub = genDetailedCapturesRec(boardArr, landings[k], turn, 1, nextMask);
        for (let j = 0; j < sub.length; j++) {
          cont.push({ tail: [landings[k], ...sub[j].tail], capMask: sub[j].capMask, finalKing: 1 });
        }
      }
      if (cont.length > 0) {
        for (let i = 0; i < cont.length; i++) results.push(cont[i]);
      } else {
        for (let k = 0; k < landings.length; k++) {
          results.push({ tail: [landings[k]], capMask: nextMask, finalKing: 1 });
        }
      }
    }
  }
  return results;
}

function genDetailedMoves(boardArr, turn) {
  const captures = [];
  const seen = new Set();
  const ownMask = OWN_MASK[turn];
  for (let sq = 0; sq < 32; sq++) {
    const p = boardArr[sq];
    if (!(p & ownMask)) continue;
    const king = (p & 10) ? 1 : 0;
    boardArr[sq] = EMPTY;
    const chains = genDetailedCapturesRec(boardArr, sq, turn, king, 0);
    boardArr[sq] = p;
    for (let i = 0; i < chains.length; i++) {
      const ch = chains[i];
      const path = [sq, ...ch.tail];
      const pathSq = path.map((s) => SQ32_STR[s]);
      const notation = pathSq.join(":");
      if (!seen.has(notation)) {
        seen.add(notation);
        const to = path[path.length - 1];
        const promotes = (!king && ch.finalKing) ? 1 : 0;
        captures.push({
          from: sq, to, capMask: ch.capMask, promotes,
          capCount: popcnt32(ch.capMask),
          ftKey: (sq << 5) | to | (promotes << 10),
          isCapture: true, pathSq, notation
        });
      }
    }
  }
  if (captures.length > 0) return captures;

  const quiet = [];
  const d0 = turn === 0 ? 2 : 0;
  for (let sq = 0; sq < 32; sq++) {
    const p = boardArr[sq];
    if (!(p & ownMask)) continue;
    if (!(p & 10)) {
      for (let dd = 0; dd < 2; dd++) {
        const n = NEIGH[(sq << 2) | (d0 + dd)];
        if (n >= 0 && boardArr[n] === EMPTY) {
          const promotes = turn === 0 ? (n >= 28 ? 1 : 0) : (n <= 3 ? 1 : 0);
          const pathSq = [SQ32_STR[sq], SQ32_STR[n]];
          quiet.push({
            from: sq, to: n, capMask: 0, promotes, capCount: 0,
            ftKey: (sq << 5) | n | (promotes << 10),
            isCapture: false, pathSq, notation: pathSq[0] + "-" + pathSq[1]
          });
        }
      }
    } else {
      for (let d = 0; d < 4; d++) {
        let n = NEIGH[(sq << 2) | d];
        while (n >= 0 && boardArr[n] === EMPTY) {
          const pathSq = [SQ32_STR[sq], SQ32_STR[n]];
          quiet.push({
            from: sq, to: n, capMask: 0, promotes: 0, capCount: 0,
            ftKey: (sq << 5) | n,
            isCapture: false, pathSq, notation: pathSq[0] + "-" + pathSq[1]
          });
          n = NEIGH[(n << 2) | d];
        }
      }
    }
  }
  return quiet;
}

// Make / Unmake на месте (синхронно обновляет B, битборды, Zobrist и инкрементальный PST!)
function makeMove(ply, mvIdx) {
  const from = mvFrom[mvIdx];
  const to = mvTo[mvIdx];
  const capMask = mvCapMask[mvIdx];
  const promo = mvPromo[mvIdx];
  const piece = B[from];

  undoFrom[ply] = from;
  undoTo[ply] = to;
  undoPiece[ply] = piece;
  undoZHi[ply] = curZHi;
  undoZLo[ply] = curZLo;
  undoWM[ply] = bbWM;
  undoWK[ply] = bbWK;
  undoBM[ply] = bbBM;
  undoBK[ply] = bbBK;
  undoPstMg[ply] = curMatPstMg;
  undoPstEg[ply] = curMatPstEg;

  let hi = curZHi ^ Z_TURN_HI;
  let lo = curZLo ^ Z_TURN_LO;
  let mg = curMatPstMg;
  let eg = curMatPstEg;

  const fromBit = 1 << from;
  const kFrom = (from << 2) | PIECE_Z[piece];
  hi ^= Z_HI[kFrom]; lo ^= Z_LO[kFrom];
  mg -= INC_MG[(piece << 5) | from];
  eg -= INC_EG[(piece << 5) | from];
  B[from] = EMPTY;
  if (piece === WM) bbWM ^= fromBit;
  else if (piece === WK) bbWK ^= fromBit;
  else if (piece === BM) bbBM ^= fromBit;
  else bbBK ^= fromBit;

  let cc = 0;
  if (capMask !== 0) {
    const uBase = ply << 4;
    let m = capMask;
    while (m !== 0) {
      const lsb = m & -m;
      const sq = 31 - Math.clz32(lsb);
      const cp = B[sq];
      undoCapSq[uBase + cc] = sq;
      undoCapPc[uBase + cc] = cp;
      cc++;
      const kCap = (sq << 2) | PIECE_Z[cp];
      hi ^= Z_HI[kCap]; lo ^= Z_LO[kCap];
      mg -= INC_MG[(cp << 5) | sq];
      eg -= INC_EG[(cp << 5) | sq];
      B[sq] = EMPTY;
      if (cp === WM) bbWM ^= lsb;
      else if (cp === WK) bbWK ^= lsb;
      else if (cp === BM) bbBM ^= lsb;
      else bbBK ^= lsb;
      m ^= lsb;
    }
  }
  undoCapCnt[ply] = cc;

  const endPiece = promo ? (piece << 1) : piece;
  const toBit = 1 << to;
  B[to] = endPiece;
  if (endPiece === WM) bbWM |= toBit;
  else if (endPiece === WK) bbWK |= toBit;
  else if (endPiece === BM) bbBM |= toBit;
  else bbBK |= toBit;
  mg += INC_MG[(endPiece << 5) | to];
  eg += INC_EG[(endPiece << 5) | to];

  const kTo = (to << 2) | PIECE_Z[endPiece];
  hi ^= Z_HI[kTo]; lo ^= Z_LO[kTo];
  curZHi = hi | 0;
  curZLo = lo | 0;
  curMatPstMg = mg;
  curMatPstEg = eg;
}

function unmakeMove(ply) {
  const from = undoFrom[ply];
  const to = undoTo[ply];
  const piece = undoPiece[ply];
  B[to] = EMPTY;
  const cc = undoCapCnt[ply];
  if (cc > 0) {
    const uBase = ply << 4;
    for (let i = 0; i < cc; i++) {
      B[undoCapSq[uBase + i]] = undoCapPc[uBase + i];
    }
  }
  B[from] = piece;
  bbWM = undoWM[ply];
  bbWK = undoWK[ply];
  bbBM = undoBM[ply];
  bbBK = undoBK[ply];
  curZHi = undoZHi[ply];
  curZLo = undoZLo[ply];
  curMatPstMg = undoPstMg[ply];
  curMatPstEg = undoPstEg[ply];
}

// ============================================================================
// ДЕБЮТНАЯ КНИГА ПО «КУРСУ ШАШЕЧНЫХ ДЕБЮТОВ» В. ЛИТВИНОВИЧА И Н. НЕГРЫ
// ============================================================================
const OPENING_LINES = [
  // 1. Городская партия
  { name: "Городская партия", w: 14, line: ["c3-d4","d6-c5","b2-c3","f6-g5","c3-b4","g5-h4","b4:d6","e7:c5","g3-f4","g7-f6","d2-c3","f8-g7"] },
  { name: "Городская партия (с g3-f4)", w: 12, line: ["c3-d4","d6-c5","b2-c3","f6-g5","g3-f4","g7-f6","c3-b4","g5-h4","b4:d6","e7:c5","d2-c3","h8-g7"] },
  { name: "Городская партия (вариант a1-b2)", w: 10, line: ["c3-d4","d6-c5","b2-c3","f6-g5","c3-b4","g5-h4","b4:d6","e7:c5","a1-b2","g7-f6","g3-f4"] },
  { name: "Городская партия (размен d4-e5)", w: 9, line: ["c3-d4","d6-c5","b2-c3","c7-d6","d4-e5","f6:d4:b2","a1:c3","g7-f6","g3-f4"] },
  // 2. Отыгрыш
  { name: "Отыгрыш (система a1-b2)", w: 14, line: ["c3-d4","d6-c5","b2-c3","c7-d6","c3-b4","b6-a5","d4:b6","a5:c7","a1-b2","f6-g5","b2-c3","g7-f6"] },
  { name: "Отыгрыш (система g3-f4)", w: 12, line: ["c3-d4","d6-c5","b2-c3","c7-d6","c3-b4","b6-a5","d4:b6","a5:c7","g3-f4","f6-g5","a1-b2","g7-f6"] },
  { name: "Отыгрыш (система d2-c3)", w: 11, line: ["c3-d4","d6-c5","b2-c3","c7-d6","c3-b4","b6-a5","d4:b6","a5:c7","d2-c3","f6-g5","c1-d2","g7-f6"] },
  { name: "Отыгрыш (размен d6-e5)", w: 10, line: ["c3-d4","d6-c5","b2-c3","c7-d6","c3-b4","b6-a5","d4:b6","a5:c7","a1-b2","d6-e5","b2-c3","e7-d6"] },
  { name: "Ленинградская защита (Отыгрыш)", w: 10, line: ["c3-d4","d6-c5","b2-c3","c7-d6","c3-b4","b6-a5","d4:b6","a5:c7","e3-d4","f6-e5","d4:f6","g7:e5"] },
  // 3. Обратная городская партия
  { name: "Обратная городская партия", w: 12, line: ["c3-d4","f6-g5","b2-c3","g7-f6","c3-b4","b6-c5","d4:b6","a7:c5","g3-f4","f6-e5","d2-c3"] },
  { name: "Обратная городская (с d2-c3)", w: 10, line: ["c3-d4","f6-g5","d2-c3","g5-h4","c3-b4","b6-c5","d4:b6","a7:c5","b2-c3","g7-f6","a1-b2"] },
  { name: "Обратная городская (с g3-f4)", w: 10, line: ["c3-d4","f6-g5","g3-f4","g7-f6","b2-c3","b6-c5","d4:b6","a7:c5","c3-b4","f6-e5"] },
  // 4. Кол
  { name: "Кол (классический)", w: 13, line: ["c3-d4","b6-a5","d4-c5","d6:b4","a3:c5","f6-g5","b2-c3","g7-f6","g3-f4","c7-d6","a1-b2"] },
  { name: "Кол (с f6-e5)", w: 11, line: ["c3-d4","b6-a5","d4-c5","d6:b4","a3:c5","f6-e5","b2-c3","g7-f6","a1-b2","c7-d6","g3-f4"] },
  { name: "Кол (система c1-b2)", w: 10, line: ["c3-d4","b6-a5","d4-c5","d6:b4","a3:c5","f6-g5","b2-c3","g7-f6","c1-b2","c7-d6","g3-f4"] },
  // 5. Обратный кол
  { name: "Обратный кол", w: 11, line: ["g3-f4","f6-e5","c3-d4","e5:c3","b2:d4","g7-f6","d2-c3","f6-g5","c1-d2","d6-c5"] },
  // 6. Перекрёсток и Обратный перекрёсток
  { name: "Перекрёсток (классический)", w: 12, line: ["c3-d4","d6-e5","b2-c3","e7-d6","g3-f4","e5:g3","h2:f4","f6-g5","c3-b4","g7-f6","d2-c3"] },
  { name: "Перекрёсток (с f2:h4)", w: 10, line: ["c3-d4","d6-e5","b2-c3","e7-d6","g3-f4","e5:g3","f2:h4","f6-g5","h4:f6","g7:e5"] },
  { name: "Обратный перекрёсток", w: 10, line: ["c3-d4","d6-e5","b2-c3","e5-f4","e3:g5","h6:f4","g3:e5","b6-c5","d4:b6","a7:c5"] },
  // 7. Косяк
  { name: "Косяк (классический)", w: 12, line: ["c3-b4","f6-e5","e3-f4","g7-f6","b2-c3","f6-g5","g3-h4","e5:g3","h2:f4","g5:e3","d2:f4"] },
  { name: "Косяк (с f6-g5)", w: 11, line: ["c3-b4","f6-g5","g3-f4","g7-f6","b2-c3","b6-a5","f4-e5","d6:f4","b4-c5","f6-e5"] },
  { name: "Косяк Селезнёва", w: 10, line: ["c3-b4","f6-e5","e3-f4","g7-f6","b2-c3","b6-a5","g3-h4","e5:g3","h2:f4","f6-g5"] },
  { name: "Косяк (размен c3-d4)", w: 9, line: ["c3-b4","f6-g5","b2-c3","g7-f6","c3-d4","g5-h4","d4-e5","f6:d4","e3:c5","b6:d4","b4-c5","d6:b4"] },
  // 8. Центральная партия
  { name: "Центральная партия", w: 11, line: ["c3-d4","f6-e5","d4:f6","g7:e5","b2-c3","e7-f6","c3-d4","e5:c3","d2:b4","f6-g5","g3-f4"] },
  { name: "Центральная (размен e7:g5)", w: 10, line: ["c3-d4","f6-e5","d4:f6","e7:g5","b2-c3","g7-f6","g3-f4","f6-e5","c3-b4","e5:g3","h2:f4"] },
  // 9. Игра Филиппова
  { name: "Игра Филиппова", w: 10, line: ["e3-d4","d6-c5","f2-e3","c7-d6","c3-b4","b6-a5","d4:b6","a5:c7","b2-c3","f6-g5","g3-f4"] },
  // 10. Вилочка
  { name: "Вилочка (классическая)", w: 10, line: ["g3-f4","f6-e5","f2-g3","g7-f6","c3-d4","e5:c3","b2:d4","d6-c5","d2-c3","f6-g5"] },
  { name: "Вилочка (с f6-g5)", w: 9, line: ["g3-f4","f6-g5","c3-d4","g7-f6","b2-c3","d6-c5","c3-b4","g5-h4","b4:d6","e7:c5"] },
  // 11. Игра Бодянского
  { name: "Игра Бодянского", w: 9, line: ["a3-b4","b6-a5","b2-a3","c7-b6","g3-f4","f6-g5","f2-g3","g7-f6"] },
  // 12. Игра Каулена
  { name: "Игра Каулена", w: 9, line: ["g3-f4","f6-e5","c3-b4","e5:g3","h2:f4","g7-f6","b2-c3","f6-g5","f2-g3","b6-a5"] },
  // 13. Игра Кукуева
  { name: "Игра Кукуева", w: 10, line: ["e3-f4","d6-c5","g3-h4","c7-d6","f2-e3","f6-g5","h4:f6","e7:g5","c3-d4","g7-f6"] },
  // 14. Игра Дьячкова
  { name: "Игра Дьячкова", w: 9, line: ["c3-d4","b6-c5","d4:b6","a7:c5","b2-c3","f6-g5","c3-b4","g5-h4","g3-f4","g7-f6"] },
  // 15. Тычок
  { name: "Тычок", w: 9, line: ["c3-d4","f6-g5","d4-c5","b6:d4","e3:c5","d6:b4","a3:c5","g7-f6","b2-c3","f6-e5"] },
  // 16. Старая партия
  { name: "Старая партия", w: 10, line: ["c3-d4","d6-c5","b2-c3","c7-d6","c3-b4","b6-a5","d4:b6","a5:c7","g3-f4","f6-g5","f2-g3","g7-f6"] },
  // 17. Игра Рамм — Цукерника и Игра Блиндера
  { name: "Игра Рамм — Цукерника", w: 10, line: ["c3-b4","b6-a5","d2-c3","f6-g5","c3-d4","g5-h4","b2-c3","g7-f6","g3-f4"] },
  { name: "Игра Блиндера", w: 10, line: ["c3-d4","b6-a5","d4-c5","d6:b4","a3:c5","c7-b6","b2-c3","b6-a5","g3-f4","f6-g5"] }
];

const BOOK = new Map();
const BOOK_NAMES = new Map();

(function buildOpeningBook() {
  const startB = new Uint8Array(32);
  function resetStart() {
    startB.fill(0);
    for (let sq = 0; sq < 12; sq++) startB[sq] = WM;
    for (let sq = 20; sq < 32; sq++) startB[sq] = BM;
  }
  for (let li = 0; li < OPENING_LINES.length; li++) {
    const { name, w, line } = OPENING_LINES[li];
    resetStart();
    let turn = 0;
    for (let ply = 0; ply < line.length; ply++) {
      const [hi, lo] = computeHashOf(startB, turn);
      const key = hi + ":" + lo;
      if (ply >= 2 && !BOOK_NAMES.has(key)) BOOK_NAMES.set(key, name);

      const moves = genDetailedMoves(startB, turn);
      const nota = line[ply];
      const mv = moves.find((m) => m.notation === nota);
      if (!mv) break;

      let list = BOOK.get(key);
      if (!list) { list = []; BOOK.set(key, list); }
      const existing = list.find((x) => x.notation === nota);
      if (existing) existing.weight += w;
      else list.push({ notation: nota, weight: w, name });

      const pc = startB[mv.from];
      startB[mv.from] = EMPTY;
      let cm = mv.capMask;
      while (cm !== 0) {
        const lsb = cm & -cm;
        startB[31 - Math.clz32(lsb)] = EMPTY;
        cm ^= lsb;
      }
      startB[mv.to] = mv.promotes ? (pc << 1) : pc;
      turn ^= 1;
    }
    const [lhi, llo] = computeHashOf(startB, turn);
    const lkey = lhi + ":" + llo;
    if (!BOOK_NAMES.has(lkey)) BOOK_NAMES.set(lkey, name);
  }
})();

function getBookInfo(hi, lo) {
  const key = hi + ":" + lo;
  return {
    openingName: BOOK_NAMES.get(key) || "",
    entries: BOOK.get(key) || []
  };
}

function probeBook(hi, lo, legalDetailed) {
  const list = BOOK.get(hi + ":" + lo);
  if (!list || list.length === 0) return null;
  let totalW = 0;
  const valid = [];
  for (let i = 0; i < list.length; i++) {
    const mv = legalDetailed.find((m) => m.notation === list[i].notation);
    if (mv) { valid.push({ mv, weight: list[i].weight, name: list[i].name }); totalW += list[i].weight; }
  }
  if (valid.length === 0) return null;
  let r = Math.random() * totalW;
  for (let i = 0; i < valid.length; i++) {
    r -= valid[i].weight;
    if (r <= 0) return valid[i];
  }
  return valid[0];
}

// ============================================================================
// ГРОССМЕЙСТЕРСКАЯ БИТБОРДНАЯ ОЦЕНКА v4 (МОНОМОРФНАЯ БЫСТРАЯ + ДЕТАЛЬНАЯ)
// ============================================================================
function evaluateFast(turn) {
  // 0. Проба кэша статической оценки (мгновенно на транспозициях!)
  const eIdx = (curZLo ^ curZHi) & EVAL_TT_MASK;
  if (evalStyleTag[eIdx] === curEvalTag && evalKeyHi[eIdx] === curZHi && evalKeyLo[eIdx] === curZLo) {
    return evalVal[eIdx];
  }

  const wMen = POPCNT16[bbWM & 0xFFFF] + POPCNT16[bbWM >>> 16];
  const wKings = POPCNT16[bbWK & 0xFFFF] + POPCNT16[bbWK >>> 16];
  const bMen = POPCNT16[bbBM & 0xFFFF] + POPCNT16[bbBM >>> 16];
  const bKings = POPCNT16[bbBK & 0xFFFF] + POPCNT16[bbBK >>> 16];

  // Быстрый выход для чистых ничейных дамочных окончаний 1 на 1
  if (wMen === 0 && bMen === 0 && wKings === 1 && bKings === 1) {
    return 0;
  }

  // 1. Материал + PST уже вычислены инкрементально в makeMove/unmakeMove!
  let kingMobMg = 0, kingMobEg = 0;
  let m = bbWK;
  while (m !== 0) {
    const lsb = m & -m;
    const sq = 31 - Math.clz32(lsb);
    m ^= lsb;
    const baseD = sq << 2;
    let km = 0;
    for (let d = 0; d < 4; d++) {
      const rk = baseD | d;
      const len = RAY_LEN[rk];
      const rOff = rk << 3;
      for (let k = 0; k < len; k++) {
        if (B[RAY_SQS[rOff + k]] !== EMPTY) break;
        km++;
      }
    }
    if (km <= 1) { kingMobMg -= 58; kingMobEg -= 72; }
    else if (km <= 2) { kingMobMg -= 24; kingMobEg -= 30; }
    else { kingMobMg += km * 3; kingMobEg += km * 4; }
    if (IS_DOUBLE_CORNER[sq] && km <= 3) { kingMobMg -= 16; kingMobEg -= 24; }
  }
  m = bbBK;
  while (m !== 0) {
    const lsb = m & -m;
    const sq = 31 - Math.clz32(lsb);
    m ^= lsb;
    const baseD = sq << 2;
    let km = 0;
    for (let d = 0; d < 4; d++) {
      const rk = baseD | d;
      const len = RAY_LEN[rk];
      const rOff = rk << 3;
      for (let k = 0; k < len; k++) {
        if (B[RAY_SQS[rOff + k]] !== EMPTY) break;
        km++;
      }
    }
    if (km <= 1) { kingMobMg += 58; kingMobEg += 72; }
    else if (km <= 2) { kingMobMg += 24; kingMobEg += 30; }
    else { kingMobMg -= km * 3; kingMobEg -= km * 4; }
    if (IS_DOUBLE_CORNER[sq] && km <= 3) { kingMobMg += 16; kingMobEg += 24; }
  }

  // 2. Точная безопасная подвижность (с учётом освобождаемого исходного поля!) и запертые шашки
  const occ = bbWM | bbWK | bbBM | bbBK;
  const emp = ~occ;

  // Перекрёстные угрозы взятия для шашки, вставшей на пустую клетку
  const wCrossNE_SW = (shSW(bbBM) & shNE(emp)) | (shNE(bbBM) & shSW(emp));
  const wCrossNW_SE = (shSE(bbBM) & shNW(emp)) | (shNW(bbBM) & shSE(emp));
  // Ход белых NW (вверх-влево): опасен, если на NW от цели стоит чёрная (исходная клетка освободится!) ИЛИ перекрёстная угроза NE-SW
  const wDestNW = emp & ~shSE(bbBM) & ~wCrossNE_SW;
  const wDestNE = emp & ~shSW(bbBM) & ~wCrossNW_SE;

  const bCrossNE_SW = (shSW(bbWM) & shNE(emp)) | (shNE(bbWM) & shSW(emp));
  const bCrossNW_SE = (shSE(bbWM) & shNW(emp)) | (shNW(bbWM) & shSE(emp));
  const bDestSW = emp & ~shNE(bbWM) & ~bCrossNW_SE;
  const bDestSE = emp & ~shNW(bbWM) & ~bCrossNE_SW;

  const wMovNW = bbWM & shSE(emp);
  const wMovNE = bbWM & shSW(emp);
  const wSafeNW = bbWM & shSE(wDestNW);
  const wSafeNE = bbWM & shSW(wDestNE);
  const wLocked = bbWM & ~BB_RANK_0 & ~(wMovNW | wMovNE);

  const bMovSW = bbBM & shNE(emp);
  const bMovSE = bbBM & shNW(emp);
  const bSafeSW = bbBM & shNE(bDestSW);
  const bSafeSE = bbBM & shNW(bDestSE);
  const bLocked = bbBM & ~BB_RANK_7 & ~(bMovSW | bMovSE);

  const wSafeMobCnt = popcnt32(wSafeNW) + popcnt32(wSafeNE);
  const bSafeMobCnt = popcnt32(bSafeSW) + popcnt32(bSafeSE);
  const wRawMobCnt = popcnt32(wMovNW) + popcnt32(wMovNE);
  const bRawMobCnt = popcnt32(bMovSW) + popcnt32(bMovSE);
  const lockDiff = popcnt32(bLocked) - popcnt32(wLocked);

  let mobMg = (wSafeMobCnt - bSafeMobCnt) * 7 + (wRawMobCnt - bRawMobCnt) * 2 + lockDiff * 10 + kingMobMg;
  let mobEg = (wSafeMobCnt - bSafeMobCnt) * 8 + (wRawMobCnt - bRawMobCnt) * 3 + lockDiff * 14 + kingMobEg;

  // 3. Структура: колонки, треугольники, связность, висячие передовые шашки и «решето»
  const wSupNE = shNE(bbWM) & bbWM; // поддержаны с SW
  const wSupNW = shNW(bbWM) & bbWM; // поддержаны с SE
  const wAnySup = wSupNE | wSupNW;
  const wTriangles = wSupNE & wSupNW;
  const wCols = (shNE(wSupNE) & bbWM) | (shNW(wSupNW) & bbWM);
  const wIsolated = bbWM & 0x00FFFF00 & ~(wAnySup | shSW(bbWM) | shSE(bbWM));
  const wHangingFwd = (bbWM & BB_W_FWD_Z) & ~wAnySup;

  const bSupSW = shSW(bbBM) & bbBM;
  const bSupSE = shSE(bbBM) & bbBM;
  const bAnySup = bSupSW | bSupSE;
  const bTriangles = bSupSW & bSupSE;
  const bCols = (shSW(bSupSW) & bbBM) | (shSE(bSupSE) & bbBM);
  const bIsolated = bbBM & 0x00FFFF00 & ~(bAnySup | shNE(bbBM) | shNW(bbBM));
  const bHangingFwd = (bbBM & BB_B_FWD_Z) & ~bAnySup;

  let structMg =
    (popcnt32(wSupNE) + popcnt32(wSupNW) - popcnt32(bSupSW) - popcnt32(bSupSE)) * 6 +
    (popcnt32(wTriangles) - popcnt32(bTriangles)) * 9 +
    (popcnt32(wCols) - popcnt32(bCols)) * 11 -
    (popcnt32(wIsolated) - popcnt32(bIsolated)) * 13 -
    (popcnt32(wHangingFwd) - popcnt32(bHangingFwd)) * 9;
  let structEg = (popcnt32(wSupNE) + popcnt32(wSupNW) - popcnt32(bSupSW) - popcnt32(bSupSE)) * 3;

  // «Спящая» h2 / a7 и запертые бортовые шашки (a3/h4/a5/h6)
  if ((bbWM & (1 << 7)) && !(bbWM & (1 << 3)) && !(bbWM & (1 << 11))) structMg -= 16;
  if ((bbBM & (1 << 24)) && !(bbBM & (1 << 28)) && !(bbBM & (1 << 20))) structMg += 16;
  if ((bbWM & (1 << 8)) && (bbBM & (1 << 12))) structMg -= 20; // a3 упёрта в b4
  if ((bbWM & (1 << 15)) && (bbBM & (1 << 19))) structMg -= 20; // h4 упёрта в g5
  if ((bbBM & (1 << 23)) && (bbWM & (1 << 19))) structMg += 20; // h6 упёрта в g5
  if ((bbBM & (1 << 16)) && (bbWM & (1 << 12))) structMg += 20; // a5 упёрта в b4
  // «Решето» на правом фланге f2+g1 пусто при наличии чёрных на e5/g5
  if (!(bbWM & ((1 << 3) | (1 << 6))) && (bbBM & ((1 << 18) | (1 << 19)))) structMg -= 16;
  if (!(bbBM & ((1 << 28) | (1 << 25))) && (bbWM & ((1 << 12) | (1 << 13)))) structMg += 16;

  // Баланс флангов (не допускаем перекоса 7-1 на один фланг)
  const wImb = Math.abs(popcnt32(bbWM & BB_LEFT_FLANK) - popcnt32(bbWM & BB_RIGHT_FLANK));
  const bImb = Math.abs(popcnt32(bbBM & BB_LEFT_FLANK) - popcnt32(bbBM & BB_RIGHT_FLANK));
  if (wImb >= 4) structMg -= (wImb - 3) * 7;
  if (bImb >= 4) structMg += (bImb - 3) * 7;

  // 4. Защита дамочного ряда и «золотая шашка» (c1 / f8 + e1 / d8)
  let backMg = 0;
  if (bMen > 0) {
    const wBackMask = bbWM & 0xF;
    const wBackCnt = POPCNT16[wBackMask];
    if ((wBackMask & 0x6) === 0x6) backMg += 24; // c1 + e1 («золотой замок»)
    else if (wBackMask & 0x2) backMg += 9;       // золотая c1 на месте
    if ((wBackMask & 0x7) === 0x7) backMg += 14; // a1 + c1 + e1
    if ((wBackMask & 0xE) === 0xE) backMg += 11; // c1 + e1 + g1
    if (wBackCnt === 0 && (bbBM & 0x0000FFFF)) backMg -= 52;
    else if (wBackCnt === 1 && !(wBackMask & 0x6) && (bbBM & 0x00000FFF)) backMg -= 24;
  }
  if (wMen > 0) {
    const bBackMask = (bbBM >>> 28) & 0xF;
    const bBackCnt = POPCNT16[bBackMask];
    if ((bBackMask & 0x6) === 0x6) backMg -= 24; // d8 + f8
    else if (bBackMask & 0x4) backMg -= 9;       // золотая f8 на месте
    if ((bBackMask & 0xE) === 0xE) backMg -= 14; // d8 + f8 + h8
    if ((bBackMask & 0x7) === 0x7) backMg -= 11; // b8 + d8 + f8
    if (bBackCnt === 0 && (bbWM & 0xFFFF0000)) backMg += 52;
    else if (bBackCnt === 1 && !(bBackMask & 0x6) && (bbWM & 0xFFF00000)) backMg += 24;
  }

  // 5. Поддержанный центр, «Кол», фланговые связки и контроль магистралей
  const wSupCenter = bbWM & BB_CENTER_CORE & wAnySup;
  const bSupCenter = bbBM & BB_CENTER_CORE & bAnySup;
  let centerMg =
    (popcnt32(wSupCenter) - popcnt32(bSupCenter)) * 13 +
    (popcnt32(bbWM & BB_CENTER_CORE) - popcnt32(bbBM & BB_CENTER_CORE)) * 5 +
    (popcnt32(bbWM & BB_CENTER_RING) - popcnt32(bbBM & BB_CENTER_RING)) * 4;
  let centerEg = (popcnt32(bbWM & BB_CENTER_CORE) - popcnt32(bbBM & BB_CENTER_CORE)) * 6;

  // Классический «Кол» белых на c5 (связка a7/b6/c7/d6)
  if ((bbWM & (1 << 17)) && (bbWM & ((1 << 12) | (1 << 13)))) {
    const pinnedB = popcnt32(bbBM & ((1 << 20) | (1 << 21) | (1 << 24) | (1 << 25)));
    if (pinnedB >= 2) centerMg += 18 + pinnedB * 6;
  }
  // Зеркальный «Кол» чёрных на f4 (связка e3/f2/g3/h2)
  if ((bbBM & (1 << 14)) && (bbBM & ((1 << 18) | (1 << 19)))) {
    const pinnedW = popcnt32(bbWM & ((1 << 6) | (1 << 7) | (1 << 10) | (1 << 11)));
    if (pinnedW >= 2) centerMg -= 18 + pinnedW * 6;
  }
  // «Рожон» (a5 + c5 против a7 + b6 и зеркально f4 + h4 против g3 + h2)
  if ((bbWM & (1 << 16)) && (bbWM & (1 << 17)) && (bbBM & (1 << 20)) && (bbBM & (1 << 24))) centerMg += 28;
  if ((bbBM & (1 << 15)) && (bbBM & (1 << 14)) && (bbWM & (1 << 11)) && (bbWM & (1 << 7))) centerMg -= 28;
  // Связка правого фланга чёрных (e5 + g5 против f6 + g7 + h6) и зеркальная связка левого фланга белых
  if ((bbWM & (1 << 18)) && (bbWM & (1 << 19)) && popcnt32(bbBM & ((1 << 22) | (1 << 23) | (1 << 27))) >= 2) centerMg += 24;
  if ((bbBM & (1 << 12)) && (bbBM & (1 << 13)) && popcnt32(bbWM & ((1 << 4) | (1 << 8) | (1 << 9))) >= 2) centerMg -= 24;

  // Контроль Большой дороги, Двойника и Тройника дамками + преимущество первой дамки!
  if (wKings > 0 || bKings > 0) {
    const diagDiff = popcnt32(bbWK & BB_MAIN_DIAG) - popcnt32(bbBK & BB_MAIN_DIAG);
    const dvDiff = popcnt32(bbWK & BB_DVOINIK) - popcnt32(bbBK & BB_DVOINIK);
    const trDiff = popcnt32(bbWK & BB_TROINIK) - popcnt32(bbBK & BB_TROINIK);
    centerMg += diagDiff * 28 + dvDiff * 14 + trDiff * 7;
    centerEg += diagDiff * 50 + dvDiff * 24 + trDiff * 12;
    // Преимущество первой дамки (когда у соперника дамок нет!)
    if (wKings > 0 && bKings === 0) { centerMg += 65; centerEg += 95; }
    else if (bKings > 0 && wKings === 0) { centerMg -= 65; centerEg -= 95; }
  }

  // 6. Непосредственные прорывы (7-я горизонталь!) и чистые проходные
  let passMg = 0, passEg = 0;
  const wThreat7 = (bbWM & BB_RANK_6) & (shSE(emp & BB_RANK_7) | shSW(emp & BB_RANK_7));
  if (wThreat7 !== 0) {
    const c7 = popcnt32(wThreat7);
    const boost = (turn === 0 ? 185 : 115) + (bKings === 0 ? 45 : 0);
    passMg += c7 * (boost >> 1);
    passEg += c7 * boost;
  }
  const bThreat2 = (bbBM & BB_RANK_1) & (shNE(emp & BB_RANK_0) | shNW(emp & BB_RANK_0));
  if (bThreat2 !== 0) {
    const c2 = popcnt32(bThreat2);
    const boost = (turn === 1 ? 185 : 115) + (wKings === 0 ? 45 : 0);
    passMg -= c2 * (boost >> 1);
    passEg -= c2 * boost;
  }

  const bAll = bbBM | bbBK;
  const wAll = bbWM | bbWK;
  if (bKings === 0 && (bbWM & 0x0FFF0000)) {
    let pm = bbWM & 0x0FFF0000;
    while (pm !== 0) {
      const lsb = pm & -pm;
      const sq = 31 - Math.clz32(lsb);
      pm ^= lsb;
      if ((bAll & PROMO_CONE_W[sq]) === 0) {
        const r = sq >> 2;
        if (r === 6) { passEg += 140; passMg += 65; }
        else if (r === 5) { passEg += 115; passMg += 50; }
        else { passEg += 58; passMg += 24; }
      }
    }
  }
  if (wKings === 0 && (bbBM & 0x0000FFF0)) {
    let pm = bbBM & 0x0000FFF0;
    while (pm !== 0) {
      const lsb = pm & -pm;
      const sq = 31 - Math.clz32(lsb);
      pm ^= lsb;
      if ((wAll & PROMO_CONE_B[sq]) === 0) {
        const r = sq >> 2;
        if (r === 1) { passEg -= 140; passMg -= 65; }
        else if (r === 2) { passEg -= 115; passMg -= 50; }
        else { passEg -= 58; passMg -= 24; }
      }
    }
  }

  // Смешивание фаз (Tapered Eval: 24 = дебют, 0 = глубокий эндшпиль)
  let phase = wMen + bMen + ((wKings + bKings) << 1);
  if (phase > 24) phase = 24;
  const wPhase = 24 - phase;

  const baseMg = curMatPstMg;
  const baseEg = curMatPstEg;
  const baseSc = ((baseMg * phase + baseEg * wPhase) / 24) | 0;
  let mobSc = ((mobMg * phase + mobEg * wPhase) / 24) | 0;
  const structSc = ((structMg * phase + structEg * wPhase) / 24) | 0;
  let backSc = ((backMg * phase) / 24) | 0;
  let centerSc = ((centerMg * phase + centerEg * wPhase) / 24) | 0;
  let passSc = ((passMg * phase + passEg * wPhase) / 24) | 0;

  // Уникальный острый тактический стиль С. Белошеева
  if (curStyle === "belosheev") {
    centerSc = (centerSc * 126 / 100) | 0;
    mobSc = (mobSc * 116 / 100) | 0;
    passSc = (passSc * 116 / 100) | 0;
    backSc = (backSc * 88 / 100) | 0;
  }

  let score = baseSc + mobSc + structSc + backSc + centerSc + passSc;

  // 7. Эндшпильные знания, реализация перевеса и Треугольник Петрова
  const wTot = wMen + wKings;
  const bTot = bMen + bKings;
  const totPieces = wTot + bTot;
  let egAdj = 0;

  if (wMen === 0 && bMen === 0) {
    if (wKings === 2 && bKings === 1) {
      const bkSq = 31 - Math.clz32(bbBK);
      const target = IS_MAIN_DIAG[bkSq] ? (score >> 3) : ((score >> 2) + 45);
      egAdj = target - score;
    } else if (bKings === 2 && wKings === 1) {
      const wkSq = 31 - Math.clz32(bbWK);
      const target = IS_MAIN_DIAG[wkSq] ? (score >> 3) : ((score >> 2) - 45);
      egAdj = target - score;
    } else if (wKings >= 3 && bKings === 1) {
      // Треугольник Петрова: захват Большой дороги, вытеснение и ловля вражеской дамки
      const bkSq = 31 - Math.clz32(bbBK);
      egAdj += 320;
      if (!IS_MAIN_DIAG[bkSq]) egAdj += 110;
      if (bbWK & BB_MAIN_DIAG) egAdj += 65;
      if (IS_DOUBLE_CORNER[bkSq]) egAdj += 40;
      let km = bbWK, distSum = 0;
      while (km !== 0) {
        const lsb = km & -km;
        distSum += DIST_TABLE[((31 - Math.clz32(lsb)) << 5) | bkSq];
        km ^= lsb;
      }
      egAdj += (24 - distSum) * 9;
    } else if (bKings >= 3 && wKings === 1) {
      const wkSq = 31 - Math.clz32(bbWK);
      egAdj -= 320;
      if (!IS_MAIN_DIAG[wkSq]) egAdj -= 110;
      if (bbBK & BB_MAIN_DIAG) egAdj -= 65;
      if (IS_DOUBLE_CORNER[wkSq]) egAdj -= 40;
      let km = bbBK, distSum = 0;
      while (km !== 0) {
        const lsb = km & -km;
        distSum += DIST_TABLE[((31 - Math.clz32(lsb)) << 5) | wkSq];
        km ^= lsb;
      }
      egAdj -= (24 - distSum) * 9;
    }
  } else {
    // Поощрение разменов и упрощений при ощутимом материальном перевесе!
    const matDiff = (wMen - bMen) * 100 + (wKings - bKings) * 350;
    if (matDiff >= 95 && totPieces < 22) {
      egAdj += (22 - totPieces) * 7;
    } else if (matDiff <= -95 && totPieces < 22) {
      egAdj -= (22 - totPieces) * 7;
    }

    if (totPieces <= 8) {
      // Дамка + шашка против дамки на Большой дороге
      if (wKings === 1 && bKings === 1 && wMen === 1 && bMen === 0) {
        const bkSq = 31 - Math.clz32(bbBK);
        const wmSq = 31 - Math.clz32(bbWM);
        if (IS_MAIN_DIAG[bkSq] && (wmSq >> 2) < 5) egAdj -= (score >> 2);
      } else if (bKings === 1 && wKings === 1 && bMen === 1 && wMen === 0) {
        const wkSq = 31 - Math.clz32(bbWK);
        const bmSq = 31 - Math.clz32(bbBM);
        if (IS_MAIN_DIAG[wkSq] && (bmSq >> 2) > 2) egAdj -= (score >> 2);
      }
      // Гонка в дамки в чисто шашечных окончаниях
      if (wKings === 0 && bKings === 0) {
        const wMaxR = (31 - Math.clz32(bbWM)) >> 2;
        const bMinR = (31 - Math.clz32(bbBM & -bbBM)) >> 2;
        const wDist = 7 - wMaxR;
        const bDist = bMinR;
        if (wDist !== bDist) egAdj += (bDist - wDist) * 18;
      }
    }
  }

  score += egAdj;

  // Калиброванный детерминированный шум оценки (только для игроков 70–90 — ухудшает позиционное чутьё, не скорость!)
  if (curEvalNoiseCp > 0) {
    const h = ((curZHi ^ curZLo ^ curNoiseSeed) * 2654435761) | 0;
    const jitter = (h % (curEvalNoiseCp * 2 + 1)) - curEvalNoiseCp;
    score += jitter;
  }

  const tempo = phase > 10 ? 10 : 7;
  const finalSc = turn === 0 ? (score + tempo) : (-score + tempo);

  evalKeyHi[eIdx] = curZHi;
  evalKeyLo[eIdx] = curZLo;
  evalVal[eIdx] = finalSc;
  evalStyleTag[eIdx] = curEvalTag;
  return finalSc;
}

// Детальный разбор оценки (вызывается ОДИН раз в корне для UI анализа)
function evaluateDetailed(turn) {
  const wMen = popcnt32(bbWM), wKings = popcnt32(bbWK);
  const bMen = popcnt32(bbBM), bKings = popcnt32(bbBK);
  let phase = wMen + bMen + ((wKings + bKings) << 1);
  if (phase > 24) phase = 24;
  const wPhase = 24 - phase;
  const matMg = (wMen - bMen) * 100 + (wKings - bKings) * 350;
  const matEg = (wMen - bMen) * 115 + (wKings - bKings) * 400;
  const material = ((matMg * phase + matEg * wPhase) / 24) | 0;
  const pst = (((curMatPstMg - matMg) * phase + (curMatPstEg - matEg) * wPhase) / 24) | 0;

  const prevTag = curEvalTag, prevNoise = curEvalNoiseCp, prevStyle = curStyle;
  curEvalNoiseCp = 0; curStyle = "standard"; curEvalTag = 1;
  const raw = evaluateFast(0);
  curEvalTag = prevTag; curEvalNoiseCp = prevNoise; curStyle = prevStyle;

  return {
    total: raw,
    material,
    pst,
    backRank: 0,
    structure: 0,
    centerBinds: 0,
    mobility: raw - material - pst,
    passed: 0,
    endgame: 0,
    phase
  };
}

// ============================================================================
// СОРТИРОВКА ХОДОВ И МОЩНЫЙ ПОИСК v4 (PVS + PROBCUT + IMPROVING + LMR + EXT)
// ============================================================================
function scoreMoves(base, cnt, turn, ply, ttFT, ttCap, prevFT) {
  const k1 = killer1[ply];
  const k2 = killer2[ply];
  const cm = prevFT >= 0 ? counterMove[(turn << 10) | prevFT] : 0;
  const hOff = turn << 10;

  for (let i = 0; i < cnt; i++) {
    const idx = base + i;
    const ft = (mvFrom[idx] << 5) | mvTo[idx] | (mvPromo[idx] << 10);
    const cap = mvCapMask[idx];
    if (ft === ttFT && cap === ttCap) {
      mvScore[idx] = 10000000;
    } else if (cap !== 0) {
      mvScore[idx] = 1000000 + mvCapVal[idx] * 24 + mvCapCnt[idx] * 600 + mvPromo[idx] * 2800;
    } else if (mvPromo[idx]) {
      mvScore[idx] = 500000;
    } else {
      const ft10 = ft & 1023;
      if (ft10 === k1) mvScore[idx] = 200000;
      else if (ft10 === k2) mvScore[idx] = 190000;
      else if (ft10 === cm) mvScore[idx] = 150000;
      else {
        const to = mvTo[idx];
        const posHint = turn === 0 ? PST_MAN_MG[to] : PST_MAN_MG[31 - to];
        mvScore[idx] = historyTbl[hOff | ft10] + posHint;
      }
    }
  }
}

function pickBestMove(base, startIdx, cnt) {
  let bestI = startIdx;
  let bestS = mvScore[base + startIdx];
  for (let i = startIdx + 1; i < cnt; i++) {
    const s = mvScore[base + i];
    if (s > bestS) { bestS = s; bestI = i; }
  }
  if (bestI !== startIdx) {
    const a = base + startIdx, b = base + bestI;
    let t;
    t = mvFrom[a]; mvFrom[a] = mvFrom[b]; mvFrom[b] = t;
    t = mvTo[a]; mvTo[a] = mvTo[b]; mvTo[b] = t;
    t = mvCapMask[a]; mvCapMask[a] = mvCapMask[b]; mvCapMask[b] = t;
    t = mvPromo[a]; mvPromo[a] = mvPromo[b]; mvPromo[b] = t;
    t = mvCapCnt[a]; mvCapCnt[a] = mvCapCnt[b]; mvCapCnt[b] = t;
    t = mvCapVal[a]; mvCapVal[a] = mvCapVal[b]; mvCapVal[b] = t;
    t = mvScore[a]; mvScore[a] = mvScore[b]; mvScore[b] = t;
  }
}

function isRepetition(ply) {
  const end = gameHistLen + ply;
  for (let i = end - 2; i >= 0; i -= 2) {
    if (pathHi[i] === curZHi && pathLo[i] === curZLo) return true;
  }
  return false;
}

function scoreToTT(sc, ply) {
  if (sc > WIN_THRESH) return sc + ply;
  if (sc < -WIN_THRESH) return sc - ply;
  return sc;
}
function scoreFromTT(sc, ply) {
  if (sc > WIN_THRESH) return sc - ply;
  if (sc < -WIN_THRESH) return sc + ply;
  return sc;
}

function storeTT(bIdx, depth, flag, score, ply, bestFT, bestCap) {
  const storedScore = scoreToTT(score, ply);
  let writeSlot = bIdx;
  if (ttKeyHi[bIdx] === curZHi && ttKeyLo[bIdx] === curZLo) {
    if (depth < ttDepth[bIdx] && ttAge[bIdx] === searchAge && flag !== EXACT) return;
    writeSlot = bIdx;
  } else if (ttKeyHi[bIdx + 1] === curZHi && ttKeyLo[bIdx + 1] === curZLo) {
    if (depth < ttDepth[bIdx + 1] && ttAge[bIdx + 1] === searchAge && flag !== EXACT) return;
    writeSlot = bIdx + 1;
  } else if (ttFlag[bIdx] === 0 || ttAge[bIdx] !== searchAge || depth >= ttDepth[bIdx]) {
    ttKeyHi[bIdx + 1] = ttKeyHi[bIdx];
    ttKeyLo[bIdx + 1] = ttKeyLo[bIdx];
    ttDepth[bIdx + 1] = ttDepth[bIdx];
    ttFlag[bIdx + 1] = ttFlag[bIdx];
    ttAge[bIdx + 1] = ttAge[bIdx];
    ttScore[bIdx + 1] = ttScore[bIdx];
    ttBestFT[bIdx + 1] = ttBestFT[bIdx];
    ttBestCap[bIdx + 1] = ttBestCap[bIdx];
    writeSlot = bIdx;
  } else {
    writeSlot = bIdx + 1;
  }
  ttKeyHi[writeSlot] = curZHi;
  ttKeyLo[writeSlot] = curZLo;
  ttDepth[writeSlot] = depth;
  ttFlag[writeSlot] = flag;
  ttAge[writeSlot] = searchAge;
  ttScore[writeSlot] = storedScore;
  ttBestFT[writeSlot] = bestFT;
  ttBestCap[writeSlot] = bestCap;
}

// Форсированный поиск взятий + тихих превращений в дамки (сверхбыстрый путь без лишних вызовов)
function quiescence(turn, alpha, beta, ply, qDepth) {
  nodes++;
  if ((nodes & 4095) === 0 && performance.now() >= stopTime) { aborted = true; return 0; }
  if (ply >= MAX_PLY - 2) return evaluateFast(turn);

  // Сверхбыстрый выход: если нет бьющих шашек и нет своих дамок — взятий гарантированно нет!
  const ownKings = turn === 0 ? bbWK : bbBK;
  if (getManCapturers(turn) === 0 && (ownKings === 0 || !hasAnyCapture(turn))) {
    const standPat = evaluateFast(turn);
    if (standPat >= beta || qDepth >= 2) return standPat;
    // Проверка тихого превращения в дамку на горизонте (устраняет эффект горизонта!)
    if (!hasImminentPromo(turn)) return standPat;
    const promoCnt = genQuietPromos(ply, turn);
    if (promoCnt === 0) return standPat;
    const base = ply * MV_STRIDE;
    let best = standPat;
    if (standPat > alpha) alpha = standPat;
    for (let i = 0; i < promoCnt; i++) {
      makeMove(ply, base + i);
      const sc = -quiescence(turn ^ 1, -beta, -alpha, ply + 1, qDepth + 1);
      unmakeMove(ply);
      if (aborted) return 0;
      if (sc > best) best = sc;
      if (sc > alpha) alpha = sc;
      if (alpha >= beta) break;
    }
    return best;
  }

  if (qDepth >= 28) return evaluateFast(turn);

  // Быстрая проба TT в дереве взятий (не замусориваем TT записями глубины 0)
  const bIdx = ((curZLo ^ curZHi) & TT_MASK) << 1;
  let hitSlot = -1;
  if (ttKeyHi[bIdx] === curZHi && ttKeyLo[bIdx] === curZLo && ttFlag[bIdx] !== 0) hitSlot = bIdx;
  else if (ttKeyHi[bIdx + 1] === curZHi && ttKeyLo[bIdx + 1] === curZLo && ttFlag[bIdx + 1] !== 0) hitSlot = bIdx + 1;
  if (hitSlot >= 0 && ttDepth[hitSlot] >= 0) {
    const f = ttFlag[hitSlot];
    const sc = scoreFromTT(ttScore[hitSlot], ply);
    if (f === EXACT) return sc;
    if (f === LOWER && sc >= beta) return sc;
    if (f === UPPER && sc <= alpha) return sc;
  }

  const capCnt = genCapturesOnly(ply, turn);
  if (capCnt === 0) return evaluateFast(turn);
  const base = ply * MV_STRIDE;

  if (capCnt > 1) {
    for (let i = 0; i < capCnt; i++) {
      const idx = base + i;
      mvScore[idx] = mvCapVal[idx] * 24 + mvPromo[idx] * 2800;
    }
  }

  let best = -INF;
  for (let i = 0; i < capCnt; i++) {
    if (capCnt > 1) pickBestMove(base, i, capCnt);
    const mvIdx = base + i;
    makeMove(ply, mvIdx);
    const sc = -quiescence(turn ^ 1, -beta, -alpha, ply + 1, qDepth + 1);
    unmakeMove(ply);
    if (aborted) return 0;
    if (sc > best) best = sc;
    if (sc > alpha) alpha = sc;
    if (alpha >= beta) break;
  }
  return best;
}

// Основной поиск v4.1: высокоскоростной PVS + тактически безопасные RFP/Razoring/LMP/LMR + продления жертв
function alphabeta(turn, depth, alpha, beta, ply, prevFT, extLeft) {
  nodes++;
  if ((nodes & 4095) === 0 && performance.now() >= stopTime) { aborted = true; return 0; }

  if (ply > 0 && isRepetition(ply)) {
    return curContempt === 0 ? 0 : ((ply & 1) ? curContempt : -curContempt);
  }
  if (ply >= MAX_PLY - 2) return evaluateFast(turn);
  if (depth <= 0) return quiescence(turn, alpha, beta, ply, 0);

  const isPV = (beta - alpha) > 1;
  const origAlpha = alpha;

  // 1. Проба 2-слотовой TT (2M записей)
  const bIdx = ((curZLo ^ curZHi) & TT_MASK) << 1;
  let ttFT = 0, ttCap = -1;
  let hitSlot = -1;
  if (ttKeyHi[bIdx] === curZHi && ttKeyLo[bIdx] === curZLo && ttFlag[bIdx] !== 0) hitSlot = bIdx;
  else if (ttKeyHi[bIdx + 1] === curZHi && ttKeyLo[bIdx + 1] === curZLo && ttFlag[bIdx + 1] !== 0) hitSlot = bIdx + 1;

  if (hitSlot >= 0) {
    ttFT = ttBestFT[hitSlot];
    ttCap = ttBestCap[hitSlot];
    if (!isPV && ttDepth[hitSlot] >= depth) {
      ttHits++;
      const f = ttFlag[hitSlot];
      const sc = scoreFromTT(ttScore[hitSlot], ply);
      if (f === EXACT) return sc;
      if (f === LOWER && sc > alpha) alpha = sc;
      else if (f === UPPER && sc < beta) beta = sc;
      if (alpha >= beta) return sc;
    }
  }

  // 2. Генерация ходов (19M/s — сразу знаем, есть ли взятия!)
  const cnt = genMoves(ply, turn);
  if (cnt === 0) return -WIN_SCORE + ply;
  const base = ply * MV_STRIDE;
  const isCaptureNode = mvCapMask[base] !== 0;

  // 3. Тактически безопасные RFP и Razoring (ТОЛЬКО на тихих non-PV листьях depth <= 2!)
  let staticEval = -INF;
  if (!isPV && !isCaptureNode && depth <= 2 && Math.abs(beta) < WIN_THRESH && Math.abs(alpha) < WIN_THRESH) {
    staticEval = evaluateFast(turn);
    if (!hasImminentPromo(turn ^ 1)) {
      const margin = depth === 1 ? 250 : 460;
      if (staticEval - margin >= beta) return staticEval;
    }
    if (depth === 1 && staticEval + 275 <= alpha && !hasImminentPromo(turn)) {
      return quiescence(turn, alpha, beta, ply, 0);
    }
  }

  // 4. Тактические продления: единственный ответ и узкие форсированные взятия
  let ext = 0;
  if (extLeft > 0) {
    if (cnt === 1) ext = 1;
    else if (isCaptureNode && cnt <= 2 && depth <= 4) ext = 1;
  }
  const effDepth = depth + ext;
  const nextExtLeft = extLeft - ext;

  // 5. Internal Iterative Deepening на PV-узлах без TT-хода
  if (isPV && ttFT === 0 && effDepth >= 6) {
    alphabeta(turn, effDepth - 3, alpha, beta, ply, prevFT, 0);
    if (aborted) return 0;
    if (ttKeyHi[bIdx] === curZHi && ttKeyLo[bIdx] === curZLo && ttFlag[bIdx] !== 0) {
      ttFT = ttBestFT[bIdx]; ttCap = ttBestCap[bIdx];
    } else if (ttKeyHi[bIdx + 1] === curZHi && ttKeyLo[bIdx + 1] === curZLo && ttFlag[bIdx + 1] !== 0) {
      ttFT = ttBestFT[bIdx + 1]; ttCap = ttBestCap[bIdx + 1];
    }
  }

  pathHi[gameHistLen + ply] = curZHi;
  pathLo[gameHistLen + ply] = curZLo;

  scoreMoves(base, cnt, turn, ply, ttFT, ttCap, prevFT);

  let bestScore = -INF;
  let bestFT = 0;
  let bestCap = 0;
  const hOff = turn << 10;
  const qBase = ply << 6;
  let qTriedCnt = 0;
  const canFutility = !isPV && !isCaptureNode && effDepth === 1 && staticEval !== -INF && staticEval + 235 <= alpha;
  const sacExtDepthMax = curStyle === "belosheev" ? 5 : 3;

  for (let i = 0; i < cnt; i++) {
    pickBestMove(base, i, cnt);
    const mvIdx = base + i;
    const isCap = mvCapMask[mvIdx] !== 0;
    const isPromo = mvPromo[mvIdx] !== 0;
    const toSq = mvTo[mvIdx];
    const isNearPromo = !isCap && ((turn === 0 && toSq >= 24) || (turn === 1 && toSq <= 7));
    const ft10 = (mvFrom[mvIdx] << 5) | toSq;
    const ftFull = ft10 | (isPromo << 10);
    const hScore = historyTbl[hOff | ft10];

    makeMove(ply, mvIdx);

    // Проверяем, вынуждает ли тихий ход соперника к взятию (жертва / тактический удар!)
    const forcesOppCap = !isCap && hasAnyCapture(turn ^ 1);

    // Тактически безопасный Futility / LMP только на горизонте (effDepth === 1)
    if (i > 0 && !isCap && !isPromo && !isNearPromo && !forcesOppCap && mvScore[mvIdx] < 150000) {
      if (canFutility) {
        unmakeMove(ply);
        continue;
      }
      if (!isPV && effDepth === 1 && i >= 11 && hScore <= 0) {
        unmakeMove(ply);
        continue;
      }
    }

    let moveExt = 0;
    if (nextExtLeft > 0) {
      if (isPromo && !isCap && effDepth <= 4) moveExt = 1;
      else if (forcesOppCap && effDepth <= sacExtDepthMax && (isPV || (curStyle === "belosheev" && i === 0))) moveExt = 1;
    }
    const childDepth = effDepth - 1 + moveExt;

    let score;
    if (i === 0) {
      score = -alphabeta(turn ^ 1, childDepth, -beta, -alpha, ply + 1, ft10, nextExtLeft - moveExt);
    } else {
      // Настроенный под шашки безопасный LMR (не редуцируем жертвы, прорывы, киллеры и взятия!)
      let reduction = 0;
      if (effDepth >= 3 && i >= 3 && !isCap && !isPromo && !isNearPromo && !forcesOppCap && mvScore[mvIdx] < 150000) {
        const dIdx = effDepth < 63 ? effDepth : 63;
        const mIdx = i < 63 ? i : 63;
        reduction = LMR_TABLE[(dIdx << 6) | mIdx];
        if (isPV) reduction = Math.max(0, reduction - 1);
        if (hScore > 2500 && reduction > 1) reduction--;
        else if (!isPV && hScore < -1200 && effDepth >= 5) reduction++;
        if (reduction >= childDepth) reduction = Math.max(0, childDepth - 1);
      }
      const redDepth = Math.max(0, childDepth - reduction);
      score = -alphabeta(turn ^ 1, redDepth, -alpha - 1, -alpha, ply + 1, ft10, nextExtLeft - moveExt);
      if (!aborted && score > alpha && reduction > 0) {
        score = -alphabeta(turn ^ 1, childDepth, -alpha - 1, -alpha, ply + 1, ft10, nextExtLeft - moveExt);
      }
      if (!aborted && score > alpha && score < beta) {
        score = -alphabeta(turn ^ 1, childDepth, -beta, -alpha, ply + 1, ft10, nextExtLeft - moveExt);
      }
    }
    unmakeMove(ply);

    if (aborted) return 0;

    if (score > bestScore) {
      bestScore = score;
      bestFT = ftFull;
      bestCap = mvCapMask[mvIdx];
    }
    if (score > alpha) {
      alpha = score;
      if (alpha >= beta) {
        if (!isCap) {
          if (killer1[ply] !== ft10) {
            killer2[ply] = killer1[ply];
            killer1[ply] = ft10;
          }
          const bonus = effDepth * effDepth;
          const hk = hOff | ft10;
          historyTbl[hk] = Math.min(120000, historyTbl[hk] + bonus);
          const malus = (bonus >> 1) + 1;
          for (let q = 0; q < qTriedCnt; q++) {
            const qk = hOff | quietTried[qBase + q];
            historyTbl[qk] = Math.max(-60000, historyTbl[qk] - malus);
          }
          if (prevFT >= 0) counterMove[(turn << 10) | prevFT] = ft10;
        }
        break;
      }
    }
    if (!isCap && qTriedCnt < 64) {
      quietTried[qBase + qTriedCnt++] = ft10;
    }
  }

  const flag = bestScore <= origAlpha ? UPPER : (bestScore >= beta ? LOWER : EXACT);
  storeTT(bIdx, effDepth, flag, bestScore, ply, bestFT, bestCap);
  return bestScore;
}

function extractPVFromArray(tmpB, startTurn, maxLen = 18) {
  const pv = [];
  let turn = startTurn;
  const seen = new Set();
  for (let i = 0; i < maxLen; i++) {
    const [hi, lo] = computeHashOf(tmpB, turn);
    const sig = hi + ":" + lo;
    if (seen.has(sig)) break;
    seen.add(sig);
    const bIdx = ((lo ^ hi) & TT_MASK) << 1;
    let slot = -1;
    if (ttKeyHi[bIdx] === hi && ttKeyLo[bIdx] === lo && ttFlag[bIdx] !== 0) slot = bIdx;
    else if (ttKeyHi[bIdx + 1] === hi && ttKeyLo[bIdx + 1] === lo && ttFlag[bIdx + 1] !== 0) slot = bIdx + 1;
    if (slot < 0) break;
    const ft = ttBestFT[slot];
    const cap = ttBestCap[slot];
    const moves = genDetailedMoves(tmpB, turn);
    const mv = moves.find((m) => m.ftKey === ft && m.capMask === cap);
    if (!mv) break;
    pv.push({ notation: mv.notation, pathSq: mv.pathSq });
    const pc = tmpB[mv.from];
    tmpB[mv.from] = EMPTY;
    let cm = mv.capMask;
    while (cm !== 0) {
      const lsb = cm & -cm;
      tmpB[31 - Math.clz32(lsb)] = EMPTY;
      cm ^= lsb;
    }
    tmpB[mv.to] = mv.promotes ? (pc << 1) : pc;
    turn ^= 1;
  }
  return pv;
}

function extractPV(board64, turnStr, maxLen = 18) {
  const tmpB = new Uint8Array(32);
  for (let sq = 0; sq < 32; sq++) {
    const p = board64[(SQ32_R[sq] << 3) | SQ32_C[sq]];
    if (p === "w") tmpB[sq] = WM;
    else if (p === "W") tmpB[sq] = WK;
    else if (p === "b") tmpB[sq] = BM;
    else if (p === "B") tmpB[sq] = BK;
  }
  return extractPVFromArray(tmpB, turnStr === "b" ? 1 : 0, maxLen);
}

function extractPVAfterMove(rootB, turn, mv, maxLen = 12) {
  const tmpB = rootB.slice();
  const pc = tmpB[mv.from];
  tmpB[mv.from] = EMPTY;
  let cm = mv.capMask;
  while (cm !== 0) {
    const lsb = cm & -cm;
    tmpB[31 - Math.clz32(lsb)] = EMPTY;
    cm ^= lsb;
  }
  tmpB[mv.to] = mv.promotes ? (pc << 1) : pc;
  const tail = extractPVFromArray(tmpB, turn ^ 1, maxLen - 1);
  return [{ notation: mv.notation, pathSq: mv.pathSq }, ...tail];
}

function loadHistory(historyList) {
  gameHistLen = 0;
  if (!Array.isArray(historyList) || historyList.length === 0) return;
  const tmpB = new Uint8Array(32);
  const start = Math.max(0, historyList.length - 400);
  for (let i = start; i < historyList.length; i++) {
    const item = historyList[i];
    if (!item || !item.board) continue;
    tmpB.fill(0);
    for (let sq = 0; sq < 32; sq++) {
      const p = item.board[(SQ32_R[sq] << 3) | SQ32_C[sq]];
      if (p === "w") tmpB[sq] = WM;
      else if (p === "W") tmpB[sq] = WK;
      else if (p === "b") tmpB[sq] = BM;
      else if (p === "B") tmpB[sq] = BK;
    }
    const [hi, lo] = computeHashOf(tmpB, item.turn === "b" ? 1 : 0);
    pathHi[gameHistLen] = hi;
    pathLo[gameHistLen] = lo;
    gameHistLen++;
  }
}

function decayHeuristics() {
  for (let i = 0; i < historyTbl.length; i++) historyTbl[i] >>= 2;
  killer1.fill(0);
  killer2.fill(0);
}

function computeMoveSharpness(m, turn, pv) {
  let sharp = 0;
  mvFrom[0] = m.from; mvTo[0] = m.to; mvCapMask[0] = m.capMask;
  mvPromo[0] = m.promotes; mvCapCnt[0] = m.capCount;
  makeMove(0, 0);
  const forcesCap = !m.isCapture && hasAnyCapture(turn ^ 1);
  unmakeMove(0);

  if (forcesCap) sharp += 42;
  if (m.isCapture) sharp += 16 + m.capCount * 6;
  if (m.promotes) sharp += 24;
  if ((1 << m.to) & BB_CENTER_CORE) sharp += 12;
  const r = SQ32_R[m.to];
  if (turn === 0 && r >= 4) sharp += 10;
  else if (turn === 1 && r <= 3) sharp += 10;
  if (Array.isArray(pv) && pv.slice(1, 7).some((x) => x.notation && x.notation.includes(":"))) {
    sharp += 14;
  }
  return sharp;
}

function configureEvalStyle(style, evalNoiseCp) {
  curStyle = style || "standard";
  curEvalNoiseCp = Math.max(0, evalNoiseCp | 0);
  if (curEvalNoiseCp > 0) {
    // Каждый ход с шумом получает собственный уникальный тег и сид, чтобы не загрязнять eval-кэш
    curNoiseSeed = ((Math.random() * 0x7FFFFFFF) | 0) ^ (searchAge * 0x9E3779B1);
    curEvalTag = (searchAge % 200) + 10;
  } else {
    curNoiseSeed = 0;
    curEvalTag = curStyle === "belosheev" ? 2 : 1;
  }
}

function runSearch(board64, turnStr, maxDepth, timeLimitMs, useBook = false, historyList = null, extra = {}) {
  const t0 = performance.now();
  const style = extra.style || "standard";
  curContempt = typeof extra.contempt === "number" ? extra.contempt : 0;
  const adaptiveTime = Boolean(extra.adaptiveTime);
  const softLimitMs = Math.max(80, extra.softLimitMs || timeLimitMs);
  const hardLimitMs = Math.max(softLimitMs, extra.hardLimitMs || timeLimitMs);
  const sharpMarginCp = typeof extra.sharpMarginCp === "number" ? extra.sharpMarginCp : 0;
  const skillNoiseCp = typeof extra.skillNoiseCp === "number" ? extra.skillNoiseCp : 0;
  const pickTop = typeof extra.pickTop === "number" ? Math.max(1, extra.pickTop) : 1;
  const evalNoiseCp = typeof extra.evalNoiseCp === "number" ? extra.evalNoiseCp : 0;
  const easyFastFactor = typeof extra.easyFastFactor === "number" ? extra.easyFastFactor : 0.40;

  loadHistory(historyList);
  const turn = loadBoard64(board64, turnStr);
  const rootB = B.slice();
  const legalDetailed = genDetailedMoves(rootB.slice(), turn);
  const bookInfo = getBookInfo(curZHi, curZLo);
  const evalBreakdown = evaluateDetailed(turn);

  if (legalDetailed.length === 0) {
    return { bestMove: null, score: -WIN_SCORE, pv: [], depth: 0, nodes: 1, ttHits: 0, openingName: bookInfo.openingName, evalBreakdown, elapsedMs: 0 };
  }

  if (useBook) {
    const bookHit = probeBook(curZHi, curZLo, legalDetailed);
    if (bookHit) {
      return {
        bestMove: bookHit.mv,
        score: 0,
        pv: [{ notation: bookHit.mv.notation, pathSq: bookHit.mv.pathSq }],
        depth: 0,
        nodes: 1,
        ttHits: 0,
        fromBook: true,
        complexity: "easy",
        openingName: bookHit.name || bookInfo.openingName,
        evalBreakdown,
        elapsedMs: Math.round(performance.now() - t0)
      };
    }
  }

  searchAge = (searchAge + 1) & 255;
  if (searchAge === 0) searchAge = 1;
  configureEvalStyle(style, evalNoiseCp);
  decayHeuristics();

  const isSingleMove = legalDetailed.length === 1;
  const effectiveHard = isSingleMove ? Math.min(hardLimitMs, 180) : hardLimitMs;
  stopTime = t0 + effectiveHard;
  nodes = 0; ttHits = 0; aborted = false;

  const rootMoves = legalDetailed.map((m) => ({ mv: m, score: -INF, exactScore: -INF, iterExact: -INF }));
  let bestMove = legalDetailed[0];
  let bestScore = 0;
  let bestPV = [{ notation: bestMove.notation, pathSq: bestMove.pathSq }];
  let depthReached = 0;
  const capDepth = Math.min(maxDepth, 48);

  // Для игроков с шумом (70–90) или стилем Белошеева — проверяем кандидатов в окне
  const candidateMargin = Math.max(sharpMarginCp, skillNoiseCp);
  const maxExtBudget = (style === "proga" || style === "mikhalchenko" || style === "belosheev") ? 10 : (maxDepth >= 12 ? 7 : 5);

  let prevIterBestNota = "";
  let prevIterScore = 0;
  let stableStreak = 0;
  let bestChanges = 0;
  let lastChangeDepth = 0;
  let hasCloseCompetitor = false;
  const hasCaptureAtRoot = legalDetailed[0].isCapture;

  for (let d = 1; d <= capDepth; d++) {
    let delta = style === "proga" ? 24 : 36;
    let alpha = (d >= 4 && Math.abs(bestScore) < WIN_THRESH) ? bestScore - delta : -INF;
    let beta  = (d >= 4 && Math.abs(bestScore) < WIN_THRESH) ? bestScore + delta : INF;

    let iterScore = -INF;
    let iterBest = rootMoves[0].mv;
    let completed = false;
    let iterHadClose = false;

    while (true) {
      let a = alpha, b = beta;
      let curBestScore = -INF;
      let curBestIdx = 0;
      let firstDone = false;
      iterHadClose = false;
      for (let k = 0; k < rootMoves.length; k++) rootMoves[k].iterExact = -INF;

      pathHi[gameHistLen] = curZHi;
      pathLo[gameHistLen] = curZLo;

      for (let i = 0; i < rootMoves.length; i++) {
        const m = rootMoves[i].mv;
        mvFrom[0] = m.from; mvTo[0] = m.to; mvCapMask[0] = m.capMask;
        mvPromo[0] = m.promotes; mvCapCnt[0] = m.capCount;
        const ft10 = (m.from << 5) | m.to;

        makeMove(0, 0);
        let sc;
        if (i === 0) {
          sc = -alphabeta(turn ^ 1, d - 1, -b, -a, 1, ft10, maxExtBudget);
        } else {
          // Проверяем близких конкурентов (для стиля Белошеева, калибровки 70–90 или адаптивного времени)
          const wantCandidateWindow = candidateMargin > 0 && d >= Math.max(4, Math.min(capDepth - 1, 5)) && i <= Math.max(5, pickTop + 1) && Math.abs(a) < WIN_THRESH;
          const wantTimeProbe = !wantCandidateWindow && adaptiveTime && (d === 7 || d === 8 || d === 10 || d === capDepth) && i <= 3 && Math.abs(a) < WIN_THRESH;
          const marginProbe = wantCandidateWindow ? (candidateMargin + 2) : (wantTimeProbe ? 32 : 0);
          const probeAlpha = marginProbe > 0 ? (a - marginProbe) : a;
          sc = -alphabeta(turn ^ 1, d - 1, -probeAlpha - 1, -probeAlpha, 1, ft10, maxExtBudget);
          if (!aborted && sc > probeAlpha) {
            if (marginProbe > 0 && sc <= a) iterHadClose = true;
            if (wantCandidateWindow || sc > a) {
              if (sc < b) {
                sc = -alphabeta(turn ^ 1, d - 1, -b, -probeAlpha, 1, ft10, maxExtBudget);
              }
            }
          }
        }
        unmakeMove(0);

        if (aborted) break;
        if (i === 0) firstDone = true;
        rootMoves[i].score = sc;
        if (i === 0 || (candidateMargin > 0 && sc > a - candidateMargin - 2)) {
          rootMoves[i].iterExact = sc;
        }

        if (sc > curBestScore) {
          curBestScore = sc;
          curBestIdx = i;
        }
        if (sc > a) {
          a = sc;
          if (i > 0 && sc < b) { bestMove = m; bestScore = sc; }
        }
        if (a >= b) break;
      }

      if (aborted) {
        if (firstDone && curBestIdx > 0 && curBestScore > bestScore && curBestScore < beta) {
          bestMove = rootMoves[curBestIdx].mv;
          bestScore = curBestScore;
        }
        break;
      }

      if (curBestScore <= alpha) {
        alpha = Math.max(-INF, alpha - delta);
        delta = delta < 500 ? delta * 3 : INF;
        continue;
      }
      if (curBestScore >= beta) {
        beta = Math.min(INF, beta + delta);
        delta = delta < 500 ? delta * 3 : INF;
        if (curBestIdx > 0) {
          const chosen = rootMoves.splice(curBestIdx, 1)[0];
          rootMoves.unshift(chosen);
        }
        continue;
      }

      iterScore = curBestScore;
      iterBest = rootMoves[curBestIdx].mv;
      for (let k = 0; k < rootMoves.length; k++) {
        rootMoves[k].exactScore = rootMoves[k].iterExact;
      }
      if (curBestIdx > 0) {
        const chosen = rootMoves.splice(curBestIdx, 1)[0];
        rootMoves.unshift(chosen);
      }
      completed = true;
      break;
    }

    if (!completed) break;

    const scoreDrop = d >= 4 ? (prevIterScore - iterScore) : 0;
    if (d >= 2) {
      if (iterBest.notation === prevIterBestNota) {
        stableStreak++;
      } else {
        if (d >= 5) { bestChanges++; lastChangeDepth = d; }
        stableStreak = 0;
      }
    }
    if (d === 7 || d === 8 || d === 10 || d === capDepth) {
      if (iterHadClose) hasCloseCompetitor = true;
    }
    prevIterBestNota = iterBest.notation;
    prevIterScore = iterScore;

    depthReached = d;
    bestScore = iterScore;
    bestMove = iterBest;

    const bIdx = ((curZLo ^ curZHi) & TT_MASK) << 1;
    storeTT(bIdx, d, EXACT, bestScore, 0, bestMove.ftKey, bestMove.capMask);

    const pv = extractPV(board64, turnStr, 18);
    if (pv.length > 0 && pv[0].notation === bestMove.notation) bestPV = pv;
    else bestPV = [{ notation: bestMove.notation, pathSq: bestMove.pathSq }];

    const elapsed = performance.now() - t0;
    if (Math.abs(bestScore) >= WIN_THRESH && d >= 6) break;
    if (isSingleMove && d >= 6) break;

    // Умное управление временем: НИКОГДА не выходим слишком рано у сильных уровней!
    if (style === "proga") {
      // Прога (100) всегда докручивает минимум до softLimitMs (а в сложных позициях — до hardLimitMs!)
      const isComplex = lastChangeDepth >= d - 2 || scoreDrop >= 18 || hasCloseCompetitor;
      const targetMs = isComplex ? Math.min(effectiveHard, softLimitMs * 1.95) : softLimitMs;
      if (d >= 11 && elapsed >= targetMs * 0.88) break;
    } else if (adaptiveTime && d >= 9) {
      const recentlyChanged = lastChangeDepth >= d - 2;
      let targetMs = softLimitMs;

      // Очевидная позиция — только после depth >= 10 и при явном отсутствии конкурентов!
      const isEasyPos = (d >= 10 && !recentlyChanged && !hasCloseCompetitor && stableStreak >= 6 && scoreDrop <= 8)
        || (legalDetailed.length === 2 && d >= 10 && !recentlyChanged && stableStreak >= 5 && !hasCloseCompetitor);

      if (isEasyPos) {
        targetMs = Math.max(240, softLimitMs * easyFastFactor);
      } else {
        let mult = 0.95;
        if (recentlyChanged) mult = 1.95;
        else if (bestChanges >= 2) mult = 1.70;
        else if (bestChanges === 1) mult = 1.38;
        if (scoreDrop >= 18) mult *= 1.50;
        if (hasCloseCompetitor && legalDetailed.length >= 3) mult *= 1.35;
        if (hasCaptureAtRoot && legalDetailed.length >= 2) mult *= 1.25;
        if (style === "mikhalchenko" && (recentlyChanged || scoreDrop >= 18 || hasCloseCompetitor)) {
          mult *= 1.25;
        }
        targetMs = Math.min(effectiveHard, Math.max(softLimitMs * 0.78, softLimitMs * mult));
      }
      if (elapsed >= targetMs * 0.88) break;
    } else if (!adaptiveTime) {
      if (elapsed > effectiveHard * 0.88) break;
    }
  }

  let complexityTag = "normal";
  if (isSingleMove || (!hasCloseCompetitor && stableStreak >= 5 && lastChangeDepth < depthReached - 2 && !hasCaptureAtRoot)) {
    complexityTag = "easy";
  } else if (lastChangeDepth >= depthReached - 2 || hasCloseCompetitor || bestChanges >= 2 || hasCaptureAtRoot) {
    complexityTag = "complex";
  }

  // Выбор хода для С. Белошеева (острый стиль — только среди сильных продолжений в пределах sharpMarginCp)
  if (style === "belosheev" && sharpMarginCp > 0 && legalDetailed.length > 1 && Math.abs(bestScore) < WIN_THRESH && depthReached >= 6) {
    let bestChoice = bestMove;
    let bestChoiceScore = bestScore;
    let bestRankMetric = bestScore + computeMoveSharpness(bestMove, turn, bestPV) * 0.45;

    for (let i = 1; i < rootMoves.length; i++) {
      const rm = rootMoves[i];
      if (rm.exactScore >= bestScore - sharpMarginCp && rm.exactScore <= bestScore + 4) {
        const candPV = extractPVAfterMove(rootB, turn, rm.mv, 8);
        const metric = rm.exactScore + computeMoveSharpness(rm.mv, turn, candPV) * 0.45;
        if (metric > bestRankMetric + 3) {
          bestRankMetric = metric;
          bestChoice = rm.mv;
          bestChoiceScore = rm.exactScore;
          bestPV = candPV;
        }
      }
    }
    bestMove = bestChoice;
    bestScore = bestChoiceScore;
  } else if (skillNoiseCp > 0 && pickTop > 1 && legalDetailed.length > 1 && Math.abs(bestScore) < WIN_THRESH) {
    // Калиброванный выбор для уровней 70–90: никогда не зевнёт простой выигрыш, но допускает человеческие неточности
    const effectiveNoise = Math.abs(bestScore) >= 220 ? Math.max(6, Math.floor(skillNoiseCp * 0.3)) : skillNoiseCp;
    const eligible = [];
    for (let i = 0; i < rootMoves.length; i++) {
      const rm = rootMoves[i];
      const sc = i === 0 ? bestScore : rm.exactScore;
      if (sc > -INF + 100 && (bestScore - sc) <= effectiveNoise) {
        eligible.push({ mv: rm.mv, score: sc, idx: i });
      }
    }
    eligible.sort((a, b) => b.score - a.score);
    const pool = eligible.slice(0, pickTop);
    if (pool.length > 1) {
      const weights = pool.map((c, idx) => Math.max(1, Math.round(100 / (1 + idx * 1.15 + Math.max(0, bestScore - c.score) / 28))));
      const sumW = weights.reduce((a, b) => a + b, 0);
      let r = Math.random() * sumW;
      let picked = pool[0];
      for (let i = 0; i < pool.length; i++) {
        r -= weights[i];
        if (r <= 0) { picked = pool[i]; break; }
      }
      if (picked.mv.notation !== bestMove.notation) {
        bestMove = picked.mv;
        bestScore = picked.score;
        bestPV = extractPVAfterMove(rootB, turn, bestMove, 10);
      }
    }
  }

  curStyle = "standard";
  curContempt = 0;
  curEvalNoiseCp = 0;
  curEvalTag = 1;

  return {
    bestMove,
    score: bestScore,
    pv: bestPV,
    depth: depthReached,
    nodes,
    ttHits,
    complexity: complexityTag,
    openingName: bookInfo.openingName,
    evalBreakdown,
    elapsedMs: Math.round(performance.now() - t0)
  };
}

// Multi-PV поиск комбинации
function runFindCombo(board64, turnStr, maxDepth, timeLimitMs) {
  const t0 = performance.now();
  loadHistory(null);
  const turn = loadBoard64(board64, turnStr);
  const legalDetailed = genDetailedMoves(B.slice(), turn);

  if (legalDetailed.length === 0) return { found: false, reason: "Нет легальных ходов" };
  if (legalDetailed.length === 1) {
    const r = runSearch(board64, turnStr, maxDepth, timeLimitMs, false, null);
    return {
      found: r.score >= 160,
      bestMove: r.bestMove,
      score: r.score,
      gap: 9999,
      pv: r.pv,
      depth: r.depth,
      nodes: r.nodes,
      elapsedMs: Math.round(performance.now() - t0)
    };
  }

  searchAge = (searchAge + 1) & 255;
  if (searchAge === 0) searchAge = 1;
  configureEvalStyle("standard", 0);
  decayHeuristics();
  stopTime = t0 + timeLimitMs;
  nodes = 0; ttHits = 0; aborted = false;

  const cands = legalDetailed.map((mv) => ({ mv, score: 0 }));
  let depthReached = 0;
  const capDepth = Math.min(maxDepth, 28);

  for (let d = 1; d <= capDepth; d++) {
    const scores = new Array(cands.length);
    let doneAll = true;
    let bestSc = -INF, secondSc = -INF;

    pathHi[0] = curZHi; pathLo[0] = curZLo;

    for (let i = 0; i < cands.length; i++) {
      const m = cands[i].mv;
      mvFrom[0] = m.from; mvTo[0] = m.to; mvCapMask[0] = m.capMask;
      mvPromo[0] = m.promotes; mvCapCnt[0] = m.capCount;
      const ft10 = (m.from << 5) | m.to;

      makeMove(0, 0);
      let sc;
      if (i < 2) {
        sc = -alphabeta(turn ^ 1, d - 1, -INF, INF, 1, ft10, 10);
      } else {
        const bound = secondSc;
        sc = -alphabeta(turn ^ 1, d - 1, -bound - 1, -bound, 1, ft10, 10);
        if (!aborted && sc > bound) {
          sc = -alphabeta(turn ^ 1, d - 1, -INF, -bound, 1, ft10, 10);
        }
      }
      unmakeMove(0);

      if (aborted) { doneAll = false; break; }
      scores[i] = sc;
      if (sc > bestSc) { secondSc = bestSc; bestSc = sc; }
      else if (sc > secondSc) { secondSc = sc; }
    }

    if (!doneAll) break;
    depthReached = d;
    for (let i = 0; i < cands.length; i++) cands[i].score = scores[i];
    cands.sort((a, b) => b.score - a.score);

    if ((performance.now() - t0) > timeLimitMs * 0.85) break;
  }

  const best = cands[0], second = cands[1];
  const bIdx = ((curZLo ^ curZHi) & TT_MASK) << 1;
  storeTT(bIdx, depthReached, EXACT, best.score, 0, best.mv.ftKey, best.mv.capMask);
  const pv = extractPV(board64, turnStr, 18);

  const gap = best.score - second.score;
  return {
    found: best.score >= 160 && gap >= 100,
    bestMove: best.mv,
    score: best.score,
    secondMove: second.mv,
    secondScore: second.score,
    gap,
    pv: (pv.length > 0 && pv[0].notation === best.mv.notation) ? pv : [{ notation: best.mv.notation, pathSq: best.mv.pathSq }],
    depth: depthReached,
    nodes,
    elapsedMs: Math.round(performance.now() - t0)
  };
}

// ============================================================================
// ПОТОКОВАЯ ОЦЕНКА ВСЕХ ЛЕГАЛЬНЫХ ХОДОВ (ALL-MOVES MULTI-PV ДЛЯ ВКЛАДКИ АНАЛИЗА)
// ============================================================================
function runAnalyzeAll(id, board64, turnStr, maxDepth, timeLimitMs, historyList = null) {
  const t0 = performance.now();
  loadHistory(historyList);
  const turn = loadBoard64(board64, turnStr);
  const rootB = B.slice();
  const legalDetailed = genDetailedMoves(rootB.slice(), turn);
  const bookInfo = getBookInfo(curZHi, curZLo);
  const bookSet = new Set(bookInfo.entries.map((x) => x.notation));
  const evalBreakdown = evaluateDetailed(turn);

  if (legalDetailed.length === 0) {
    return { moves: [], depth: 0, nodes: 1, openingName: bookInfo.openingName, evalBreakdown, elapsedMs: 0 };
  }

  searchAge = (searchAge + 1) & 255;
  if (searchAge === 0) searchAge = 1;
  configureEvalStyle("standard", 0);
  decayHeuristics();
  stopTime = t0 + timeLimitMs;
  nodes = 0; ttHits = 0; aborted = false;

  const cands = legalDetailed.map((mv) => ({
    mv,
    score: 0,
    pv: [{ notation: mv.notation, pathSq: mv.pathSq }],
    isBook: bookSet.has(mv.notation)
  }));

  let depthReached = 0;
  let lastEmit = t0;
  const capDepth = Math.min(maxDepth, 26);

  function buildPayload(isFinal) {
    const bestSc = cands[0].score;
    return {
      moves: cands.map((c, idx) => ({
        rank: idx + 1,
        notation: c.mv.notation,
        pathSq: c.mv.pathSq,
        score: c.score,
        whiteScore: turn === 0 ? c.score : -c.score,
        delta: c.score - bestSc,
        isBook: c.isBook,
        isCapture: c.mv.isCapture,
        pv: c.pv
      })),
      bestMove: cands[0].mv,
      score: cands[0].score,
      depth: depthReached,
      nodes,
      ttHits,
      openingName: bookInfo.openingName,
      evalBreakdown,
      elapsedMs: Math.round(performance.now() - t0),
      done: isFinal
    };
  }

  for (let d = 1; d <= capDepth; d++) {
    const scores = new Array(cands.length);
    let doneAll = true;
    pathHi[gameHistLen] = curZHi;
    pathLo[gameHistLen] = curZLo;

    for (let i = 0; i < cands.length; i++) {
      const m = cands[i].mv;
      mvFrom[0] = m.from; mvTo[0] = m.to; mvCapMask[0] = m.capMask;
      mvPromo[0] = m.promotes; mvCapCnt[0] = m.capCount;
      const ft10 = (m.from << 5) | m.to;

      makeMove(0, 0);
      let sc;
      if (d < 4 || Math.abs(cands[i].score) >= WIN_THRESH) {
        sc = -alphabeta(turn ^ 1, d - 1, -INF, INF, 1, ft10, 10);
      } else {
        let delta = 36;
        let lo = cands[i].score - delta;
        let hi = cands[i].score + delta;
        while (true) {
          sc = -alphabeta(turn ^ 1, d - 1, -hi, -lo, 1, ft10, 10);
          if (aborted) break;
          if (sc <= lo) {
            lo = Math.max(-INF, lo - delta);
            delta = delta < 500 ? delta * 3 : INF;
          } else if (sc >= hi) {
            hi = Math.min(INF, hi + delta);
            delta = delta < 500 ? delta * 3 : INF;
          } else {
            break;
          }
        }
      }
      unmakeMove(0);

      if (aborted) { doneAll = false; break; }
      scores[i] = sc;
    }

    if (!doneAll) break;
    depthReached = d;
    for (let i = 0; i < cands.length; i++) {
      cands[i].score = scores[i];
      cands[i].pv = extractPVAfterMove(rootB, turn, cands[i].mv, 10);
    }
    cands.sort((a, b) => b.score - a.score);

    const now = performance.now();
    if (d >= 4 && (now - lastEmit) >= 120 && id != null && typeof self.postMessage === "function") {
      lastEmit = now;
      self.postMessage({ id, cmd: "analyzeAll", partial: true, res: buildPayload(false) });
    }
    if ((now - t0) > timeLimitMs * 0.88) break;
  }

  return buildPayload(true);
}

self.onmessage = function(e) {
  const {
    id, cmd, board, turn,
    maxDepth = 24, timeLimitMs = 1200, useBook = false, history = null,
    softLimitMs = 0, hardLimitMs = 0, adaptiveTime = false,
    style = "standard", contempt = 0, sharpMarginCp = 0,
    skillNoiseCp = 0, pickTop = 1, evalNoiseCp = 0, easyFastFactor = 0.40
  } = e.data;
  if (cmd === "clear") { clearTT(); self.postMessage({ id, ok: true }); return; }
  if (cmd === "search") {
    const res = runSearch(board, turn, maxDepth, timeLimitMs, useBook, history, {
      softLimitMs, hardLimitMs, adaptiveTime, style, contempt, sharpMarginCp,
      skillNoiseCp, pickTop, evalNoiseCp, easyFastFactor
    });
    self.postMessage({ id, cmd, res });
    return;
  }
  if (cmd === "findCombo") {
    curStyle = "standard"; curContempt = 0; curEvalNoiseCp = 0;
    const res = runFindCombo(board, turn, maxDepth, timeLimitMs);
    self.postMessage({ id, cmd, res });
    return;
  }
  if (cmd === "analyzeAll") {
    curStyle = style || "standard";
    curContempt = typeof contempt === "number" ? contempt : 0;
    const res = runAnalyzeAll(id, board, turn, maxDepth, timeLimitMs, history);
    curStyle = "standard"; curContempt = 0; curEvalNoiseCp = 0;
    self.postMessage({ id, cmd, partial: false, res });
  }
};
