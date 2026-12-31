/*
 * Chess engine in C
 *
 * Rules:   full legal move generation, check / checkmate / stalemate,
 *          castling, en passant, promotion (q/r/b/n), draws by the
 *          50-move rule, threefold repetition and insufficient material.
 * Search:  negamax alpha-beta with PVS, iterative deepening with time
 *          control, Zobrist transposition table, null-move pruning,
 *          late-move reductions, reverse futility pruning, killer and
 *          history heuristics, check extensions, quiescence search.
 * Eval:    material, tapered piece-square tables, bishop pair, passed /
 *          doubled / isolated pawns, rooks on open files, king shelter,
 *          mop-up term for winning endgames.
 *
 * Compile:  g++ -O2 -o chess chess.cpp   (or gcc on a .c copy)
 * Moves:    e2e4, e7e8q (promotion), e1g1 or O-O (castling)
 */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <time.h>

#define INF      32000
#define MATE     30000
#define MAXPLY   96
#define MAXMOVES 320
#define HISTMAX  16384
#define TT_BITS  20

enum { NORMAL = 0, ENPASSANT = 1, PROMOTION = 2, CASTLE = 3 };
enum { ST_OK = 0, ST_CHECK, ST_MATE, ST_STALE, ST_50, ST_REP, ST_MATERIAL };

typedef struct { int r1, c1, r2, c2, flag; char promo; } Move;
typedef struct { Move list[MAXMOVES]; int score[MAXMOVES]; int count; } MoveList;
typedef struct { char cap; int ep_r, ep_c, castle, half; unsigned long long key; } Undo;
typedef struct { unsigned long long key; int move; int score; signed char depth; unsigned char flag; } TTEntry;

static const char *START_FEN = "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1";

// ================= GLOBAL STATE =================
char board[8][8];
int  ep_r = -1, ep_c = -1;   // en passant target square, -1 if none
int  castle = 0;             // bit 1 = white O-O, 2 = white O-O-O, 4 = black O-O, 8 = black O-O-O
int  half = 0;               // half-move clock for the 50-move rule
int  ksq[2][2];              // king squares: ksq[1] = white, ksq[0] = black

unsigned long long hkey;
unsigned long long keys[HISTMAX];
int hist_len = 0;

unsigned long long zob_piece[12][64], zob_castle[16], zob_ep[8], zob_side;
TTEntry *tt = NULL;

long long nodes;
int stop = 0, root_depth = 1;
double time_limit = 0;
clock_t t0;

int killers[MAXPLY][2];
int hist_tab[2][64][64];

// ================= BUILT-IN OPENING BOOK =================
// Compact position-key book. Each line is UCI coordinate notation.
// Add/replace lines here; the engine verifies every book move is legal.
#define BOOK_MAX 1024
typedef struct { unsigned long long key; int move; } BookEntry;
static BookEntry opening_book[BOOK_MAX];
static int opening_book_count = 0;
static int use_opening_book = 1;

static int book_move_for_position(int *packed_move){
    int found[64], n = 0;
    for(int i = 0; i < opening_book_count; ++i){
        if(opening_book[i].key != hkey) continue;
        int duplicate = 0;
        for(int j = 0; j < n; ++j)
            if(found[j] == opening_book[i].move) duplicate = 1;
        if(!duplicate && n < 64) found[n++] = opening_book[i].move;
    }
    if(!n) return 0;
    *packed_move = found[rand() % n];
    return 1;
}

// ================= PERSISTENT LEARNING =================

#define LEARN_FILE     "chess_learning.dat"
#define LEARN_FEATURES 7
#define LEARN_MAGIC    0x43483032      // file-format tag; old files are ignored
#define MAX_SAMPLES    64

// Weights start at 0 so an untrained engine plays the plain hand-written eval.
static double learn_weights[LEARN_FEATURES] = {0, 0, 0, 0, 0, 0, 0};
static double learn_rate  = 0.02;
static int    learn_games = 0;
static int    verbose     = 1;         // 0 = silent search (used by self-play / UCI)
static int    use_learning = 1;        // UCI option: apply the learned eval term
static int    uci_mode    = 0;

static double samples[MAX_SAMPLES][LEARN_FEATURES];
static int    nsamples = 0;

// ================= UTIL =================
int is_white(char p){ return p >= 'A' && p <= 'Z'; }

static const int VAL[6] = {100, 320, 330, 500, 900, 0};

int value(char p){
    switch(toupper(p)){
        case 'P': return 100;
        case 'N': return 320;
        case 'B': return 330;
        case 'R': return 500;
        case 'Q': return 900;
        case 'K': return 20000;
    }
    return 0;
}

static int pidx(char p){ return (int)(strchr("PNBRQKpnbrqk", p) - "PNBRQKpnbrqk"); }
static int tidx(char p){ return (int)(strchr("pnbrqk", tolower(p)) - "pnbrqk"); }

static unsigned long long rng_state = 88172645463325252ULL;
static unsigned long long rnd64(void){
    rng_state ^= rng_state << 13;
    rng_state ^= rng_state >> 7;
    rng_state ^= rng_state << 17;
    return rng_state;
}

static void ensure_init(void){
    static int done = 0;
    if(done) return;
    done = 1;
    for(int i = 0; i < 12; i++) for(int j = 0; j < 64; j++) zob_piece[i][j] = rnd64();
    for(int i = 0; i < 16; i++) zob_castle[i] = rnd64();
    for(int i = 0; i < 8; i++)  zob_ep[i] = rnd64();
    zob_side = rnd64();
    tt = (TTEntry*)calloc((size_t)1 << TT_BITS, sizeof(TTEntry));
}

static void clear_tt(void){
    if(tt) memset(tt, 0, ((size_t)1 << TT_BITS) * sizeof(TTEntry));
}

static unsigned long long compute_key(int w){
    unsigned long long k = 0;
    for(int r = 0; r < 8; r++)
    for(int c = 0; c < 8; c++)
        if(board[r][c] != '.') k ^= zob_piece[pidx(board[r][c])][r*8+c];
    k ^= zob_castle[castle];
    if(ep_c >= 0) k ^= zob_ep[ep_c];
    if(!w) k ^= zob_side;
    return k;
}

// ================= BOARD / FEN =================
int in_check(int w);
// Returns side to move (1 = white, 0 = black) or -1 on error.
// The position is only committed if it passes validation.
int set_fen(const char *fen){
    ensure_init();
    char pos[100] = "", side[4] = "w", cas[8] = "-", ep[8] = "-";
    int hm = 0;
    int n = sscanf(fen, "%99s %3s %7s %7s %d", pos, side, cas, ep, &hm);
    if(n < 1) return -1;

    char nb[8][8];
    memset(nb, '.', sizeof(nb));
    int r = 0, c = 0;
    for(const char *p = pos; *p; p++){
        if(*p == '/'){
            if(c != 8 || r >= 7) return -1;
            r++; c = 0;
        }
        else if(*p >= '1' && *p <= '8'){ c += *p - '0'; if(c > 8) return -1; }
        else if(strchr("PNBRQKpnbrqk", *p)){
            if(c > 7) return -1;
            nb[r][c++] = *p;
        } else return -1;
    }
    if(r != 7 || c != 8) return -1;

    int kw = 0, kb = 0, nk[2][2] = {{0,0},{0,0}};
    for(int i = 0; i < 8; i++)
    for(int j = 0; j < 8; j++){
        if((nb[i][j] == 'P' || nb[i][j] == 'p') && (i == 0 || i == 7)) return -1;
        if(nb[i][j] == 'K'){ nk[1][0] = i; nk[1][1] = j; kw++; }
        if(nb[i][j] == 'k'){ nk[0][0] = i; nk[0][1] = j; kb++; }
    }
    if(kw != 1 || kb != 1) return -1;

    int w = (side[0] == 'b') ? 0 : 1;

    int nc = 0;
    for(const char *p = cas; *p; p++){
        if(*p == 'K') nc |= 1;
        if(*p == 'Q') nc |= 2;
        if(*p == 'k') nc |= 4;
        if(*p == 'q') nc |= 8;
    }
    // drop castling rights that the position cannot support
    if(!(nb[7][4] == 'K' && nb[7][7] == 'R')) nc &= ~1;
    if(!(nb[7][4] == 'K' && nb[7][0] == 'R')) nc &= ~2;
    if(!(nb[0][4] == 'k' && nb[0][7] == 'r')) nc &= ~4;
    if(!(nb[0][4] == 'k' && nb[0][0] == 'r')) nc &= ~8;

    // en passant square must be on the correct rank for the side to move
    int nep_r = -1, nep_c = -1;
    if(ep[0] >= 'a' && ep[0] <= 'h' && ep[1] == (w ? '6' : '3')){
        nep_c = ep[0] - 'a';
        nep_r = 8 - (ep[1] - '0');
    }

    // commit tentatively so we can test legality of the side NOT to move
    char old[8][8]; int oks[2][2];
    memcpy(old, board, sizeof(board)); memcpy(oks, ksq, sizeof(ksq));
    memcpy(board, nb, sizeof(board));  memcpy(ksq, nk, sizeof(ksq));
    if(in_check(!w)){                  // opponent's king can already be captured
        memcpy(board, old, sizeof(board)); memcpy(ksq, oks, sizeof(ksq));
        return -1;
    }

    castle = nc; ep_r = nep_r; ep_c = nep_c;
    half = hm < 0 ? 0 : hm;

    hist_len = 0;
    hkey = compute_key(w);
    keys[hist_len++] = hkey;
    clear_tt();
    return w;
}

void reset_board(void){ set_fen(START_FEN); }

// flip = 0: White at the bottom.  flip = 1: Black at the bottom (files h..a, ranks 1..8).
void print_board(int flip){
    printf("\n  %s\n", flip ? "h g f e d c b a" : "a b c d e f g h");
    for(int i = 0; i < 8; i++){
        int r = flip ? 7 - i : i;
        printf("%d ", 8 - r);
        for(int j = 0; j < 8; j++){
            int c = flip ? 7 - j : j;
            printf("%c ", board[r][c]);
        }
        printf("%d\n", 8 - r);
    }
    printf("  %s\n", flip ? "h g f e d c b a" : "a b c d e f g h");
}

// ================= MAKE / UNDO =================
static int cmask(int r, int c){
    if(r == 7){ if(c == 4) return ~3;  if(c == 0) return ~2; if(c == 7) return ~1; }
    if(r == 0){ if(c == 4) return ~12; if(c == 0) return ~8; if(c == 7) return ~4; }
    return ~0;
}

void make_move(Move m, Undo *u){
    u->ep_r = ep_r; u->ep_c = ep_c; u->castle = castle; u->half = half; u->key = hkey;

    char piece = board[m.r1][m.c1];
    int mover = is_white(piece);
    char cap;

    if(ep_c >= 0) hkey ^= zob_ep[ep_c];
    hkey ^= zob_castle[castle];

    if(m.flag == ENPASSANT){
        cap = board[m.r1][m.c2];
        board[m.r1][m.c2] = '.';
        hkey ^= zob_piece[pidx(cap)][m.r1*8 + m.c2];
    } else {
        cap = board[m.r2][m.c2];
        if(cap != '.') hkey ^= zob_piece[pidx(cap)][m.r2*8 + m.c2];
    }
    u->cap = cap;

    if(cap != '.' || tolower(piece) == 'p') half = 0; else half++;

    hkey ^= zob_piece[pidx(piece)][m.r1*8 + m.c1];
    board[m.r1][m.c1] = '.';

    char placed = piece;
    if(m.flag == PROMOTION) placed = mover ? (char)toupper(m.promo) : m.promo;
    board[m.r2][m.c2] = placed;
    hkey ^= zob_piece[pidx(placed)][m.r2*8 + m.c2];

    if(m.flag == CASTLE){
        int rf = (m.c2 == 6) ? 7 : 0;
        int rt = (m.c2 == 6) ? 5 : 3;
        char rook = board[m.r1][rf];
        board[m.r1][rf] = '.';
        board[m.r1][rt] = rook;
        hkey ^= zob_piece[pidx(rook)][m.r1*8 + rf];
        hkey ^= zob_piece[pidx(rook)][m.r1*8 + rt];
    }

    if(tolower(piece) == 'k'){ ksq[mover][0] = m.r2; ksq[mover][1] = m.c2; }

    castle &= cmask(m.r1, m.c1) & cmask(m.r2, m.c2);
    hkey ^= zob_castle[castle];

    ep_r = ep_c = -1;
    if(tolower(piece) == 'p' && abs(m.r2 - m.r1) == 2){
        ep_r = (m.r1 + m.r2) / 2;
        ep_c = m.c1;
        hkey ^= zob_ep[ep_c];
    }

    hkey ^= zob_side;
    keys[hist_len++] = hkey;
}

void undo_move(Move m, Undo *u){
    hist_len--;

    char placed = board[m.r2][m.c2];
    char piece = (m.flag == PROMOTION) ? (is_white(placed) ? 'P' : 'p') : placed;
    int mover = is_white(piece);

    board[m.r1][m.c1] = piece;
    if(m.flag == ENPASSANT){
        board[m.r2][m.c2] = '.';
        board[m.r1][m.c2] = u->cap;
    } else {
        board[m.r2][m.c2] = u->cap;
    }

    if(m.flag == CASTLE){
        int rf = (m.c2 == 6) ? 7 : 0;
        int rt = (m.c2 == 6) ? 5 : 3;
        board[m.r1][rf] = board[m.r1][rt];
        board[m.r1][rt] = '.';
    }

    if(tolower(piece) == 'k'){ ksq[mover][0] = m.r1; ksq[mover][1] = m.c1; }

    ep_r = u->ep_r; ep_c = u->ep_c; castle = u->castle; half = u->half; hkey = u->key;
}

void make_null(Undo *u){
    u->ep_r = ep_r; u->ep_c = ep_c; u->half = half; u->key = hkey;
    if(ep_c >= 0) hkey ^= zob_ep[ep_c];
    ep_r = ep_c = -1;
    hkey ^= zob_side;
    half++;
    keys[hist_len++] = hkey;
}

void undo_null(Undo *u){
    hist_len--;
    ep_r = u->ep_r; ep_c = u->ep_c; half = u->half; hkey = u->key;
}

// ================= DRAW RULES =================
// How many earlier times the current position occurred (same side to move).
int rep_count(void){
    int n = hist_len - 1, cnt = 0;
    for(int i = n - 2; i >= 0 && i >= n - half; i -= 2)
        if(keys[i] == keys[n]) cnt++;
    return cnt;
}

int insufficient_material(void){
    int minors = 0, bishops = 0, c0 = 0, c1 = 0;
    for(int r = 0; r < 8; r++)
    for(int c = 0; c < 8; c++){
        switch(tolower(board[r][c])){
            case 'p': case 'r': case 'q': return 0;
            case 'n': minors++; break;
            case 'b': minors++; bishops++; if((r + c) & 1) c1++; else c0++; break;
        }
    }
    if(minors <= 1) return 1;                              // K v K, K+minor v K
    if(minors == bishops && (c0 == 0 || c1 == 0)) return 1; // only same-coloured bishops
    return 0;
}

// ================= LEARNING SYSTEM =================

void save_learning(void){
    FILE *f = fopen(LEARN_FILE, "wb");
    if(!f) return;
    int magic = LEARN_MAGIC;
    fwrite(&magic, sizeof(int), 1, f);
    fwrite(learn_weights, sizeof(double), LEARN_FEATURES, f);
    fwrite(&learn_games, sizeof(int), 1, f);
    fclose(f);
}

void load_learning(void){
    FILE *f = fopen(LEARN_FILE, "rb");
    if(!f) return;

    int magic = 0, games = 0;
    double w[LEARN_FEATURES];
    if(fread(&magic, sizeof(int), 1, f) == 1 && magic == LEARN_MAGIC &&
       fread(w, sizeof(double), LEARN_FEATURES, f) == (size_t)LEARN_FEATURES &&
       fread(&games, sizeof(int), 1, f) == 1){
        memcpy(learn_weights, w, sizeof(w));
        learn_games = games;
    }
    fclose(f);
}

// All features are (White - Black) so they are symmetric between the colours.
static void extract_features(double *f){
    int wp = 0, bp = 0, wn = 0, bn = 0, wb = 0, bb = 0;
    int wr = 0, br = 0, wq = 0, bq = 0;

    for(int r = 0; r < 8; r++)
    for(int c = 0; c < 8; c++){
        switch(board[r][c]){
            case 'P': wp++; break;  case 'p': bp++; break;
            case 'N': wn++; break;  case 'n': bn++; break;
            case 'B': wb++; break;  case 'b': bb++; break;
            case 'R': wr++; break;  case 'r': br++; break;
            case 'Q': wq++; break;  case 'q': bq++; break;
        }
    }

    f[0] = wp - bp;
    f[1] = wn - bn;
    f[2] = wb - bb;
    f[3] = wr - br;
    f[4] = wq - bq;
    f[5] = (wb >= 2) - (bb >= 2);
    f[6] = (7 - ksq[1][0]) - ksq[0][0];   // king advancement, White minus Black
}

// Remember the current position for the end-of-game update.
void sample_position(void){
    if(nsamples < MAX_SAMPLES) extract_features(samples[nsamples++]);
}

// result: 0 = draw / unfinished, 1 = White won, 2 = Black won
void learn_from_game(int result){
    // Train a small outcome model from every sampled position. Features are
    // normalized exactly as they are in evaluate(), so training and playing
    // use the same scale. Several shuffled passes make each completed game
    // produce a useful, bounded update instead of one tiny raw-count update.
    double target = result == 1 ? 1.0 : result == 2 ? -1.0 : 0.0;
    if(nsamples == 0) sample_position();

    for(int epoch = 0; epoch < 8; ++epoch){
        for(int n = nsamples - 1; n >= 0; --n){
            int sidx = (n + rand() % (nsamples ? nsamples : 1)) % nsamples;
            double x[LEARN_FEATURES], pred = 0.0;
            for(int i = 0; i < LEARN_FEATURES; ++i){
                x[i] = samples[sidx][i] / (1.0 + fabs(samples[sidx][i]));
                pred += learn_weights[i] * x[i];
            }
            // tanh keeps the prediction bounded; draws teach the model to
            // avoid unjustified learned advantages when it has one to correct.
            double output = tanh(pred);
            double error = target - output;
            for(int i = 0; i < LEARN_FEATURES; ++i){
                learn_weights[i] += learn_rate * error * (1.0 - output * output) * x[i];
                // Mild weight decay prevents runaway values over long sessions.
                learn_weights[i] *= 0.9995;
                if(learn_weights[i] >  2.0) learn_weights[i] =  2.0;
                if(learn_weights[i] < -2.0) learn_weights[i] = -2.0;
            }
        }
    }
    nsamples = 0;
    learn_games++;
    save_learning();
}

// ================= EVALUATION =================
static const int PST[6][64] = {
    { // pawn
         0,  0,  0,  0,  0,  0,  0,  0,
        50, 50, 50, 50, 50, 50, 50, 50,
        10, 10, 20, 30, 30, 20, 10, 10,
         5,  5, 10, 25, 25, 10,  5,  5,
         0,  0,  0, 20, 20,  0,  0,  0,
         5, -5,-10,  0,  0,-10, -5,  5,
         5, 10, 10,-20,-20, 10, 10,  5,
         0,  0,  0,  0,  0,  0,  0,  0 },
    { // knight
       -50,-40,-30,-30,-30,-30,-40,-50,
       -40,-20,  0,  0,  0,  0,-20,-40,
       -30,  0, 10, 15, 15, 10,  0,-30,
       -30,  5, 15, 20, 20, 15,  5,-30,
       -30,  0, 15, 20, 20, 15,  0,-30,
       -30,  5, 10, 15, 15, 10,  5,-30,
       -40,-20,  0,  5,  5,  0,-20,-40,
       -50,-40,-30,-30,-30,-30,-40,-50 },
    { // bishop
       -20,-10,-10,-10,-10,-10,-10,-20,
       -10,  0,  0,  0,  0,  0,  0,-10,
       -10,  0,  5, 10, 10,  5,  0,-10,
       -10,  5,  5, 10, 10,  5,  5,-10,
       -10,  0, 10, 10, 10, 10,  0,-10,
       -10, 10, 10, 10, 10, 10, 10,-10,
       -10,  5,  0,  0,  0,  0,  5,-10,
       -20,-10,-10,-10,-10,-10,-10,-20 },
    { // rook
         0,  0,  0,  0,  0,  0,  0,  0,
         5, 10, 10, 10, 10, 10, 10,  5,
        -5,  0,  0,  0,  0,  0,  0, -5,
        -5,  0,  0,  0,  0,  0,  0, -5,
        -5,  0,  0,  0,  0,  0,  0, -5,
        -5,  0,  0,  0,  0,  0,  0, -5,
        -5,  0,  0,  0,  0,  0,  0, -5,
         0,  0,  0,  5,  5,  0,  0,  0 },
    { // queen
       -20,-10,-10, -5, -5,-10,-10,-20,
       -10,  0,  0,  0,  0,  0,  0,-10,
       -10,  0,  5,  5,  5,  5,  0,-10,
        -5,  0,  5,  5,  5,  5,  0, -5,
         0,  0,  5,  5,  5,  5,  0, -5,
       -10,  5,  5,  5,  5,  5,  0,-10,
       -10,  0,  5,  0,  0,  0,  0,-10,
       -20,-10,-10, -5, -5,-10,-10,-20 },
    { // king, middlegame
       -30,-40,-40,-50,-50,-40,-40,-30,
       -30,-40,-40,-50,-50,-40,-40,-30,
       -30,-40,-40,-50,-50,-40,-40,-30,
       -30,-40,-40,-50,-50,-40,-40,-30,
       -20,-30,-30,-40,-40,-30,-30,-20,
       -10,-20,-20,-20,-20,-20,-20,-10,
        20, 20,  0,  0,  0,  0, 20, 20,
        20, 30, 10,  0,  0, 10, 30, 20 }
};

static const int KING_EG[64] = {
   -50,-40,-30,-20,-20,-30,-40,-50,
   -30,-20,-10,  0,  0,-10,-20,-30,
   -30,-10, 20, 30, 30, 20,-10,-30,
   -30,-10, 30, 40, 40, 30,-10,-30,
   -30,-10, 30, 40, 40, 30,-10,-30,
   -30,-10, 20, 30, 30, 20,-10,-30,
   -30,-30,  0,  0,  0,  0,-30,-30,
   -50,-30,-30,-30,-30,-30,-30,-50
};

static const int PASSED[6] = {5, 10, 20, 40, 70, 120};

// Score from White's point of view, in centipawns.
int evaluate(void){
    int s = 0, kmg = 0, keg = 0, phase = 0;
    int wp[8] = {0}, bp[8] = {0};
    int wB = 0, bB = 0, pawns = 0, majors = 0, minors = 0;
    int wmat = 0, bmat = 0;

    for(int r = 0; r < 8; r++)
    for(int c = 0; c < 8; c++){
        char p = board[r][c];
        if(p == '.') continue;
        int w = is_white(p);
        int t = tidx(p);
        int sq = w ? r*8 + c : (7 - r)*8 + c;
        int sign = w ? 1 : -1;

        if(t == 5){
            kmg += sign * PST[5][sq];
            keg += sign * KING_EG[sq];
            continue;
        }
        s += sign * (VAL[t] + PST[t][sq]);
        if(w) wmat += VAL[t]; else bmat += VAL[t];

        switch(t){
            case 0: pawns++; if(w) wp[c]++; else bp[c]++; break;
            case 1: phase += 1; minors++; break;
            case 2: phase += 1; minors++; if(w) wB++; else bB++; break;
            case 3: phase += 2; majors++; break;
            case 4: phase += 4; majors++; break;
        }
    }

    if(!pawns && !majors && minors <= 1) return 0;   // dead draw
    if(phase > 24) phase = 24;

    if(wB >= 2) s += 30;
    if(bB >= 2) s -= 30;

    for(int r = 0; r < 8; r++)
    for(int c = 0; c < 8; c++){
        char p = board[r][c];

        if(p == 'P'){
            int passed = 1;
            for(int rr = r - 1; rr >= 0 && passed; rr--)
                for(int cc = c - 1; cc <= c + 1; cc++)
                    if(cc >= 0 && cc < 8 && board[rr][cc] == 'p'){ passed = 0; break; }
            if(passed){
                int adv = 6 - r; if(adv < 0) adv = 0; if(adv > 5) adv = 5;
                s += PASSED[adv];
            }
            if((c == 0 || wp[c-1] == 0) && (c == 7 || wp[c+1] == 0)) s -= 15;
        }
        else if(p == 'p'){
            int passed = 1;
            for(int rr = r + 1; rr < 8 && passed; rr++)
                for(int cc = c - 1; cc <= c + 1; cc++)
                    if(cc >= 0 && cc < 8 && board[rr][cc] == 'P'){ passed = 0; break; }
            if(passed){
                int adv = r - 1; if(adv < 0) adv = 0; if(adv > 5) adv = 5;
                s -= PASSED[adv];
            }
            if((c == 0 || bp[c-1] == 0) && (c == 7 || bp[c+1] == 0)) s += 15;
        }
        else if(p == 'R'){
            if(wp[c] == 0) s += (bp[c] == 0) ? 20 : 10;
        }
        else if(p == 'r'){
            if(bp[c] == 0) s -= (wp[c] == 0) ? 20 : 10;
        }
    }

    for(int c = 0; c < 8; c++){
        if(wp[c] > 1) s -= 10 * (wp[c] - 1);
        if(bp[c] > 1) s += 10 * (bp[c] - 1);
    }

    // king shelter (middlegame only)
    int sh = 0;
    {
        int kr = ksq[1][0], kc = ksq[1][1];
        if(kr >= 6)
            for(int dc = -1; dc <= 1; dc++){
                int cc = kc + dc;
                if(cc < 0 || cc > 7) continue;
                if(board[kr-1][cc] == 'P') sh += 10;
                else if(kr - 2 >= 0 && board[kr-2][cc] == 'P') sh += 5;
            }
        kr = ksq[0][0]; kc = ksq[0][1];
        if(kr <= 1)
            for(int dc = -1; dc <= 1; dc++){
                int cc = kc + dc;
                if(cc < 0 || cc > 7) continue;
                if(board[kr+1][cc] == 'p') sh -= 10;
                else if(kr + 2 <= 7 && board[kr+2][cc] == 'p') sh -= 5;
            }
    }
    s += sh * phase / 24;

    // tapered king score
    s += (kmg * phase + keg * (24 - phase)) / 24;

    // mop-up: drive the losing king to the edge and bring our king closer
    int diff = wmat - bmat;
    if(phase <= 10 && (diff >= 400 || diff <= -400)){
        int win = diff > 0;
        int lr = ksq[!win][0], lc = ksq[!win][1];
        int wr = ksq[win][0],  wc = ksq[win][1];
        int cd = (lr < 4 ? 3 - lr : lr - 4) + (lc < 4 ? 3 - lc : lc - 4);
        int dist = abs(lr - wr) + abs(lc - wc);
        int bonus = cd * 10 + (14 - dist) * 4;
        s += win ? bonus : -bonus;
    }

    // learned adjustment (skipped entirely until some training has happened)
    if(learn_games > 0 && use_learning){
        double features[LEARN_FEATURES], learned = 0;
        extract_features(features);
        for(int i = 0; i < LEARN_FEATURES; i++)
            learned += learn_weights[i] * features[i] / (1.0 + fabs(features[i]));
        int adj = (int)(learned * 10.0);
        if(adj >  100) adj =  100;
        if(adj < -100) adj = -100;
        s += adj;
    }
    return s;
}

int eval_stm(int w){
    int e = evaluate();
    return (w ? e : -e) + 8;
}


// ================= ATTACKS / CHECK =================
static const int KN_DR[8] = {-2,-2, 2, 2,-1,-1, 1, 1};
static const int KN_DC[8] = {-1, 1,-1, 1,-2, 2,-2, 2};
static const int DIRS[8][2] = {{-1,-1},{-1,1},{1,-1},{1,1},{-1,0},{1,0},{0,-1},{0,1}};

int is_attacked(int r, int c, int by_white){
    int pr = by_white ? r + 1 : r - 1;
    char pawn = by_white ? 'P' : 'p';
    if(pr >= 0 && pr < 8){
        if(c - 1 >= 0 && board[pr][c-1] == pawn) return 1;
        if(c + 1 <  8 && board[pr][c+1] == pawn) return 1;
    }

    char kn = by_white ? 'N' : 'n';
    for(int i = 0; i < 8; i++){
        int nr = r + KN_DR[i], nc = c + KN_DC[i];
        if(nr >= 0 && nr < 8 && nc >= 0 && nc < 8 && board[nr][nc] == kn) return 1;
    }

    char kg = by_white ? 'K' : 'k';
    for(int dr = -1; dr <= 1; dr++)
    for(int dc = -1; dc <= 1; dc++){
        if(!dr && !dc) continue;
        int nr = r + dr, nc = c + dc;
        if(nr >= 0 && nr < 8 && nc >= 0 && nc < 8 && board[nr][nc] == kg) return 1;
    }

    char q = by_white ? 'Q' : 'q';
    char b = by_white ? 'B' : 'b';
    char rk = by_white ? 'R' : 'r';
    for(int i = 0; i < 8; i++){
        char slider = (i < 4) ? b : rk;
        int nr = r + DIRS[i][0], nc = c + DIRS[i][1];
        while(nr >= 0 && nr < 8 && nc >= 0 && nc < 8){
            char p = board[nr][nc];
            if(p != '.'){
                if(p == q || p == slider) return 1;
                break;
            }
            nr += DIRS[i][0];
            nc += DIRS[i][1];
        }
    }
    return 0;
}

int in_check(int w){
    return is_attacked(ksq[w][0], ksq[w][1], !w);
}

int has_pieces(int w){
    for(int r = 0; r < 8; r++)
    for(int c = 0; c < 8; c++){
        char p = board[r][c];
        if(p != '.' && is_white(p) == w){
            char t = (char)tolower(p);
            if(t == 'n' || t == 'b' || t == 'r' || t == 'q') return 1;
        }
    }
    return 0;
}

// ================= MOVE GENERATION =================
void add(MoveList *ml, int r1, int c1, int r2, int c2, int flag){
    if(flag == NORMAL && tolower(board[r1][c1]) == 'p' && (r2 == 0 || r2 == 7)){
        static const char pr[4] = {'q', 'r', 'b', 'n'};
        for(int i = 0; i < 4; i++)
            ml->list[ml->count++] = (Move){r1, c1, r2, c2, PROMOTION, pr[i]};
        return;
    }
    ml->list[ml->count++] = (Move){r1, c1, r2, c2, flag, 0};
}

int capture_value(Move m){
    if(m.flag == ENPASSANT) return 100;
    return value(board[m.r2][m.c2]);
}

// pseudo-legal moves (may leave own king in check)
void gen(int w, MoveList *ml){
    ml->count = 0;

    for(int r = 0; r < 8; r++)
    for(int c = 0; c < 8; c++){
        char p = board[r][c];
        if(p == '.' || is_white(p) != w) continue;
        char t = (char)tolower(p);

        if(t == 'p'){
            int d = w ? -1 : 1;

            if(r + d >= 0 && r + d < 8 && board[r+d][c] == '.'){
                add(ml, r, c, r+d, c, NORMAL);
                if((w && r == 6) || (!w && r == 1))
                    if(board[r+2*d][c] == '.')
                        add(ml, r, c, r+2*d, c, NORMAL);
            }

            for(int dc = -1; dc <= 1; dc += 2){
                int nr = r + d, nc = c + dc;
                if(nr >= 0 && nr < 8 && nc >= 0 && nc < 8){
                    if(board[nr][nc] != '.' && is_white(board[nr][nc]) != w)
                        add(ml, r, c, nr, nc, NORMAL);
                    else if(nr == ep_r && nc == ep_c)
                        add(ml, r, c, nr, nc, ENPASSANT);
                }
            }
        }
        else if(t == 'n'){
            for(int i = 0; i < 8; i++){
                int nr = r + KN_DR[i], nc = c + KN_DC[i];
                if(nr >= 0 && nr < 8 && nc >= 0 && nc < 8)
                    if(board[nr][nc] == '.' || is_white(board[nr][nc]) != w)
                        add(ml, r, c, nr, nc, NORMAL);
            }
        }
        else if(t == 'b' || t == 'r' || t == 'q'){
            int start = 0, end = 8;
            if(t == 'b'){ start = 0; end = 4; }
            if(t == 'r'){ start = 4; end = 8; }

            for(int i = start; i < end; i++){
                int nr = r + DIRS[i][0], nc = c + DIRS[i][1];
                while(nr >= 0 && nr < 8 && nc >= 0 && nc < 8){
                    if(board[nr][nc] == '.') add(ml, r, c, nr, nc, NORMAL);
                    else{
                        if(is_white(board[nr][nc]) != w)
                            add(ml, r, c, nr, nc, NORMAL);
                        break;
                    }
                    nr += DIRS[i][0];
                    nc += DIRS[i][1];
                }
            }
        }
        else if(t == 'k'){
            for(int dr = -1; dr <= 1; dr++)
            for(int dc = -1; dc <= 1; dc++){
                if(dr || dc){
                    int nr = r + dr, nc = c + dc;
                    if(nr >= 0 && nr < 8 && nc >= 0 && nc < 8)
                        if(board[nr][nc] == '.' || is_white(board[nr][nc]) != w)
                            add(ml, r, c, nr, nc, NORMAL);
                }
            }

            // castling: right still held, squares empty, king not in check,
            // and the king does not cross an attacked square
            int row = w ? 7 : 0;
            if(r == row && c == 4 && !is_attacked(row, 4, !w)){
                int ks = w ? 1 : 4, qs = w ? 2 : 8;
                char rook = w ? 'R' : 'r';
                if((castle & ks) && board[row][7] == rook &&
                   board[row][5] == '.' && board[row][6] == '.' &&
                   !is_attacked(row, 5, !w) && !is_attacked(row, 6, !w))
                    add(ml, row, 4, row, 6, CASTLE);
                if((castle & qs) && board[row][0] == rook &&
                   board[row][1] == '.' && board[row][2] == '.' && board[row][3] == '.' &&
                   !is_attacked(row, 3, !w) && !is_attacked(row, 2, !w))
                    add(ml, row, 4, row, 2, CASTLE);
            }
        }
    }
}

// fully legal moves
void gen_legal(int w, MoveList *out){
    MoveList *pl = (MoveList*)malloc(sizeof(MoveList));
    gen(w, pl);
    out->count = 0;
    for(int i = 0; i < pl->count; i++){
        Undo u;
        make_move(pl->list[i], &u);
        int ok = !in_check(w);
        undo_move(pl->list[i], &u);
        if(ok) out->list[out->count++] = pl->list[i];
    }
    free(pl);
}

// ================= MOVE ORDERING =================
int pack(Move m){
    int p = 0;
    if(m.promo) p = (int)(strchr("qrbn", m.promo) - "qrbn") + 1;
    return m.r1 | (m.c1 << 3) | (m.r2 << 6) | (m.c2 << 9) | (p << 12) | (m.flag << 15);
}

void score_moves(MoveList *ml, int ttmove, int ply, int w){
    for(int i = 0; i < ml->count; i++){
        Move m = ml->list[i];
        int pk = pack(m);
        int s;
        int cv = capture_value(m);

        if(pk == ttmove) s = 1000000;
        else if(m.flag == PROMOTION) s = (m.promo == 'q') ? 190000 + cv * 10 : 40000;
        else if(cv > 0) s = 200000 + cv * 10 - value(board[m.r1][m.c1]) / 10;
        else if(pk == killers[ply][0]) s = 90000;
        else if(pk == killers[ply][1]) s = 80000;
        else s = hist_tab[w][m.r1*8 + m.c1][m.r2*8 + m.c2];

        ml->score[i] = s;
    }
}

static void pick_move(MoveList *ml, int i){
    int bi = i;
    for(int j = i + 1; j < ml->count; j++)
        if(ml->score[j] > ml->score[bi]) bi = j;
    if(bi != i){
        Move tm = ml->list[i]; ml->list[i] = ml->list[bi]; ml->list[bi] = tm;
        int ts = ml->score[i]; ml->score[i] = ml->score[bi]; ml->score[bi] = ts;
    }
}

// ================= TIME =================
static double elapsed(void){ return (double)(clock() - t0) / CLOCKS_PER_SEC; }

static void check_time(void){
    if(root_depth > 1 && time_limit > 0 && elapsed() >= time_limit) stop = 1;
}

// ================= TRANSPOSITION TABLE =================
static int to_tt(int s, int ply){
    if(s > MATE - MAXPLY) return s + ply;
    if(s < -MATE + MAXPLY) return s - ply;
    return s;
}
static int from_tt(int s, int ply){
    if(s > MATE - MAXPLY) return s - ply;
    if(s < -MATE + MAXPLY) return s + ply;
    return s;
}

enum { TT_EXACT = 1, TT_LOWER = 2, TT_UPPER = 3 };

// ================= QUIESCENCE =================
int qsearch(int alpha, int beta, int w, int ply){
    nodes++;
    if((nodes & 2047) == 0) check_time();
    if(stop) return 0;

    int stand = eval_stm(w);
    if(ply >= MAXPLY - 1) return stand;

    int best = stand;
    if(best >= beta) return best;
    if(best > alpha) alpha = best;

    MoveList *ml = (MoveList*)malloc(sizeof(MoveList));
    gen(w, ml);

    // keep captures and queen promotions only
    int n = 0;
    for(int i = 0; i < ml->count; i++){
        Move m = ml->list[i];
        if(m.flag == PROMOTION){ if(m.promo != 'q') continue; }
        else if(capture_value(m) == 0) continue;
        ml->list[n++] = m;
    }
    ml->count = n;
    score_moves(ml, 0, ply, w);

    for(int i = 0; i < ml->count; i++){
        pick_move(ml, i);
        Move m = ml->list[i];

        if(m.flag != PROMOTION && stand + capture_value(m) + 200 < alpha) continue;   // delta pruning

        Undo u;
        make_move(m, &u);
        if(in_check(w)){ undo_move(m, &u); continue; }
        int s = -qsearch(-beta, -alpha, !w, ply + 1);
        undo_move(m, &u);

        if(stop){ free(ml); return 0; }
        if(s > best){
            best = s;
            if(s > alpha){
                alpha = s;
                if(alpha >= beta) break;
            }
        }
    }
    free(ml);
    return best;
}

// ================= SEARCH =================
int search(int d, int alpha, int beta, int w, int ply, int allow_null){
    if(stop) return 0;

    if(ply > 0){
        if(half >= 100) return 0;
        if(rep_count() >= 1) return 0;
    }

    int in_chk = in_check(w);
    if(in_chk && ply < MAXPLY - 8) d++;              // check extension
    if(d <= 0) return qsearch(alpha, beta, w, ply);

    nodes++;
    if((nodes & 2047) == 0) check_time();
    if(stop) return 0;

    if(ply >= MAXPLY - 2) return eval_stm(w);

    // mate distance pruning
    if(alpha < -MATE + ply) alpha = -MATE + ply;
    if(beta  >  MATE - ply - 1) beta = MATE - ply - 1;
    if(alpha >= beta) return alpha;

    int pv = (beta - alpha > 1);

    // transposition table probe
    int ttmove = 0;
    TTEntry *e = &tt[hkey & (((unsigned long long)1 << TT_BITS) - 1)];
    if(e->key == hkey){
        ttmove = e->move;
        if(!pv && e->depth >= d){
            int ts = from_tt(e->score, ply);
            if(e->flag == TT_EXACT) return ts;
            if(e->flag == TT_LOWER && ts >= beta) return ts;
            if(e->flag == TT_UPPER && ts <= alpha) return ts;
        }
    }

    int stat = in_chk ? -INF : eval_stm(w);

    if(!pv && !in_chk && abs(beta) < MATE - MAXPLY){
        // reverse futility pruning
        if(d <= 3 && stat - 150 * d >= beta) return stat - 150 * d;

        // null-move pruning
        if(allow_null && d >= 3 && stat >= beta && has_pieces(w)){
            Undo nu;
            make_null(&nu);
            int R = 2 + (d >= 6);
            int s = -search(d - 1 - R, -beta, -beta + 1, !w, ply + 1, 0);
            undo_null(&nu);
            if(stop) return 0;
            if(s >= beta) return (s > MATE - MAXPLY) ? beta : s;
        }
    }

    MoveList *ml = (MoveList*)malloc(sizeof(MoveList));
    gen(w, ml);
    score_moves(ml, ttmove, ply, w);

    int orig_alpha = alpha;
    int best = -INF, legal = 0, bestmove = 0;

    for(int i = 0; i < ml->count; i++){
        pick_move(ml, i);
        Move m = ml->list[i];

        Undo u;
        make_move(m, &u);
        if(in_check(w)){ undo_move(m, &u); continue; }
        legal++;

        int is_quiet = (u.cap == '.' && m.flag != PROMOTION && m.flag != ENPASSANT);
        int gives_check = in_check(!w);
        int newd = d - 1;
        int s;

        if(legal == 1){
            s = -search(newd, -beta, -alpha, !w, ply + 1, 1);
        } else {
            int red = 0;
            if(d >= 3 && legal >= 4 && is_quiet && !in_chk && !gives_check){
                red = 1 + (legal >= 10);
                if(pv && red > 1) red--;
                if(red > newd - 1) red = newd - 1;
                if(red < 0) red = 0;
            }
            s = -search(newd - red, -alpha - 1, -alpha, !w, ply + 1, 1);
            if(s > alpha && red > 0) s = -search(newd, -alpha - 1, -alpha, !w, ply + 1, 1);
            if(s > alpha && s < beta) s = -search(newd, -beta, -alpha, !w, ply + 1, 1);
        }
        undo_move(m, &u);
        if(stop){ free(ml); return 0; }

        if(s > best){
            best = s;
            bestmove = pack(m);
            if(s > alpha){
                alpha = s;
                if(alpha >= beta){
                    if(is_quiet){
                        int pk = pack(m);
                        if(killers[ply][0] != pk){ killers[ply][1] = killers[ply][0]; killers[ply][0] = pk; }
                        int *h = &hist_tab[w][m.r1*8 + m.c1][m.r2*8 + m.c2];
                        *h += d * d;
                        if(*h > 60000){
                            for(int a = 0; a < 2; a++) for(int b = 0; b < 64; b++) for(int c = 0; c < 64; c++)
                                hist_tab[a][b][c] /= 2;
                        }
                    }
                    break;
                }
            }
        }
    }
    free(ml);

    if(legal == 0) return in_chk ? -(MATE - ply) : 0;   // checkmate or stalemate

    if(e->key != hkey || d >= e->depth){
        e->key = hkey;
        e->move = bestmove;
        e->score = to_tt(best, ply);
        e->depth = (signed char)d;
        e->flag = (best <= orig_alpha) ? TT_UPPER : (best >= beta) ? TT_LOWER : TT_EXACT;
    }
    return best;
}

// ================= PRINTING =================
void print_move(Move m){
    printf("%c%d%c%d", 'a' + m.c1, 8 - m.r1, 'a' + m.c2, 8 - m.r2);
    if(m.flag == PROMOTION) printf("%c", m.promo);
    if(m.flag == ENPASSANT) printf(" (en passant)");
    if(m.flag == CASTLE)    printf(" (castling)");
}

static void print_score(int s_stm, int w){
    int s = w ? s_stm : -s_stm;   // from White's point of view
    if(abs(s_stm) > MATE - MAXPLY){
        int n = (MATE - abs(s_stm) + 1) / 2;
        printf("%s mate in %d", s_stm > 0 ? "engine" : "opponent", n);
    } else {
        printf("%+.2f", s / 100.0);
    }
}

// ================= UCI HELPERS =================
static void move_uci(Move m, char *out){          // out needs >= 6 bytes
    out[0] = (char)('a' + m.c1); out[1] = (char)('0' + 8 - m.r1);
    out[2] = (char)('a' + m.c2); out[3] = (char)('0' + 8 - m.r2);
    int n = 4;
    if(m.flag == PROMOTION) out[n++] = m.promo;
    out[n] = 0;
}

static void uci_info(int d, int s_stm, Move bm){
    char mv[8];
    move_uci(bm, mv);
    printf("info depth %d ", d);
    if(abs(s_stm) > MATE - MAXPLY){
        int n = (MATE - abs(s_stm) + 1) / 2;
        printf("score mate %d ", s_stm > 0 ? n : -n);
    } else printf("score cp %d ", s_stm);
    printf("nodes %lld time %d pv %s\n", nodes, (int)(elapsed() * 1000), mv);
    fflush(stdout);
}

// ================= ENGINE =================
// Returns a move with r1 == -1 if the side to move has no legal moves.
Move best(int w, double secs, int maxdepth){
    nodes = 0; stop = 0; root_depth = 1;
    time_limit = secs; t0 = clock();
    memset(killers, 0, sizeof(killers));
    memset(hist_tab, 0, sizeof(hist_tab));

    Move bm = {-1, -1, -1, -1, NORMAL, 0};

    MoveList *root = (MoveList*)malloc(sizeof(MoveList));
    gen(w, root);
    int n = 0;
    for(int i = 0; i < root->count; i++){
        Undo u;
        make_move(root->list[i], &u);
        int ok = !in_check(w);
        undo_move(root->list[i], &u);
        if(ok) root->list[n++] = root->list[i];
    }
    root->count = n;
    if(n == 0){ free(root); return bm; }

    // Use a book move only if it is present in the current legal move list.
    if(use_opening_book){
        int bookmove = 0;
        if(book_move_for_position(&bookmove)){
            for(int i = 0; i < root->count; ++i){
                if(pack(root->list[i]) == bookmove){
                    bm = root->list[i];
                    free(root);
                    if(verbose) printf("Opening book: ");
                    if(verbose){ print_move(bm); printf("\\n"); }
                    return bm;
                }
            }
        }
    }

    score_moves(root, 0, 0, w);
    for(int i = 0; i < root->count; i++) pick_move(root, i);
    bm = root->list[0];

    if(n == 1){ free(root); if(verbose) printf("Only one legal move.\n"); return bm; }

    int bestscore = 0;
    if(maxdepth > MAXPLY - 12) maxdepth = MAXPLY - 12;

    for(int d = 1; d <= maxdepth; d++){
        root_depth = d;
        if(d > 1 && secs > 0 && elapsed() > secs * 0.5) break;

        // previous best move first
        for(int i = 0; i < root->count; i++){
            Move m = root->list[i];
            if(m.r1 == bm.r1 && m.c1 == bm.c1 && m.r2 == bm.r2 && m.c2 == bm.c2 && m.promo == bm.promo){
                for(int j = i; j > 0; j--) root->list[j] = root->list[j-1];
                root->list[0] = m;
                break;
            }
        }

        int alpha = -INF, beta = INF, ibs = -INF, completed = 0;
        Move ib = root->list[0];

        for(int i = 0; i < root->count; i++){
            Move m = root->list[i];
            Undo u;
            make_move(m, &u);
            int s;
            if(i == 0) s = -search(d - 1, -beta, -alpha, !w, 1, 1);
            else {
                s = -search(d - 1, -alpha - 1, -alpha, !w, 1, 1);
                if(s > alpha && s < beta && !stop) s = -search(d - 1, -beta, -alpha, !w, 1, 1);
            }
            undo_move(m, &u);
            if(stop) break;

            completed++;
            if(s > ibs){ ibs = s; ib = m; }
            if(s > alpha) alpha = s;
        }

        if(completed >= 1){ bm = ib; bestscore = ibs; }

        if(uci_mode && completed >= 1) uci_info(d, bestscore, bm);
        if(verbose && completed >= 1){
            printf("  depth %2d  score ", d);
            print_score(bestscore, w);
            printf("  nodes %lld  time %.2fs  best ", nodes, elapsed());
            print_move(bm);
            printf("\n");
        }

        if(stop) break;
        if(bestscore > MATE - MAXPLY) break;   // forced mate found
    }

    double t = elapsed();
    if(verbose) printf("Nodes:%lld Time:%.2f NPS:%.0f\n", nodes, t, t > 0 ? nodes / t : 0.0);
    free(root);
    return bm;
}

// ================= GAME STATE HELPERS =================
int game_status(int w){
    MoveList *ml = (MoveList*)malloc(sizeof(MoveList));
    gen_legal(w, ml);
    int cnt = ml->count;
    free(ml);
    int chk = in_check(w);

    if(cnt == 0) return chk ? ST_MATE : ST_STALE;
    if(insufficient_material()) return ST_MATERIAL;
    if(half >= 100) return ST_50;
    if(rep_count() >= 2) return ST_REP;
    return chk ? ST_CHECK : ST_OK;
}

// Prints the status for the side about to move. Returns 1 if the game is over.
int announce(int w){
    switch(game_status(w)){
        case ST_CHECK:    printf("\n%s is in CHECK!\n", w ? "White" : "Black"); return 0;
        case ST_MATE:     printf("\nCHECKMATE! %s wins.\n", w ? "Black" : "White"); return 1;
        case ST_STALE:    printf("\nSTALEMATE! The game is a draw.\n"); return 1;
        case ST_50:       printf("\nDRAW by the 50-move rule.\n"); return 1;
        case ST_REP:      printf("\nDRAW by threefold repetition.\n"); return 1;
        case ST_MATERIAL: printf("\nDRAW by insufficient material.\n"); return 1;
    }
    return 0;
}

// Accepts "e2e4", "e7e8q" (promotion piece q/r/b/n, default queen), "O-O", "O-O-O".
int parse_move(const char *str, int w, Move *out){
    char buf[32];
    size_t len = strlen(str);
    if(len == 0 || len >= sizeof(buf)) return 0;
    for(size_t i = 0; i <= len; i++) buf[i] = (char)tolower((unsigned char)str[i]);
    const char *s = buf;
    if(!strcmp(s, "o-o") || !strcmp(s, "0-0"))     s = w ? "e1g1" : "e8g8";
    if(!strcmp(s, "o-o-o") || !strcmp(s, "0-0-0")) s = w ? "e1c1" : "e8c8";

    if(strlen(s) < 4) return 0;
    int c1 = s[0] - 'a', r1 = 8 - (s[1] - '0');
    int c2 = s[2] - 'a', r2 = 8 - (s[3] - '0');
    if(!isdigit((unsigned char)s[1]) || !isdigit((unsigned char)s[3])) return 0;
    if(c1 < 0 || c1 > 7 || c2 < 0 || c2 > 7) return 0;
    if(r1 < 0 || r1 > 7 || r2 < 0 || r2 > 7) return 0;

    char promo = 'q';
    if(strlen(s) >= 5 && strchr("qrbnQRBN", s[4])) promo = (char)tolower(s[4]);

    MoveList *ml = (MoveList*)malloc(sizeof(MoveList));
    gen_legal(w, ml);
    int found = 0;
    for(int i = 0; i < ml->count && !found; i++){
        Move m = ml->list[i];
        if(m.r1 == r1 && m.c1 == c1 && m.r2 == r2 && m.c2 == c2){
            if(m.flag == PROMOTION && m.promo != promo) continue;
            *out = m;
            found = 1;
        }
    }
    free(ml);
    return found;
}

// Build deterministic position keys for the built-in repertoire at startup.
static void init_opening_book(void){
    static const char *lines[] = {
        // White 1.e4: Italian, Ruy Lopez, Scotch, and open Sicilian setups.
        "e2e4 e7e5 g1f3 b8c6 f1c4 f8c5",
        "e2e4 e7e5 g1f3 b8c6 f1b5 a7a6 b5a4 g8f6",
        "e2e4 e7e5 g1f3 b8c6 d2d4 e5d4 f3d4",
        "e2e4 c7c5 g1f3 d7d6 d2d4 c5d4 f3d4 g8f6 b1c3",
        "e2e4 c7c6 d2d4 d7d5 b1c3 d5e4 c3e4",
        "e2e4 e7e6 d2d4 d7d5 b1c3 g8f6",
        // White 1.d4: Queen's Gambit, London, and Indian setups.
        "d2d4 d7d5 c2c4 e7e6 b1c3 g8f6",
        "d2d4 d7d5 c1f4 g8f6 e2e3 e7e6",
        "d2d4 g8f6 c2c4 e7e6 b1c3 f8b4",
        "d2d4 g8f6 c2c4 g7g6 b1c3 f8g7",
        // Black replies against common first moves.
        "e2e4 c7c5 g1f3",
        "e2e4 e7e5 g1f3 b8c6",
        "d2d4 d7d5 c2c4",
        "d2d4 g8f6 c2c4"
    };
    opening_book_count = 0;
    reset_board();
    for(size_t l = 0; l < sizeof(lines)/sizeof(lines[0]); ++l){
        reset_board();
        int w = 1;
        char line[256];
        strncpy(line, lines[l], sizeof(line)-1);
        line[sizeof(line)-1] = 0;
        char *tok = strtok(line, " ");
        while(tok){
            Move m;
            if(!parse_move(tok, w, &m)) break;
            if(opening_book_count < BOOK_MAX){
                opening_book[opening_book_count].key = hkey;
                opening_book[opening_book_count].move = pack(m);
                ++opening_book_count;
            }
            Undo u;
            make_move(m, &u);
            w = !w;
            tok = strtok(NULL, " ");
        }
    }
    reset_board();
}

// ================= SELF-PLAY ("TRAIN") =================
void train(void){
    int g;
    double secs;
    printf("Games (1-10000): ");
    if(scanf("%d", &g) != 1) return;
    if(g < 1) { printf("Enter at least 1 game.\n"); return; }
    if(g > 10000) g = 10000;
    printf("Seconds per move (0 = quick mode): ");
    if(scanf("%lf", &secs) != 1) return;
    // A zero/negative value previously meant an unlimited search, which looked
    // like a hang. Training now always has a finite, conservative move budget.
    if(secs <= 0.0) secs = 0.03;
    if(secs < 0.01) secs = 0.01;
    if(secs > 0.25) secs = 0.25;

    printf("Training started: %d game(s), %.2f sec/search.\n", g, secs);
    printf("Progress is printed every 10 plies; each game is capped at 300 plies.\n");
    fflush(stdout);
    int ww = 0, bw = 0, dr = 0;
    verbose = 0;
    for(int i = 0; i < g; i++){
        reset_board();
        int w = 1, result = 0;
        nsamples = 0;

        for(int ply = 0; ply < 300; ply++){
            int st = game_status(w);
            if(st >= ST_MATE){
                if(st == ST_MATE) result = w ? 2 : 1;
                break;
            }
            Move mv;
            if(ply < 8){
                MoveList *ml = (MoveList*)malloc(sizeof(MoveList));
                if(!ml) { printf("Out of memory.\n"); verbose = 1; return; }
                gen_legal(w, ml);
                if(ml->count == 0){ free(ml); break; }
                mv = ml->list[rand() % ml->count];
                free(ml);
            } else {
                mv = best(w, secs, 12); // shallow, time-bounded training search
            }
            if(mv.r1 < 0) break;
            Undo u;
            make_move(mv, &u);
            w = !w;
            if(ply >= 4 && ply % 4 == 0) sample_position();
            if((ply + 1) % 10 == 0){
                printf("Game %d/%d: %d plies completed\r", i + 1, g, ply + 1);
                fflush(stdout);
            }
        }
        if(result == 1) ww++;
        else if(result == 2) bw++;
        else dr++;

        learn_from_game(result);
        printf("Game %d/%d done (%s); learned games: %d\n", i + 1, g,
               result == 1 ? "White wins" : result == 2 ? "Black wins" : "draw", learn_games);
        fflush(stdout);
    }
    verbose = 1;

    printf("Training finished. White %d  Black %d  Draws %d\n", ww, bw, dr);
    printf("Total learning games: %d\n", learn_games);
    printf("Learned weights: ");
    for(int i = 0; i < LEARN_FEATURES; i++) printf("%.4f ", learn_weights[i]);
    printf("\nSaved to %s\n", LEARN_FILE);
}

// ================= ANALYZE =================
// Reads moves from a text file: "e2e4 e7e5 g1f3 ...", also accepts "1.e4"-style
// numbering prefixes ("1.", "12...") and game results ("1-0", "*").
void analyze(void){
    char file[100];
    printf("File: "); if(scanf("%99s", file) != 1) return;

    FILE *f = fopen(file, "r");
    if(!f){ printf("Error: cannot open %s\n", file); return; }

    reset_board();
    char tok[32];
    int w = 1;

    while(fscanf(f, "%31s", tok) == 1){
        char *m = tok;
        if(!strcmp(m, "1-0") || !strcmp(m, "0-1") || !strcmp(m, "1/2-1/2") || !strcmp(m, "*")) break;

        char *d = m;                               // strip a leading move number
        while(isdigit((unsigned char)*d)) d++;
        if(d != m && *d == '.'){ m = d; while(*m == '.') m++; }
        if(!*m) continue;

        size_t L = strlen(m);                      // strip +, #, !, ? annotations
        while(L > 0 && strchr("+#!?", m[L-1])) m[--L] = 0;

        Move mv;
        if(!parse_move(m, w, &mv)){
            printf("Illegal move: %s\n", m);
            break;
        }
        Undo u;
        make_move(mv, &u);
        w = !w;

        printf("%-7s eval %+.2f\n", m, evaluate() / 100.0);
        if(announce(w)) break;
    }

    fclose(f);
}

// ================= PLAY =================
void play(void){
    char col;
    double secs;
    char fen[200];

    printf("Play as (w/b): ");                          if(scanf(" %c", &col) != 1) return;
    printf("Engine seconds per move (e.g. 3): ");       if(scanf("%lf", &secs) != 1) return;
    printf("Start FEN (type 's' for the normal start): ");
    if(scanf(" %199[^\n]", fen) != 1) return;

    int w;
    if(fen[0] == 's' && fen[1] == 0) w = set_fen(START_FEN);
    else w = set_fen(fen);
    if(w < 0){ printf("Bad FEN.\n"); return; }

    int human = (tolower((unsigned char)col) == 'b') ? 0 : 1;
    int flip  = !human;          // playing Black -> Black's pieces at the bottom

    while(1){
        print_board(flip);
        if(announce(w)) break;

        if(w == human){
            Move m;
            char s[16];
            while(1){
                printf("Move (e.g. e2e4, e7e8q, O-O, 'flip', 'quit'): ");
                if(scanf("%15s", s) != 1) return;
                for(char *p = s; *p; p++) *p = (char)tolower((unsigned char)*p);
                if(!strcmp(s, "quit")) return;
                if(!strcmp(s, "flip")){ flip = !flip; print_board(flip); continue; }
                if(parse_move(s, w, &m)) break;
                printf("Illegal move.\n");
            }
            Undo u;
            make_move(m, &u);
        } else {
            printf("Thinking...\n");
            Move m = best(w, secs, 64);
            if(m.r1 < 0) break;
            printf("Engine: ");
            print_move(m);
            printf("\n");
            Undo u;
            make_move(m, &u);
        }
        w = !w;
    }
}

// ================= UCI / GUI SUPPORT =================
// Run as:  ./chess uci
// Standard UCI (uci, isready, ucinewgame, position, go, quit) so the engine works in
// Arena GUI, Cute Chess, etc. Extra command "legal" feeds the browser board:
//   fen <fen> / status <name> / checksq <sq|-> / legal <uci:san> ...
static int uci_w = 1;

static void get_fen(int w, char *out){
    char *p = out;
    for(int r = 0; r < 8; r++){
        int empty = 0;
        for(int c = 0; c < 8; c++){
            char ch = board[r][c];
            if(ch == '.') empty++;
            else { if(empty){ *p++ = (char)('0' + empty); empty = 0; } *p++ = ch; }
        }
        if(empty) *p++ = (char)('0' + empty);
        if(r < 7) *p++ = '/';
    }
    *p++ = ' '; *p++ = w ? 'w' : 'b'; *p++ = ' ';
    if(!castle) *p++ = '-';
    else {
        if(castle & 1) *p++ = 'K';
        if(castle & 2) *p++ = 'Q';
        if(castle & 4) *p++ = 'k';
        if(castle & 8) *p++ = 'q';
    }
    *p++ = ' ';
    if(ep_c >= 0){ *p++ = (char)('a' + ep_c); *p++ = (char)('0' + 8 - ep_r); }
    else *p++ = '-';
    *p = 0;
    sprintf(p, " %d %d", half, 1 + (hist_len - 1) / 2);
}

// Standard algebraic notation for a legal move m (out needs >= 16 bytes).
static void move_san(Move m, int w, MoveList *legal, char *out){
    int n = 0;
    char piece = (char)toupper(board[m.r1][m.c1]);
    int capture = (board[m.r2][m.c2] != '.') || m.flag == ENPASSANT;

    if(m.flag == CASTLE){
        const char *s = (m.c2 == 6) ? "O-O" : "O-O-O";
        while(*s) out[n++] = *s++;
    } else {
        if(piece == 'P'){
            if(capture){ out[n++] = (char)('a' + m.c1); out[n++] = 'x'; }
        } else {
            out[n++] = piece;
            int any = 0, file_clash = 0, rank_clash = 0;
            for(int i = 0; i < legal->count; i++){
                Move o = legal->list[i];
                if(o.r2 != m.r2 || o.c2 != m.c2) continue;
                if(o.r1 == m.r1 && o.c1 == m.c1) continue;
                if(board[o.r1][o.c1] != board[m.r1][m.c1]) continue;
                any = 1;
                if(o.c1 == m.c1) file_clash = 1;
                if(o.r1 == m.r1) rank_clash = 1;
            }
            if(any){
                if(!file_clash) out[n++] = (char)('a' + m.c1);
                else if(!rank_clash) out[n++] = (char)('0' + 8 - m.r1);
                else { out[n++] = (char)('a' + m.c1); out[n++] = (char)('0' + 8 - m.r1); }
            }
            if(capture) out[n++] = 'x';
        }
        out[n++] = (char)('a' + m.c2);
        out[n++] = (char)('0' + 8 - m.r2);
        if(m.flag == PROMOTION){ out[n++] = '='; out[n++] = (char)toupper(m.promo); }
    }

    Undo u;
    make_move(m, &u);
    if(in_check(!w)){
        MoveList *r = (MoveList*)malloc(sizeof(MoveList));
        gen_legal(!w, r);
        out[n++] = r->count ? '+' : '#';
        free(r);
    }
    undo_move(m, &u);
    out[n] = 0;
}

static void uci_legal(void){
    static const char *names[] = {"ok", "check", "mate", "stalemate", "fifty", "repetition", "material"};
    int w = uci_w;
    char fen[128];
    get_fen(w, fen);

    MoveList *ml = (MoveList*)malloc(sizeof(MoveList));
    gen_legal(w, ml);

    printf("fen %s\n", fen);
    printf("status %s\n", names[game_status(w)]);
    if(in_check(w)) printf("checksq %c%d\n", 'a' + ksq[w][1], 8 - ksq[w][0]);
    else            printf("checksq -\n");
    printf("legal");
    for(int i = 0; i < ml->count; i++){
        char u[8], s[16];
        move_uci(ml->list[i], u);
        move_san(ml->list[i], w, ml, s);
        printf(" %s:%s", u, s);
    }
    printf("\n");
    free(ml);
}

static void uci_position(char *line){
    char *mv = strstr(line, " moves");
    char *movestr = NULL;
    if(mv){ *mv = 0; movestr = mv + 6; }

    char *f = strstr(line, "fen ");
    int w = set_fen(f ? f + 4 : START_FEN);
    if(w < 0) w = set_fen(START_FEN);

    if(movestr){
        for(char *tok = strtok(movestr, " \t\r\n"); tok; tok = strtok(NULL, " \t\r\n")){
            Move m;
            if(!parse_move(tok, w, &m)) break;
            Undo u;
            make_move(m, &u);
            w = !w;
        }
    }
    uci_w = w;
}

static void uci_go(char *line){
    int depth = 0, infinite = 0;
    double movetime = 0, wtime = -1, btime = -1, winc = 0, binc = 0;

    char *tok = strtok(line, " \t\r\n");              // "go"
    while((tok = strtok(NULL, " \t\r\n"))){
        if(!strcmp(tok, "infinite")){ infinite = 1; continue; }
        char *val = strtok(NULL, " \t\r\n");
        if(!val) break;
        if(!strcmp(tok, "depth"))          depth = atoi(val);
        else if(!strcmp(tok, "movetime"))  movetime = atof(val);
        else if(!strcmp(tok, "wtime"))     wtime = atof(val);
        else if(!strcmp(tok, "btime"))     btime = atof(val);
        else if(!strcmp(tok, "winc"))      winc = atof(val);
        else if(!strcmp(tok, "binc"))      binc = atof(val);
    }

    double secs;
    double mine = uci_w ? wtime : btime, inc = uci_w ? winc : binc;
    if(movetime > 0)      secs = movetime / 1000.0;
    else if(mine >= 0){
        secs = (mine / 30.0 + inc / 2.0) / 1000.0;
        if(secs > mine / 2000.0) secs = mine / 2000.0;
        if(secs < 0.02) secs = 0.02;
    }
    else if(depth > 0)    secs = 0;
    else if(infinite)     secs = 10;
    else                  secs = 1;

    Move m = best(uci_w, secs, depth > 0 ? depth : 64);
    if(m.r1 < 0) printf("bestmove 0000\n");
    else { char u[8]; move_uci(m, u); printf("bestmove %s\n", u); }
}

static void uci_loop(void){
    verbose = 0;
    uci_mode = 1;
    set_fen(START_FEN);
    char line[4096], cmd[64];

    while(fgets(line, sizeof(line), stdin)){
        if(sscanf(line, "%63s", cmd) != 1) continue;

        if(!strcmp(cmd, "uci")){
            printf("id name Chess Arena Engine\n");
            printf("id author you\n");
            printf("option name UseLearning type check default true\n");
            printf("option name UseOpeningBook type check default true\n");
            printf("info string opening_book_positions %d\n", opening_book_count);
            printf("info string learned_games %d\n", learn_games);
            printf("uciok\n");
        }
        else if(!strcmp(cmd, "isready"))    printf("readyok\n");
        else if(!strcmp(cmd, "ucinewgame")) clear_tt();
        else if(!strcmp(cmd, "setoption")){
            if(strstr(line, "UseLearning")) use_learning = (strstr(line, "value false") == NULL);
            if(strstr(line, "UseOpeningBook")) use_opening_book = (strstr(line, "value false") == NULL);
        }
        else if(!strcmp(cmd, "position"))   uci_position(line);
        else if(!strcmp(cmd, "go"))         uci_go(line);
        else if(!strcmp(cmd, "legal"))      uci_legal();
        else if(!strcmp(cmd, "quit"))       break;
        fflush(stdout);
    }
}

// ================= MAIN =================
#ifndef NO_MAIN
int main(int argc, char **argv){
    ensure_init();
    srand((unsigned)time(NULL));
    load_learning();
    init_opening_book();

    if(argc > 1 && !strcmp(argv[1], "uci")){ uci_loop(); return 0; }   // GUI / UCI mode

    printf("Learning loaded: %d games\n", learn_games);
    while(1){
        printf("\n1.Play\n2.Train (self-play)\n3.Analyze\n4.Exit\nChoice: ");
        int c;
        if(scanf("%d", &c) != 1) break;

        if(c == 1)      play();
        else if(c == 2) train();
        else if(c == 3) analyze();
        else break;
    }
    return 0;
}
#endif