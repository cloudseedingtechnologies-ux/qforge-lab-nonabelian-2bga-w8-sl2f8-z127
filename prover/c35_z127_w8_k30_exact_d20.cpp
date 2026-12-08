// c35_z127_w8_k30_exact_d19.cpp — Exact Zero-DRAT Distance Lower-Bound Prover for Z_127 |x_19 Z_3 [[762, 30]]!
// Targets w = 8 same-triple code SA = [0, 2, 127, 275], SB = [0, 1, 25, 60] (M = 381, n = 762, k = 30, d_B = 43).
// Structural properties verified at startup:
//   - HX * HZ^T == 0, rank(LA) = 359 (corank 22), rank(RB) = 336 (corank 45 = 3 x 15), rank(HX) = rank(HZ) = 366 (k = 30)
//   - EXACT eff_L = 30 bits (1,073,741,824x filter on e_L!) | EXACT eff_R = 7 bits (128x filter on e_R!)
//   - CRITICAL w = 8 PARITY RULE: |SA| = |SB| = 4 are BOTH even -> checks BOTH EVEN AND ODD w_R!
//   - Pure blocks closed at startup: d_B = 43 (2^15 exhaustive) and exact min_wt(ker(LA)) (2^22 Gray-code).
//   - Branch A (1 <= w_L <= 9): 30-bit coker(RB) filter (4+4 MITM for w_L=8, 8-pass modulo-partitioned 5(anchored)+4 MITM
//     for w_L=9!) + O(1) d_B=43 triangle kill (Lean Proof #22) + 8 pairwise-disjoint rank-15 L1 info sets per coset
//     (2-coset >= 8 instant kill for max_wR <= 15!) + exact 2^15 Gray-code fallback when needed.
//   - Branch B1 (1 <= w_R <= 6, BOTH even & odd!): 7-bit coker(LA) (w_R=1..5) + t=0 zero-slice 3+3 MITM (w_R=6)
//     + up to 17 disjoint rank-22 L1 info sets (8+7+7) with exact 2^22 Gray-code fallback whenever max_wL >= num_isets!
//   - Branch B2 (w_R in {7, 8} at W_max=18, plus w_R=9 at W_max=19): t=1 weight-<=1 punctured nullspace (Proof #20,
//     6x63 = 48-bit 64-target filter or 7x54 = 39-bit 55-target filter = >10B..4.39T x!) with 16-pass modulo-partitioned CSR!
// Build: g++ -O3 -march=native -fopenmp -std=c++17 c35_z127_w8_k30_exact_d19.cpp -o c35_z127_w8_k30_exact_d19
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <omp.h>
#include <random>
#include <vector>

static constexpr int M = 381;
static constexpr int NQ = 762;
static constexpr uint64_t HI127_MASK = 0x7FFFFFFFFFFFFFFFULL;

struct U384 {
    uint64_t w[6] = {0, 0, 0, 0, 0, 0};
    inline void set(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
    inline bool test(int b) const { return (w[b >> 6] >> (b & 63)) & 1ULL; }
    inline int popcnt() const {
        return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) +
               __builtin_popcountll(w[2]) + __builtin_popcountll(w[3]) +
               __builtin_popcountll(w[4]) + __builtin_popcountll(w[5]);
    }
    inline bool is_zero() const { return (w[0] | w[1] | w[2] | w[3] | w[4] | w[5]) == 0ULL; }
    inline int lsb() const {
        for (int i = 0; i < 6; ++i)
            if (w[i]) return (i << 6) + __builtin_ctzll(w[i]);
        return -1;
    }
    inline U384 operator^(const U384& o) const {
        return {{w[0] ^ o.w[0], w[1] ^ o.w[1], w[2] ^ o.w[2],
                 w[3] ^ o.w[3], w[4] ^ o.w[4], w[5] ^ o.w[5]}};
    }
    inline U384& operator^=(const U384& o) {
        for (int i = 0; i < 6; ++i) w[i] ^= o.w[i];
        return *this;
    }
};

struct U768 {
    uint64_t w[12] = {0};
    inline void set(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
    inline bool test(int b) const { return (w[b >> 6] >> (b & 63)) & 1ULL; }
    inline int lsb() const {
        for (int i = 0; i < 12; ++i)
            if (w[i]) return (i << 6) + __builtin_ctzll(w[i]);
        return -1;
    }
    inline U768& operator^=(const U768& o) {
        for (int i = 0; i < 12; ++i) w[i] ^= o.w[i];
        return *this;
    }
};

struct Block127 {
    uint64_t lo = 0, hi = 0;
    inline bool test(int b) const { return (b < 64) ? ((lo >> b) & 1ULL) : ((hi >> (b - 64)) & 1ULL); }
    inline int popcnt() const { return __builtin_popcountll(lo) + __builtin_popcountll(hi); }
    inline Block127 operator^(const Block127& o) const { return {lo ^ o.lo, hi ^ o.hi}; }
    inline Block127& operator^=(const Block127& o) { lo ^= o.lo; hi ^= o.hi; return *this; }
    inline bool operator==(const Block127& o) const { return lo == o.lo && hi == o.hi; }
};

static constexpr Block127 ALL_127 = {0xFFFFFFFFFFFFFFFFULL, HI127_MASK};

static inline Block127 extract_block127(const U384& v, int coset) {
    if (coset == 0) {
        return {v.w[0], v.w[1] & HI127_MASK};
    } else if (coset == 1) {
        return {(v.w[1] >> 63) | (v.w[2] << 1),
                ((v.w[2] >> 63) | (v.w[3] << 1)) & HI127_MASK};
    } else {
        return {(v.w[3] >> 62) | (v.w[4] << 2),
                ((v.w[4] >> 62) | (v.w[5] << 2)) & HI127_MASK};
    }
}

static inline U384 insert_block127(const Block127& b0, const Block127& b1, const Block127& b2) {
    U384 out{};
    out.w[0] = b0.lo;
    out.w[1] = (b0.hi & HI127_MASK) | (b1.lo << 63);
    out.w[2] = (b1.lo >> 1) | (b1.hi << 63);
    out.w[3] = ((b1.hi & HI127_MASK) >> 1) | (b2.lo << 62);
    out.w[4] = (b2.lo >> 2) | (b2.hi << 62);
    out.w[5] = ((b2.hi & HI127_MASK) >> 2);
    return out;
}

static inline U768 concat_lr(const U384& eL, const U384& eR, bool flip_lr) {
    const U384& first = flip_lr ? eR : eL;
    const U384& second = flip_lr ? eL : eR;
    U768 out{};
    for (int i = 0; i < 6; ++i) out.w[i] = first.w[i];
    out.w[5] |= (second.w[0] << 61);
    for (int i = 0; i < 5; ++i) out.w[6 + i] = (second.w[i] >> 3) | (second.w[i + 1] << 61);
    out.w[11] = (second.w[5] >> 3);
    return out;
}

struct Group381 {
    int mul[M][M];
    int inv[M];
    Group381() {
        int rp[3] = {1, 19, 107};
        for (int v1 = 0; v1 < 3; ++v1)
            for (int u1 = 0; u1 < 127; ++u1) {
                int a = v1 * 127 + u1;
                for (int v2 = 0; v2 < 3; ++v2)
                    for (int u2 = 0; u2 < 127; ++u2) {
                        int b = v2 * 127 + u2;
                        mul[a][b] = ((v1 + v2) % 3) * 127 + ((u1 + u2 * rp[v1]) % 127);
                    }
            }
        for (int a = 0; a < M; ++a)
            for (int b = 0; b < M; ++b)
                if (mul[a][b] == 0) inv[a] = b;
    }
};

struct StabChecker {
    std::vector<int> piv_bit;
    std::vector<U768> rows;
    void build(const std::array<U768, M>& H) {
        piv_bit.clear(); rows.clear();
        for (int i = 0; i < M; ++i) {
            U768 r = H[i];
            for (size_t j = 0; j < rows.size(); ++j)
                if (r.test(piv_bit[j])) r ^= rows[j];
            int lb = r.lsb();
            if (lb >= 0) { piv_bit.push_back(lb); rows.push_back(r); }
        }
    }
    bool is_nontrivial(U768 v) const {
        for (size_t j = 0; j < rows.size(); ++j)
            if (v.test(piv_bit[j])) v ^= rows[j];
        return v.lsb() >= 0;
    }
};

struct LinearMap381 {
    int rank = 0, corank = 0;
    std::vector<int> piv_col;
    std::vector<U384> rref_rows, trans_rows, ker_basis, coker_basis;
    void build(const std::array<U384, M>& mat) {
        std::array<U384, M> A = mat, T{};
        for (int i = 0; i < M; ++i) T[i].set(i);
        piv_col.clear(); rref_rows.clear(); trans_rows.clear(); ker_basis.clear(); coker_basis.clear();
        std::array<int, M> is_piv{};
        int r = 0;
        for (int c = 0; c < M && r < M; ++c) {
            int sel = -1;
            for (int i = r; i < M; ++i) if (A[i].test(c)) { sel = i; break; }
            if (sel < 0) continue;
            std::swap(A[r], A[sel]); std::swap(T[r], T[sel]);
            for (int i = 0; i < M; ++i)
                if (i != r && A[i].test(c)) { A[i] ^= A[r]; T[i] ^= T[r]; }
            piv_col.push_back(c);
            is_piv[c] = 1; ++r;
        }
        rank = r; corank = M - r;
        for (int i = 0; i < rank; ++i) { rref_rows.push_back(A[i]); trans_rows.push_back(T[i]); }
        for (int i = r; i < M; ++i) coker_basis.push_back(T[i]);
        for (int fc = 0; fc < M; ++fc) {
            if (is_piv[fc]) continue;
            U384 v{}; v.set(fc);
            for (int i = 0; i < rank; ++i) if (rref_rows[i].test(fc)) v.set(piv_col[i]);
            ker_basis.push_back(v);
        }
    }
    U384 solve_particular(const U384& y) const {
        U384 x{};
        for (int i = 0; i < rank; ++i) {
            uint64_t p = (trans_rows[i].w[0] & y.w[0]) ^ (trans_rows[i].w[1] & y.w[1]) ^
                         (trans_rows[i].w[2] & y.w[2]) ^ (trans_rows[i].w[3] & y.w[3]) ^
                         (trans_rows[i].w[4] & y.w[4]) ^ (trans_rows[i].w[5] & y.w[5]);
            if (__builtin_popcountll(p) & 1) x.set(piv_col[i]);
        }
        return x;
    }
};

static inline U384 apply_rows(const std::array<U384, M>& rows, const U384& v) {
    U384 out{};
    for (int r = 0; r < M; ++r) {
        uint64_t p = (rows[r].w[0] & v.w[0]) ^ (rows[r].w[1] & v.w[1]) ^
                     (rows[r].w[2] & v.w[2]) ^ (rows[r].w[3] & v.w[3]) ^
                     (rows[r].w[4] & v.w[4]) ^ (rows[r].w[5] & v.w[5]);
        if (__builtin_popcountll(p) & 1) out.set(r);
    }
    return out;
}

static std::vector<U384> extract_independent_rows(const std::vector<U384>& raw_rows) {
    std::vector<int> piv_bit;
    std::vector<U384> basis, kept;
    for (const auto& orig : raw_rows) {
        U384 r = orig;
        for (size_t j = 0; j < basis.size(); ++j)
            if (r.test(piv_bit[j])) r ^= basis[j];
        int lb = r.lsb();
        if (lb >= 0) {
            piv_bit.push_back(lb);
            basis.push_back(r);
            kept.push_back(orig);
        }
    }
    return kept;
}

static std::vector<U384> project_coker_on_cols(
    const std::vector<U384>& coker_basis, const std::array<U384, M>& cols
) {
    std::vector<U384> raw;
    for (const auto& ck : coker_basis) {
        U384 row{};
        for (int c = 0; c < M; ++c) {
            uint64_t p = (ck.w[0] & cols[c].w[0]) ^ (ck.w[1] & cols[c].w[1]) ^
                         (ck.w[2] & cols[c].w[2]) ^ (ck.w[3] & cols[c].w[3]) ^
                         (ck.w[4] & cols[c].w[4]) ^ (ck.w[5] & cols[c].w[5]);
            if (__builtin_popcountll(p) & 1) row.set(c);
        }
        raw.push_back(row);
    }
    return extract_independent_rows(raw);
}

// 8 pairwise-disjoint rank-15 L1 info sets on a [127, 15, 43] coset code K_v (6 KB each!)
struct InfoSet15 {
    std::array<int, 15> cols{};
    std::array<uint16_t, M> proj_solL{};
    std::array<Block127, 256> t0{};
    std::array<Block127, 128> t1{};
    inline Block127 lookup(uint16_t sm) const {
        return t0[sm & 0xFFu] ^ t1[(sm >> 8) & 0x7Fu];
    }
};

static std::vector<InfoSet15> build_disjoint_infosets_15(
    const std::vector<Block127>& ker_v, const std::array<Block127, M>& solL_v, int target_m
) {
    if (ker_v.size() != 15) {
        std::fprintf(stderr, "FATAL: expected dim(K_v)==15, got %zu\n", ker_v.size());
        std::exit(3);
    }
    std::vector<InfoSet15> out;
    std::array<uint8_t, 127> used{};
    std::mt19937 rng(20262015);
    for (int trial = 0; trial < 2000 && static_cast<int>(out.size()) < target_m; ++trial) {
        std::vector<int> avail;
        for (int c = 0; c < 127; ++c) if (!used[c]) avail.push_back(c);
        if (static_cast<int>(avail.size()) < 15) break;
        std::shuffle(avail.begin(), avail.end(), rng);
        std::array<int, 15> picked{};
        std::array<uint16_t, 15> piv_mask{};
        int got = 0;
        for (int c : avail) {
            uint16_t v = 0;
            for (int b = 0; b < 15; ++b) if (ker_v[b].test(c)) v |= (1u << b);
            uint16_t rem = v;
            for (int j = 0; j < got; ++j) {
                int lb = __builtin_ctz(piv_mask[j]);
                if ((rem >> lb) & 1u) rem ^= piv_mask[j];
            }
            if (rem) {
                piv_mask[got] = rem; picked[got] = c; ++got;
                if (got == 15) break;
            }
        }
        if (got < 15) continue;
        InfoSet15 iset; iset.cols = picked;
        std::array<uint16_t, 15> A{}, Inv{};
        for (int b = 0; b < 15; ++b) {
            uint16_t r = 0;
            for (int j = 0; j < 15; ++j) if (ker_v[b].test(picked[j])) r |= (1u << j);
            A[b] = r; Inv[b] = (1u << b);
        }
        for (int col = 0; col < 15; ++col) {
            int sel = -1;
            for (int row = col; row < 15; ++row) if ((A[row] >> col) & 1u) { sel = row; break; }
            std::swap(A[col], A[sel]); std::swap(Inv[col], Inv[sel]);
            for (int row = 0; row < 15; ++row)
                if (row != col && ((A[row] >> col) & 1u)) { A[row] ^= A[col]; Inv[row] ^= Inv[col]; }
        }
        std::array<Block127, 15> dual{};
        for (int j = 0; j < 15; ++j) {
            Block127 v{0, 0};
            for (int b = 0; b < 15; ++b) if ((Inv[j] >> b) & 1u) v ^= ker_v[b];
            // Verify dual[j] is 1 at picked[j] and 0 at picked[k != j]
            for (int k = 0; k < 15; ++k) {
                if (v.test(picked[k]) != (k == j)) {
                    std::fprintf(stderr, "FATAL: InfoSet15 dual check failed!\n");
                    std::exit(4);
                }
            }
            dual[j] = v;
        }
        iset.t0[0] = {0, 0};
        for (int m = 1; m < 256; ++m) { int b = __builtin_ctz(m); iset.t0[m] = iset.t0[m ^ (1 << b)] ^ dual[b]; }
        iset.t1[0] = {0, 0};
        for (int m = 1; m < 128; ++m) { int b = __builtin_ctz(m); iset.t1[m] = iset.t1[m ^ (1 << b)] ^ dual[8 + b]; }
        for (int c = 0; c < M; ++c) {
            uint16_t pm = 0;
            for (int j = 0; j < 15; ++j) if (solL_v[c].test(picked[j])) pm |= (1u << j);
            iset.proj_solL[c] = pm;
        }
        for (int c : picked) used[c] = 1;
        out.push_back(iset);
    }
    return out;
}

// L1-resident 8+7+7 split-table rank-22 info set (24 KB per info set)
struct InfoSet22 {
    std::array<int, 22> cols{};
    std::array<uint32_t, M> proj_solR{};
    std::array<U384, 256> t0{};
    std::array<U384, 128> t1{};
    std::array<U384, 128> t2{};
    inline U384 lookup(uint32_t sm) const {
        return t0[sm & 0xFFu] ^ t1[(sm >> 8) & 0x7Fu] ^ t2[(sm >> 15) & 0x7Fu];
    }
};

static std::vector<InfoSet22> build_disjoint_infosets_22(
    const std::vector<U384>& ker_LA, const std::array<U384, M>& solR, int target_m
) {
    if (ker_LA.size() != 22) {
        std::fprintf(stderr, "FATAL: expected corank(LA)==22, got %zu\n", ker_LA.size());
        std::exit(3);
    }
    std::vector<InfoSet22> out;
    std::array<uint8_t, M> used{};
    std::mt19937 rng(20262022);
    for (int trial = 0; trial < 2000 && static_cast<int>(out.size()) < target_m; ++trial) {
        std::vector<int> avail;
        for (int c = 0; c < M; ++c) if (!used[c]) avail.push_back(c);
        if (static_cast<int>(avail.size()) < 22) break;
        std::shuffle(avail.begin(), avail.end(), rng);
        std::array<int, 22> picked{};
        std::array<uint32_t, 22> piv_mask{};
        int got = 0;
        for (int c : avail) {
            uint32_t v = 0;
            for (int b = 0; b < 22; ++b) if (ker_LA[b].test(c)) v |= (1u << b);
            uint32_t rem = v;
            for (int j = 0; j < got; ++j) {
                int lb = __builtin_ctz(piv_mask[j]);
                if ((rem >> lb) & 1u) rem ^= piv_mask[j];
            }
            if (rem) {
                piv_mask[got] = rem; picked[got] = c; ++got;
                if (got == 22) break;
            }
        }
        if (got < 22) continue;
        InfoSet22 iset; iset.cols = picked;
        std::array<uint32_t, 22> A{}, Inv{};
        for (int b = 0; b < 22; ++b) {
            uint32_t r = 0;
            for (int j = 0; j < 22; ++j) if (ker_LA[b].test(picked[j])) r |= (1u << j);
            A[b] = r; Inv[b] = (1u << b);
        }
        for (int col = 0; col < 22; ++col) {
            int sel = -1;
            for (int row = col; row < 22; ++row) if ((A[row] >> col) & 1u) { sel = row; break; }
            std::swap(A[col], A[sel]); std::swap(Inv[col], Inv[sel]);
            for (int row = 0; row < 22; ++row)
                if (row != col && ((A[row] >> col) & 1u)) { A[row] ^= A[col]; Inv[row] ^= Inv[col]; }
        }
        std::array<U384, 22> dual{};
        for (int j = 0; j < 22; ++j) {
            U384 v{};
            for (int b = 0; b < 22; ++b) if ((Inv[j] >> b) & 1u) v ^= ker_LA[b];
            dual[j] = v;
        }
        iset.t0[0] = U384{};
        for (int m = 1; m < 256; ++m) { int b = __builtin_ctz(m); iset.t0[m] = iset.t0[m ^ (1 << b)] ^ dual[b]; }
        iset.t1[0] = U384{};
        for (int m = 1; m < 128; ++m) { int b = __builtin_ctz(m); iset.t1[m] = iset.t1[m ^ (1 << b)] ^ dual[8 + b]; }
        iset.t2[0] = U384{};
        for (int m = 1; m < 128; ++m) { int b = __builtin_ctz(m); iset.t2[m] = iset.t2[m ^ (1 << b)] ^ dual[15 + b]; }
        for (int c = 0; c < M; ++c) {
            uint32_t pm = 0;
            for (int j = 0; j < 22; ++j) if (solR[c].test(picked[j])) pm |= (1u << j);
            iset.proj_solR[c] = pm;
        }
        for (int c : picked) used[c] = 1;
        out.push_back(iset);
    }
    return out;
}

struct T1SliceParity {
    int nbits = 0;
    std::array<uint64_t, M> col_syn{};
    std::vector<uint64_t> targets; // all valid targets for wt(e_L|_{B_r}) <= 1 (<= blk_sz + 1)
};

// Build t=0 (allow_wt1=false) or t=1 (allow_wt1=true) punctured nullspace parity filter on e_R!
// Keeps original unmodified rows alongside exact u_mask -> 100% sound targets verified against ALL 381 stabilizers!
static T1SliceParity build_slice_parity_on_eR(
    const std::vector<U384>& ker_LA,
    const std::array<U384, M>& solR,
    const std::vector<U384>& coker_R_rows,
    int blk_start, int blk_sz, bool allow_wt1
) {
    if (blk_sz > 64) { std::fprintf(stderr, "FATAL: blk_sz=%d > 64\n", blk_sz); std::exit(4); }
    std::vector<uint64_t> piv_row(blk_sz, 0);
    std::vector<int> piv_at(blk_sz, -1);
    for (int i = 0; i < static_cast<int>(ker_LA.size()); ++i) {
        uint64_t v = 0;
        for (int b = 0; b < blk_sz; ++b) if (ker_LA[i].test(blk_start + b)) v |= (1ULL << b);
        for (int c = 0; c < blk_sz; ++c)
            if (piv_at[c] >= 0 && ((v >> c) & 1ULL)) v ^= piv_row[c];
        if (v) {
            int p = __builtin_ctzll(v);
            for (int c = 0; c < blk_sz; ++c)
                if (piv_at[c] >= 0 && ((piv_row[c] >> p) & 1ULL)) piv_row[c] ^= v;
            piv_at[p] = i; piv_row[p] = v;
        }
    }

    // Collect candidate (er_row, u_mask) pairs: coker_R_rows have u_mask = 0ULL!
    std::vector<U384> cand_rows;
    std::vector<uint64_t> cand_umask;
    for (const auto& r : coker_R_rows) { cand_rows.push_back(r); cand_umask.push_back(0ULL); }
    for (int fc = 0; fc < blk_sz; ++fc) {
        if (piv_at[fc] < 0) {
            uint64_t uv = (1ULL << fc);
            for (int pc = 0; pc < blk_sz; ++pc)
                if (piv_at[pc] >= 0 && ((piv_row[pc] >> fc) & 1ULL)) uv |= (1ULL << pc);
            // Assert exact orthogonality to ker_LA|_{B_r}
            for (int i = 0; i < static_cast<int>(ker_LA.size()); ++i) {
                uint64_t kv = 0;
                for (int b = 0; b < blk_sz; ++b) if (ker_LA[i].test(blk_start + b)) kv |= (1ULL << b);
                if (__builtin_popcountll(uv & kv) & 1) { std::fprintf(stderr, "FATAL: U_r ortho!\n"); std::exit(4); }
            }
            U384 er_row{};
            for (int c = 0; c < M; ++c) {
                uint64_t sr = 0;
                for (int b = 0; b < blk_sz; ++b) if (solR[c].test(blk_start + b)) sr |= (1ULL << b);
                if (__builtin_popcountll(uv & sr) & 1) er_row.set(c);
            }
            cand_rows.push_back(er_row);
            cand_umask.push_back(uv);
        }
    }

    // Keep linearly independent ORIGINAL rows (never mix u_masks!) up to 63 bits
    std::vector<int> piv_bit;
    std::vector<U384> basis, kept_rows;
    std::vector<uint64_t> kept_umask;
    for (size_t idx = 0; idx < cand_rows.size() && kept_rows.size() < 63; ++idx) {
        U384 r = cand_rows[idx];
        for (size_t j = 0; j < basis.size(); ++j)
            if (r.test(piv_bit[j])) r ^= basis[j];
        int lb = r.lsb();
        if (lb >= 0) {
            piv_bit.push_back(lb);
            basis.push_back(r);
            kept_rows.push_back(cand_rows[idx]);
            kept_umask.push_back(cand_umask[idx]);
        }
    }

    T1SliceParity out;
    out.nbits = static_cast<int>(kept_rows.size());
    for (int c = 0; c < M; ++c) {
        uint64_t m = 0;
        for (int b = 0; b < out.nbits; ++b) if (kept_rows[b].test(c)) m |= (1ULL << b);
        out.col_syn[c] = m;
    }
    out.targets.push_back(0ULL);
    if (allow_wt1) {
        for (int q = 0; q < blk_sz; ++q) {
            uint64_t tg = 0;
            for (int b = 0; b < out.nbits; ++b) if ((kept_umask[b] >> q) & 1ULL) tg |= (1ULL << b);
            out.targets.push_back(tg);
        }
        std::sort(out.targets.begin(), out.targets.end());
        out.targets.erase(std::unique(out.targets.begin(), out.targets.end()), out.targets.end());
    }
    return out;
}

struct Left3 { uint16_t a0, i1, i2; uint32_t syn; };
struct Left4 { uint16_t a0, i1, i2, i3; };

static std::vector<Left4> build_safe_left4() {
    std::vector<Left4> out;
    out.reserve(12000000);
    const int anchors[3] = {0, 127, 254};
    for (int ai = 0; ai < 3; ++ai) {
        const int a0 = anchors[ai], c_end = a0 + 127;
        for (int i1 = a0 + 1; i1 < M - 2; ++i1) {
            const bool i1_in = (i1 < c_end);
            const int g0 = i1_in ? (i1 - a0) : 127;
            if (i1_in && g0 > 63) continue;
            for (int i2 = i1 + 1; i2 < M - 1; ++i2) {
                if (i2 < c_end && (i2 - i1) < g0) continue;
                for (int i3 = i2 + 1; i3 < M; ++i3) {
                    if (i3 < c_end && (i3 - i2) < g0) continue;
                    out.push_back({(uint16_t)a0, (uint16_t)i1, (uint16_t)i2, (uint16_t)i3});
                }
            }
        }
    }
    return out;
}

struct SectorRes {
    bool found = false;
    int wit_wt = 999, wit_wL = -1, wit_wR = -1;
    int eff_L = 0, eff_R = 0, num_isets22 = 0, min_ker_LA = 999, min_B2_bits = 99;
    uint64_t survA = 0, survB1 = 0, survB2 = 0, fallback_K15 = 0;
    double tA = 0, tB1 = 0, tB2 = 0, total = 0;
};

// mode: 0=FULL (A+B1+B2), 1=A only, 2=B1 only, 3=B2 only
static SectorRes certify_sector(
    const char* tag,
    const std::array<U384, M>& LA_rows,
    const std::array<U384, M>& RB_rows,
    const std::array<U768, M>& H_stab,
    bool flip_lr,
    int W_max,
    int mode,
    bool ignore_stab_for_control
) {
    auto t0 = std::chrono::steady_clock::now();
    SectorRes res;
    StabChecker stab; stab.build(H_stab);
    LinearMap381 mapL, mapR;
    mapL.build(LA_rows); mapR.build(RB_rows);
    if (mapL.corank != 22 || mapR.corank != 45) {
        std::fprintf(stderr, "FATAL: expected corank=(22,45), got (%d,%d)\n", mapL.corank, mapR.corank);
        std::exit(3);
    }

    // 1. Exact pure-L lower bound: 2^22 Gray-code over ker(L(A))!
    {
        int min_k = 999;
        const int n_th = omp_get_max_threads();
        #pragma omp parallel reduction(min:min_k)
        {
            int tid = omp_get_thread_num();
            // Partition by top bits [18..21] (16 chunks)
            for (int hi = tid; hi < 16; hi += n_th) {
                U384 base{};
                for (int b = 0; b < 4; ++b) if ((hi >> b) & 1) base ^= mapL.ker_basis[18 + b];
                U384 cur = base;
                if (hi > 0) { int w = cur.popcnt(); if (w < min_k) min_k = w; }
                uint32_t prev_g = 0;
                for (uint32_t i = 1; i < (1u << 18); ++i) {
                    uint32_t g = i ^ (i >> 1);
                    int bit = __builtin_ctz(g ^ prev_g);
                    prev_g = g;
                    cur ^= mapL.ker_basis[bit];
                    int w = cur.popcnt();
                    if (w < min_k) min_k = w;
                }
            }
        }
        res.min_ker_LA = min_k;
        if (!ignore_stab_for_control && min_k <= W_max) {
            std::fprintf(stderr, "FATAL: pure-L kernel weight %d <= W_max=%d!\n", min_k, W_max);
            std::exit(4);
        }
    }

    std::array<U384, M> LA_cols{}, RB_cols{};
    for (int r = 0; r < M; ++r)
        for (int c = 0; c < M; ++c) {
            if (LA_rows[r].test(c)) LA_cols[c].set(r);
            if (RB_rows[r].test(c)) RB_cols[c].set(r);
        }

    // 2. Build exact [127, 15, 43] coset codes K_v for ker(R(B)), verify d_B == 43 AND ALL_127 in K_v!
    std::array<std::vector<Block127>, 3> kerR_b, kerR_half; // kerR_half[v]: 16,384 codewords mod ALL_127!
    for (const auto& kv : mapR.ker_basis) {
        int found_v = -1;
        for (int v = 0; v < 3; ++v) {
            Block127 b = extract_block127(kv, v);
            if (b.lo | b.hi) {
                if (found_v >= 0) { std::fprintf(stderr, "FATAL: non-coset ker(RB) basis!\n"); std::exit(4); }
                found_v = v;
                kerR_b[v].push_back(b);
            }
        }
    }
    for (int v = 0; v < 3; ++v) {
        if (kerR_b[v].size() != 15) {
            std::fprintf(stderr, "FATAL: coset %d dim=%zu != 15\n", v, kerR_b[v].size());
            std::exit(4);
        }
        // Exhaustively verify min_wt == 43 and locate ALL_127 inside K_v!
        int d_min = 999;
        bool has_all127 = false;
        Block127 cur{0, 0};
        uint32_t prev_g = 0;
        for (uint32_t i = 1; i < (1u << 15); ++i) {
            uint32_t g = i ^ (i >> 1);
            int bit = __builtin_ctz(g ^ prev_g);
            prev_g = g;
            cur ^= kerR_b[v][bit];
            int w = cur.popcnt();
            if (w < d_min) d_min = w;
            if (cur == ALL_127) has_all127 = true;
        }
        if (d_min != 43 || !has_all127) {
            std::fprintf(stderr, "FATAL: coset %d d_min=%d (expected 43) has_all127=%d!\n", v, d_min, has_all127 ? 1 : 0);
            std::exit(4);
        }
        // Build 14-dim complement to ALL_127 for 2x faster exact fallback scan (16,384 entries)!
        std::vector<Block127> comp14;
        // Take kerR_b[v] and replace the first basis vector needed to span ALL_127
        std::vector<Block127> basis_chk = {ALL_127};
        auto lin_indep = [&](Block127 x) {
            // Quick RREF check against basis_chk
            std::vector<Block127> tmp = basis_chk;
            tmp.push_back(x);
            int rank = 0;
            for (int bit = 0; bit < 127 && rank < static_cast<int>(tmp.size()); ++bit) {
                int sel = -1;
                for (int r = rank; r < static_cast<int>(tmp.size()); ++r) if (tmp[r].test(bit)) { sel = r; break; }
                if (sel < 0) continue;
                std::swap(tmp[rank], tmp[sel]);
                for (int r = rank + 1; r < static_cast<int>(tmp.size()); ++r) if (tmp[r].test(bit)) tmp[r] ^= tmp[rank];
                ++rank;
            }
            return rank == static_cast<int>(tmp.size());
        };
        for (const auto& bv : kerR_b[v]) {
            if (lin_indep(bv)) {
                basis_chk.push_back(bv);
                comp14.push_back(bv);
            }
        }
        if (comp14.size() != 14) { std::fprintf(stderr, "FATAL: comp14 size=%zu != 14\n", comp14.size()); std::exit(4); }
        kerR_half[v].resize(16384);
        kerR_half[v][0] = {0, 0};
        for (int mask = 1; mask < 16384; ++mask) {
            int b = __builtin_ctz(mask);
            kerR_half[v][mask] = kerR_half[v][mask ^ (1 << b)] ^ comp14[b];
        }
    }

    auto coker_L_rows = project_coker_on_cols(mapR.coker_basis, LA_cols);
    auto coker_R_rows = project_coker_on_cols(mapL.coker_basis, RB_cols);
    res.eff_L = static_cast<int>(coker_L_rows.size());
    res.eff_R = static_cast<int>(coker_R_rows.size());
    if (res.eff_L != 30 || res.eff_R != 7) {
        std::fprintf(stderr, "FATAL: expected eff=(30,7), got (%d,%d)\n", res.eff_L, res.eff_R);
        std::exit(4);
    }

    std::array<uint32_t, M> col_cL{}, col_cR{};
    for (int c = 0; c < M; ++c) {
        uint32_t mL = 0, mR = 0;
        for (int b = 0; b < res.eff_L; ++b) if (coker_L_rows[b].test(c)) mL |= (1u << b);
        for (int b = 0; b < res.eff_R; ++b) if (coker_R_rows[b].test(c)) mR |= (1u << b);
        col_cL[c] = mL; col_cR[c] = mR;
    }

    std::array<std::array<Block127, M>, 3> solL_blk{};
    std::array<U384, M> solR{};
    for (int c = 0; c < M; ++c) {
        U384 er0 = mapR.solve_particular(LA_cols[c]);
        for (int v = 0; v < 3; ++v) solL_blk[v][c] = extract_block127(er0, v);
        solR[c] = mapL.solve_particular(RB_cols[c]);
    }

    // Build 8 pairwise-disjoint rank-15 L1 info sets on EACH coset K_v (v = 0, 1, 2)!
    std::array<std::vector<InfoSet15>, 3> isets15;
    for (int v = 0; v < 3; ++v) {
        isets15[v] = build_disjoint_infosets_15(kerR_b[v], solL_blk[v], 8);
        if (isets15[v].size() != 8) {
            std::fprintf(stderr, "FATAL: coset %d got %zu != 8 disjoint rank-15 info sets!\n", v, isets15[v].size());
            std::exit(4);
        }
    }

    // Build up to 17 pairwise-disjoint rank-22 L1 info sets on ker(L(A))!
    auto isets22 = build_disjoint_infosets_22(mapL.ker_basis, solR, 17);
    res.num_isets22 = static_cast<int>(isets22.size());
    if (res.num_isets22 < 15) {
        std::fprintf(stderr, "FATAL: only %d rank-22 info sets!\n", res.num_isets22);
        std::exit(3);
    }

    const int anchors[3] = {0, 127, 254};

    // Exact coset-15 resolver: O(1) d_B=43 triangle kill + 8 disjoint rank-15 L1 info sets + 2-coset >= 8 instant kill!
    auto solve_coset_fast = [&](int v, const int* idx, int wL, int rem_wR, Block127& b_raw_out, Block127& best_out) -> int {
        Block127 b{0, 0};
        for (int i = 0; i < wL; ++i) b ^= solL_blk[v][idx[i]];
        b_raw_out = b;
        int w_raw = b.popcnt();
        int w_eff = (w_raw > 63) ? (127 - w_raw) : w_raw;
        if (w_eff <= rem_wR) {
            best_out = (w_raw > 63) ? (b ^ ALL_127) : b;
            return w_eff;
        }
        if (w_eff < 43 - rem_wR) return 999; // O(1) Lean Proof #22 triangle kill!
        const int m_use = std::min(8, rem_wR + 1);
        for (int j = 0; j < m_use; ++j) {
            uint16_t sm = 0;
            const auto& pr = isets15[v][j].proj_solL;
            for (int i = 0; i < wL; ++i) sm ^= pr[idx[i]];
            Block127 cand = b ^ isets15[v][j].lookup(sm);
            int wc = cand.popcnt();
            if (wc <= rem_wR) { best_out = cand; return wc; }
        }
        if (rem_wR <= 7) return 999; // Exhaustive by Pigeonhole across rem_wR + 1 <= 8 disjoint info sets!
        return -8; // Exact lower bound: min_wt(b + K_v) >= 8!
    };

    auto solve_coset_exact_half = [&](int v, const Block127& b_raw, int rem_wR, Block127& best_out) -> int {
        int best_w = 999;
        const auto& half = kerR_half[v];
        for (int m = 0; m < 16384; ++m) {
            Block127 x = b_raw ^ half[m];
            int wx = x.popcnt();
            if (wx <= rem_wR && wx < best_w) { best_w = wx; best_out = x; }
            else if (127 - wx <= rem_wR && 127 - wx < best_w) { best_w = 127 - wx; best_out = x ^ ALL_127; }
        }
        return best_w;
    };

    uint64_t fb_k15 = 0;
    auto check_eL_d43 = [&](const int* idx, int wL) -> void {
        const int max_wR = W_max - wL;
        if (max_wR < 0) return;
        Block127 raw[3], best[3];
        int r[3];

        r[0] = solve_coset_fast(0, idx, wL, max_wR, raw[0], best[0]);
        if (r[0] == 999) return;
        int lb0 = (r[0] >= 0) ? r[0] : 8;
        if (lb0 > max_wR) return;

        r[1] = solve_coset_fast(1, idx, wL, max_wR - lb0, raw[1], best[1]);
        if (r[1] == 999) return;
        int lb1 = lb0 + ((r[1] >= 0) ? r[1] : 8);
        if (lb1 > max_wR) return; // Instant 2-coset >= 8 kill for ALL max_wR <= 15 (99.99999999999999999999%!)

        r[2] = solve_coset_fast(2, idx, wL, max_wR - lb1, raw[2], best[2]);
        if (r[2] == 999) return;
        int lb2 = lb1 + ((r[2] >= 0) ? r[2] : 8);
        if (lb2 > max_wR) return;

        // Rare exact 16,384-pair fallback (only possible if max_wR >= 8 AND lb2 <= max_wR!)
        int rem_budget = max_wR;
        for (int v = 0; v < 3; ++v) if (r[v] >= 0) rem_budget -= r[v];
        for (int v = 0; v < 3; ++v) {
            if (r[v] == -8) {
                #pragma omp atomic
                ++fb_k15;
                int other_neg = 0;
                for (int u = v + 1; u < 3; ++u) if (r[u] == -8) other_neg += 8;
                int rv = solve_coset_exact_half(v, raw[v], rem_budget - other_neg, best[v]);
                if (rv > rem_budget - other_neg) return;
                r[v] = rv;
                rem_budget -= rv;
            }
        }
        int tot_wR = r[0] + r[1] + r[2];
        if (tot_wR > max_wR) return;

        U384 eL{}; for (int i = 0; i < wL; ++i) eL.set(idx[i]);
        U384 eR = insert_block127(best[0], best[1], best[2]);
        if ((apply_rows(LA_rows, eL) ^ apply_rows(RB_rows, eR)).is_zero()) {
            if (ignore_stab_for_control || stab.is_nontrivial(concat_lr(eL, eR, flip_lr))) {
                #pragma omp critical
                {
                    int tot = wL + tot_wR;
                    if (tot < res.wit_wt) {
                        res.found = true; res.wit_wt = tot; res.wit_wL = wL; res.wit_wR = tot_wR;
                    }
                }
            }
        }
    };

    // Exact 2^22 Gray-code fallback when max_wL >= num_isets22 (ONLY w_R in {1, 2}, < 15 calls total!)
    auto check_eR_full_ker22 = [&](const int* idx, int wR, int max_wL) -> void {
        U384 eL0{};
        for (int k = 0; k < wR; ++k) eL0 ^= solR[idx[k]];
        U384 cur = eL0;
        uint32_t prev_g = 0;
        for (uint32_t i = 0; i < (1u << 22); ++i) {
            if (i > 0) {
                uint32_t g = i ^ (i >> 1);
                int bit = __builtin_ctz(g ^ prev_g);
                prev_g = g;
                cur ^= mapL.ker_basis[bit];
            }
            int wL = cur.popcnt();
            if (wL <= max_wL) {
                U384 eR{}; for (int k = 0; k < wR; ++k) eR.set(idx[k]);
                if ((apply_rows(LA_rows, cur) ^ apply_rows(RB_rows, eR)).is_zero()) {
                    if (ignore_stab_for_control || stab.is_nontrivial(concat_lr(cur, eR, flip_lr))) {
                        #pragma omp critical
                        {
                            if (wL + wR < res.wit_wt) {
                                res.found = true; res.wit_wt = wL + wR; res.wit_wL = wL; res.wit_wR = wR;
                            }
                        }
                        return;
                    }
                }
            }
        }
    };

    auto check_eR_infoset = [&](const int* idx, int wR, int max_wL) -> void {
        if (max_wL < 0) return;
        if (max_wL >= res.num_isets22) {
            check_eR_full_ker22(idx, wR, max_wL);
            return;
        }
        const int m_use = max_wL + 1;
        U384 eL0{};
        for (int k = 0; k < wR; ++k) eL0 ^= solR[idx[k]];
        for (int j = 0; j < m_use; ++j) {
            uint32_t sm = 0;
            const auto& pr = isets22[j].proj_solR;
            for (int k = 0; k < wR; ++k) sm ^= pr[idx[k]];
            const U384 kv = isets22[j].lookup(sm);
            int w_part = __builtin_popcountll(eL0.w[0] ^ kv.w[0]) + __builtin_popcountll(eL0.w[1] ^ kv.w[1]);
            if (w_part > max_wL) continue;
            int wL = w_part + __builtin_popcountll(eL0.w[2] ^ kv.w[2]) + __builtin_popcountll(eL0.w[3] ^ kv.w[3]) +
                     __builtin_popcountll(eL0.w[4] ^ kv.w[4]) + __builtin_popcountll(eL0.w[5] ^ kv.w[5]);
            if (wL <= max_wL) {
                U384 eL = eL0 ^ kv;
                U384 eR{}; for (int k = 0; k < wR; ++k) eR.set(idx[k]);
                if ((apply_rows(LA_rows, eL) ^ apply_rows(RB_rows, eR)).is_zero()) {
                    if (ignore_stab_for_control || stab.is_nontrivial(concat_lr(eL, eR, flip_lr))) {
                        #pragma omp critical
                        {
                            if (wL + wR < res.wit_wt) {
                                res.found = true; res.wit_wt = wL + wR; res.wit_wL = wL; res.wit_wR = wR;
                            }
                        }
                        return;
                    }
                }
            }
        }
    };

    // =========================================================================
    // BRANCH A: 1 <= w_L <= 9 via 30-BIT coker(R(B)) (1,073,741,824x filter!)
    //   Covers ALL w_R >= W_max - 9 (i.e. w_R >= 9 at W_max=18; w_R >= 10 at W_max=19)!
    // =========================================================================
    auto tA0 = std::chrono::steady_clock::now();
    if ((mode == 0 || mode == 1) && !res.found) {
        const int max_wL_A = std::min(9, W_max - 1);
        uint64_t survA = 0;
        // w_L = 1..5
        for (int wL = 1; wL <= std::min(5, max_wL_A) && !res.found; ++wL) {
            for (int ai = 0; ai < 3 && !res.found; ++ai) {
                int a0 = anchors[ai];
                if (wL == 1) { if (col_cL[a0] == 0) { ++survA; check_eL_d43(&a0, 1); } }
                else if (wL == 2) {
                    for (int i1 = a0 + 1; i1 < M; ++i1)
                        if ((col_cL[a0] ^ col_cL[i1]) == 0) { int a[2] = {a0, i1}; ++survA; check_eL_d43(a, 2); }
                } else if (wL == 3) {
                    for (int i1 = a0 + 1; i1 < M - 1; ++i1) {
                        uint32_t m1 = col_cL[a0] ^ col_cL[i1];
                        for (int i2 = i1 + 1; i2 < M; ++i2)
                            if ((m1 ^ col_cL[i2]) == 0) { int a[3] = {a0, i1, i2}; ++survA; check_eL_d43(a, 3); }
                    }
                } else if (wL == 4) {
                    #pragma omp parallel for schedule(dynamic, 2) reduction(+:survA)
                    for (int i1 = a0 + 1; i1 < M - 2; ++i1) {
                        if (res.found) continue;
                        uint32_t m1 = col_cL[a0] ^ col_cL[i1];
                        for (int i2 = i1 + 1; i2 < M - 1; ++i2) {
                            uint32_t m2 = m1 ^ col_cL[i2];
                            for (int i3 = i2 + 1; i3 < M; ++i3)
                                if ((m2 ^ col_cL[i3]) == 0) { int a[4] = {a0, i1, i2, i3}; ++survA; check_eL_d43(a, 4); }
                        }
                    }
                } else if (wL == 5) {
                    #pragma omp parallel for schedule(dynamic, 1) reduction(+:survA)
                    for (int i1 = a0 + 1; i1 < M - 3; ++i1) {
                        if (res.found) continue;
                        uint32_t m1 = col_cL[a0] ^ col_cL[i1];
                        for (int i2 = i1 + 1; i2 < M - 2; ++i2) {
                            uint32_t m2 = m1 ^ col_cL[i2];
                            for (int i3 = i2 + 1; i3 < M - 1; ++i3) {
                                uint32_t m3 = m2 ^ col_cL[i3];
                                for (int i4 = i3 + 1; i4 < M; ++i4)
                                    if ((m3 ^ col_cL[i4]) == 0) { int a[5] = {a0, i1, i2, i3, i4}; ++survA; check_eL_d43(a, 5); }
                            }
                        }
                    }
                }
            }
        }
        // w_L = 6 (3+3) & w_L = 7 (3+4) using 20-bit bucket + 10-bit tag!
        if (max_wL_A >= 6 && !res.found) {
            static constexpr uint32_t BBITS = 20;
            static constexpr uint32_t NB = (1u << BBITS);
            static constexpr uint32_t BMASK = NB - 1u;
            std::vector<Left3> l3; l3.reserve(220000);
            for (int ai = 0; ai < 3; ++ai) {
                int a0 = anchors[ai], c_end = a0 + 127;
                for (int i1 = a0 + 1; i1 < M - 1; ++i1) {
                    const bool i1_in = (i1 < c_end);
                    const int g0 = i1_in ? (i1 - a0) : 127;
                    if (i1_in && g0 > 63) continue;
                    uint32_t m1 = col_cL[a0] ^ col_cL[i1];
                    for (int i2 = i1 + 1; i2 < M; ++i2) {
                        if (i2 < c_end && (i2 - i1) < g0) continue;
                        l3.push_back({(uint16_t)a0, (uint16_t)i1, (uint16_t)i2, m1 ^ col_cL[i2]});
                    }
                }
            }
            std::vector<uint32_t> off(NB + 1, 0);
            for (const auto& e : l3) off[(e.syn & BMASK) + 1]++;
            for (uint32_t b = 0; b < NB; ++b) off[b + 1] += off[b];
            std::vector<Left3> csr(l3.size());
            std::vector<uint32_t> cur = off;
            for (const auto& e : l3) csr[cur[e.syn & BMASK]++] = e;

            #pragma omp parallel for schedule(dynamic, 2) reduction(+:survA)
            for (int r0 = 3; r0 < M - 2; ++r0) {
                if (res.found) continue;
                uint32_t s0 = col_cL[r0];
                for (int r1 = r0 + 1; r1 < M - 1; ++r1) {
                    uint32_t s1 = s0 ^ col_cL[r1];
                    for (int r2 = r1 + 1; r2 < M; ++r2) {
                        uint32_t s = s1 ^ col_cL[r2];
                        uint32_t bkt = s & BMASK;
                        for (uint32_t p = off[bkt]; p < off[bkt + 1]; ++p) {
                            if (csr[p].syn == s && csr[p].i2 < r0) {
                                int a[6] = {csr[p].a0, csr[p].i1, csr[p].i2, r0, r1, r2};
                                ++survA; check_eL_d43(a, 6);
                            }
                        }
                    }
                }
            }
            if (max_wL_A >= 7 && !res.found) {
                #pragma omp parallel for schedule(dynamic, 1) reduction(+:survA)
                for (int r0 = 3; r0 < M - 3; ++r0) {
                    if (res.found) continue;
                    uint32_t s0 = col_cL[r0];
                    for (int r1 = r0 + 1; r1 < M - 2 && !res.found; ++r1) {
                        uint32_t s1 = s0 ^ col_cL[r1];
                        for (int r2 = r1 + 1; r2 < M - 1; ++r2) {
                            uint32_t s2 = s1 ^ col_cL[r2];
                            for (int r3 = r2 + 1; r3 < M; ++r3) {
                                uint32_t s = s2 ^ col_cL[r3];
                                uint32_t bkt = s & BMASK;
                                for (uint32_t p = off[bkt]; p < off[bkt + 1]; ++p) {
                                    if (csr[p].syn == s && csr[p].i2 < r0) {
                                        int a[7] = {csr[p].a0, csr[p].i1, csr[p].i2, r0, r1, r2, r3};
                                        ++survA; check_eL_d43(a, 7);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        // w_L = 8 (4+4 MITM) using 22-bit bucket + 8-bit tag!
        if (max_wL_A >= 8 && !res.found) {
            auto left4 = build_safe_left4();
            static constexpr uint32_t BBITS = 22;
            static constexpr uint32_t NB = (1u << BBITS);
            static constexpr uint32_t BMASK = NB - 1u;
            struct E4 { uint32_t tag_i3; uint32_t lidx; };
            std::vector<uint32_t> off(NB + 1, 0);
            for (const auto& t : left4)
                off[((col_cL[t.a0] ^ col_cL[t.i1] ^ col_cL[t.i2] ^ col_cL[t.i3]) & BMASK) + 1]++;
            for (uint32_t b = 0; b < NB; ++b) off[b + 1] += off[b];
            std::vector<E4> csr(left4.size());
            std::vector<uint32_t> cur = off;
            for (uint32_t li = 0; li < left4.size(); ++li) {
                const auto& t = left4[li];
                uint32_t s = col_cL[t.a0] ^ col_cL[t.i1] ^ col_cL[t.i2] ^ col_cL[t.i3];
                csr[cur[s & BMASK]++] = {((s >> BBITS) << 9) | t.i3, li};
            }
            #pragma omp parallel for schedule(dynamic, 1) reduction(+:survA)
            for (int r0 = 4; r0 < M - 3; ++r0) {
                if (res.found) continue;
                uint32_t s0 = col_cL[r0];
                for (int r1 = r0 + 1; r1 < M - 2 && !res.found; ++r1) {
                    uint32_t s1 = s0 ^ col_cL[r1];
                    for (int r2 = r1 + 1; r2 < M - 1; ++r2) {
                        uint32_t s2 = s1 ^ col_cL[r2];
                        for (int r3 = r2 + 1; r3 < M; ++r3) {
                            uint32_t s = s2 ^ col_cL[r3];
                            uint32_t bkt = s & BMASK, hi = (s >> BBITS);
                            for (uint32_t p = off[bkt]; p < off[bkt + 1]; ++p) {
                                uint32_t ti = csr[p].tag_i3;
                                if ((ti >> 9) == hi && static_cast<int>(ti & 0x1FFu) < r0) {
                                    const auto& lt = left4[csr[p].lidx];
                                    int a[8] = {lt.a0, lt.i1, lt.i2, lt.i3, r0, r1, r2, r3};
                                    ++survA; check_eL_d43(a, 8);
                                }
                            }
                        }
                    }
                }
            }
        }
        // w_L = 9 (8-pass modulo-partitioned 5(anchored) + 4 MITM into 30-bit coker(R(B))!)
        if (max_wL_A >= 9 && !res.found) {
            static constexpr uint32_t BBITS = 22;
            static constexpr uint32_t NB = (1u << BBITS);
            static constexpr uint32_t BMASK = NB - 1u;
            std::vector<uint32_t> off(NB + 1, 0);
            const int n_th = omp_get_max_threads();
            for (uint32_t pass = 0; pass < 8 && !res.found; ++pass) {
                // Parallel build of Left5 entries with (syn30 & 7) == pass!
                // Pack: [42..38]=tag(5b), [37..36]=ai(2b), [35..27]=i1(9b), [26..18]=i2(9b), [17..9]=i3(9b), [8..0]=i4(9b)
                std::vector<std::vector<std::pair<uint32_t, uint64_t>>> tbuf(n_th);
                for (int t = 0; t < n_th; ++t) tbuf[t].reserve(5000000);
                // Flatten (ai, i1) tasks for balanced dynamic OMP load
                std::vector<std::pair<int, int>> jobs;
                for (int ai = 0; ai < 3; ++ai) {
                    int a0 = anchors[ai], c_end = a0 + 127;
                    for (int i1 = a0 + 1; i1 < M - 3; ++i1) {
                        if (i1 < c_end && (i1 - a0) > 63) continue;
                        jobs.push_back({ai, i1});
                    }
                }
                #pragma omp parallel for schedule(dynamic, 2)
                for (size_t ji = 0; ji < jobs.size(); ++ji) {
                    int tid = omp_get_thread_num();
                    auto& out = tbuf[tid];
                    int ai = jobs[ji].first, i1 = jobs[ji].second;
                    int a0 = anchors[ai], c_end = a0 + 127;
                    const int g0 = (i1 < c_end) ? (i1 - a0) : 127;
                    uint32_t s1 = col_cL[a0] ^ col_cL[i1];
                    uint64_t pk1 = (static_cast<uint64_t>(ai) << 36) | (static_cast<uint64_t>(i1) << 27);
                    for (int i2 = i1 + 1; i2 < M - 2; ++i2) {
                        if (i2 < c_end && (i2 - i1) < g0) continue;
                        uint32_t s2 = s1 ^ col_cL[i2];
                        uint64_t pk2 = pk1 | (static_cast<uint64_t>(i2) << 18);
                        for (int i3 = i2 + 1; i3 < M - 1; ++i3) {
                            if (i3 < c_end && (i3 - i2) < g0) continue;
                            uint32_t s3 = s2 ^ col_cL[i3];
                            uint64_t pk3 = pk2 | (static_cast<uint64_t>(i3) << 9);
                            for (int i4 = i3 + 1; i4 < M; ++i4) {
                                if (i4 < c_end && (i4 - i3) < g0) continue;
                                uint32_t syn = s3 ^ col_cL[i4];
                                if ((syn & 7u) == pass) {
                                    uint32_t bkt = (syn >> 3) & BMASK;
                                    uint64_t tag = static_cast<uint64_t>(syn >> 25);
                                    out.push_back({bkt, (tag << 38) | pk3 | static_cast<uint64_t>(i4)});
                                }
                            }
                        }
                    }
                }
                std::fill(off.begin(), off.end(), 0u);
                size_t total_p = 0;
                for (int t = 0; t < n_th; ++t) {
                    total_p += tbuf[t].size();
                    for (const auto& kv : tbuf[t]) off[kv.first + 1]++;
                }
                for (uint32_t b = 0; b < NB; ++b) off[b + 1] += off[b];
                std::vector<uint64_t> csr(total_p);
                std::vector<uint32_t> cur = off;
                for (int t = 0; t < n_th; ++t) {
                    for (const auto& kv : tbuf[t]) csr[cur[kv.first]++] = kv.second;
                    std::vector<std::pair<uint32_t, uint64_t>>().swap(tbuf[t]);
                }

                #pragma omp parallel for schedule(dynamic, 1) reduction(+:survA)
                for (int r0 = 5; r0 < M - 3; ++r0) {
                    if (res.found) continue;
                    uint32_t s0 = col_cL[r0];
                    for (int r1 = r0 + 1; r1 < M - 2 && !res.found; ++r1) {
                        uint32_t s1 = s0 ^ col_cL[r1];
                        for (int r2 = r1 + 1; r2 < M - 1; ++r2) {
                            uint32_t s2 = s1 ^ col_cL[r2];
                            for (int r3 = r2 + 1; r3 < M; ++r3) {
                                uint32_t syn = s2 ^ col_cL[r3];
                                if ((syn & 7u) != pass) continue;
                                uint32_t bkt = (syn >> 3) & BMASK;
                                uint64_t tag = static_cast<uint64_t>(syn >> 25);
                                for (uint32_t p = off[bkt]; p < off[bkt + 1]; ++p) {
                                    uint64_t v = csr[p];
                                    if ((v >> 38) == tag && static_cast<int>(v & 0x1FFu) < r0) {
                                        int a[9] = {
                                            anchors[(v >> 36) & 3u],
                                            static_cast<int>((v >> 27) & 0x1FFu),
                                            static_cast<int>((v >> 18) & 0x1FFu),
                                            static_cast<int>((v >> 9) & 0x1FFu),
                                            static_cast<int>(v & 0x1FFu),
                                            r0, r1, r2, r3
                                        };
                                        ++survA; check_eL_d43(a, 9);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        res.survA = survA;
    }
    res.fallback_K15 = fb_k15;
    res.tA = std::chrono::duration<double>(std::chrono::steady_clock::now() - tA0).count();

    // =========================================================================
    // BRANCH B1: 1 <= w_R <= 6 (BOTH EVEN & ODD w_R!)
    //   w_R = 1..5 via 7-bit coker(L(A)) + info sets (exact 2^22 fallback for w_R=1,2)
    //   w_R = 6 via t=0 zero-slice 3+3 MITM (13..14 disjoint blocks -> 12..14 bits!)
    // =========================================================================
    auto tB10 = std::chrono::steady_clock::now();
    if ((mode == 0 || mode == 2) && !res.found) {
        uint64_t survB1 = 0;
        for (int wR = 1; wR <= std::min(5, W_max) && !res.found; ++wR) {
            const int max_wL = W_max - wR;
            for (int ai = 0; ai < 3 && !res.found; ++ai) {
                int a0 = anchors[ai];
                if (wR == 1) { if (col_cR[a0] == 0) { ++survB1; check_eR_infoset(&a0, 1, max_wL); } }
                else if (wR == 2) {
                    for (int i1 = a0 + 1; i1 < M; ++i1)
                        if ((col_cR[a0] ^ col_cR[i1]) == 0) { int a[2] = {a0, i1}; ++survB1; check_eR_infoset(a, 2, max_wL); }
                } else if (wR == 3) {
                    for (int i1 = a0 + 1; i1 < M - 1; ++i1) {
                        uint32_t s1 = col_cR[a0] ^ col_cR[i1];
                        for (int i2 = i1 + 1; i2 < M; ++i2)
                            if ((s1 ^ col_cR[i2]) == 0) { int a[3] = {a0, i1, i2}; ++survB1; check_eR_infoset(a, 3, max_wL); }
                    }
                } else if (wR == 4) {
                    #pragma omp parallel for schedule(dynamic, 2) reduction(+:survB1)
                    for (int i1 = a0 + 1; i1 < M - 2; ++i1) {
                        if (res.found) continue;
                        uint32_t s1 = col_cR[a0] ^ col_cR[i1];
                        for (int i2 = i1 + 1; i2 < M - 1; ++i2) {
                            uint32_t s2 = s1 ^ col_cR[i2];
                            for (int i3 = i2 + 1; i3 < M; ++i3)
                                if ((s2 ^ col_cR[i3]) == 0) { int a[4] = {a0, i1, i2, i3}; ++survB1; check_eR_infoset(a, 4, max_wL); }
                        }
                    }
                } else if (wR == 5) {
                    const int c_end = a0 + 127;
                    #pragma omp parallel for schedule(dynamic, 1) reduction(+:survB1)
                    for (int i1 = a0 + 1; i1 < M - 3; ++i1) {
                        if (res.found) continue;
                        const bool i1_in = (i1 < c_end);
                        const int g0 = i1_in ? (i1 - a0) : 127;
                        if (i1_in && g0 > 63) continue;
                        uint32_t s1 = col_cR[a0] ^ col_cR[i1];
                        for (int i2 = i1 + 1; i2 < M - 2 && !res.found; ++i2) {
                            if (i2 < c_end && (i2 - i1) < g0) continue;
                            uint32_t s2 = s1 ^ col_cR[i2];
                            for (int i3 = i2 + 1; i3 < M - 1; ++i3) {
                                if (i3 < c_end && (i3 - i2) < g0) continue;
                                uint32_t s3 = s2 ^ col_cR[i3];
                                for (int i4 = i3 + 1; i4 < M; ++i4) {
                                    if (i4 < c_end && (i4 - i3) < g0) continue;
                                    if ((s3 ^ col_cR[i4]) == 0) {
                                        int a[5] = {a0, i1, i2, i3, i4};
                                        ++survB1; check_eR_infoset(a, 5, max_wL);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        // w_R = 6 via t=0 zero-slice 3+3 MITM!
        if (W_max >= 6 && !res.found) {
            const int max_wL6 = W_max - 6;
            const int n_blks = max_wL6 + 1;
            const int blk_sz = M / n_blks;
            if (blk_sz <= 22) { std::fprintf(stderr, "FATAL: wR=6 blk_sz=%d <= 22\n", blk_sz); std::exit(5); }
            std::vector<Left3> l3_base; l3_base.reserve(220000);
            for (int ai = 0; ai < 3; ++ai) {
                int a0 = anchors[ai], c_end = a0 + 127;
                for (int i1 = a0 + 1; i1 < M - 1; ++i1) {
                    const bool i1_in = (i1 < c_end);
                    const int g0 = i1_in ? (i1 - a0) : 127;
                    if (i1_in && g0 > 63) continue;
                    for (int i2 = i1 + 1; i2 < M; ++i2) {
                        if (i2 < c_end && (i2 - i1) < g0) continue;
                        l3_base.push_back({(uint16_t)a0, (uint16_t)i1, (uint16_t)i2, 0u});
                    }
                }
            }
            for (int blk = 0; blk < n_blks && !res.found; ++blk) {
                auto sl = build_slice_parity_on_eR(mapL.ker_basis, solR, coker_R_rows, blk * blk_sz, blk_sz, false);
                const uint32_t NB = (1u << std::min(20, sl.nbits));
                const uint32_t BMASK = NB - 1u;
                std::vector<uint32_t> off(NB + 1, 0);
                for (auto& e : l3_base) {
                    e.syn = static_cast<uint32_t>(sl.col_syn[e.a0] ^ sl.col_syn[e.i1] ^ sl.col_syn[e.i2]);
                    off[(e.syn & BMASK) + 1]++;
                }
                for (uint32_t b = 0; b < NB; ++b) off[b + 1] += off[b];
                std::vector<Left3> csr(l3_base.size());
                std::vector<uint32_t> cur = off;
                for (const auto& e : l3_base) csr[cur[e.syn & BMASK]++] = e;
                for (uint32_t b = 0; b < NB; ++b)
                    std::sort(csr.begin() + off[b], csr.begin() + off[b + 1],
                              [](const Left3& x, const Left3& y) { return x.i2 < y.i2; });

                #pragma omp parallel for schedule(dynamic, 2) reduction(+:survB1)
                for (int r0 = 3; r0 < M - 2; ++r0) {
                    if (res.found) continue;
                    uint32_t s0 = static_cast<uint32_t>(sl.col_syn[r0]);
                    for (int r1 = r0 + 1; r1 < M - 1; ++r1) {
                        uint32_t s1 = s0 ^ static_cast<uint32_t>(sl.col_syn[r1]);
                        for (int r2 = r1 + 1; r2 < M; ++r2) {
                            uint32_t s = s1 ^ static_cast<uint32_t>(sl.col_syn[r2]);
                            uint32_t bkt = s & BMASK;
                            for (uint32_t p = off[bkt]; p < off[bkt + 1]; ++p) {
                                if (csr[p].i2 >= r0) break;
                                if (csr[p].syn == s) {
                                    int a[6] = {csr[p].a0, csr[p].i1, csr[p].i2, r0, r1, r2};
                                    ++survB1; check_eR_infoset(a, 6, max_wL6);
                                }
                            }
                        }
                    }
                }
            }
        }
        res.survB1 = survB1;
    }
    res.tB1 = std::chrono::duration<double>(std::chrono::steady_clock::now() - tB10).count();

    // =========================================================================
    // BRANCH B2: w_R = 7 (3+4) & w_R = 8 (16-pass 4+4) [& w_R = 9 if W_max >= 19]
    //   Uses t = 1 weight-<=1 punctured nullspace (Proof #20, 6x63 = 48-bit 64-target
    //   or 7x54 = 39-bit 55-target filter = 10B..4.39T x!)
    // =========================================================================
    auto tB20 = std::chrono::steady_clock::now();
    if ((mode == 0 || mode == 3) && W_max >= 7 && !res.found) {
        uint64_t survB2 = 0;

        // Helper: verify t=1 slice targets on ALL 381 stabilizers of H_stab!
        auto self_check_t1 = [&](const T1SliceParity& sl, int blk_start, int blk_sz) {
            for (int g = 0; g < M; ++g) {
                U384 eL{}, eR{};
                for (int c = 0; c < M; ++c) {
                    if (flip_lr) {
                        if (H_stab[g].test(c)) eR.set(c);
                        if (H_stab[g].test(M + c)) eL.set(c);
                    } else {
                        if (H_stab[g].test(c)) eL.set(c);
                        if (H_stab[g].test(M + c)) eR.set(c);
                    }
                }
                int w_blk = 0;
                for (int b = 0; b < blk_sz; ++b) if (eL.test(blk_start + b)) ++w_blk;
                if (w_blk <= 1) {
                    uint64_t syn = 0;
                    for (int c = 0; c < M; ++c) if (eR.test(c)) syn ^= sl.col_syn[c];
                    if (!std::binary_search(sl.targets.begin(), sl.targets.end(), syn)) {
                        std::fprintf(stderr, "FATAL: t=1 slice self-check FAILED on stab %d (w_blk=%d)!\n", g, w_blk);
                        std::exit(6);
                    }
                }
            }
        };

        // --- w_R = 7 (3+4 MITM, 1 single pass per block!) ---
        if (!res.found) {
            const int max_wL7 = W_max - 7;
            const int n_blks = (max_wL7 / 2) + 1;
            const int blk_sz = M / n_blks;
            if (2 * n_blks - 1 < max_wL7 || blk_sz <= 22) {
                std::fprintf(stderr, "FATAL: wR=7 bad t=1 params n_blks=%d blk_sz=%d max_wL7=%d\n", n_blks, blk_sz, max_wL7);
                std::exit(5);
            }
            std::vector<Left3> l3_base; l3_base.reserve(220000);
            for (int ai = 0; ai < 3; ++ai) {
                int a0 = anchors[ai], c_end = a0 + 127;
                for (int i1 = a0 + 1; i1 < M - 1; ++i1) {
                    const bool i1_in = (i1 < c_end);
                    const int g0 = i1_in ? (i1 - a0) : 127;
                    if (i1_in && g0 > 63) continue;
                    for (int i2 = i1 + 1; i2 < M; ++i2) {
                        if (i2 < c_end && (i2 - i1) < g0) continue;
                        l3_base.push_back({(uint16_t)a0, (uint16_t)i1, (uint16_t)i2, 0u});
                    }
                }
            }
            static constexpr uint32_t BBITS = 22;
            static constexpr uint32_t NB = (1u << BBITS);
            static constexpr uint64_t BMASK = NB - 1ULL;
            // Pack {tag(32b -> bits 22..53) | lidx(18b)}? Even cleaner: struct { uint64_t key; uint32_t lidx; }?
            // 7.1M entries * 12B = 85 MB -> super compact! Even better: key_hi(32b) + (i2(9b) << 20 | lidx(18b)) = 8B!
            struct E7 { uint32_t hi_tag; uint32_t i2_lidx; };
            std::vector<uint32_t> off(NB + 1, 0);

            for (int blk = 0; blk < n_blks && !res.found; ++blk) {
                auto sl = build_slice_parity_on_eR(mapL.ker_basis, solR, coker_R_rows, blk * blk_sz, blk_sz, true);
                self_check_t1(sl, blk * blk_sz, blk_sz);
                if (sl.nbits < res.min_B2_bits) res.min_B2_bits = sl.nbits;
                const size_t nt = sl.targets.size();
                std::vector<uint64_t> l3_syn(l3_base.size());
                for (size_t li = 0; li < l3_base.size(); ++li)
                    l3_syn[li] = sl.col_syn[l3_base[li].a0] ^ sl.col_syn[l3_base[li].i1] ^ sl.col_syn[l3_base[li].i2];

                std::fill(off.begin(), off.end(), 0u);
                for (size_t li = 0; li < l3_base.size(); ++li) {
                    uint64_t s = l3_syn[li];
                    for (size_t ti = 0; ti < nt; ++ti) off[((s ^ sl.targets[ti]) & BMASK) + 1]++;
                }
                for (uint32_t b = 0; b < NB; ++b) off[b + 1] += off[b];
                std::vector<E7> csr(l3_base.size() * nt);
                std::vector<uint32_t> cur = off;
                for (uint32_t li = 0; li < l3_base.size(); ++li) {
                    uint64_t s = l3_syn[li];
                    uint32_t i2l = (static_cast<uint32_t>(l3_base[li].i2) << 20) | li;
                    for (size_t ti = 0; ti < nt; ++ti) {
                        uint64_t key = s ^ sl.targets[ti];
                        csr[cur[key & BMASK]++] = {static_cast<uint32_t>(key >> BBITS), i2l};
                    }
                }

                #pragma omp parallel for schedule(dynamic, 1) reduction(+:survB2)
                for (int r0 = 3; r0 < M - 3; ++r0) {
                    if (res.found) continue;
                    uint64_t f0 = sl.col_syn[r0];
                    for (int r1 = r0 + 1; r1 < M - 2 && !res.found; ++r1) {
                        uint64_t f1 = f0 ^ sl.col_syn[r1];
                        for (int r2 = r1 + 1; r2 < M - 1; ++r2) {
                            uint64_t f2 = f1 ^ sl.col_syn[r2];
                            for (int r3 = r2 + 1; r3 < M; ++r3) {
                                uint64_t key = f2 ^ sl.col_syn[r3];
                                uint32_t bkt = static_cast<uint32_t>(key & BMASK);
                                uint32_t hi = static_cast<uint32_t>(key >> BBITS);
                                for (uint32_t p = off[bkt]; p < off[bkt + 1]; ++p) {
                                    if (csr[p].hi_tag == hi) {
                                        int i2 = static_cast<int>(csr[p].i2_lidx >> 20);
                                        if (i2 < r0) {
                                            const auto& lt = l3_base[csr[p].i2_lidx & 0xFFFFFu];
                                            int a[7] = {lt.a0, lt.i1, lt.i2, r0, r1, r2, r3};
                                            ++survB2; check_eR_infoset(a, 7, max_wL7);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // --- w_R = 8 (16-pass modulo-partitioned 4+4 MITM!) ---
        if (W_max >= 8 && !res.found) {
            const int max_wL8 = W_max - 8;
            const int n_blks = (max_wL8 / 2) + 1;
            const int blk_sz = M / n_blks;
            if (2 * n_blks - 1 < max_wL8 || blk_sz <= 22) {
                std::fprintf(stderr, "FATAL: wR=8 bad t=1 params n_blks=%d blk_sz=%d max_wL8=%d\n", n_blks, blk_sz, max_wL8);
                std::exit(5);
            }
            auto left4 = build_safe_left4();
            const size_t nL = left4.size();
            std::vector<uint64_t> l4_syn(nL);

            static constexpr uint32_t P_PASS = 16;
            static constexpr uint32_t PMASK = P_PASS - 1u;
            static constexpr uint32_t BBITS = 22;
            static constexpr uint32_t NB = (1u << BBITS);
            static constexpr uint64_t BMASK = NB - 1ULL;
            // Pack CSR entry into ONE uint64_t (8 bytes!):
            //   bits [63..33] = upper tag (31 bits, covering key bits [26..56] -> total 4+22+31 = 57 parity bits!)
            //   bits [32..24] = i3 (9 bits)
            //   bits [23..0]  = lidx (24 bits, nL ~ 11.1M < 16.7M!)
            std::vector<uint32_t> off(NB + 1, 0);
            std::vector<uint64_t> csr;
            csr.reserve(52000000);
            // 16 MB L3-resident 1-bit Bloom filter (2^27 = 134.2M bits): rejects ~72% of DRAM probes in 1 L3 read!
            static constexpr uint32_t BLOOM_BITS = 27;
            static constexpr uint64_t BLOOM_MASK = (1ULL << BLOOM_BITS) - 1ULL;
            std::vector<uint64_t> bloom(1ULL << (BLOOM_BITS - 6), 0ULL);

            for (int blk = 0; blk < n_blks && !res.found; ++blk) {
                auto sl = build_slice_parity_on_eR(mapL.ker_basis, solR, coker_R_rows, blk * blk_sz, blk_sz, true);
                self_check_t1(sl, blk * blk_sz, blk_sz);
                if (sl.nbits < res.min_B2_bits) res.min_B2_bits = sl.nbits;

                #pragma omp parallel for schedule(static)
                for (size_t li = 0; li < nL; ++li) {
                    const auto& t = left4[li];
                    l4_syn[li] = sl.col_syn[t.a0] ^ sl.col_syn[t.i1] ^ sl.col_syn[t.i2] ^ sl.col_syn[t.i3];
                }
                std::array<std::vector<uint64_t>, P_PASS> t_by_mod;
                for (uint64_t tg : sl.targets) t_by_mod[tg & PMASK].push_back(tg);

                for (uint32_t pass = 0; pass < P_PASS && !res.found; ++pass) {
                    std::fill(off.begin(), off.end(), 0u);
                    std::fill(bloom.begin(), bloom.end(), 0ULL);
                    size_t cnt_p = 0;
                    for (size_t li = 0; li < nL; ++li) {
                        uint64_t s = l4_syn[li];
                        const auto& tlist = t_by_mod[(s ^ pass) & PMASK];
                        for (uint64_t tg : tlist) {
                            uint64_t key = s ^ tg;
                            uint64_t hb = (key >> 4) & BLOOM_MASK;
                            bloom[hb >> 6] |= (1ULL << (hb & 63));
                            off[((key >> 4) & BMASK) + 1]++;
                            ++cnt_p;
                        }
                    }
                    for (uint32_t b = 0; b < NB; ++b) off[b + 1] += off[b];
                    csr.resize(cnt_p);
                    std::vector<uint32_t> cur = off;
                    for (uint32_t li = 0; li < nL; ++li) {
                        uint64_t s = l4_syn[li];
                        uint64_t i3_li = (static_cast<uint64_t>(left4[li].i3) << 24) | static_cast<uint64_t>(li);
                        const auto& tlist = t_by_mod[(s ^ pass) & PMASK];
                        for (uint64_t tg : tlist) {
                            uint64_t key = s ^ tg;
                            uint32_t bkt = static_cast<uint32_t>((key >> 4) & BMASK);
                            uint64_t tag = (key >> 26) & 0x7FFFFFFFULL;
                            csr[cur[bkt]++] = (tag << 33) | i3_li;
                        }
                    }

                    #pragma omp parallel for schedule(dynamic, 1) reduction(+:survB2)
                    for (int r0 = 4; r0 < M - 3; ++r0) {
                        if (res.found) continue;
                        uint64_t f0 = sl.col_syn[r0];
                        for (int r1 = r0 + 1; r1 < M - 2 && !res.found; ++r1) {
                            uint64_t f1 = f0 ^ sl.col_syn[r1];
                            for (int r2 = r1 + 1; r2 < M - 1; ++r2) {
                                uint64_t f2 = f1 ^ sl.col_syn[r2];
                                for (int r3 = r2 + 1; r3 < M; ++r3) {
                                    uint64_t key = f2 ^ sl.col_syn[r3];
                                    if ((key & PMASK) != pass) continue;
                                    uint64_t hb = (key >> 4) & BLOOM_MASK;
                                    if (!((bloom[hb >> 6] >> (hb & 63)) & 1ULL)) continue;
                                    uint32_t bkt = static_cast<uint32_t>((key >> 4) & BMASK);
                                    uint64_t tag = (key >> 26) & 0x7FFFFFFFULL;
                                    for (uint32_t p = off[bkt]; p < off[bkt + 1]; ++p) {
                                        uint64_t v = csr[p];
                                        if ((v >> 33) == tag) {
                                            int i3 = static_cast<int>((v >> 24) & 0x1FFu);
                                            if (i3 < r0) {
                                                const auto& lt = left4[v & 0xFFFFFFu];
                                                int a[8] = {lt.a0, lt.i1, lt.i2, lt.i3, r0, r1, r2, r3};
                                                ++survB2; check_eR_infoset(a, 8, max_wL8);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if (!ignore_stab_for_control) {
                std::printf("  [%s] B2 w_R=7,8 done (%.2fs, survB2=%llu)\n", tag,
                            std::chrono::duration<double>(std::chrono::steady_clock::now() - tB20).count(),
                            (unsigned long long)survB2);
                std::fflush(stdout);
            }
        }

        // --- w_R = 9 (ONLY needed when W_max >= 19, where max_wL9 = W_max - 9 = 10!) ---
        // P=32 modulo-partitioned Right4 (26.7M/pass = 214MB CSR) + 16 MB L3-resident Bloom filter (82% L3 kill!)
        if (W_max >= 19 && !res.found) {
            const int max_wL9 = W_max - 9;
            const int n_blks = (max_wL9 / 2) + 1;
            const int blk_sz = M / n_blks;
            if (2 * n_blks - 1 < max_wL9 || blk_sz <= 22) {
                std::fprintf(stderr, "FATAL: wR=9 bad t=1 params n_blks=%d blk_sz=%d max_wL9=%d\n", n_blks, blk_sz, max_wL9);
                std::exit(5);
            }
            static constexpr uint32_t P_PASS = 32;
            static constexpr uint32_t PMASK = P_PASS - 1u;
            static constexpr uint32_t BBITS = 22;
            static constexpr uint32_t NB = (1u << BBITS);
            static constexpr uint64_t BMASK = NB - 1ULL;
            static constexpr uint32_t BLOOM_BITS = 27;
            static constexpr uint64_t BLOOM_MASK = (1ULL << BLOOM_BITS) - 1ULL;
            const int n_th = omp_get_max_threads();
            std::vector<uint32_t> off(NB + 1, 0);
            std::vector<uint64_t> bloom(1ULL << (BLOOM_BITS - 6), 0ULL);

            std::vector<std::pair<int, int>> l5_jobs;
            for (int ai = 0; ai < 3; ++ai) {
                int a0 = anchors[ai], c_end = a0 + 127;
                for (int i1 = a0 + 1; i1 < M - 7; ++i1) {
                    if (i1 < c_end && (i1 - a0) > 63) continue;
                    l5_jobs.push_back({ai, i1});
                }
            }

            for (int blk = 0; blk < n_blks && !res.found; ++blk) {
                auto t_blk = std::chrono::steady_clock::now();
                auto sl = build_slice_parity_on_eR(mapL.ker_basis, solR, coker_R_rows, blk * blk_sz, blk_sz, true);
                self_check_t1(sl, blk * blk_sz, blk_sz);
                if (sl.nbits < res.min_B2_bits) res.min_B2_bits = sl.nbits;
                std::array<std::vector<uint64_t>, P_PASS> t_by_mod;
                for (uint64_t tg : sl.targets) t_by_mod[tg & PMASK].push_back(tg);

                for (uint32_t pass = 0; pass < P_PASS && !res.found; ++pass) {
                    // Build Right4 entries with (key & 31) == pass!
                    // key bits: [4..0]=pass(5b), [26..5]=bkt(22b), [54..27]=tag(28b) -> covers 55 parity bits!
                    std::vector<std::vector<std::pair<uint32_t, uint64_t>>> tbuf(n_th);
                    for (int t = 0; t < n_th; ++t) tbuf[t].reserve(3000000);
                    #pragma omp parallel for schedule(dynamic, 1)
                    for (int r0 = 5; r0 < M - 3; ++r0) {
                        int tid = omp_get_thread_num();
                        auto& out = tbuf[tid];
                        uint64_t f0 = sl.col_syn[r0];
                        uint64_t pk0 = static_cast<uint64_t>(r0) << 27;
                        for (int r1 = r0 + 1; r1 < M - 2; ++r1) {
                            uint64_t f1 = f0 ^ sl.col_syn[r1];
                            uint64_t pk1 = pk0 | (static_cast<uint64_t>(r1) << 18);
                            for (int r2 = r1 + 1; r2 < M - 1; ++r2) {
                                uint64_t f2 = f1 ^ sl.col_syn[r2];
                                uint64_t pk2 = pk1 | (static_cast<uint64_t>(r2) << 9);
                                for (int r3 = r2 + 1; r3 < M; ++r3) {
                                    uint64_t key = f2 ^ sl.col_syn[r3];
                                    if ((key & PMASK) == pass) {
                                        uint32_t bkt = static_cast<uint32_t>((key >> 5) & BMASK);
                                        uint64_t tag = (key >> 27) & 0xFFFFFFFULL;
                                        out.push_back({bkt, (tag << 36) | pk2 | static_cast<uint64_t>(r3)});
                                    }
                                }
                            }
                        }
                    }
                    std::fill(off.begin(), off.end(), 0u);
                    std::fill(bloom.begin(), bloom.end(), 0ULL);
                    size_t total_p = 0;
                    for (int t = 0; t < n_th; ++t) {
                        total_p += tbuf[t].size();
                        for (const auto& kv : tbuf[t]) {
                            off[kv.first + 1]++;
                            // Hash bkt (22b) ^ low 5 bits of tag into 27-bit Bloom index!
                            uint64_t hb = (static_cast<uint64_t>(kv.first) | ((kv.second >> 36) << 22)) & BLOOM_MASK;
                            bloom[hb >> 6] |= (1ULL << (hb & 63));
                        }
                    }
                    for (uint32_t b = 0; b < NB; ++b) off[b + 1] += off[b];
                    std::vector<uint64_t> csr(total_p);
                    std::vector<uint32_t> cur = off;
                    for (int t = 0; t < n_th; ++t) {
                        for (const auto& kv : tbuf[t]) csr[cur[kv.first]++] = kv.second;
                        std::vector<std::pair<uint32_t, uint64_t>>().swap(tbuf[t]);
                    }

                    #pragma omp parallel for schedule(dynamic, 2) reduction(+:survB2)
                    for (size_t ji = 0; ji < l5_jobs.size(); ++ji) {
                        if (res.found) continue;
                        int ai = l5_jobs[ji].first, i1 = l5_jobs[ji].second;
                        int a0 = anchors[ai], c_end = a0 + 127;
                        const int g0 = (i1 < c_end) ? (i1 - a0) : 127;
                        uint64_t s1 = sl.col_syn[a0] ^ sl.col_syn[i1];
                        for (int i2 = i1 + 1; i2 < M - 6 && !res.found; ++i2) {
                            if (i2 < c_end && (i2 - i1) < g0) continue;
                            uint64_t s2 = s1 ^ sl.col_syn[i2];
                            for (int i3 = i2 + 1; i3 < M - 5; ++i3) {
                                if (i3 < c_end && (i3 - i2) < g0) continue;
                                uint64_t s3 = s2 ^ sl.col_syn[i3];
                                for (int i4 = i3 + 1; i4 < M - 4; ++i4) {
                                    if (i4 < c_end && (i4 - i3) < g0) continue;
                                    uint64_t s4 = s3 ^ sl.col_syn[i4];
                                    const auto& tlist = t_by_mod[(s4 ^ pass) & PMASK];
                                    for (uint64_t tg : tlist) {
                                        uint64_t key = s4 ^ tg;
                                        uint64_t hb = (key >> 5) & BLOOM_MASK;
                                        if (!((bloom[hb >> 6] >> (hb & 63)) & 1ULL)) continue;
                                        uint32_t bkt = static_cast<uint32_t>((key >> 5) & BMASK);
                                        uint64_t tag = (key >> 27) & 0xFFFFFFFULL;
                                        for (uint32_t p = off[bkt]; p < off[bkt + 1]; ++p) {
                                            uint64_t v = csr[p];
                                            if ((v >> 36) == tag) {
                                                int r0 = static_cast<int>((v >> 27) & 0x1FFu);
                                                if (i4 < r0) {
                                                    int a[9] = {
                                                        a0, i1, i2, i3, i4, r0,
                                                        static_cast<int>((v >> 18) & 0x1FFu),
                                                        static_cast<int>((v >> 9) & 0x1FFu),
                                                        static_cast<int>(v & 0x1FFu)
                                                    };
                                                    ++survB2; check_eR_infoset(a, 9, max_wL9);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if (!ignore_stab_for_control) {
                    std::printf("  [%s] B2 w_R=9 blk %d/%d done (%.2fs, survB2=%llu)\n", tag, blk + 1, n_blks,
                                std::chrono::duration<double>(std::chrono::steady_clock::now() - t_blk).count(),
                                (unsigned long long)survB2);
                    std::fflush(stdout);
                }
            }
        }
        res.survB2 = survB2;
    }
    res.tB2 = std::chrono::duration<double>(std::chrono::steady_clock::now() - tB20).count();
    res.total = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf(
        "[%s] W_max=%d mode=%d ctrl=%d: %s (wt=%d, split=(%d,%d)) | eff=(%d,%d) isets22=%d kerLA>=%d B2bits=%d fb15=%llu | "
        "A:%llu(%.2fs) B1:%llu(%.2fs) B2:%llu(%.2fs) | TOTAL=%.2fs\n",
        tag, W_max, mode, ignore_stab_for_control ? 1 : 0,
        res.found ? "WITNESS_FOUND" : "NONE_CERTIFIED",
        res.found ? res.wit_wt : -1, res.wit_wL, res.wit_wR,
        res.eff_L, res.eff_R, res.num_isets22, res.min_ker_LA, res.min_B2_bits,
        (unsigned long long)res.fallback_K15,
        (unsigned long long)res.survA, res.tA,
        (unsigned long long)res.survB1, res.tB1,
        (unsigned long long)res.survB2, res.tB2, res.total
    );
    std::fflush(stdout);
    return res;
}

static void build_code_w8(
    const Group381& G, std::array<int, 4> sa, std::array<int, 4> sb,
    std::array<U384, M>& LA, std::array<U384, M>& RB,
    std::array<U384, M>& LAt, std::array<U384, M>& RBt,
    std::array<U768, M>& HX, std::array<U768, M>& HZ
) {
    LA = {}; RB = {}; LAt = {}; RBt = {}; HX = {}; HZ = {};
    for (int g = 0; g < M; ++g) {
        for (int a : sa) {
            LA[g].set(G.mul[g][a]);
            LAt[g].set(G.mul[g][G.inv[a]]);
            HX[g].set(G.mul[g][a]);
            HZ[g].set(M + G.mul[g][G.inv[a]]);
        }
        for (int b : sb) {
            RB[g].set(G.mul[b][g]);
            RBt[g].set(G.mul[G.inv[b]][g]);
            HX[g].set(M + G.mul[b][g]);
            HZ[g].set(G.mul[G.inv[b]][g]);
        }
    }
    for (int i = 0; i < M; ++i)
        for (int j = 0; j < M; ++j) {
            int p = 0;
            for (int w = 0; w < 12; ++w) p ^= __builtin_popcountll(HX[i].w[w] & HZ[j].w[w]);
            if (p & 1) { std::fprintf(stderr, "FATAL: HX * HZ^T != 0 at (%d,%d)!\n", i, j); std::exit(6); }
        }
}

int main(int argc, char** argv) {
    int W_max = (argc >= 2) ? std::atoi(argv[1]) : 18;
    // Allow optional SA override via argv[2..5] for testing #1, #2, #3!
    std::array<int, 4> sa = {0, 2, 127, 275};
    if (argc >= 6) {
        for (int i = 0; i < 4; ++i) sa[i] = std::atoi(argv[2 + i]);
    }
    std::array<int, 4> sb = {0, 1, 25, 60};
    Group381 G;
    std::array<U384, M> LA, RB, LAt, RBt;
    std::array<U768, M> HX, HZ;
    build_code_w8(G, sa, sb, LA, RB, LAt, RBt, HX, HZ);

    std::printf("=== 1. 3-BRANCH NON-VACUITY POSITIVE CONTROLS (stab disabled -> MUST catch wt=8 (4,4) in A/B1 and wt<=16 (*,8) in B2!) ===\n");
    auto cA  = certify_sector("CTRL_A_Z",  LA, RB, HZ, false, 18, 1, true);
    auto cB1 = certify_sector("CTRL_B1_Z", LA, RB, HZ, false, 18, 2, true);
    auto cB2 = certify_sector("CTRL_B2_Z", LA, RB, HZ, false, 18, 3, true);
    if (!cA.found || !cB1.found || !cB2.found) {
        std::fprintf(stderr, "FATAL: Non-vacuity positive control FAILED!\n");
        return 2;
    }

    std::printf("\n=== 2. EXACT ZERO-DRAT CERTIFICATION OF Z127_w8_k30 SA=[%d,%d,%d,%d] SB=[0,1,25,60] [[762, 30]] (W_max=%d => EXACT d >= %d, threads=%d) ===\n",
                sa[0], sa[1], sa[2], sa[3], W_max, W_max + 1, omp_get_max_threads());
    auto rZ = certify_sector("W8K30_dZ", LA, RB, HZ, false, W_max, 0, false);
    auto rX = certify_sector("W8K30_dX", LAt, RBt, HX, true, W_max, 0, false);
    std::printf("SUMMARY_W8K30: SA=[%d,%d,%d,%d] W_max=%d dZ_ok=%d dX_ok=%d kerLA=(%d,%d) total_s=%.2f\n",
                sa[0], sa[1], sa[2], sa[3], W_max, rZ.found ? 0 : 1, rX.found ? 0 : 1,
                rZ.min_ker_LA, rX.min_ker_LA, rZ.total + rX.total);
    return (rZ.found || rX.found) ? 1 : 0;
}
