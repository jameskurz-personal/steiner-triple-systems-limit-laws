#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <set>
#include <thread>
#include <unordered_map>
#include <vector>

#include "phi3_tables.h"

using u64 = uint64_t;
using i64 = int64_t;
using u128 = unsigned __int128;

// 4 modular lanes:
//   lanes 0,1,2: exact 61-bit primes MOD_PRIMES[0..2] with dummy_c4_loc = 0
//   lane  3:     MOD_PRIMES[0] with dummy_c4_loc = 1234567 (sanity check on additive component term)
static const u64 PMOD[4] = {MOD_PRIMES[0], MOD_PRIMES[1], MOD_PRIMES[2], MOD_PRIMES[0]};
static const i64 DUMMY_C4[4] = {0, 0, 0, 1234567};
static const double SAFETY = 1.0 + 1e-9;

inline u64 addm(u64 a, u64 b, u64 m) { a += b; return a >= m ? a - m : a; }
inline u64 subm(u64 a, u64 b, u64 m) { return a >= b ? a - b : a + m - b; }
inline u64 mulm(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }
inline u64 normm(i64 x, u64 m) {
    i64 r = x % (i64)m;
    return r < 0 ? (u64)(r + (i64)m) : (u64)r;
}
u64 powm(u64 a, u64 e, u64 m) {
    u64 r = 1;
    while (e) {
        if (e & 1) r = mulm(r, a, m);
        a = mulm(a, a, m);
        e >>= 1;
    }
    return r;
}
inline u64 invm(u64 a, u64 m) { return powm(a, m - 2, m); }

struct LaneConsts {
    u64 m;
    u64 inv2, inv3, inv4, inv5, inv6, inv9, inv12, inv24;
    u64 inv_fact[7];
    u64 fall[25][7];
} LC[4];

static double ABS_FALL[25][7];
static double INV_FACT_UP[7];

void init_lanes() {
    double f_d = 1.0;
    for (int k = 0; k <= 6; ++k) {
        if (k > 0) f_d *= k;
        INV_FACT_UP[k] = (1.0 / f_d) * SAFETY;
    }
    for (int v = 0; v <= 24; ++v) {
        double s[7] = {1.0, 0, 0, 0, 0, 0, 0};
        for (int j = 1; j < v; ++j) {
            double ns[7] = {0};
            for (int i = 0; i < 7; ++i) {
                ns[i] += s[i];
                if (i + 1 < 7) ns[i + 1] += s[i] * (double)j;
            }
            for (int i = 0; i < 7; ++i) s[i] = ns[i] * SAFETY;
        }
        for (int i = 0; i < 7; ++i) ABS_FALL[v][i] = s[i];
    }

    for (int L = 0; L < 4; ++L) {
        u64 m = PMOD[L];
        LC[L].m = m;
        LC[L].inv2  = invm(2, m);
        LC[L].inv3  = invm(3, m);
        LC[L].inv4  = invm(4, m);
        LC[L].inv5  = invm(5, m);
        LC[L].inv6  = invm(6, m);
        LC[L].inv9  = invm(9, m);
        LC[L].inv12 = invm(12, m);
        LC[L].inv24 = invm(24, m);
        u64 f = 1;
        for (int k = 0; k <= 6; ++k) {
            if (k > 0) f *= k;
            LC[L].inv_fact[k] = invm(f, m);
        }
        for (int v = 0; v <= 24; ++v) {
            u64 s[7] = {1, 0, 0, 0, 0, 0, 0};
            for (int j = 1; j < v; ++j) {
                u64 ns[7] = {0};
                u64 mj = normm(-j, m);
                for (int i = 0; i < 7; ++i) {
                    ns[i] = addm(ns[i], s[i], m);
                    if (i + 1 < 7) ns[i + 1] = addm(ns[i + 1], mulm(s[i], mj, m), m);
                }
                memcpy(s, ns, sizeof(s));
            }
            memcpy(LC[L].fall[v], s, sizeof(s));
        }
    }
}

using Tri = uint16_t;
inline Tri pack_tri(int a, int b, int c) {
    if (a > b) std::swap(a, b);
    if (b > c) std::swap(b, c);
    if (a > b) std::swap(a, b);
    return (Tri)((a << 10) | (b << 5) | c);
}
inline void unpack_tri(Tri t, int &a, int &b, int &c) {
    a = (t >> 10) & 31;
    b = (t >> 5) & 31;
    c = t & 31;
}

using Pasch = std::array<Tri, 4>;
inline Pasch sort_pasch(Pasch p) {
    std::sort(p.begin(), p.end());
    return p;
}

static Pasch P_STD;
static std::vector<Pasch> ALL_30;
static std::vector<std::array<int, 6>> AUT_P1;

void init_pasches() {
    P_STD = sort_pasch({pack_tri(0,1,2), pack_tri(0,3,4), pack_tri(1,3,5), pack_tri(2,4,5)});
    std::array<int, 6> perm = {0,1,2,3,4,5};
    std::set<Pasch> seen;
    do {
        Pasch q = sort_pasch({
            pack_tri(perm[0], perm[1], perm[2]),
            pack_tri(perm[0], perm[3], perm[4]),
            pack_tri(perm[1], perm[3], perm[5]),
            pack_tri(perm[2], perm[4], perm[5])
        });
        seen.insert(q);
        if (q == P_STD) AUT_P1.push_back(perm);
    } while (std::next_permutation(perm.begin(), perm.end()));
    ALL_30.assign(seen.begin(), seen.end());
    assert(ALL_30.size() == 30 && AUT_P1.size() == 24);
}

struct Series4 {
    bool ok = false;
    int B = 0;
    u64 s[4][7];
    double abs_s[7] = {0}; // Certified upward-safe upper bound on |s_exact[k]| (dummy_c4 = 0)
};

inline void poly_mul7(const u64 a[7], const u64 b[7], u64 out[7], u64 m) {
    for (int i = 0; i < 7; ++i) {
        u128 acc = 0;
        for (int j = 0; j <= i; ++j) acc += (u128)a[j] * b[i - j];
        out[i] = (u64)(acc % m);
    }
}

inline void poly_mul7_abs(const double a[7], const double b[7], double out[7]) {
    for (int i = 0; i < 7; ++i) {
        double acc = 0.0;
        for (int j = 0; j <= i; ++j) acc += a[j] * b[i - j];
        out[i] = acc * SAFETY;
    }
}

inline void poly_exp7(const u64 c[7], u64 out[7], int L) {
    u64 m = LC[L].m;
    out[0] = 1;
    u64 jc[7];
    for (int j = 1; j < 7; ++j) jc[j] = mulm(c[j], j, m);
    const u64 invk[7] = {0, 1, LC[L].inv2, LC[L].inv3, LC[L].inv4, LC[L].inv5, LC[L].inv6};
    for (int k = 1; k < 7; ++k) {
        u128 acc = 0;
        for (int j = 1; j <= k; ++j) acc += (u128)jc[j] * out[k - j];
        out[k] = mulm((u64)(acc % m), invk[k], m);
    }
}

inline void poly_exp7_abs(const double ac[7], double out[7]) {
    out[0] = 1.0;
    for (int k = 1; k < 7; ++k) {
        double acc = 0.0;
        for (int j = 1; j <= k; ++j) acc += (double)j * ac[j] * out[k - j];
        out[k] = (acc / (double)k) * SAFETY;
    }
}

i64 eval_phi3_x12_comp(int nv, const uint32_t adj[24], int num_edges) {
    i64 total = (i64)num_edges * PHI3_TBL2_X12[1];
    uint32_t full = (nv == 32) ? ~0u : ((1u << nv) - 1u);
    for (int r = 0; r < nv; ++r) {
        uint32_t higher = full & ~((1u << (r + 1)) - 1u);
        uint32_t ext1 = adj[r] & higher;
        uint32_t m1 = ext1;
        while (m1) {
            int v1 = __builtin_ctz(m1);
            m1 &= m1 - 1;
            uint32_t ext2 = m1 | ((adj[v1] & higher) & ~ext1);
            uint32_t forb2 = (1u << r) | (1u << v1) | ext1;
            uint32_t m2 = ext2;
            while (m2) {
                int v2 = __builtin_ctz(m2);
                m2 &= m2 - 1;
                int b02 = (adj[r] >> v2) & 1;
                int b12 = (adj[v1] >> v2) & 1;
                total += PHI3_TBL3_X12[1 | (b02 << 1) | (b12 << 2)];

                uint32_t forb3 = forb2 | ext2;
                uint32_t ext3 = m2 | ((adj[v2] & higher) & ~forb3);
                uint32_t m3 = ext3;
                while (m3) {
                    int v3 = __builtin_ctz(m3);
                    m3 &= m3 - 1;
                    int b03 = (adj[r] >> v3) & 1;
                    int b13 = (adj[v1] >> v3) & 1;
                    int b23 = (adj[v2] >> v3) & 1;
                    int msk4 = 1 | (b02 << 1) | (b03 << 2) | (b12 << 3) | (b13 << 4) | (b23 << 5);
                    total += PHI3_TBL4_X12[msk4];

                    uint32_t forb4 = forb3 | ext3;
                    uint32_t ext4 = m3 | ((adj[v3] & higher) & ~forb4);
                    uint32_t m4 = ext4;
                    while (m4) {
                        int v4 = __builtin_ctz(m4);
                        m4 &= m4 - 1;
                        int b04 = (adj[r] >> v4) & 1;
                        int b14 = (adj[v1] >> v4) & 1;
                        int b24 = (adj[v2] >> v4) & 1;
                        int b34 = (adj[v3] >> v4) & 1;
                        int msk5 = (1 | (b02 << 1) | (b03 << 2) | (b04 << 3)
                                    | (b12 << 4) | (b13 << 5) | (b14 << 6)
                                    | (b23 << 7) | (b24 << 8) | (b34 << 9));
                        total += PHI3_TBL5_X12[msk5];
                    }
                }
            }
        }
    }
    return total;
}

Series4 compute_p_series(const Tri* tris_in, int nt_in, bool need_phi3) {
    Series4 res;
    Tri U[16];
    int nU = 0;
    for (int i = 0; i < nt_in; ++i) U[nU++] = tris_in[i];
    std::sort(U, U + nU);
    nU = (int)(std::unique(U, U + nU) - U);

    uint32_t adj[24] = {0};
    uint32_t active = 0;
    for (int i = 0; i < nU; ++i) {
        int a, b, c;
        unpack_tri(U[i], a, b, c);
        if (((adj[a] >> b) & 1) || ((adj[a] >> c) & 1) || ((adj[b] >> c) & 1)) {
            res.ok = false;
            return res;
        }
        adj[a] |= (1u << b) | (1u << c);
        adj[b] |= (1u << a) | (1u << c);
        adj[c] |= (1u << a) | (1u << b);
        active |= (1u << a) | (1u << b) | (1u << c);
    }
    res.ok = true;
    res.B = nU;
    i64 m_edges = 3 * nU;

    uint32_t rem = active;
    i64 d2 = 0, d3 = 0, dad = 0, t3 = 0, tri_deg = 0, c4m = 0;
    i64 phi3_x12 = 0;
    int num_comps = 0;

    while (rem) {
        num_comps++;
        int start = __builtin_ctz(rem);
        uint32_t comp_mask = 1u << start;
        uint32_t front = 1u << start;
        while (front) {
            int u = __builtin_ctz(front);
            front &= front - 1;
            uint32_t nb = adj[u] & ~comp_mask;
            comp_mask |= nb;
            front |= nb;
        }
        rem &= ~comp_mask;

        int cverts[24], nv = 0;
        uint32_t cm = comp_mask;
        while (cm) {
            cverts[nv++] = __builtin_ctz(cm);
            cm &= cm - 1;
        }
        int deg[24];
        int comp_e = 0;
        for (int i = 0; i < nv; ++i) {
            int u = cverts[i];
            deg[i] = __builtin_popcount(adj[u]);
            comp_e += deg[i];
            d2 += (i64)deg[i] * deg[i];
            d3 += (i64)deg[i] * deg[i] * deg[i];
        }
        comp_e /= 2;

        uint32_t loc_adj[24] = {0};
        for (int i = 0; i < nv; ++i) {
            int u = cverts[i];
            for (int j = i + 1; j < nv; ++j) {
                int v = cverts[j];
                uint32_t common = adj[u] & adj[v];
                int cn = __builtin_popcount(common);
                if ((adj[u] >> v) & 1) {
                    loc_adj[i] |= (1u << j);
                    loc_adj[j] |= (1u << i);
                    dad += (i64)deg[i] * deg[j];
                    uint32_t hi_common = common & ~((1u << (v + 1)) - 1u);
                    while (hi_common) {
                        int w = __builtin_ctz(hi_common);
                        hi_common &= hi_common - 1;
                        t3++;
                        tri_deg += deg[i] + deg[j] + __builtin_popcount(adj[w]);
                    }
                } else if (cn >= 2) {
                    c4m += (i64)cn * (cn - 1) / 2;
                }
            }
        }
        if (need_phi3) {
            phi3_x12 += eval_phi3_x12_comp(nv, loc_adj, comp_e);
        }
    }

    i64 m2 = m_edges * m_edges;
    i64 m3 = m2 * m_edges;
    i64 m4 = m3 * m_edges;

    // Exact upward-safe bounds on |c[1..6]| for dummy_c4 = 0 (lanes 0,1,2)
    i64 c4_base = -m_edges * d3 - 8 * m_edges * dad + 4 * m_edges * c4m + 6 * m_edges * tri_deg
                  + 2 * m_edges * d2 + 2 * m_edges * t3 - d2 * d2 + 3 * d2 * t3 - 3 * t3 * t3;
    double ac[7] = {0.0};
    ac[1] = std::fabs((double)d2 / 4.0 - (double)t3) * SAFETY;
    ac[2] = std::fabs(-(double)m2 / 3.0 + (double)d3 / 12.0 + (double)(dad - c4m - tri_deg)
                      + (double)(-d2 + m_edges + 3 * t3) / 2.0) * SAFETY;
    ac[3] = std::fabs((double)(-m_edges * d2 + 2 * m_edges * t3) + (double)m2 / 3.0
                      + (double)phi3_x12 / 12.0) * SAFETY;
    ac[4] = std::fabs((double)c4_base + 10.0 * (double)m3 / 9.0 + (double)m2 / 3.0) * SAFETY;
    ac[5] = std::fabs((double)(8 * m2 * d2 - 12 * m2 * t3) + 8.0 * (double)m3 / 9.0) * SAFETY;
    ac[6] = std::fabs(-62.0 * (double)m4 / 9.0) * SAFETY;
    poly_exp7_abs(ac, res.abs_s);

    for (int L = 0; L < 4; ++L) {
        u64 mod = LC[L].m;
        u64 c[7] = {0};
        c[1] = subm(mulm(normm(d2, mod), LC[L].inv4, mod), normm(t3, mod), mod);
        u64 t_c2 = 0;
        t_c2 = subm(t_c2, mulm(normm(m2, mod), LC[L].inv3, mod), mod);
        t_c2 = addm(t_c2, mulm(normm(d3, mod), LC[L].inv12, mod), mod);
        t_c2 = addm(t_c2, normm(dad - c4m - tri_deg, mod), mod);
        t_c2 = addm(t_c2, mulm(normm(-d2 + m_edges + 3 * t3, mod), LC[L].inv2, mod), mod);
        c[2] = t_c2;

        u64 t_c3 = normm(-m_edges * d2 + 2 * m_edges * t3, mod);
        t_c3 = addm(t_c3, mulm(normm(m2, mod), LC[L].inv3, mod), mod);
        t_c3 = addm(t_c3, mulm(normm(phi3_x12, mod), LC[L].inv12, mod), mod);
        c[3] = t_c3;

        i64 c4_int = c4_base + DUMMY_C4[L] * num_comps;
        u64 t_c4 = normm(c4_int, mod);
        t_c4 = addm(t_c4, mulm(normm(10 * m3, mod), LC[L].inv9, mod), mod);
        t_c4 = addm(t_c4, mulm(normm(m2, mod), LC[L].inv3, mod), mod);
        c[4] = t_c4;

        u64 t_c5 = normm(8 * m2 * d2 - 12 * m2 * t3, mod);
        t_c5 = addm(t_c5, mulm(normm(8 * m3, mod), LC[L].inv9, mod), mod);
        c[5] = t_c5;

        c[6] = mulm(normm(-62 * m4, mod), LC[L].inv9, mod);

        poly_exp7(c, res.s[L], L);
    }
    return res;
}

inline Series4 mul_series(const Series4 &a, const Series4 &b) {
    Series4 res;
    if (!a.ok || !b.ok) { res.ok = false; return res; }
    res.ok = true;
    res.B = a.B + b.B;
    for (int L = 0; L < 4; ++L) {
        poly_mul7(a.s[L], b.s[L], res.s[L], LC[L].m);
    }
    poly_mul7_abs(a.abs_s, b.abs_s, res.abs_s);
    return res;
}

inline void add_shifted_4(u64 acc[4][7], double abs_acc[7], const Series4 &p, int B_ref, i64 coeff) {
    if (!p.ok) return;
    int sh = p.B - B_ref;
    if (sh >= 7) return;
    double acf = std::fabs((double)coeff);
    for (int i = 0; i + sh < 7; ++i) {
        abs_acc[i + sh] = (abs_acc[i + sh] + acf * p.abs_s[i]) * SAFETY;
    }
    for (int L = 0; L < 4; ++L) {
        u64 mod = LC[L].m;
        u64 cf = normm(coeff, mod);
        for (int i = 0; i + sh < 7; ++i) {
            acc[L][i + sh] = addm(acc[L][i + sh], mulm(cf, p.s[L][i], mod), mod);
        }
    }
}

using Map24 = std::array<int8_t, 24>;

std::vector<std::array<int, 6>> pasch_std_orders(const Pasch &P) {
    std::vector<std::array<int, 6>> res;
    res.reserve(24);
    int ts[4][3];
    for (int i = 0; i < 4; ++i) unpack_tri(P[i], ts[i][0], ts[i][1], ts[i][2]);
    for (int t0 = 0; t0 < 4; ++t0) {
        int a0 = ts[t0][0], a1 = ts[t0][1], a2 = ts[t0][2];
        int perms[6][3] = {{a0,a1,a2},{a0,a2,a1},{a1,a0,a2},{a1,a2,a0},{a2,a0,a1},{a2,a1,a0}};
        for (int p = 0; p < 6; ++p) {
            int v0 = perms[p][0], v1 = perms[p][1], v2 = perms[p][2];
            int idx0 = -1, idx1 = -1, idx2 = -1;
            for (int j = 0; j < 4; ++j) {
                if (j == t0) continue;
                for (int k = 0; k < 3; ++k) {
                    if (ts[j][k] == v0) idx0 = j;
                    if (ts[j][k] == v1) idx1 = j;
                    if (ts[j][k] == v2) idx2 = j;
                }
            }
            auto common = [&](int i1, int i2) {
                for (int x = 0; x < 3; ++x)
                    for (int y = 0; y < 3; ++y)
                        if (ts[i1][x] == ts[i2][y]) return ts[i1][x];
                return -1;
            };
            int v3 = common(idx0, idx1);
            int v4 = common(idx0, idx2);
            int v5 = common(idx1, idx2);
            res.push_back({v0, v1, v2, v3, v4, v5});
        }
    }
    return res;
}

uint32_t pasch_vmask(const Pasch &P) {
    uint32_t m = 0;
    for (int i = 0; i < 4; ++i) {
        int a, b, c; unpack_tri(P[i], a, b, c);
        m |= (1u << a) | (1u << b) | (1u << c);
    }
    return m;
}

std::vector<Pasch> canon_connected_pasches(const std::vector<Pasch> &Ps) {
    int k = (int)Ps.size();
    if (k == 1) return {P_STD};
    uint32_t vm[3];
    std::vector<std::array<int, 6>> ords[3];
    for (int i = 0; i < k; ++i) {
        vm[i] = pasch_vmask(Ps[i]);
        ords[i] = pasch_std_orders(Ps[i]);
    }
    std::vector<int> perm(k);
    std::iota(perm.begin(), perm.end(), 0);
    std::vector<Pasch> best;
    do {
        if (k >= 2 && !(vm[perm[0]] & vm[perm[1]])) continue;
        if (k == 3 && !((vm[perm[0]] | vm[perm[1]]) & vm[perm[2]])) continue;

        std::vector<std::pair<Map24, int>> maps;
        maps.reserve(24);
        for (const auto &o : ords[perm[0]]) {
            Map24 mp; mp.fill(-1);
            for (int i = 0; i < 6; ++i) mp[o[i]] = (int8_t)i;
            maps.push_back({mp, 6});
        }
        for (int step = 1; step < k; ++step) {
            const Pasch &Pn = Ps[perm[step]];
            const auto &on = ords[perm[step]];
            std::vector<std::pair<Map24, int>> next_maps;
            Pasch best_Q; bool has_best_Q = false;
            for (const auto &[mp, nid0] : maps) {
                for (const auto &o : on) {
                    Map24 m2 = mp;
                    int nid = nid0;
                    for (int i = 0; i < 6; ++i) {
                        if (m2[o[i]] == -1) m2[o[i]] = (int8_t)(nid++);
                    }
                    Pasch Qn;
                    for (int t = 0; t < 4; ++t) {
                        int a, b, c; unpack_tri(Pn[t], a, b, c);
                        Qn[t] = pack_tri(m2[a], m2[b], m2[c]);
                    }
                    std::sort(Qn.begin(), Qn.end());
                    if (!has_best_Q || Qn < best_Q) {
                        has_best_Q = true;
                        best_Q = Qn;
                        next_maps.clear();
                        next_maps.push_back({m2, nid});
                    } else if (Qn == best_Q) {
                        next_maps.push_back({m2, nid});
                    }
                }
            }
            maps.swap(next_maps);
        }
        for (const auto &[mp, _] : maps) {
            std::vector<Pasch> sig(k);
            for (int i = 0; i < k; ++i) {
                for (int t = 0; t < 4; ++t) {
                    int a, b, c; unpack_tri(Ps[i][t], a, b, c);
                    sig[i][t] = pack_tri(mp[a], mp[b], mp[c]);
                }
                std::sort(sig[i].begin(), sig[i].end());
            }
            std::sort(sig.begin(), sig.end());
            if (best.empty() || sig < best) best = std::move(sig);
        }
    } while (std::next_permutation(perm.begin(), perm.end()));
    return best;
}

using SetSig = std::vector<std::vector<Pasch>>;
SetSig canon_pasch_set(const std::vector<Pasch> &Ps) {
    int k = (int)Ps.size();
    uint32_t vm[4];
    for (int i = 0; i < k; ++i) vm[i] = pasch_vmask(Ps[i]);
    bool vis[4] = {false};
    SetSig comps;
    for (int i = 0; i < k; ++i) {
        if (vis[i]) continue;
        std::vector<Pasch> comp;
        std::vector<int> st = {i};
        vis[i] = true;
        while (!st.empty()) {
            int u = st.back(); st.pop_back();
            comp.push_back(Ps[u]);
            for (int j = 0; j < k; ++j) {
                if (!vis[j] && (vm[u] & vm[j])) {
                    vis[j] = true;
                    st.push_back(j);
                }
            }
        }
        comps.push_back(canon_connected_pasches(comp));
    }
    std::sort(comps.begin(), comps.end());
    return comps;
}

struct Orbit3 {
    Pasch P1, P2, P3;
    int v123;
    u64 w[4];
    double w_up;
};

void enum_subsets(int n, int k, int start, std::vector<int> &cur, std::vector<std::vector<int>> &out) {
    if ((int)cur.size() == k) { out.push_back(cur); return; }
    for (int i = start; i <= n - (k - (int)cur.size()); ++i) {
        cur.push_back(i);
        enum_subsets(n, k, i + 1, cur, out);
        cur.pop_back();
    }
}

int main(int argc, char **argv) {
    int n_threads = 1;
    if (argc >= 2) {
        n_threads = std::max(1, std::atoi(argv[1]));
    }
    auto t0 = std::chrono::steady_clock::now();
    auto elapsed = [&]() {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    };

    printf("Running compute_exact_f4 with n_threads=%d\n", n_threads);
    init_lanes();
    init_pasches();

    // Step 1: Build exact 46 orbits of (P1, P2) mod Aut(P1)
    struct Orbit2 { Pasch P2; int k2; u64 w[4]; double w_up; };
    std::map<Pasch, Orbit2> p2_map;
    for (int k2 = 0; k2 <= 6; ++k2) {
        std::vector<std::vector<int>> subs;
        std::vector<int> cur;
        enum_subsets(6, k2, 0, cur, subs);
        u64 w_step[4];
        for (int L = 0; L < 4; ++L)
            w_step[L] = mulm(LC[L].inv24, LC[L].inv_fact[6 - k2], LC[L].m);
        double w_step_up = (1.0 / 24.0) * INV_FACT_UP[6 - k2] * SAFETY;
        for (const auto &S2 : subs) {
            int V2[6];
            for (int i = 0; i < k2; ++i) V2[i] = S2[i];
            for (int i = 0; i < 6 - k2; ++i) V2[k2 + i] = 6 + i;
            for (const auto &Ploc : ALL_30) {
                Pasch P2;
                for (int t = 0; t < 4; ++t) {
                    int a, b, c; unpack_tri(Ploc[t], a, b, c);
                    P2[t] = pack_tri(V2[a], V2[b], V2[c]);
                }
                std::sort(P2.begin(), P2.end());
                if (P2 == P_STD) continue;
                Pasch ck;
                if (k2 <= 1) {
                    ck = {pack_tri(0, 1, 2 + k2), 0, 0, 0};
                } else {
                    bool first = true;
                    std::vector<int> fr(6 - k2);
                    std::iota(fr.begin(), fr.end(), 6);
                    for (const auto &aut : AUT_P1) {
                        std::sort(fr.begin(), fr.end());
                        do {
                            int mp[12];
                            for (int i = 0; i < 6; ++i) mp[i] = aut[i];
                            for (int i = 0; i < 6 - k2; ++i) mp[fr[i]] = 6 + i;
                            Pasch Q2;
                            for (int t = 0; t < 4; ++t) {
                                int a, b, c; unpack_tri(P2[t], a, b, c);
                                Q2[t] = pack_tri(mp[a], mp[b], mp[c]);
                            }
                            std::sort(Q2.begin(), Q2.end());
                            if (first || Q2 < ck) { ck = Q2; first = false; }
                        } while (std::next_permutation(fr.begin(), fr.end()));
                    }
                }
                auto it = p2_map.find(ck);
                if (it == p2_map.end()) {
                    Orbit2 o; o.P2 = P2; o.k2 = k2; o.w_up = w_step_up;
                    for (int L = 0; L < 4; ++L) o.w[L] = w_step[L];
                    p2_map[ck] = o;
                } else {
                    it->second.w_up = (it->second.w_up + w_step_up) * SAFETY;
                    for (int L = 0; L < 4; ++L)
                        it->second.w[L] = addm(it->second.w[L], w_step[L], LC[L].m);
                }
            }
        }
    }
    printf("Built %zu exact (P1, P2) orbits in %.3fs (expected 46)\n", p2_map.size(), elapsed());
    assert(p2_map.size() == 46);

    // Step 2: Build ALL exact unordered {P1, P2, P3} orbits
    std::map<SetSig, Orbit3> p3_map;
    long long raw3 = 0;
    for (const auto &[ck, o2] : p2_map) {
        int v12 = 12 - o2.k2;
        for (int k3 = 0; k3 <= std::min(6, v12); ++k3) {
            int v123 = v12 + 6 - k3;
            u64 w_tot[4];
            for (int L = 0; L < 4; ++L)
                w_tot[L] = mulm(o2.w[L], LC[L].inv_fact[6 - k3], LC[L].m);
            double w_tot_up = o2.w_up * INV_FACT_UP[6 - k3] * SAFETY;
            std::vector<std::vector<int>> subs;
            std::vector<int> cur;
            enum_subsets(v12, k3, 0, cur, subs);
            for (const auto &S3 : subs) {
                int V3[6];
                for (int i = 0; i < k3; ++i) V3[i] = S3[i];
                for (int i = 0; i < 6 - k3; ++i) V3[k3 + i] = v12 + i;
                for (const auto &Ploc : ALL_30) {
                    Pasch P3;
                    for (int t = 0; t < 4; ++t) {
                        int a, b, c; unpack_tri(Ploc[t], a, b, c);
                        P3[t] = pack_tri(V3[a], V3[b], V3[c]);
                    }
                    std::sort(P3.begin(), P3.end());
                    if (P3 == P_STD || P3 == o2.P2) continue;
                    raw3++;
                    SetSig sig = canon_pasch_set({P_STD, o2.P2, P3});
                    auto it = p3_map.find(sig);
                    if (it == p3_map.end()) {
                        Orbit3 o3;
                        o3.P1 = P_STD; o3.P2 = o2.P2; o3.P3 = P3;
                        o3.v123 = v123; o3.w_up = w_tot_up;
                        for (int L = 0; L < 4; ++L) o3.w[L] = w_tot[L];
                        p3_map[sig] = o3;
                    } else {
                        it->second.w_up = (it->second.w_up + w_tot_up) * SAFETY;
                        for (int L = 0; L < 4; ++L)
                            it->second.w[L] = addm(it->second.w[L], w_tot[L], LC[L].m);
                    }
                }
            }
        }
    }
    std::vector<Orbit3> orbits3;
    orbits3.reserve(p3_map.size());
    for (auto &[sig, o3] : p3_map) orbits3.push_back(o3);
    printf("Collapsed %lld raw 3-Pasch terms into %zu exact {P1,P2,P3} orbits in %.3fs!\n",
           raw3, orbits3.size(), elapsed());
    fflush(stdout);

    // BUILT-IN SELF-VERIFICATION: REPRODUCE EXACT kappa_(3) (n^4=0, n^3=0, n^2=0, n^1=1/4)
    Series4 p1 = compute_p_series(P_STD.data(), 4, true);
    Series4 p1p1 = mul_series(p1, p1);
    Series4 p1p1p1 = mul_series(p1p1, p1);
    Series4 p1p1p1p1 = mul_series(p1p1p1, p1);

    u64 k3_ans[4][5] = {{0}};
    double k3_abs_bound[5] = {0.0};
    for (const auto &o3 : orbits3) {
        Tri u12[8], u13[8], u23[8], u123[12];
        memcpy(u12, o3.P1.data(), 4*sizeof(Tri)); memcpy(u12+4, o3.P2.data(), 4*sizeof(Tri));
        memcpy(u13, o3.P1.data(), 4*sizeof(Tri)); memcpy(u13+4, o3.P3.data(), 4*sizeof(Tri));
        memcpy(u23, o3.P2.data(), 4*sizeof(Tri)); memcpy(u23+4, o3.P3.data(), 4*sizeof(Tri));
        memcpy(u123, o3.P1.data(), 4*sizeof(Tri)); memcpy(u123+4, o3.P2.data(), 4*sizeof(Tri)); memcpy(u123+8, o3.P3.data(), 4*sizeof(Tri));

        Series4 p12 = compute_p_series(u12, 8, true);
        Series4 p13 = compute_p_series(u13, 8, true);
        Series4 p23 = compute_p_series(u23, 8, true);
        Series4 p123 = compute_p_series(u123, 12, true);

        Series4 p12_p3 = mul_series(p12, p1);
        Series4 p13_p2 = mul_series(p13, p1);
        Series4 p23_p1 = mul_series(p23, p1);

        int B_ref = 12;
        if (p123.ok) B_ref = std::min(B_ref, p123.B);
        if (p12_p3.ok) B_ref = std::min(B_ref, p12_p3.B);
        if (p13_p2.ok) B_ref = std::min(B_ref, p13_p2.B);
        if (p23_p1.ok) B_ref = std::min(B_ref, p23_p1.B);
        int pow0 = o3.v123 - B_ref;
        if (pow0 < 1) continue;

        u64 phi[4][7] = {{0}};
        double abs_phi[7] = {0.0};
        add_shifted_4(phi, abs_phi, p123, B_ref, 1);
        add_shifted_4(phi, abs_phi, p12_p3, B_ref, -1);
        add_shifted_4(phi, abs_phi, p13_p2, B_ref, -1);
        add_shifted_4(phi, abs_phi, p23_p1, B_ref, -1);
        add_shifted_4(phi, abs_phi, p1p1p1, B_ref, 2);

        double abs_prod[7] = {0.0};
        poly_mul7_abs(ABS_FALL[o3.v123], abs_phi, abs_prod);
        for (int pw = 1; pw <= 4; ++pw) {
            int idx = pow0 - pw;
            if (idx >= 0 && idx < 7) {
                k3_abs_bound[pw] = (k3_abs_bound[pw] + abs_prod[idx] * o3.w_up) * SAFETY;
            }
        }

        for (int L = 0; L < 4; ++L) {
            u64 prod[7];
            poly_mul7(LC[L].fall[o3.v123], phi[L], prod, LC[L].m);
            for (int pw = 1; pw <= 4; ++pw) {
                int idx = pow0 - pw;
                if (idx >= 0 && idx < 7) {
                    k3_ans[L][pw] = addm(k3_ans[L][pw], mulm(prod[idx], o3.w[L], LC[L].m), LC[L].m);
                }
            }
        }
    }
    printf("\n=== C++ SELF-CHECK ON 3-PASCH kappa_(3) (t=%.3fs) ===\n", elapsed());
    for (int L = 0; L < 4; ++L) {
        u64 quarter = LC[L].inv4;
        printf("  Lane %d (dummy_c4=%lld): n^4=%llu n^3=%llu n^2=%llu n^1==1/4? %s\n",
               L, (long long)DUMMY_C4[L],
               (unsigned long long)k3_ans[L][4],
               (unsigned long long)k3_ans[L][3],
               (unsigned long long)k3_ans[L][2],
               (k3_ans[L][1] == quarter ? "YES (EXACT 1/4!)" : "NO!"));
        assert(k3_ans[L][4] == 0 && k3_ans[L][3] == 0 && k3_ans[L][2] == 0 && k3_ans[L][1] == quarter);
    }
    printf("ABS_BOUND_K3 n4=%.6e n3=%.6e n2=%.6e n1=%.6e\n",
           k3_abs_bound[4], k3_abs_bound[3], k3_abs_bound[2], k3_abs_bound[1]);
    fflush(stdout);

    // STEP 3: EXACT 4-PASCH COMPUTATION OF f_4 (n^6, n^5, n^4, n^3, n^2)
    std::atomic<size_t> next_orb{0};
    std::atomic<long long> total_p4_evals{0};
    std::atomic<long long> total_p4_pruned{0};

    std::vector<std::array<std::array<u64, 7>, 4>> t_acc(n_threads);
    std::vector<std::array<double, 7>> t_abs_acc(n_threads);
    std::vector<double> t_sum_w_eval(n_threads, 0.0);
    for (int t = 0; t < n_threads; ++t) {
        t_abs_acc[t].fill(0.0);
        for (int L = 0; L < 4; ++L)
            t_acc[t][L].fill(0);
    }

    auto worker = [&](int tid) {
        long long local_evals = 0, local_pruned = 0;
        while (true) {
            size_t oi = next_orb.fetch_add(1);
            if (oi >= orbits3.size()) break;
            const Orbit3 &o3 = orbits3[oi];
            int v123 = o3.v123;

            Tri u12[8], u13[8], u23[8], u123[12];
            memcpy(u12, o3.P1.data(), 4*sizeof(Tri)); memcpy(u12+4, o3.P2.data(), 4*sizeof(Tri));
            memcpy(u13, o3.P1.data(), 4*sizeof(Tri)); memcpy(u13+4, o3.P3.data(), 4*sizeof(Tri));
            memcpy(u23, o3.P2.data(), 4*sizeof(Tri)); memcpy(u23+4, o3.P3.data(), 4*sizeof(Tri));
            memcpy(u123, o3.P1.data(), 4*sizeof(Tri)); memcpy(u123+4, o3.P2.data(), 4*sizeof(Tri)); memcpy(u123+8, o3.P3.data(), 4*sizeof(Tri));

            Series4 p12 = compute_p_series(u12, 8, true);
            Series4 p13 = compute_p_series(u13, 8, true);
            Series4 p23 = compute_p_series(u23, 8, true);
            Series4 p123 = compute_p_series(u123, 12, true);

            Series4 p123_p4 = mul_series(p123, p1);
            Series4 p12_p3_p4 = mul_series(p12, p1p1);
            Series4 p13_p2_p4 = mul_series(p13, p1p1);
            Series4 p23_p1_p4 = mul_series(p23, p1p1);

            int B_base = 16;
            if (p123_p4.ok) B_base = std::min(B_base, p123_p4.B);
            if (p12_p3_p4.ok) B_base = std::min(B_base, p12_p3_p4.B);
            if (p13_p2_p4.ok) B_base = std::min(B_base, p13_p2_p4.B);
            if (p23_p1_p4.ok) B_base = std::min(B_base, p23_p1_p4.B);

            for (int k4 = 0; k4 <= std::min(6, v123); ++k4) {
                int v = v123 + 6 - k4;
                // Any 4 distinct Pasches span >= 7 triples (6 triples on 7 vertices is Fano minus a line,
                // which has only 3 Pasches), so B_ref >= 7 and v <= 8 implies v - B_ref <= 1 < 2.
                if (v - 7 < 2) { continue; }

                u64 w_tot[4];
                for (int L = 0; L < 4; ++L)
                    w_tot[L] = mulm(o3.w[L], LC[L].inv_fact[6 - k4], LC[L].m);
                double w_tot_up = o3.w_up * INV_FACT_UP[6 - k4] * SAFETY;

                std::vector<std::vector<int>> subs;
                std::vector<int> cur;
                enum_subsets(v123, k4, 0, cur, subs);

                for (const auto &S4 : subs) {
                    int V4[6];
                    for (int i = 0; i < k4; ++i) V4[i] = S4[i];
                    for (int i = 0; i < 6 - k4; ++i) V4[k4 + i] = v123 + i;

                    for (const auto &Ploc : ALL_30) {
                        Pasch P4;
                        for (int t = 0; t < 4; ++t) {
                            int a, b, c; unpack_tri(Ploc[t], a, b, c);
                            P4[t] = pack_tri(V4[a], V4[b], V4[c]);
                        }
                        std::sort(P4.begin(), P4.end());
                        if (P4 == o3.P1 || P4 == o3.P2 || P4 == o3.P3) continue;

                        auto fast_lin_B = [](const Tri* ts, int nt) -> int {
                            Tri U[16];
                            for (int i = 0; i < nt; ++i) U[i] = ts[i];
                            std::sort(U, U + nt);
                            int nU = (int)(std::unique(U, U + nt) - U);
                            uint32_t adj[24] = {0};
                            for (int i = 0; i < nU; ++i) {
                                int a, b, c; unpack_tri(U[i], a, b, c);
                                if (((adj[a]>>b)&1) || ((adj[a]>>c)&1) || ((adj[b]>>c)&1)) return 99;
                                adj[a] |= (1u<<b)|(1u<<c);
                                adj[b] |= (1u<<a)|(1u<<c);
                                adj[c] |= (1u<<a)|(1u<<b);
                            }
                            return nU;
                        };

                        Tri u14[8], u24[8], u34[8];
                        memcpy(u14, o3.P1.data(), 4*sizeof(Tri)); memcpy(u14+4, P4.data(), 4*sizeof(Tri));
                        memcpy(u24, o3.P2.data(), 4*sizeof(Tri)); memcpy(u24+4, P4.data(), 4*sizeof(Tri));
                        memcpy(u34, o3.P3.data(), 4*sizeof(Tri)); memcpy(u34+4, P4.data(), 4*sizeof(Tri));

                        int b14 = fast_lin_B(u14, 8);
                        int b24 = fast_lin_B(u24, 8);
                        int b34 = fast_lin_B(u34, 8);

                        Tri u124[12], u134[12], u234[12], u1234[16];
                        int b124 = 99, b134 = 99, b234 = 99, b1234 = 99;
                        if (p12.ok && b14 < 99 && b24 < 99) {
                            memcpy(u124, u12, 8*sizeof(Tri)); memcpy(u124+8, P4.data(), 4*sizeof(Tri));
                            b124 = fast_lin_B(u124, 12);
                        }
                        if (p13.ok && b14 < 99 && b34 < 99) {
                            memcpy(u134, u13, 8*sizeof(Tri)); memcpy(u134+8, P4.data(), 4*sizeof(Tri));
                            b134 = fast_lin_B(u134, 12);
                        }
                        if (p23.ok && b24 < 99 && b34 < 99) {
                            memcpy(u234, u23, 8*sizeof(Tri)); memcpy(u234+8, P4.data(), 4*sizeof(Tri));
                            b234 = fast_lin_B(u234, 12);
                        }
                        if (p123.ok && b124 < 99 && b134 < 99 && b234 < 99) {
                            memcpy(u1234, u123, 12*sizeof(Tri)); memcpy(u1234+12, P4.data(), 4*sizeof(Tri));
                            b1234 = fast_lin_B(u1234, 16);
                        }

                        int B_ref = B_base;
                        if (b1234 < 99) B_ref = std::min(B_ref, b1234);
                        if (b124 < 99) B_ref = std::min(B_ref, b124 + 4);
                        if (b134 < 99) B_ref = std::min(B_ref, b134 + 4);
                        if (b234 < 99) B_ref = std::min(B_ref, b234 + 4);
                        if (p12.ok && b34 < 99) B_ref = std::min(B_ref, p12.B + b34);
                        if (p13.ok && b24 < 99) B_ref = std::min(B_ref, p13.B + b24);
                        if (p23.ok && b14 < 99) B_ref = std::min(B_ref, p23.B + b14);
                        if (b14 < 99) B_ref = std::min(B_ref, b14 + 8);
                        if (b24 < 99) B_ref = std::min(B_ref, b24 + 8);
                        if (b34 < 99) B_ref = std::min(B_ref, b34 + 8);

                        int pow0 = v - B_ref;
                        if (pow0 < 2) { local_pruned++; continue; }
                        local_evals++;
                        t_sum_w_eval[tid] += w_tot_up;

                        bool need_p3 = (pow0 - 2 >= 3);
                        Series4 p14   = (b14 < 99)   ? compute_p_series(u14, 8, need_p3) : Series4{};
                        Series4 p24   = (b24 < 99)   ? compute_p_series(u24, 8, need_p3) : Series4{};
                        Series4 p34   = (b34 < 99)   ? compute_p_series(u34, 8, need_p3) : Series4{};
                        Series4 p124  = (b124 < 99)  ? compute_p_series(u124, 12, need_p3) : Series4{};
                        Series4 p134  = (b134 < 99)  ? compute_p_series(u134, 12, need_p3) : Series4{};
                        Series4 p234  = (b234 < 99)  ? compute_p_series(u234, 12, need_p3) : Series4{};
                        Series4 p1234 = (b1234 < 99) ? compute_p_series(u1234, 16, need_p3) : Series4{};

                        u64 phi[4][7] = {{0}};
                        double abs_phi[7] = {0.0};
                        add_shifted_4(phi, abs_phi, p1234, B_ref, 1);
                        add_shifted_4(phi, abs_phi, p123_p4, B_ref, -1);
                        if (p124.ok) add_shifted_4(phi, abs_phi, mul_series(p124, p1), B_ref, -1);
                        if (p134.ok) add_shifted_4(phi, abs_phi, mul_series(p134, p1), B_ref, -1);
                        if (p234.ok) add_shifted_4(phi, abs_phi, mul_series(p234, p1), B_ref, -1);

                        if (p12.ok && p34.ok) add_shifted_4(phi, abs_phi, mul_series(p12, p34), B_ref, -1);
                        if (p13.ok && p24.ok) add_shifted_4(phi, abs_phi, mul_series(p13, p24), B_ref, -1);
                        if (p23.ok && p14.ok) add_shifted_4(phi, abs_phi, mul_series(p23, p14), B_ref, -1);

                        add_shifted_4(phi, abs_phi, p12_p3_p4, B_ref, 2);
                        add_shifted_4(phi, abs_phi, p13_p2_p4, B_ref, 2);
                        add_shifted_4(phi, abs_phi, p23_p1_p4, B_ref, 2);
                        if (p14.ok) add_shifted_4(phi, abs_phi, mul_series(p14, p1p1), B_ref, 2);
                        if (p24.ok) add_shifted_4(phi, abs_phi, mul_series(p24, p1p1), B_ref, 2);
                        if (p34.ok) add_shifted_4(phi, abs_phi, mul_series(p34, p1p1), B_ref, 2);

                        add_shifted_4(phi, abs_phi, p1p1p1p1, B_ref, -6);

                        double abs_prod[7] = {0.0};
                        poly_mul7_abs(ABS_FALL[v], abs_phi, abs_prod);
                        for (int pw = 2; pw <= 6; ++pw) {
                            int idx = pow0 - pw;
                            if (idx >= 0 && idx < 7) {
                                t_abs_acc[tid][pw] = (t_abs_acc[tid][pw] + abs_prod[idx] * w_tot_up) * SAFETY;
                            }
                        }

                        for (int L = 0; L < 4; ++L) {
                            u64 prod[7];
                            poly_mul7(LC[L].fall[v], phi[L], prod, LC[L].m);
                            for (int pw = 2; pw <= 6; ++pw) {
                                int idx = pow0 - pw;
                                if (idx >= 0 && idx < 7) {
                                    t_acc[tid][L][pw] = addm(t_acc[tid][L][pw],
                                                             mulm(prod[idx], w_tot[L], LC[L].m), LC[L].m);
                                }
                            }
                        }
                    }
                }
            }
            if ((oi + 1) % 2000 == 0 || oi + 1 == orbits3.size()) {
                printf("  Progress: %zu / %zu orbits (t=%.1fs)\n", oi + 1, orbits3.size(), elapsed());
                fflush(stdout);
            }
        }
        total_p4_evals += local_evals;
        total_p4_pruned += local_pruned;
    };

    std::vector<std::thread> threads;
    for (int t = 0; t < n_threads; ++t) threads.emplace_back(worker, t);
    for (auto &th : threads) th.join();

    u64 k4_ans[4][7] = {{0}};
    double k4_abs_bound[7] = {0.0};
    double sum_w_eval = 0.0;
    for (int t = 0; t < n_threads; ++t) {
        sum_w_eval = (sum_w_eval + t_sum_w_eval[t]) * SAFETY;
        for (int pw = 2; pw <= 6; ++pw)
            k4_abs_bound[pw] = (k4_abs_bound[pw] + t_abs_acc[t][pw]) * SAFETY;
        for (int L = 0; L < 4; ++L)
            for (int pw = 2; pw <= 6; ++pw)
                k4_ans[L][pw] = addm(k4_ans[L][pw], t_acc[t][L][pw], LC[L].m);
    }

    printf("\n=== EXACT 4-PASCH kappa_(4) RESULT (t=%.2fs, evals=%lld, pruned=%lld, sum_w_eval=%.6e) ===\n",
           elapsed(), (long long)total_p4_evals, (long long)total_p4_pruned, sum_w_eval);
    printf("ABS_BOUND_K4 n6=%.6e n5=%.6e n4=%.6e n3=%.6e n2=%.6e\n",
           k4_abs_bound[6], k4_abs_bound[5], k4_abs_bound[4], k4_abs_bound[3], k4_abs_bound[2]);
    for (int L = 0; L < 4; ++L) {
        printf("  Lane %d (P=%llu, dummy_c4=%lld):\n", L, (unsigned long long)PMOD[L], (long long)DUMMY_C4[L]);
        printf("    n^6 = %llu\n", (unsigned long long)k4_ans[L][6]);
        printf("    n^5 = %llu\n", (unsigned long long)k4_ans[L][5]);
        printf("    n^4 = %llu\n", (unsigned long long)k4_ans[L][4]);
        printf("    n^3 = %llu\n", (unsigned long long)k4_ans[L][3]);
        printf("    n^2 = %llu\n", (unsigned long long)k4_ans[L][2]);
    }
    return 0;
}
