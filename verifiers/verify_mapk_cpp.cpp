// Copyright (c) 2026 Anders Houlberg. All rights reserved.
// Released under MIT license as described in the file LICENSE.
//
// Standalone Zero-Dependency C++17 Exact 128-bit Integer Verifier for the
// 4-Intermediate Sequential Distributive Dual Phosphorylation (MAPK) Network (1).
//
// Zero floats, zero bare asserts, zero trusted precomputed polynomial files:
//   - Constructs N (9x12), B (9x12), E (12x6), W (3x9) directly from the 12 reactions.
//   - Computes a_1..a_6 via exact integer Cauchy-Binet Bareiss determinants.
//   - Verifies Theorem 1 (exact factorization a_6 = F(l) * a_6_tilde(h)).
//   - Verifies Theorem 2 (global 0-NEG for a_1..a_4, H_2, H_3, H_4, K_4 and 4-cone Psatz for a_5).
//   - Verifies Theorem 3 across all 4 cones (Cone 1a, Cone 1b, Cone 2, Cone 3 with 2,658 exact
//     integer AM-GM trinomials, zero double-counting, boundary-strict N_4 positivity, 6-bit carry
//     guards, and __int128 overflow guards).
//   - Supports --mode full (all 6,348 slices in every cone = 25,392 slice certifications)
//     and --mode fast (Theorems 1-2, all N_4 slices in all 4 cones, all 64 AM-GM-touched
//     slices in Cone 3, and 20 deterministic low-reversibility slices per cone).

#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <mutex>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

namespace {

using i128 = __int128_t;
using u128 = __uint128_t;
using u64 = uint64_t;
using u32 = uint32_t;

static constexpr i128 I128_LIMIT = (i128(1) << 118);
static constexpr i128 AMGM_C_LIMIT = (i128(1) << 58);

[[noreturn]] void fail(const std::string& msg) {
    std::cerr << "VERIFICATION_ERROR: " << msg << "\n";
    std::exit(1);
}

void require(bool cond, const std::string& msg) {
    if (!cond) fail(msg);
}

std::string i128_to_str(i128 v) {
    if (v == 0) return "0";
    bool neg = (v < 0);
    u128 x = neg ? u128(-(v + 1)) + 1 : u128(v);
    std::string s;
    while (x > 0) {
        s.push_back(char('0' + int(x % 10)));
        x /= 10;
    }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

inline i128 checked_add(i128 a, i128 b) {
    i128 s = a + b;
    if (s > I128_LIMIT || s < -I128_LIMIT) fail("i128 addition overflow guard triggered");
    return s;
}

inline i128 checked_mul(i128 a, i128 b) {
    if (a == 0 || b == 0) return 0;
    u128 ua = (a < 0) ? u128(-(a + 1)) + 1 : u128(a);
    u128 ub = (b < 0) ? u128(-(b + 1)) + 1 : u128(b);
    if (ua > u128(I128_LIMIT) / ub) fail("i128 multiplication overflow guard triggered");
    return a * b;
}

u128 isqrt_floor_u128(u128 n) {
    if (n <= 1) return n;
    u128 lo = 1, hi = (u128(1) << 64) - 1;
    if (n < hi) hi = n;
    while (lo < hi) {
        u128 mid = lo + (hi - lo + 1) / 2;
        if (mid <= n / mid) lo = mid;
        else hi = mid - 1;
    }
    return lo;
}

// Standard FIPS 180-4 SHA-256 for canonical cross-verifier digest checks
struct Sha256 {
    u32 h[8];
    u64 total_bytes = 0;
    uint8_t buf[64];
    size_t buf_len = 0;

    Sha256() {
        h[0] = 0x6a09e667u; h[1] = 0xbb67ae85u; h[2] = 0x3c6ef372u; h[3] = 0xa54ff53au;
        h[4] = 0x510e527fu; h[5] = 0x9b05688cu; h[6] = 0x1f83d9abu; h[7] = 0x5be0cd19u;
    }

    static inline u32 rotr(u32 x, u32 n) { return (x >> n) | (x << (32 - n)); }

    void compress(const uint8_t block[64]) {
        static constexpr u32 K[64] = {
            0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
            0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
            0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
            0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
            0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
            0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
            0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
            0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
        };
        u32 w[64];
        for (int i = 0; i < 16; ++i) {
            w[i] = (u32(block[4 * i]) << 24) | (u32(block[4 * i + 1]) << 16) |
                   (u32(block[4 * i + 2]) << 8) | u32(block[4 * i + 3]);
        }
        for (int i = 16; i < 64; ++i) {
            u32 s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >> 3);
            u32 s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16] + s0 + w[i - 7] + s1;
        }
        u32 a = h[0], b = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6], hh = h[7];
        for (int i = 0; i < 64; ++i) {
            u32 S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
            u32 ch = (e & f) ^ ((~e) & g);
            u32 t1 = hh + S1 + ch + K[i] + w[i];
            u32 S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
            u32 maj = (a & b) ^ (a & c) ^ (b & c);
            u32 t2 = S0 + maj;
            hh = g; g = f; f = e; e = d + t1;
            d = c; c = b; b = a; a = t1 + t2;
        }
        h[0] += a; h[1] += b; h[2] += c; h[3] += d;
        h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
    }

    void update(const void* data, size_t len) {
        const auto* p = static_cast<const uint8_t*>(data);
        total_bytes += len;
        size_t i = 0;
        if (buf_len > 0) {
            while (i < len && buf_len < 64) buf[buf_len++] = p[i++];
            if (buf_len == 64) { compress(buf); buf_len = 0; }
        }
        while (i + 64 <= len) { compress(p + i); i += 64; }
        while (i < len) buf[buf_len++] = p[i++];
    }

    void update_str(const std::string& s) { update(s.data(), s.size()); }

    std::string hex_digest() {
        u64 bit_len = total_bytes * 8;
        uint8_t pad = 0x80;
        update(&pad, 1);
        uint8_t z = 0;
        while (buf_len != 56) update(&z, 1);
        uint8_t len_be[8];
        for (int i = 0; i < 8; ++i) len_be[7 - i] = uint8_t((bit_len >> (8 * i)) & 0xffu);
        update(len_be, 8);
        static constexpr char HEX[] = "0123456789abcdef";
        std::string out;
        out.reserve(64);
        for (int i = 0; i < 8; ++i) {
            for (int shift = 28; shift >= 0; shift -= 4) {
                out.push_back(HEX[(h[i] >> shift) & 0xfu]);
            }
        }
        return out;
    }
};

// Packing: 9 h-variables x 6 bits = 54 bits (max exponent 62, runtime carry guard);
// 6 l-variables x 5 bits = 30 bits (max exponent 30, runtime carry guard).
static inline u64 pack9(const std::array<int, 9>& h) {
    u64 k = 0;
    for (int i = 0; i < 9; ++i) {
        if (h[i] < 0 || h[i] > 62) fail("pack9 exponent out of [0, 62]");
        k |= (u64(h[i]) << (6 * i));
    }
    return k;
}

static inline std::array<int, 9> unpack9(u64 k) {
    std::array<int, 9> h{};
    for (int i = 0; i < 9; ++i) h[i] = int((k >> (6 * i)) & 63ULL);
    return h;
}

static inline u64 pack6(const std::array<int, 6>& l) {
    u64 k = 0;
    for (int i = 0; i < 6; ++i) {
        if (l[i] < 0 || l[i] > 30) fail("pack6 exponent out of [0, 30]");
        k |= (u64(l[i]) << (5 * i));
    }
    return k;
}

static inline std::array<int, 6> unpack6(u64 k) {
    std::array<int, 6> l{};
    for (int i = 0; i < 6; ++i) l[i] = int((k >> (5 * i)) & 31ULL);
    return l;
}

static inline u64 sym6(u64 k) {
    auto l = unpack6(k);
    return pack6({l[1], l[0], l[4], l[5], l[2], l[3]});
}

static inline u64 sym9(u64 k) {
    auto h = unpack9(k);
    return pack9({h[2], h[1], h[0], h[4], h[3], h[7], h[8], h[5], h[6]});
}

static inline u64 mix64(u64 x) {
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    x *= 0xc4ceb9fe1a85ec53ULL;
    x ^= x >> 33;
    return x;
}

struct FlatMap {
    struct Slot { u64 k; i128 v; u32 gen; };
    std::vector<Slot> tab;
    std::vector<u32> used;
    u32 mask;
    u32 gen = 1;

    explicit FlatMap(size_t pow2_sz)
        : tab(pow2_sz, {0, 0, 0}), mask(u32(pow2_sz - 1)) {
        used.reserve(pow2_sz / 2);
    }

    void clear() {
        used.clear();
        if (++gen == 0) {
            for (auto& s : tab) s.gen = 0;
            gen = 1;
        }
    }

    void grow() {
        FlatMap nm(tab.size() << 1);
        for (u32 i : used) nm.add_nogrow(tab[i].k, tab[i].v);
        *this = std::move(nm);
    }

    inline void add_nogrow(u64 k, i128 dv) {
        u32 idx = u32(mix64(k)) & mask;
        while (true) {
            Slot& s = tab[idx];
            if (s.gen != gen) {
                s.gen = gen; s.k = k; s.v = dv;
                used.push_back(idx);
                return;
            }
            if (s.k == k) {
                s.v += dv;
                return;
            }
            idx = (idx + 1) & mask;
        }
    }

    inline void add(u64 k, i128 dv) {
        if ((used.size() + 1) * 2 > tab.size()) grow();
        add_nogrow(k, dv);
    }

    inline void add_checked(u64 k, i128 dv) {
        if ((used.size() + 1) * 2 > tab.size()) grow();
        u32 idx = u32(mix64(k)) & mask;
        while (true) {
            Slot& s = tab[idx];
            if (s.gen != gen) {
                s.gen = gen; s.k = k; s.v = checked_add(0, dv);
                used.push_back(idx);
                return;
            }
            if (s.k == k) {
                s.v = checked_add(s.v, dv);
                return;
            }
            idx = (idx + 1) & mask;
        }
    }
};

struct Term { u64 k; i128 v; };
using HPoly = std::vector<Term>;
using HLPoly = std::unordered_map<u64, HPoly>;

static HPoly norm_h(HPoly p) {
    if (p.empty()) return p;
    std::sort(p.begin(), p.end(), [](const Term& a, const Term& b) { return a.k < b.k; });
    HPoly out;
    out.reserve(p.size());
    for (size_t i = 0; i < p.size(); ) {
        u64 k = p[i].k;
        i128 s = p[i].v;
        ++i;
        while (i < p.size() && p[i].k == k) {
            s = checked_add(s, p[i].v);
            ++i;
        }
        if (s != 0) out.push_back({k, s});
    }
    return out;
}

static HPoly h_add(const HPoly& A, const HPoly& B, i128 sc = 1) {
    HPoly out;
    out.reserve(A.size() + B.size());
    size_t i = 0, j = 0;
    while (i < A.size() && j < B.size()) {
        if (A[i].k < B[j].k) out.push_back(A[i++]);
        else if (B[j].k < A[i].k) {
            i128 v = checked_mul(sc, B[j].v);
            if (v != 0) out.push_back({B[j].k, v});
            ++j;
        } else {
            i128 v = checked_add(A[i].v, checked_mul(sc, B[j].v));
            if (v != 0) out.push_back({A[i].k, v});
            ++i; ++j;
        }
    }
    while (i < A.size()) out.push_back(A[i++]);
    while (j < B.size()) {
        i128 v = checked_mul(sc, B[j].v);
        if (v != 0) out.push_back({B[j].k, v});
        ++j;
    }
    return out;
}

static HLPoly hl_add(const HLPoly& A, const HLPoly& B, i128 sc = 1) {
    HLPoly out = A;
    for (const auto& kv : B) {
        auto it = out.find(kv.first);
        if (it == out.end()) {
            HPoly tmp;
            tmp.reserve(kv.second.size());
            for (const auto& t : kv.second) {
                i128 v = checked_mul(sc, t.v);
                if (v != 0) tmp.push_back({t.k, v});
            }
            if (!tmp.empty()) out.emplace(kv.first, std::move(tmp));
        } else {
            it->second = h_add(it->second, kv.second, sc);
            if (it->second.empty()) out.erase(it);
        }
    }
    return out;
}

static inline u128 abs_u128(i128 x) {
    return (x < 0) ? (u128(-(x + 1)) + 1) : u128(x);
}

static u128 max_abs_h(const HPoly& P) {
    u128 mx = 0;
    for (const auto& t : P) { u128 a = abs_u128(t.v); if (a > mx) mx = a; }
    return mx;
}

static u128 max_abs_hl(const HLPoly& P) {
    u128 mx = 0;
    for (const auto& kv : P)
        for (const auto& t : kv.second) { u128 a = abs_u128(t.v); if (a > mx) mx = a; }
    return mx;
}

static void check_prod_bound(u128 ma, u128 mb, u128 max_terms) {
    if (ma == 0 || mb == 0 || max_terms == 0) return;
    u128 lim = u128(I128_LIMIT);
    require(ma <= lim / mb, "i128 pre-loop product overflow guard triggered");
    u128 prod = ma * mb;
    require(prod <= lim / max_terms, "i128 pre-loop accumulation overflow guard triggered");
}

static std::array<int, 9> max_exp9(const HPoly& P) {
    std::array<int, 9> mx{};
    for (const auto& t : P) {
        auto h = unpack9(t.k);
        for (int i = 0; i < 9; ++i) mx[i] = std::max(mx[i], h[i]);
    }
    return mx;
}

static std::array<int, 9> max_exp9_hl(const HLPoly& P) {
    std::array<int, 9> mx{};
    for (const auto& kv : P) {
        for (const auto& t : kv.second) {
            auto h = unpack9(t.k);
            for (int i = 0; i < 9; ++i) mx[i] = std::max(mx[i], h[i]);
        }
    }
    return mx;
}

static std::array<int, 6> max_exp6_hl(const HLPoly& P) {
    std::array<int, 6> mx{};
    for (const auto& kv : P) {
        auto l = unpack6(kv.first);
        for (int i = 0; i < 6; ++i) mx[i] = std::max(mx[i], l[i]);
    }
    return mx;
}

static void check_carry9(const std::array<int, 9>& a, const std::array<int, 9>& b) {
    for (int i = 0; i < 9; ++i) {
        require(a[i] + b[i] <= 62, "pack9 carry guard triggered on var " + std::to_string(i));
    }
}

static void check_carry6(const std::array<int, 6>& a, const std::array<int, 6>& b) {
    for (int i = 0; i < 6; ++i) {
        require(a[i] + b[i] <= 30, "pack6 carry guard triggered on ray " + std::to_string(i));
    }
}

static HLPoly hl_mul(const HLPoly& A, const HLPoly& B, int nthreads = 1) {
    check_carry9(max_exp9_hl(A), max_exp9_hl(B));
    check_carry6(max_exp6_hl(A), max_exp6_hl(B));
    if (A.empty() || B.empty()) return {};
    u128 ma = max_abs_hl(A), mb = max_abs_hl(B);
    // Group (A_slice*, B_slice*) pairs by output l-key
    std::unordered_map<u64, std::vector<std::pair<const HPoly*, const HPoly*>>> groups;
    groups.reserve(A.size() * 4);
    for (const auto& ka : A) {
        for (const auto& kb : B) {
            groups[ka.first + kb.first].push_back({&ka.second, &kb.second});
        }
    }
    struct Job { u64 lk; std::vector<std::pair<const HPoly*, const HPoly*>> pairs; };
    std::vector<Job> jobs;
    jobs.reserve(groups.size());
    u128 max_job_terms = 0;
    for (auto& kv : groups) {
        u128 jt = 0;
        for (const auto& pr : kv.second) {
            jt += std::min(pr.first->size(), pr.second->size());
        }
        if (jt > max_job_terms) max_job_terms = jt;
        jobs.push_back({kv.first, std::move(kv.second)});
    }
    check_prod_bound(ma, mb, max_job_terms + 1);
    std::vector<HPoly> results(jobs.size());

    int nt = (jobs.size() >= 64 && nthreads > 1) ? std::min(nthreads, int(jobs.size())) : 1;
    std::atomic<size_t> next_job{0};
    auto run_worker = [&]() {
        FlatMap fm(1u << 16);
        while (true) {
            size_t idx = next_job.fetch_add(1);
            if (idx >= jobs.size()) break;
            fm.clear();
            for (const auto& pr : jobs[idx].pairs) {
                const HPoly& pa = *pr.first;
                const HPoly& pb = *pr.second;
                for (const auto& ta : pa) {
                    u64 hk = ta.k;
                    i128 av = ta.v;
                    for (const auto& tb : pb) {
                        fm.add(hk + tb.k, av * tb.v);
                    }
                }
            }
            HPoly hp;
            hp.reserve(fm.used.size());
            for (u32 si : fm.used) {
                i128 v = fm.tab[si].v;
                if (v > I128_LIMIT || v < -I128_LIMIT) fail("i128 overflow guard triggered in hl_mul");
                if (v != 0) hp.push_back({fm.tab[si].k, v});
            }
            if (!hp.empty()) {
                std::sort(hp.begin(), hp.end(), [](const Term& x, const Term& y) { return x.k < y.k; });
                results[idx] = std::move(hp);
            }
        }
    };
    if (nt == 1) {
        run_worker();
    } else {
        std::vector<std::thread> ths;
        for (int t = 0; t < nt; ++t) ths.emplace_back(run_worker);
        for (auto& th : ths) th.join();
    }
    HLPoly out;
    out.reserve(jobs.size());
    for (size_t i = 0; i < jobs.size(); ++i) {
        if (!results[i].empty()) out.emplace(jobs[i].lk, std::move(results[i]));
    }
    return out;
}

static HPoly h_mul(const HPoly& A, const HPoly& B) {
    check_carry9(max_exp9(A), max_exp9(B));
    std::unordered_map<u64, i128> acc;
    for (const auto& ta : A) {
        for (const auto& tb : B) {
            auto& slot = acc[ta.k + tb.k];
            slot = checked_add(slot, checked_mul(ta.v, tb.v));
        }
    }
    HPoly out;
    out.reserve(acc.size());
    for (const auto& kv : acc) if (kv.second != 0) out.push_back({kv.first, kv.second});
    std::sort(out.begin(), out.end(), [](const Term& a, const Term& b) { return a.k < b.k; });
    return out;
}

static std::string hash_hpoly(HPoly p) {
    p = norm_h(std::move(p));
    Sha256 sh;
    for (const auto& t : p) {
        auto h = unpack9(t.k);
        std::string line;
        for (int i = 0; i < 9; ++i) {
            if (i) line.push_back(',');
            line += std::to_string(h[i]);
        }
        line.push_back(':');
        line += i128_to_str(t.v);
        line.push_back('\n');
        sh.update_str(line);
    }
    return sh.hex_digest();
}

// Exact integer Bareiss determinant for k x k matrices (k <= 6)
static i128 bareiss_det(std::vector<std::vector<i128>> M) {
    int n = int(M.size());
    if (n == 0) return 1;
    i128 sign = 1;
    i128 prev_piv = 1;
    for (int k = 0; k < n; ++k) {
        int piv_row = k;
        while (piv_row < n && M[piv_row][k] == 0) ++piv_row;
        if (piv_row == n) return 0;
        if (piv_row != k) {
            std::swap(M[k], M[piv_row]);
            sign = -sign;
        }
        i128 piv = M[k][k];
        for (int i = k + 1; i < n; ++i) {
            for (int j = k + 1; j < n; ++j) {
                i128 num = checked_add(checked_mul(piv, M[i][j]), -checked_mul(M[i][k], M[k][j]));
                require(num % prev_piv == 0, "Bareiss exact division invariant violated");
                M[i][j] = num / prev_piv;
            }
            M[i][k] = 0;
        }
        prev_piv = piv;
    }
    return checked_mul(sign, M[n - 1][n - 1]);
}

// Linear substitution x[i_target] -> x[i_target] + x[i_base]
static i128 binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k == 0 || k == n) return 1;
    i128 res = 1;
    for (int i = 1; i <= k; ++i) res = (res * (n - k + i)) / i;
    return res;
}

static HLPoly subst_add(const HLPoly& P, int i_target, int i_base) {
    HLPoly out;
    out.reserve(P.size());
    for (const auto& lkv : P) {
        std::unordered_map<u64, i128> hmp;
        for (const auto& t : lkv.second) {
            auto h = unpack9(t.k);
            int d = h[i_target];
            if (d == 0) {
                auto& slot = hmp[t.k];
                slot = checked_add(slot, t.v);
            } else {
                for (int j = 0; j <= d; ++j) {
                    auto nh = h;
                    nh[i_base] += j;
                    nh[i_target] = d - j;
                    u64 nk = pack9(nh);
                    auto& slot = hmp[nk];
                    slot = checked_add(slot, checked_mul(binom(d, j), t.v));
                }
            }
        }
        HPoly hp;
        hp.reserve(hmp.size());
        for (const auto& kv : hmp) if (kv.second != 0) hp.push_back({kv.first, kv.second});
        if (!hp.empty()) {
            std::sort(hp.begin(), hp.end(), [](const Term& a, const Term& b) { return a.k < b.k; });
            out.emplace(lkv.first, std::move(hp));
        }
    }
    return out;
}

struct PolyStats {
    size_t slices = 0;
    size_t terms = 0;
    size_t neg = 0;
    size_t n4_slices = 0;
    size_t n4_terms = 0;
};

static PolyStats measure_hl(const HLPoly& P) {
    PolyStats st;
    st.slices = P.size();
    for (const auto& kv : P) {
        auto lv = unpack6(kv.first);
        bool is_n4 = (lv[2] == 0 && lv[3] == 0 && lv[4] == 0 && lv[5] == 0);
        if (is_n4) { ++st.n4_slices; st.n4_terms += kv.second.size(); }
        for (const auto& t : kv.second) {
            ++st.terms;
            if (t.v < 0) ++st.neg;
        }
    }
    return st;
}

struct NetworkData {
    int N[9][12]{};
    int B[9][12]{};
    int E[12][6]{};
    int W[3][9]{};
    int a6_sign_override = 1;
    int amgm_disc_slack = 0;
    bool amgm_skip_donor_sub = false;
};

static NetworkData build_default_network() {
    NetworkData net;
    // Reactions:
    //  0: S0+K->KS0   1: KS0->S1+K   2: S1+K->KS1   3: KS1->S2+K
    //  4: S2+F->FS2   5: FS2->S1+F   6: S1+F->FS1   7: FS1->S0+F
    //  8: KS0->S0+K   9: KS1->S1+K  10: FS2->S2+F  11: FS1->S1+F
    struct Rx { std::vector<int> re; std::vector<int> pr; };
    std::vector<Rx> rxs = {
        {{0,3}, {5}}, {{5}, {1,3}}, {{1,3}, {6}}, {{6}, {2,3}},
        {{2,4}, {7}}, {{7}, {1,4}}, {{1,4}, {8}}, {{8}, {0,4}},
        {{5}, {0,3}}, {{6}, {1,3}}, {{7}, {2,4}}, {{8}, {1,4}}
    };
    for (int j = 0; j < 12; ++j) {
        for (int s : rxs[j].re) { net.B[s][j] += 1; net.N[s][j] -= 1; }
        for (int s : rxs[j].pr) { net.N[s][j] += 1; }
    }
    const int E_init[12][6] = {
        {1,0,1,0,0,0}, {1,0,0,0,0,0}, {0,1,0,1,0,0}, {0,1,0,0,0,0},
        {0,1,0,0,1,0}, {0,1,0,0,0,0}, {1,0,0,0,0,1}, {1,0,0,0,0,0},
        {0,0,1,0,0,0}, {0,0,0,1,0,0}, {0,0,0,0,1,0}, {0,0,0,0,0,1}
    };
    for (int j = 0; j < 12; ++j)
        for (int q = 0; q < 6; ++q) net.E[j][q] = E_init[j][q];
    const int W_init[3][9] = {
        {1,1,1,0,0,1,1,1,1},
        {0,0,0,1,0,1,1,0,0},
        {0,0,0,0,1,0,0,1,1}
    };
    for (int c = 0; c < 3; ++c)
        for (int i = 0; i < 9; ++i) net.W[c][i] = W_init[c][i];
    return net;
}

static void apply_tamper_file(NetworkData& net, const std::string& path) {
    std::ifstream in(path);
    require(bool(in), "Could not open tamper spec file: " + path);
    std::string key;
    while (in >> key) {
        if (key == "N") {
            int i, j, val;
            require(bool(in >> i >> j >> val), "Malformed N override");
            require(i >= 0 && i < 9 && j >= 0 && j < 12, "N override index out of range");
            net.N[i][j] = val;
        } else if (key == "B") {
            int i, j, val;
            require(bool(in >> i >> j >> val), "Malformed B override");
            require(i >= 0 && i < 9 && j >= 0 && j < 12, "B override index out of range");
            net.B[i][j] = val;
        } else if (key == "E") {
            int j, q, val;
            require(bool(in >> j >> q >> val), "Malformed E override");
            require(j >= 0 && j < 12 && q >= 0 && q < 6, "E override index out of range");
            net.E[j][q] = val;
        } else if (key == "A6_SIGN") {
            require(bool(in >> net.a6_sign_override), "Malformed A6_SIGN override");
        } else if (key == "AMGM_DISC_SLACK") {
            require(bool(in >> net.amgm_disc_slack), "Malformed AMGM_DISC_SLACK override");
        } else if (key == "AMGM_SKIP_DONOR_SUB") {
            int flg = 0;
            require(bool(in >> flg), "Malformed AMGM_SKIP_DONOR_SUB override");
            net.amgm_skip_donor_sub = (flg != 0);
        } else {
            fail("Unknown tamper directive: " + key);
        }
    }
}

static void check_network_invariants(const NetworkData& net) {
    for (int i = 0; i < 9; ++i) {
        for (int q = 0; q < 6; ++q) {
            int s = 0;
            for (int j = 0; j < 12; ++j) s += net.N[i][j] * net.E[j][q];
            require(s == 0, "Stoichiometric kernel invariant N*E = 0 violated");
        }
    }
    for (int c = 0; c < 3; ++c) {
        for (int j = 0; j < 12; ++j) {
            int s = 0;
            for (int i = 0; i < 9; ++i) s += net.W[c][i] * net.N[i][j];
            require(s == 0, "Conservation law W*N = 0 violated");
        }
    }
    for (int j = 0; j < 12; ++j)
        for (int q = 0; q < 6; ++q)
            require(net.E[j][q] >= 0, "Extreme ray matrix E has negative entry");

    const int pSp[9] = {2, 1, 0, 4, 3, 7, 8, 5, 6};
    const int pRx[12] = {4, 5, 6, 7, 0, 1, 2, 3, 10, 11, 8, 9};
    const int pRay[6] = {1, 0, 4, 5, 2, 3};
    for (int i = 0; i < 9; ++i) {
        for (int j = 0; j < 12; ++j) {
            require(net.N[pSp[i]][pRx[j]] == net.N[i][j], "Involution symmetry of N violated");
            require(net.B[pSp[i]][pRx[j]] == net.B[i][j], "Involution symmetry of B violated");
        }
    }
    for (int j = 0; j < 12; ++j)
        for (int q = 0; q < 6; ++q)
            require(net.E[pRx[j]][pRay[q]] == net.E[j][q], "Involution symmetry of E violated");
}

static void gen_combinations(int n, int k, int start, std::vector<int>& cur,
                             std::vector<std::vector<int>>& out) {
    if (int(cur.size()) == k) { out.push_back(cur); return; }
    for (int i = start; i <= n - (k - int(cur.size())); ++i) {
        cur.push_back(i);
        gen_combinations(n, k, i + 1, cur, out);
        cur.pop_back();
    }
}

static std::array<HLPoly, 7> compute_charpoly_coeffs(const NetworkData& net) {
    std::array<HLPoly, 7> a;
    a[0][pack6({0,0,0,0,0,0})] = {{pack9({0,0,0,0,0,0,0,0,0}), 1}};
    std::vector<std::vector<int>> rx_rays(12);
    for (int j = 0; j < 12; ++j)
        for (int q = 0; q < 6; ++q)
            for (int c = 0; c < net.E[j][q]; ++c) rx_rays[j].push_back(q);

    for (int k = 1; k <= 6; ++k) {
        std::vector<std::vector<int>> sp_combs, rx_combs;
        std::vector<int> tmp;
        gen_combinations(9, k, 0, tmp, sp_combs);
        gen_combinations(12, k, 0, tmp, rx_combs);
        i128 sign = (k % 2 == 1) ? -1 : 1;
        std::unordered_map<u64, std::unordered_map<u64, i128>> acc;
        for (const auto& I : sp_combs) {
            std::array<int, 9> h_exp{};
            for (int idx : I) h_exp[idx] = 1;
            u64 hk = pack9(h_exp);
            for (const auto& R : rx_combs) {
                std::vector<std::vector<i128>> matN(k, std::vector<i128>(k));
                for (int r = 0; r < k; ++r)
                    for (int c = 0; c < k; ++c) matN[r][c] = net.N[I[r]][R[c]];
                i128 dN = bareiss_det(matN);
                if (dN == 0) continue;
                std::vector<std::vector<i128>> matB(k, std::vector<i128>(k));
                for (int r = 0; r < k; ++r)
                    for (int c = 0; c < k; ++c) matB[r][c] = net.B[I[r]][R[c]];
                i128 dB = bareiss_det(matB);
                if (dB == 0) continue;
                i128 coeff = checked_mul(sign, checked_mul(dN, dB));
                std::vector<std::array<int, 6>> l_vecs = {{0,0,0,0,0,0}};
                for (int j : R) {
                    std::vector<std::array<int, 6>> nxt;
                    nxt.reserve(l_vecs.size() * rx_rays[j].size());
                    for (const auto& lv : l_vecs) {
                        for (int q : rx_rays[j]) {
                            auto lv2 = lv;
                            lv2[q] += 1;
                            nxt.push_back(lv2);
                        }
                    }
                    l_vecs = std::move(nxt);
                }
                for (const auto& lv : l_vecs) {
                    u64 lk = pack6(lv);
                    auto& slot = acc[lk][hk];
                    slot = checked_add(slot, coeff);
                }
            }
        }
        for (auto& lkv : acc) {
            HPoly hp;
            for (const auto& hkv : lkv.second) if (hkv.second != 0) hp.push_back({hkv.first, hkv.second});
            if (!hp.empty()) {
                std::sort(hp.begin(), hp.end(), [](const Term& x, const Term& y) { return x.k < y.k; });
                a[k].emplace(lkv.first, std::move(hp));
            }
        }
    }
    if (net.a6_sign_override != 1) {
        for (auto& kv : a[6])
            for (auto& t : kv.second) t.v = checked_mul(t.v, net.a6_sign_override);
    }
    return a;
}

static bool has_boundary_strict_pos_term(const HPoly& P, const std::vector<int>& bdry_vars) {
    if (P.empty()) return false;
    for (const auto& t : P) {
        if (t.v <= 0) return false;
    }
    for (const auto& t : P) {
        auto h = unpack9(t.k);
        bool all_zero = true;
        for (int bv : bdry_vars) if (h[bv] != 0) { all_zero = false; break; }
        if (all_zero) return true;
    }
    return false;
}

static bool is_n4_slice(u64 lk) {
    auto lv = unpack6(lk);
    return lv[2] == 0 && lv[3] == 0 && lv[4] == 0 && lv[5] == 0;
}

struct ConeResult {
    std::string name;
    size_t a5_slices = 0;
    size_t a5_max_step = 0;
    bool a5_n4_strict_pos = false;
    size_t a6t_terms = 0;
    size_t a6t_neg = 0;
    size_t D_terms = 0;
    bool D_boundary_strict_pos = true;
    size_t total_h5_slices = 0;
    size_t checked_h5_slices = 0;
    u64 checked_h5_monomials = 0;
    size_t n4_h5_slices = 0;
    bool n4_h5_boundary_strict_pos = false;
    std::array<size_t, 5> step_hist{};
    size_t max_step = 0;
    size_t amgm_squares = 0;
    size_t amgm_fail_slices = 0;
    size_t amgm_touched_slices = 0;
    size_t amgm_n4_touched = 0;
    std::string amgm_digest;
    std::string spot_slices_digest;
    std::string n4_slices_digest;
    std::string touched_slices_digest;
};

struct AmgmSquareRecord {
    std::array<int, 6> L;
    std::array<int, 6> d;
    std::array<int, 9> h;
    i128 a;
    i128 b;
    i128 c;
};

static ConeResult verify_cone(
    const std::string& name,
    const std::array<HLPoly, 7>& a_raw,
    const std::vector<std::pair<int, int>>& subs,
    const std::vector<int>& core_vars,
    const std::vector<int>& bdry_vars,
    bool use_amgm,
    bool full_mode,
    int nthreads,
    const NetworkData& net
) {
    ConeResult res;
    res.name = name;
    std::array<HLPoly, 7> a;
    a[0] = a_raw[0];
    for (int k = 1; k <= 6; ++k) {
        HLPoly cur = a_raw[k];
        for (const auto& sp : subs) cur = subst_add(cur, sp.first, sp.second);
        a[k] = std::move(cur);
    }

    // Extract a6_tilde from reference slice (3,3,0,0,0,0) in cone coordinates
    // (the full 16-slice factorization a_6 = F(l) * a6_tilde is verified globally in main)
    u64 ref_l = pack6({3,3,0,0,0,0});
    require(a[6].count(ref_l) == 1, name + ": missing (3,3,0,0,0,0) slice in a6");
    HPoly a6_t = a[6].at(ref_l);
    res.a6t_terms = a6_t.size();
    for (const auto& t : a6_t) if (t.v < 0) ++res.a6t_neg;

    // Build D if core_vars non-empty
    u64 core_key = 0;
    for (int v : core_vars) core_key |= (u64(1) << (6 * v));
    HPoly D;
    if (!core_vars.empty()) {
        for (const auto& t : a6_t) {
            if (t.v < 0) {
                auto h = unpack9(t.k);
                for (int v : core_vars) {
                    require(h[v] >= 1, name + ": a6_t negative term not divisible by core");
                    h[v] -= 1;
                }
                D.push_back({pack9(h), -t.v});
            }
        }
        D = norm_h(std::move(D));
        res.D_terms = D.size();
        require(!D.empty(), name + ": D is empty");
        res.D_boundary_strict_pos = has_boundary_strict_pos_term(D, bdry_vars);
        require(res.D_boundary_strict_pos, name + ": D not strictly positive on cone boundary");
    } else {
        res.D_terms = 0;
        res.D_boundary_strict_pos = true;
    }

    std::array<int, 9> a6_maxe = max_exp9(a6_t);
    std::array<int, 9> D_maxe = max_exp9(D);
    u128 a6_maxabs = max_abs_h(a6_t);
    u128 D_maxabs = max_abs_h(D);

    // Certify a_5 > 0 on ALL l-slices of a_5 in this cone (Theorem 2)
    res.a5_slices = a[5].size();
    bool a5_n4_strict = false;
    for (const auto& kv : a[5]) {
        HPoly R = kv.second;
        size_t nneg = 0;
        for (const auto& t : R) if (t.v < 0) ++nneg;
        size_t step = 0;
        while (nneg > 0 && step < 3) {
            require(!core_vars.empty(), name + ": negative term in a5 without core_vars");
            ++step;
            HPoly Q;
            for (const auto& t : R) {
                if (t.v < 0) {
                    auto h = unpack9(t.k);
                    for (int v : core_vars) require(h[v] >= 1, name + ": a5 neg term not div by core");
                    Q.push_back({t.k - core_key, -t.v});
                }
            }
            R = h_add(h_mul(R, D), h_mul(Q, a6_t), -1);
            nneg = 0;
            for (const auto& t : R) if (t.v < 0) ++nneg;
        }
        require(nneg == 0, name + ": a5 Psatz failed on slice");
        res.a5_max_step = std::max(res.a5_max_step, step);
        if (is_n4_slice(kv.first) && has_boundary_strict_pos_term(R, bdry_vars)) {
            a5_n4_strict = true;
        }
    }
    require(a5_n4_strict, name + ": a5 not strictly positive on N4 cone boundary");
    res.a5_n4_strict_pos = true;

    // Build H2, H3, M4, H4, K4 in this cone's coordinates
    HLPoly H2 = hl_add(hl_mul(a[1], a[2]), a[3], -1);
    HLPoly H3 = hl_add(hl_mul(a[3], H2, nthreads), hl_mul(a[1], hl_add(hl_mul(a[1], a[4], nthreads), a[5], -1), nthreads), -1);
    HLPoly M4 = hl_add(hl_mul(a[1], hl_add(hl_mul(a[2], a[2], nthreads), a[4], -1), nthreads), hl_add(hl_mul(a[3], a[2], nthreads), a[5], -1), -1);
    HLPoly a1H2 = hl_mul(a[1], H2);
    HLPoly H4 = hl_add(hl_add(hl_mul(a[4], H3, nthreads), hl_mul(a[5], M4, nthreads), -1), hl_mul(a[6], a1H2, nthreads), 1);
    HLPoly K4 = hl_add(hl_add(hl_mul(a[3], H3, nthreads), hl_mul(a[5], a1H2, nthreads), -1), hl_mul(a[6], hl_mul(hl_mul(a[1], a[1]), a[1]), nthreads), 1);

    check_carry9(max_exp9_hl(a[5]), max_exp9_hl(H4));
    check_carry9(max_exp9_hl(a[6]), max_exp9_hl(K4));
    check_carry6(max_exp6_hl(a[5]), max_exp6_hl(H4));
    check_carry6(max_exp6_hl(a[6]), max_exp6_hl(K4));
    u128 ma5 = max_abs_hl(a[5]), mh4 = max_abs_hl(H4), ma6 = max_abs_hl(a[6]), mk4 = max_abs_hl(K4);
    u128 a5_total_terms = 0, a6_total_terms = 0;
    for (const auto& kv : a[5]) a5_total_terms += kv.second.size();
    for (const auto& kv : a[6]) a6_total_terms += kv.second.size();
    // Factor of 2 ensures |sum(a5*H4)| <= I128_LIMIT/2 and |sum(a6*K4)| <= I128_LIMIT/2,
    // so the combined accumulation in eval_slice_flat cannot exceed I128_LIMIT = 2^118.
    check_prod_bound(ma5, mh4, (a5_total_terms + 1) * 2);
    check_prod_bound(ma6, mk4, (a6_total_terms + 1) * 2);

    std::set<u64> lset;
    for (const auto& ka : a[5]) for (const auto& kh : H4) lset.insert(ka.first + kh.first);
    for (const auto& ka : a[6]) for (const auto& kk : K4) lset.insert(ka.first + kk.first);
    std::vector<u64> all_slices(lset.begin(), lset.end());
    res.total_h5_slices = all_slices.size();

    struct LEntry { u64 lk; std::array<int, 6> lv; const HPoly* p; };
    std::vector<LEntry> a5v, a6v;
    for (const auto& kv : a[5]) a5v.push_back({kv.first, unpack6(kv.first), &kv.second});
    for (const auto& kv : a[6]) a6v.push_back({kv.first, unpack6(kv.first), &kv.second});

    auto eval_slice_flat = [&](u64 L, FlatMap& mp) {
        auto Lv = unpack6(L);
        mp.clear();
        for (const auto& pa : a5v) {
            bool ok = true;
            for (int d = 0; d < 6; ++d) if (pa.lv[d] > Lv[d]) { ok = false; break; }
            if (!ok) continue;
            auto it = H4.find(L - pa.lk);
            if (it == H4.end()) continue;
            for (const auto& ta : *pa.p) {
                u64 hk = ta.k; i128 v = ta.v;
                for (const auto& tb : it->second) mp.add(hk + tb.k, v * tb.v);
            }
        }
        for (const auto& pa : a6v) {
            bool ok = true;
            for (int d = 0; d < 6; ++d) if (pa.lv[d] > Lv[d]) { ok = false; break; }
            if (!ok) continue;
            auto it = K4.find(L - pa.lk);
            if (it == K4.end()) continue;
            for (const auto& ta : *pa.p) {
                u64 hk = ta.k; i128 v = -ta.v;
                for (const auto& tb : it->second) mp.add(hk + tb.k, v * tb.v);
            }
        }
    };

    auto eval_slice_map = [&](u64 L) -> std::unordered_map<u64, i128> {
        auto Lv = unpack6(L);
        std::unordered_map<u64, i128> mp;
        for (const auto& pa : a5v) {
            bool ok = true;
            for (int d = 0; d < 6; ++d) if (pa.lv[d] > Lv[d]) { ok = false; break; }
            if (!ok) continue;
            auto it = H4.find(L - pa.lk);
            if (it == H4.end()) continue;
            for (const auto& ta : *pa.p)
                for (const auto& tb : it->second) {
                    auto& sl = mp[ta.k + tb.k];
                    sl = checked_add(sl, checked_mul(ta.v, tb.v));
                }
        }
        for (const auto& pa : a6v) {
            bool ok = true;
            for (int d = 0; d < 6; ++d) if (pa.lv[d] > Lv[d]) { ok = false; break; }
            if (!ok) continue;
            auto it = K4.find(L - pa.lk);
            if (it == K4.end()) continue;
            for (const auto& ta : *pa.p)
                for (const auto& tb : it->second) {
                    auto& sl = mp[ta.k + tb.k];
                    sl = checked_add(sl, -checked_mul(ta.v, tb.v));
                }
        }
        return mp;
    };

    // Cone 3 exact integer AM-GM slice shifts (zero double-counting!)
    std::unordered_map<u64, std::unordered_map<u64, i128>> amgm_adj;
    std::set<u64> touched_set;
    if (use_amgm) {
        const std::vector<std::array<int, 6>> base11 = {
            {3,4,5,0,3,0}, {3,3,5,0,4,0}, {4,3,4,0,4,0},
            {3,2,5,1,4,0}, {3,1,5,2,4,0}, {3,2,4,1,5,0}, {3,1,4,2,5,0},
            {2,2,5,1,4,1}, {2,1,5,2,4,1}, {2,1,4,2,5,1}, {1,1,5,2,4,2}
        };
        std::set<u64> fail_set;
        for (const auto& L : base11) {
            u64 lk = pack6(L);
            fail_set.insert(lk);
            fail_set.insert(sym6(lk));
        }
        res.amgm_fail_slices = fail_set.size();
        std::vector<AmgmSquareRecord> squares;
        for (u64 L : fail_set) {
            auto Lv = unpack6(L);
            std::array<int, 6> d = {1, -1, 0, 0, 0, 0};
            if (Lv == std::array<int, 6>{4, 3, 4, 0, 4, 0}) d = {0, 1, -1, 0, 0, 0};
            else if (Lv == std::array<int, 6>{3, 4, 4, 0, 4, 0}) d = {1, 0, 0, 0, -1, 0};
            std::array<int, 6> Lp{}, Lm{};
            for (int i = 0; i < 6; ++i) {
                Lp[i] = Lv[i] + d[i];
                Lm[i] = Lv[i] - d[i];
                require(Lp[i] >= 0 && Lm[i] >= 0, "AM-GM donor slice has negative exponent");
                require(Lp[i] + Lm[i] == 2 * Lv[i], "AM-GM midpoint identity violated");
            }
            u64 kp = pack6(Lp), km = pack6(Lm);
            require(fail_set.count(kp) == 0 && fail_set.count(km) == 0,
                    "AM-GM donor overlaps fail_set");
            auto mp = eval_slice_map(L);
            auto mpp = eval_slice_map(kp);
            auto mpm = eval_slice_map(km);
            std::vector<u64> hkeys;
            hkeys.reserve(mp.size());
            for (const auto& kv : mp) hkeys.push_back(kv.first);
            std::sort(hkeys.begin(), hkeys.end());
            for (u64 hk : hkeys) {
                i128 val = mp[hk];
                if (val >= 0) continue;
                auto h = unpack9(hk);
                if (h[6] >= 1 && h[8] >= 1) continue;
                i128 c = -val;
                require(c > 0 && c < AMGM_C_LIMIT, "AM-GM c coefficient out of safe range");
                i128 cp = mpp.count(hk) ? mpp[hk] : 0;
                i128 cm = mpm.count(hk) ? mpm[hk] : 0;
                require(cp > 0 && cm > 0, "AM-GM donor lacks positive coefficient");
                // Pure integer reserve formula (zero floats, bit-exact match with Python verifier!)
                u128 sp = isqrt_floor_u128(u128(cp));
                u128 sm = isqrt_floor_u128(u128(cm));
                require(sp > 0 && sm > 0, "AM-GM donor integer sqrt zero");
                u128 num_a = u128(c) * sp + 2 * sm - 1;
                i128 a_res = std::max<i128>(1, i128(num_a / (2 * sm)));
                i128 c_sq = checked_mul(c, c);
                i128 four_a = checked_mul(4, a_res);
                i128 b_res = (c_sq + four_a - 1) / four_a;
                if (net.amgm_disc_slack != 0 && b_res > net.amgm_disc_slack) b_res -= net.amgm_disc_slack;
                require(a_res > 0 && b_res > 0, "AM-GM reserve non-positive");
                require(checked_mul(checked_mul(4, a_res), b_res) >= c_sq,
                        "AM-GM discriminant inequality 4*a*b >= c^2 violated");
                amgm_adj[L][hk] = checked_add(amgm_adj[L][hk], c);
                if (!net.amgm_skip_donor_sub) {
                    amgm_adj[kp][hk] = checked_add(amgm_adj[kp][hk], -a_res);
                    amgm_adj[km][hk] = checked_add(amgm_adj[km][hk], -b_res);
                }
                touched_set.insert(L);
                touched_set.insert(kp);
                touched_set.insert(km);
                squares.push_back({Lv, d, h, a_res, b_res, c});
            }
        }
        // Conservation check: sum of all adjustments across slices equals the exact AM-GM trinomials
        res.amgm_squares = squares.size();
        res.amgm_touched_slices = touched_set.size();
        size_t n4_t = 0;
        for (u64 L : touched_set) if (is_n4_slice(L)) ++n4_t;
        res.amgm_n4_touched = n4_t;
        require(n4_t == 0, "AM-GM unexpectedly touched an N4 slice");
        // Verify zero double-counting: every touched slice is in amgm_adj and sum(a) + sum(b) == -sum(donor_deltas)
        i128 sum_c = 0, sum_ab = 0, net_pos_adj = 0, net_neg_adj = 0;
        for (const auto& sq : squares) {
            sum_c = checked_add(sum_c, sq.c);
            sum_ab = checked_add(sum_ab, checked_add(sq.a, sq.b));
        }
        for (const auto& lkv : amgm_adj) {
            for (const auto& hkv : lkv.second) {
                if (hkv.second > 0) net_pos_adj = checked_add(net_pos_adj, hkv.second);
                else if (hkv.second < 0) net_neg_adj = checked_add(net_neg_adj, -hkv.second);
            }
        }
        require(net_pos_adj == sum_c && net_neg_adj == sum_ab,
                "AM-GM zero-double-counting reserve conservation violated");

        // Canonical SHA-256 of all AM-GM trinomials
        Sha256 sh;
        for (const auto& sq : squares) {
            std::ostringstream oss;
            for (int i = 0; i < 6; ++i) oss << (i ? "," : "") << sq.L[i];
            oss << "|";
            for (int i = 0; i < 6; ++i) oss << (i ? "," : "") << sq.d[i];
            oss << "|";
            for (int i = 0; i < 9; ++i) oss << (i ? "," : "") << sq.h[i];
            oss << "|" << i128_to_str(sq.a) << "," << i128_to_str(sq.b) << "," << i128_to_str(sq.c) << "\n";
            sh.update_str(oss.str());
        }
        res.amgm_digest = sh.hex_digest();
    }

    // Build deterministic spot slices (20 evenly-spaced low-reversibility slices) + N4 slices
    std::vector<u64> n4_slices;
    for (u64 L : all_slices) if (is_n4_slice(L)) n4_slices.push_back(L);
    res.n4_h5_slices = n4_slices.size();
    std::vector<u64> low_rev;
    for (u64 L : all_slices) {
        auto lv = unpack6(L);
        int rsum = lv[2] + lv[3] + lv[4] + lv[5];
        if (rsum >= 1 && rsum <= 2) low_rev.push_back(L);
    }
    std::vector<u64> spot_slices;
    for (size_t k = 0; k < 20 && k < low_rev.size(); ++k) {
        size_t pos = (k * (low_rev.size() - 1)) / 19;
        spot_slices.push_back(low_rev[pos]);
    }
    std::set<u64> n4_set(n4_slices.begin(), n4_slices.end());
    std::set<u64> spot_set(spot_slices.begin(), spot_slices.end());

    // Select target slices according to mode
    std::vector<u64> targets;
    if (full_mode) {
        targets = all_slices;
    } else {
        std::set<u64> fast_set;
        for (u64 L : n4_slices) fast_set.insert(L);
        for (u64 L : spot_slices) fast_set.insert(L);
        for (u64 L : touched_set) fast_set.insert(L);
        targets.assign(fast_set.begin(), fast_set.end());
    }
    res.checked_h5_slices = targets.size();

    // Parallel slice certification
    std::atomic<size_t> next_idx{0};
    std::atomic<size_t> fail_cnt{0};
    std::atomic<u64> checked_h5_monomials_a{0};
    std::atomic<size_t> step_hist_a[5];
    for (int i = 0; i < 5; ++i) step_hist_a[i] = 0;
    std::atomic<bool> any_n4_strict{false};
    std::mutex hash_mtx;
    std::map<u64, std::string> n4_hashes, spot_hashes, touched_hashes;
    std::string first_fail_msg;

    int nt = std::max(1, nthreads);
    auto worker = [&]() {
        FlatMap mp(1u << 21);
        while (true) {
            size_t idx = next_idx.fetch_add(1);
            if (idx >= targets.size()) break;
            u64 L = targets[idx];
            eval_slice_flat(L, mp);
            u64 raw_nz = 0;
            for (u32 si : mp.used) {
                i128 val = mp.tab[si].v;
                if (val > I128_LIMIT || val < -I128_LIMIT) fail("i128 overflow guard triggered in raw H5 slice");
                if (val != 0) ++raw_nz;
            }
            checked_h5_monomials_a.fetch_add(raw_nz);
            auto adj_it = amgm_adj.find(L);
            if (adj_it != amgm_adj.end()) {
                for (const auto& dkv : adj_it->second) mp.add_checked(dkv.first, dkv.second);
            }
            HPoly R;
            R.reserve(mp.used.size());
            size_t nneg = 0;
            for (u32 si : mp.used) {
                i128 val = mp.tab[si].v;
                if (val > I128_LIMIT || val < -I128_LIMIT) fail("i128 overflow guard triggered in H5 slice");
                if (val != 0) {
                    if (val < 0) ++nneg;
                    R.push_back({mp.tab[si].k, val});
                }
            }

            // Record canonical hash of shifted slice before Psatz for cross-checking with Python
            bool need_n4 = n4_set.count(L) != 0;
            bool need_spot = spot_set.count(L) != 0;
            bool need_touched = touched_set.count(L) != 0;
            if (need_n4 || need_spot || need_touched) {
                std::string hd = hash_hpoly(R);
                std::lock_guard<std::mutex> lk(hash_mtx);
                if (need_n4) n4_hashes[L] = hd;
                if (need_spot) spot_hashes[L] = hd;
                if (need_touched) touched_hashes[L] = hd;
            }

            size_t step = 0;
            bool ok_slice = (nneg == 0);
            while (!ok_slice && step < 4) {
                if (core_vars.empty()) break;
                ++step;
                HPoly Q;
                Q.reserve(nneg);
                bool all_div = true;
                for (const auto& t : R) {
                    if (t.v < 0) {
                        auto h = unpack9(t.k);
                        for (int v : core_vars) {
                            if (h[v] < 1) { all_div = false; break; }
                        }
                        if (!all_div) break;
                        Q.push_back({t.k - core_key, -t.v});
                    }
                }
                if (!all_div) break;
                check_carry9(max_exp9(R), D_maxe);
                check_carry9(max_exp9(Q), a6_maxe);
                check_prod_bound(max_abs_h(R), D_maxabs, (u128(D.size()) + 1) * 2);
                check_prod_bound(max_abs_h(Q), a6_maxabs, (u128(a6_t.size()) + 1) * 2);
                mp.clear();
                for (const auto& r : R) {
                    u64 rk = r.k; i128 rv = r.v;
                    for (const auto& d : D) mp.add(rk + d.k, rv * d.v);
                }
                for (const auto& q : Q) {
                    u64 qk = q.k; i128 qv = -q.v;
                    for (const auto& a6 : a6_t) mp.add(qk + a6.k, qv * a6.v);
                }
                R.clear();
                R.reserve(mp.used.size());
                nneg = 0;
                for (u32 si : mp.used) {
                    i128 val = mp.tab[si].v;
                    if (val > I128_LIMIT || val < -I128_LIMIT) fail("i128 overflow guard triggered in Psatz");
                    if (val != 0) {
                        if (val < 0) ++nneg;
                        R.push_back({mp.tab[si].k, val});
                    }
                }
                if (nneg == 0) ok_slice = true;
            }
            if (!ok_slice) {
                if (fail_cnt.fetch_add(1) == 0) {
                    auto Lv = unpack6(L);
                    std::ostringstream oss;
                    oss << name << ": slice (" << Lv[0] << "," << Lv[1] << "," << Lv[2] << ","
                        << Lv[3] << "," << Lv[4] << "," << Lv[5] << ") failed Psatz at step=" << step
                        << " nneg=" << nneg;
                    std::lock_guard<std::mutex> lk(hash_mtx);
                    first_fail_msg = oss.str();
                }
            } else {
                step_hist_a[step].fetch_add(1);
                if (need_n4 && has_boundary_strict_pos_term(R, bdry_vars)) {
                    any_n4_strict.store(true);
                }
            }
        }
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < nt; ++t) ths.emplace_back(worker);
    for (auto& th : ths) th.join();

    require(fail_cnt.load() == 0, first_fail_msg.empty() ? (name + ": slice certification failed") : first_fail_msg);
    require(any_n4_strict.load(), name + ": no N4 slice strictly positive on cone boundary");
    res.n4_h5_boundary_strict_pos = true;
    res.checked_h5_monomials = checked_h5_monomials_a.load();
    for (int s = 0; s < 5; ++s) {
        res.step_hist[s] = step_hist_a[s].load();
        if (res.step_hist[s] > 0) res.max_step = size_t(s);
    }

    auto fold_map_digest = [](const std::map<u64, std::string>& mp) -> std::string {
        Sha256 sh;
        for (const auto& kv : mp) {
            auto Lv = unpack6(kv.first);
            std::ostringstream oss;
            for (int i = 0; i < 6; ++i) oss << (i ? "," : "") << Lv[i];
            oss << "=" << kv.second << "\n";
            sh.update_str(oss.str());
        }
        return sh.hex_digest();
    };
    res.n4_slices_digest = fold_map_digest(n4_hashes);
    res.spot_slices_digest = fold_map_digest(spot_hashes);
    if (use_amgm) res.touched_slices_digest = fold_map_digest(touched_hashes);

    return res;
}

} // namespace

// Embedded canonical 25-monomial a6_tilde(h) table mirroring lean/MapkHopfCert/NetworkSpec.lean
// (def a6Tilde); live Lean source parsing is performed in verifiers/verify_mapk_python.py.
// Species order: (S0, S1, S2, K, F, KS0, KS1, FS2, FS1).
static HPoly build_canonical_lean_a6_tilde() {
    struct RawTerm { std::array<int, 9> e; i128 c; };
    const RawTerm terms[25] = {
        // 7 boundary-nonneg differences (14 monomials)
        {{0,1,1,0,0,1,1,1,1},  1}, // + s1*s2*ks0*ks1*fs1*fs2
        {{0,1,1,0,1,1,1,0,1}, -1}, // - s1*s2*ks0*ks1*fs1*f
        {{1,1,0,0,0,1,1,1,1},  1}, // + s0*s1*ks1*fs2*fs1*ks0
        {{1,1,0,1,0,0,1,1,1}, -1}, // - s0*s1*ks1*fs2*fs1*k
        {{1,1,1,0,0,0,1,1,1},  1}, // + s0*s1*s2*ks1*fs1*fs2
        {{1,1,1,0,1,0,1,0,1}, -1}, // - s0*s1*s2*ks1*fs1*f
        {{1,1,1,0,0,1,1,0,1},  1}, // + s0*s1*s2*ks1*fs1*ks0
        {{1,1,1,1,0,0,1,0,1}, -1}, // - s0*s1*s2*ks1*fs1*k
        {{0,1,1,1,0,0,1,1,1},  1}, // + s1*s2*k*ks1*fs1*fs2
        {{0,1,1,1,1,0,1,0,1}, -1}, // - s1*s2*k*ks1*fs1*f
        {{1,1,0,0,1,1,1,0,1},  1}, // + s0*s1*f*ks1*fs1*ks0
        {{1,1,0,1,1,0,1,0,1}, -1}, // - s0*s1*f*ks1*fs1*k
        {{1,0,1,0,0,1,1,1,1},  1}, // + s0*s2*ks1*fs1*ks0*fs2
        {{1,0,1,1,1,0,1,0,1}, -1}, // - s0*s2*ks1*fs1*k*f
        // 11 strictly positive monomials
        {{0,1,1,1,0,1,0,1,1},  2}, // + 2*s1*s2*k*ks0*fs2*fs1
        {{1,1,0,0,1,1,1,1,0},  2}, // + 2*s0*s1*f*ks0*ks1*fs2
        {{0,1,1,1,1,1,0,1,0},  1}, // + s1*s2*k*f*ks0*fs2
        {{1,1,0,1,1,1,0,1,0},  1}, // + s0*s1*k*f*ks0*fs2
        {{1,0,1,1,0,1,0,1,1},  1}, // + s0*s2*k*ks0*fs2*fs1
        {{1,0,1,0,1,1,1,1,0},  1}, // + s0*s2*f*ks0*ks1*fs2
        {{1,0,1,1,1,1,0,1,0},  1}, // + s0*s2*k*f*ks0*fs2
        {{1,1,1,0,0,1,0,1,1},  1}, // + s0*s1*s2*ks0*fs2*fs1
        {{1,1,1,0,0,1,1,1,0},  1}, // + s0*s1*s2*ks0*ks1*fs2
        {{1,1,1,1,0,1,0,1,0},  1}, // + s0*s1*s2*k*ks0*fs2
        {{1,1,1,0,1,1,0,1,0},  1}, // + s0*s1*s2*f*ks0*fs2
    };
    HPoly out;
    out.reserve(25);
    for (const auto& t : terms) out.push_back({pack9(t.e), t.c});
    return norm_h(std::move(out));
}

struct RawH5Stats {
    bool checked = false;
    size_t slices = 0;
    u64 monomials = 0;
    u64 neg_monomials = 0;
};

static RawH5Stats measure_raw_h5(
    const HLPoly& a5,
    const HLPoly& a6,
    const HLPoly& H4,
    const HLPoly& K4,
    bool full_mode,
    int nthreads
) {
    RawH5Stats st;
    check_carry9(max_exp9_hl(a5), max_exp9_hl(H4));
    check_carry9(max_exp9_hl(a6), max_exp9_hl(K4));
    check_carry6(max_exp6_hl(a5), max_exp6_hl(H4));
    check_carry6(max_exp6_hl(a6), max_exp6_hl(K4));
    u128 ma5 = max_abs_hl(a5), mh4 = max_abs_hl(H4), ma6 = max_abs_hl(a6), mk4 = max_abs_hl(K4);
    u128 a5_total_terms = 0, a6_total_terms = 0;
    for (const auto& kv : a5) a5_total_terms += kv.second.size();
    for (const auto& kv : a6) a6_total_terms += kv.second.size();
    check_prod_bound(ma5, mh4, (a5_total_terms + 1) * 2);
    check_prod_bound(ma6, mk4, (a6_total_terms + 1) * 2);

    std::set<u64> lset;
    for (const auto& ka : a5) for (const auto& kh : H4) lset.insert(ka.first + kh.first);
    for (const auto& ka : a6) for (const auto& kk : K4) lset.insert(ka.first + kk.first);
    std::vector<u64> all_slices(lset.begin(), lset.end());
    st.slices = all_slices.size();
    if (!full_mode) {
        st.checked = false;
        return st;
    }

    struct LEntry { u64 lk; std::array<int, 6> lv; const HPoly* p; };
    std::vector<LEntry> a5v, a6v;
    for (const auto& kv : a5) a5v.push_back({kv.first, unpack6(kv.first), &kv.second});
    for (const auto& kv : a6) a6v.push_back({kv.first, unpack6(kv.first), &kv.second});

    std::atomic<size_t> next_idx{0};
    std::atomic<u64> tot_monos{0};
    std::atomic<u64> tot_neg{0};
    std::atomic<size_t> nonempty_slices{0};
    int nt = std::max(1, nthreads);

    auto worker = [&]() {
        FlatMap mp(1u << 21);
        while (true) {
            size_t idx = next_idx.fetch_add(1);
            if (idx >= all_slices.size()) break;
            u64 L = all_slices[idx];
            auto Lv = unpack6(L);
            mp.clear();
            for (const auto& pa : a5v) {
                bool ok = true;
                for (int d = 0; d < 6; ++d) if (pa.lv[d] > Lv[d]) { ok = false; break; }
                if (!ok) continue;
                auto it = H4.find(L - pa.lk);
                if (it == H4.end()) continue;
                for (const auto& ta : *pa.p) {
                    u64 hk = ta.k; i128 v = ta.v;
                    for (const auto& tb : it->second) mp.add(hk + tb.k, v * tb.v);
                }
            }
            for (const auto& pa : a6v) {
                bool ok = true;
                for (int d = 0; d < 6; ++d) if (pa.lv[d] > Lv[d]) { ok = false; break; }
                if (!ok) continue;
                auto it = K4.find(L - pa.lk);
                if (it == K4.end()) continue;
                for (const auto& ta : *pa.p) {
                    u64 hk = ta.k; i128 v = -ta.v;
                    for (const auto& tb : it->second) mp.add(hk + tb.k, v * tb.v);
                }
            }
            u64 nz = 0, neg = 0;
            for (u32 si : mp.used) {
                i128 val = mp.tab[si].v;
                if (val > I128_LIMIT || val < -I128_LIMIT) fail("i128 overflow guard triggered in raw H5 slice");
                if (val != 0) {
                    ++nz;
                    if (val < 0) ++neg;
                }
            }
            if (nz > 0) nonempty_slices.fetch_add(1);
            tot_monos.fetch_add(nz);
            tot_neg.fetch_add(neg);
        }
    };

    std::vector<std::thread> pool;
    for (int t = 0; t < nt; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();

    require(nonempty_slices.load() == all_slices.size(), "Raw H5 slice count mismatch (unexpected empty slice)");
    st.checked = true;
    st.monomials = tot_monos.load();
    st.neg_monomials = tot_neg.load();
    return st;
}

int main(int argc, char** argv) {
    std::string mode = "fast";
    int nthreads = 4;
    std::string tamper_file;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--mode" && i + 1 < argc) {
            mode = argv[++i];
        } else if (arg == "--threads" && i + 1 < argc) {
            nthreads = std::atoi(argv[++i]);
            require(nthreads >= 1 && nthreads <= 64, "Invalid --threads");
        } else if (arg == "--tamper-spec" && i + 1 < argc) {
            tamper_file = argv[++i];
        } else {
            fail("Unknown argument: " + arg);
        }
    }
    require(mode == "fast" || mode == "full", "Mode must be 'fast' or 'full'");
    bool full_mode = (mode == "full");

    NetworkData net = build_default_network();
    if (!tamper_file.empty()) apply_tamper_file(net, tamper_file);

    // 1. Network invariants
    check_network_invariants(net);

    // 2. Compute exact a_1..a_6 via Cauchy-Binet Bareiss minors
    auto a = compute_charpoly_coeffs(net);

    // Verify exact sigma-invariance of a_1..a_6
    for (int k = 1; k <= 6; ++k) {
        for (const auto& kv : a[k]) {
            u64 ls = sym6(kv.first);
            auto it = a[k].find(ls);
            require(it != a[k].end(), "a_" + std::to_string(k) + " missing sigma-image slice");
            HPoly mapped;
            mapped.reserve(kv.second.size());
            for (const auto& t : kv.second) mapped.push_back({sym9(t.k), t.v});
            mapped = norm_h(std::move(mapped));
            require(mapped.size() == it->second.size(), "a_k sigma size mismatch");
            for (size_t j = 0; j < mapped.size(); ++j) {
                require(mapped[j].k == it->second[j].k && mapped[j].v == it->second[j].v,
                        "a_k sigma term mismatch");
            }
        }
    }

    // 3. Theorem 1: exact flux-concentration factorization of a_6
    // F(l) = l1*l2*(l1+l3)*(l2+l4)*(l2+l5)*(l1+l6)
    HLPoly flux_fac;
    for (int b3 = 0; b3 <= 1; ++b3)
        for (int b4 = 0; b4 <= 1; ++b4)
            for (int b5 = 0; b5 <= 1; ++b5)
                for (int b6 = 0; b6 <= 1; ++b6) {
                    std::array<int, 6> lv = {
                        1 + (1 - b3) + (1 - b6),
                        1 + (1 - b4) + (1 - b5),
                        b3, b4, b5, b6
                    };
                    flux_fac[pack6(lv)] = {{pack9({0,0,0,0,0,0,0,0,0}), 1}};
                }
    u64 ref_l = pack6({3,3,0,0,0,0});
    require(a[6].count(ref_l) == 1, "Missing (3,3,0,0,0,0) slice in a_6");
    HPoly a6_tilde = a[6].at(ref_l);
    HLPoly a6_tilde_hl;
    a6_tilde_hl[pack6({0,0,0,0,0,0})] = a6_tilde;
    HLPoly a6_rebuilt = hl_mul(flux_fac, a6_tilde_hl);
    require(a6_rebuilt.size() == a[6].size(), "Theorem 1: a_6 slice count mismatch");
    for (const auto& kv : a[6]) {
        auto it = a6_rebuilt.find(kv.first);
        require(it != a6_rebuilt.end() && it->second.size() == kv.second.size(),
                "Theorem 1: a_6 factorization mismatch");
        for (size_t i = 0; i < kv.second.size(); ++i) {
            require(it->second[i].k == kv.second[i].k && it->second[i].v == kv.second[i].v,
                    "Theorem 1: a_6 monomial mismatch");
        }
    }
    size_t a6t_pos = 0, a6t_neg = 0;
    for (const auto& t : a6_tilde) { if (t.v > 0) ++a6t_pos; else ++a6t_neg; }
    require(a6_tilde.size() == 25 && a6t_pos == 18 && a6t_neg == 7,
            "Theorem 1: unexpected a6_tilde term counts");
    HPoly lean_a6_tilde = build_canonical_lean_a6_tilde();
    require(a6_tilde.size() == lean_a6_tilde.size(),
            "Theorem 1: extracted a6_tilde size differs from Lean NetworkSpec.a6Tilde");
    for (size_t i = 0; i < lean_a6_tilde.size(); ++i) {
        require(a6_tilde[i].k == lean_a6_tilde[i].k && a6_tilde[i].v == lean_a6_tilde[i].v,
                "Theorem 1: extracted a6_tilde term mismatch against Lean NetworkSpec.a6Tilde");
    }

    // 4. Theorem 2: global positivity of a_1..a_4, H_2, H_3, H_4, K_4
    std::array<PolyStats, 7> a_st;
    for (int k = 1; k <= 6; ++k) a_st[k] = measure_hl(a[k]);
    for (int k = 1; k <= 4; ++k) {
        require(a_st[k].neg == 0 && a_st[k].n4_terms > 0, "Theorem 2: a_" + std::to_string(k) + " failed global positivity");
    }
    HLPoly H2 = hl_add(hl_mul(a[1], a[2]), a[3], -1);
    HLPoly H3 = hl_add(hl_mul(a[3], H2, nthreads), hl_mul(a[1], hl_add(hl_mul(a[1], a[4], nthreads), a[5], -1), nthreads), -1);
    HLPoly M4 = hl_add(hl_mul(a[1], hl_add(hl_mul(a[2], a[2], nthreads), a[4], -1), nthreads), hl_add(hl_mul(a[3], a[2], nthreads), a[5], -1), -1);
    HLPoly a1H2 = hl_mul(a[1], H2);
    HLPoly H4 = hl_add(hl_add(hl_mul(a[4], H3, nthreads), hl_mul(a[5], M4, nthreads), -1), hl_mul(a[6], a1H2, nthreads), 1);
    HLPoly K4 = hl_add(hl_add(hl_mul(a[3], H3, nthreads), hl_mul(a[5], a1H2, nthreads), -1), hl_mul(a[6], hl_mul(hl_mul(a[1], a[1]), a[1]), nthreads), 1);

    PolyStats st_H2 = measure_hl(H2);
    PolyStats st_H3 = measure_hl(H3);
    PolyStats st_H4 = measure_hl(H4);
    PolyStats st_K4 = measure_hl(K4);
    require(st_H2.neg == 0 && st_H2.n4_terms > 0, "Theorem 2: H2 failed global positivity");
    require(st_H3.neg == 0 && st_H3.n4_terms > 0, "Theorem 2: H3 failed global positivity");
    require(st_H4.neg == 0 && st_H4.n4_terms > 0, "Theorem 2: H4 failed global positivity");
    require(st_K4.neg == 0 && st_K4.n4_terms > 0, "Theorem 2: K4 failed global positivity");

    // 4b. Raw det(H_5) monomial expansion summary (full mode sweeps all 6,348 raw slices)
    RawH5Stats raw_h5 = measure_raw_h5(a[5], a[6], H4, K4, full_mode, nthreads);

    // 5. Theorem 3: 4-Cone Certification of a_5 > 0 and det(H_5) > 0
    std::vector<ConeResult> cones;
    cones.push_back(verify_cone("cone_1a", a, {{5, 3}, {7, 4}}, {}, {5, 7}, false, full_mode, nthreads, net));
    cones.push_back(verify_cone("cone_1b", a, {{3, 5}, {7, 4}, {2, 0}}, {}, {7, 2}, false, full_mode, nthreads, net));
    cones.push_back(verify_cone("cone_2",  a, {{3, 5}, {7, 4}, {0, 2}}, {3, 6}, {7}, false, full_mode, nthreads, net));
    cones.push_back(verify_cone("cone_3",  a, {{3, 5}, {4, 7}}, {6, 8}, {}, true, full_mode, nthreads, net));

    // Emit canonical deterministic JSON receipt to stdout (zero stderr, zero timestamps!)
    std::cout << "{\n";
    std::cout << "  \"verifier\": \"cpp17_exact_int128\",\n";
    std::cout << "  \"mode\": \"" << mode << "\",\n";
    std::cout << "  \"network\": \"mapk_4intm_12rx_reversible\",\n";
    std::cout << "  \"invariants\": {\n";
    std::cout << "    \"NE_zero\": true,\n";
    std::cout << "    \"WN_zero\": true,\n";
    std::cout << "    \"E_nonneg\": true,\n";
    std::cout << "    \"involution_equivariant\": true\n";
    std::cout << "  },\n";
    std::cout << "  \"theorem1_a6_factorization\": {\n";
    std::cout << "    \"exact_match\": true,\n";
    std::cout << "    \"flux_monomials\": " << flux_fac.size() << ",\n";
    std::cout << "    \"a6_total_terms\": " << a_st[6].terms << ",\n";
    std::cout << "    \"a6_tilde_terms\": " << a6_tilde.size() << ",\n";
    std::cout << "    \"a6_tilde_pos\": " << a6t_pos << ",\n";
    std::cout << "    \"a6_tilde_neg\": " << a6t_neg << ",\n";
    std::cout << "    \"a6_tilde_sha256\": \"" << hash_hpoly(a6_tilde) << "\",\n";
    std::cout << "    \"matches_lean_a6Tilde\": true\n";
    std::cout << "  },\n";
    std::cout << "  \"theorem2_global_positivity\": {\n";
    for (int k = 1; k <= 6; ++k) {
        std::cout << "    \"a" << k << "\": {\"slices\": " << a_st[k].slices
                  << ", \"terms\": " << a_st[k].terms << ", \"neg\": " << a_st[k].neg
                  << ", \"n4_slices\": " << a_st[k].n4_slices << "},\n";
    }
    std::cout << "    \"H2\": {\"slices\": " << st_H2.slices << ", \"terms\": " << st_H2.terms << ", \"neg\": " << st_H2.neg << ", \"n4_slices\": " << st_H2.n4_slices << ", \"n4_terms\": " << st_H2.n4_terms << "},\n";
    std::cout << "    \"H3\": {\"slices\": " << st_H3.slices << ", \"terms\": " << st_H3.terms << ", \"neg\": " << st_H3.neg << ", \"n4_slices\": " << st_H3.n4_slices << ", \"n4_terms\": " << st_H3.n4_terms << "},\n";
    std::cout << "    \"H4\": {\"slices\": " << st_H4.slices << ", \"terms\": " << st_H4.terms << ", \"neg\": " << st_H4.neg << ", \"n4_slices\": " << st_H4.n4_slices << ", \"n4_terms\": " << st_H4.n4_terms << "},\n";
    std::cout << "    \"K4\": {\"slices\": " << st_K4.slices << ", \"terms\": " << st_K4.terms << ", \"neg\": " << st_K4.neg << ", \"n4_slices\": " << st_K4.n4_slices << ", \"n4_terms\": " << st_K4.n4_terms << "}\n";
    std::cout << "  },\n";
    std::cout << "  \"raw_h5_summary\": {\n";
    std::cout << "    \"checked\": " << (raw_h5.checked ? "true" : "false") << ",\n";
    if (raw_h5.checked) {
        std::cout << "    \"raw_h5_slices\": " << raw_h5.slices << ",\n";
        std::cout << "    \"raw_h5_monomials\": " << raw_h5.monomials << ",\n";
        std::cout << "    \"raw_h5_neg_monomials\": " << raw_h5.neg_monomials << "\n";
    } else {
        std::cout << "    \"raw_h5_slices\": " << raw_h5.slices << "\n";
    }
    std::cout << "  },\n";
    std::cout << "  \"theorem3_cones\": [\n";
    for (size_t idx = 0; idx < cones.size(); ++idx) {
        const auto& c = cones[idx];
        std::cout << "    {\n";
        std::cout << "      \"name\": \"" << c.name << "\",\n";
        std::cout << "      \"a5_slices\": " << c.a5_slices << ",\n";
        std::cout << "      \"a5_max_step\": " << c.a5_max_step << ",\n";
        std::cout << "      \"a5_n4_strict_pos\": " << (c.a5_n4_strict_pos ? "true" : "false") << ",\n";
        std::cout << "      \"a6_tilde_terms\": " << c.a6t_terms << ",\n";
        std::cout << "      \"a6_tilde_neg\": " << c.a6t_neg << ",\n";
        std::cout << "      \"D_terms\": " << c.D_terms << ",\n";
        std::cout << "      \"D_boundary_strict_pos\": " << (c.D_boundary_strict_pos ? "true" : "false") << ",\n";
        std::cout << "      \"total_h5_slices\": " << c.total_h5_slices << ",\n";
        std::cout << "      \"checked_h5_slices\": " << c.checked_h5_slices << ",\n";
        std::cout << "      \"checked_h5_monomials\": " << c.checked_h5_monomials << ",\n";
        std::cout << "      \"n4_h5_slices\": " << c.n4_h5_slices << ",\n";
        std::cout << "      \"n4_h5_boundary_strict_pos\": " << (c.n4_h5_boundary_strict_pos ? "true" : "false") << ",\n";
        std::cout << "      \"max_step\": " << c.max_step << ",\n";
        std::cout << "      \"step_hist\": [" << c.step_hist[0] << ", " << c.step_hist[1] << ", "
                  << c.step_hist[2] << ", " << c.step_hist[3] << ", " << c.step_hist[4] << "],\n";
        std::cout << "      \"amgm_squares\": " << c.amgm_squares << ",\n";
        std::cout << "      \"amgm_fail_slices\": " << c.amgm_fail_slices << ",\n";
        std::cout << "      \"amgm_touched_slices\": " << c.amgm_touched_slices << ",\n";
        std::cout << "      \"amgm_n4_touched\": " << c.amgm_n4_touched << ",\n";
        std::cout << "      \"amgm_sha256\": \"" << c.amgm_digest << "\",\n";
        std::cout << "      \"n4_slices_sha256\": \"" << c.n4_slices_digest << "\",\n";
        std::cout << "      \"spot_slices_sha256\": \"" << c.spot_slices_digest << "\",\n";
        std::cout << "      \"touched_slices_sha256\": \"" << c.touched_slices_digest << "\"\n";
        std::cout << "    }" << (idx + 1 < cones.size() ? "," : "") << "\n";
    }
    std::cout << "  ],\n";
    std::cout << "  \"certified\": true\n";
    std::cout << "}\n";
    return 0;
}
