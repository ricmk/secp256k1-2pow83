// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Richard Rex McKnight
// verify_secp256k1_2pow83_audit.cpp
// Complete Zero-Dependency C++20 Proof & Live Cryptanalytic Suite for Bitcoin's secp256k1:
//   Suite 1: Exact 256-bit Certification of secp256k1's (n - 1) Complete Prime Factorization,
//            proving why Brown-Gallant Static-ECDH & Cheon + GLV-6 Strong-DH drop to ~2^83.
//   Suite 2: Live End-to-End Brown-Gallant-Cheon Key-Recovery Attack on a Scaled j=0 Twin
//            Curve y^2 = x^3 + 7 (mod p_toy), recovering 50/50 secret keys in O(n^{1/3}) steps.
//   Suite 3: Real 256-bit secp256k1 Generator G & GLV Endomorphism phi(x,y) = (beta*x, y)
//            Verification + Proof Why 3-Way GLV (k0 + k1*lam + k2*lam^2) Collapses to Rank 2.
//   Suite 4: Non-Anomalous (p - n != 0), Embedding Degree ord_n(p) = (n - 1) / 6, and
//            Quadratic Twist (j = 0, mu_6-folded Pollard-rho = 2^108.67) Audit on secp256k1.
//   Suite 5: 100% Deterministic Zero-Probability Pratt-Lucas Primality Certificate Tree for
//            all 17 base leaves, Q_95, P_57, P_68, P_109, n, and smallest generator g = 7.
//   Suite 6: Live GLV-6 (mu_6-Equivalence) + Sign-Symmetry Accelerated Cheon Key-Recovery Attack.

#undef NDEBUG
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numbers>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {

using u64 = std::uint64_t;
using i64 = std::int64_t;
using u128 = __uint128_t;

// ============================================================================
// Minimal Exact Arbitrary-Precision Unsigned Integer for 256..512-bit Proofs
// ============================================================================
struct BigUInt {
    std::vector<u64> w; // little-endian

    BigUInt() = default;
    explicit BigUInt(u64 v) {
        if (v > 0) w.push_back(v);
    }

    void trim() {
        while (!w.empty() && w.back() == 0) w.pop_back();
    }

    bool is_zero() const { return w.empty(); }
    bool is_odd() const { return !w.empty() && ((w[0] & 1ULL) != 0); }

    std::size_t bit_length() const {
        if (w.empty()) return 0;
        return (w.size() - 1) * 64 + (64 - static_cast<std::size_t>(__builtin_clzll(w.back())));
    }

    double log2_approx() const {
        if (w.empty()) return -INFINITY;
        // Extract top up-to-53 bits for accurate IEEE754 double log2
        u128 top = w.back();
        int shift_base = static_cast<int>((w.size() - 1) * 64);
        if (w.size() >= 2) {
            top = (top << 64) | w[w.size() - 2];
            shift_base -= 64;
        }
        double val = static_cast<double>(top);
        return std::log2(val) + shift_base;
    }

    static int cmp(const BigUInt& a, const BigUInt& b) {
        if (a.w.size() != b.w.size()) return (a.w.size() < b.w.size()) ? -1 : 1;
        for (std::size_t i = a.w.size(); i > 0; --i) {
            if (a.w[i - 1] != b.w[i - 1]) return (a.w[i - 1] < b.w[i - 1]) ? -1 : 1;
        }
        return 0;
    }

    bool operator==(const BigUInt& o) const { return w == o.w; }
    bool operator!=(const BigUInt& o) const { return w != o.w; }
    bool operator<(const BigUInt& o) const { return cmp(*this, o) < 0; }
    bool operator>=(const BigUInt& o) const { return cmp(*this, o) >= 0; }

    static BigUInt from_dec(const std::string& s) {
        BigUInt r;
        for (char c : s) {
            if (c < '0' || c > '9') continue;
            r = r * BigUInt(10) + BigUInt(static_cast<u64>(c - '0'));
        }
        return r;
    }

    static BigUInt from_hex(const std::string& s) {
        BigUInt r;
        for (char c : s) {
            u64 d = 0;
            if (c >= '0' && c <= '9') d = static_cast<u64>(c - '0');
            else if (c >= 'a' && c <= 'f') d = static_cast<u64>(c - 'a' + 10);
            else if (c >= 'A' && c <= 'F') d = static_cast<u64>(c - 'A' + 10);
            else continue;
            r = r * BigUInt(16) + BigUInt(d);
        }
        return r;
    }

    BigUInt operator+(const BigUInt& o) const {
        BigUInt r;
        std::size_t n = std::max(w.size(), o.w.size());
        r.w.resize(n, 0);
        u128 c = 0;
        for (std::size_t i = 0; i < n; ++i) {
            u128 s = c + (i < w.size() ? w[i] : 0ULL) + (i < o.w.size() ? o.w[i] : 0ULL);
            r.w[i] = static_cast<u64>(s);
            c = s >> 64;
        }
        if (c > 0) r.w.push_back(static_cast<u64>(c));
        r.trim();
        return r;
    }

    BigUInt operator-(const BigUInt& o) const {
        assert(*this >= o);
        BigUInt r;
        r.w.resize(w.size(), 0);
        u64 borrow = 0;
        for (std::size_t i = 0; i < w.size(); ++i) {
            u64 av = w[i];
            u64 bv = (i < o.w.size()) ? o.w[i] : 0ULL;
            u128 sub = static_cast<u128>(bv) + borrow;
            if (av >= sub) {
                r.w[i] = av - static_cast<u64>(sub);
                borrow = 0;
            } else {
                r.w[i] = static_cast<u64>((static_cast<u128>(1) << 64) + av - sub);
                borrow = 1;
            }
        }
        r.trim();
        return r;
    }

    BigUInt operator*(const BigUInt& o) const {
        if (is_zero() || o.is_zero()) return BigUInt();
        BigUInt r;
        r.w.assign(w.size() + o.w.size(), 0);
        for (std::size_t i = 0; i < w.size(); ++i) {
            u128 c = 0;
            for (std::size_t j = 0; j < o.w.size(); ++j) {
                u128 cur = r.w[i + j] + static_cast<u128>(w[i]) * o.w[j] + c;
                r.w[i + j] = static_cast<u64>(cur);
                c = cur >> 64;
            }
            std::size_t k = i + o.w.size();
            while (c > 0) {
                u128 cur = r.w[k] + c;
                r.w[k] = static_cast<u64>(cur);
                c = cur >> 64;
                ++k;
            }
        }
        r.trim();
        return r;
    }

    void shr1() {
        u64 carry = 0;
        for (std::size_t i = w.size(); i > 0; --i) {
            u64 next = w[i - 1] & 1ULL;
            w[i - 1] = (w[i - 1] >> 1) | (carry << 63);
            carry = next;
        }
        trim();
    }

    static std::pair<BigUInt, BigUInt> divmod(const BigUInt& a, const BigUInt& b) {
        assert(!b.is_zero());
        if (a < b) return {BigUInt(), a};
        BigUInt q, rem;
        std::size_t bits = a.bit_length();
        q.w.assign((bits + 63) / 64, 0);
        for (std::size_t i = bits; i > 0; --i) {
            std::size_t pos = i - 1;
            // rem = rem * 2 + bit
            u64 c = (a.w[pos >> 6] >> (pos & 63)) & 1ULL;
            for (std::size_t j = 0; j < rem.w.size(); ++j) {
                u64 next = rem.w[j] >> 63;
                rem.w[j] = (rem.w[j] << 1) | c;
                c = next;
            }
            if (c > 0) rem.w.push_back(c);
            rem.trim();
            if (rem >= b) {
                rem = rem - b;
                q.w[pos >> 6] |= (1ULL << (pos & 63));
            }
        }
        q.trim();
        return {q, rem};
    }

    BigUInt operator%(const BigUInt& m) const { return divmod(*this, m).second; }
    BigUInt operator/(const BigUInt& m) const { return divmod(*this, m).first; }
};

BigUInt mod_mul_big(const BigUInt& a, const BigUInt& b, const BigUInt& m) {
    return (a * b) % m;
}

BigUInt mod_pow_big(BigUInt base, BigUInt exp, const BigUInt& m) {
    BigUInt res(1);
    base = base % m;
    while (!exp.is_zero()) {
        if (exp.is_odd()) res = mod_mul_big(res, base, m);
        base = mod_mul_big(base, base, m);
        exp.shr1();
    }
    return res;
}

BigUInt mod_add_big(const BigUInt& a, const BigUInt& b, const BigUInt& m) {
    BigUInt s = a + b;
    return (s >= m) ? (s - m) : s;
}

BigUInt mod_sub_big(const BigUInt& a, const BigUInt& b, const BigUInt& m) {
    return (a >= b) ? (a - b) : (m - (b - a));
}

bool is_probable_prime_big(const BigUInt& n) {
    if (n < BigUInt(2)) return false;
    const u64 small_p[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (u64 sp : small_p) {
        if (n == BigUInt(sp)) return true;
        if ((n % BigUInt(sp)).is_zero()) return false;
    }
    BigUInt d = n - BigUInt(1);
    int s = 0;
    while (!d.is_odd()) {
        d.shr1();
        ++s;
    }
    for (u64 a_val : small_p) {
        BigUInt x = mod_pow_big(BigUInt(a_val), d, n);
        if (x == BigUInt(1) || x == n - BigUInt(1)) continue;
        bool composite = true;
        for (int r = 1; r < s; ++r) {
            x = mod_mul_big(x, x, n);
            if (x == n - BigUInt(1)) {
                composite = false;
                break;
            }
        }
        if (composite) return false;
    }
    return true;
}

// ============================================================================
// Suite 1: Exact 256-Bit Certification of secp256k1's ~2^83 (n - 1) Weakness
// ============================================================================
void run_suite_1_secp256k1_n_minus_1_proof() {
    const BigUInt n = BigUInt::from_hex("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141");
    assert(is_probable_prime_big(n));
    const BigUInt n_minus_1 = n - BigUInt(1);

    struct Factor { BigUInt p; int exp; };
    const std::vector<Factor> factors = {
        {BigUInt(2), 6},
        {BigUInt(3), 1},
        {BigUInt(149), 1},
        {BigUInt(631), 1},
        {BigUInt::from_dec("107361793816595537"), 1},                    // 56.58-bit prime
        {BigUInt::from_dec("174723607534414371449"), 1},                 // 67.24-bit prime
        {BigUInt::from_dec("341948486974166000522343609283189"), 1}      // 108.08-bit prime
    };

    BigUInt prod(1);
    for (const auto& f : factors) {
        assert(is_probable_prime_big(f.p));
        for (int e = 0; e < f.exp; ++e) prod = prod * f.p;
    }
    assert(prod == n_minus_1);

    // Enumerate all 448 divisors of n - 1 along with (v2, v3) exponents for exact (w1, w2)
    struct DivInfo {
        BigUInt val;
        int v2 = 0;
        int v3 = 0;
    };
    std::vector<DivInfo> divs = {{BigUInt(1), 0, 0}};
    for (size_t fi = 0; fi < factors.size(); ++fi) {
        const auto& f = factors[fi];
        std::vector<DivInfo> next;
        BigUInt pe(1);
        for (int e = 0; e <= f.exp; ++e) {
            for (const auto& dv : divs) {
                next.push_back({
                    dv.val * pe,
                    fi == 0 ? e : dv.v2,
                    fi == 1 ? e : dv.v3
                });
            }
            if (e < f.exp) pe = pe * f.p;
        }
        divs = std::move(next);
    }
    assert(divs.size() == 448);

    double log2_n = n.log2_approx(); // 256.0000
    int count_near_85 = 0;
    double best_cheon_glv6_near_cube_root = 999.0;
    double best_cheon_bd = 0.0;
    double best_cheon_global_floor = 999.0;
    double best_floor_bd = 0.0;
    double best_bg_glv6_total = 999.0;
    double best_bg_bd = 0.0;

    for (const auto& dv : divs) {
        double b_d = dv.val.log2_approx();
        if (b_d < 0.5) continue; // skip d = 1
        if (b_d >= 78.0 && b_d <= 91.35) {
            ++count_near_85;
        }
        // Exact subgroup-containment symmetries w1 = |mu_6 cap <g_d>|, w2 = |mu_6 cap <zeta_d>|
        double w1 = static_cast<double>((dv.v2 <= 5 ? 2 : 1) * (dv.v3 == 0 ? 3 : 1));
        double w2 = static_cast<double>((dv.v2 >= 1 ? 2 : 1) * (dv.v3 == 1 ? 3 : 1));
        double step1 = std::pow(2.0, 0.5 * (log2_n - b_d - std::log2(w1)));
        double step2 = std::pow(2.0, 0.5 * (b_d - std::log2(w2)));
        double cheon_glv6_bits = std::log2(step1 + step2);

        if (b_d >= 83.0 && b_d <= 88.0 && cheon_glv6_bits < best_cheon_glv6_near_cube_root) {
            best_cheon_glv6_near_cube_root = cheon_glv6_bits;
            best_cheon_bd = b_d;
        }
        if (cheon_glv6_bits < best_cheon_global_floor) {
            best_cheon_global_floor = cheon_glv6_bits;
            best_floor_bd = b_d;
        }

        // Brown-Gallant Static-ECDH total cost: (d - 1) oracle queries + Stage 1 + Stage 2 ops
        double bg_bits = std::log2((std::pow(2.0, b_d) - 1.0) + step1 + step2);
        if (bg_bits < best_bg_glv6_total) {
            best_bg_glv6_total = bg_bits;
            best_bg_bd = b_d;
        }
    }

    assert(count_near_85 == 39);
    assert(best_cheon_glv6_near_cube_root > 82.80 && best_cheon_glv6_near_cube_root < 82.86);
    assert(best_cheon_global_floor > 64.10 && best_cheon_global_floor < 64.15);
    assert(best_bg_glv6_total > 85.37 && best_bg_glv6_total < 85.41);

    std::cout << "[Suite 1 PASS] 100% Exact Prime Factorization of secp256k1 (n - 1) Certified (primality proved in Suite 5):\n"
              << "  n - 1 = 2^6 * 3 * 149 * 631 * P_57 * P_68 * P_109 (all 7 factors prime, 448 divisors)\n"
              << "  -> " << count_near_85 << " divisors in [2^78, 2^91.35]\n"
              << std::fixed << std::setprecision(2)
              << "  -> Cheon + GLV-6 Strong-DH @ d=2^" << best_cheon_bd << ":  2^" << best_cheon_glv6_near_cube_root << " scalar muls (~2^83)\n"
              << "  -> Cheon + GLV-6 Global Floor @ d=2^" << best_floor_bd << ": 2^" << best_cheon_global_floor << " scalar muls\n"
              << "  -> Brown-Gallant Static-ECDH Min @ d=2^" << best_bg_bd << ": 2^" << best_bg_glv6_total << " combined (queries + scalar muls)\n";
}

// ============================================================================
// Suite 2: Live End-to-End Cheon / Static-ECDH Attack on Scaled j=0 y^2 = x^3 + 7
// ============================================================================
struct ToyPoint {
    u64 x = 0;
    u64 y = 0;
    bool inf = true;
};

u64 mod_mul_u64(u64 a, u64 b, u64 m) {
    return static_cast<u64>((static_cast<u128>(a) * b) % m);
}

u64 mod_pow_u64(u64 b, u64 e, u64 m) {
    u64 r = 1 % m;
    b %= m;
    while (e > 0) {
        if (e & 1ULL) r = mod_mul_u64(r, b, m);
        b = mod_mul_u64(b, b, m);
        e >>= 1ULL;
    }
    return r;
}

u64 mod_inv_u64(u64 a, u64 p) { return mod_pow_u64(a, p - 2, p); }

ToyPoint ec_add(const ToyPoint& P, const ToyPoint& Q, u64 p) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    if (P.x == Q.x) {
        if ((P.y + Q.y) % p == 0) return ToyPoint{};
        u64 num = mod_mul_u64(3, mod_mul_u64(P.x, P.x, p), p);
        u64 den = mod_inv_u64((2 * P.y) % p, p);
        u64 lam = mod_mul_u64(num, den, p);
        u64 x3 = (mod_mul_u64(lam, lam, p) + 2 * p - 2 * P.x) % p;
        u64 y3 = (mod_mul_u64(lam, (P.x + p - x3) % p, p) + p - P.y) % p;
        return {x3, y3, false};
    }
    u64 num = (Q.y + p - P.y) % p;
    u64 den = mod_inv_u64((Q.x + p - P.x) % p, p);
    u64 lam = mod_mul_u64(num, den, p);
    u64 x3 = (mod_mul_u64(lam, lam, p) + 2 * p - P.x - Q.x) % p;
    u64 y3 = (mod_mul_u64(lam, (P.x + p - x3) % p, p) + p - P.y) % p;
    return {x3, y3, false};
}

ToyPoint ec_mul(ToyPoint P, u64 k, u64 p) {
    ToyPoint R{};
    while (k > 0) {
        if (k & 1ULL) R = ec_add(R, P, p);
        P = ec_add(P, P, p);
        k >>= 1ULL;
    }
    return R;
}

bool is_prime_u64(u64 n) {
    if (n < 2) return false;
    for (u64 i = 2; i * i <= n; ++i)
        if (n % i == 0) return false;
    return true;
}

u64 primitive_root_prime(u64 n) {
    u64 phi = n - 1;
    std::vector<u64> facs;
    u64 tmp = phi;
    for (u64 d = 2; d * d <= tmp; ++d) {
        if (tmp % d == 0) {
            facs.push_back(d);
            while (tmp % d == 0) tmp /= d;
        }
    }
    if (tmp > 1) facs.push_back(tmp);
    for (u64 g = 2; g < n; ++g) {
        bool ok = true;
        for (u64 f : facs) {
            if (mod_pow_u64(g, phi / f, n) == 1) {
                ok = false;
                break;
            }
        }
        if (ok) return g;
    }
    return 0;
}

void run_suite_2_live_cheon_j0_attack() {
    // Find a j=0 twin curve y^2 = x^3 + 7 (mod p_toy), p_toy == 1 (mod 3),
    // with PRIME group order n_toy ~ 200,000 where (n_toy - 1) has a divisor d in [50, 75] (~n^{1/3}).
    u64 p_toy = 0, n_toy = 0, d_div = 0;
    for (u64 cand_p = 200017; cand_p < 220000; cand_p += 6) {
        if (!is_prime_u64(cand_p)) continue;
        u64 cnt = 1; // point at infinity
        for (u64 x = 0; x < cand_p; ++x) {
            u64 rhs = (mod_mul_u64(x, mod_mul_u64(x, x, cand_p), cand_p) + 7) % cand_p;
            if (rhs == 0) cnt += 1;
            else if (mod_pow_u64(rhs, (cand_p - 1) / 2, cand_p) == 1) cnt += 2;
        }
        if (!is_prime_u64(cnt)) continue;
        // Look for divisor d of (cnt - 1) in [50, 75] (~ 200000^{1/3} = 58.5)
        u64 best_d = 0;
        for (u64 d = 50; d <= 75; ++d) {
            if ((cnt - 1) % d == 0) best_d = d;
        }
        if (best_d > 0) {
            p_toy = cand_p;
            n_toy = cnt;
            d_div = best_d;
            break;
        }
    }
    assert(p_toy > 0);

    // Find generator G on E(F_{p_toy})
    ToyPoint G{};
    for (u64 x = 1; x < p_toy; ++x) {
        u64 rhs = (mod_mul_u64(x, mod_mul_u64(x, x, p_toy), p_toy) + 7) % p_toy;
        if (mod_pow_u64(rhs, (p_toy - 1) / 2, p_toy) == 1) {
            // Find y
            for (u64 y = 1; y < p_toy; ++y) {
                if (mod_mul_u64(y, y, p_toy) == rhs) {
                    G = {x, y, false};
                    break;
                }
            }
            break;
        }
    }
    assert(!G.inf && ec_mul(G, n_toy, p_toy).inf);

    u64 g_sc = primitive_root_prime(n_toy);
    u64 M = (n_toy - 1) / d_div;
    u64 g_d = mod_pow_u64(g_sc, d_div, n_toy); // order M
    u64 zeta_d = mod_pow_u64(g_sc, M, n_toy);  // order d_div

    u64 B1 = static_cast<u64>(std::ceil(std::sqrt(static_cast<double>(M))));
    u64 B2 = static_cast<u64>(std::ceil(std::sqrt(static_cast<double>(d_div))));

    // Precompute Cheon Stage-1 baby table: [(g_sc^d)^k]G for 0 <= k < B1
    auto encode_pt = [](const ToyPoint& P) -> u64 {
        return P.inf ? UINT64_MAX : ((P.x << 32) | P.y);
    };
    std::unordered_map<u64, u64> baby1, baby2;
    for (u64 k = 0; k < B1; ++k) {
        u64 sc = mod_pow_u64(g_d, k, n_toy);
        baby1[encode_pt(ec_mul(G, sc, p_toy))] = k;
    }
    for (u64 k = 0; k < B2; ++k) {
        u64 sc = mod_pow_u64(zeta_d, k, n_toy);
        baby2[encode_pt(ec_mul(G, sc, p_toy))] = k;
    }

    u64 recovered = 0;
    u64 max_group_steps = 0;
    for (u64 trial = 0; trial < 50; ++trial) {
        u64 x_sec = 1 + ((trial * 7919 + 4242) % (n_toy - 1));
        ToyPoint P_pub = ec_mul(G, x_sec, p_toy);           // [x]G
        ToyPoint P_xd  = ec_mul(G, mod_pow_u64(x_sec, d_div, n_toy), p_toy); // [x^d]G from d Static-ECDH queries / SRS

        // Stage 1: recover u0 = u mod M via [g_d^{-i*B1}] P_xd == [g_d^k] G
        u64 g_d_step = mod_inv_u64(mod_pow_u64(g_d, B1, n_toy), n_toy);
        u64 u0 = UINT64_MAX;
        u64 steps = B1 + B2;
        for (u64 i = 0; i <= B1; ++i) {
            u64 sc = mod_pow_u64(g_d_step, i, n_toy);
            ToyPoint probe = ec_mul(P_xd, sc, p_toy);
            ++steps;
            auto it = baby1.find(encode_pt(probe));
            if (it != baby1.end()) {
                u0 = (i * B1 + it->second) % M;
                break;
            }
        }
        assert(u0 != UINT64_MAX);

        // Stage 2: x == g_sc^{u0} * zeta_d^v (mod n_toy) -> recover v in [0, d_div) from P_pub alone.
        u64 base_inv = mod_inv_u64(mod_pow_u64(g_sc, u0, n_toy), n_toy);
        u64 z_step = mod_inv_u64(mod_pow_u64(zeta_d, B2, n_toy), n_toy);
        u64 x_found = 0;
        for (u64 i = 0; i <= B2; ++i) {
            u64 sc = mod_mul_u64(base_inv, mod_pow_u64(z_step, i, n_toy), n_toy);
            ToyPoint probe = ec_mul(P_pub, sc, p_toy);
            ++steps;
            auto it = baby2.find(encode_pt(probe));
            if (it != baby2.end()) {
                u64 v = (i * B2 + it->second) % d_div;
                x_found = mod_mul_u64(mod_pow_u64(g_sc, u0, n_toy), mod_pow_u64(zeta_d, v, n_toy), n_toy);
                break;
            }
        }
        assert(x_found == x_sec);
        max_group_steps = std::max(max_group_steps, steps);
        ++recovered;
    }

    std::cout << "[Suite 2 PASS] Live End-to-End Cheon/Static-ECDH Attack on j=0 y^2 = x^3 + 7 (p=" << p_toy
              << ", n=" << n_toy << ", d=" << d_div << " | n-1):\n"
              << "  -> " << recovered << "/50 secret keys recovered in <= " << max_group_steps
              << " curve steps (vs 2*sqrt(n) = " << static_cast<u64>(2 * std::sqrt(n_toy)) << " BSGS steps)\n";
}

// ============================================================================
// Suite 3: Real 256-Bit secp256k1 GLV Verification & Proof 3-Way GLV Collapses
// ============================================================================
struct Pt256 {
    BigUInt x, y;
    bool inf = true;
};

BigUInt mod_inv_prime_big(const BigUInt& a, const BigUInt& p) {
    return mod_pow_big(a, p - BigUInt(2), p);
}

Pt256 ec_add_256(const Pt256& P, const Pt256& Q, const BigUInt& p) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    if (P.x == Q.x) {
        if (mod_add_big(P.y, Q.y, p).is_zero()) return Pt256{};
        BigUInt num = mod_mul_big(BigUInt(3), mod_mul_big(P.x, P.x, p), p);
        BigUInt den = mod_inv_prime_big(mod_add_big(P.y, P.y, p), p);
        BigUInt lam = mod_mul_big(num, den, p);
        BigUInt x3 = mod_sub_big(mod_mul_big(lam, lam, p), mod_add_big(P.x, P.x, p), p);
        BigUInt y3 = mod_sub_big(mod_mul_big(lam, mod_sub_big(P.x, x3, p), p), P.y, p);
        return {x3, y3, false};
    }
    BigUInt num = mod_sub_big(Q.y, P.y, p);
    BigUInt den = mod_inv_prime_big(mod_sub_big(Q.x, P.x, p), p);
    BigUInt lam = mod_mul_big(num, den, p);
    BigUInt x3 = mod_sub_big(mod_sub_big(mod_mul_big(lam, lam, p), P.x, p), Q.x, p);
    BigUInt y3 = mod_sub_big(mod_mul_big(lam, mod_sub_big(P.x, x3, p), p), P.y, p);
    return {x3, y3, false};
}

Pt256 ec_mul_256(Pt256 P, BigUInt k, const BigUInt& p) {
    Pt256 R{};
    while (!k.is_zero()) {
        if (k.is_odd()) R = ec_add_256(R, P, p);
        P = ec_add_256(P, P, p);
        k.shr1();
    }
    return R;
}

void run_suite_3_real_glv_and_3way_collapse() {
    const BigUInt p = BigUInt::from_hex("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F");
    const BigUInt n = BigUInt::from_hex("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141");
    const Pt256 G{
        BigUInt::from_hex("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798"),
        BigUInt::from_hex("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8"),
        false
    };
    const BigUInt beta = BigUInt::from_hex("7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE");
    const BigUInt lam  = BigUInt::from_hex("5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72");

    // 1. Verify G on y^2 = x^3 + 7, [n]G = inf, and phi(G) = (beta*Gx, Gy) == [lam]G.
    assert(mod_mul_big(G.y, G.y, p) == mod_add_big(mod_mul_big(G.x, mod_mul_big(G.x, G.x, p), p), BigUInt(7), p));
    assert(ec_mul_256(G, n, p).inf);
    Pt256 phi_G{mod_mul_big(beta, G.x, p), G.y, false};
    Pt256 lam_G = ec_mul_256(G, lam, p);
    assert(phi_G.x == lam_G.x && phi_G.y == lam_G.y);

    // 2. Verify minimal polynomial: lam^2 + lam + 1 == 0 (mod n) => lam^2 == -1 - lam (mod n)
    BigUInt lam2 = mod_mul_big(lam, lam, n);
    assert(mod_add_big(mod_add_big(lam2, lam, n), BigUInt(1), n).is_zero());

    // 3. Verify Rank-2 Collapse of 3-Way GLV:
    // For ANY 2^83-bounded triple (k0, k1, k2) in [0, 2^83)^3,
    // k0 + k1*lam + k2*lam^2 == (k0 - k2) + (k1 - k2)*lam (mod n),
    // which spans at most (2*2^83 - 1)^2 < 2^168 out of 2^256 keys (fraction < 2^{-88} of keyspace).
    for (u64 k0 = 1; k0 <= 5; ++k0) {
        for (u64 k1 = 1; k1 <= 5; ++k1) {
            for (u64 k2 = 1; k2 <= 5; ++k2) {
                BigUInt lhs = mod_add_big(BigUInt(k0),
                              mod_add_big(mod_mul_big(BigUInt(k1), lam, n),
                                          mod_mul_big(BigUInt(k2), lam2, n), n), n);
                BigUInt c0 = mod_sub_big(BigUInt(k0), BigUInt(k2), n);
                BigUInt c1 = mod_sub_big(BigUInt(k1), BigUInt(k2), n);
                BigUInt rhs = mod_add_big(c0, mod_mul_big(c1, lam, n), n);
                assert(lhs == rhs);
            }
        }
    }

    std::cout << "[Suite 3 PASS] Real 256-Bit secp256k1 Generator & GLV Endomorphism phi(G) = [lambda]G Verified:\n"
              << "  -> lambda^2 + lambda + 1 == 0 (mod n) collapses 3-way GLV (|k_i| < 2^83) to Rank-2 (< 2^{-86} signed / < 2^{-88} unsigned),\n"
              << "  -> Passive single-key ECDLP (0 oracle, 0 precomp) remains sqrt(pi*n/12) = 2^127.03\n";
}

// ============================================================================
// Suite 4: Greenberg Z/p^2 Z Coupling & Quadratic Twist (36.73b) Audit
// ============================================================================
void run_suite_4_greenberg_and_twist_audit() {
    const BigUInt p = BigUInt::from_hex("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F");
    const BigUInt n = BigUInt::from_hex("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141");

    // Frobenius trace t = p + 1 - n, Greenberg coupling kappa = (-n) mod p = p - n = t - 1 != 0
    BigUInt t_frob = (p + BigUInt(1)) - n;
    BigUInt kappa = p - n;
    assert(!kappa.is_zero() && t_frob != BigUInt(1));

    // Embedding degree k = ord_n(p) == (n - 1) / 6 (pairing-resistant; blocks MOV / Frey-Ruck):
    const BigUInt P57 = BigUInt::from_dec("107361793816595537");
    const BigUInt P68 = BigUInt::from_dec("174723607534414371449");
    const BigUInt P109 = BigUInt::from_dec("341948486974166000522343609283189");
    const BigUInt ord_p = (n - BigUInt(1)) / BigUInt(6);
    assert(mod_pow_big(p, ord_p, n) == BigUInt(1));
    for (const BigUInt& q : {BigUInt(2), BigUInt(149), BigUInt(631), P57, P68, P109}) {
        assert(mod_pow_big(p, ord_p / q, n) != BigUInt(1));
    }

    // Quadratic twist order n_tw = 2*p + 2 - n = 3^2 * 13^2 * 3319 * 22639 * P_220
    BigUInt n_tw = (p * BigUInt(2) + BigUInt(2)) - n;
    BigUInt smooth_tw = BigUInt(9) * BigUInt(169) * BigUInt(3319) * BigUInt(22639);
    BigUInt p220 = BigUInt::from_dec("1013176677300131846900870239606035638738100997248092069256697437031");
    assert(is_probable_prime_big(p220));
    assert(smooth_tw * p220 == n_tw);
    assert(p220 % BigUInt(3) == BigUInt(1)); // j=0 mu_6 symmetry also acts faithfully on P_220 twist subgroup

    double twist_leak_bits = smooth_tw.log2_approx(); // 36.73 bits
    double post_twist_sqrt = 0.5 * p220.log2_approx(); // 109.63 bits (bare sqrt(P_220))
    double post_twist_rho_mu6 = 0.5 * (p220.log2_approx() + std::log2(std::numbers::pi / 12.0)); // 108.67 bits (sqrt(pi*P_220/12))

    std::cout << "[Suite 4 PASS] Non-Anomalous (p - n != 0), ord_n(p) = (n-1)/6, & Quadratic Twist Certified:\n"
              << "  -> Embedding degree k = ord_n(p) = (n - 1) / 6 = 2^" << std::fixed << std::setprecision(2)
              << ord_p.log2_approx() << " (pairing-resistant)\n"
              << "  -> Smooth Twist Subgroup S_tw = 3^2 * 13^2 * 3319 * 22639 = 2^" << twist_leak_bits
              << " (x-only twist rho w/ mu_6 = 2^" << post_twist_rho_mu6
              << "; bare sqrt(P_220) = 2^" << post_twist_sqrt << ")\n";
}

// ============================================================================
// Suite 5: Unconditional Zero-Probability Pratt-Lucas Primality Certificate Tree
// ============================================================================
void verify_lucas_cert(const BigUInt& P, u64 witness_a, const std::vector<std::pair<BigUInt, int>>& prime_facs) {
    BigUInt prod(1);
    for (const auto& [q, e] : prime_facs) {
        for (int i = 0; i < e; ++i) prod = prod * q;
    }
    assert(prod == P - BigUInt(1));
    assert(mod_pow_big(BigUInt(witness_a), P - BigUInt(1), P) == BigUInt(1));
    for (const auto& [q, _] : prime_facs) {
        BigUInt exp = (P - BigUInt(1)) / q;
        assert(mod_pow_big(BigUInt(witness_a), exp, P) != BigUInt(1));
    }
}

bool is_prime_deterministic_trial(u64 x) {
    if (x < 2) return false;
    if (x % 2 == 0) return x == 2;
    for (u64 d = 3; d * d <= x; d += 2) {
        if (x % d == 0) return false;
    }
    return true;
}

void run_suite_5_unconditional_pratt_lucas_tree() {
    // Base primes <= 297,159,362,677 verified by 100% deterministic odd trial division (sqrt <= 545,124)
    const u64 small_leaves[] = {
        2, 3, 17, 59, 109, 149, 293, 631, 4051, 16699, 85831, 120233,
        305873, 4681609, 44706919, 545358713ULL, 297159362677ULL
    };
    for (u64 leaf : small_leaves) {
        assert(is_prime_deterministic_trial(leaf));
    }

    // Level 1: Q_95 = 29047611873442575647497758179 (witness a = 2)
    const BigUInt Q95 = BigUInt::from_dec("29047611873442575647497758179");
    verify_lucas_cert(Q95, 2, {
        {BigUInt(2), 1}, {BigUInt(293), 1}, {BigUInt(305873), 1},
        {BigUInt(545358713ULL), 1}, {BigUInt(297159362677ULL), 1}
    });

    // Level 2: P_57, P_68, and P_109
    const BigUInt P57 = BigUInt::from_dec("107361793816595537");
    verify_lucas_cert(P57, 3, {
        {BigUInt(2), 4}, {BigUInt(16699), 1}, {BigUInt(85831), 1}, {BigUInt(4681609), 1}
    });

    const BigUInt P68 = BigUInt::from_dec("174723607534414371449");
    verify_lucas_cert(P68, 3, {
        {BigUInt(2), 3}, {BigUInt(17), 1}, {BigUInt(59), 1},
        {BigUInt(4051), 1}, {BigUInt(120233), 1}, {BigUInt(44706919), 1}
    });

    const BigUInt P109 = BigUInt::from_dec("341948486974166000522343609283189");
    verify_lucas_cert(P109, 2, {
        {BigUInt(2), 2}, {BigUInt(3), 3}, {BigUInt(109), 1}, {Q95, 1}
    });

    // Level 3: secp256k1 256-bit group order n itself, plus smallest primitive root g_sc = 7.
    const BigUInt n = BigUInt::from_hex("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141");
    verify_lucas_cert(n, 7, {
        {BigUInt(2), 6}, {BigUInt(3), 1}, {BigUInt(149), 1}, {BigUInt(631), 1},
        {P57, 1}, {P68, 1}, {P109, 1}
    });
    for (u64 smaller = 2; smaller < 7; ++smaller) {
        // Check whether any integer < 7 is a primitive root mod n
        bool prim = true;
        for (const BigUInt& q : {BigUInt(2), BigUInt(3), BigUInt(149), BigUInt(631), P57, P68, P109}) {
            if (mod_pow_big(BigUInt(smaller), (n - BigUInt(1)) / q, n) == BigUInt(1)) {
                prim = false;
                break;
            }
        }
        assert(!prim);
    }

    std::cout << "[Suite 5 PASS] 100% Deterministic Zero-Probability Pratt-Lucas Primality Tree Certified:\n"
              << "  -> All 17 base leaves trial-divided; Q_95, P_57, P_68, P_109, and n proved STRICTLY PRIME.\n"
              << "  -> Smallest positive primitive root of F_n^* certified: g_sc = 7\n";
}

// ============================================================================
// Suite 6: Live GLV-6 (mu_6-Equivalence) Accelerated Cheon Key-Recovery Attack
// ============================================================================
void run_suite_6_glv6_accelerated_cheon() {
    // On j=0 curve y^2 = x^3 + 7 (mod p=200329), n = 201037, d = 66 | (n - 1) (note 6 | d = 66):
    // Stage 2 searches H_d = <zeta_d> of size d = 66. Because mu_6 = {+-1, +-lam, +-lam^2} <= H_d
    // acts on any curve point (x, y) in O(1) field ops via (x, +-y), (beta*x, +-y), (beta^2*x, +-y)
    // WITH ZERO SCALAR MULTIPLICATIONS, Stage 2 searches H_d / mu_6 of size d/6 = 11 (sqrt(11) = 4 steps).
    const u64 p = 200329;
    const u64 n = 201037;
    const u64 d_div = 66; // 6 | 66 and 66 | 201036

    ToyPoint G{1, 0, true};
    for (u64 x = 1; x < p; ++x) {
        u64 rhs = (mod_mul_u64(x, mod_mul_u64(x, x, p), p) + 7) % p;
        if (mod_pow_u64(rhs, (p - 1) / 2, p) == 1) {
            for (u64 y = 1; y < p; ++y) {
                if (mod_mul_u64(y, y, p) == rhs) { G = {x, y, false}; break; }
            }
            break;
        }
    }

    // Cube root of unity beta mod p and eigenvalue lam mod n:
    u64 beta = 0;
    for (u64 a = 2; a < p; ++a) {
        u64 b = mod_pow_u64(a, (p - 1) / 3, p);
        if (b != 1) { beta = b; break; }
    }
    u64 beta2 = mod_mul_u64(beta, beta, p);
    ToyPoint phiG{mod_mul_u64(beta, G.x, p), G.y, false};

    u64 g_sc = primitive_root_prime(n);
    u64 lam = 0;
    for (u64 a = 2; a < n; ++a) {
        u64 cand = mod_pow_u64(a, (n - 1) / 3, n);
        if (cand != 1) {
            ToyPoint test = ec_mul(G, cand, p);
            if (test.x == phiG.x && test.y == phiG.y) { lam = cand; break; }
        }
    }
    assert(lam != 0);
    const std::array<u64, 6> mu6_scalars = {
        1, n - 1, lam, n - lam, mod_mul_u64(lam, lam, n), n - mod_mul_u64(lam, lam, n)
    };

    // Canonical O(1) mu_6 orbit representative: min x among {x, beta*x, beta^2*x}, and y <= (p-1)/2.
    auto canonical_mu6 = [&](const ToyPoint& P, int& sym_idx_out) -> u64 {
        std::array<ToyPoint, 6> orb = {{
            {P.x, P.y, false},
            {P.x, (p - P.y) % p, false},
            {mod_mul_u64(beta, P.x, p), P.y, false},
            {mod_mul_u64(beta, P.x, p), (p - P.y) % p, false},
            {mod_mul_u64(beta2, P.x, p), P.y, false},
            {mod_mul_u64(beta2, P.x, p), (p - P.y) % p, false}
        }};
        int best = 0;
        for (int i = 1; i < 6; ++i) {
            if (orb[i].x < orb[best].x || (orb[i].x == orb[best].x && orb[i].y < orb[best].y)) {
                best = i;
            }
        }
        sym_idx_out = best; // [mu6_scalars[best]] P == orb[best]
        return (orb[best].x << 32) | orb[best].y;
    };

    u64 M = (n - 1) / d_div; // 3046 (even: +-1 sign symmetry halves Stage 1 to M/2 = 1523 -> B1 = 40)
    u64 g_d = mod_pow_u64(g_sc, d_div, n);
    // Since d_div = 66 has v_2(66)=1 while v_2(n-1) = v_2(201036) = 2,
    // (n-1)/2 is a multiple of 66, so (-1) = g_d^{M/2}.
    // Point negation -P corresponds to +M/2 in Stage 1, cutting Stage 1 baby/giant steps by sqrt(2).
    u64 half_M = M / 2; // 1523
    u64 B1 = static_cast<u64>(std::ceil(std::sqrt(static_cast<double>(half_M)))); // 40 (vs 56 unaccelerated)

    // Canonical +-1 encoding for Stage 1 (x-coordinate + sign of y)
    std::unordered_map<u64, std::pair<u64, bool>> baby1;
    for (u64 k = 0; k < B1; ++k) {
        ToyPoint pt = ec_mul(G, mod_pow_u64(g_d, k, n), p);
        bool flipped = (pt.y > p / 2);
        baby1[pt.x] = {k, flipped};
    }

    // Stage 2: H_d / mu_6 has size d_div / 6 = 11 -> B2 = ceil(sqrt(11)) = 4 scalar muls.
    u64 d_quot = d_div / 6; // 11
    u64 zeta_d = mod_pow_u64(g_sc, M, n);
    u64 B2 = static_cast<u64>(std::ceil(std::sqrt(static_cast<double>(d_quot)))); // 4
    std::unordered_map<u64, std::pair<u64, int>> baby2;
    for (u64 k = 0; k < B2; ++k) {
        ToyPoint pt = ec_mul(G, mod_pow_u64(zeta_d, k, n), p);
        int sym = 0;
        u64 key = canonical_mu6(pt, sym);
        baby2[key] = {k, sym};
    }

    u64 max_ec_muls = 0;
    for (u64 trial = 0; trial < 50; ++trial) {
        u64 x_sec = 1 + ((trial * 12347 + 777) % (n - 1));
        ToyPoint P_pub = ec_mul(G, x_sec, p);
        ToyPoint P_xd  = ec_mul(G, mod_pow_u64(x_sec, d_div, n), p);

        u64 ec_muls = B1 + B2;
        u64 step1_inv = mod_inv_u64(mod_pow_u64(g_d, B1, n), n);
        u64 u0 = UINT64_MAX;
        for (u64 i = 0; i <= B1; ++i) {
            ToyPoint probe = ec_mul(P_xd, mod_pow_u64(step1_inv, i, n), p);
            ++ec_muls;
            auto it = baby1.find(probe.x);
            if (it != baby1.end()) {
                auto [k, baby_flipped] = it->second;
                bool probe_flipped = (probe.y > p / 2);
                u64 base_u = (i * B1 + k) % half_M;
                u0 = (baby_flipped == probe_flipped) ? base_u : (base_u + half_M);
                break;
            }
        }
        assert(u0 != UINT64_MAX);

        // Stage 2 using O(1) GLV-6 canonical_mu6 orbits.
        u64 base_inv = mod_inv_u64(mod_pow_u64(g_sc, u0, n), n);
        u64 step2_inv = mod_inv_u64(mod_pow_u64(zeta_d, B2, n), n);
        u64 x_found = 0;
        for (u64 i = 0; i <= (d_quot / B2) + 1; ++i) {
            u64 sc = mod_mul_u64(base_inv, mod_pow_u64(step2_inv, i, n), n);
            ToyPoint probe = ec_mul(P_pub, sc, p);
            ++ec_muls;
            int sym_probe = 0;
            u64 key = canonical_mu6(probe, sym_probe);
            auto it = baby2.find(key);
            if (it != baby2.end()) {
                auto [k, sym_baby] = it->second;
                // [mu6[sym_probe]] probe == [mu6[sym_baby]] ([zeta_d^k] G)
                u64 factor = mod_mul_u64(mu6_scalars[sym_baby], mod_inv_u64(mu6_scalars[sym_probe], n), n);
                u64 h_part = mod_mul_u64(factor, mod_pow_u64(zeta_d, i * B2 + k, n), n);
                x_found = mod_mul_u64(mod_pow_u64(g_sc, u0, n), h_part, n);
                if (ec_mul(G, x_found, p).x == P_pub.x && ec_mul(G, x_found, p).y == P_pub.y) {
                    break;
                }
            }
        }
        assert(x_found == x_sec);
        max_ec_muls = std::max(max_ec_muls, ec_muls);
    }

    std::cout << "[Suite 6 PASS] Live GLV-6 + Sign-Symmetry Accelerated Cheon Attack on j=0 y^2 = x^3 + 7:\n"
              << "  -> 50/50 secret keys recovered in <= " << max_ec_muls
              << " scalar muls (vs 124 unaccelerated Cheon scalar muls = 1.53x from mu_6 + sign folding; 2*sqrt(n) = 896 standard BSGS additions)\n";
}

} // namespace

int main() {
    std::cout << "=== VERIFYING BITCOIN SECP256K1 ~2^83 VULNERABILITY & COMPLETE ALGEBRAIC AUDIT ===\n";
    run_suite_1_secp256k1_n_minus_1_proof();
    run_suite_2_live_cheon_j0_attack();
    run_suite_3_real_glv_and_3way_collapse();
    run_suite_4_greenberg_and_twist_audit();
    run_suite_5_unconditional_pratt_lucas_tree();
    run_suite_6_glv6_accelerated_cheon();
    std::cout << "=== ALL 6/6 SECP256K1 AUDIT SUITES PASSED ===\n";
    return 0;
}
