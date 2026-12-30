// Sieve shifted opposite-sign pair sums for x^2(x-1)+y^2(y-1)+z^2(z-1)=n.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <omp.h>
#include <stdexcept>
#include <string>
#include <vector>
namespace {
using I = __int128_t;
using L = long long;
using W = std::uint64_t;
using U = unsigned;
I F(I x) { return x * x * (x - 1); }
int mod(I a, int p) {
    int r = int(a % p);
    return r < 0 ? r + p : r;
}
int inverse(int a, int p) {
    L x = 1, y = 0;
    for (int b = p; b;) {
        int d = a / b;
        a -= d * b;
        x -= d * y;
        std::swap(a, b);
        std::swap(x, y);
    }
    assert(a == 1);
    return mod(x, p);
}
L target;
I poly(I z) { return 27 * (target - F(z)) + 4; }
// A polynomial represented by increasing powers. Use gcd(f, X^p-X) to
// find its distinct linear factors, and Legendre symbols to split them.
struct Poly {
    L a[6]{};
    int deg() const {
        for (int i = 5; i >= 0; --i)
            if (a[i])
                return i;
        return -1;
    }
    void normalize(int p) {
        int d = deg();
        if (d < 0 || a[d] == 1)
            return;
        L inv = inverse(a[d], p);
        for (int i = 0; i <= d; ++i)
            a[i] = a[i] * inv % p;
    }
    void reduce(const Poly &b, int p) {
        int d = b.deg();
        assert(d >= 0 && b.a[d] == 1);
        for (int i = deg(); i >= d; --i)
            if (a[i]) {
                L mul = p - a[i];
                for (int j = 0; j < d; ++j)
                    a[i - d + j] = (a[i - d + j] + mul * b.a[j]) % p;
                a[i] = 0;
            }
    }
};
Poly gcd(Poly a, Poly b, int p) {
    while (b.deg() >= 0) {
        b.normalize(p);
        a.reduce(b, p);
        std::swap(a, b);
    }
    a.normalize(p);
    return a;
}
Poly mul(const Poly &a, const Poly &b, const Poly &f, int p) {
    Poly c;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
            c.a[i + j] += a.a[i] * b.a[j];
    for (int i = 0; i < 5; i++)
        c.a[i] %= p;
    c.reduce(f, p);
    return c;
}
Poly expmod(int x, int k, const Poly &f, int p) {
    Poly r{{1}}, b{{x, 1}};
    for (; k; k /= 2) {
        if (k & 1)
            r = mul(r, b, f, p);
        if (k > 1)
            b = mul(b, b, f, p);
    }
    return r;
}
int findroot(const Poly &f, int p) {
    if (f.deg() == 1)
        return int((p - f.a[0]) % p);
    for (int x = 0; x < p; ++x) {
        Poly g = expmod(x, (p - 1) / 2, f, p);
        g.a[0] = (g.a[0] + p - 1) % p;
        g = gcd(f, g, p);
        if (g.deg() > 0 && g.deg() < f.deg())
            return findroot(g, p);
    }
    std::abort();
}
using Roots = std::vector<int>;
Roots prime_roots(int p) {
    Roots roots;
    if (p < 512) {
        for (int a = 0; a < p; ++a)
            if (poly(a) % p == 0)
                roots.push_back(a);
        return roots;
    }
    Poly f{{mod((-27 * target - 4) * I(inverse(27, p)), p), 0, p - 1, 1}};
    Poly r = expmod(0, p, f, p);
    r.a[1] = (r.a[1] + p - 1) % p;
    Poly g = gcd(f, r, p);
    while (g.deg() > 0) {
        int x = findroot(g, p);
        assert(poly(x) % p == 0);
        roots.push_back(x);
        Poly v;
        for (int j = g.deg(); j > 0; --j)
            v.a[j - 1] = (g.a[j] + x * v.a[j]) % p;
        g = v;
    }
    return roots;
}
std::vector<int> factor;
std::vector<Roots> cache;
void prepare(int m) {
    factor.resize(m + 1);
    cache.resize(m + 1);
    cache[1] = {0};
    for (int i = 2; i <= m; ++i)
        if (!factor[i]) {
            for (int k = i; k <= m; k += i)
                if (!factor[k])
                    factor[k] = i;
        }
#pragma omp parallel for schedule(dynamic, 128)
    for (int p = 2; p <= m; ++p)
        if (factor[p] == p && p != 3) {
            cache[p] = prime_roots(p);
            for (int j = p; j <= m / p; j *= p) {
                for (int a : cache[j]) {
                    int deriv = mod(-27 * I(a) * (3 * a - 2), p);
                    int rhs = mod(-poly(a) / j, p);
                    if (deriv)
                        cache[j * p].push_back(a + int(L(rhs) * inverse(deriv, p) % p) * j);
                    else if (rhs == 0)
                        for (int z = a; z < j * p; z += j)
                            cache[j * p].push_back(z);
                }
            }
        }
}
Roots combine(int m) {
    if (m == 1)
        return {0};
    int p = factor[m], j = 1;
    while (m % p == 0) {
        m /= p;
        j *= p;
    }
    if (m == 1 || cache[j].empty())
        return cache[j];
    Roots a = combine(m), res;
    if (a.empty())
        return res;
    int inv = inverse(m % j, j);
    for (int x : a)
        for (int y : cache[j])
            res.push_back(x + m * mod(L(y - x) * inv, j));
    return res;
}
constexpr int moduli[] = {64, 9,  5,  7,  11, 13, 17, 19, 23, 29, 31,
                          37, 41, 43, 47, 53, 59, 61, 67, 71, 73};
constexpr int filters = int(std::size(moduli));
struct Sieve {
    W table[filters][74];
    int pos[filters];
    void init(int ix, I r0, I r1, I r2, I r3, int parity) {
        int p = moduli[ix];
        int b = mod(r0, p), c = mod(r1, p), d = mod(r2, p), e = mod(r3, p);
        bool square[74]{};
        for (int j = 0; j < p; ++j)
            if (p != 64 || j % 2 == parity)
                square[j * j % p] = true;
        W u = 0;
        bool valid[74]{};
        for (int k = 0; k < p; ++k) {
            valid[k] = square[b];
            b += c;
            c += d;
            d += e;
            if (b >= p)
                b -= p;
            if (c >= p)
                c -= p;
            if (d >= p)
                d -= p;
        }
        // table[ix][r] selects valid positions r,...,r+63 modulo p.
        for (int k = 63; k > 0; --k)
            u = (u << 1) | valid[(k + p - 1) % p];
        for (int k = p - 1; k >= 0; --k)
            table[ix][k] = u = (u << 1) | valid[k];
        pos[ix] = 0;
    }
};
struct Tally {
    W rows{}, candidates{}, tested{}, answers{};
};
L isqrt(I v) {
    assert(v >= 0);
    L r = std::sqrt((long double)v);
    while (I(r) * r > v)
        --r;
    while (I(r + 1) * (r + 1) <= v)
        ++r;
    return r;
}
// For short progressions use differences instead of setting up every mask.
// Each candidate first passes a mod-2^16 square/parity test, then two wheels.
template <int P> struct Wheel {
    std::array<unsigned char, P> square{};
    Wheel() {
        for (int j = 0; j < P; j++)
            square[L(j) * j % P] = 1;
    }
    bool ok(I x) const {
        if (x < 0)
            return false;
        constexpr W hi = (I(1) << 64) % P;
        return square[(W(x) % P + (W(x >> 64) % P) * hi) % P];
    }
};
const Wheel<65536> binary;
const Wheel<9 * 5 * 7 * 11 * 13> wheel1;
const Wheel<17 * 19 * 23 * 29> wheel2;
const Wheel<31 * 37 * 41 * 43> wheel3;
void scan(int m, int a, L low, L high, Tally &c) {
    int t = m % 3 == 1 ? m : -m;
    L k = (t + 2) / 3;
    int sign = t < 0 ? 1 : -1;
    L start = low + mod(I(sign) * a - low, m);
    if (start > high)
        return;
    L len = (high - start) / m + 1;
    auto disc = [&](L j) {
        I z = sign * (start + j * m);
        I val = 4 * (target - F(z)) - I(k) * k * (k - 2);
        assert(val % t == 0);
        return val / t;
    };
    I b = disc(0), d1 = disc(1) - b, d2 = disc(2) - 2 * d1 - b, d3 = 24 * I(m) * m;
    assert(disc(3) == b + 3 * d1 + 3 * d2 + d3);
    Sieve s;
    ++c.rows;
    c.candidates += len;
    auto check = [&](I v, L i) {
        ++c.tested;
        if (v < 0)
            return;
        L d = isqrt(v);
        if (I(d) * d != v || (k - d) % 2)
            return;
        L x = (k + d) / 2, y = (k - d) / 2, z = sign * (start + i * m);
        // The cubes of x and y separately could exceed signed 128 bits.
        assert(x + y == k && x - y == d);
        assert(I(t) * d * d + I(k) * k * (k - 2) + 4 * F(z) == 4 * target);
        ++c.answers;
#pragma omp critical
        {
            std::printf("%d %lld %lld %lld\n", t, x, y, z);
            std::fflush(stdout);
        }
    };
    if (len <= 1600) {
        for (L i = 0; i < len; ++i) {
            if (((W(b) ^ W(k)) & 1) == 0 && binary.ok(b) && wheel1.ok(b) && wheel2.ok(b) &&
                wheel3.ok(b))
                check(b, i);
            b += d1;
            d1 += d2;
            d2 += d3;
        }
        return;
    }
    int lim = std::clamp(int(std::bit_width(W(len))) + 3, 4, filters);
    for (int h = 0; h < lim; ++h)
        s.init(h, b, d1, d2, d3, mod(k, 2));
    for (L j = 0; j < len; j += 64) {
        W mask = ~W(0);
        for (int h = 0; h < lim; ++h) {
            int p = moduli[h];
            int pos = s.pos[h];
            mask &= s.table[h][pos];
            pos += 64 % p;
            if (pos >= p)
                pos -= p;
            s.pos[h] = pos;
        }
        for (; mask; mask &= mask - 1) {
            L i = j + std::countr_zero(mask);
            if (i >= len)
                break;
            check(disc(i), i);
        }
    }
}
// Enumerate all m by their unique largest prime divisor.  Only the primes
// up to floor(sqrt(last)) need a permanent table of prime powers.
struct Power {
    int m;
    Roots roots;
};
struct Base {
    int p;
    std::vector<Power> powers;
};
using Bases = std::vector<Base>;
Bases small;
Roots lift(int p, int j, const Roots &prev) {
    Roots next;
    for (int a : prev) {
        int deriv = mod(-27 * I(a) * (3 * I(a) - 2), p);
        int rhs = mod(-poly(a) / j, p);
        if (deriv)
            next.push_back(a + int(L(rhs) * inverse(deriv, p) % p) * j);
        else if (rhs == 0)
            for (int z = a; z < j * p; z += j)
                next.push_back(z);
    }
    return next;
}
struct Range {
    int first, last;
    L low, high;
    // m and each allowed next prime power are coprime, a is a root mod m.
    void visit(int m, int a, int limit, Tally &c) const {
        if (m >= first)
            scan(m, a, low, high, c);
        int q = last / m;
        for (int i = 0; i < limit && small[i].p <= q; i++) {
            for (const Power &u : small[i].powers) {
                int j = u.m;
                if (j > q)
                    break;
                int inv = inverse(m % j, j);
                for (int y : u.roots)
                    visit(m * j, a + m * mod(L(y - a) * inv, j), i, c);
            }
        }
    }
    void stream(W &rows, W &total, W &tested, W &hits) const {
        int bound = isqrt(last);
        std::vector<int> primes;
        std::vector<bool> composite(bound + 1);
        for (int p = 2; p <= bound; p++)
            if (!composite[p]) {
                primes.push_back(p);
                for (int j = p * p; j <= bound; j += p)
                    composite[j] = true;
                if (p == 3)
                    continue;
                Roots r = prime_roots(p);
                if (r.empty())
                    continue;
                Base b{p, {}};
                for (int j = p; !r.empty(); j *= p) {
                    b.powers.push_back({j, r});
                    if (j > last / p)
                        break;
                    r = lift(p, j, r);
                }
                small.push_back(std::move(b));
            }
        constexpr int block = 65536;
#pragma omp parallel for schedule(dynamic, 1) reduction(+ : rows, total, tested, hits)
        for (int job = -1 - int(small.size()); job <= (last - bound - 1) / block; job++) {
            Tally c;
            if (job == -1) {
                if (first == 1)
                    scan(1, 0, low, high, c);
            } else if (job < -1) {
                int b = -job - 2;
                for (const Power &u : small[b].powers)
                    for (int a : u.roots)
                        visit(u.m, a, b, c);
            } else {
                int start = bound + 1 + job * block, end = std::min(start + block, last + 1);
                unsigned char used[block]{};
                for (int p : primes) {
                    if (p * p >= end)
                        break;
                    for (int a = std::max(p * p, (start + p - 1) / p * p); a < end; a += p)
                        used[a - start] = 1;
                }
                for (int p = start; p < end; p++)
                    if (!used[p - start] && p != 3) {
                        for (int a : prime_roots(p))
                            visit(p, a, int(small.size()), c);
                    }
            }
            rows += c.rows;
            total += c.candidates;
            tested += c.tested;
            hits += c.answers;
        }
    }
};
L parse(const char *arg) {
    char *end = nullptr;
    auto x = std::strtoll(arg, &end, 10);
    if (*end || end == arg)
        throw std::invalid_argument("integer");
    return x;
}
} // namespace

int main(int argc, char **argv) {
    bool stream = argc == 7 && std::string(argv[6]) == "stream";
    if (argc != 6 && !stream)
        return 2;
    target = parse(argv[1]);
    L low = parse(argv[2]), high = parse(argv[3]), first = parse(argv[4]),
      last = parse(argv[5]);
    if (target < -100000 || target > 100000 || low < 1 || high < low ||
        high > 500000000000LL || first < 1 || last < first ||
        last > (stream ? 1000000000 : 100000000))
        return 2;
    auto tm = std::chrono::steady_clock::now();
    W rows = 0, total = 0, tested = 0, hits = 0;
    if (stream)
        Range{int(first), int(last), low, high}.stream(rows, total, tested, hits);
    else {
        prepare(int(last));
#pragma omp parallel for schedule(dynamic, 1) reduction(+ : rows, total, tested, hits)
        for (int m = int(first); m <= last; m++)
            if (m % 3) {
                auto roots = combine(m);
                Tally c;
                for (int z : roots)
                    scan(m, z, low, high, c);
                rows += c.rows;
                total += c.candidates;
                tested += c.tested;
                hits += c.answers;
            }
    }
    std::fprintf(
        stderr, "%lld %lld %lld %lld %lld %lu %lu %lu %lu %.3f\n", target, low, high, first,
        last, rows, total, tested, hits,
        std::chrono::duration<double>(std::chrono::steady_clock::now() - tm).count());
    return 0;
}
