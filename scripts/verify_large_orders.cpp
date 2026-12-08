// Independent integer replay of the cap-free candidate search for 25 ≤ n ≤ 420.
// Build with c++ -std=c++17 -O3 verify_large_orders.cpp -o verify_large_orders.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <tuple>

using Int = std::int64_t;
using Key = std::array<Int, 4>;  // sorted angle numerators and their denominator
using Row = std::array<Int, 3>;  // local incidence multiplicities

static Key normalize(Int a, Int b, Int c, Int d) {
    const Int common = std::gcd(d, std::gcd(a, b));
    return {a / common, b / common, c / common, d / common};
}

static void solve(std::set<Key>& keys, Int n, Row first, Row second, Int t, Int u) {
    const auto [p, q, r] = first;
    const auto [P, Q, R] = second;
    const Int x = p - r, y = q - r, z = t - n * r;
    const Int X = P - R, Y = Q - R, Z = u - n * R;
    Int d = n * (x * Y - y * X);
    if (d == 0) return;
    Int a = z * Y - y * Z, b = x * Z - z * X;
    if (d < 0) {
        a = -a;
        b = -b;
        d = -d;
    }
    const Int c = d - a - b;
    if (a > 0 && a <= b && b <= c) keys.insert(normalize(a, b, c, d));
}

static std::set<Key> candidates(Int n) {
    const std::array<Int, 3> targets{n - 2, n, 2 * n};
    std::set<Key> keys;
    for (Int r = 1; r <= 6; ++r) {
        for (Int p = 0; p < r; ++p) {
            for (Int t : targets) {
                if (n * r <= t) continue;
                const Int limit = 2 * n * (r - p) / (n * r - t);
                for (Int R = 1; R <= 6; ++R)
                    for (Int Q = 0; Q < R; ++Q)
                        for (Int P = 0; P <= limit; ++P)
                            for (Int u : targets)
                                solve(keys, n, {p, r, r}, {P, Q, R}, t, u);
            }
        }
        for (Int q = 0; q < r; ++q) {
            const Int h = r - q;
            for (Int R = 0; R <= 6; ++R) {
                for (Int Q = R + 1; Q <= 2 * n; ++Q) {
                    const Int H = Q - R, budget = r * H + R * h - 1;
                    for (Int t : targets) {
                        for (Int u : targets) {
                            if ((n * r - t) * H <= (u - n * R) * h) continue;
                            for (Int p = 0; p * H <= budget; ++p)
                                for (Int P = 0; p * H + P * h <= budget; ++P)
                                    solve(keys, n, {p, q, r}, {P, Q, R}, t, u);
                        }
                    }
                }
            }
        }
    }
    return keys;
}

static bool passes_sign(Int n, Key k) {
    const auto [a, b, c, d] = k;
    const Int period = std::lcm(n, 2 * d);
    for (Int j = 1; j < period; ++j) {
        if (2 * (j % n) >= n || std::gcd(j, period) != 1) continue;
        if (j*a % d + j*b % d + j*c % d != d) return false;
    }
    return true;
}

struct Scores {
    bool exists = false;
    bool nonpositive = false;
    bool negative = false;
};

static Scores row_scores(Int n, Key k, Int weight) {
    const auto [a, b, c, d] = k;
    Scores result;
    if (d * weight % n != 0) return result;
    const Int total = d * weight / n;
    for (Int r = 0; r * c <= total; ++r) {
        for (Int q = 0; r * c + q * b <= total; ++q) {
            const Int rest = total - r * c - q * b;
            if (rest % a != 0) continue;
            const Int score = -4 * (rest / a) + 3 * q + r;
            result.exists = true;
            result.nonpositive = result.nonpositive || score <= 0;
            result.negative = result.negative || score < 0;
        }
    }
    return result;
}

static bool passes_balance(Int n, Key k) {
    const Scores corners = row_scores(n, k, n - 2);
    return corners.exists && (corners.nonpositive || row_scores(n, k, n).negative ||
                              row_scores(n, k, 2 * n).negative);
}

static std::set<Key> expected(Int n) {
    std::set<Key> shapes{
        normalize(1, 1, n - 2, n),
        normalize(2, n - 2, n, 2 * n),
        normalize(4, n - 2, n - 2, 2 * n)
    };
    // The 30- and 42-gon obstructions belong to the original 17-key catalogue.
    if (n == 30) {
        shapes.insert({3, 5, 7, 15});
        shapes.insert({5, 11, 14, 30});
    } else if (n == 42) {
        shapes.insert({5, 6, 10, 21});
        shapes.insert({2, 9, 10, 21});
    } else if (n == 60) {
        shapes.insert({1, 19, 40, 60});
        shapes.insert({11, 20, 29, 60});
    }
    return shapes;
}

int main() {
    std::size_t total = 0, signed_total = 0, survivors = 0;
    for (Int n = 25; n <= 420; ++n) {
        const auto seeds = candidates(n);
        std::set<Key> found;
        std::size_t signed_count = 0;
        for (const Key& k : seeds) {
            if (!passes_sign(n, k)) continue;
            ++signed_count;
            if (passes_balance(n, k)) found.insert(k);
        }
        if (found != expected(n)) {
            std::cerr << "Unexpected survivors for n=" << n << '\n';
            for (const auto& [a, b, c, d] : found)
                std::cerr << a << ' ' << b << ' ' << c << ' ' << d << '\n';
            return 1;
        }
        total += seeds.size();
        signed_total += signed_count;
        survivors += found.size();
        std::cout << n << ' ' << seeds.size() << ' ' << signed_count << ' ' << found.size() << '\n';
    }
    std::cout << "396 orders: " << total << " candidates, " << signed_total
              << " pass the area sign, " << survivors << " survive balance.\n";
}
