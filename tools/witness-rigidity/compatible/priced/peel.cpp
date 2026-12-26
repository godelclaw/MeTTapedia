// Ordered price levels for the Petersen spoke cut.
// Compile with an optimizing C++17 compiler and assertions enabled.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = std::uint32_t;
using Side = std::array<int, 5>;
constexpr Mask full = (Mask(1) << 30) - 1;
constexpr Mask bit(int i) { return Mask(1) << i; }

std::vector<Side> cycle(int step) {
    std::vector<Side> a;
    for (int code = 0; code < 243; ++code) {
        Side x{};
        int r = code;
        for (int i = 4; i >= 0; --i) {
            x[i] = r % 3;
            r /= 3;
        }
        bool ok = true;
        for (int i = 0; i < 5; ++i) ok &= x[i] != x[(i + step) % 5];
        if (ok) a.push_back(x);
    }
    assert(a.size() == 30);
    return a;
}

// The same lookup handles Boolean unions and permutations of subsets.
struct Union {
    Mask table[3][1024]{};
    explicit Union(const std::array<Mask, 30>& images) {
        for (int j = 0; j < 3; ++j)
            for (int i = 1; i < 1024; ++i)
                table[j][i] = table[j][i & (i - 1)] | images[10*j + __builtin_ctz(i)];
    }
    Mask operator()(Mask s) const {
        return table[0][s & 1023] | table[1][(s >> 10) & 1023] | table[2][s >> 20];
    }
};

std::vector<Union> symmetries(const std::vector<Side>& a) {
    std::vector<Union> group;
    std::array<int, 3> c{0, 1, 2};
    do {
        for (int d : {1, -1}) for (int b = 0; b < 5; ++b) {
            std::array<Mask, 30> g{};
            for (int i = 0; i < 30; ++i) {
                Side x;
                for (int j = 0; j < 5; ++j) x[j] = c[a[i][(5 + b + d*j) % 5]];
                auto it = std::find(a.begin(), a.end(), x);
                assert(it != a.end());
                g[i] = bit(it - a.begin());
            }
            group.emplace_back(g);
            assert(group.back()(full) == full);
        }
    } while (std::next_permutation(c.begin(), c.end()));
    assert(group.size() == 60);
    return group;
}

// Precompute the columns hit at least once and at least twice.
struct Peel {
    Mask any[3][1024]{}, many[3][1024]{};
    Union preimage;
    explicit Peel(const std::array<Mask, 30>& rows, const std::array<Mask, 30>& cols)
        : preimage(cols) {
        for (int j = 0; j < 3; ++j)
            for (int i = 1; i < 1024; ++i) {
                Mask m = rows[10*j + __builtin_ctz(i)];
                int u = i & (i - 1);
                any[j][i] = any[j][u] | m;
                many[j][i] = many[j][u] | (any[j][u] & m);
            }
    }
    Mask operator()(Mask s) const {
        int i = s & 1023, j = (s >> 10) & 1023, k = s >> 20;
        Mask a = any[0][i], b = any[1][j], c = any[2][k];
        Mask shared = many[0][i] | many[1][j] | many[2][k] |
                      (a & b) | ((a | b) & c);
        return s & ~preimage((a | b | c) & ~shared);
    }
    int depth(Mask s) const {
        int k = 0;
        while (s) {
            Mask next = (*this)(s);
            if (next == s) return -1;
            s = next;
            ++k;
        }
        return k;
    }
};

int main() {
    auto a = cycle(1), b = cycle(2);
    std::array<Mask, 30> rows{}, cols{};
    for (int i = 0; i < 30; ++i) for (int j = 0; j < 30; ++j) {
        bool ok = true;
        for (int u = 0; u < 5; ++u) ok &= a[i][u] != b[j][u];
        if (ok) {
            rows[i] |= bit(j);
            cols[j] |= bit(i);
        }
    }
    auto left = symmetries(a), right = symmetries(b);
    for (int i = 0; i < 30; ++i) {
        assert(__builtin_popcount(rows[i]) == 4 && __builtin_popcount(cols[i]) == 4);
        for (int j = 0; j < 60; ++j)
            assert(right[j](rows[i]) == rows[__builtin_ctz(left[j](bit(i)))]);
    }
    Peel peel(rows, cols);
    std::uint64_t total = 0, orbits = 0, hist[31][32]{};
    Mask witness[31][31]{};
    for (Mask s = 0; s <= full; ++s) {
        int stab = 0;
        for (const auto& g : left) {
            Mask t = g(s);
            if (t < s) { stab = 0; break; }
            stab += t == s;
        }
        if (!stab) continue;
        assert(60 % stab == 0);
        ++orbits;
        total += 60 / stab;
        int n = __builtin_popcount(s), k = peel.depth(s);
        hist[n][k + 1] += 60 / stab;
        if (k >= 0 && !witness[n][k]) witness[n][k] = s;
    }
    assert(total == (1ULL << 30));
    std::cerr << total << " subsets in " << orbits << " orbits\n";
    std::cout << "size,rounds,count,example_mask\n";
    for (int n = 0; n <= 30; ++n) for (int k = -1; k <= 30; ++k)
        if (hist[n][k + 1]) {
            std::cout << n << ',' << k << ',' << hist[n][k + 1] << ',';
            if (k >= 0) std::cout << witness[n][k];
            std::cout << '\n';
        }
}
