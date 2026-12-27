// Exhaust the anchored tables, then take the downward closure of failures.
// Compile as C++20 with assertions enabled.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = std::uint32_t;
using Perm = std::array<int, 4>;
using Quad = std::array<unsigned, 4>;

int main() {
    std::vector<Perm> perms;
    Perm p{0, 1, 2, 3};
    do {
        perms.push_back(p);
    } while (std::next_permutation(p.begin(), p.end()));

    auto idx = [&](Perm q) -> unsigned {
        return std::lower_bound(perms.begin(), perms.end(), q) - perms.begin();
    };
    std::vector<Quad> squares;
    for (int j = 1; j < 4; ++j) {
        int a = 1, b = 3;
        if (j == a) ++a;
        if (j == b) --b;
        for (auto q : perms) {
            if (q[0] > q[j] || q[a] > q[b]) continue;
            auto left = q, right = q;
            std::swap(left[0], left[j]);
            std::swap(right[a], right[b]);
            auto both = right;
            std::swap(both[0], both[j]);
            squares.push_back({idx(q), idx(left), idx(right), idx(both)});
        }
    }
    assert(squares.size() == 18);
    std::array<Mask, 4> faces{};
    for (auto q : perms) {
        for (int j = 0; j < 4; ++j) {
            if (q[j] == j) faces[j] |= 1u << idx(q);
        }
    }
    for (Mask f : faces) assert(std::popcount(f) == 6);

    constexpr Mask end = 1u << 18;
    std::vector<Mask> fail(end);
    unsigned tested = 0;
    for (Mask x = 1; x < (1u << 24); x += 2) {
        bool forced = false;
        for (Mask f : faces) forced |= (x & f) == f;
        if (forced) continue;
        ++tested;
        auto val = [x](unsigned i) { return x >> i & 1; };
        Mask m = 0;
        for (unsigned i = 0; i < 18; ++i) {
            auto [a, b, c, d] = squares[i];
            if (val(a) + val(d) == val(b) + val(c)) m |= 1u << i;
        }
        if (!fail[m] || std::popcount(x) < std::popcount(fail[m])) fail[m] = x;
    }
    assert(tested == 7430656);
    for (Mask b = 1; b < end; b <<= 1) {
        for (Mask m = 0; m < end; ++m) {
            Mask x = fail[m | b];
            if (x && (!fail[m] || std::popcount(x) < std::popcount(fail[m]))) fail[m] = x;
        }
    }
    std::array<unsigned, 19> counts{};
    for (Mask m = 0; m < end; ++m) {
        if (!fail[m]) {
            ++counts[std::popcount(m)];
            continue;
        }
        bool maximal = true;
        for (Mask b = 1; b < end; b <<= 1) {
            if (!(m & b) && fail[m | b]) maximal = false;
        }
        if (maximal) std::cout << m << ' ' << fail[m] << '\n';
    }
    std::array<unsigned, 19> expected{
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 432, 1404, 633, 144, 18, 1};
    assert(counts == expected);
    assert(!fail[0xf3f9]);
    std::cerr << "Tables without a full face: " << tested << "\nForcing counts by size:";
    for (auto n : counts) std::cerr << ' ' << n;
    std::cerr << '\n';
}
