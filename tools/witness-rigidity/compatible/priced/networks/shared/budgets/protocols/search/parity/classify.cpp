// Enumerate the low-cost pairs of partitions on the two halves of Q5.
// The output lists block masks in increasing vertex order within each half.
// Compile with C++20. No external libraries or files are required.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <vector>

using Mask = unsigned;
using Perm = std::array<int, 16>;

void require(bool ok) {
    if (!ok) throw std::logic_error("failed local bound");
}

int point(int side, int i) {
    return 2 * i + ((std::popcount(unsigned(i)) + side) % 2);
}

std::vector<Perm> group() {
    std::vector<Perm> out;
    std::array<int, 5> order{0, 1, 2, 3, 4};
    do {
        for (int j = 0; j < 16; ++j) {
            Perm p;
            for (int i = 0; i < 16; ++i) {
                int x = point(0, i), y = point(0, j);
                for (int k = 0; k < 5; ++k)
                    y ^= ((x >> k) & 1) << order[k];
                p[i] = y >> 1;
            }
            out.push_back(p);
        }
    } while (std::next_permutation(order.begin(), order.end()));
    return out;
}

Mask image(Mask mask, const Perm& p) {
    Mask z = 0;
    for (; mask; mask &= mask - 1) z |= 1U << p[std::countr_zero(mask)];
    return z;
}

struct Half {
    std::array<Mask, 3> left;
    int square = 0, far = 0;
    // The earlier neighbours on the right, and their prescribed equalities.
    Mask near[16]{}, equal[16]{};

    Half(Mask a, Mask b, Mask c) : left{a, b, c} {
        for (Mask t : left) square += std::popcount(t) * std::popcount(t);
        for (int i = 0; i < 16; ++i) {
            for (int j = 0; j < i; ++j) {
                unsigned x = point(1, i), y = point(1, j), diff = x ^ y;
                if (std::popcount(diff) == 4) {
                    // Toggling bit zero maps index i to index i on the left.
                    for (Mask t : left) far += (t >> i) & (t >> j) & 1;
                } else {
                    require(std::popcount(diff) == 2);
                    Mask h = diff & -diff;
                    int u = (x ^ h) >> 1, v = (y ^ h) >> 1;
                    near[i] |= 1U << j;
                    for (Mask t : left)
                        if ((t >> u) & (t >> v) & 1) equal[i] |= 1U << j;
                }
            }
        }
    }

    void right(int k) const {
        Mask blocks[4]{};
        int floor = k == 3 ? 86 : 64;
        auto visit = [&](auto& self, int i, int used, int err, int f) -> void {
            // f includes the complete first half. All partial terms increase.
            int lower = 2 * (square + floor) + 4 * err + f;
            if (k == 3 && lower > 388) return;
            if (k == 4 && lower >= 324 &&
                (lower >= 360 || 4 * square + 2 * far >= 360)) return;
            if (i == 16) {
                if (used != k) return;
                int s = 0;
                for (Mask t : blocks) s += std::popcount(t) * std::popcount(t);
                int price = 2 * (square + s) + 4 * err + f;
                if (k == 4) {
                    int delta = 2 * far - f;
                    require(price >= 324 && price + 5 * std::abs(delta) >= 360);
                } else {
                    require(price >= 376);
                    if (price <= 388) {
                        std::cout << price;
                        for (Mask t : left) std::cout << ' ' << t;
                        for (int j = 0; j < 3; ++j) std::cout << ' ' << blocks[j];
                        std::cout << '\n';
                    }
                }
                return;
            }
            for (int j = 0; j < k && j <= used; ++j) {
                int e = std::popcount((blocks[j] & near[i]) ^ equal[i]);
                int t = std::popcount(blocks[j] & ~near[i]);
                blocks[j] |= 1U << i;
                self(self, i + 1, std::max(used, j + 1), err + e, f + t);
                blocks[j] ^= 1U << i;
            }
        };
        visit(visit, 0, 0, 0, far);
    }
};

int main(int argc, char** argv) {
    bool full = argc == 2 && std::string_view(argv[1]) == "--full";
    require(full || argc == 1);
    auto perms = group();
    require(perms.size() == 1920);
    int roots = 0;
    // Ties for largest block may give duplicate representatives.
    for (Mask a = 1; a < 65536; ++a) {
        int n = std::popcount(a);
        if (n < 6 || (!full && n > 9)) continue;
        std::vector<Perm> fix;
        bool first = true;
        if (!full) for (const auto& p : perms) {
            Mask z = image(a, p);
            if (z < a) {
                first = false;
                break;
            }
            if (z == a) fix.push_back(p);
        }
        if (!first) continue;
        Mask rest = 65535 ^ a;
        for (Mask b = rest; b; b = (b - 1) & rest) {
            Mask c = rest ^ b;
            if (b >= c || std::popcount(b) > n || std::popcount(c) > n) continue;
            if (full && ((n == std::popcount(b) && b < a) ||
                         (n == std::popcount(c) && c < a))) continue;
            bool small = true;
            for (const auto& p : fix) {
                if (std::min(image(b, p), image(c, p)) < b) {
                    small = false;
                    break;
                }
            }
            if (!small) continue;
            ++roots;
            Half h(a, b, c);
            h.right(3);
            h.right(4);
        }
    }
    require(roots == (full ? 7141686 : 5446));
    std::cerr << roots << " first halves\n";
}
