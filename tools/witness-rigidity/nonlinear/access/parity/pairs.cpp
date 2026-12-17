// Exact joint agreement counts for two ternary affine readers.
// Input signs may be flipped independently. This normalizes every
// raw column up to sign, leaving one parity orientation per block.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Counts = std::array<int, 9>;
using Pair = std::array<int, 2>;
constexpr int directions[] = {0, 1, 3, 4, 5};

constexpr int add(int a, int b) {
    return (a + b) % 3 + 3 * ((a / 3 + b / 3) % 3);
}
constexpr int neg(int a) { return add(a, a); }

struct Block {
    Counts masses{};
    Pair degree{};
    bool missing = false;
};

// The raw column list is sorted. Only permutations within a block
// are removed. Applying a sign flip to a zero column has no effect
// on the distribution, so one parity orientation suffices there.
void generate(int n, int row, int start, std::vector<int>& cols,
              std::vector<Block>& out) {
    if (static_cast<int>(cols.size()) < n) {
        for (int j = start; j < 5; ++j) {
            cols.push_back(directions[j]);
            generate(n, row, j, cols, out);
            cols.pop_back();
        }
        return;
    }
    Block base;
    base.missing = cols.front() == 0;
    for (int c : cols) {
        base.degree[0] += c % 3 != 0;
        base.degree[1] += c / 3 != 0;
    }
    for (int d : {row, neg(row)}) {
        Block b = base;
        for (int mask = 0; mask < (1 << n); ++mask) {
            int parity = d, sum = 0;
            for (int j = 0; j < n; ++j) {
                int c = cols[j];
                if ((mask >> j) & 1) {
                    c = neg(c);
                    parity = neg(parity);
                }
                sum = add(sum, c);
            }
            ++b.masses[add(sum, parity)];
        }
        out.push_back(b);
        if (b.missing) break;
    }
}

int main() {
    std::cout << "bits  pairs  best  nonliteral  no-missing  extremizers\n";
    for (int n = 2; n <= 10; ++n) {
        std::vector<Block> left, right;
        std::vector<int> cols;
        generate(n, 1, 0, cols, left);
        generate(n, 3, 0, cols, right);
        int best = 0, other = 0, dense = 0, optima = 0;
        for (const Block& a : left) for (const Block& b : right) {
            Counts joint{};
            for (int u = 0; u < 9; ++u) for (int v = 0; v < 9; ++v)
                joint[add(u, v)] += a.masses[u] * b.masses[v];
            for (int z = 0; z < 9; ++z) {
                bool simple = true;
                for (int i = 0; i < 2; ++i) {
                    int d = a.degree[i] + b.degree[i];
                    int c = i ? z / 3 : z % 3;
                    simple &= (d == 0 && c != 0) || (d == 1 && c == 0);
                }
                if (simple) assert(joint[z] == (1 << (2*n - 2)));
                else other = std::max(other, joint[z]);
                if (!a.missing && !b.missing) dense = std::max(dense, joint[z]);
                if (joint[z] > best) { best = joint[z]; optima = 0; }
                optima += joint[z] == best;
            }
        }
        std::cout << n << "  " << left.size()*right.size() << "  " << best
                  << "  " << other << "  " << dense << "  " << optima << '\n';
        if (n >= 9) assert(other < best && best == (1 << (2*n - 2)));
    }
}
