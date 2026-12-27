// Exact second check for small Boolean configurations.
// Rows are bit masks. The leading all-ones row is implicit.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = unsigned;
constexpr int capacity = 18;
using Positions = std::array<int, capacity>;

struct Check {
    int a, r, all;
    std::vector<Positions> cuts;
    std::vector<Mask> candidates, rows;
    std::array<std::uint64_t, capacity> visits{};

    Check(int rank, int size) : a(rank), r(size), all((1<<r)-1) {
        assert(a >= 2 && a <= 10 && a <= r && r <= capacity);
        for (Mask m = 1; m <= unsigned(all); ++m) {
            const int w = std::popcount(m);
            if (r-a < w && w <= r/2)
                candidates.push_back(m);
            if (w != a)
                continue;
            Positions p{};
            int t = 0;
            for (int j = 0; j < r; ++j)
                if (m>>j & 1)
                    p[t++] = j;
            cuts.push_back(p);
        }
    }

    bool independent(const Positions& c) const {
        // Subtract the first column and expand on the ones row.
        // Fraction-free elimination with column pivoting on a matrix
        // with at most nine rows, whose entries are -1, 0 and 1.
        const int n = rows.size();
        std::int64_t A[9][9];
        for (int i = 0; i < n; ++i) {
            int b = (rows[i]>>c[0])&1;
            for (int j = 0; j < a-1; ++j)
                A[i][j] = int((rows[i]>>c[j+1])&1)-b;
        }
        std::int64_t prev = 1;
        for (int i = 0; i < n; ++i) {
            int p = i;
            while (p < a-1 && !A[i][p])
                ++p;
            if (p == a-1)
                return false;
            if (p != i)
                for (int k = i; k < n; ++k)
                    std::swap(A[k][i], A[k][p]);
            for (int k = i+1; k < n; ++k)
                for (int j = i+1; j < a-1; ++j) {
                    auto x = A[i][i] * A[k][j] - A[i][j] * A[k][i];
                    assert(x % prev == 0);
                    A[k][j] = x / prev;
                }
            prev = A[i][i];
        }
        return true;
    }

    // Dephase a sign matrix by any pivot. In bit notation this is XOR
    // with that row. Try all row orders and orientations on the prefix.
    // The groups of still exchangeable columns are listed high to low.
    // Comparing a sorted row suffices since later rows only break ties.
    using Groups = std::array<Mask, capacity>;
    bool improves(const Groups& groups, int count, Mask pivot,
                  Mask used, int depth) const {
        if (depth == int(rows.size()))
            return false;
        for (int i = 0; i <= int(rows.size()); ++i) {
            if (used & (1u << i))
                continue;
            Mask row = (i ? rows[i-1] : 0) ^ pivot;
            for (Mask m : {row, row ^ unsigned(all)}) {
                if (std::popcount(m) > r/2)
                    continue;
                Groups next;
                int n = 0;
                Mask sorted = 0;
                for (int k = 0; k < count; ++k) {
                    const Mask yes = groups[k] & m;
                    const Mask no = groups[k] & ~m;
                    if (yes) next[n++] = yes;
                    if (no) next[n++] = no;
                    sorted = (sorted << std::popcount(groups[k])) |
                        (((1u << std::popcount(yes))-1) << std::popcount(no));
                }
                if (sorted > rows[depth])
                    return true;
                if (sorted == rows[depth] &&
                    improves(next, n, pivot, used | (1u << i), depth+1))
                    return true;
            }
        }
        return false;
    }

    bool canonical() const {
        Groups g{unsigned(all)};
        for (int i = 0; i <= int(rows.size()); ++i)
            if (improves(g, 1, i ? rows[i-1] : 0, 1u << i, 0))
                return false;
        return true;
    }

    bool search(Mask split = 0, Mask last = 0) {
        ++visits[rows.size()];
        if (int(rows.size()) == a-1)
            return true;
        for (Mask m : candidates) {
            // Maximize the tuple of row masks lexicographically over
            // all row and column permutations. Rows decrease and the
            // column vectors decrease from the high bit to the low bit.
            if (last && m >= last)
                continue;
            Mask cutsNow = (m^(m>>1)) & Mask(all>>1);
            if (cutsNow & m & ~split)
                continue;
            bool pairOK = true;
            for (Mask v : rows) {
                int w = std::popcount(m^v);
                if (w <= r-a || w >= a) {
                    pairOK = false;
                    break;
                }
            }
            if (!pairOK)
                continue;
            rows.push_back(m);
            if (canonical() && std::all_of(cuts.begin(), cuts.end(), [&](const auto& c) {
                    return independent(c);
                }) && search(split | cutsNow, m))
                return true;
            rows.pop_back();
        }
        return false;
    }
};

int main() {
    constexpr int widths[] = {0, 0, 2, 4, 5, 6, 7, 9, 10, 12};
    for (int a = 2; a <= 9; ++a) {
        for (int r = a; r <= 2*(a-1)+1; ++r) {
            Check c(a, r);
            bool ok;
            if (a == 9 && r == 12) {
                c.rows = {4032, 3888, 3240, 2708, 2162, 1574, 308, 163};
                ok = std::all_of(c.cuts.begin(), c.cuts.end(),
                                 [&](const auto& cut) { return c.independent(cut); });
            } else {
                ok = c.search();
            }
            if (ok != (r <= widths[a]))
                return 1;
            std::cout << a << " " << r << " " << ok << " |";
            for (int i = 0; i < a; ++i)
                std::cout << " " << c.visits[i];
            std::cout << " |";
            for (auto v : c.rows) std::cout << " " << v;
            std::cout << std::endl;
            if (!ok) break;
        }
    }
}
