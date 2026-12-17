// Can two independent copies of the five-point support use five bits?
// Work with the annihilator of quadratics on the full cube. Erasing
// seven points amounts to quotienting syndromes by their seven columns.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>

using Mask = std::uint32_t;
using Vector = std::array<int, 16>;
using Blocks = std::array<Mask, 5>;
constexpr Mask all = (Mask(1) << 25) - 1;

Vector column(unsigned x) {
    Vector a{};
    int i = 0;
    for (unsigned m = 0; m < 32; ++m)
        if (std::popcount(m) <= 2)
            a[i++] = std::popcount(x & ~m) % 2 ? 2 : 1;
    return a;
}

struct Basis {
    Vector rows[16]{};
    Vector reduce(Vector v) const {
        for (int i = 0; i < 16; ++i) {
            if (!v[i] || !rows[i][i]) continue;
            const int c = 3 - v[i];
            for (int j = i; j < 16; ++j)
                v[j] = (v[j] + c * rows[i][j]) % 3;
        }
        return v;
    }
    void insert(Vector v) {
        v = reduce(v);
        for (int i = 0; i < 16; ++i) {
            if (!v[i]) continue;
            if (v[i] == 2) for (int& x : v) x = 2*x % 3;
            rows[i] = v;
            return;
        }
    }
};

bool orthogonal(const Blocks& a, const Blocks& b) {
    for (auto x : a)
        for (auto y : b)
            if (std::popcount(x & y) != 1) return false;
    return true;
}

struct Search {
    std::vector<Blocks> partitions;
    std::vector<std::vector<Mask>> buckets;
    std::vector<Vector> entries;
    std::vector<int> freeCols;
    Blocks chosen{};

    void partition(const std::vector<Mask>& group, int end, int left, Mask used) {
        if (left == 0) {
            chosen[0] = all ^ used;
            for (const auto& prior : partitions)
                if (orthogonal(prior, chosen))
                    throw std::logic_error("a five-bit code exists");
            partitions.push_back(chosen);
            return;
        }
        for (int j = left-1; j < end; ++j) {
            chosen[left] = group[j];
            if (!(used & group[j])) partition(group, j, left-1, used | group[j]);
        }
    }

    void subsets(int start, int left, Mask used, Vector v) {
        if (!left) {
            int k = 0;
            for (int i : freeCols) k = k*3 + v[i] % 3;
            buckets[k].push_back(used);
            return;
        }
        for (int j = start; j <= 25-left; ++j) {
            auto sum = v;
            for (int i : freeCols) sum[i] += entries[j][i];
            subsets(j+1, left-1, used | (Mask(1) << j), sum);
        }
    }

    std::size_t count(Mask holes) {
        Basis span;
        for (unsigned x = 0; x < 32; ++x)
            if (holes >> x & 1) span.insert(column(x));
        entries.clear();
        for (unsigned x = 0; x < 32; ++x)
            if (!(holes >> x & 1)) entries.push_back(span.reduce(column(x)));
        assert(entries.size() == 25);
        freeCols.clear();
        int n = 1;
        for (int i = 0; i < 16; ++i) if (!span.rows[i][i]) {
            n *= 3;
            freeCols.push_back(i);
        }
        buckets.resize(n);
        for (auto& group : buckets) group.clear();
        partitions.clear();
        subsets(0, 5, 0, {});
        for (auto& group : buckets) partition(group, int(group.size()), 4, 0);
        return partitions.size();
    }
};

struct Orbits {
    // Enumerate all C(31,6) anchored hole sets. Permute coordinates
    // and translate any selected hole back to the origin.
    std::set<Mask> seen;
    Search search;
    std::size_t cases = 0, nonempty = 0, total = 0, peak = 0;
    void mark(Mask holes) {
        std::array<int, 5> image{0,1,2,3,4};
        do {
            std::array<unsigned, 7> points{};
            int j = 0;
            for (unsigned x = 0; x < 32; ++x) if (holes >> x & 1) {
                for (int i = 0; i < 5; ++i)
                    points[j] |= ((x >> i) & 1) << image[i];
                ++j;
            }
            for (auto h : points) {
                Mask m = 0;
                for (auto x : points) m |= Mask(1) << (x ^ h);
                seen.insert(m);
            }
        } while (std::next_permutation(image.begin(), image.end()));
    }
    void visit(int start, int left, Mask holes) {
        if (left) {
            for (int j = start; j <= 32-left; ++j)
                visit(j+1, left-1, holes | (Mask(1) << j));
        } else if (!seen.count(holes)) {
            mark(holes);
            const auto count = search.count(holes);
            ++cases;
            nonempty += (count != 0);
            total += count;
            peak = std::max(peak, count);
        }
    }
};

int main() {
    // The row and column partitions of an ordinary grid must pass.
    Blocks row{}, col{};
    for (int i = 0; i < 25; ++i) {
        row[i/5] |= Mask(1) << i;
        col[i%5] |= Mask(1) << i;
    }
    assert(orthogonal(row, col) && !orthogonal(row, row));
    // Full-cube syndromes kill all quadratic monomials, and detect cubics.
    for (unsigned m = 0; m < 32; ++m) {
        Vector sum{};
        for (unsigned x = 0; x < 32; ++x) if ((x & m) == m) {
            auto v = column(x);
            for (int i = 0; i < 16; ++i) sum[i] = (sum[i]+v[i]) % 3;
        }
        assert((sum == Vector{}) == (std::popcount(m) <= 2));
    }
    Orbits data;
    data.visit(1, 6, 1);
    std::cout << "anchored sets " << data.seen.size() << ", orbits " << data.cases
              << ", feasible for one factor " << data.nonempty << ", partitions "
              << data.total << ", peak " << data.peak << ", grids 0\n";
    assert(data.seen.size() == 736281 && data.cases == 1326 && data.total == 21692);
}
