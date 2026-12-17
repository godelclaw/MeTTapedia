// Exact span search for one witness trit and two input pairs.
// Standard input gives permitted omissions as base-three words.
// The companion script constructs and checks the physical orbits.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Word = std::array<int, 4>;
using Bits = std::uint32_t;

// Row entries are stored in disjoint positive and negative masks.
struct Row {
    Bits plus = 0, minus = 0;

    void put(int j, int a) {
        if (a % 3 == 1) plus |= 1U << j;
        if (a % 3 == 2) minus |= 1U << j;
    }

    Row add(Row b) const {
        Bits zeroA = ~(plus | minus), zeroB = ~(b.plus | b.minus);
        return {(plus & zeroB) | (b.plus & zeroA) | (minus & b.minus),
                (minus & zeroB) | (b.minus & zeroA) | (plus & b.plus)};
    }

    bool zero() const { return !(plus | minus); }
    Row neg() const { return {minus, plus}; }
    int pivot() const { return std::countr_zero(plus | minus); }

    Row normalized() const {
        assert(!zero());
        return minus & (1U << pivot()) ? neg() : *this;
    }
    bool operator==(const Row&) const = default;
};

Row evaluate(Word p, int z) {
    std::array<int, 5> a = {p[0], p[1], p[2], p[3], z};
    Row r;
    int j = 0;
    for (int i = 0; i < 5; ++i) {
        r.put(j++, a[i]);
        for (int k = 0; k <= i; ++k) r.put(j++, a[i] * a[k]);
    }
    r.put(j, 1);
    return r;
}

struct Space {
    std::array<Row, 21> basis{};

    // Eliminate every occupied pivot even after finding a free column.
    Row reduce(Row r) const {
        Bits active = r.plus | r.minus;
        while (active) {
            int j = std::countr_zero(active);
            Row u = basis[j];
            if (!u.zero()) r = r.add((r.minus >> j) & 1U ? u : u.neg());
            active = (r.plus | r.minus) & (~Bits{0} << (j + 1));
        }
        return r;
    }

    void add(Row r) {
        r = reduce(r);
        if (!r.zero()) basis[r.pivot()] = r.normalized();
    }
};

struct Search {
    using Lifts = std::array<Row, 3>;
    std::vector<Lifts> needed;
    std::vector<Row> forbidden;
    std::uint64_t nodes = 0;

    bool visit(const Space& span, std::size_t next, bool signFree) {
        ++nodes;
        std::array<Row, 3> options;
        int n = 0;
        // A zero residual already covers the point. Proportional
        // residuals generate identical child spaces.
        for (; next < needed.size(); ++next) {
            n = 0;
            for (int z = 0; z < (signFree ? 2 : 3); ++z) {
                Row r = span.reduce(needed[next][z]);
                if (r.zero()) {
                    n = 0;
                    break;
                }
                r = r.normalized();
                auto end = options.begin() + n;
                if (std::find(options.begin(), end, r) == end) options[n++] = r;
            }
            if (n) break;
        }
        if (next == needed.size()) {
            for (Row b : forbidden) assert(!span.reduce(b).zero());
            for (const auto& c : needed) {
                assert(std::any_of(c.begin(), c.end(),
                    [&](Row r) { return span.reduce(r).zero(); }));
            }
            return true;
        }

        // Adding a line captures a forbidden row exactly when its
        // nonzero residual lies on that line.
        int mask = (1 << n) - 1;
        for (Row b : forbidden) {
            Row r = span.reduce(b);
            if (r.zero()) return false;
            r = r.normalized();
            for (int i = 0; i < n; ++i)
                if (options[i] == r) mask &= ~(1 << i);
            if (!mask) return false;
        }
        for (int i = 0; i < n; ++i) {
            if (!(mask & (1 << i))) continue;
            Space child = span;
            child.add(options[i]);
            // While sign is free all chosen witnesses are zero.
            // Then z=0 is the first option and z=1 represents both signs.
            if (visit(child, next + 1, signFree && i == 0)) return true;
        }
        return false;
    }

    bool decide(const std::vector<int>& holes, bool signFree) {
        Space frame, start;
        int fixed = 0;
        for (int u = 0; u < 3; ++u)
        for (int v = 0; v < 3; ++v)
        for (int a = 0; a < 3; ++a)
        for (int b = 0; b < 3; ++b) {
            Word p = {a, b, u, v};
            Lifts rows = {evaluate(p, 0), evaluate(p, 1), evaluate(p, 2)};
            if ((u && !a) || (v && !b)) {
                forbidden.insert(forbidden.end(), rows.begin(), rows.end());
                continue;
            }
            int id = a + 3*b + 9*u + 27*v;
            if (std::find(holes.begin(), holes.end(), id) != holes.end()) continue;
            // Subtract an affine function of the input from z to set
            // the lifts on an affine frame to zero.
            Row affine;
            for (int i = 0; i < 4; ++i) affine.put(i, p[i]);
            affine.put(4, 1);
            if (!frame.reduce(affine).zero()) {
                frame.add(affine);
                start.add(rows[0]);
                ++fixed;
            } else {
                needed.push_back(rows);
            }
        }
        assert(fixed == 5 && forbidden.size() == 96);
        assert(needed.size() + holes.size() == 44);
        return visit(start, 0, signFree);
    }
};

int main() {
    int count, signFree;
    while (std::cin >> count >> signFree) {
        if (count < 0 || count > 4) return 1;
        std::vector<int> holes(count);
        for (int& x : holes)
            if (!(std::cin >> x)) return 1;
        Search search;
        bool exists = search.decide(holes, signFree);
        std::cout << exists << ' ' << search.nodes << '\n';
    }
}
