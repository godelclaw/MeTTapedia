// Count orbits of determinant pairings. Build with C++20.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <tuple>
#include <vector>

using Mask = std::uint32_t;
using Bits = std::uint64_t;
using Map = std::array<int, 12>;
using Row = std::array<std::int64_t, 9>;
using Key = std::tuple<int, int, bool>;
using Count = std::pair<int, std::int64_t>;
constexpr int block = 39916800;  // 11!

// Every minor used for either rank has absolute value at most 6^9.
// This field is large enough for the two ranks to be exact over Q.
constexpr int prime = 16777213;
constexpr bool check_prime(int n) {
    for (int i = 2; i*i <= n; ++i) if (n%i == 0) return false;
    return n >= 2;
}
static_assert(check_prime(prime) && prime > 10077696);

struct Span {
    std::array<Row, 9> basis{};
    int rank = 0;
    void insert(Row v) {
        for (int j = 0; j < 9; ++j) {
            if (!v[j]) continue;
            const auto& b = basis[j];
            if (!b[j]) {
                basis[j] = v;
                ++rank;
                return;
            }
            for (int k = j+1; k < 9; ++k)
                v[k] = (b[j]*v[k] - v[j]*b[k]) % prime;
        }
    }
};

struct Action {
    bool exchange;
    Map left, right;
    Map apply(const Map& f) const {
        Map b;
        for (int i = 0; i < 12; ++i) {
            int u = left[i], v = right[f[i]];
            if (exchange) b[v] = u;
            else b[u] = v;
        }
        return b;
    }
};

std::array<Mask,12> even, odd;
std::vector<Action> group;
std::vector<Action> rooted[12][12];
std::array<int,2> targets{-1,-1};
std::vector<bool> seen;
bool full;

// The rooted version fixes the first even transversal and its partner.
// Put a symmetry in the bucket of the unique edge it sends to each target.
void setup() {
    for (int j = 0; j < 12; ++j)
        targets[(even[0]&odd[j]) == 0] = j;
    assert(targets[0] >= 0 && targets[1] >= 0);
    for (const auto& g : group)
        for (int i = 0; i < 12; ++i) for (int j = 0; j < 12; ++j) {
            int x = g.left[i], y = g.right[j];
            if (g.exchange) std::swap(x,y);
            if (x == 0 && (y == targets[0] || y == targets[1]))
                rooted[i][j].push_back(g);
        }
    for (const auto& row : rooted) for (const auto& bucket : row)
        assert(bucket.size() == 16);
    seen.resize(block * (full ? 12 : 2));
}

// Lexicographic index of a permutation, with the initial value numbering
// one of two blocks in the rooted calculation.
int index_of(const Map& a) {
    int index = full ? a[0] : int(a[0] == targets[1]);
    Mask used = 1u << a[0];
    for (int j = 1; j < 11; ++j) {
        Mask bit = 1u << a[j];
        index = index*(12-j) + a[j] - std::popcount(used & (bit-1));
        used |= bit;
    }
    return index;
}

int orbit(const Map& a) {
    if (full) {
        int count = 0;
        for (const auto& g : group) {
            int index = index_of(g.apply(a));
            if (!seen[index]) ++count;
            seen[index] = true;
        }
        assert(count && 1152 % count == 0);
        return count;
    }
    int stabilizer = 0;
    for (int k = 0; k < 12; ++k) for (const auto& g : rooted[k][a[k]]) {
        Map b = g.apply(a);
        seen[index_of(b)] = true;
        if (b == a) ++stabilizer;
    }
    assert(stabilizer && 1152 % stabilizer == 0);
    return 1152 / stabilizer;
}

int cell(Mask m, int i, int j) { return (m >> (4*i+j)) & 1; }

Bits rectangles(Mask m, bool parity) {
    Bits r = 0;
    for (int i = 0; i < 4; ++i) for (int k = 0; k < i; ++k)
        for (int j = 0; j < 4; ++j) for (int l = 0; l < j; ++l) {
            int d = cell(m,i,j) - cell(m,i,l) - cell(m,k,j) + cell(m,k,l);
            r = 2*r + (parity ? d%2 != 0 : d != 0);
        }
    return r;
}

std::vector<Bits> required;
std::vector<Row> coordinates;
std::vector<Bits> visible;
std::vector<Bits> allows[12][12];
Row tests[12][12];

void observations(const std::vector<Mask>& layers, const std::vector<Mask>& signs) {
    for (Mask s : signs) required.push_back(rectangles(s,true));
    int offset = full ? 0 : 1;
    int anchor = full ? 3 : 0;
    for (Mask m : layers) {
        Row v;
        for (int t = 0; t < 9; ++t) {
            int a = offset+t/3, b = offset+t%3;
            v[t] = cell(m,a,b) - cell(m,a,anchor) - cell(m,anchor,b) + cell(m,anchor,anchor);
        }
        coordinates.push_back(v);
        visible.push_back(rectangles(m,false));
    }
    for (int i = 0; i < 12; ++i) for (int j = 0; j < 12; ++j) {
        for (int t = 0; t < 9; ++t) {
            int a = offset+t/3, b = offset+t%3;
            tests[i][j][t] = cell(even[i],a,b) - cell(odd[j],a,b);
        }
        auto& bits = allows[i][j];
        bits.resize((layers.size()+63)/64);
        for (std::size_t k = 0; k < layers.size(); ++k)
            if (std::popcount(even[i]&layers[k]) == std::popcount(odd[j]&layers[k]))
                bits[k/64] |= Bits{1} << (k%64);
    }
}

Key classify(const Map& a) {
    Span equations, small;
    Bits covered = 0;
    for (int i = 0; i < 12; ++i) equations.insert(tests[i][a[i]]);
    int dim = 9 - equations.rank;
    if (dim == 0) return {0,0,false};
    for (std::size_t w = 0; w < allows[0][0].size(); ++w) {
        Bits left = allows[0][a[0]][w];
        for (int i = 1; i < 12 && left; ++i) left &= allows[i][a[i]][w];
        while (left) {
            auto k = 64*w + std::countr_zero(left);
            small.insert(coordinates[k]);
            covered |= visible[k];
            left &= left-1;
        }
    }
    assert(small.rank <= dim);
    bool possible = small.rank >= 2 && std::any_of(required.begin(),required.end(),
        [covered](Bits need) { return !(need & ~covered); });
    return {dim,small.rank,possible};
}

int main() {
    int mode, n;
    if (!(std::cin >> mode >> n) || (mode != 0 && mode != 1) || n != (mode ? 14884 : 9445))
        throw std::invalid_argument("invalid layer census");
    full = mode;
    for (int i = 0; i < 12; ++i) std::cin >> even[i] >> odd[i];
    group.resize(1152);
    for (auto& g : group) {
        std::cin >> g.exchange;
        for (int& v : g.left) std::cin >> v;
        for (int& v : g.right) std::cin >> v;
    }
    std::vector<Mask> signs(168), layers(n);
    for (auto& s : signs) std::cin >> s;
    for (auto& m : layers) std::cin >> m;
    if (!std::cin) throw std::invalid_argument("incomplete input");
    setup();
    observations(layers,signs);

    std::map<Key,Count> table;
    int index = 0;
    for (int t = 0; t < (full ? 12 : 2); ++t) {
        Map a;
        a[0] = full ? t : targets[t];
        int k = 1;
        for (int i = 0; i < 12; ++i) if (i != a[0]) a[k++] = i;
        do {
            if (!seen[index]) {
                assert(index_of(a) == index);
                auto& [classes, mass] = table[classify(a)];
                ++classes;
                mass += orbit(a);
            }
            ++index;
        } while (std::next_permutation(a.begin()+1,a.end()));
    }
    assert(std::size_t(index) == seen.size());
    std::int64_t total = 0;
    for (auto [key,value] : table) {
        auto [d,e,r] = key;
        auto [count,mass] = value;
        total += mass;
        std::cout << d << ' ' << e << ' ' << r << ' ' << count << ' ' << mass << '\n';
    }
    assert(total == 479001600);
}
