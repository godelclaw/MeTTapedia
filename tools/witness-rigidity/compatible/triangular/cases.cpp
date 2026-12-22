// Check linear parts up to translations and linear changes of output.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <queue>
#ifdef NDEBUG
#error "Run with assertions enabled"
#endif
#include <vector>

using namespace std;
namespace scan {

using Values = array<uint8_t, 81>;
using Profile = array<uint8_t, 82>;
constexpr int dots[10][2] = {{0, 0}, {1, 1}, {2, 2}, {3, 3}, {0, 1},
                             {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
int p[17], add[81][81], sub[81][81], digit[81][4];
using Row = array<int, 16>;
struct Space {
    Row table[16]{};
    bool pivot(int i) const { return table[i][i] != 0; }
    void insert(Row v) {
        int next = -1;
        for (int i = 0; i < 16; ++i)
            if (v[i]) {
                if (pivot(i)) {
                    int c = 3 - v[i];
                    for (int j = 0; j < 16; ++j)
                        v[j] = (v[j] + c * table[i][j]) % 3;
                } else if (next < 0)
                    next = i;
            }
        if (next < 0)
            return;
        int n = v[next];
        for (auto &x : v)
            x = x * n % 3;
        for (int i = 0; i < 16; ++i)
            if (table[i][next]) {
                int c = 3 - table[i][next];
                for (int j = 0; j < 16; ++j)
                    table[i][j] = (table[i][j] + c * v[j]) % 3;
            }
        table[next] = v;
    }
    vector<int> freeCols(int count) const {
        vector<int> v;
        for (int i = 0; i < count; ++i)
            if (!pivot(i))
                v.push_back(i);
        return v;
    }
};
using Form = array<int, 4>;

vector<Form> linearRows(int room) {
    // All subspaces of the dual of dimension at most room, with echelon bases.
    vector<Form> result;
    for (int mask = 0; mask < 16; ++mask) {
        Form a{};
        vector<pair<int, int>> free;
        int d = 0;
        for (int i = 0; i < 4; ++i)
            if (mask >> i & 1) {
                a[d] = p[i];
                for (int j = i + 1; j < 4; ++j)
                    if (!(mask >> j & 1))
                        free.emplace_back(d, j);
                ++d;
            }
        if (d > room)
            continue;
        for (int c = 0; c < p[free.size()]; ++c) {
            Form b = a;
            int k = c;
            for (auto [i, j] : free)
                b[i] += k % 3 * p[j], k /= 3;
            result.push_back(b);
        }
    }
    return result;
}
int dot(int a, int x) {
    int w = 0;
    for (int i = 0; i < 4; ++i)
        w += digit[a][i] * digit[x][i];
    return w % 3;
}
void init() {
    p[0] = 1;
    for (int i = 1; i <= 16; ++i)
        p[i] = 3 * p[i - 1];
    for (int i = 0; i < 81; ++i)
        for (int j = 0; j < 4; ++j)
            digit[i][j] = i / p[j] % 3;
    for (int i = 0; i < 81; ++i)
        for (int j = 0; j < 81; ++j)
            for (int k = 0; k < 4; ++k) {
                int a = digit[i][k], b = digit[j][k];
                add[i][j] += (a + b) % 3 * p[k];
                sub[i][j] += (a + 3 - b) % 3 * p[k];
            }
}
int scalar(int q, int x) {
    int a = 0;
    for (auto [j, k] : dots) {
        a += (q % 3) * digit[x][j] * digit[x][k];
        q /= 3;
    }
    return a % 3;
}
struct Info {
    Form q;
    int r;
    Values value{};
    int E = 0;
    bool regular = false;
    Row derivative[81]{};
    Info(Form a, int k) : q(a), r(k) {
        for (int x = 0; x < 81; ++x)
            for (int i = 0; i < r; ++i)
                value[x] += scalar(q[i], x) * p[i];
        for (int x = 0; x < 81; ++x) {
            int count = 0;
            for (int y = 0; y < 81; ++y)
                count += value[add[x][y]] == add[value[x]][value[y]];
            E += count;
            if (count == 1)
                regular = true;
            for (int j = 0; j < 4; ++j) {
                int y = p[j];
                int v = sub[value[add[x][y]]][add[value[x]][value[y]]];
                for (int i = 0; i < r; ++i)
                    derivative[x][4 * i + j] = digit[v][i];
            }
        }
    }
};
// A row is a vector of four base-three digits. Precompute the determinant
// along the last two rows. The paired column sets give complementary minors.
using Six = array<int, 6>;
Six wedge[81][81];
void prepare() {
    for (int i = 0; i < 81; ++i)
        for (int j = 0; j < 81; ++j) {
            int n = 0;
            for (int a = 0; a < 4; ++a)
                for (int b = a + 1; b < 4; ++b)
                    wedge[i][j][n++] =
                        (6 + digit[i][a] * digit[j][b] - digit[i][b] * digit[j][a]) % 3;
        }
}
int det(const Form &m) {
    auto &a = wedge[m[0]][m[1]];
    auto &b = wedge[m[2]][m[3]];
    return (9 + a[0] * b[5] - a[1] * b[4] + a[2] * b[3] + a[3] * b[2] - a[4] * b[1] + a[5] * b[0]) %
           3;
}
Form matrix(const Row &a) {
    Form f{};
    for (int i = 0; i < 16; ++i)
        f[i / 4] += a[i] * p[i % 4];
    return f;
}
// Test the top determinant as a formal homogeneous quartic by expansion.
bool quartic(const Info &h) {
    if (h.regular)
        return true;
    if (h.r < 4)
        return false;
    int a[256]{};
    for (int i = 0; i < 256; ++i) {
        int word = i;
        Form m{};
        array<int, 4> order{};
        for (int j = 0; j < 4; ++j) {
            int d = word % 4;
            order[j] = d;
            word /= 4;
            m[j] = matrix(h.derivative[p[d]])[j];
        }
        sort(order.begin(), order.end());
        int index = 0;
        for (int d : order)
            index = index * 4 + d;
        a[index] += det(m);
    }
    for (int v : a)
        if (v % 3)
            return true;
    return false;
}
struct Data {
    bool full;
    Form jac[81];
    explicit Data(const Info &h) : full(quartic(h)) {
        for (int i = 0; i < 81; ++i)
            jac[i] = matrix(h.derivative[i]);
    }
};

constexpr int goals[5] = {81, 54, 36, 24, 16};
// For degrees 1, 2 and 3 evaluation is injective on the homogeneous
// component. The only reductions in degree three are pure cubes.
int degree(const Data &d, const Form &l) {
    if (d.full)
        return 4;
    for (int s = 3; s > 0; --s) {
        for (int x = 1; x < 81; ++x) {
            if (x > sub[0][x])
                continue;
            const auto &a = d.jac[x];
            int t = 0;
            for (int m = 1; m < 15; ++m)
                if (__builtin_popcount(m) == s) {
                    Form v{};
                    for (int j = 0; j < 4; ++j)
                        v[j] = ((m >> j) & 1) ? a[j] : l[j];
                    t += det(v);
                }
            if (t % 3)
                return s;
        }
    }
    return det(l) ? 0 : -1;
}
// The reciprocal shares are 1/n for the points in a fibre of size n.
// Each extra order costs the largest remaining share two thirds of
// its value. Use a heap of denominators, and compare exact fractions.
using Int = int64_t;
Int times(Int a, Int b) {
    assert(a > 0 && b > 0 && a <= numeric_limits<Int>::max() / b);
    return a * b;
}
int price(const Profile &f) {
    priority_queue<Int, vector<Int>, greater<Int>> heap;
    Int maximum = 1, scale = 1;
    int count = 0;
    for (int i = 1; i <= 81; ++i)
        if (f[i]) {
            for (int j = 0; j < i * f[i]; ++j)
                heap.push(i);
            count += f[i];
            maximum = i;
            scale = times(scale / gcd(scale, Int(i)), i);
        }
    assert(heap.size() == 81);
    scale = times(scale, 81);
    // The extra power of three in scale allows repeat visits to a point.
    int low = count, remaining = -1;
    Int den = scale, num = times(scale, count);
    for (;;) {
        if (remaining < 0 && maximum <= times(3, heap.top()))
            remaining = 3;
        low = min(low, int(num / den));
        if (remaining > 0 && --remaining == 0)
            return low;
        // Triple all numerators first, then subtract 2/3 of the current
        // largest one at each of 27 allocations. Double the denominator.
        num = times(num, 3);
        scale = times(scale, 3);
        den = times(den, 2);
        for (int i = 0; i < 27; ++i) {
            Int a = heap.top();
            heap.pop();
            Int b = times(3, a);
            assert(scale % b == 0);
            num -= times(2, scale / b);
            heap.push(b);
            maximum = max(maximum, b);
        }
    }
}

map<Profile, int> bounds;
int support(const Values &output) {
    Profile counts{}, freq{};
    for (auto v : output)
        ++counts[v];
    int energy = 0;
    for (auto v : counts)
        if (v) {
            energy += v * v;
            ++freq[v];
        }
    assert(energy >= 81);
    if (energy == 81)
        return 81;
    auto it = bounds.find(freq);
    if (it != bounds.end())
        return it->second;
    int a = price(freq);
    bounds.emplace(freq, a);
    return a;
}

long long examined[5], small[5], top[5];
void consider(const Info &h, const Data &d, const Values &out, Form L) {
    ++examined[h.r];
    // For a regular homogeneous part the determinant has degree four.
    if (d.full) {
        Profile counts{};
        for (auto v : out)
            ++counts[v];
        int energy = 0;
        for (auto v : counts)
            energy += v * v;
        if (energy <= 364)
            return;
    }
    int b = support(out);
    auto send = [&](char tag, int order) {
        cout << tag << ' ' << b << ' ' << order;
        for (int q : h.q)
            cout << ' ' << q;
        for (int v : L)
            cout << ' ' << v;
        cout << '\n';
    };
    if (b < 18) {
        ++small[h.r];
        send('M', -1);
    }
    // A pure linear row either vanishes or gives a triangular split.
    if (h.r < 4 || b >= 81)
        return;
    int a = degree(d, L);
    if (a >= 0 && b < goals[a]) {
        ++top[h.r];
        send('D', a);
    }
}
// Keep all 81 values up to date under one-coordinate changes of L.
void search(const Info &h, const Data &d, Form base) {
    int r = h.r;
    Values out = h.value;
    Form L{};
    Space s;
    for (int j = 0; j < 4; ++j)
        s.insert(h.derivative[p[j]]);
    for (int i = r; i < 4; ++i) {
        L[i] = base[i - r];
        for (int x = 0; x < 81; ++x)
            out[x] += p[i] * dot(L[i], x);
        for (int j = 0; j < r; ++j) {
            Row a{};
            for (int t = 0; t < 4; ++t)
                a[4 * j + t] = digit[L[i]][t];
            s.insert(a);
        }
    }
    // The span contains exactly the translations of the quadratic rows
    // and additions to them of the pure linear rows. Nonpivot entries
    // are a complement. Check elimination before using that complement.
    for (int i = 0; i < 16; ++i)
        if (s.pivot(i)) {
            assert(i < 4 * r && s.table[i][i] == 1);
            for (int j = 0; j < 16; ++j)
                if (i != j && s.pivot(j))
                    assert(s.table[i][j] == 0);
        }
    auto free = s.freeCols(4 * r);
    vector<Values> inc;
    for (int f : free) {
        Values v{};
        for (int x = 0; x < 81; ++x)
            v[x] = digit[x][f % 4] * p[f / 4];
        inc.push_back(v);
    }
    auto rec = [&](auto &self, int count) -> void {
        if (count == 0) {
            consider(h, d, out, L);
            return;
        }
        int f = free[count - 1], place = p[f % 4];
        auto &v = inc[count - 1];
        for (int t = 0; t < 3; ++t) {
            self(self, count - 1);
            for (int x = 0; x < 81; ++x)
                out[x] = add[out[x]][v[x]];
            L[f / 4] = add[L[f / 4]][place];
        }
    };
    rec(rec, int(free.size()));
}

} // namespace scan
int main() {
    using namespace scan;
    init();
    prepare();
    int r;
    int seen[5]{};
    vector<Form> b[5];
    for (int i = 0; i < 5; ++i)
        b[i] = linearRows(4 - i);
    while (cin >> r) {
        assert(0 <= r && r <= 4);
        ++seen[r];
        Form q{};
        for (int i = 0; i < r; ++i) {
            cin >> q[i];
            assert(cin && q[i] > 0 && q[i] < 59049);
        }
        Info h(q, r);
        if (h.regular && h.E <= 364)
            continue;
        Data d(h);
        for (auto a : b[r])
            search(h, d, a);
    }
    const int expected[] = {1, 6, 62, 2161, 44640};
    for (int i = 0; i < 5; ++i) {
        assert(seen[i] == expected[i]);
        cerr << i << ' ' << seen[i] << ' ' << examined[i] << ' ' << small[i] << ' ' << top[i]
             << endl;
    }
    for (auto &[f, n] : bounds) {
        cout << "P " << n;
        for (int i = 1; i <= 81; ++i)
            for (int j = 0; j < f[i]; ++j)
                cout << ' ' << i;
        cout << '\n';
    }
    cerr << "profiles " << bounds.size() << endl;
}
