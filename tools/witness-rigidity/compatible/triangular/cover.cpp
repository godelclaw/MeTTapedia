// Cover spaces of quadrics in four variables over F_3 by invertible substitutions.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#ifdef NDEBUG
#error "Run with assertions enabled"
#endif
#include <vector>

using namespace std;
namespace classes {
using W = uint32_t;
constexpr W ONE = 1023;
constexpr int trits = 59049;
constexpr int pairs[10][2] = {{0, 0}, {1, 1}, {2, 2}, {3, 3}, {0, 1},
                              {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
// Bits 0..9 and 10..19 encode the two nonzero values separately.
W neg(W a) { return ((a & ONE) << 10) | (a >> 10); }
W add(W a, W b) {
    W c = a | b, n = neg(c);
    return ((a ^ b) & ~n) | neg(a & b);
}
W mul(int u, W a) { return u == 0 ? 0 : u == 1 ? a : neg(a); }
int get(W x, int i) { return ((x >> i) & 1) + 2 * ((x >> (i + 10)) & 1); }
W one(int i) { return W(1) << i; }
int first(W x) {
    assert(x);
    return __builtin_ctz((x | (x >> 10)) & ONE);
}
int pow3[11];
W nums[trits];
int code(W x) {
    int n = 0;
    for (int i = 9; i >= 0; --i)
        n = 3 * n + get(x, i);
    return n;
}
int squareIndex[4][4];
void init() {
    pow3[0] = 1;
    for (int i = 1; i <= 10; ++i)
        pow3[i] = pow3[i - 1] * 3;
    for (int i = 0; i < 10; ++i) {
        auto [a, b] = pairs[i];
        squareIndex[a][b] = squareIndex[b][a] = i;
    }
    for (int i = 0; i < trits; ++i) {
        W x = 0;
        for (int j = 0; j < 10; ++j)
            x |= mul(i / pow3[j] % 3, one(j));
        nums[i] = x;
        assert(code(x) == i && add(x, x) == neg(x) && !add(x, neg(x)));
    }
}

struct Action {
    array<W, 10> row{};
    W operator()(W q) const {
        W v = 0;
        for (W bits = q & ONE; bits; bits &= bits - 1)
            v = add(v, row[__builtin_ctz(bits)]);
        for (W bits = q >> 10; bits; bits &= bits - 1)
            v = add(v, neg(row[__builtin_ctz(bits)]));
        return v;
    }
    Action operator*(const Action &b) const {
        Action a;
        for (int i = 0; i < 10; ++i)
            a.row[i] = (*this)(b.row[i]);
        return a;
    }
    bool operator==(const Action &b) const { return row == b.row; }
};

Action id() {
    Action a;
    for (int i = 0; i < 10; ++i)
        a.row[i] = one(i);
    return a;
}

Action substitution(const array<W, 4> &vars) {
    Action a;
    for (int i = 0; i < 10; ++i) {
        auto [j, k] = pairs[i];
        for (int u = 0; u < 4; ++u)
            for (int v = 0; v < 4; ++v)
                a.row[i] = add(a.row[i],
                               mul(get(vars[j], u) * get(vars[k], v) % 3, one(squareIndex[u][v])));
    }
    return a;
}

// Independently recover the four linear forms from the ten images.
// Encode products by ordinary base-three digits before packing them.
int rootOf[trits]{};
W product[81][81]{};
int minusForm[81]{};
void prepareProducts() {
    for (int u = 0; u < 81; ++u) {
        for (int i = 0; i < 4; ++i)
            minusForm[u] += (3 - u / pow3[i] % 3) % 3 * pow3[i];
        for (int v = 0; v < 81; ++v) {
            int w = 0;
            for (int i = 0; i < 10; ++i) {
                auto [a, b] = pairs[i];
                int x = (u / pow3[a] % 3) * (v / pow3[b] % 3);
                if (a != b)
                    x += (u / pow3[b] % 3) * (v / pow3[a] % 3);
                w += x % 3 * pow3[i];
            }
            product[u][v] = nums[w];
            if (u == v)
                rootOf[w] = u;
        }
    }
}
void verify(const Action &a) {
    int t[4]{};
    for (int i = 0; i < 4; ++i) {
        t[i] = rootOf[code(a.row[i])];
        assert(t[i] != 0);
        if (i > 0 && product[t[0]][t[i]] != a.row[3 + i])
            t[i] = minusForm[t[i]];
    }
    for (int i = 0; i < 10; ++i) {
        auto [u, v] = pairs[i];
        assert(product[t[u]][t[v]] == a.row[i]);
    }
}

struct Iso {
    Action f = id(), g = id();
    Iso inverse() const { return {g, f}; }
    Iso operator*(const Iso &b) const { return {f * b.f, b.g * g}; }
};
Iso from(const array<W, 4> &x, const array<W, 4> &y) {
    Iso m{substitution(x), substitution(y)};
    assert(m.f * m.g == id() && m.g * m.f == id());
    return m;
}

struct Basis {
    W vec[10]{};
    W reduce(W a) const {
        for (int i = 0; i < 10; ++i)
            if (vec[i])
                a = add(a, neg(mul(get(a, i), vec[i])));
        return a;
    }
    void insert(W a) {
        a = reduce(a);
        int i = first(a);
        vec[i] = mul(get(a, i), a);
    }
    // Projective points indexed by leading nonzero digit (last nonzero trit).
    W point(int i) const {
        int d = 0;
        while (i >= pow3[d]) {
            i -= pow3[d];
            ++d;
        }
        W a = 0;
        for (int j = 0; j < 10; ++j)
            if (!vec[j]) {
                if (!d)
                    return a | one(j);
                a |= mul(i % 3, one(j));
                i /= 3;
                --d;
            }
        abort();
    }
    int number(W a) const {
        a = reduce(a);
        int k = 0, r = -1, t = 0;
        for (int j = 0; j < 10; ++j)
            if (!vec[j]) {
                int v = get(a, j);
                if (v) {
                    r = (pow3[t] - 1) / 2 + k;
                    if (v == 2) {
                        int w = 0;
                        for (int i = t - 1; i >= 0; --i)
                            w = 3 * w + (3 - k / pow3[i] % 3) % 3;
                        r = (pow3[t] - 1) / 2 + w;
                    }
                }
                k += v * pow3[t++];
            }
        assert(r >= 0);
        return r;
    }
};

struct DSU {
    vector<int> p;
    vector<Iso> to;
    explicit DSU(int n) : p(n, -1), to(n) {}
    int root(int i) {
        if (p[i] < 0)
            return i;
        int j = p[i], k = root(j);
        if (k != j)
            to[i] = to[j] * to[i];
        return p[i] = k;
    }
    void edge(int a, int b, Iso f) {
        int u = root(a), v = root(b);
        if (u == v)
            return;
        f = to[b] * f * to[a].inverse();
        if (p[u] < p[v]) {
            swap(u, v);
            f = f.inverse();
        }
        to[u] = f;
        p[v] += p[u];
        p[u] = v;
    }
};
struct Space {
    Basis basis;
    int parent = -1;
    W last = 0;
    vector<Iso> sym;
};

struct Level {
    int width = 0;
    vector<Space> reps;
    vector<int> canonical;
    vector<Iso> transport;
};

vector<Iso> initial() {
    return {from({2, 4, 8, 1}, {8, 1, 2, 4}), from({3, 2, 4, 8}, {add(1, neg(2)), 2, 4, 8}),
            from({neg(1), 2, 4, 8}, {neg(1), 2, 4, 8})};
}

// Given one representative per class at the previous level, every
// larger space is covered by adding a point of the quotient. Join two
// such extensions only with an explicit invertible substitution.
Level next(int k, const Level &prev, const Level &below) {
    Level a;
    a.width = (pow3[11 - k] - 1) / 2;
    int n = a.width * int(prev.reps.size());
    cerr << "level " << k << " extensions " << n << endl;
    DSU d(n);
    auto edges = [&](int i, auto send) {
        int j = i / a.width;
        const auto &b = prev.reps[j];
        W u = b.basis.point(i % a.width);
        assert(b.basis.number(u) == i % a.width);
        for (const auto &g : b.sym)
            send(j * a.width + b.basis.number(g.f(u)), g);
        if (k == 1)
            return;
        // Replace the last old generator v by u+t*v, leaving a face of
        // dimension k-2 unchanged. Transport the resulting face back.
        const Basis &base = below.reps[b.parent].basis;
        for (int t = 0; t < 3; ++t) {
            int h = b.parent * prev.width + base.number(add(u, mul(t, b.last)));
            const Iso &g = prev.transport[h];
            int l = prev.canonical[h];
            send(l * a.width + prev.reps[l].basis.number(g.f(b.last)), g);
        }
    };
    for (int i = 0; i < n; ++i)
        edges(i, [&](int j, Iso f) { d.edge(i, j, f); });
    a.canonical.resize(n);
    for (int i = 0; i < n; ++i)
        if (d.root(i) == i) {
            int j = i / a.width;
            Space s{prev.reps[j].basis, j, 0, {}};
            s.last = s.basis.point(i % a.width);
            s.basis.insert(s.last);
            a.canonical[i] = int(a.reps.size());
            a.reps.push_back(s);
        }
    for (int i = 0; i < n; ++i)
        a.canonical[i] = a.canonical[d.root(i)];
    cerr << "level " << k << " spaces " << a.reps.size() << endl;
    {
        for (int i = 0; i < n; ++i) {
            auto &s = a.reps[a.canonical[i]];
            const auto &b = prev.reps[i / a.width].basis;
            const auto &g = d.to[i];
            assert(g.f * g.g == id());
            verify(g.f);
            for (W v : b.vec)
                if (v)
                    assert(!s.basis.reduce(g.f(v)));
            assert(!s.basis.reduce(g.f(b.point(i % a.width))));
            if (k == 4 || s.sym.size() >= 12)
                continue;
            edges(i, [&](int j, const Iso &u) {
                if (s.sym.size() >= 12)
                    return;
                Iso h = d.to[j] * u * g.inverse();
                if (h.f == id())
                    return;
                for (auto &t : s.sym)
                    if (h.f == t.f)
                        return;
                for (W v : s.basis.vec)
                    if (v)
                        assert(!s.basis.reduce(h.f(v)));
                s.sym.push_back(h);
            });
        }
        a.transport = move(d.to);
    }
    return a;
}
void print(const Level &a, int k) {
    for (auto &s : a.reps) {
        cout << k;
        for (W v : s.basis.vec)
            if (v)
                cout << ' ' << code(v);
        cout << '\n';
    }
    cout.flush();
}
} // namespace classes
int main() {
    using namespace classes;
    init();
    prepareProducts();
    Level current, below;
    current.reps.resize(1);
    current.reps[0].sym = initial();
    print(current, 0);
    const int expected[] = {1, 6, 62, 2161, 44640};
    for (int k = 1; k <= 4; ++k) {
        Level a = next(k, current, below);
        assert(int(a.reps.size()) == expected[k]);
        print(a, k);
        below = move(current);
        current = move(a);
    }
}
