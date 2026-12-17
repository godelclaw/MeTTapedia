// Exhaustive rational span search for parity plus a shift outside {-3,-1,1,3}.
// Compile with a C++17 compiler supporting __uint128_t. See README for the proof.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error "Run the catalogue checks with assertions enabled."
#endif

using namespace std;
using Word = uint16_t;
using List = vector<Word>;
using U = uint64_t;
const int pw[] = {1, 3, 9, 27, 81, 243, 729, 2187};
// Expected minima, verified in increasing dimension before they are used.
const int floor_size[] = {0, 0, 0, 5, 9, 14, 23};
// Symbols 0,1,2 encode 0,+1,-1. Site zero is the least significant trit.
int digit(int w, int i) { return w / pw[i] % 3; }
int drop(int w, int i) { return w % pw[i] + pw[i] * (w / pw[i + 1]); }
int put(int w, int i, int d) { return w % pw[i] + pw[i] * (d + 3 * (w / pw[i])); }

// An additive multiset hash using the SplitMix64 finalizer. Every join
// compares full lists before using a match.
U mix(U w) {
    w ^= w >> 30;
    w *= 0xbf58476d1ce4e5b9ULL;
    w ^= w >> 27;
    w *= 0x94d049bb133111ebULL;
    return w ^ (w >> 31);
}
U wh(int w) { return mix(71233 + w); }
struct Hash {
    U operator()(const List &a) const {
        U h = 0;
        for (auto w : a)
            h += wh(w);
        return h;
    }
};
using Family = unordered_set<List, Hash>;
constexpr U P = (U(1) << 61) - 1;
U mul(U a, U b) {
    __uint128_t v = __uint128_t(a) * b;
    U x = (v & P) + (v >> 61);
    return x >= P ? x - P : x;
}
U diff(U a, U b) { return a >= b ? a - b : P + a - b; }

// Columns in the multilinear monomial basis. The Hadamard bound in
// the README makes all relevant rank tests exact over this prime.
struct Rank {
    int n;
    U v[729][64]{};
    Rank(int dim) : n(dim) {
        for (int w = 0; w < pw[n]; ++w) {
            v[w][0] = 1;
            for (int j = 0; j < n; ++j)
                for (int b = 0; b < (1 << j); ++b) {
                    int t = digit(w, j);
                    v[w][b + (1 << j)] = t == 0 ? 0 : t == 1 ? v[w][b] : diff(0, v[w][b]);
                }
        }
    }
    // Eliminate in the order 1, ..., d-2, d-1, 0. A pivot in d-1 gives
    // chi plus a fixed shift. A residual in row 0 makes the shift free.
    bool spans(const List &s) const {
        U b[25][64];
        int pivot[64], d = 1 << n, r = 0;
        fill(pivot, pivot + d, -1);
        bool works = false, canShift = false;
        for (int w : s) {
            U *a = b[r];
            copy(v[w], v[w] + d, a);
            int j = 1;
            for (; j < d; ++j)
                if (a[j]) {
                    if (pivot[j] < 0) {
                        if (j == d - 1) {
                            works = true;
                            U x = a[j], y = (3 * x) % P;
                            if (canShift ||
                                (a[0] != x && a[0] != P - x && a[0] != y && a[0] != P - y))
                                return true;
                        }
                        pivot[j] = r++;
                        break;
                    }
                    U *c = b[pivot[j]];
                    U t = a[j], u = c[j];
                    a[0] = diff(mul(u, a[0]), mul(t, c[0]));
                    for (int l = j + 1; l < d; ++l)
                        a[l] = diff(mul(u, a[l]), mul(t, c[l]));
                }
            if (j == d && a[0]) {
                canShift = true;
                if (works)
                    return true;
            }
        }
        return false;
    }
};

// Negating sites and exchanging adjacent sites generate all signed permutations.
Family orbit(List s, int n) {
    Family seen;
    seen.insert(s);
    vector<List> todo = {s};
    while (!todo.empty()) {
        List x = move(todo.back());
        todo.pop_back();
        for (int i = 0; i < 2 * n - 1; ++i) {
            List y = x;
            for (auto &w : y) {
                if (i < n) {
                    int d = digit(w, i);
                    if (d)
                        w += (d == 1 ? 1 : -1) * pw[i];
                } else {
                    int j = i - n;
                    w += (digit(w, j) - digit(w, j + 1)) * 2 * pw[j];
                }
            }
            sort(y.begin(), y.end());
            if (seen.insert(y).second)
                todo.push_back(y);
        }
    }
    return seen;
}

Family base3() {
    Rank r(3);
    Family sol;
    List s;
    function<void(int)> f = [&](int w) {
        if (r.spans(s))
            sol.insert(s);
        if (s.size() < 6)
            for (int i = w; i < 27; ++i) {
                s.push_back(i);
                f(i + 1);
                s.pop_back();
            }
    };
    f(0);
    return sol;
}
void describe(const Family &f) {
    map<int, int> c;
    for (auto &s : f)
        c[s.size()]++;
    for (auto [k, t] : c)
        cerr << " size " << k << " count " << t;
    cerr << endl;
}

struct Search {
    int n, N, mx, a[8]{}, num[8][3]{};
    Rank rank;
    vector<List> projections;
    vector<int> reps;
    vector<unordered_multimap<U, int>> idx[7];
    Family solutions;
    U tested = 0;
    List s;
    // A projection may have one extra word beyond the previous minimum.
    // If two words coincide, the distinct words must already be a minimum set.
    Search(int dimension, const Family &prev) : n(dimension), rank(n) {
        Family all = prev;
        for (auto &x : prev)
            if (int(x.size()) == floor_size[n - 1]) {
                for (int w : x) {
                    List y = x;
                    y.insert(lower_bound(y.begin(), y.end(), w), w);
                    all.insert(y);
                }
            }
        Family seen;
        for (auto &x : all) {
            if (!seen.count(x)) {
                reps.push_back(projections.size());
                for (auto &y : orbit(x, n - 1)) {
                    assert(all.count(y));
                    seen.insert(y);
                }
            }
            projections.push_back(x);
        }
        cerr << "projection orbits " << reps.size() << " of " << all.size() << endl;
        for (int i = 1; i < n; ++i)
            idx[i].resize(pw[i]);
    }
    // Index projected multisets by their part outside the prefix p.
    const unordered_multimap<U, int> &get(int k, int p) {
        auto &m = idx[k][p];
        if (!m.empty())
            return m;
        m.reserve(projections.size());
        for (int i = 0; i < int(projections.size()); ++i) {
            U key = 0;
            for (int w : projections[i])
                if (w % pw[k] != p)
                    key += wh(w);
            m.emplace(key, i);
        }
        return m;
    }
    void add(int w, int d) {
        if (d > 0)
            s.push_back(w);
        else {
            assert(s.back() == w);
            s.pop_back();
        }
        for (int j = 0; j < n; ++j)
            num[j][digit(w, j)] += d;
    }
    // Only the word p can still be missing.
    void check(int p) {
        if (int(s.size()) < N - 1 || int(s.size()) > N)
            return;
        bool last = int(s.size()) < N;
        if (last)
            add(p, 1);
        bool ok = true;
        for (int j = 0; j < n; ++j)
            for (int z = 0; z < 3; ++z)
                if (num[j][z] > num[j][a[j]] || num[j][z] > mx)
                    ok = false;
        if (ok) {
            ++tested;
            if (rank.spans(s)) {
                List v = s;
                sort(v.begin(), v.end());
                assert(adjacent_find(v.begin(), v.end()) == v.end());
                if (!solutions.count(v)) {
                    for (auto &y : orbit(v, n))
                        solutions.insert(y);
                }
            }
        }
        if (last)
            add(p, -1);
    }
    // A repeated word has both possible lifts. A singleton has a binary choice.
    void lift(int k, int p, const List &todo, int t) {
        if (t == int(todo.size())) {
            step(k + 1, p + pw[k] * a[k]);
            return;
        }
        int w = todo[t], z = (a[k] + 1) % 3, u = (a[k] + 2) % 3;
        if (t + 1 < int(todo.size()) && todo[t + 1] == w) {
            int x = put(w, k, z), y = put(w, k, u);
            add(x, 1);
            add(y, 1);
            lift(k, p, todo, t + 2);
            add(y, -1);
            add(x, -1);
            return;
        }
        for (int b : {z, u})
            if (num[k][b] < mx) {
                int x = put(w, k, b);
                add(x, 1);
                lift(k, p, todo, t + 1);
                add(x, -1);
            }
    }
    // s contains exactly the words differing somewhere from the first k
    // chosen most frequent symbols. All unseen words have prefix p.
    void step(int k, int p) {

        if (k == n) {
            check(p);
            return;
        }
        int left = N - int(s.size());
        if (left < 0 || left > pw[n - k])
            return;
        for (int j = 0; j < k; ++j) {
            int c = num[j][a[j]] + left;
            if (c > mx || c < (N + 2) / 3)
                return;
            for (int z = 0; z < 3; ++z)
                if (num[j][z] > c)
                    return;
        }
        for (int j = k; j < n; ++j)
            for (int z = 0; z < 3; ++z)
                if (num[j][z] > mx)
                    return;
        const auto &m = get(k, p);
        if (k <= 3) {
            // Every remaining deletion has to agree on the discovered words.
            for (int j = k + 1; j < n; ++j) {
                bool possible = false;
                for (int b = 0; b < 3; ++b)
                    if (num[j][b] + left >= (N + 2) / 3) {
                        U h = 0;
                        for (int w : s)
                            if (digit(w, j) != b)
                                h += wh(drop(w, j));
                        if (m.find(h) != m.end()) {
                            possible = true;
                            break;
                        }
                    }
                if (!possible)
                    return;
            }
        }
        for (int b = 0; b < 3; ++b) {
            if (num[k][b] + left < (N + 2) / 3)
                continue;
            U key = 0;
            List part;
            for (int w : s)
                if (digit(w, k) != b) {
                    int v = drop(w, k);
                    part.push_back(v);
                    key += wh(v);
                }
            sort(part.begin(), part.end());
            auto range = m.equal_range(key);
            for (auto it = range.first; it != range.second; ++it) {
                const auto &row = projections[it->second];
                int c = N - int(row.size());
                if (c > mx || c < (N + 2) / 3 || c < num[k][b])
                    continue;
                int t = 0;
                List rest;
                for (int w : row) {
                    if (w % pw[k] == p)
                        rest.push_back(w);
                    else if (t < int(part.size()) && part[t] == w)
                        ++t;
                    else {
                        t = -1;
                        break;
                    }
                }
                if (t != int(part.size()) || int(rest.size()) > left)
                    continue;
                if (left - int(rest.size()) > pw[n - k - 1])
                    continue;
                // All future site counts contributed by rest are independent
                // of the choices of its new digit. Reject overflow just once.
                bool possible = true;
                for (int j = k + 1; j < n && possible; ++j) {
                    int counts[3] = {num[j][0], num[j][1], num[j][2]};
                    for (int w : rest)
                        if (++counts[digit(w, j - 1)] > mx) {
                            possible = false;
                            break;
                        }
                }
                if (possible) {
                    a[k] = b;
                    lift(k, p, rest, 0);
                }
            }
        }
    }
    // Put a globally most frequent symbol at the first site. A sign flip
    // makes it 0 or +1. The other sites are still freely signed and permuted.
    void run(int size) {
        N = size;
        tested = 0;
        int ctr = 0;
        for (int j : reps) {
            const auto &row = projections[j];
            mx = N - int(row.size());
            if (mx < (N + 2) / 3)
                continue;
            for (int b : {0, 1}) {
                a[0] = b;
                lift(0, 0, row, 0);
            }
            if (++ctr % 100 == 0)
                cerr << "processed " << ctr << " initial orbits" << endl;
        }
        cerr << n << "/" << N << " span tests " << tested << endl;
    }
};

int main(int argc, char **argv) {
    const bool five = argc == 2 && string(argv[1]) == "--five";
    const bool four = argc == 2 && string(argv[1]) == "--four";
    if (argc != 1 && !five && !four) {
        cerr << "usage: catalogue [--four|--five]\n";
        return 2;
    }
    // Lucas-Lehmer check for the Mersenne prime with prime exponent 61.
    U x = 4;
    for (int j = 0; j < 59; ++j)
        x = diff(mul(x, x), 2);
    assert(x == 0);
    Family supports = base3();
    describe(supports);
    for (int n = 3; n <= (four ? 4 : five ? 5 : 6); ++n) {
        if (n > 3) {
            Search search(n, supports);
            for (int k = (3 * floor_size[n - 1] + 1) / 2; k <= floor_size[n] + int(!four && !five && n < 6);
                 ++k)
                search.run(k);
            supports = move(search.solutions);
            describe(supports);
        }
        assert(!supports.empty());
        size_t least = 100;
        for (auto &row : supports)
            least = min(least, row.size());
        assert(int(least) == floor_size[n]);
    }
    vector<List> result(supports.begin(), supports.end());
    sort(result.begin(), result.end());
    for (const List &row : result) {
        for (size_t i = 0; i < row.size(); ++i)
            cout << (i ? " " : "") << row[i];
        cout << '\n';
    }
    return cout.flush() ? 0 : 1;
}
