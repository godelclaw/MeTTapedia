// Check a compressed list of six-site supports. Each line starts with
// a shift, followed by 23 (word, sixteen times coefficient) pairs.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error "Run with assertions enabled."
#endif
using namespace std;
using Row = array<pair<int, int>, 23>;
using Support = array<int, 23>;
const int power[] = {1, 3, 9, 27, 81, 243};

// The nonempty monomial coefficients determine all nonconstant word
// coefficients, regardless of the shift. A full column rank witness modulo
// 1009 suffices for this one-sided implication over the rationals.
void check_rank(const Row &r) {
    constexpr int p = 1009;
    int vectors[23][64] = {}, pivot[64] = {}, used = 0;
    for (auto [w, a] : r)
        if (w) {
            int *v = vectors[used];
            v[0] = 1;
            for (int j = 0; j < 6; ++j) {
                int d = w / power[j] % 3;
                for (int i = 0; i < (1 << j); ++i)
                    v[(1 << j) + i] = v[i] * (d == 2 ? p - 1 : d) % p;
            }
            int j = 1;
            while (j < 64) {
                if (v[j]) {
                    if (!pivot[j])
                        break;
                    int *u = vectors[pivot[j] - 1];
                    int x = v[j];
                    for (int l = j; l < 64; ++l)
                        v[l] = (v[l] * u[j] + p * p - x * u[l]) % p;
                }
                ++j;
            }
            assert(j < 64);
            pivot[j] = ++used;
        }
}

int main() {
    vector<Row> reps;

    int c;
    int types[2] = {};
    while (cin >> c) {
        Row r;
        for (auto &[w, a] : r) {
            cin >> w >> a;
            assert(cin && 0 <= w && w < 729 && a && -160 <= a && a <= 160);
        }
        assert(c == 0 || c == 5 || c == -5 || c == 7 || c == -7 || c == 9 || c == -9);
        assert(is_sorted(r.begin(), r.end()));
        check_rank(r);
        // Check the given identity by evaluation at all sign vectors.
        for (int x = 0; x < 64; ++x) {
            int parity = 1, total = 0;
            for (int i = 0; i < 6; ++i)
                if (x >> i & 1)
                    parity = -parity;
            for (auto [w, a] : r) {
                for (int i = 0; i < 6; ++i) {
                    int z = w / power[i] % 3;
                    if (z)
                        a *= ((x >> i & 1) == (z == 2)) ? 2 : 0;
                }
                total += a;
            }
            assert(total == 16 * (parity + c));
        }
        assert((c == 0) == (r[0].first == 0));
        // Width data for the alternative seven-site incidence proof.
        // Width and the presence of the constant word are orbit invariants.
        int counts[7] = {};
        for (auto [w, a] : r) {
            int width = 0;
            for (int j = 0; j < 6; ++j)
                width += (w / power[j] % 3 != 0);
            ++counts[width];
        }
        assert(!counts[4] && !counts[5]);
        assert((counts[6] == 8 && counts[3] == 8) ||
               (counts[6] == 16 && counts[3] == 0));
        ++types[counts[6] == 16];
        reps.push_back(r);
    }
    assert(cin.eof() && reps.size() == 50);
    assert(types[0] == 47 && types[1] == 3);
    cerr << "Width profiles (8,8) and (16,0): " << types[0] << " " << types[1] << endl;
    set<Support> catalogue;
    int allNeg = 0, allDouble = 0;
    int paraNeg = 0, paraDouble = 0;
    vector<array<int, 729>> lookup(reps.size());
    for (size_t i = 0; i < reps.size(); ++i)
        for (auto [w, a] : reps[i])
            lookup[i][w] = a;
    array<int, 6> perm = {0, 1, 2, 3, 4, 5};
    do {
        for (int flip = 0; flip < 64; ++flip) {
            int sign = 1;
            for (int j = 0; j < 6; ++j)
                if (flip >> j & 1)
                    sign = -sign;
            int p[729] = {};
            for (int w = 0; w < 729; ++w)
                for (int j = 0; j < 6; ++j) {
                    int z = w / power[j] % 3;
                    if (z && (flip >> j & 1))
                        z = 3 - z;
                    p[w] += z * power[perm[j]];
                }
            for (size_t j = 0; j < reps.size(); ++j) {
                Support s;
                Row v;
                for (int k = 0; k < 23; ++k) {
                    auto [w, a] = reps[j][k];
                    s[k] = p[w];
                    v[k] = {p[w], a * sign};
                }
                sort(s.begin(), s.end());
                assert(adjacent_find(s.begin(), s.end()) == s.end());
                if (!catalogue.insert(s).second)
                    continue;
                // The constant word counts as an automatic match.
                // No compatibility of the shifts is required in this upper bound.
                for (size_t i = 0; i < reps.size(); ++i) {
                    int neg = 0, dbl = 0;
                    for (auto [w, y] : v) {
                        int x = lookup[i][w];
                        if (!x)
                            continue;
                        neg += (!w || x == -y);
                        dbl += (!w || x == 2 * y);
                    }
                    allNeg = max(allNeg, neg);
                    allDouble = max(allDouble, dbl);
                    if (!s[0] && !reps[i][0].first) {
                        paraNeg = max(paraNeg, neg);
                        paraDouble = max(paraDouble, dbl);
                    }
                }
            }
        }
    } while (next_permutation(perm.begin(), perm.end()));
    cerr << "catalogue " << catalogue.size() << " all " << allNeg << " " << allDouble
         << " zero " << paraNeg << " " << paraDouble << endl;
    assert(catalogue.size() == 600240);
    assert(allNeg == 10 && allDouble == 9 && paraNeg == 9 && paraDouble == 9);
    for (const Support &s : catalogue) {
        for (int j = 0; j < 23; ++j)
            cout << (j ? " " : "") << s[j];
        cout << '\n';
    }
    return cout.flush() ? 0 : 1;
}
