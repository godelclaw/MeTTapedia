// Existence of a cyclic word with six independently coloured pins.
// This finite check stands apart from the Micromath joins for equal spacing.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Triple = std::array<int, 3>;
using Gaps = std::array<int, 6>;
using Word = std::vector<int>;

void require(bool b) {
    if (!b) throw std::runtime_error("invalid helix witness");
}

int wrap(int x, int n) { return (x % n + n) % n; }

struct Layout {
    int k = 0;
    Triple a{}, b{};
    Word joins;

    Layout(const std::string &order, const Gaps &g) {
        int i = 0, j = 0;
        for (int h = 0; h < 6; ++h) {
            if (order[h] == 'A') a[i++] = k;
            else b[j++] = k;
            if (g[h] >= 7) joins.push_back(k + 4);
            k += g[h];
        }
        require(i == 3 && j == 3);
    }

    bool valid() const {
        if (k < 15 || k % 2 == 0) return false;
        for (auto p : {a, b}) for (int i = 0; i < 3; ++i) {
            int span = wrap(p[(i + 1) % 3] - p[i], k);
            if (span < 5 || span % 2 == 0) return false;
        }
        return true;
    }
};

// Read back an actual circular word, directly from the two sets of pins.
// Looking forward from A_i we meet the odd-distance fan of A_(i+1)
// at even positive displacements, and similarly in reverse at the other end.
void verify(const Layout &l, const Word &w, const Triple &a, const Triple &b) {
    require(l.valid() && int(w.size()) == l.k);
    auto at = [&](int x) { return w[wrap(x, l.k)]; };
    for (int i = 0; i < l.k; ++i)
        require(0 <= w[i] && w[i] < 4 && w[i] != at(i+1) && w[i] != at(i+2));
    for (int i = 0; i < 3; ++i) {
        int j = (i + 1) % 3;
        require(a[i] != a[j] && b[i] != b[j]);
        require(a[i] != at(l.a[i]+2) && b[j] != at(l.b[j]-2));
        int d = wrap(l.a[j] - l.a[i], l.k);
        int e = wrap(l.b[j] - l.b[i], l.k);
        for (int t = 2; t <= d+1; t += 2) require(a[j] != at(l.a[i]+t));
        for (int t = 2; t <= e+1; t += 2) require(b[i] != at(l.b[j]-t));
    }
}

struct Search {
    const Layout &l;
    const int k;
    Word banned, join, w, bridge;

    explicit Search(const Layout &layout) :
        l(layout), k(l.k), banned(k), join(k), w(k), bridge(k) {
        for (int j : l.joins) join[j] = 1;
    }

    void masks(const Triple &p, const Triple &colours, int sign) {
        for (int i = 0; i < 3; ++i) {
            int x = p[i], colour = 1 << colours[i];
            int end = p[(i+sign+3) % 3];
            int span = wrap((end - x)*sign, k);
            for (int t : {-2, -1}) banned[wrap(x + sign*t, k)] |= colour;
            for (int t = 1; t < span; t += 2) banned[wrap(x + sign*t, k)] |= colour;
        }
    }

    // After positions j-1,j carrying u,v insert c,d,u,v. The allowed
    // colours on the interior of a gap repeat every two positions.
    bool extend(int j, int u, int v) {
        if (!join[j]) return true;
        for (int c = 0; c < 4; ++c) {
            if (u == c || v == c || (banned[j-1] & (1 << c))) continue;
            int d = 6 - u - v - c;
            if (!(banned[j] & (1 << d))) {
                bridge[j] = c;
                return true;
            }
        }
        return false;
    }

    // A continuation depends on the first two and last two letters.
    // Failed suffixes may be forgotten after changing the initial pair.
    bool follow(int j, Word &failed) {
        if (j == k) return w[k-1] != w[0] && w[k-1] != w[1] && w[k-2] != w[0];
        int key = 16*j + 4*w[j-2] + w[j-1];
        if (failed[key]) return false;
        for (int c = 0; c < 4; ++c) {
            if ((banned[j] & (1 << c)) || c == w[j-2] || c == w[j-1]) continue;
            if (!extend(j, w[j-1], c)) continue;
            w[j] = c;
            if (follow(j+1, failed)) return true;
        }
        failed[key] = 1;
        return false;
    }

    bool find(const Triple &a, const Triple &b, bool fix) {
        std::fill(banned.begin(), banned.end(), 0);
        masks(l.a, a, -1);
        masks(l.b, b, 1);
        if (fix) for (int i = 0; i < 3; ++i) {
            banned[l.a[i] % k] |= 15 ^ (1 << a[i]);
            banned[l.b[i] % k] |= 15 ^ (1 << b[i]);
        }
        for (int u = 0; u < 4; ++u) for (int v = 0; v < 4; ++v) {
            if (u == v || (banned[0] & (1 << u)) || (banned[1] & (1 << v))) continue;
            w[0] = u;
            w[1] = v;
            Word failed(k*16);
            if (follow(2, failed)) return true;
        }
        return false;
    }

    bool solve(const std::string &order, const Gaps &g, bool fix = false) {
        Triple a = {0, 1, 2};
        std::array<int, 4> names = {0, 1, 2, 3};
        do {
            Triple b = {names[0], names[1], names[2]};
            if (!find(a, b, fix)) continue;
            verify(l, w, a, b);
            Word longer;
            for (int j = 0; j < k; ++j) {
                longer.push_back(w[j]);
                if (!join[j]) continue;
                int u = w[j-1], v = w[j], c = bridge[j], d = 6-u-v-c;
                require(c != u && c != v);
                longer.insert(longer.end(), {c, d, u, v});
            }
            Gaps next = g;
            for (int &t : next) if (t >= 7) t += 4;
            verify(Layout(order, next), longer, a, b);
            return true;
        } while (std::next_permutation(names.begin(), names.end()));
        return false;
    }
};

int all(const std::string &order, Gaps &g, int index = 0) {
    if (index == 6) {
        Layout l(order, g);
        if (!l.valid()) return 0;
        require(Search(l).solve(order, g));
        return 1;
    }
    int count = 0;
    for (int i = 0; i <= 10; ++i) {
        g[index] = i;
        count += all(order, g, index+1);
    }
    return count;
}

int main() {
    // At k = 17, folding the pins onto the word itself can fail.
    const std::string order = "AABABB";
    Gaps g{5, 0, 5, 0, 5, 2};
    Layout l(order, g);
    require(l.valid() && l.joins.empty() && !Search(l).solve(order, g, true));
    require(Search(l).solve(order, g));
    int total = 0;
    for (auto s : {"AAABBB", "AABABB", "AABBAB", "ABABAB"}) {
        int count = all(s, g);
        std::cout << s << " " << count << "\n";
        total += count;
    }
    std::cout << "Total " << total << "\n";
}
