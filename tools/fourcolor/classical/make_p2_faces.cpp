// Simultaneous side assignments for one physical triangle in a disk.
// A bit of a side is one if the corresponding binary coordinate is
// unchanged along it. In a row the three bits occupy different sides.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>

using Mask = std::uint64_t;
using Row = std::array<int, 3>;
using namespace std;

struct Search {
    Mask active = 0, port[6], links[62] = {};
    vector<int> partner[62];
    vector<Mask> sides;
    unordered_map<Mask, int> id;
    vector<Row> faces;

    int side(Mask m) {
        auto [p, fresh] = id.emplace(m, int(sides.size()));
        if (fresh) sides.push_back(m);
        return p->second;
    }

    // Fix one of the two companions of x in each row through x.
    // On a side crossed by x read the changes of these companions,
    // relative to the first companion. On an open track the reading is
    // that of one rim port. On a closed track the reading is that of
    // the reference port used to normalize the closed-track choices.
    bool possible(int x, Mask m) const {
        auto &q = partner[x];
        for (auto v : port) {
            if (v >> x & 1) continue;
            const Mask diff = m ^ v;
            bool ok = true;
            for (int i : q) {
                if (((diff >> i) ^ (diff >> q[0])) & 1) { ok = false; break; }
            }
            if (ok) return true;
        }
        return false;
    }

    void colour(Mask left, Mask a, Mask b, Mask c) {
        if (!left) {
            // With one or two tracks every relative reading is possible.
            for (int i = 54; i < 58; ++i)
                if (!possible(i, (a >> i & 1) ? b : a)) return;
            faces.push_back({side(a), side(b), side(c)});
            return;
        }
        int v = -1, best = 31;
        for (Mask l = left; l; l &= l - 1) {
            int i = __builtin_ctzll(l);
            Mask u = links[i];
            int options = int(!(u & a)) + int(!(u & b)) + int(!(u & c));
            if (!options) return;
            int cost = 10*options - int(partner[i].size());
            if (cost < best) { best = cost; v = i; if (cost <= 6) break; }
        }
        const Mask bit = Mask(1) << v;
        if (!(links[v] & a)) colour(left ^ bit, a | bit, b, c);
        if (!(links[v] & b)) colour(left ^ bit, a, b | bit, c);
        if (!(links[v] & c)) colour(left ^ bit, a, b, c | bit);
    }

    void run(const array<Row,36> &rows) {
        for (auto r : rows) for (int j = 0; j < 3; ++j) {
            const int v = r[j];
            active |= Mask(1) << v;
            partner[v].push_back(r[(j+1)%3]);
            for (int w : r) if (v != w) links[v] |= Mask(1) << w;
        }
        for (Mask &m : port) { m &= active; side(m); }
        assert(sides.size() == 6);
        auto [x,y,z] = rows[0];
        Mask a = Mask(1) << x, b = Mask(1) << y, c = Mask(1) << z;
        colour(active ^ a ^ b ^ c, a, b, c);
        for (Mask v : sides) cout << v << ' ';
        cout << '\n';
        for (auto [i,j,k] : faces) cout << i << ' ' << j << ' ' << k << ' ';
        cout << '\n';
    }
};

int main() {
    ios::sync_with_stdio(false);
    for (;;) {
        Search s;
        if (!(cin >> s.port[0])) return cin.eof() ? 0 : 1;
        for (int i = 1; i < 6; ++i) cin >> s.port[i];
        array<Row,36> rows;
        for (auto &r : rows) for (int &v : r)
            if (!(cin >> v) || v < 0 || v >= 62) return 1;
        s.run(rows);
    }
}
