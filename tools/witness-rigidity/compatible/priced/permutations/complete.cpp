// Enumerate all assignments to the four input symbols on an allowed family
// of binary layers. Bit 4*i+j refers to cell (i,j).
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using Mask = unsigned;
using Partition = std::array<Mask, 4>;
constexpr Mask all = 65535;
bool allowed[all+1];
std::vector<Mask> layers;
std::uint64_t pairs = 0, solutions = 0;
using Key = std::tuple<Mask, int, bool>;
std::map<Key, std::string> witness;

void record(const Partition& a, const Partition& b, const Partition& c,
            const Partition& d, Mask sign) {
    ++solutions;
    int count = 0;
    bool distinct = true;
    std::string labels;
    for (unsigned i = 0; i < 16; ++i) {
        Mask same = all;
        for (auto part : {&a, &b, &c, &d}) {
            unsigned j = 0;
            while (j < 4 && !(((*part)[j] >> i) & 1)) ++j;
            if (j == 4) throw std::logic_error("incomplete partition");
            same &= (*part)[j];
            labels += char('1' + j);
        }
        if (!(same & ((1u << i) - 1))) ++count;
        Mask cross = (15u << (4 * (i / 4))) | (0x1111u << (i % 4));
        if ((same & cross) != (1u << i)) distinct = false;
    }
    witness.try_emplace({sign, count, distinct}, labels);
}

bool compatible(const Partition& a, const Partition& b) {
    return !((a[0]&b[0]) | (a[1]&b[1]) | (a[2]&b[2]) | (a[3]&b[3]));
}

// Given a normalized sign template and a positive corner there are 64
// actual sign patterns. Each has a unique completion of two distinct images.
void by_sign(const std::vector<Partition>& first, Mask target) {
    Mask signs[64];
    for (unsigned s = 0; s < 64; ++s) {
        signs[s] = target;
        for (int j = 0; j < 3; ++j) {
            if ((s >> j) & 1) signs[s] ^= 15u << (4 * (j+1));
            if ((s >> (j+3)) & 1) signs[s] ^= 0x1111u << (j+1);
        }
    }
    for (const auto& a : first) for (auto b : first) {
        std::swap(b[0], b[1]);  // the top left label is the identity
        if (!compatible(a,b)) continue;
        ++pairs;
        // With the final two values increasing, the inversion parity in
        // each cell is a + b - [a < b] for zero-based images.
        Mask base = a[1] ^ a[3] ^ b[1] ^ b[3] ^ a[0]
                    ^ (a[1] & (b[2] | b[3])) ^ (a[2] & b[3]);
        Mask r0 = all ^ (a[0]|b[0]), r1 = all ^ (a[1]|b[1]);
        Mask r2 = all ^ (a[2]|b[2]), r3 = all ^ (a[3]|b[3]);
        for (Mask s : signs) {
            Mask swap_last = s ^ base;
            Mask u = r0 & ~swap_last;
            if (!allowed[u] || !allowed[r0^u]) continue;
            Mask x = r3 & swap_last;
            if (!allowed[x] || !allowed[r3^x]) continue;
            Mask v = r1 & (swap_last ^ ~r0);
            if (!allowed[v] || !allowed[r1^v]) continue;
            Mask w = r2 & (swap_last ^ r3);
            if (!allowed[w] || !allowed[r2^w]) continue;
            record(a, b, {u,v,w,x}, {u^r0,v^r1,w^r2,x^r3}, s);
        }
    }
}

int determinant(Mask s) {
    Partition p{0,1,2,3};
    int result = 0;
    do {
        int term = 1;
        for (unsigned i = 0; i < 4; ++i) {
            if ((s >> (4*i+p[i])) & 1) term = -term;
            for (unsigned j = 0; j < i; ++j) if (p[j] > p[i]) term = -term;
        }
        result += term;
    } while (std::next_permutation(p.begin(),p.end()));
    return result;
}

// Independent check. Fill all four partitions before testing any signs.
// Postcompose to order the unused output names after looking at a alone.
void by_split(const std::vector<Partition>& first) {
    std::vector<Partition> second;
    for (auto p : first) for (int j = 1; j < 4; ++j) {
        auto q = p;
        std::swap(q[0], q[j]);
        second.push_back(q);
    }
    std::vector<std::vector<Mask>> split(all+1);
    for (auto x : layers) for (auto y : layers)
        if (!(x&y)) split[x|y].push_back(x);
    std::vector<bool> nonsingular(all+1);
    for (Mask s = 0; s <= all; ++s) nonsingular[s] = determinant(s) != 0;
    for (const auto& a : first) {
        if (a[1] > a[2] || a[2] > a[3]) continue;
        for (const auto& b : second) {
            if (!compatible(a,b)) continue;
            ++pairs;
            Partition r;
            for (unsigned i = 0; i < 4; ++i) r[i] = all ^ (a[i]|b[i]);
            // Inversions within a,b and between {a,b} and {c,d}.
            Mask base = 0;
            for (unsigned i = 1; i < 4; ++i) for (unsigned j = 0; j < i; ++j)
                base ^= (a[i]&b[j]) ^ ((a[i]|b[i]) & r[j]);
            for (Mask u : split[r[0]]) for (Mask v : split[r[1]]) {
                if ((u&v) | ((r[0]^u)&(r[1]^v))) continue;
                Mask spare = all ^ u ^ v;
                for (Mask w : split[r[2]]) {
                    if (w & ~spare) continue;
                    Mask x = spare ^ w;
                    if ((x & ~r[3]) || !allowed[x] || !allowed[r[3]^x]) continue;
                    // c and d may be exchanged globally. Order them at cell 0.
                    Mask desc = ((v|w|x)&r[0]) | ((w|x)&r[1]) | (x&r[2]);
                    if (desc & 1) continue;
                    Mask s = base ^ desc;
                    if (nonsingular[s])
                        record(a, b, {u,v,w,x}, {u^r[0],v^r[1],w^r[2],x^r[3]}, s);
                }
            }
        }
    }
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::invalid_argument("specify sign template or split");
    Mask m;
    while (std::cin >> m) {
        if (m > all || allowed[m]) throw std::invalid_argument("invalid layer");
        allowed[m] = true;
        layers.push_back(m);
    }
    if (!std::cin.eof() || layers.empty()) throw std::invalid_argument("bad input");
    std::vector<Partition> first;
    // The first input maps to zero at the corner. Empty parts are legal.
    for (Mask a : layers) if (a & 1)
        for (Mask b : layers) if (!(a&b))
            for (Mask c : layers) if (!(c&(a|b))) {
                Mask d = all ^ a ^ b ^ c;
                if (allowed[d]) first.push_back({a,b,c,d});
            }
    if (std::string(argv[1]) == "split") by_split(first);
    else by_sign(first, std::stoul(argv[1]));
    std::cout << first.size() << ' ' << pairs << ' ' << solutions << '\n';
    for (const auto& [key, labels] : witness) {
        auto [sign, count, distinct] = key;
        std::cout << sign << ' ' << count << ' ' << distinct << ' ' << labels << '\n';
    }
}
