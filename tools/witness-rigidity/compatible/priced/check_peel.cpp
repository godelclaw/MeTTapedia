// Second enumeration with no symmetry reduction.
// Input: 30 row supports, one line per row with four column indices.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = std::uint32_t;
constexpr Mask bit(int i) { return Mask(1) << i; }

struct State {
    int col[30][4]{};
    Mask occupants[30]{}, exposed = 0;
    int count[30]{};

    void toggle(int i) {
        for (int j : col[i]) {
            Mask& a = occupants[j];
            if (a && !(a & (a - 1)) && --count[__builtin_ctz(a)] == 0)
                exposed ^= a;
            a ^= bit(i);
            if (a && !(a & (a - 1)) && ++count[__builtin_ctz(a)] == 1)
                exposed ^= a;
        }
    }
};

int main() {
    State state;
    for (auto& row : state.col) {
        Mask used = 0;
        for (int& j : row) {
            std::cin >> j;
            assert(std::cin && 0 <= j && j < 30 && !(used & bit(j)));
            used |= bit(j);
        }
    }
    // Code 0 is failure, code k+1 means exactly k rounds.
    std::vector<std::uint8_t> code(bit(30));
    std::uint64_t hist[31][32]{};
    code[0] = 1;
    hist[0][1] = 1;
    for (Mask s = 1; s < bit(30); ++s) {
        for (Mask changed = (s-1) ^ s; changed; changed &= changed-1)
            state.toggle(__builtin_ctz(changed));
        assert(!(state.exposed & ~s));
        Mask next = s ^ state.exposed;
        // A nonempty fixed point retains its initial code of zero.
        if (code[next]) code[s] = 1 + code[next];
        ++hist[__builtin_popcount(s)][code[s]];
    }
    std::cout << "size,rounds,count\n";
    for (int n = 0; n <= 30; ++n) for (int k = 0; k < 32; ++k)
        if (hist[n][k]) std::cout << n << ',' << k-1 << ',' << hist[n][k] << '\n';
}
