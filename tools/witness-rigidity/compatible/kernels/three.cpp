// Count images of every trit map x -> x + Q(x) in dimension three.
// Each coefficient of the six quadratic monomials is a vector in F_3^3.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>

namespace {
constexpr int size = 27;
using Mask = std::uint32_t;
int plus_table[size][size], opposite[size];
Mask ends[size][size];

int add(int a, int b) { return plus_table[a][b]; }
int sub(int a, int b) { return add(a, opposite[b]); }

void tables() {
    for (int a = 0; a < size; ++a) {
        for (int b = 0; b < size; ++b) {
            for (int place : {1, 3, 9}) {
                int digit = ((a / place) % 3 + (b / place) % 3) % 3;
                plus_table[a][b] += place * digit;
            }
        }
        opposite[a] = add(a, a);
    }
    for (int x = 0; x < size; ++x) {
        for (int q = 0; q < size; ++q) {
            ends[x][q] = (Mask(1) << add(q, x)) | (Mask(1) << sub(q, x));
        }
    }
}

// One representative of each pair x, -x has first nonzero digit +1.
// With all three coordinates nonzero the four cross parts are
// d+e+f, d-e-f, -d+e-f, -d-e+f.
Mask all_three(int diag, int d, int e, int f) {
    int u = add(d, e), v = sub(d, e);
    return ends[13][add(add(diag, u), f)] | ends[22][sub(add(diag, v), f)] |
           ends[16][sub(sub(diag, v), f)] | ends[25][add(sub(diag, u), f)];
}

Mask two(int i, int j, int diag, int cross) {
    return ends[add(i, j)][add(diag, cross)] | ends[sub(i, j)][sub(diag, cross)];
}

// The commutative multiplication is recovered by polarization divided by two.
bool associative(int a, int b, int c, int d, int e, int f) {
    const int m[3][3] = {{a,opposite[d],opposite[e]}, {opposite[d],b,opposite[f]},
                         {opposite[e],opposite[f],c}};
    auto mul = [&](int v, int i) {
        int w = 0;
        for (int j=0; j<3; ++j,v/=3) {
            if (v%3==1) w=add(w,m[i][j]);
            if (v%3==2) w=sub(w,m[i][j]);
        }
        return w;
    };
    for (int i=0; i<3; ++i)
        for (int j=0; j<3; ++j)
            for (int k=i+1; k<3; ++k)
                if (mul(m[i][j], k) != mul(m[j][k], i)) return false;
    return true;
}

int bits(Mask x) {
    int n = 0;
    for (; x; x &= x-1) ++n;
    return n;
}
}

int main() {
    tables();
    std::array<std::uint64_t, size+1> histogram{};
    for (int a = 0; a < size; ++a) {
        for (int b = 0; b < size; ++b) {
            for (int c = 0; c < size; ++c) {
                int diag = add(add(a, b), c);
                Mask axes = 1 | ends[1][a] | ends[3][b] | ends[9][c];
                for (int d = 0; d < size; ++d) {
                    Mask xy = axes | two(1, 3, add(a, b), d);
                    for (int e = 0; e < size; ++e) {
                        Mask xz = xy | two(1, 9, add(a, c), e);
                        for (int f = 0; f < size; ++f) {
                            Mask image = xz | two(3, 9, add(b, c), f) | all_three(diag, d, e, f);
                            int key=bits(image);
                            if (key==8) assert(associative(a,b,c,d,e,f));
                            ++histogram[key];
                        }
                    }
                }
            }
        }
    }
    std::uint64_t total = 0;
    for (int i = 0; i <= size; ++i) {
        if (histogram[i]) std::cout << i << ' ' << histogram[i] << '\n';
        total += histogram[i];
    }
    assert(total == 387420489);
    assert(histogram[8] == 7488);
}
