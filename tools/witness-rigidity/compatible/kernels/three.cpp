// Count images of every trit map x -> x + Q(x) in dimension three.
// Each coefficient of the six quadratic monomials is a vector in F_3^3.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>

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

// Optional fibre check. Each site of a bit mask represents one output.
// Parallel binary counters record its number of preimages.
using Profile = std::array<int, size+1>;

Profile profile(int a, int b, int c, int d, int e, int f) {
    std::array<Mask,5> bins{1,0,0,0,0};  // the input 0 contributes once
    auto enter = [&](Mask word) {
        for (auto &x:bins) {
            Mask carry = x & word;
            x ^= word;
            word = carry;
            if (!word) break;
        }
    };
    enter(ends[1][a]);
    enter(ends[3][b]);
    enter(ends[9][c]);
    auto both = [&](int i, int j, int diag, int cross) {
        enter(ends[add(i,j)][add(diag,cross)]);
        enter(ends[sub(i,j)][sub(diag,cross)]);
    };
    both(1,3,add(a,b),d);
    both(1,9,add(a,c),e);
    both(3,9,add(b,c),f);
    int diag = add(add(a,b),c), u=add(d,e),v=sub(d,e);
    enter(ends[13][add(add(diag, u), f)]);
    enter(ends[22][sub(add(diag, v), f)]);
    enter(ends[16][sub(sub(diag, v), f)]);
    enter(ends[25][add(sub(diag, u), f)]);
    Profile count{};
    for (int p=0; p<size; ++p) {
        int n=0;
        for (int i=0; i<5; ++i) n += ((bins[i]>>p)&1)<<i;
        assert(n<=size);
        ++count[n];
    }
    return count;
}

// Three nonzero orthogonal idempotents give independent scalar squares.
bool split(int a, int b, int c, int d, int e, int f) {
    auto square = [&](int i) {
        int x=i%3, y=i/3%3, z=i/9, result=0;
        auto term = [&](int u, int v) {
            if (u%3==1) result=add(result,v);
            if (u%3==2) result=sub(result,v);
        };
        term(x*x,a); term(y*y,b); term(z*z,c);
        term(x*y,d); term(x*z,e); term(y*z,f);
        return result;
    };
    auto idem = [&](int i) { return square(i)==i; };
    for (int i=1; i<size; ++i) if (idem(i))
        for (int j=i+1; j<size; ++j) if (idem(j) && idem(add(i,j)))
            for (int k=j+1; k<size; ++k)
                if (idem(k) && idem(add(i,k)) && idem(add(j,k))) return true;
    return false;
}

int bits(Mask x) {
    int n = 0;
    for (; x; x &= x-1) ++n;
    return n;
}
}

int main(int argc, char **argv) {
    const bool profiles = argc==2 && std::string(argv[1])=="--profiles";
    if (argc>1 && !profiles) return 2;
    std::map<Profile, std::uint64_t> counts;
    int exceptional=0;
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
                            if (profiles && key<16) {
                                Profile s=profile(a,b,c,d,e,f);
                                assert(size-s[0]==key);
                                if (key==8 && s[1]==1 && s[2]==3 && s[4]==3 && s[8]==1) {
                                    assert(split(a,b,c,d,e,f));
                                    ++exceptional;
                                }
                                ++counts[s];
                            }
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
    if (profiles) {
        for (const auto &entry : counts) {
            std::cout << "sizes " << entry.second;
            for (int i=1; i<=size; ++i)
                for (int j=0; j<entry.first[i]; ++j) std::cout << ' ' << i;
            std::cout << '\n';
        }
        assert(exceptional==1872);
        std::cout << "split " << exceptional << '\n';
    }
}
