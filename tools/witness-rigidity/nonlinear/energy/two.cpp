// All ternary scalar quadratics on two pairs, modulo constants.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>

using Values = std::array<int, 81>;
std::array<Values, 14> basis{};
Values weight{};
std::array<std::uint64_t, 144*144 + 1> histogram{};

void scan(int i, Values value, bool diagonal) {
    if (i == 14) {
        int mass[3]{};
        for (int j = 0; j < 81; ++j) mass[value[j] % 3] += weight[j];
        const int e = mass[0]*mass[0] + mass[1]*mass[1] + mass[2]*mass[2];
        assert(e <= 144*144);
        assert((e == 144*144) == diagonal);
        ++histogram[e];
        return;
    }
    scan(i + 1, value, diagonal);
    for (int a = 1; a <= 2; ++a) {
        for (int j = 0; j < 81; ++j) value[j] += basis[i][j];
        scan(i + 1, value, diagonal && (i == 4 || i == 11));
    }
}

int main() {
    for (int j = 0; j < 81; ++j) {
        const int z[4]{j%3, j/3%3, j/9%3, j/27};
        weight[j] = (z[0] || !z[1] ? 2 : -1) * (z[2] || !z[3] ? 2 : -1);
        for (int i = 0; i < 4; ++i) basis[i][j] = z[i];
        int k = 4;
        for (int i = 0; i < 4; ++i)
            for (int l = i; l < 4; ++l) basis[k++][j] = z[i]*z[l];
    }
    scan(0, Values{}, true);
    std::uint64_t count = 0;
    for (auto v : histogram) count += v;
    assert(count == 4782969 && histogram.back() == 9);
    std::cout << count << " forms, " << histogram.back() << " at equality\n";
    for (int i = 144*144 - 1; i >= 0; --i) {
        if (histogram[i]) {
            std::cout << "second level " << i << " attained by " << histogram[i] << '\n';
            break;
        }
    }
}
