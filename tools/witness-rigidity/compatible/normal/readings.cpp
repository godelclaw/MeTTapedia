// Enumerate scalar readings satisfying parity at all 216 sign centres.
// Each reading is specified by its gradient at the base centre and a
// symmetric Hessian. Visit two columns at a time and test the centres
// whose gradients no longer depend on the missing columns.
#include <array>
#include <iostream>
#include <string>

namespace {
constexpr int sites = 3, dim = 2 * sites;
using Vec = std::array<int, dim>;
std::array<Vec, dim> hessian;
Vec gradient;

// At each site the displacement in the sum coordinate is 0 or 1.
// Visit the centres whose last changed site is m-1.
bool parity(int m, int i, Vec& shift, const Vec& g) {
    if (i == m) {
        bool odd[3] = {};
        for (int j = 0; j < dim; j += 2) {
            int radial = ((1 + shift[j]) * g[j] + shift[j+1] * g[j+1]) % 3;
            if (g[j+1] % 3) odd[radial] = !odd[radial];
        }
        return !odd[1] && !odd[2];
    }
    for (int s : {0, 1}) for (int y : {0, 1, 2}) {
        if (i == m-1 && s == 0 && y == 0) continue;
        shift[2*i] = s;
        shift[2*i+1] = y;
        Vec v;
        for (int j = 0; j < dim; ++j)
            v[j] = g[j] + s*hessian[2*i][j] + y*hessian[2*i+1][j];
        if (!parity(m, i+1, shift, v)) return false;
    }
    return true;
}

void visit(int i) {
    if (i == sites) {
        for (int a = 0; a < dim; ++a)
            for (int b = a; b < dim; ++b) std::cout << hessian[a][b];
        std::cout << '\n';
        return;
    }
    int choices = 1;
    for (int a = 2*i; a < 2*i+2; ++a)
        for (int b = a; b < dim; ++b) choices *= 3;
    for (int k = 0; k < choices; ++k) {
        int p = k;
        for (int a = 2*i; a < 2*i+2; ++a)
            for (int b = a; b < dim; ++b) {
                hessian[a][b] = hessian[b][a] = p % 3;
                p /= 3;
            }
        Vec shift{};
        if (parity(i+1, 0, shift, gradient)) visit(i+1);
    }
}
}  // namespace

int main(int argc, char** argv) {
    if (argc != 2 || std::string(argv[1]).size() != dim) return 1;
    for (int i = 0; i < dim; ++i) {
        gradient[i] = argv[1][i] - '0';
        if (gradient[i] < 0 || gradient[i] > 2) return 1;
    }
    Vec shift{};
    if (parity(0, 0, shift, gradient)) visit(0);
}
