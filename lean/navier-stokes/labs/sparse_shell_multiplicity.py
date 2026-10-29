"""Exact multiplicity checks for a sparse spectral discount.

The general counting obstruction and smooth solenoidal realization are
derived in README.md. The latter and its transfer to an actual local NS
history are analytic, not newly Lean-certified. No blowup is constructed.
"""

import json
from fractions import Fraction as Q


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ceil_log2(n):
    require(n >= 1, 'the cutoff index is positive')
    return (n - 1).bit_length()


def j0(n):
    return ceil_log2(n) + 1


def exceptional(j):
    m = 1
    while (1 << (1 << m)) - m <= j:
        if abs(j - (1 << (1 << m))) <= m:
            return True
        m += 1
    return False


def log2_lower(j, denominator=1024):
    """Certified rational lower bound, using only positive integer powers."""
    require(j >= 1 and denominator >= 1, 'positive logarithm arguments')
    power = j ** denominator
    numerator = power.bit_length() - 1
    require(1 << numerator <= power < 1 << (numerator + 1),
            'the logarithm enclosure follows from integer inequalities')
    return Q(numerator, denominator)


def lower_b(last):
    out = [Q(0)]
    for j in range(1, last + 1):
        a = log2_lower(j) if exceptional(j) else Q(1)
        out.append((out[-1] + a) / 2)
    return out


def finite_counting():
    # Directly compare grouping with enumeration before using huge blocks.
    b = lower_b(18)
    cases = []
    for J in range(3, 17):
        n = 1 << (J - 2)
        direct = sum((b[j0(2 * k)] for k in range(1, n + 1)), Q(0))
        grouped = b[2] + sum(((1 << (j - 3)) * b[j]
                             for j in range(3, J + 1)), Q(0))
        require(direct == grouped, 'each shell label retains all of its preimages')
        count = sum(j0(2 * k) == J for k in range(1, n + 1))
        require(count == n // 2, 'the last shell has half of all cutoff indices')
        cases.append((J, n, count))
    require(direct > 3 * n, 'the explicit rational lower bound already exceeds 3n')
    return {'enumerated_blocks': len(cases), 'last_n': n,
            'last_shell_preimages': count, 'last_exceptional_label_count': 1,
            'mean_lower_bound': str(direct / n),
            'literal_3n_bound_fails_at_this_n': True,
            'arbitrarily_large_n': 'proved separately by the center lower bound'}


def center_bounds():
    rows = []
    for m in range(2, 11):
        J = 1 << (1 << m)
        # n=2^(J-2) is represented by its exponent, never enumerated.
        n_exponent = J - 2
        aJ = 1 << m  # log2(J), exactly
        bJ_lower = Q(aJ, 2)
        mean_lower = bJ_lower / 2
        require(n_exponent >= 2, 'the complete last block is nonempty')
        require(mean_lower == 1 << (m - 2),
                'the average is unbounded along exceptional centers')
        # For a field in n+1/4<|xi|<n+3/4, n cutoff indices
        # n<k<=2n have the full gradient tail and the same label J.
        norm_lower_per_n = bJ_lower
        if m >= 4:
            require(norm_lower_per_n > 6,
                    'the tail-norm coefficient exceeds the claimed six')
        rows.append({'m': m, 'J': J, 'log2_n': n_exponent,
                     'aJ': aJ, 'bJ_lower': str(bJ_lower),
                     'cutoff_mean_lower': str(mean_lower),
                     'tail_norm_lower_divided_by_nG': str(norm_lower_per_n)})
    return rows


def general_obstruction():
    # If the mean is <=C at n=2^(J-2), then
    # a(J)/4 <= b(J)/2 <= C. This is independent of spike sparsity.
    for C in range(1, 17):
        aJ = 4 * C + 1
        bJ_lower = Q(aJ, 2)
        require(bJ_lower / 2 > C, 'unbounded discounts exclude a uniform mean price')
        critical_shell = Q(7, 3)
        discounted_norm = critical_shell / aJ
        require(bJ_lower * discounted_norm == critical_shell / 2,
                'the restored price cancels the artificial norm smallness')
    return {'necessary_condition_for_eventual_uniform_mean_C':
            'a(J)<=4C for every sufficiently large J',
            'price_times_discounted_single_shell_norm_lower':
            'one half of the undiscounted dyadic critical shell size',
            'changes_of_sparse_spike_locations_repair_this_step': False}


def solenoidal_source():
    # Polynomial identity for q(xi)=(-xi2,xi1,0), used at every frequency.
    q = ({(0, 1, 0): -1}, {(1, 0, 0): 1}, {})
    divergence = {}
    for i, component in enumerate(q):
        for powers, coefficient in component.items():
            require(sum(powers) % 2 == 1,
                    'the polynomial vector is odd under full inversion')
            product = tuple(p + (j == i) for j, p in enumerate(powers))
            divergence[product] = divergence.get(product, 0) + coefficient
    require(all(c == 0 for c in divergence.values()),
            'the polynomial dot product vanishes coefficient by coefficient')
    return {'Fourier_field': 'i psi(|xi|) (-xi2,xi1,0)',
            'psi': 'nonzero real smooth bump in (n+1/4,n+3/4)',
            'polynomial_divergence_identity': '-xi1*xi2+xi2*xi1=0',
            'gradient_energy_normalization': 'G=1, by one real scalar factor',
            'tail_norm_lower': 'n b(J) G; n=2^(J-2)',
            'claimed_s0_upper': '(c+6n) G for n>=n0',
            'PDE_transfer': 'analytic local H2 continuity retains the strict gap',
            'actual_NS_singularity_or_infinite_renewal': False}


def main():
    print(json.dumps({'finite_counting': finite_counting(),
                      'arbitrarily_large_centers': center_bounds(),
                      'general_obstruction': general_obstruction(),
                      'solenoidal_realization': solenoidal_source(),
                      'new_Lean_certification': False,
                      'arbitrary_data_R3_and_T3_regularity': 'OPEN',
                      'finite_original_Bphys_refuted': False},
                     indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
