"""When do auxiliary witnesses preserve the probability of one Boolean query?

Run with Python 3.10+ and no dependencies. A table has 2**n rows indexed by
visible bit vectors as integers. None means impossible. Otherwise (q, m) gives
the forced Boolean answer and the positive number of equal-weight witnesses.
The query must have the same answer across all witnesses of each visible world.

Theorem. With independent, freely variable, strictly positive Bernoulli priors,
normalized witness weighting agrees with one count per possible world for every
prior iff the visible coordinates split into I,J such that
  (1) the legal worlds are a Cartesian product in I,J,
  (2) q depends only on I and m only on J on that product.
Either block may be empty. No claim is made for correlated priors.

Proof. For odds z_i > 0 let z^x be the product of z_i over 1 bits in x.
Sum z^x over legal x with coefficients 1, q, m and qm, respectively, to form
A,B,C,D. The two probabilities are B/A and D/C. Equality on the positive
orthant gives AD=BC as a polynomial identity. For constant q the claim is
immediate. Otherwise take g=gcd(A,B) over the rationals, A=ag and B=bg.
Coprimality gives C=ah and D=bh with polynomial h. All four original polynomials
have individual degrees at most one. Since degrees in each variable add under
nonzero products, no variable of a or b occurs in g or h. Take I to consist
of the variables of a or b, and J the rest. The coefficients of A factor as
a_u g_v for x=(u,v), with no cancellation between different pairs. Thus the
support is a Cartesian product. Wherever A has coefficient one, the coefficient
ratios for B and C give q=b_u/a_u and m=h_v/g_v. Conversely the J factors
cancel in the two normalized averages on any such product.

The functions below check the two sides independently. They are exponential
in the number of visible bits. The grid method can also return an exact
counterexample. It uses three distinct positive odds per bit because AD-BC
has degree at most two in each variable.
"""
from fractions import Fraction
from itertools import product
from math import prod


def dimensions(table):
    length = len(table)
    if not length or length & (length - 1) or not any(t is not None for t in table):
        raise ValueError("Need a power of two rows with at least one legal world")
    for row in table:
        if row is None:
            continue
        if not (isinstance(row, (tuple, list)) and len(row) == 2 and row[0] in (0, 1)
                and isinstance(row[0], int) and type(row[1]) is int and row[1] > 0):
            raise ValueError("Rows must be null or [Boolean answer, positive integer count]")
    return length.bit_length() - 1


def split(table):
    """Return bit masks for a valid split, or None."""
    n = dimensions(table)
    rows = [(x, q, m) for x, row in enumerate(table) if row is not None
            for q, m in [row]]
    for i in range(1 << n):
        j = i ^ ((1 << n) - 1)
        answers, counts = {}, {}
        for x, q, m in rows:
            if answers.setdefault(x & i, q) != q or counts.setdefault(x & j, m) != m:
                break
        else:
            # Each row has a distinct pair of projections. Equality means
            # every pair in the product of the projections really occurs.
            if len(answers) * len(counts) == len(rows):
                return i, j
    return None


def grid(n):
    for odds in product((1, 2, 3), repeat=n):
        yield odds, [prod(z for i, z in enumerate(odds) if x >> i & 1)
                     for x in range(1 << n)]


def counterexample(table, points=None):
    """Return independent priors, projected answer, witness-weighted answer."""
    n = dimensions(table)
    if points is None:
        points = grid(n)
    for odds, weights in points:
        a = b = c = d = 0
        for row, w in zip(table, weights, strict=True):
            if row is None:
                continue
            q, m = row
            a += w
            b += q*w
            c += m*w
            d += q*m*w
        if b*c != a*d:
            return tuple(Fraction(z, z+1) for z in odds), Fraction(b,a), Fraction(d,c)
    return None


def diagnose(table):
    """Report a partition or an exact prior exposing the change in probability."""
    n = dimensions(table)
    masks = split(table)
    if masks is not None:
        blocks = [[i for i in range(n) if mask >> i & 1] for mask in masks]
        return dict(safe=True, query_bits=blocks[0], count_bits=blocks[1])
    example = counterexample(table)
    if example is None:
        raise AssertionError("Split and grid disagree")
    prior, original, changed = example
    return dict(safe=False, prior=list(map(str, prior)), worlds=str(original),
                witnesses=str(changed))


def main(output=None):
    demo = [(0, 1), (1, 3)]
    result = counterexample(demo)
    print("One bit with multiplicities 1 and 3", result)
    if result != ((Fraction(1,2),), Fraction(1,2), Fraction(3,4)):
        raise AssertionError(result)
    # q=x, m=1+y on the full square. Conditioning on x=y changes the result.
    full = [(0,1), (1,1), (0,2), (1,2)]
    diagonal = [full[0], None, None, full[3]]
    if split(full) != (1,2) or counterexample(full) is not None:
        raise AssertionError("independent block")
    if split(diagonal) is not None or counterexample(diagonal)[2] != Fraction(2,3):
        raise AssertionError("correlated evidence")

    n = 3
    choices = (None, (0,1), (0,2), (1,1), (1,2))
    points = tuple(grid(n))
    agree = disagree = fair_only = 0
    results = bytearray()
    for rows in product(choices, repeat=1 << n):
        # The lowest power of five encodes the all-false assignment in Batch.lean.
        table = rows[::-1]
        if not any(table):
            continue
        masks = split(table)
        ce = counterexample(table, points)
        if (masks is None) != (ce is not None):
            raise AssertionError((table, masks, ce))
        results.append(2 if ce is None else int(any(p != Fraction(1,2) for p in ce[0])))
        if ce is None:
            agree += 1
        else:
            disagree += 1
            if any(p != Fraction(1,2) for p in ce[0]):
                fair_only += 1
    if agree + disagree != 5**8-1:
        raise AssertionError("incomplete enumeration")
    if output is not None:
        from pathlib import Path
        Path(output).write_bytes(results)
    print("Three-bit profiles checked", agree+disagree)
    print("All independent priors agree", agree)
    print("Some independent prior disagrees", disagree)
    print("Fair coins hide a discrepancy revealed by other priors", fair_only)
    print("Mismatches between the grid and the split test", 0)


if __name__ == "__main__":
    import argparse
    import json
    parser = argparse.ArgumentParser(description="Diagnose a table or run the exhaustive checks")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--table", type=json.loads, help="JSON array, low bit first")
    group.add_argument("--output", help="Write one byte per test for comparison with Lean")
    args = parser.parse_args()
    if args.table is None:
        main(args.output)
    else:
        if not isinstance(args.table, list):
            parser.error("Expected an array of rows")
        try:
            print(json.dumps(diagnose(args.table)))
        except ValueError as err:
            parser.error(str(err))
