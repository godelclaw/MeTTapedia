"""Logarithmic residues with weights x on planes 12 and 34, one elsewhere.

The angular average on the unit three-sphere reduces to the integral over
u = p_1^2+p_2^2 with Lebesgue measure on [0,1]. Check two partial fraction
identities over Q(x,u), then integrate those identities exactly. This only
computes the homogeneous one-loop term.
"""
import sympy as sp

from kinetic_tensor_check import AD_I, AD_J, ZERO, symbol


p, r, a, b, x, u = sp.symbols("p r a b x u")
I = sp.eye(3)
U = 1 + (x-1)*u
V = 1 + (x-1)*(1-u)


def quartic(i, j):
    """Fourth coefficient of half the log determinant in covariant gauge."""
    field = [ZERO]*4
    if i is not None:
        field[i] = AD_I
    if j is not None:
        field[j] = AD_J
    momentum = [p, 0, r, 0]
    full = symbol(momentum, field, None, False)
    first, second = [symbol(momentum, field, z, True) for z in [(0, 1), (2, 3)]]
    h = [sp.Matrix(t) + (x-1)*(sp.Matrix(f) + sp.Matrix(s))
         for t, f, s in zip(full, first, second)]
    diagonal = sp.diag(I*(p*p+r*r), I*(x*p*p+r*r), I*(p*p+r*r), I*(x*r*r+p*p))
    assert (h[0] - diagonal).expand().is_zero_matrix
    # Inverse on the unit sphere with a=1/U and b=1/V.
    inv = sp.diag(I, I*a, I, I*b)
    linear = inv*h[1]
    quadratic = inv*h[2]
    square = linear*linear
    return sp.expand(-(quadratic*quadratic).trace()/4
                     + (square*quadratic).trace()/2 - (square*square).trace()/8)


def integrate(raw, polynomial, numerators):
    """Symmetrize the two radii and verify the full polynomial identity."""
    expr = sp.Poly(sp.expand(raw), p, r)
    assert all(i % 2 == 0 and j % 2 == 0 for i, j in expr.monoms())
    on_sphere = sum(c*u**(i//2)*(1-u)**(j//2) for (i, j), c in expr.terms())
    den = sp.Poly(on_sphere, a, b)
    assert den.total_degree() <= 4
    # Clear both angular denominators, including for the reflected integrand.
    top = sum(c*U**(4-i)*V**(4-j) for (i, j), c in den.terms())
    sym = (top + top.subs(u, 1-u))/2
    expected = polynomial*U**4*V**4
    result = sp.integrate(polynomial, (u, 0, 1))
    for k, ck in enumerate(numerators, start=1):
        expected += ck * (V**4 * U**(4-k) + U**4 * V**(4-k))
        moment = sp.log(x)/(x-1) if k == 1 else (1-x**(1-k))/((k-1)*(x-1))
        result += 2*ck*moment
    assert sp.cancel(sym - expected) == 0
    # Remove the scalar ghost and divide by the isotropic residue.
    return sp.factor((result-sp.Rational(16, 3))*sp.Rational(-3, 176))


def main():
    # A rotation of the paired probe in its plane is a color rotation.
    pair = quartic(0, 1)
    # For a mixed probe only degree (2,2) survives integration. The single
    # color terms have zero angular integral by translation of momentum.
    mixed = sum(quartic(i, j) - quartic(i, None) - quartic(None, j)
                for i in [0, 1] for j in [2, 3])/4
    d = (x-1)**2
    first = integrate(pair, 128*u*(1-u)-32*x-16, [
        0,
        -4*(3*x**4-2*x**3+10*x**2+6*x-1)/d,
        16*x*(x+1)**3/d,
        -32*x*x*(x*x+1)/d,
    ])
    second = integrate(mixed, -64*u*(1-u)-16, [
        8*(x*x-3)/(x+1),
        32*x*x/d,
        -32*x*x*(x+1)/d,
        32*x**3/d,
    ])
    assert sp.cancel(first - (23*x*x-1)/(22*x)) == 0
    assert sp.cancel(second - (8-3*(x*x-3)*sp.log(x)/(x*x-1))/11) == 0
    # Independently calculated derivatives at equal plane weights.
    for value, slope in [(first, 12), (second, -6)]:
        assert sp.limit(value, x, 1) == 1
        assert sp.limit(value.diff(x), x, 1) == sp.Rational(slope, 11)
    assert sp.limit((first+2*second-3)/(3*(x-1)**2), x, 1) == sp.Rational(5, 22)
    print("Paired:", first)
    print("Mixed: ", second)


if __name__ == "__main__":
    main()
