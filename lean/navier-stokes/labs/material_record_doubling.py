"""Exact checks for actual material vorticity record observations.

Weighted PDE estimates and the stochastic representation remain analytic.
The translating shear and decaying ABC fields are exact periodic NS
histories; the scalar infinite-record sequence is only an accounting test.
"""
import hashlib
import json
from pathlib import Path
import sympy as s


def need(ok, message):
    if not bool(ok):
        raise ArithmeticError(message)


def zero(expr, message):
    need(s.simplify(s.trigsimp(expr)) == 0, message)


def main():
    H1, H2, H3 = s.symbols('H1 H2 H3', positive=True)
    zero(s.diff(-1/(1+H1), H1)-(1+H1)**-2, 'first weighted energy primitive')
    zero(s.diff(-3*(1+H2)**(-s.Rational(1, 3)), H2)
         -(1+H2)**(-s.Rational(4, 3)), 'second weighted energy primitive')
    zero(s.Rational(1, 3)+s.Rational(2, 3)-1, 'H2 Holder weights')
    zero(s.Rational(1, 5)+s.Rational(4, 5)-1, 'H3 Holder weights')
    zero(s.Rational(1, 16)+s.Rational(15, 16)-1, 'half-clock Holder weights')
    zero(s.Rational(1, 5)*s.Rational(15, 16)-s.Rational(3, 16),
         'the H3 power in the half-clock interpolation')
    zero(s.Rational(3, 8)*s.Rational(8, 3)-1, 'nonlinear H1 power at derivative order two')
    zero(s.Rational(1, 2)*s.Rational(8, 3)-s.Rational(4, 3),
         'nonlinear H2 power at derivative order two')
    zero(s.Rational(5, 8)/(1-s.Rational(5, 8))-s.Rational(5, 3),
         'the viscosity power in the second weighted estimate')

    j, n = s.symbols('j n', integer=True, nonnegative=True)
    tau, W, B = s.symbols('tau W B', positive=True)
    cost = 42/((j+6)*(j+7))
    zero(s.summation(cost, (j, 0, n))-(7-42/(n+7)), 'one short-excursion original bank')
    lag = tau*(2**(-j/2)*(j+6)*(j+7)/42)**s.Rational(4, 5)
    window = W*2**(-j/2)
    zero(window*lag**(-s.Rational(5, 4))-W*tau**(-s.Rational(5, 4))*cost,
         'all heat-lag and complete-window exponents')
    ratio = (j+8)/(s.sqrt(2)*(j+6))
    zero(8/(6*s.sqrt(2))-ratio-j/(3*s.sqrt(2)*(j+6)), 'lags decrease from the original tau')
    need(8/(6*s.sqrt(2)) < 1, 'the first lag ratio is already less than one')
    zero(s.sqrt(B*2**j/2)*window-W*s.sqrt(B/2), 'each slow excursion costs a fixed half-clock amount')

    # Algebra of the zero-safe scalar magnitude equation on actual NS.
    v = s.Matrix(s.symbols('v0:3', real=True))
    eps, nu = s.symbols('eps nu', positive=True)
    g = s.Matrix(3, 3, s.symbols('g0:9', real=True))
    radius2 = v.dot(v)+eps**2
    rho = s.sqrt(radius2)
    hess = s.hessian(rho, list(v))
    spatial_cost = sum((g[:, i].T*hess*g[:, i])[0] for i in range(3))
    bracket = sum(a*a for a in g)/radius2-sum(v.dot(g[:, i])**2 for i in range(3))/radius2**2
    zero(spatial_cost/rho-bracket, 'retain the entire diffusive correction to the scalar potential')
    positive_numerator = sum(v.cross(g[:, i]).dot(v.cross(g[:, i]))
                             +eps**2*g[:, i].dot(g[:, i]) for i in range(3))
    zero(bracket-positive_numerator/radius2**2, 'diffusion is nonnegative including at vorticity zeros')
    old, recent = s.symbols('old recent', real=True)
    zero((old+recent)/radius2-nu*bracket
         -(old/radius2+recent/radius2-nu*bracket), 'the same physical vorticity stays in both strain terms')
    Om = s.symbols('Omega', positive=True)
    ratio_eps = s.sqrt(Om**2+eps**2)/s.sqrt(Om**2/4+eps**2)
    need(s.limit(ratio_eps, eps, 0, dir='+') == 2, 'the stochastic factor needed by a true doubling')

    x, y, z, t = s.symbols('x y z t', real=True)
    A, C = s.symbols('A C', positive=True)
    xyz = [x, y, z]
    shear = s.Matrix([C, A*s.exp(-nu*t)*s.sin(x-C*t), 0])
    jac = shear.jacobian(xyz)
    lap = lambda f: f.applyfunc(lambda a: sum(s.diff(a, q, 2) for q in xyz))
    for a in s.diff(shear, t)+jac*shear-nu*lap(shear):
        zero(a, 'the translating shear is an actual unforced NS history with constant pressure')
    omega = s.Matrix([0, 0, s.diff(shear[1], x)])
    strain = (jac+jac.T)/2
    need(strain*omega == s.zeros(3, 1), 'the translating shear has zero material vorticity stretching')
    # At lag one with C=pi, heat propagation exactly reverses the wave.
    phase = x-s.pi*t
    wave = A*s.exp(-nu*t)*s.sin(phase)
    old_wave = s.exp(-nu)*A*s.exp(-nu*(t-1))*s.sin(x-s.pi*(t-1))
    zero(old_wave+wave, 'the actual old wave is the opposite of the present wave')
    zero((wave-old_wave)-2*wave, 'recent Eulerian curl can be twice the current curl without stretching')

    abc = A*s.exp(-nu*t)*s.Matrix([s.sin(z)+s.cos(y), s.sin(x)+s.cos(z), s.sin(y)+s.cos(x)])
    ja = abc.jacobian(xyz)
    curl = s.Matrix([s.diff(abc[2], y)-s.diff(abc[1], z),
                     s.diff(abc[0], z)-s.diff(abc[2], x),
                     s.diff(abc[1], x)-s.diff(abc[0], y)])
    for a in curl-abc:
        zero(a, 'the actual ABC history is Beltrami')
    pressure = -abc.dot(abc)/2
    for a in s.diff(abc, t)+ja*abc-nu*lap(abc)+s.Matrix([s.diff(pressure, q) for q in xyz]):
        zero(a, 'retain the full ABC pressure in the actual NS equation')
    at = {x: 0, y: 0, z: 0, t: 0, A: 1, nu: 1, eps: 1}
    va, ga = abc.subs(at), ja.subs(at)
    S = (ga+ga.T)/2
    r2 = va.dot(va)+1
    abc_q = (va.dot(S*va)/r2
             -(sum(a*a for a in ga)/r2-sum(va.dot(ga[:, i])**2 for i in range(3))/r2**2))
    zero(abc_q-s.Rational(3, 16), 'positive local scalar potential occurs in an exactly decaying actual NS history')

    # This is a scalar ledger, NOT an NS trajectory or a blowup construction.
    scalar_cost = 2*(s.sqrt(2)-1)/s.sqrt(B*2**j)
    need(s.summation(scalar_cost, (j, 0, s.oo)) == 2*s.sqrt(2)/s.sqrt(B),
         'infinitely many fast scalar doublings are compatible with a finite half-clock')
    out = {
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'weighted_clock': 'int Omega^(1/2) <= Ccurl*CGN^(1/2)*W1^(1/16)*M3^(15/16)',
        'clock_scope': 'analytic original-energy weighted derivative argument; not a critical BKM bound',
        'short_original_bank': '7 K0; charge 42 K0/[(j+6)(j+7)]',
        'slow_excursion_count': 'at most floor(Mhalf/[W sqrt(B/2)])',
        'complete_old_bank': '7 K0 + C0 H, including all slow last-band intervals',
        'signed_recent_factor_required': 'liminf_eps sup_x E exp(int q_recent) >= 2 exp(-k_j) on short actual doublings',
        'scalar_diffusion': 'sum_i (|omega cross partial_i omega|^2+eps^2|partial_i omega|^2)/rho_eps^4 >= 0',
        'actual_translating_shear': 'recent Eulerian curl is twice the current curl; material stretching is zero',
        'actual_ABC_local_q': str(abc_q),
        'ABC_scope': 'positive pointwise potential, while the full vorticity maximum decays',
        'scalar_infinite_records_scope': 'accounting only, not NS',
        'remaining_estimate': 'an original-data exclusion or paid history bound for the signed recent factor at high short doublings',
        'new_Lean_or_arbitrary_data_continuation': False,
    }
    print(json.dumps(out, indent=2, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
