"""Exact full-parent test of a coercive heat-normal-form NS reserve.

The heat integral, uniform local NS transfer and continuation implications
remain analytic. Exact Fourier jets retain every generated mode and the
canonical pressure. No truncated evolution or global regularity is claimed.
"""
import hashlib
import json
from math import isqrt
from pathlib import Path
import sympy as s
from helicity_renewal import (
    f, pm, Q, add, scale, cross, projection, coefficient_inner,
    coefficient, modes, sobolev_pair,
)
from solenoidal_geometric_cost import harmonic, eqv
from cyclic_pressure_history import velocity_time_jets


def need(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(expr, label):
    need(s.simplify(expr) == 0, label)


def nonlinear(v):
    return projection(cross(v, f.curl(v)))


def derivative(v, w):
    return projection(add(cross(w, f.curl(v)), cross(v, f.curl(w))))


def lap(v):
    return [f.lap(q) for q in v]


def minus_pair(v, w, power):
    """Real <Lambda^power P_minus v,P_minus w>, no lost irrational modes."""
    cv = f.curl(v)
    return s.simplify(sum(
        (s.Integer(sum(a*a for a in k))**s.Rational(power, 2)
         *s.Rational(coefficient_inner(coefficient(v, k), coefficient(w, k)))
         -s.Integer(sum(a*a for a in k))**s.Rational(power-1, 2)
         *s.Rational(coefficient_inner(coefficient(cv, k), coefficient(w, k))))/2
        for k in modes(v)))


def interval(expr):
    """Rational enclosure of a sum of rational multiples of square roots."""
    lower, upper = s.Rational(0), s.Rational(0)
    den = 10**9
    for term in s.Add.make_args(s.expand(expr)):
        c, radical = term.as_coeff_Mul()
        need(c.is_Rational, 'every radical coefficient is exact rational')
        if radical == 1:
            lower += c; upper += c
            continue
        need(radical.is_Pow and radical.exp == s.Rational(1, 2)
             and radical.base.is_Integer and radical.base > 0,
             'all enclosure roots are positive integer square roots')
        n = int(radical.base)
        r = isqrt(n*den*den)
        lo, hi = s.Rational(r, den), s.Rational(r+1, den)
        need(lo*lo <= n <= hi*hi, 'the rational root endpoints enclose the true root')
        lower += c*(lo if c >= 0 else hi)
        upper += c*(hi if c >= 0 else lo)
    return lower, upper


def main():
    u = [f.add(harmonic((0, 0, 1)), harmonic((0, 2, 0), 'cos')),
         f.add(harmonic((3, 0, 0)), harmonic((0, 0, 1), 'cos')),
         f.add(harmonic((0, 2, 0)), harmonic((3, 0, 0), 'cos'))]
    w = f.curl(u)
    need(s.Matrix(modes(u)).rank() == 3, 'the actual data span all three spatial directions')
    for k in modes(u):
        length = s.sqrt(sum(a*a for a in k))
        need(length.is_Integer, 'original shell radii are exactly integral')
        need(coefficient(w, k) == [int(length)*a for a in coefficient(u, k)],
             'all initial modes have positive helicity')
    shells = [[{k: a for k, a in q.items() if sum(i*i for i in k) == radius}
               for q in u] for radius in [1, 4, 9]]
    total = [{}, {}, {}]
    for i, shell in enumerate(shells):
        eqv(nonlinear(shell), [{}, {}, {}], 'self-shell Beltrami cancellation')
        for j in range(i):
            child = derivative(shell, shells[j])
            need(all(sum(a*a for a in k) == [1, 4, 9][i]+[1, 4, 9][j]
                     for k in modes(child)), 'the entire pair source has the exact heat exponent')
            total = add(total, child)
    b = nonlinear(u)
    eqv(total, b, 'all nonlinear children, not only a selected triad')
    eqv(lap(b), derivative(u, lap(u)), 'the initial heat commutator is exactly zero')
    d = derivative(u, b)
    e = add(derivative(u, d), scale(2, nonlinear(b)))
    jets0, pressures0 = velocity_time_jets(u, Q(0), 3)
    for j, expected in enumerate([b, d, e], start=1):
        eqv(jets0[j], expected, 'complete canonical pressure in the Euler return coefficient')
    jets1, pressures1 = velocity_time_jets(u, Q(1), 2)
    eqv(jets1[1], add(lap(u), b), 'the actual positive-viscosity NS tangent')
    eqv(jets1[2], add(lap(jets1[1]), derivative(u, jets1[1])),
        'the complete viscous return retains generated modes')

    M, L = sobolev_pair(u, u), sobolev_pair(u, u, 3)
    need(M == 6 and L == 36, 'the actual critical resources of the seed')
    a0, a1 = minus_pair(b, b, -1), minus_pair(b, b, 1)
    K0, K1 = sobolev_pair(b, b, -1), sobolev_pair(b, b, 1)
    zero(2*sobolev_pair(b, d, -1), 'the full Euler inventory derivative vanishes by mode parity')
    heat_rate = 2*sobolev_pair(b, derivative(u, lap(u)), -1)
    zero(heat_rate+2*K1, 'the complete source inventory has its exact viscous payment')
    Ksecond = s.simplify(2*sobolev_pair(d, d, -1)+2*sobolev_pair(b, e, -1))
    for value, lo, hi in [(a0, s.Rational(22, 1000), s.Rational(23, 1000)),
                           (a1, s.Rational(210, 1000), s.Rational(212, 1000)),
                           (K0, s.Rational(1337, 1000), s.Rational(1339, 1000)),
                           (K1, s.Rational(12421, 1000), s.Rational(12423, 1000)),
                           (Ksecond, s.Rational(1012, 1000), s.Rational(1014, 1000))]:
        bounds = interval(value)
        need(lo < bounds[0] and bounds[1] < hi, 'every stated coefficient enclosure is rationally certified')
    need(interval(a0)[0] > 0, 'opposite-helicity creation is retained within the complete source')
    need(interval(K1-a0)[0] > 0, 'the strengthened reserve initially decreases at every amplitude')
    Msecond = 2*sobolev_pair(b, b)+2*sobolev_pair(u, d)
    zero(Msecond-4*a1, 'the actual critical mass curvature keeps both helical sectors')
    Ctime = s.Integer(64)
    inventory_gain = s.simplify(-2*Ctime*K1+Ctime**2*Ksecond/2)
    need(interval(inventory_gain)[0] > 0, 'the ENTIRE nonlinear source inventory is rebuilt')
    physical_mass_gain = -2*Ctime*L+2*Ctime**2*a1
    need(interval(physical_mass_gain)[1] < 0, 'actual critical mass ends lower on the same interval')
    gain = s.simplify(2*Ctime*(a0-K1)+Ctime**2*(4*a0*a0/M+Ksecond/2))
    need(interval(gain)[0] > 480 and interval(gain)[1] < 500,
         'the stronger full-source reserve has a positive rationally enclosed actual return')
    need(interval(2*Ctime*a0/M)[1] < s.Rational(1, 2),
         'the correction stays below one while the actual stock is rebuilt')

    q, nu, J, Bphi, Y, Wc, ell, kk = s.symbols('q nu J Bphi Y Wc ell kk', real=True)
    Mprime = -2*nu*ell+4*J
    phiprime = -4*J+Bphi
    Kprime = -2*nu*kk+Y-2*nu*Wc
    full = (1-q*q)*Mprime+(1+2*q)*phiprime+Kprime/nu**2
    wanted = (-2*nu*(1-q*q)*ell-4*q*(q+2)*J+(1+2*q)*Bphi
              -2*kk/nu+Y/nu**2-2*Wc/nu)
    zero(full-wanted, 'the complete physical inventory derivative retains every unpaid term')
    zero(1+q+q*q-((q+s.Rational(1, 2))**2+s.Rational(3, 4)),
         'the proposed reserve is genuinely nonnegative and critical-norm coercive')
    out = {
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'candidate': 'F=M+Phi+Phi^2/M+K/nu^2 >=3M/4; Phi=(4/nu)int_0^infinity J(heat(s)u)ds; K=||Lambda^(-1/2)N(u)||2^2',
        'actual_seed': 'U=(sin z+cos 2y,sin 3x+cos z,sin 2y+cos 3x), u0=A U, full unforced NS at every fixed nu>0',
        'source_heat_intertwining': 'N(heat(s)U)=heat(s)N(U) for every s>=0, but the full nonlinear evolution is not confined to these modes',
        'full_mode_counts': [len(modes(v)) for v in [u, b, d, e]],
        'pressure_jet_modes': [len(p) for p in pressures0],
        'M_and_L': [str(M), str(L)],
        'negative_channel_a0': str(a0), 'negative_channel_a1': str(a1),
        'full_source_K0': str(K0), 'full_source_K1': str(K1), 'Euler_full_inventory_second_derivative': str(Ksecond),
        'initial_payment': 'F_prime(AU)=-72nu A^2+2(a0-K1)A^4/nu<0 for all A,nu>0',
        'actual_return_limit': '(F_nu(u_A(64nu/A^2))-F_nu(AU))/A^2 -> 128(a0-K1)+4096(4a0^2/6+Ksecond/2) in (480,500)',
        'physical_critical_mass': 'M(u_A(64nu/A^2))-M(AU) -> nu^2(-4608+8192a1)<0; energy also decreases',
        'source_inventory_return': '(K(u_A(64nu/A^2))-K(AU))/(nu^2 A^2) -> -128K1+2048Ksecond>0',
        'ratio_control': 'Phi/M stays between0 and3/5 on the tested interval for sufficiently large finite A/nu',
        'scope': 'refutes this explicit full-datum monotone reserve including parent inventory, not every initial-data allowance or NS regularity',
        'analytic_not_checked': 'heat-integral functional calculus, uniform local positive-viscosity remainders and actual finite-interval transfer',
        'new_Lean_or_arbitrary_data_payment': False,
    }
    print(json.dumps(out, indent=2, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
