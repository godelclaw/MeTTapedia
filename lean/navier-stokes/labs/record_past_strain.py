"""Exact checks for a paid past-strain contribution at vorticity records.

Heat-kernel and physical-history bounds are analytic, not new Lean proofs.
The Fourier pairs and noncommuting matrices below are operator fixtures,
not constructed pairs of past/current NS states or a global NS solution.
"""
import hashlib
import json
from pathlib import Path
import sympy as s
import passive_pressure_heat_return as h

p, f, Q = h.p, h.f, h.Q


def need(ok, message):
    if not bool(ok):
        raise ArithmeticError(message)


def zero(value, message):
    need(s.simplify(value) == 0, message)


def heat(v):
    # This exact multiplier is exp(nu*lag*Delta) with nu*lag=log(2).
    return [{k: a/Q(2)**sum(z*z for z in k) for k, a in row.items()}
            for row in v]


def cosine(k, v):
    return [{k: Q(a)/2, tuple(-z for z in k): Q(a)/2} if a else {}
            for a in v]


def strain(v):
    B = f.jac(v)
    return [[f.scale(Q(1)/2, f.add(B[i][j], B[j][i])) for j in range(3)]
            for i in range(3)]


def main():
    t = s.symbols('t', positive=True)
    x = s.symbols('x', real=True)
    I0 = s.integrate(s.exp(-x*x/(2*t)), (x, -s.oo, s.oo))
    I2 = s.integrate(x*x*s.exp(-x*x/(2*t)), (x, -s.oo, s.oo))
    kernel_squared = s.simplify(I2*I0**2/(4*t*t*(4*s.pi*t)**3))
    zero(kernel_squared-s.sqrt(2)/(128*s.pi**s.Rational(3, 2)*t**s.Rational(5, 2)),
         'the full physical R3 gradient-kernel L2 norm')
    j, n = s.symbols('j n', integer=True, nonnegative=True)
    cost = 20/((j+4)*(j+5))
    zero(cost-20*(1/(j+4)-1/(j+5)), 'one telescoping original bank')
    partial = s.summation(cost, (j, 0, n))
    zero(partial-(5-20/(n+5)), 'every finite number of record windows')
    need(s.limit(partial, n, s.oo) == 5, 'the same finite bank covers all record counts')
    need(2*s.Rational(20, 64)**2 < s.Rational(1, 4),
         'at sufficiently high original-threshold records the recent curl supplies at least one half')
    lag, B = s.symbols('lag B', positive=True)
    lag_j = lag*(2**(-j)*(j+4)*(j+5)/20)**s.Rational(4, 5)
    h_j = 1/(B*2**j)
    zero(lag_j**(-s.Rational(5, 4))*h_j
         -lag**(-s.Rational(5, 4))*cost/B, 'all lag and vorticity-time powers')
    ratio_power = (j+6)/(2*(j+4))
    zero(s.Rational(3, 4)-ratio_power-j/(4*(j+4)), 'all lags remain below the original lag')
    zero(2**j*(lag_j/lag)**s.Rational(5, 4)-(j+4)*(j+5)/20,
         'the age retains the energy exponent four fifths')
    a = s.symbols('a', real=True)
    zero(1-s.Rational(5, 4)*s.Rational(4, 5), 'pure energy-age powers are exactly borderline')
    zero(-s.Rational(1, 2)-2+s.Rational(5, 2), 'the R3 original bank respects NS dilation')
    speed, heat_lap, source = s.symbols('lag_prime heat_lap source', real=True)
    zero(speed*heat_lap+(1-speed)*(heat_lap+source)
         -(heat_lap+(1-speed)*source), 'a moving lag retains its delayed source factor')

    past = p.vsum(cosine((0, 1, 0), (1, 0, 0)),
                  cosine((0, 0, 1), (0, 1, 0)),
                  cosine((1, 0, 0), (0, 0, 1)),
                  p.scale(Q(1)/4, cosine((0, 1, 1), (1, 0, 0))))
    current = p.vsum(past, p.scale(Q(1)/4, p.source(past)))
    old = heat(past)
    recent = p.vsum(current, p.scale(-Q(1), old))
    for v in (past, current, old, recent):
        p.physical(v)
    delayed = heat(p.source(past))
    need(p.inner(delayed, delayed).x > 0, 'the delayed nonlinear source is not erased')
    for nu in (Q(1), Q(2)/7):
        old_t = heat(p.vsum(p.scale(nu, p.lap(past)), p.source(past)))
        p.equal(old_t, p.vsum(p.scale(nu, p.lap(old)), delayed),
                'the past-boundary observer is not a freely decaying heat flow')
        current_t = p.vsum(p.scale(nu, p.lap(current)), p.source(current))
        recent_t = p.vsum(current_t, p.scale(-Q(1), old_t))
        p.equal(recent_t, p.vsum(p.scale(nu, p.lap(recent)), p.source(current),
                                p.scale(-Q(1), delayed)), 'both full NS source endpoints remain')
    S, Sold, Srecent = map(strain, (current, old, recent))
    for i in range(3):
        for k in range(3):
            f.equal(S[i][k], f.add(Sold[i][k], Srecent[i][k]), 'complete strain decomposition')
    xi = [Q(1)/3, Q(2)/3, Q(2)/3]
    need(sum(a*a for a in xi) == Q(1), 'the observed direction is unit length')
    scalar = lambda mat: f.add(*(f.scale(xi[i]*xi[k], mat[i][k])
                                for i in range(3) for k in range(3)))
    f.equal(scalar(S), f.add(scalar(Sold), scalar(Srecent)), 'use the SAME actual direction in both terms')

    # This guards a tempting but invalid replacement of the actual direction.
    # It is trace-free matrix algebra, not a finite-energy fluid construction.
    D = s.diag(4, s.Rational(1, 4), 1)
    R = s.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 1]])
    full_J = D.inv()*R*D
    recent_J = D.inv()*D
    generator = s.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 0]])
    need(generator+generator.T == s.zeros(3), 'the inserted rotation has zero symmetric strain')
    need(full_J.det() == 1 and recent_J == s.eye(3), 'volume and recent-only cancellation')
    need((full_J*s.Matrix([1, 0, 0])).dot(full_J*s.Matrix([1, 0, 0])) == 256,
         'old rotation still changes the later stretching direction')

    out = {
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'dependencies_sha256': {Path(mod.__file__).name:
            hashlib.sha256(Path(mod.__file__).read_bytes()).hexdigest() for mod in (h, p, f)},
        'R3_kernel_norm_squared': str(kernel_squared),
        'original_budget': '5 K0, K0=C_D sqrt(E0)/(B (nu*lag)^(5/4))',
        'lag_j': 'lag*[2^(-j)(j+4)(j+5)/20]^(4/5)',
        'window_j': '1/(B 2^j) before the first vorticity record',
        'charge_j_over_K0': str(cost), 'remaining_majorant_after_n': '20 K0/(n+5)',
        'moving_lag_boundary_source': '(1-lag_prime)*heat_lag N(u(t-lag))',
        'delayed_source_nonzero': True,
        'noncommuting_matrix_scope': 'algebra only; actual transported directions cannot be replaced by recent-only directions',
        'directional_payment_scope': 'all arbitrary-flow first-record windows, including generated past; not all physical time',
        'remaining_bill': 'complete recent signed deformation, record gaps and all original boundary memory',
        'actual_record_consumer': 'if (j+4)(j+5)>=64 K0, ||curl c_j(t_j)||infinity>=Omega_j/2',
        'Tao_or_forced_exclusion': False,
        'analytic_not_checked': 'kernel inequalities, local entry thresholds, actual PDE histories and stochastic representation',
        'new_Lean_or_arbitrary_data_continuation': False,
    }
    print(json.dumps(out, indent=2, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
