"""Finite checks for isotropic memory prepared by actual NS histories.

The full Wiener stability, memory limit and ordered physical-time transfer
are analytic in README.md. These scalar and Fourier fixtures do not prove
an arbitrary-data reserve or construct a finite-mode evolution.
"""
import json
import sympy as s
import mixed_parent_action as f
from stretching_intermittency import inner, meanprod, tangent


def tensor(u):
    return [[f.dx(u[i], j) for j in range(3)] for i in range(3)]


def product(A, B):
    return [[f.add(*(f.times(A[i][k], B[k][j]) for k in range(3)))
             for j in range(3)] for i in range(3)]


def pair(A, B):
    return s.expand(sum(meanprod(A[i][j], B[i][j]) for i in range(3) for j in range(3)))


def lap(u):
    return [{k:-sum(a*a for a in k)*v for k, v in q.items()} for q in u]


def main():
    a, nu, N, t, theta = s.symbols('a nu N t theta', positive=True)
    q = s.exp(-nu*N*N*t)
    memory = a*a*(1-q*q)*(1+q*q*s.cos(2*theta))/2
    forcing = 2*nu*a*a*N*N*q*q*s.cos(theta)**2
    f.zero(s.diff(memory, t)-nu*N*N*s.diff(memory, theta, 2)-forcing,
           'each complete diagonal heat-memory profile retains its oscillatory term')
    f.zero(memory.subs(t, 0), 'the real memory starts at zero')
    f.zero(s.integrate(memory, (theta, 0, 2*s.pi))/(2*s.pi)-a*a*(1-q*q)/2,
           'the remaining memory mass equals the spent fast kinetic energy per component')
    f.zero((a*a*(1-q*q)/2)*3+3*a*a*q*q/2-3*a*a/2,
           'all three fast parents spend one original energy, without replenishment')
    for integrand, value, label in [
        (3*a*q, 3*a/(nu*N*N), 'the full fast velocity has a short time allowance'),
        (3*a*N*q, 3*a/(nu*N), 'the fast material-strain dose tends to zero'),
        ((3*a*N*q)**2, 9*a*a/(2*nu), 'the fast gradient squared retains finite memory'),
        (9*a*a*N*q*q, 9*a*a/(2*nu*N), 'the full fast nonlinear source is retained and small in integrated chi0'),
    ]:
        f.zero(s.integrate(integrand, (t, 0, s.oo))-value, label)

    G = s.Matrix(3, 3, s.symbols('g0:9', real=True))
    eps = s.symbols('eps', real=True)
    c = s.symbols('c', positive=True)
    norm2 = lambda A: s.trace(A.T*A)
    metric = lambda A: s.eye(3)-A/s.sqrt(c*c+norm2(A))
    M = metric(c*s.eye(3))
    for value in M-s.eye(3)/2:
        f.zero(value, 'k=c is the same original memory normalization')
    dM = (metric(c*s.eye(3)+eps*G)).diff(eps).subs(eps, 0)
    for value in dM+G/(2*c)-s.eye(3)*s.trace(G)/(8*c):
        f.zero(value, 'the metric source derivative is not frozen at isotropy')

    v = f.vadd(f.harmonic((0, 1, 0), (1, 0, 0), True),
               f.harmonic((0, 0, 1), (0, 1, 0)),
               f.harmonic((1, 0, 0), (0, 0, 1)),
               f.harmonic((1, 1, 0), (0, 0, -1)))
    f.physical(v)
    nv, pv = f.source(v)
    f.need(bool(pv), 'the actual background has nonzero canonical pressure')
    f.need(s.Matrix(list(set().union(*v))).rank() == 3,
           'the full background has no invariant translation direction')
    B = tensor(v)
    Gv = product(B, list(map(list, zip(*B))))
    B2 = product(B, B)
    P = [[f.dx(f.dx(pv, i), j) for j in range(3)] for i in range(3)]
    D2 = sum(pair([[f.dx(q, k) for q in row] for row in B],
                  [[f.dx(q, k) for q in row] for row in B]) for k in range(3))
    traceG = f.add(*(Gv[i][i] for i in range(3)))
    quartic = pair(Gv, Gv)
    trace_square = meanprod(traceG, traceG)
    stretch = inner(f.curl(v), f.adv(f.curl(v), v))
    f.zero(pair(B, P), 'constant isotropic pressure contraction cancels for the full pressure')
    f.zero(pair(B, B2)+stretch, 'the full nonlinear gradient return equals actual vorticity stretching')
    A = s.symbols('A', positive=True)
    ut = f.vadd(f.vscale(A*A, nv), f.vscale(nu*A, lap(v)))
    Bt = tensor(ut)
    full_rate = pair([[f.scale(A, q) for q in row] for row in B], Bt)
    physical_gram = [[f.scale(A*A, q) for q in row] for row in Gv]
    memory_rate = [[f.scale(2*nu, q) for q in row] for row in physical_gram]
    trace_rate = f.add(*(memory_rate[i][i] for i in range(3)))
    metric_rate = [[f.add(f.scale(-1/(2*c), memory_rate[i][j]),
                         f.scale(1/(8*c), trace_rate) if i == j else {})
                    for j in range(3)] for i in range(3)]
    full_rate += pair(metric_rate, physical_gram)
    expected = A**3*stretch-nu*A*A*D2-nu*A**4*(4*quartic-trace_square)/(4*c)
    f.zero(full_rate-expected, 'the complete isotropic weighted-gradient rate keeps diffusion and memory production')
    rate = s.factor(full_rate.subs(c, A*A))
    threshold = s.simplify(nu*(D2+(4*quartic-trace_square)/4)/stretch)
    f.need(stretch > 0, 'a fully coupled physical background has positive integrated stretching')
    f.zero(rate-A*A*stretch*(A-threshold), 'the actual positive-rate threshold is exact')
    positive = s.simplify(rate.subs(A, 2*threshold))
    f.need(positive > 0, 'all finite positive viscosities have a strict positive reached rate')
    f.zero(rate.subs(A, 27*nu)-s.Rational(3645, 32)*nu**3,
           'one finite positive amplitude has the stated exact margin')
    coefficient = s.symbols('energy_weight', nonnegative=True)
    f.zero((rate-2*coefficient*nu*A*A*pair(B, B))
           -A*A*(8*A-(211+160*coefficient)*nu)/32,
           'a fixed nonnegative kinetic-energy weight only changes the quadratic threshold')

    fast = f.vadd(f.harmonic((0, 1, 0), (1, 0, 0), True),
                  f.harmonic((0, 0, 1), (0, 1, 0), True),
                  f.harmonic((1, 0, 0), (0, 0, 1), True))
    f.physical(fast)
    fastN, fastP = f.source(fast)
    f.need(bool(set().union(*fastN)), 'the three fast parents really interact')
    f.need(not fastP, 'only the initial fast pressure is zero, not its later evolution')
    _, pressure_rate = tangent(fast, f.vadd(fastN, f.vscale(nu, lap(fast))))
    f.need(bool(pressure_rate), 'the entire fast NS tangent generates nonzero canonical pressure')
    fastB = tensor(fast)
    fastG = product(fastB, list(map(list, zip(*fastB))))
    for i in range(3):
        for j in range(3):
            f.zero(fastG[i][j].get((0, 0, 0), 0)-(s.Rational(1, 2) if i == j else 0),
                   'the complete fast gradient source has isotropic spatial mean')
    return {
        'memory_equation': 'L_u C=2nu B B^T, C0=0; no deformation-moment reaction terms',
        'fast_heat_memory_diagonal': str(memory),
        'fast_source_modes': len(set().union(*fastN)),
        'fast_generated_pressure_rate_modes': len(pressure_rate),
        'background_energy': str(inner(v, v)),
        'background_enstrophy': str(pair(B, B)),
        'background_stretching': str(stretch),
        'background_gradient_diffusion': str(D2),
        'background_Gram_squared': str(quartic),
        'background_trace_Gram_squared': str(trace_square),
        'complete_weighted_rate_at_c_equals_A_squared': str(rate),
        'positive_rate_threshold': str(threshold),
        'full_initial_energy_with_fast_amplitude_sqrt2_A': str(A*A*inner(v, v)+3*A*A),
        'analytic_actual_history': 'arbitrary smooth periodic background, every finite fast amplitude; remainder sup chi0+nu int chi2=O(1/N), L2_t chi1=O(1/N)',
        'prepared_observation': 'at t_N=8logN/(nu N^2), u_N->v0 in chi0 and true C_N->a^2 I/2 in Linfinity; full BKM-dose difference O(1/N)',
        'ordered_limit': 'N->infinity at fixed positive later gap, then gap->0; no raw endpoint C2 convergence assumed',
        'decision': 'isotropic memory and zero frozen pressure commutator do not remove the full NS history or force monotone weighted-gradient payment',
        'limits': 'higher original norms and threshold grow; no refutation of a full-datum allowance, high-record estimate, arbitrary-data regularity or Ben mechanism; analytic, not Lean',
    }


if __name__ == '__main__':
    print(json.dumps(main(), indent=2, sort_keys=True))
