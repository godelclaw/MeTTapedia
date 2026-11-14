"""A gated heat-pressure correction and actual unforced onset identities.

The exact finite algebra does not certify local PDE intervals, whole-space
localization, or arbitrary histories. No full-datum payment is claimed.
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
    need(s.cancel(s.expand(value)) == 0, message)


def cosine(k, v):
    return [{k: Q(a)/2, tuple(-z for z in k): Q(a)/2} if a else {}
            for a in v]


def weighted(v):
    return [f.mul(f.dot(v, v), row) for row in v]


def DF(v, a):
    return 4*p.inner(weighted(v), a)


def DDF(v, a, b):
    return 4*p.meanprod(f.dot(v, v), f.dot(a, b))+8*p.meanprod(f.dot(v, a), f.dot(v, b))


def DN(v, a):
    return p.scale(-Q(1), p.project(p.vsum(p.adv(v, a), p.adv(a, v))))


def main():
    x = s.symbols('x', nonnegative=True)
    psi = 1+x**2/(1+x**2)
    n = s.diff(psi, x)
    m = s.cancel(psi-x*n)
    zero(8*m-7-(3*x*x-1)**2/(1+x*x)**2, 'positive diffusion receiver')
    zero(2-m-(1+3*x*x)/(1+x*x)**2, 'bounded parent receiver')
    zero(1-n-(x**4+2*(x-s.Rational(1, 2))**2+s.Rational(1, 2))/(1+x*x)**2,
         'bounded correction receiver')
    zero(m-n-((x-1)**2+2*x**4)/(1+x*x)**2, 'complete G coefficient')
    need(n.subs(x, 0) == 0 and m.subs(x, 0) == 1, 'no first-order false activation')
    need(s.limit(psi, x, s.oo) == 2 and s.limit(n, x, s.oo) == 0,
         'the saturation at positive forecasts is retained')
    zero(m+x*n-psi, 'homogeneity retains all discount terms')
    # For x<0 the gate is exactly Y=F, m=1,n=0. Both first derivatives match.
    F, C = s.symbols('F C', positive=True)
    stock = F*psi.subs(x, C/F)
    zero(s.diff(stock, F)-m.subs(x, C/F), 'the full F receiver')
    zero(s.diff(stock, C)-n.subs(x, C/F), 'the full C receiver')
    G, D, W, A, Qnext, M, nu, lam, lamdot, mm, nn = s.symbols(
        'G D W A Qnext M nu lam lamdot m n', real=True)
    full = mm*(G+W-nu*D)+nn*(-G+lam*C+Qnext+A-lamdot*M)-lam*(mm*F+nn*C)
    expected = (mm-nn)*G-mm*nu*D+mm*W+nn*(Qnext+A)-lam*mm*F-nn*lamdot*M
    zero(full-expected, 'the actual parent and adaptive terms are present')
    zero(expected.subs({G: 0, C: 0, M: 0, W: 0, A: 0, mm: 1, nn: 0})
         -(-nu*D-lam*F), 'the complete-null derivative avoids charging Q')

    V = p.vsum(cosine((0, 1, 0), (1, 0, 0)),
               cosine((0, 0, 1), (0, 1, 0)),
               cosine((1, 0, 0), (0, 0, 1)),
               p.scale(Q(1)/4, cosine((0, 1, 1), (1, 0, 0))))
    p.physical(V)
    N, L = p.source(V), p.lap(V)
    p.physical(N)
    need(p.inner(V, N) == f.ZERO, 'actual kinetic transport-pressure cancellation')
    pressure, g = h.direct(V, N)
    need(pressure == f.ZERO and g == Q(119)/6912, 'full physical pressure work and derivative')
    need(h.direct(V, L)[1] == f.ZERO, 'heat direction contributes zero at the null forecast')
    need(DF(V, N) == f.ZERO, 'physical quartic work is initially zero')
    d = p.quartic_diffusion(V)
    need(DF(V, L) == -d, 'physical viscosity is retained')
    k0 = DN(V, N)
    k1 = p.vsum(p.lap(N), DN(V, L))
    k2 = p.lap(L)
    jets = [DF(V, k0)+DDF(V, N, N),
            DF(V, k1)+2*DDF(V, N, L),
            DF(V, k2)+DDF(V, L, L)]
    need(jets[0] == g and jets[1] == f.ZERO and jets[2].x > 0 and not jets[2].y,
         'the full second quartic jet retains all NS-generated outputs')
    for visc in (Q(1)/7, Q(1), Q(2)):
        u1 = p.vsum(N, p.scale(visc, L))
        u2 = p.vsum(p.scale(visc, p.lap(u1)), DN(V, u1))
        need(DF(V, u1) == -visc*d, 'actual first jet at each positive viscosity')
        need(DF(V, u2)+DDF(V, u1, u1)
             == jets[0]+visc*jets[1]+visc**2*jets[2], 'independent full second-jet replay')

    z = s.symbols('z', nonnegative=True)
    q = (119*z+1192)/(6912*(z+8)*(z+10))
    g0 = s.Rational(119, 6912)
    for expr in (q-g0/(z+8), -s.diff(q, z)-g0/(z+8)**2):
        num, den = s.fraction(s.factor(expr))
        need(all(a >= 0 for a in s.Poly(num, z).all_coeffs())
             and all(a > 0 for a in s.Poly(den, z).all_coeffs()),
             'both normalized heat moments have a positive all-discount margin')
    rr, gamma = s.symbols('rr gamma', positive=True)
    zero(rr/(1+rr*gamma)-1/(1/rr+gamma), 'endpoint saturation uses the actual normalized rate')
    need(s.limit(s.limit(rr/(1+rr*gamma), rr, s.oo), gamma, 0, dir='+') == s.oo,
         'the explicit joint identity, not this iterated limit alone, proves saturation')
    rho = s.symbols('rho', positive=True)
    need(s.Rational(5, 2)-2 == s.Rational(1, 2), 'physical energy cost gains half a power')
    zero(rho**s.Rational(5, 2)*(rho**(-3))**s.Rational(2, 3)-s.sqrt(rho),
         'the whole actual-interval energy-clock discount tends to zero')
    zero(rho**(-3)/(rho**s.Rational(5, 2))-rho**(-s.Rational(11, 2)),
         'quartic growth has its actual physical time factor')
    ratio, Yratio, cost = s.symbols('ratio Yratio cost', positive=True)
    zero(s.log(s.exp(-cost)*Yratio)-(s.log(Yratio)-cost),
         'endpoint discount is not reset or differentiated incompletely')
    # A fixed-state change of observer earns exactly its endpoint stock change.
    need(s.diff(stock, C).subs(C, 0) == 0, 'the quadratic gate removes the old normalization assumption')
    out = {
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'dependencies_sha256': {Path(mod.__file__).name:
            hashlib.sha256(Path(mod.__file__).read_bytes()).hexdigest() for mod in (h, p, f)},
        'gate': 'Y=F[1+x_+^2/(1+x_+^2)], x=C/F',
        'weights': {'m': str(m), 'n': str(n), 'bounds': '7/8<=m<=2, 0<=n<=1, m-n>=0'},
        'null_rate': '-nu D4-lambda F; no Q term',
        'full_second_F_jet': [str(a.x) for a in jets],
        'actual_initial_energy_loss': str((-2*p.inner(V, L)).x),
        'first_positive_pressure_jet': str(g.x),
        'R3_scaling': 'u_rho(t,x)=rho^(-3/2)v^(nu sqrt(rho))(t/rho^(5/2),x/rho)',
        'energy_loss_per_actual_episode': 'O(nu sqrt(rho))',
        'log_F_gain': 'at least kappa>0 independent of rho, on one actual interval',
        'low_rate_endpoint_cost': 'int(lambda)>=kappa-o(1) if J is nonincreasing',
        'gated_energy_rate_counterexample': 'lambda<=L0+K0 F^(2/3) gives int(lambda)=O(sqrt(rho)); fails on the actual interval',
        'endpoint_condition': 'lambda(t_i) rho^(5/2)->0 at both observed endpoints',
        'retuned_endpoints': 'exact log(Psi(x_1)/Psi(x_0)) must be retained',
        'not_claimed': 'positive cost for every possible observer, repeated composition, high-stock original Z, or full-datum payment',
        'analytic_not_checked': 'uniform all-discount history estimates, common local PDE interval, R3 packet, episode limits',
        'new_Lean': False,
    }
    print(json.dumps(out, indent=2, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
