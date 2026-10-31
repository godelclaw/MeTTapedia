"""Exact source splits and scalar prices for bounded NS parent fields.

The heat-kernel envelopes, functional inequalities and physical prefix
payment are analytic arguments. This checker proves no NS history cap
for the remaining two-high-parent source and adds no Lean certificate.
"""
import json
import sympy as s


def need(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(expr, label):
    need(s.simplify(expr) == 0, label)


def clean(f):
    out = {}
    for k, v in f.items():
        q = s.expand(v)
        if q != 0:
            out[k] = q
    return out


def add(*fields):
    out = {}
    for f in fields:
        for k, v in f.items():
            out[k] = out.get(k, 0)+v
    return clean(out)


def scale(c, f):
    return clean({k:c*v for k, v in f.items()})


def times(f, g):
    out = {}
    for k, v in f.items():
        for ell, w in g.items():
            m = tuple(a+b for a, b in zip(k, ell))
            out[m] = out.get(m, 0)+v*w
    return clean(out)


def dx(f, j):
    return clean({k:s.I*k[j]*v for k, v in f.items()})


def vadd(*vectors):
    return [add(*(v[j] for v in vectors)) for j in range(3)]


def vscale(c, v):
    return [scale(c, f) for f in v]


def div(v):
    return add(*(dx(v[j], j) for j in range(3)))


def curl(v):
    return [add(dx(v[2], 1), scale(-1, dx(v[1], 2))),
            add(dx(v[0], 2), scale(-1, dx(v[2], 0))),
            add(dx(v[1], 0), scale(-1, dx(v[0], 1)))]


def adv(v, w):
    return [add(*(times(v[j], dx(f, j)) for j in range(3))) for f in w]


def Lie(v, w):
    return vadd(adv(w, v), vscale(-1, adv(v, w)))


def exact(v, w, label):
    for a, b in zip(v, w):
        for value in add(a, scale(-1, b)).values():
            zero(value, label)


def harmonic(k, v, sine=False):
    neg = tuple(-x for x in k)
    need(sum(x*y for x, y in zip(k, v)) == 0, 'incompressible input polarization')
    return [{k:a/(2*s.I) if sine else s.Rational(a, 2),
             neg:-a/(2*s.I) if sine else s.Rational(a, 2)} if a else {} for a in v]


def heat(v, q):
    return [clean({k:q**sum(j*j for j in k)*a for k, a in f.items()}) for f in v]


def source(v):
    B = adv(v, v)
    D = div(B)
    pressure = {k:s.expand(a/sum(j*j for j in k)) for k, a in D.items() if any(k)}
    N = vscale(-1, vadd(B, [dx(pressure, j) for j in range(3)]))
    need(not div(N), 'full projected NS source is solenoidal')
    poisson = add({k:-sum(j*j for j in k)*a for k, a in pressure.items()}, D)
    need(not poisson, 'canonical pressure retains the complete quadratic Poisson source')
    exact(curl(N), vscale(-1, curl(B)), 'pressure is removed by curl, not by omitting its source')
    return N, pressure


def physical(v):
    need(not div(v), 'actual spatial divergence vanishes')
    for f in v:
        for k, a in f.items():
            zero(f.get(tuple(-j for j in k), 0)-s.conjugate(a), 'reality of every Fourier field')


def energy(v, order=0):
    return s.simplify(sum(sum(sum(j*j for j in k)**order*a*s.conjugate(a)
                             for k, a in f.items()) for f in v))


def source_splits():
    p = vadd(harmonic((0, 1, 0), (1, 0, 0), True),
             harmonic((0, 0, 1), (0, 2, 0), True),
             harmonic((1, 0, 0), (0, 0, 3), True))
    r = vadd(harmonic((3, 1, 0), (1, -3, 2)),
             harmonic((-2, -1, 0), (1, -2, 3)))
    q = s.symbols('q', positive=True, real=True)
    u = vadd(p, r)
    wp, w = curl(p), curl(u)
    tri_parent = vadd(harmonic((0, 1, 0), (1, 0, 0), True),
                      harmonic((1, 0, 0), (0, 0, 2), True))
    tri_current = vadd(tri_parent, harmonic((2, 1, 0), (0, 0, 3)))
    rows = []
    for name, current, parent in [('coupled_multiscale', u, p),
                                  ('initial_cyclic', p, p),
                                  ('triangular_remainder', tri_current, tri_parent),
                                  ('constant_parent', u, [{(0, 0, 0):s.Integer(1)},
                                                          {(0, 0, 0):s.Integer(2)},
                                                          {(0, 0, 0):s.Integer(-1)}])]:
        remainder = vadd(current, vscale(-1, parent))
        physical(current);physical(parent);physical(remainder)
        Nu, pressure_u = source(current)
        Nr, pressure_r = source(remainder)
        omega, wp = curl(current), curl(parent)
        full = heat(curl(Nu), q)
        rr = heat(curl(Nr), q)
        parent_source = vadd(full, vscale(-1, rr))
        exact(parent_source, heat(vadd(Lie(parent, omega), Lie(remainder, wp)), q),
              'every original and mixed quadratic term is retained')
        ref = Lie(heat(parent, q), heat(omega, q))
        commutator = vadd(heat(Lie(parent, omega), q), vscale(-1, ref))
        mixed = heat(Lie(remainder, wp), q)
        Gamma = vadd(commutator, mixed)
        exact(parent_source, vadd(ref, Gamma), 'the full parent source reconstructs with the joint commutator')
        exact(full, vadd(ref, Gamma, rr), 'every NS output and phase survives the source decomposition')
        if name == 'constant_parent':
            need(not any(Gamma), 'constant translation has zero mixed defect and no derivative-price bill')
        if name == 'triangular_remainder':
            need(not any(Nr) and any(Gamma), 'zero pure remainder source retains nonzero mixed work, now paid')
        if name == 'coupled_multiscale':
            need(any(Gamma) and any(commutator) and any(mixed), 'both covariance and cross-parent terms are genuinely present')
            need(any(k == (1, 0, 0) for f in rr for k in f), 'two high inputs create a retained low output')
            need(any(sum(j*j for j in k)>1 for f in parent_source for k in f),
                 'a low parent can create an output above its input band')
            projected = [{k:a for k, a in f.items() if sum(j*j for j in k)<=4} for f in current]
            exact(projected, parent, 'the fixture parent is the actual orthogonal input projection at K=2')
            zero(energy(current)-energy(parent)-energy(remainder), 'one exact orthogonal energy account for all components')
            zero(energy(omega)-energy(current, 1), 'L2 curl-gradient identity without a pointwise substitution')
        rows.append({'fixture':name, 'complete_curl_source_modes':len(set().union(*(f for f in full))),
                     'pressure_modes':len(pressure_u), 'remainder_pressure_modes':len(pressure_r),
                     'Gamma_modes':len(set().union(*(f for f in Gamma))),
                     'scope':'exact smooth spatial operators, not a claimed later solution snapshot'})
    return rows


def covering_obstruction():
    base = vadd(harmonic((0, 1, 0), (1, 0, 0), True),
                harmonic((0, 0, 1), (0, 1, 0), True),
                harmonic((1, 0, 0), (0, 0, 1), True))
    N, _ = source(base)
    q = s.symbols('q', positive=True, real=True)
    m = 3
    def cover(v, amplitude):
        return [{tuple(m*x for x in k):amplitude*a for k, a in f.items()} for f in v]
    covered = cover(base, m)
    low = [{k:a for k, a in f.items() if sum(j*j for j in k)<=4} for f in covered]
    need(not any(low), 'the fixed input filter removes no parent on the invariant covering subspace')
    Nc, _ = source(covered)
    exact(heat(curl(Nc), q), cover(heat(curl(N), q**(m*m)), m**4),
          'covering retains the full exact nonlinear heat source')
    need(all(sum(j*j for j in k)>=m*m for f in curl(Nc) for k in f),
         'all nonzero outputs are above the fixed smooth output filter as well')
    return 'p=0,r=u on the invariant N=3 subspace; high-high-high retains full NS, no uniform cutoff gain'


def score_and_clock():
    W, rho, M, b, ell = s.symbols('W rho M b ell', positive=True)
    P, G = W/rho, M*s.sqrt(W/rho)
    zero(s.powsimp(P**s.Rational(1, 6)*G, force=True)-M*W**s.Rational(2, 3)*rho**s.Rational(-2, 3),
         'the complete gradient term has a sub-energy power')
    Ascore = M*M*W**s.Rational(3, 2)*rho**s.Rational(-7, 4)
    K = M*W/rho
    zero(s.powsimp((Ascore*K)**s.Rational(1, 3), force=True)
         -M*W**s.Rational(5, 6)*rho**s.Rational(-11, 12),
         'the weighted score gains integrability for the full mixed value term')
    zero(s.integrate(rho**s.Rational(-2, 3), (rho, 0, ell))-3*ell**s.Rational(1, 3),
         'the first heat endpoint is integrable')
    zero(s.integrate(rho**s.Rational(-11, 12), (rho, 0, ell))-12*ell**s.Rational(1, 12),
         'the second heat endpoint is integrable')
    x = s.symbols('x', nonnegative=True)
    zero(1+2*x**3-3*x*x-(x-1)**2*(2*x+1), 'the q=2/3 Bellman comparison')
    zero(1+5*x**6-6*x**5-(x-1)**2*(5*x**4+4*x**3+3*x*x+2*x+1),
         'the q=5/6 Bellman comparison')
    E, T, C0, nu, Z = s.symbols('E T C0 nu Z', positive=True)
    L = E/(2*nu)+C0*T
    zero(s.diff(L, E)*(-2*nu*Z)-s.diff(L, T)+Z+C0,
         'the actual energy and remaining horizon pay W=Z+C0')
    for q in [s.Rational(2, 3), s.Rational(5, 6)]:
        bank = T**(1-q)*L**q
        negative = 2*nu*Z*s.diff(bank, E)+s.diff(bank, T)
        target = (1-q)*(L/T)**q+q*(T/L)**(1-q)*(Z+C0)
        zero(s.powsimp(negative-target, force=True), 'the remaining-value derivative has its exact HJB form')
    return {'pointwise_Gamma_price':'C_D(M1+M2)/nu [(Z+C0)^(2/3)+b^(-1/3)(Z+C0)^(5/6)]',
            'remaining_bank':'C_D(M1+M2)/nu [T^(1/3)L^(2/3)+b^(-1/3)T^(1/6)L^(5/6)], L=E/(2nu)+C0T',
            'physical_scope':'all actual unforced prefixes with original parent derivative bounds',
            'gain_scope':'integrable linear-parent source; no full quadratic or all-scale critical gain'}


def log_output_payment():
    E, E0, T, nu, ell, a0, a1, Z = s.symbols('E E0 T nu ell a0 a1 Z', positive=True)
    x, y = s.symbols('x y', nonnegative=True)
    stock = a0*T+a1*T*s.log(1+ell*E/(2*nu*E0*T))
    negative = s.diff(stock, T)+2*nu*Z*s.diff(stock, E)
    ex, ey = ell*E/(2*nu*E0*T), ell*Z/E0
    zero(negative-a0-a1*(s.log(1+ex)+(ey-ex)/(1+ex)),
         'the actual energy derivative gives the exact logarithmic tangent price')
    gap = s.log(1+x)+(y-x)/(1+x)-s.log(1+y)
    zero(s.diff(gap, y)-(y-x)/((1+x)*(1+y)),
         'the logarithmic tangent gap has its global minimum at y=x')
    zero(gap.subs(y, x), 'the logarithmic payment gap vanishes at its minimum')
    zero(s.limit(T*s.log(1+ell*E/(2*nu*E0*T)), T, 0, dir='+'),
         'the remaining log value is zero at the horizon')
    original = stock.subs(E, E0)
    zero(original-a0*T-a1*T*s.log(1+ell/(2*nu*T)),
         'the complete original low-output allowance has no future quantity')
    return {'value':'a0T+a1T log(1+ell E/(2nu E0 T))',
            'original_cap':'a0H+a1H log(1+ell/(2nuH))',
            'resource':'actual Eprime=-2nu Z and concavity of log; all prefixes',
            'final_balance':'Jstarprime+Q<=1_(Omega>2b)R_rr,hi, undiscounted and still unpaid',
            'earlier_discount':'valid but unnecessary for this stronger energy-paid low-output component'}


def main():
    print(json.dumps({'source_splits':source_splits(), 'scalar_prices':score_and_clock(),
                      'covering_obstruction':covering_obstruction(),
                      'log_output_payment':log_output_payment(),
                      'exact_remainder':'Hrho curlN(r) tested against FULL current curl; r is not autonomous NS',
                      'fixed_input_boundary':'all low-input interactions paid, including high outputs; constants grow as K^(7/2)',
                      'observer':'unchanged full curl, so a bounded source-only input relabeling adds no observer switching derivative',
                      'new_Lean_certification':False,
                      'unconditional_R3_T3_regularity':'OPEN'},indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
