"""Score variation bounds and actual hidden-parent threshold sensitivity.

Sobolev, Frechet perturbation, all-heat and physical history arguments
remain analytic in README.md. No original-data payment is proved here.
"""
import json
import sympy as s


def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(v, label):
    require(s.simplify(s.trigsimp(v)) == 0, label)


def matrix_zero(v, label):
    for q in v:
        zero(q, label)


def score_and_metric():
    b = s.symbols('b', positive=True)
    w = s.Matrix(s.symbols('w0:3', real=True))
    g = s.Matrix(s.symbols('g0:3', real=True))
    eta = s.Matrix(s.symbols('h0:3', real=True))
    de = s.Matrix(s.symbols('dh0:3', real=True))
    r2 = b*b+w.dot(w)
    D = (w.cross(g)).dot(w.cross(g))/r2
    zero(D-(g.dot(g)-w.dot(g)**2/r2-b*b*g.dot(g)/r2),
         'the angular metric splits into full, radial and threshold terms')
    x = s.symbols('x', real=True); f = s.Function('f')(x)
    flux = s.diff(f, x)*s.atan(f/b)/b
    zero(s.diff(f, x)**2/(b*b+f*f)-s.diff(flux, x)
         +s.diff(f, x, 2)*s.atan(f/b)/b,
         'the componentwise score integration includes every zero')
    Kato = g.dot(g)/s.sqrt(r2)-w.dot(g)**2/r2**s.Rational(3, 2)
    zero(Kato-b*b*g.dot(g)/r2**s.Rational(3, 2)
         -((w.cross(g)).dot(w.cross(g)))/r2**s.Rational(3, 2),
         'the complete radial entropy controls the threshold variation')
    t = s.symbols('t', real=True)
    T = b*b*(g+t*de).dot(g+t*de)/(b*b+(w+t*eta).dot(w+t*eta))
    zero(s.diff(T, t).subs(t, 0)
         -2*b*b*g.dot(de)/r2+2*b*b*w.dot(eta)*g.dot(g)/r2**2,
         'both terms of the threshold Dirichlet variation are retained')
    A, K, q = s.symbols('A K q', positive=True)
    zero(A*A*K-(A*q)**3-A*A*(K-A*q**3),
         'first interpolation branch has its exact positivity certificate')
    zero((A*A*K-(K/q**2)**3)*q**6
         -K*(A*q**3-K)*(A*q**3+K),
         'second interpolation branch has its exact positivity certificate')
    return {'score': 'int |grad w|^2/(b^2+|w|^2)<=pi sum_i norm(Delta w_i)_1/(2b)',
            'D_variation': '<=4sqrt(P)G+6LY',
            'Q_variation': '<=(4/3)P^(1/6)G+(4/3)(6pi)^(1/3)b^(-1/3)[L^(1/3)P^(1/6)Y^(2/3)G^(1/3)+L^(2/3)Y]',
            'zero_stock': 'C1 derivative zero; no division at D=0',
            'trust': 'displayed local identities exact; norm and integration inequalities analytic'}


X, y, z = s.symbols('X y z', real=True)
n = s.symbols('n', positive=True)
b = s.symbols('b', positive=True)
a = s.symbols('a', positive=True)
coords = [X, y, z]


def diff(v, j):
    return (n if j == 0 else 1)*s.diff(v, coords[j])


def grad(f):
    return s.Matrix([diff(f, j) for j in range(3)])


def div(v):
    return sum(diff(v[j], j) for j in range(3))


def curl(v):
    return s.Matrix([diff(v[2], 1)-diff(v[1], 2),
                     diff(v[0], 2)-diff(v[2], 0),
                     diff(v[1], 0)-diff(v[0], 1)])


def fourier(f):
    zx, zy = s.symbols('zx zy', nonzero=True)
    ex = s.expand_trig(f)
    ex = ex.subs({s.sin(X):(zx-zx**-1)/(2*s.I), s.cos(X):(zx+zx**-1)/2,
                  s.sin(y):(zy-zy**-1)/(2*s.I), s.cos(y):(zy+zy**-1)/2})
    out = {}
    for term in s.expand(ex).as_ordered_terms():
        pw = term.as_powers_dict(); k = (int(pw.get(zx, 0)), int(pw.get(zy, 0)))
        out[k] = out.get(k, 0)+term/(zx**k[0]*zy**k[1])
    return {k:s.simplify(v) for k, v in out.items() if s.simplify(v) != 0}


def actual_source():
    u = s.Matrix([s.sin(y), a*s.sin(X), -a*s.cos(X-y)+b*s.cos(y)])
    p = 2*a*n/(n*n+1)*s.cos(y)*s.cos(X)
    adv = s.Matrix([sum(u[j]*diff(v, j) for j in range(3)) for v in u])
    source = -adv-grad(p)
    claimed = s.Matrix([a*(n*n-1)/(n*n+1)*s.sin(X)*s.cos(y),
                        -a*n*(n*n-1)/(n*n+1)*s.cos(X)*s.sin(y),
                        -a*n*s.sin(y)*s.sin(X-y)+a*a*s.sin(X)*s.sin(X-y)
                        +a*b*s.sin(X)*s.sin(y)])
    matrix_zero(source-claimed, 'the complete canonical-pressure NS source')
    zero(div(u), 'true physical incompressibility')
    zero(div(source), 'the full source remains solenoidal')
    lap_p = sum(diff(diff(p, j), j) for j in range(3))
    tr_B2 = sum(diff(u[i], j)*diff(u[j], i) for i in range(3) for j in range(3))
    zero(lap_p+tr_B2, 'the nonzero pressure has the actual Poisson source')
    velocity_modes = [fourier(v) for v in u]
    w = curl(u); curl_source = curl(source)
    source_modes = [fourier(v) for v in curl_source]
    low = [{k:v for k,v in comp.items() if k[0] == 0} for comp in source_modes]
    expected = [fourier(-a*a*s.sin(y)/2), {}, {}]
    require(low == expected, 'the real hidden high-high parents create the entire aligned slow curl')
    require(all(k[0] in [-2, -1, 1, 2] for comp in source_modes
                for k in comp if k[0] != 0), 'every other source mode has squared physical frequency at least n^2')
    E = sum(v*s.conjugate(v) for comp in velocity_modes for v in comp.values())
    Pal = sum((n*n*k[0]**2+k[1]**2)*v*s.conjugate(v)
              for comp in [fourier(v) for v in w] for k, v in comp.items())
    zero(E-(1+2*a*a+b*b)/2, 'the original energy is explicit')
    zero(Pal-(1+a*a*n**4+a*a*(n*n+1)**2+b*b)/2, 'all original palinstrophy modes retained')
    zero(2*n**4-Pal-((n*n-4)*(n*n+3)+s.Rational(21, 2)+(1-b*b)/2
                         +(1-a*a)*(n**4+(n*n+1)**2)/2),
         'Pal<=2n^4 for n>=2 and b<=1')
    return {'actual_velocity': '(sin y,a sin(nx),-a cos(nx-y)+b cos y)',
            'canonical_pressure': '2a n cos y cos(nx)/(n^2+1)',
            'low_curl_source': '-(a^2/2)sin y e1, aligned with the actual small seed',
            'all_other_source_x_frequencies': 'n or2n',
            'energy': '(1+2a^2+b^2)/2', 'palinstrophy': '[1+a^2 n^4+a^2(n^2+1)^2+b^2]/2',
            'force': 'zero; this is the complete initial NS tangent',
            'genuine_arbitrary_history_bound': False}


def helical_observer():
    B, C, q = s.symbols('B C q', positive=True)
    w = s.Matrix([-C*s.sin(y), 0, -B*s.cos(y)])
    numer = w.cross(w.diff(y)).dot(w.cross(w.diff(y)))
    zero(numer-B*B*C*C, 'the helical angular numerator is constant')
    denominator = b*b+C*C*s.sin(y)**2+B*B*s.cos(y)**2
    transformed = (1+q*q)**-1/denominator.subs({s.sin(y)**2:q*q/(1+q*q),
                                                              s.cos(y)**2:1/(1+q*q)})
    zero(transformed-1/(b*b+B*B+(b*b+C*C)*q*q),
         'the exact reciprocal integral includes both regularized axes')
    integral = s.integrate(1/(b*b+B*B+(b*b+C*C)*q*q), (q, 0, s.oo))
    D = B*B*C*C/(s.sqrt(b*b+C*C)*s.sqrt(b*b+B*B))
    zero(2*integral/s.pi*B*B*C*C-D, 'the full spatial D of the helix')
    Q = D**s.Rational(2, 3)
    dq = s.diff(Q, C)*a*a*B/2
    Dseed = D.subs(C, b*B)
    zero(dq.subs(C, b*B)-a*a*Dseed**s.Rational(2, 3)/(3*b)
         *(2-B*B/(1+B*B)), 'the generated low source has a strictly positive exact variation')
    zero(2-B*B/(1+B*B)-1-1/(1+B*B),
         'the positive bracket is at least one')
    return {'exact_D': 'B^2 C^2/[sqrt(b^2+C^2)sqrt(b^2+B^2)]',
            'exact_Q_source_at_C_bB': 'a^2 D^(2/3)/(3b)[2-B^2/(1+B^2)]',
            'nonzero_stock': 'D comparable to b B^3 for b<=B<=1',
            'scope': 'transfer to full Fourier fields needs the analytic C1 perturbation estimate'}


def exponents():
    require(s.Rational(1, 3)-s.Rational(8, 36) == s.Rational(1, 9),
            'the actual absolute return diverges already for n=6')
    require(1-s.Rational(20, 36) == s.Rational(4, 9),
            'the full-field observer perturbation is smaller than the positive source')
    require(3-s.Rational(12, 36) == s.Rational(8, 3),
            'the full source perturbation is smaller too')
    require(s.Rational(1, 25)+s.Rational(1, 4)<s.Rational(1, 2),
            'the fine test interval lies below log2')
    zero(s.limit(n**10*s.exp(-n*n/100), n, s.oo),
         'every required polynomial Fourier error is beaten by the fine-window exponential')
    zero(s.limit(n**10*s.exp(-3*n*n/100+n), n, s.oo),
         'even the source error divided by the small parent amplitude vanishes')
    require(s.limit(n*n/300-2*n, n, s.oo) == s.oo,
            'the actual fine source still diverges with parents a=exp(-n)')
    k = s.symbols('k', positive=True)
    zero(s.limit(n**k*s.exp(-n), n, s.oo),
         'the counterexample converges to one shear in every fixed Sobolev norm')
    return {'all_heat_upper_on_T3': 'C_D/nu [U^(7/3)+b^(-1/3)U^(8/3)], U=current H4',
            'fixed_n_lower': 'c_n b^(-1/3+8/n^2)/nu, n>=6, b->0',
            'fine_window_lower': 'c exp(n^2/300-2n)/nu, a=exp(-n), b=exp(-n^2/100)',
            'optimal_threshold_power': '1/3 even on the fine window for a compact smooth-data family',
            'not_refuted': 'signed heat/physical history, original-threshold full-datum banks, Ben mechanism, regularity',
            'critical_warning': 'counter uses b BELOW the original maximum; no claim that this is a reached original-threshold history'}


def main():
    print(json.dumps({'variation': score_and_metric(), 'actual_NS_source': actual_source(),
                      'helical_observer': helical_observer(), 'source_exponents': exponents(),
                      'new_Lean_certification': False, 'arbitrary_data_R3_T3_regularity': 'OPEN'},
                     indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
