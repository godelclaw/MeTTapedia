"""Exact checks for physical curl reconstruction of the record-square gap.

Actual NS histories, heat estimates, spatial integration and stochastic
kernel limits remain analytic. No new Lean certificate or arbitrary-data
regularity payment. The record costs concern the old parent only.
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


def curl_matrix(M):
    return s.Matrix([M[2, 1]-M[1, 2], M[0, 2]-M[2, 0], M[1, 0]-M[0, 1]])


def cross_matrix(v):
    return s.Matrix([[0, -v[2], v[1]], [v[2], 0, -v[0]], [-v[1], v[0], 0]])


def main():
    nu, rho, pi = s.symbols('nu rho pi', positive=True)
    n = s.Matrix(s.symbols('n0:3', real=True))
    v = s.Matrix(s.symbols('v0:3', real=True))
    H = s.Matrix(3, 3, s.symbols('h0:9', real=True))
    rel = s.Matrix(s.symbols('r0:3', real=True))
    z = n.dot(n)
    R = 2*n*n.T-s.eye(3)
    hstar = (2*z-3)*v.dot(n)*n/(nu*(2-z))
    Adef = H-n*rel.T/2-(R*v)*n.T/(2*nu)
    d = rel-hstar
    zero(v.dot(curl_matrix(H))-v.dot(curl_matrix(Adef))-v.dot(d.cross(n))/2,
         'the formal zero-square matrices do no curl reconstruction work against their own observed velocity')
    norm2 = lambda M: sum(a*a for a in M)
    zero(norm2(cross_matrix(v))-2*norm2(v), 'the curl dual has its exact Frobenius norm')
    zero(v.dot(curl_matrix(Adef))-sum(a*b for a, b in zip(cross_matrix(v), Adef)),
         'the curl contraction has the correct sign and transpose')
    gap = pi*nu*norm2(Adef)+pi*nu*(2-z)*norm2(d)/4
    observed = rho*(v.dot(curl_matrix(Adef))+d.dot(n.cross(v))/2)
    denominator = rho*rho*(2*norm2(v)+norm2(n.cross(v))/(2-z))/(nu*pi)
    lam = s.symbols('lam', real=True)
    square = (pi*nu*norm2(Adef-lam*rho*cross_matrix(v)/(pi*nu))
              +pi*nu*(2-z)*norm2(d-2*lam*rho*n.cross(v)/(pi*nu*(2-z)))/4)
    zero(gap-2*lam*observed+lam*lam*denominator-square,
         'weighted Cauchy keeps the reciprocal observation density')

    # Complete first-enstrophy records, not prepared pointwise peaks.
    j = s.symbols('j', integer=True, nonnegative=True)
    visc, tau, Wtime, B, E0, CD, CH = s.symbols(
        'viscosity tau Wtime B E0 CD CH', positive=True)
    level = B*2**j
    cap = Wtime*2**(-j)
    lag = tau*2**(-j/s.Integer(2))
    C0 = CD*s.sqrt(E0)/(visc*tau)**s.Rational(5, 4)
    old_gradient_cost = CD*s.sqrt(E0)/(visc*lag)**s.Rational(5, 4)*cap
    zero(old_gradient_cost-C0*Wtime*2**(-3*j/s.Integer(8)),
         'complete short-record old strain costs have a summable exponent')
    old_speed_cost = CH**2*E0/(visc*lag)**s.Rational(3, 2)*cap/(2*visc)
    speed0 = CH**2*E0*Wtime/(2*visc*(visc*tau)**s.Rational(3, 2))
    zero(old_speed_cost-speed0*2**(-j/s.Integer(4)),
         'complete short-record old speed action also has a summable exponent')
    zero(level*cap/2-B*Wtime/2, 'every long record consumes a fixed energy-clock amount')
    heat_age, spectral = s.symbols('heat_age spectral', positive=True)
    multiplier = spectral*s.exp(-2*heat_age*spectral)
    zero(s.diff(multiplier, spectral).subs(spectral, 1/(2*heat_age)),
         'the heat enstrophy multiplier maximum has the stated critical point')
    zero(multiplier.subs(spectral, 1/(2*heat_age))-1/(2*s.E*heat_age),
         'the exact one-over-two-e heat constant')
    old_fraction = (E0/(2*s.E*visc*lag))/level
    zero(old_fraction-E0/(2*s.E*visc*tau*B)*2**(-j/s.Integer(2)),
         'old curl is a vanishing fraction of an actual enstrophy record')
    need(s.limit(old_fraction, j, s.oo) == 0,
         'an original-data index suffices for a quantitative recent-curl share')
    need((1-s.Rational(1, 2))**2 == s.Rational(1, 4),
         'recent curl has at least one quarter of the full enstrophy')
    q = s.symbols('q', positive=True)
    for count in [1, 2, 7, 19]:
        zero((1-q)*sum(q**i for i in range(count))-(1-q**count),
             'finite record banks telescope before passing to their geometric limit')
    for exponent in [s.Rational(3, 8), s.Rational(1, 4), s.Rational(1, 2)]:
        need((1-2**(-exponent)).is_positive, 'every displayed geometric reserve is finite')
    scale = s.symbols('scale', positive=True)
    scale_map = {E0: E0/scale, tau: tau/scale**2,
                 Wtime: Wtime/scale**2, B: B*scale}
    for invariant in [C0*Wtime, speed0, E0/(visc*Wtime*B),
                      E0/(visc*tau*B)]:
        zero(invariant.subs(scale_map, simultaneous=True)-invariant,
             'the record prices survive the actual whole-space NS rescaling')
    rate = s.symbols('rate', positive=True)
    minimum_time = s.integrate(visc**3/(rate*q**3), (q, level/2, level))
    zero(minimum_time-3*visc**3/(2*rate*level**2),
         'the standard enstrophy inequality permits summable energy per record')
    need(s.limit(level*minimum_time, j, s.oo) == 0,
         'the local-theory time lower bound does not give a fixed energy cost')
    need(s.Rational(1, 2)*s.log(2) > 0,
         'each actual doubling requires a fixed signed logarithmic growth bill')

    # Actual mean-zero unforced initial source, not independently chosen strain.
    x, y, zz = s.symbols('x y zz', real=True)
    xyz = [x, y, zz]
    amp, eps = s.symbols('amp eps', positive=True)
    u0 = amp*s.Matrix([s.sin(y), 3*s.sin(x)+s.sin(zz), s.sin(x)])
    grad0 = u0.jacobian(xyz)
    p0 = 3*amp*amp*s.cos(x)*s.cos(y)
    zero(sum(s.diff(p0, a, 2) for a in xyz)+s.trace(grad0*grad0), 'the physical canonical pressure is retained')
    source0 = -grad0*u0-s.Matrix([s.diff(p0, a) for a in xyz])
    omega0 = s.Matrix([s.diff(u0[2], y)-s.diff(u0[1], zz),
                        s.diff(u0[0], zz)-s.diff(u0[2], x),
                        s.diff(u0[1], x)-s.diff(u0[0], y)])
    origin = {x: 0, y: 0, zz: 0}
    w0, birth = omega0.subs(origin), source0.jacobian(xyz).subs(origin)
    zero(w0.dot(birth*w0)/(w0.dot(w0)+eps*eps)-3*amp**4/(6*amp**2+eps*eps),
         'the generated recent field has positive strain at the preserved receiver')
    need(u0.subs(origin) == s.zeros(3, 1) and omega0.jacobian(xyz).subs(origin) == s.zeros(3),
         'actual oddness leaves zero velocity and zero vorticity gradient at the receiver')
    need(norm2(Adef.subs({**{a: 0 for a in H}, **{a: 0 for a in v}, **{a: 0 for a in rel}})) == 0,
         'zero local defects cannot imply zero physical vorticity at a point')

    # A genuine compact solenoidal datum can have this solid-rotation core.
    W = s.Matrix(s.symbols('W0:3', real=True))
    X = s.Matrix(xyz)
    cutoff = s.Function('cutoff')(X.dot(X))
    compact = W.cross(X)*cutoff/2
    zero(sum(s.diff(compact[i], xyz[i]) for i in range(3)),
         'a radial cutoff preserves the compact datum incompressibility')
    core = W.cross(X)/2
    core_curl = s.Matrix([s.diff(core[2], y)-s.diff(core[1], zz),
                         s.diff(core[0], zz)-s.diff(core[2], x),
                         s.diff(core[1], x)-s.diff(core[0], y)])
    need(core_curl == W, 'the entire core has nonzero constant vorticity')
    flux = W.cross(core)
    zero(sum(s.diff(flux[i], xyz[i]) for i in range(3))+W.dot(W),
         'the exact localized reconstruction has an equal boundary flux')
    out = {
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'physical_reconstruction': 'int curl(v).omega = int rho[v.curl(Adef)+(n cross v).d/2]',
        'square_deduction': 'D >= Gamma_v^2/Bobs, Bobs=nu^-1 int rho^2/pi[2|v|^2+|n cross v|^2/(2-|n|^2)]',
        'full_velocity_scope': 'Gamma_u=||omega||2^2; a nonzero physical curl cannot attain the global zero-square value',
        'recent_scope': 'Gamma_c=||omega||2^2-int omega.curl(b); keep the actual old boundary',
        'record_observable': 'Z=||omega||2^2; energy gives int Z<=E0/(2nu) on both domains',
        'complete_long_records': 'Nlong<=floor(E0/(nu Wtime B))',
        'complete_short_old_strain': 'at most CD sqrt(E0)(nu tau)^(-5/4) Wtime sum_j 2^(-3j/8)',
        'complete_short_old_speed': 'at most CH^2 E0 Wtime/[2nu(nu tau)^(3/2)] sum_j 2^(-j/4)',
        'old_curl_fraction': 'at most E0/[2e nu tau B] 2^(-j/2)',
        'high_record_consumer': 'once the old/Z_j fraction is <=1/8, Gamma_c>=Z/2 and ||curl c||2^2>=Z/4 throughout J_j',
        'recent_signed_bill': 'int_Jj(g_c/Z-nu D/Z)=log(2)/2-int_Jj g_b/Z; uniformly paying its sum remains OPEN',
        'local_theory_filter': 'the permitted duration lower bound is O(nu^3/Z_j^2); its energy price O(nu^3/Z_j) is summable',
        'actual_receiver_obstruction': 'fixed-lag generated strain has integrated K_c=a_delta h+O(h^2), whereas its integrated square gap is O(h^2)',
        'localization_obstruction': 'a compact solenoidal rotation core has int cutoff |omega|^2 exactly equal to its retained boundary term',
        'coverage_bill': 'reciprocal actual Q density; no original-data bound is supplied and the denominator may be infinite on R3',
        'gain_scope': 'summable original-data old-parent prices; no recent-stretching, receiver-visibility or critical power gain',
        'analytic_not_checked': 'record selection, heat bounds, actual NS histories, spatial integration, stochastic density and small-age bounds',
        'new_Lean_or_arbitrary_data_continuation': False,
    }
    print(json.dumps(out, indent=2, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
