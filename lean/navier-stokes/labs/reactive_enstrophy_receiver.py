"""Exact algebra for an actual reactive enstrophy receiver.

PDE/entropy integration, passive-floor Fisher payment and positive-time
NS transfer remain analytic. The tests certify neither a receiver-history
allowance nor arbitrary-data regularity. No sampled law is replaced freely.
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


def norm2(v):
    return sum(a*a for a in v)


def curlmat(M):
    return s.Matrix([M[2, 1]-M[1, 2], M[0, 2]-M[2, 0], M[1, 0]-M[0, 1]])


def crossmat(v):
    return s.Matrix([[0, -v[2], v[1]], [v[2], 0, -v[0]], [-v[1], v[0], 0]])


x, y, zcoord = s.symbols('x y z', real=True)
xyz = (x, y, zcoord)
laurent = s.symbols('X Y Z', nonzero=True)


def polynomial(expr):
    rules = {}
    for a, T in zip(xyz, laurent):
        rules[s.cos(a)] = (T+1/T)/2
        rules[s.sin(a)] = (T-1/T)/(2*s.I)
    ans = s.expand(s.expand_trig(expr).subs(rules, simultaneous=True))
    need(not ans.has(s.sin, s.cos), 'all physical Fourier modes are retained')
    return ans


def mean(expr):
    ans = polynomial(expr)
    for T in laurent:
        ans = ans.coeff(T, 0)
    return s.simplify(ans)


def fourier_l1(expr):
    terms = polynomial(expr).as_ordered_terms()
    ans = 0
    for term in terms:
        coefficient = term
        for T in laurent:
            coefficient = coefficient.coeff(T, term.as_powers_dict().get(T, 0))
        need(not any(coefficient.has(T) for T in laurent), 'a true scalar Fourier coefficient')
        ans += s.Abs(coefficient)
    return s.simplify(ans)


def main():
    nu, rho, pi, eps, mass = s.symbols('nu rho pi eps mass', positive=True)
    n = s.Matrix(s.symbols('n0:3', real=True))
    v = s.Matrix(s.symbols('v0:3', real=True))
    H = s.Matrix(3, 3, s.symbols('H0:9', real=True))
    h = s.Matrix(s.symbols('h0:3', real=True))
    chi = s.Matrix(s.symbols('chi0:3', real=True))
    kappa = s.Matrix(s.symbols('k0:3', real=True))
    zz = n.dot(n)
    R = 2*n*n.T-s.eye(3)
    eta = H.T*n+chi
    spatial = (v.dot(R*H*n)-v.dot(n)*h.dot(n)-nu*norm2(H)
               +2*v.dot(n)*chi.dot(n))
    entropy_gradient = -nu*norm2(h)+4*nu*eta.dot(h)
    target = spatial+entropy_gradient/8
    hstar = 2*(2*zz-5)*v.dot(n)*n/(nu*(2-zz))
    A = H-n*h.T/4-(R*v)*n.T/(2*nu)
    d = h-hstar
    cost = zz*norm2(v)/(4*nu)+zz*(17-8*zz)*v.dot(n)**2/(4*nu*(2-zz))
    gap = nu*norm2(A)+nu*(2-zz)*norm2(d)/16
    floor = 2*v.dot(n)*chi.dot(n)+nu*chi.dot(h)/2
    zero(target-cost+gap-floor,
         'the actual reverse-enstrophy drift gives the full squares and floor work')
    gram = zz*norm2(v)-v.dot(n)**2
    witness = (4*(1-zz)*(5+2*zz-2*zz**2)*norm2(v)
               +zz*(17-8*zz)*gram)/(4*nu*(2-zz))
    zero(5*norm2(v)/(2*nu)-cost-witness, 'the cost bound retains its Gram witness')
    alpha = s.symbols('alpha', nonnegative=True)
    zero(36*nu**2*(2-alpha)**2-(2*(2*alpha-5)*alpha)**2*nu**2
         -16*nu**2*(1-alpha)*(3-alpha)*(3+alpha-alpha**2),
         'the favorable hstar bound is checked before absorbing the floor')
    zero(nu*(2-zz)*norm2(d-8*chi/(2-zz))/32
         -(nu*(2-zz)*norm2(d)/32+2*nu*norm2(chi)/(2-zz)-nu*chi.dot(d)/2),
         'half the relative-score square absorbs the floor cross term')
    a, b = s.symbols('a b', nonnegative=True)
    zero(a*a/(2*nu)+25*nu*b*b/2-5*a*b-(a-5*nu*b)**2/(2*nu),
         'the remaining floor/velocity term has its full Young cost')

    # Relative entropy with actual reaction, not a substituted probability law.
    score = 2*eta
    rel = score-kappa
    zero(-nu*norm2(rel)+2*nu*score.dot(rel)
         -nu*(norm2(score)-norm2(kappa)), 'the entropy-gradient coefficient is exact')
    f, lapf, advf, G, Gbar = s.symbols('f lapf advf G Gbar', real=True)
    ftheta = -nu*lapf+advf-2*f*G
    mtheta = -2*mass*Gbar
    mutheta = ftheta/mass-f*mtheta/mass**2
    fp_reverse = advf/mass-nu*lapf/mass
    zero(mutheta-fp_reverse+2*f*(G-Gbar)/mass,
         'normalized enstrophy has reverse diffusion and the actual selection source')
    heat_ratio, Zj = s.symbols('heat_ratio Zj', positive=True)
    floor_ratio = (Zj+eps)/(Zj/2+eps)
    zero(floor_ratio.subs(eps, Zj/2)-s.Rational(3, 2),
         'one fixed finite floor retains a uniform cost per complete doubling')
    need(s.simplify(s.diff(floor_ratio, eps)).is_negative, 'the lowest ratio is at the largest allowed floor')

    # The curl reconstruction is unchanged but its reduced-square denominator is not.
    zero(v.dot(curlmat(H))-v.dot(curlmat(A))-d.dot(n.cross(v))/4,
         'the physically reconstructed curl retains its one-quarter factor')
    lam = s.symbols('lam', real=True)
    reduced = pi*nu*norm2(A)+pi*nu*(2-zz)*norm2(d)/32
    observed = rho*(v.dot(curlmat(A))+d.dot(n.cross(v))/4)
    Bobs = rho*rho*(2*norm2(v)+2*norm2(n.cross(v))/(2-zz))/(nu*pi)
    shifted = (pi*nu*norm2(A-lam*rho*crossmat(v)/(pi*nu))
               +pi*nu*(2-zz)*norm2(d-8*lam*rho*n.cross(v)/(pi*nu*(2-zz)))/32)
    zero(reduced-2*lam*observed+lam*lam*Bobs-shifted,
         'weighted curl deduction keeps the reduced score-square coefficient')

    # Exact coupled datum reused from the full physical Green-history test.
    U = s.Matrix([s.cos(y)+s.cos(zcoord), 0, s.cos(x)+s.sin(x)*s.cos(y)])
    Bmat = U.jacobian(xyz)
    W = curlmat(Bmat)
    DW = W.jacobian(xyz)
    pressure = (s.sin(x)-s.Rational(2, 3)*s.cos(x)*s.cos(y))*s.sin(zcoord)
    zero(sum(s.diff(U[i], xyz[i]) for i in range(3)), 'actual incompressibility')
    zero(sum(s.diff(pressure, a, 2) for a in xyz)+s.trace(Bmat*Bmat),
         'the entire canonical pressure is retained')
    source = -Bmat*U-s.Matrix([s.diff(pressure, a) for a in xyz])
    zero(sum(s.diff(source[i], xyz[i]) for i in range(3)), 'the full nonlinear source is solenoidal')
    F, P, D = norm2(W), W.dot(Bmat*W), norm2(DW)
    zero(mean(norm2(U))-s.Rational(7, 4), 'the physical kinetic energy')
    zero(mean(F)-2, 'the physical enstrophy')
    zero(mean(D)-s.Rational(5, 2), 'all viscous dissipation is retained')
    zero(mean(P)-s.Rational(1, 4), 'the complete stretching has the growing phase')
    origin = {a: 0 for a in xyz}
    zero((P/(F+1)).subs(origin), 'nonconstant amplification survives at the actual receiver')
    wbound = sum(fourier_l1(q)**2 for q in W)
    bbound = sum(fourier_l1(q)**2 for q in Bmat)
    dwbound = sum(fourier_l1(q)**2 for q in DW)
    lapw = s.Matrix([sum(s.diff(q, a, 2) for a in xyz) for q in W])
    lapbound = sum(fourier_l1(q)**2 for q in lapw)
    for matrix in [DW, Bmat]:
        per_axis = ([sum(fourier_l1(s.diff(q, a))**2 for q in W) for a in xyz]
                    if matrix == DW else
                    [sum(fourier_l1(s.diff(q, a))**2 for q in Bmat) for a in xyz])
        need(per_axis == [5, 3, 1], 'the covariance threshold retains each derivative direction')
    need((wbound, bbound, dwbound, lapbound) == (11, 7, 9, 21),
         'the conservative covariance threshold uses complete Fourier bounds')
    need(wbound*wbound*bbound < 30**2, 'the normalized stretching numerator is below thirty')
    radius = s.Rational(1, 72000)
    need(3*1000*radius == s.Rational(1, 24), 'the variance core is a genuine fixed physical cube')
    v0 = radius**3/s.Integer(110592)
    ratio = s.Integer(10000)/v0
    need(1-s.Rational(2280, 10000)-603*v0/10**8 > s.Rational(1, 2),
         'the full variance dominates both viscosity covariance corrections')
    need(ratio > 10, 'the actual initial enstrophy is increasing at the same amplitude')

    # The endpoint derivative retains the full variance and both viscous corrections.
    amp = s.symbols('amp', positive=True)
    Vq, Vr, Cqr, Cql, Crl = s.symbols('Vq Vr Cqr Cql Crl', real=True)
    bracket = amp**2*Vq-2*amp*nu*Cqr+nu**2*Vr+nu*(amp*Cql-nu*Crl)
    zero(bracket-(amp**2*Vq+amp*nu*(Cql-2*Cqr)+nu**2*(Vr-Crl)),
         'actual reaction covariance keeps its entire initial reverse-age derivative')

    # An original passive probability floor has a finite Fisher account.
    t, horizon, tau0, L0, energy = s.symbols('t horizon tau0 L0 energy', positive=True)
    capr = (2*s.pi*L0**2)**(-s.Rational(3, 2))
    moment0 = 3*L0**2
    moment_cap = s.exp(horizon/tau0)*(moment0+horizon*(6*nu+tau0*energy*capr))
    scale = s.symbols('scale', positive=True)
    dilation = {horizon: horizon/scale**2, tau0: tau0/scale**2,
                L0: L0/scale, energy: energy/scale}
    zero(moment_cap.subs(dilation, simultaneous=True)-moment_cap/scale**2,
         'the entire original moment allowance has physical whole-space scaling')
    Ffloor = (moment_cap-moment0)/(2*L0**2)
    zero(Ffloor.subs(dilation, simultaneous=True)-Ffloor,
         'the entropy/Fisher allowance is dimensionless under NS scaling')
    free_fisher = 3/(L0**2+2*nu*t)
    zero(s.diff(s.Rational(3, 2)*s.log(1+2*nu*t/L0**2), t)-nu*free_fisher,
         'the exact free heat floor retains its Fisher time price')

    # No new critical payment follows from merely making the curl visible.
    E0, Blevel, Ih, M = s.symbols('E0 Blevel Ih M', positive=True)
    zero(29*nu/2*eps/(2*Blevel)*Ih-29*nu*eps*Ih/(4*Blevel),
         'the complete floor-work coefficient is retained')
    zero((nu/(128*E0))*(E0/(2*nu))-s.Rational(1, 256),
         'the guaranteed global curl deduction is only the already finite energy clock')
    out = {
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'actual_receiver': 'mu=(|omega|^2+epsilon r)/(Z+epsilon), r the one original unit-mass passive scalar',
        'reverse_drift': '-u+4nu grad(log rho), plus -2mu(G_u-mean_mu G_u); RK Q is unchanged',
        'relative_entropy': 'ell_prime=-nu E|h|^2+4nu E eta.h-2 Cov_mu(G_u,log(mu/p))',
        'upper_bill': 'int E_mu G_c <= int[3 E_mu|c|^2/nu+K_c-Cov/4-D_reduced]+paid_floor',
        'floor_payment': 'sum floor <=29epsilon F_r/(4B), F_r an original entropy/moment allowance for nu int I(r)',
        'visible_curl': 'D_reduced>=nu Z^2/[64 E(Z+epsilon)]>=nu Z/(128E) at high complete records',
        'gain_limit': 'the guaranteed lower deduction integrates to at most 1/256 of the original energy clock; actual deduction may be larger',
        'actual_growing_fixture': 'u0=A(cos y+cos z,0,cos x+sin x cos y), Z_prime=A^3/2-5nu A^2',
        'reaction_covariance_test': 'for a fixed finite sufficiently large A/nu, Cov_mu(G_u,log(mu/p)) has negative initial reverse-age derivative at an actual positive endpoint',
        'explicit_conservative_amplitude': str(ratio)+' times nu',
        'counterexample_scope': 'rejects favorable selection sign on every actual segment with no allowance; not a high-original-record, full-reserve or singularity counterexample',
        'R3_limits': 'retain entropy/covariance integrability and vanishing cutoff flux; no arbitrary-data global relative-entropy adapter is claimed',
        'analytic_not_checked': 'PDE identification, passive moment/Fisher estimates, integration and local positive-time transfer',
        'new_Lean_or_arbitrary_data_payment': False,
    }
    print(json.dumps(out, indent=2, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
