"""Exact algebra for an analytic threshold-component payment.

Heat estimates, integration by parts and NS history payment are analytic
in the companion derivation. This does not certify the nonlinear defect.
"""
import json
import sympy as s


def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value, label):
    require(s.simplify(value) == 0, label)


def profile_and_cap():
    q = s.symbols('q', nonnegative=True)
    zeta = 10*q**3-15*q**4+6*q**5
    zero(s.diff(zeta, q)-30*q*q*(1-q)**2, 'exact C2 profile derivative')
    zero(s.Rational(15, 8)-s.diff(zeta, q)
         -s.Rational(15, 8)*(2*q-1)**2*(1+4*q-4*q*q),
         'the profile derivative is at most 15/8 on [0,1]')
    for j in range(3):
        require(s.diff(zeta, q, j).subs(q, 0) == 0, 'flat lower endpoint')
        require(s.diff(zeta, q, j).subs(q, 1) == (1 if j == 0 else 0),
                'flat upper endpoint')
    a, b, f = s.symbols('a b f', positive=True)
    cap = 4*b*a/(2*b+a)
    zero(s.diff(cap, a)-8*b*b/(2*b+a)**2, 'monotone cap')
    zero(s.diff(cap, a, 2)+16*b*b/(2*b+a)**3, 'concave cap')
    zero(4*b-cap-8*b*b/(2*b+a), 'bounded by 4b')
    zero(2*a-cap-2*a*a/(2*b+a), 'bounded by 2a')
    zero(cap.subs(a, f)-f-f*(2*b-f)/(2*b+f), 'majorizes f on the active band only')
    zero(2-s.diff(cap, a)-2*a*(a+4*b)/(2*b+a)**2, 'slope at most 2')
    return {'cap': '4b a/(2b+a)', 'majorization_domain': 'b<f<2b, a>=f',
            'concavity': 'the nonpositive (r_b-b) Fsecond(a)|grad a|^2 is discarded with its sign'}


def weighted_birth():
    b = s.symbols('b', positive=True)
    w = s.Matrix(s.symbols('w0:3', real=True))
    g = s.Matrix(s.symbols('g0:3', real=True))
    r2 = b*b+w.dot(w)
    hess = g.dot(g)/s.sqrt(r2)-w.dot(g)**2/r2**s.Rational(3, 2)
    zero(hess-(b*b*g.dot(g)+w.cross(g).dot(w.cross(g)))/r2**s.Rational(3, 2),
         'the radial Hessian includes the full angular contribution')
    require(s.Rational(75, 4)**2*5 < 50**2, 'coarse birth constant below 50')
    require(3 < 4, 'dimension sqrt3 below 2')
    require(250*48*4*4 < 60**3, 'pi<4 gives the heat-age constant 80')
    D, U, L = s.symbols('D U L', positive=True)
    # min(2 sqrt(D) U, 50 L) times (2/3) D^(-1/3).
    x = s.symbols('x', positive=True)
    zero((U*x)**3 + U**2*(25*L-U*x**3)-25*U**2*L,
         'first branch of the stock-independent interpolation')
    zero((25*L/x**2)**3*x**6
         +25*L*(U*x**3-25*L)*(U*x**3+25*L)
         -25*U**2*L*x**6,
         'second interpolation branch')
    return {'birth_D': '2 int zeta zetaprime (f/b) h',
            'two_bounds': 'min(2sqrt(D) S,50 L_phi), S^2<=10pi Ascore/b',
            'heat_norms': 'L_phi<=4M, Ascore<=48bM, M=min(Z/rho,E/rho^2)',
            'sensitivity_Q': '-b partial_b Q<=80 M^(2/3)',
            'D_zero': 'C1 derivative of the L2 norm power 4/3 is zero'}


def heat_and_bellman():
    E, Z, nu, H, rho = s.symbols('E Z nu H rho', positive=True)
    split = E/Z
    integral = s.integrate((Z/rho)**s.Rational(2, 3), (rho, 0, split))
    integral += s.integrate((E/rho**2)**s.Rational(2, 3), (rho, split, s.oo))
    zero(integral-6*(E*Z)**s.Rational(1, 3), 'the complete two-branch heat integral')
    C = s.Integer(480)
    value = C*E**s.Rational(2, 3)*H**s.Rational(2, 3)/(2**s.Rational(2, 3)*nu**s.Rational(4, 3))
    q = s.symbols('q', positive=True)
    z = q*E/(2*nu*H)
    negative_rate = s.diff(value, H)+2*nu*z*s.diff(value, E)
    rhs = C*(E*z)**s.Rational(1, 3)/nu
    zero(s.powsimp((negative_rate/rhs)**3-(4*(1+q)**3/(27*q)), force=True),
         'the exact HJB comparison cubed')
    zero((1+q)**3-s.Rational(27, 4)*q-(q-s.Rational(1, 2))**2*(q+4),
         'the global HJB gap is nonnegative')
    Y = E**2
    zero(s.diff(Y, E)*(-2*nu*Z)+4*nu*E*Z, 'squared physical energy has the required loss')
    c = C/2**s.Rational(2, 3)/nu**s.Rational(4, 3)
    zero(s.powsimp(C*(E*Z)**s.Rational(1, 3)/nu
                  -c*(4*nu*E*Z)**s.Rational(1, 3), force=True),
         'energy-squared Holder payment retains every viscosity factor')
    lam = s.symbols('lambda', positive=True)
    susceptibility = (E*Z)**s.Rational(1, 3)/nu
    zero(s.powsimp(susceptibility.subs({E:E/lam, Z:lam*Z}, simultaneous=True), force=True)
         -susceptibility, 'whole-space instantaneous scaling')
    zero(s.powsimp(value.subs({E:E/lam, H:H/lam**2}, simultaneous=True), force=True)
         -value/lam**2, 'whole-space time-integrated payment scaling')
    zero(s.powsimp(susceptibility.subs({E:lam**2*E, Z:lam**4*Z}, simultaneous=True), force=True)
         -lam**2*susceptibility, 'periodic covering instantaneous scaling')
    zero(s.powsimp(value.subs({E:lam**2*E, H:H/lam**2}, simultaneous=True), force=True)
         -value, 'periodic covering integrated scaling')
    return {'all_heat_sensitivity': '-b partial_b V<=480(EZ)^(1/3)/nu, uniformly for every b>0',
            'original_payment': '480 E0^(2/3)H^(2/3)/(2^(2/3)nu^(4/3)) on every original prefix',
            'Bellman_state': 'actual remaining E(t), H-t; no reserve resets',
            'endpoint_handling': 'integral Holder argument, with zero-energy and zero-time cases separate',
            'composition': 'Holder on each segment, using remaining squared energy and time',
            'gain_scope': 'component payment from energy, no NS-specific critical gain'}


def joint_flux():
    rho, a, Q, Qr, S = s.symbols('rho a Q Qrho S', real=True)
    # Joint (w,b) homogeneity gives DQ[w]=4Q/3+S.
    directional = s.Rational(3, 2)*(s.Rational(4, 3)*Q+S)+2*rho*Qr
    zero(a*directional-(2*a*Q+2*a*rho*Qr+s.Rational(3, 2)*a*S),
         'the exact flux retains threshold susceptibility')
    y, b, t, g2 = s.symbols('y b t g2', positive=True)
    cutoff = s.Function('z')
    D = cutoff(y/b)**2*g2
    # Scaling w scales its gradient by the same factor.
    D_scaled = cutoff(t*y/b)**2*t*t*g2
    zero(s.diff(D_scaled, t).subs(t, 1)+b*s.diff(D, b)-2*D,
         'active angular action has joint degree two')
    L, A0, Qend, Rdef, nu = s.symbols('ell A0 Qend Rdef nu', positive=True)
    Qnow, Sfine = s.symbols('Qnow Sfine', real=True)
    Rfine = 2*A0*L*Qend/nu+s.Rational(3, 2)*A0*Sfine+Rdef
    # Worst allowed rates Bprime=-Qend, Cprime=-Sfine.
    Jrate = Rfine+Qend-Qnow-(1+2*A0*L/nu)*Qend-s.Rational(3, 2)*A0*Sfine
    zero(Jrate+Qnow-Rdef, 'the corrected nonnegative reserve leaves exactly the full defect')
    return {'reference_direction': 'G_rho=(3/2)w_rho+2rho Delta w_rho',
            'exact_source': 'eta_rho=exp(rho Delta)curl[-P_sol div(u tensor u)]',
            'complete_defect': 'eta_rho-a(t)G_rho; a is heat-age independent, |a|<=A0 originally',
            'flux_identity': 'DQ[eta]=partial_rho(2a rho Q)+(3a/2)S_Q+DQ[defect]',
            'reserve': 'Wfine+(1+2A0ell0/nu)B_sigma+(3A0/2)B_sensitivity',
            'remaining_inequality': 'Jprime+Q<=Rdef,fine, still UNPAID',
            'reference_warning': 'G_rho is not a reconstructed physical NS control',
            'no_circular_claim': 'bounded flux subtraction changes the full history by a finitely paid amount only'}


def original_parent():
    x = s.Matrix(s.symbols('xi0:3', real=True))
    B = s.Matrix(3, 3, s.symbols('B0:9', real=True))
    B[2, 2] = -B[0, 0]-B[1, 1]
    grads = s.Matrix(3, 3, s.symbols('g0:9', real=True))
    alpha = x.dot(B*x)
    C = s.Matrix.hstack(*[x.cross(grads[:, j]) for j in range(3)])
    for j in range(3):
        direct = (B*x-alpha*x).cross(grads[:, j])+x.cross(B*grads[:, j]-grads*B[:, j])
        target = -B.T*C[:, j]-alpha*C[:, j]-C*B[:, j]
        for val in direct-target:
            zero(val, 'full incompressible material cross-product derivative')
    E, rho, ell, nu = s.symbols('E rho ell nu', positive=True)
    integrated = s.integrate(E**s.Rational(2, 3)*rho**s.Rational(-5, 6), (rho, 0, ell))
    zero(integrated-6*ell**s.Rational(1, 6)*E**s.Rational(2, 3),
         'the reference Hessian term has an integrable zero-heat endpoint')
    require(4*6+480 == 504, 'the original gradient coefficient includes both angular and threshold costs')
    H, Z, M2 = s.symbols('T Z M2', positive=True)
    lower = 8*ell**s.Rational(1, 6)*M2*E**s.Rational(2, 3)*H/nu
    negative = s.diff(lower, H)+2*nu*Z*s.diff(lower, E)
    zero(negative-8*ell**s.Rational(1, 6)*M2*E**s.Rational(2, 3)/nu
         -s.Rational(32, 3)*ell**s.Rational(1, 6)*M2*H*Z/E**s.Rational(1, 3),
         'physical energy decay pays the whole reference Hessian component')
    return {'reference': 'p(t)=exp(nu t Delta)u0; finite M1=norm grad u0_op,infinity, M2=norm grad^2 u0_F,infinity',
            'source_ref': '(w_rho.grad)p_rho-(p_rho.grad)w_rho',
            'pointwise_price': 'M1(4Q+S_Q)+(4/3)M2 P^(1/6)norm(w)_2',
            'fine_absolute_price': '504M1(EZ)^(1/3)/nu+8ell^(1/6)M2 E^(2/3)/nu',
            'original_Bref': '504M1 E0^(2/3)H^(2/3)/(2^(2/3)nu^(4/3))+8ell^(1/6)M2 E0^(2/3)H/nu',
            'actual_reserve': 'Jref=Wfine+B_sigma(E,H-t)+Bref(E,H-t)>=0',
            'exact_remaining_defect': '(w_rho.grad)r_rho-(r_rho.grad)w_rho+FULL heat covariance, r=u-p',
            'unpaid': 'generated motion acting on original curl, mutual generation and full covariance; not merely N(r)',
            'completion': 'the arbitrary-data generated-parent history remains OPEN'}


def actual_initial_fixture():
    x, y, z, A = s.symbols('x y z A', real=True)
    coords = (x, y, z)
    u = s.Matrix([A*s.sin(y), A*s.sin(z), A*s.sin(x)])
    def grad(f):
        return s.Matrix([s.diff(f, q) for q in coords])
    def curl(v):
        return s.Matrix([s.diff(v[2], y)-s.diff(v[1], z),
                         s.diff(v[0], z)-s.diff(v[2], x),
                         s.diff(v[1], x)-s.diff(v[0], y)])
    def adv(v, q):
        return s.Matrix([v.dot(grad(qj)) for qj in q])
    B = u.jacobian(coords)
    zero(s.trace(B), 'cyclic fixture is exactly incompressible')
    zero(s.trace(B*B), 'its initial canonical pressure is zero')
    N = -adv(u, u)
    w = curl(u)
    eta = curl(N)
    for val in eta-(adv(w, u)-adv(u, w)):
        zero(val, 'the original-parent induction is the complete actual initial curl source')
    for val in eta:
        zero(sum(s.diff(val, q, 2) for q in coords)+2*val,
             'all curl source outputs have squared frequency two')
    rho = s.symbols('rho', nonnegative=True)
    for val in curl(s.exp(-rho)*u.cross(s.exp(-rho)*w))-s.exp(-2*rho)*eta:
        zero(val, 'full source and original-parent induction agree at every initial heat age')
    d0 = adv(w, N)-adv(N, w)
    expected = s.Matrix([A**3*s.cos(y)**2*s.cos(z), A**3*s.cos(x)*s.cos(z)**2,
                         A**3*s.cos(x)**2*s.cos(y)])
    for val in d0-expected:
        zero(s.trigsimp(val), 'the complete actual first generated induction coefficient')
    zero(s.trigsimp(w.dot(d0)+A**4*(s.cos(y)**2*s.cos(z)**2
                   +s.cos(x)**2*s.cos(z)**2+s.cos(x)**2*s.cos(y)**2)),
         'first generated induction opposes initial vorticity everywhere')
    for signs in [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]:
        subs = {s.sin(q):0 for q in coords}
        subs.update({s.cos(q):v for q, v in zip(coords, signs)})
        for val in d0+A*A*w:
            zero(val.subs(subs), 'the coefficient is exactly -A^2 at every activating peak')
    return {'datum': 'A(sin y,sin z,sin x), A>nu, b=sqrt3 A originally',
            'initial_covariance': 'exactly zero for every heat age; no source mode omitted',
            'known_actual_activation': 'the positive-viscosity AB15-AB19 short-time construction',
            'first_generated_coefficient': 'A^3(cos^2 y cos z,cos x cos^2 z,cos^2 x cos y)',
            'peak_coefficient': 'd0=-A^2 w0 at all four activating maxima',
            'analytic_refined_limit': 'Rrenew,f/(t Q)->-A^2/nu<0 at first activation, while Rfine/Q->A/nu',
            'limit_scope': 'uses the earlier PDE Taylor and domination proof, not certified by this algebra',
            'later_coupled_returns': 'retained and UNPAID; no reset or invariant sector'}


def mixed_reference_fixture():
    x, y, z, a, h = s.symbols('x y z a h', real=True)
    theta = s.Function('theta')(x, y)
    coords = (x, y, z)
    u = s.Matrix([a*s.sin(y), 0, theta])
    p = s.Matrix([a*s.sin(y), 0, h*s.sin(x)])
    r = u-p
    def curl(v):
        return s.Matrix([s.diff(v[2], y)-s.diff(v[1], z),
                         s.diff(v[0], z)-s.diff(v[2], x),
                         s.diff(v[1], x)-s.diff(v[0], y)])
    def adv(v, q):
        return s.Matrix([sum(v[j]*s.diff(qi, coords[j]) for j in range(3)) for qi in q])
    w = curl(u)
    resolved = adv(w, r)-adv(r, w)
    for val in resolved-s.Matrix([0, 0, -h*s.cos(x)*s.diff(theta, y)]):
        zero(val, 'generated advection of original curl survives the full mixed decomposition')
    for val in adv(r, r):
        zero(val, 'the generated field has zero self-nonlinearity in this triangular class')
    ref = adv(w, p)-adv(p, w)
    zero(ref[2]+resolved[2], 'the false vertical source cancels between the retained mixed and reference pieces')
    return {'actual_class': 'unforced triangular NS u=(a(t)sin y,0,theta(t,x,y)), theta solves its linear advective heat equation',
            'generated_field': '(0,0,theta-h(t)sin x), a,h from the original heat reference',
            'resolved_generated_source': '-h cos x partial_y theta e3, generally nonzero although N(r)=0',
            'joint_cancellation': 'its vertical component cancels the opposite reference component',
            'all_heat_scope': 'the full heat covariance is retained separately; this is not set to zero'}


def main():
    print(json.dumps({'cap': profile_and_cap(), 'birth': weighted_birth(),
                      'payment': heat_and_bellman(), 'joint_flux': joint_flux(),
                      'original_parent': original_parent(),
                      'actual_initial_fixture': actual_initial_fixture(),
                      'mixed_reference_fixture': mixed_reference_fixture(),
                      'evidence': 'exact local and scalar identities; PDE/norm arguments analytic',
                      'new_Lean_certification': False,
                      'unconditional_R3_T3_regularity': 'OPEN'}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
