"""Exact algebra for the vorticity flux away from a fixed cone.

The local integration, heat comparison and PDE regularity implications
are analytic. These checks do not prove an original-data renewal bound.
The concentration test is a scalar source test, not an NS construction.
"""
import json
import sympy as s
from mixed_parent_action import need, zero


def flux_identity():
    q, v, p, a, b, dx, dy, dz = s.symbols('q v p a b dx dy dz', real=True)
    B, nu = s.symbols('B nu', positive=True)
    f = s.sqrt(q*q+B*B)
    fp, fpp = s.diff(f, q), s.diff(f, q, 2)
    zero(fp-q/f, 'derivative of the regularized vertical modulus')
    zero(fpp-B*B/f**3, 'positive diffusion Hessian')
    zero(f-q*fp-B*B/f, 'longitudinal remainder')
    # After horizontal integration by parts, div u = div omega = 0.
    interior = -p*f-v*fp*dz-v*(fpp*(a*dx+b*dy)-fp*dz)+fp*q*p
    expected = -B*B*p/f-v*fpp*(a*dx+b*dy)
    zero(interior-expected, 'exact cancellation of both vertical derivatives of omega')
    source = -v*fpp*(a*dx+b*dy)
    young = nu*fpp*(dx*dx+dy*dy)/2+v*v*fpp*(a*a+b*b)/(2*nu)
    square = nu*fpp*((dx+v*a/nu)**2+(dy+v*b/nu)**2)/2
    zero(young-source-square, 'unsigned bound loses an explicit signed square')
    K, D = s.symbols('K D', nonnegative=True)
    zero(v*v*fpp*(K*K*f*f+D)/(2*nu)
         -K*K*B*B*v*v/(2*nu*f)-B*B*v*v*D/(2*nu*f**3),
         'cone sector and transverse defect have different prices')
    g = q/f
    div_modified = s.diff(g, q)*(a*dx+b*dy+q*dz)
    zero(div_modified-B*B*(a*dx+b*dy+q*dz)/f**3,
         'smooth flipped vorticity is not automatically divergence-free')
    return {
        'observer': 'q=omega.e, f=sqrt(q^2+B^2), W(z,t)=integral_disk f, one fixed axis e',
        'identity': '(dt-nu dzz)W+nu integral fpp|grad q|^2 = boundary - integral_disk [B^2/f de(u.e)+u.e fpp omega_h.grad_h q]',
        'boundary': 'integral_circle [nu dr f-f u_h.n+(u.e) fp omega_h.n]',
        'defect': 'D=(|omega_h|^2-K^2 f^2)_+',
        'unpaid_source': 'j(z,t)=B^2/(2nu) integral_disk (u.e)^2 D/f^3',
        'remaining_diffusion': 'nu/2 integral fpp|grad_h q|^2+nu integral fpp|de q|^2',
        'paid_bulk_envelope': 'B integral_disk |de(u.e)|+K^2 B/(2nu) integral_disk (u.e)^2',
        'independent_reconstruction': '|omega| <= (K+1)f+sqrt(D)',
        'modified_divergence': str(div_modified),
        'scope': 'exact local identity plus Young inequality; no derivative of an independently prescribed force is used',
    }


def critical_costs():
    scale, nu, B, q, v, h2 = s.symbols('scale nu B q v h2', positive=True)
    f = s.sqrt(q*q+B*B)
    # q,B,omega_h scale as lambda^2; velocity scales as lambda.
    density = B*B*v*v*h2/(2*nu*f**3)
    scaled = density.subs({B:scale**2*B, q:scale**2*q,
                           v:scale*v, h2:scale**4*h2}, simultaneous=True)
    zero(scaled-scale**4*density, 'defect source density has fourth-order NS scaling')
    zero(scale**4/scale**2-scale**2, 'horizontal integration gives a second-order source')
    zero(scale**2*scale/scale**3-1, 'one-dimensional parabolic potential is critical')
    zero(scale**2/scale**2-1, 'transverse slice flux is independently critical')
    # A nonnegative scalar source of mass two can have an unbounded heat potential.
    eps = s.symbols('eps', positive=True)
    zero(eps**-3*(2*eps)*eps**2-2, 'concentrated scalar source has fixed spacetime L1 mass')
    zero(eps**-3*eps**-1*eps*eps**2-eps**-1,
         'the same source has heat potential growing as inverse epsilon')
    # Standard 1D heat mappings for the two energy-controlled bulk sources.
    tau, T = s.symbols('tau T', positive=True)
    zero(s.integrate(tau**s.Rational(-1, 2), (tau, 0, T))-2*s.sqrt(T),
         'L-infinity time L1 space heat envelope is integrable')
    zero(s.sqrt(2*s.sqrt(T))-s.sqrt(2)*T**s.Rational(1, 4),
         'Cauchy-Schwarz pays the L2 time L2 space bulk source')
    return {
        'first_unpaid_observation': 'sup_(z,t) integral_0^t [G_nu(t-s)*j(s)](z) ds, with actual boundary data retained',
        'second_unpaid_observation': 'sup_(z,t) integral_disk sqrt(D), plus small-scale behavior needed for regularity',
        'scaling': 'both observations are invariant under u_lambda=lambda u(lambda x,lambda^2 t), B_lambda=lambda^2 B',
        'bulk_payment': 'energy bounds the two bulk sources in L2_t L2_z and L-infinity_t L1_z on a fixed cylinder',
        'L1_scope_test': 'j_eps=eps^-3 on |z|<eps and t_star-2eps^2<t<t_star-eps^2; mass=2, heat potential>=exp(-1/(4nu))/(sqrt(2pi nu)eps)',
        'scope': 'the scalar concentration source is not asserted to arise from NS; energy alone supplies no such endpoint heat mapping',
        'regularity_limit': 'bounded W and transverse flux give only the flux-boundedness step; the local flux-smallness argument remains separate',
    }


def actual_unforced_tests():
    x, y, z, t = s.symbols('x y z t', real=True)
    A, B, nu = s.symbols('A B nu', positive=True)
    coords = (x, y, z)
    grad = lambda f: s.Matrix([s.diff(f, j) for j in coords])
    lap = lambda u: s.Matrix([sum(s.diff(u[i], j, 2) for j in coords) for i in range(3)])
    curl = lambda u: s.Matrix([s.diff(u[2], y)-s.diff(u[1], z),
                               s.diff(u[0], z)-s.diff(u[2], x),
                               s.diff(u[1], x)-s.diff(u[0], y)])
    amp = A*s.exp(-nu*t)
    U = s.Matrix([s.sin(z)+s.cos(y), s.sin(x)+s.cos(z), s.sin(y)+s.cos(x)])
    u = amp*U
    G = u.jacobian(coords)
    p = -u.dot(u)/2
    need(s.simplify(curl(u)-u) == s.zeros(3, 1), 'ABC curl is the actual velocity')
    zero(s.trace(G), 'ABC flow is incompressible')
    need(s.simplify(s.diff(u, t)+G*u+grad(p)-nu*lap(u)) == s.zeros(3, 1),
         'decaying ABC field solves the full unforced positive-viscosity NS equation')
    q = u[2]
    point = {x:s.pi/2, y:0, z:0}
    zero(q.subs(point), 'the actual vertical vorticity crosses zero')
    zero((u.dot(grad(q))).subs(point)-amp**2,
         'the same actual vorticity has a nonzero derivative across its zero level')
    zero((u.dot(u)).subs(point)-5*amp**2, 'equatorial vorticity is nonzero')
    f = s.sqrt(q*q+B*B)
    flipped = q*u/f
    div_flipped = sum(s.diff(flipped[i], coords[i]) for i in range(3))
    zero(div_flipped.subs(point)-amp**2/B,
         'incompressibility does not make smoothly flipped vorticity divergence-free')
    # A transverse observer can miss all vorticity on another global unforced flow.
    shear = amp*s.Matrix([s.cos(z), s.sin(z), 0])
    need(s.simplify(s.diff(shear,t)+shear.jacobian(coords)*shear-nu*lap(shear)) == s.zeros(3,1),
         'transverse-mass test is an exact NS history with constant pressure')
    w = curl(shear)
    zero(w[2], 'the vertical observation is identically zero')
    zero(w.dot(w)-amp**2, 'the hidden transverse vorticity remains nonzero')
    zero(shear[2], 'the defect-production source is zero on the entire shear history')
    # The same field, observed along e1, also demonstrates a lossy Young bound.
    q1, v1 = w[0], shear[0]
    horizontal = w[1]*s.diff(q1,y)+w[2]*s.diff(q1,z)
    zero(horizontal, 'signed transverse production vanishes in the e1 frame too')
    # At amp=4, z=pi/3, B=K=1: D=7 and the unsigned source is positive.
    value = {t:0, A:4, z:s.pi/3}
    q1_value = s.simplify(q1.subs(value))
    v1_value = s.simplify(v1.subs(value))
    h2 = s.simplify((w[1]**2+w[2]**2).subs(value))
    D = h2-(q1_value*q1_value+1)
    zero(D-7, 'strictly positive cone defect in the exact heat shear')
    price = v1_value**2*D/(2*nu*(q1_value*q1_value+1)**s.Rational(3,2))
    zero(price-14/(5*s.sqrt(5)*nu), 'unsigned production is positive while actual signed production is zero')
    return {
        'ABC_history': 'u=A exp(-nu t)(sin z+cos y,sin x+cos z,sin y+cos x), p=-|u|^2/2, omega=u',
        'ABC_point': '(pi/2,0,0): omega_3=0, |omega|^2=5 A^2 exp(-2nu t), div[(omega_3/f)omega]=A^2 exp(-2nu t)/B',
        'shear_history': 'u=A exp(-nu t)(cos z,sin z,0), p=0, omega=-u',
        'e3_observation': 'W=B area and j=0, while all actual vorticity is transverse',
        'e1_unsigned_scope_test': 'at t=0,A=4,z=pi/3,B=K=1: signed mixed production=0 but unsigned defect price=14/(5sqrt(5)nu)>0',
        'scope': 'both are globally regular actual unforced histories; prepared geometry tests observer sufficiency, not above-datum renewal or singularity',
    }


if __name__ == '__main__':
    print(json.dumps({'flux_identity':flux_identity(), 'critical_costs':critical_costs(),
                      'actual_NS_tests':actual_unforced_tests(),
                      'status':'analytic flux audit; original-data cone-defect payment and arbitrary-data regularity OPEN'},
                     indent=2, sort_keys=True))
