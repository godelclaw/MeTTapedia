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


def joint_directional_reconstruction():
    r, q, d = s.symbols('r q d', positive=True)
    Phi = (d*d+r*r)**s.Rational(3,4)-d**s.Rational(3,2)
    P1, P2 = s.diff(Phi,r), s.diff(Phi,r,2)
    psi = Phi+r*P1
    psi1, psi2 = s.diff(psi,r), s.diff(psi,r,2)
    zero(psi2-3*(12*d**4+12*d*d*r*r+5*r**4)/(8*(d*d+r*r)**s.Rational(9,4)),
         'the exact scalar reconstruction entropy is convex')
    zero(s.diff(r*Phi,r)-psi, 'normalized spherical average reconstructs the radial entropy')
    zero((psi-Phi)/r-P1, 'all-direction production reconstructs the original radial gradient')
    parallel = (r*r*psi1-2*r*psi+2*r*Phi)/r**3
    transverse = (psi1-r*parallel)/(2*r)
    zero(parallel-P2, 'parallel angular Hessian moment retains the original diffusion')
    zero(transverse-P1/r, 'transverse angular Hessian moment retains the original diffusion')
    zero(P2.subs(r,0)-s.Rational(3,2)/s.sqrt(d), 'the radial Hessian extends at zero')
    zero(psi2.subs(r,0)/3-s.Rational(3,2)/s.sqrt(d), 'spherical reconstruction extends at zero too')

    # Fixed coordinate observations change both diffusion and production.
    x,y,z,t = s.symbols('x y z t',real=True)
    coords=(x,y,z)
    v=s.Matrix(coords)
    Phi3=(d*d+v.dot(v))**s.Rational(3,4)-d**s.Rational(3,2)
    coord=sum((d*d+a*a)**s.Rational(3,4)-d**s.Rational(3,2) for a in v)
    Hr,Hc=s.hessian(Phi3,coords),s.hessian(coord,coords)
    axis={x:1,y:0,z:0,d:1};wa=s.Matrix([0,1,0])
    axis_gain=s.simplify((wa.T*(Hc-Hr)*wa)[0].subs(axis))
    zero(axis_gain-s.Rational(3,2)*(1-2**s.Rational(-1,4)), 'fixed-axis diffusion can be stronger')
    balanced={x:1,y:1,z:1,d:1};wb=s.Matrix([1,-1,0])
    balanced_gain=s.simplify((wb.T*(Hc-Hr)*wb)[0].subs(balanced))
    zero(balanced_gain-(s.Rational(9,4)*2**s.Rational(-1,4)-3/s.sqrt(2)),
         'the same diffusion comparison reverses in a balanced orientation')
    need(axis_gain>0 and balanced_gain<0, 'no uniform extra-diffusion sign survives orientation changes')

    # A compact solenoidal lift makes this an actual NS initial jet.
    omega=s.Matrix([2,1,0]);S=s.diag(-s.Rational(1,2),2,-s.Rational(3,2))
    cross=s.Matrix([[0,-omega[2],omega[1]],[omega[2],0,-omega[0]],[-omega[1],omega[0],0]])
    G=S+cross/2;u=G*v
    curl=lambda a:s.Matrix([s.diff(a[2],y)-s.diff(a[1],z),s.diff(a[0],z)-s.diff(a[2],x),s.diff(a[1],x)-s.diff(a[0],y)])
    zero(s.trace(G),'the affine NS jet is incompressible')
    need(curl(u)==omega,'the actual jet has the required curl')
    potential=-v.cross(u)/3
    need(s.simplify(curl(potential)-u)==s.zeros(3,1),'curl of a localized potential realizes the same inner jet')
    need(G*omega==s.Matrix([-1,2,0]),'actual initial vorticity evolution has the stated tangent direction')
    at={x:2,y:1,z:0,d:1}
    radial_rate=s.simplify(s.Matrix([s.diff(Phi3,j) for j in coords]).subs(at).dot(G*omega))
    coord_rate=s.simplify(s.Matrix([s.diff(coord,j) for j in coords]).subs(at).dot(G*omega))
    zero(radial_rate,'radial critical entropy has zero initial production at the jet center')
    zero(coord_rate-3*(2**s.Rational(-1,4)-5**s.Rational(-1,4)), 'fixed-coordinate entropy has positive production there')
    need(coord_rate>0,'a favorable radial source sign cannot be reused for component entropies')

    # Diffusion-comparison jets also have solenoidal polynomial realizations.
    for q0,w in [(s.Matrix([1,0,0]),wa),(s.Matrix([1,1,1]),wb)]:
        linear=s.Matrix([q0[1]*z-q0[2]*y/2,-q0[0]*z+q0[2]*x/2,0])
        quadratic=s.Matrix([w[1]*z*z/2,-w[0]*z*z/2,0])
        velocity=linear+quadratic
        potential=-v.cross(linear)/3-v.cross(quadratic)/4
        zero(sum(s.diff(velocity[i],coords[i]) for i in range(3)),'diffusion jet is solenoidal')
        need(curl(velocity)==q0+z*w,'the tested vorticity gradient is physically compatible')
        need(s.simplify(curl(potential)-velocity)==s.zeros(3,1),'compact curl lift preserves each diffusion jet')

    # A spatially aligned frame must retain its parabolic connection.
    nu=s.symbols('nu',positive=True);amp=s.exp(-nu*t)
    w=-amp*s.Matrix([s.cos(z),s.sin(z),0])
    R=s.Matrix([[-s.cos(z),-s.sin(z),0],[s.sin(z),-s.cos(z),0],[0,0,1]])
    need(s.simplify(R*R.T)==s.eye(3),'the aligning frame is orthogonal')
    zero(s.simplify(R.det())-1,'the aligning frame is orientation preserving')
    need(s.simplify(R*w)==s.Matrix([amp,0,0]),'the observed coordinates have no spatial direction variation')
    connection=-nu*s.diff(R,z,2)*w-2*nu*s.diff(R,z)*s.diff(w,z)
    need(s.simplify(connection+s.Matrix([nu*amp,0,0]))==s.zeros(3,1),
         'the frame connection restores the actual angular diffusion')
    return {
        'exact_scalar_entropy': 'psi_delta(q)=Phi_delta(q)+q Phi_delta_prime(q), Phi_delta(r)=(delta^2+r^2)^(3/4)-delta^(3/2)',
        'normalized_sphere_identity': 'average_e psi_delta(e.eta)=Phi_delta(|eta|), including eta=0',
        'complete_ledger': 'averaging production, reference work and diffusion gives EXACTLY the original critical radial ledger; no power or directional gain',
        'finite_axes': 'sum_i Phi_delta(eta_i) reconstructs critical mass but changes production and has no uniformly stronger diffusion',
        'actual_jet': 'a smooth compactly supported solenoidal curl lift has omega=(2,1,0), S=diag(-1/2,2,-3/2); radial rate0, component rate3(2^(-1/4)-5^(-1/4))>0 at t=0',
        'jet_scope': 'local positive-viscosity unforced NS existence makes these actual initial-time comparisons on R3 and in a periodic coordinate ball; no global history-price refutation',
        'aligned_frame': 'on the exact heat shear, R omega=(exp(-nu t),0,0), but the parabolic connection is -nu exp(-nu t)e1',
        'decision': 'multi-direction reconstruction alone is not the missing estimate; retain joint signed production and actual geometric diffusion',
        'scope': 'sphere integration and local PDE realization are analytic; exact algebra is checked, not newly Lean-certified',
    }


if __name__ == '__main__':
    print(json.dumps({'flux_identity':flux_identity(), 'critical_costs':critical_costs(),
                      'actual_NS_tests':actual_unforced_tests(),
                      'joint_directional_reconstruction':joint_directional_reconstruction(),
                      'status':'analytic flux audit; original-data cone-defect payment and arbitrary-data regularity OPEN'},
                     indent=2, sort_keys=True))
