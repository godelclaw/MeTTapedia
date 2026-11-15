"""Exact checks for an angular NS core-history transfer.

The parabolic comparison and stochastic stopping arguments are analytic.
The transfer retains explicit profile, inflow, cap and history hypotheses;
it is not an arbitrary-data regularity theorem or a Lean certificate.
A separate fixed-cap regularity route uses the Lei--Ren--Tian cone
criterion and does not need an inner temporal-modulus hypothesis.
"""
import json
import sympy as s
import mixed_parent_action as f


def angular_chain():
    c=s.symbols('c',real=True)
    A,nu,g,gap=s.symbols('A nu g gap',positive=True)
    psi=s.acos(c/A)-s.acos(1/A)
    denominator=s.sqrt(A*A-c*c)
    f.zero(s.diff(psi,c)+1/denominator,'smooth regularized angle derivative')
    f.zero(s.diff(psi,c,2)+c/denominator**3,'smooth regularized angle Hessian')
    q=(1-c*c)*g-gap
    geometry=s.diff(psi,c)*nu*c*g-nu*s.diff(psi,c,2)*q
    expected=-nu*c*((A*A-1)*g+gap)/denominator**3
    f.zero(geometry-expected,'hemisphere geometric term is nonpositive for A>1,c>=0')
    f.zero((A*A-c*c)-(1-c*c)-(A*A-1),'tangent forcing has contraction factor at most one')
    xi=s.Matrix([s.sqrt(1-c*c),0,c]);e=s.Matrix([0,0,1])
    f.zero((e-c*xi).dot(e-c*xi)-(1-c*c),'physical tangential source projection')
    f.zero((xi-c*e).dot(xi-c*e)-(1-c*c),'moving-frame source projection')
    return {'regularizer':'d_A=acos((e.xi)/A)-acos(1/A), A>1; d_A -> geodesic distance',
        'geometric_remainder':str(expected),
        'hypotheses':'|xi|=|e|=1, xi.e>=0, F.xi=0, |grad(e.xi)|^2<=(1-(e.xi)^2)|gradxi|^2',
        'fixed_frame':'L d <= |Ftan|',
        'moving_frame':'L d <= |Ftan|+|eprime|; frame changes are not free',
        'scope':'local scalar subsolution; actual NS identification and comparison analytic'}


def radial_and_history():
    r,nu,k,L=s.symbols('r nu k L',positive=True)
    g=1/(-s.log(r))
    radial=nu*(-s.diff(g,r,2)+(k-1)*s.diff(g,r)/r)
    f.zero(radial-nu*(k*(-s.log(r))-2)/(r*r*(-s.log(r))**3),'exact logarithmic source barrier')
    baseline=nu*(k*L-2)/(r*r*L**3)
    f.zero(baseline-nu*k/(2*r*r*L**2)-nu*(k*L-4)/(2*r*r*L**3),
           'positive barrier margin when |log r|>=4/k')
    rho=s.symbols('rho',positive=True);sigma=rho*rho*L**(2/k)/nu
    tail=s.powdenest((rho*rho/(4*nu*sigma))**(k/2),force=True)
    f.zero(tail-4**(-k/2)/L,'linear angular tail needs log^(2/k) history window')
    y=s.symbols('y',nonnegative=True)
    f.zero(s.diff(y*s.exp(-y),y)-s.exp(-y)*(1-y),'small-core modulus splice has no reversed logarithmic inequality')
    # Pure critical radial drift: the backward generator is nu(drr-2dr/r).
    inner,outer=s.symbols('inner outer',positive=True)
    p=(r**3-inner**3)/(outer**3-inner**3)
    f.zero(nu*(s.diff(p,r,2)-2*s.diff(p,r)/r),'outer-hit probability is harmonic')
    f.zero(p.subs(r,inner),'inner exit value zero')
    f.zero(p.subs(r,outer)-1,'outer exit value one')
    example=s.simplify(p.subs({inner:s.Rational(1,4),r:s.Rational(1,2),outer:1}))
    f.zero(example-s.Rational(1,9),'positive outer escape must not be hidden inside an inner-hit tail')
    return {'radial_condition':'r beta_r >=(k+1)nu, 0<k<3',
        'log_source':'L(1/|log r|)>=nu k/(2r^2|log r|^2) if |log r|>=4/k',
        'allowed_tangential_strain':'|Ftan|<=Lambda/(r^2|log r|^2)',
        'history_window':'sigma=rho^2|log rho|^(2/k)/nu',
        'tail_factor':str(tail),'core_splice':'min(C/L,C1 exp(-y)) (L+y)<=2max(C,C1), L>=1',
        'outer_escape_example':str(example),
        'stopping_rule':'separate recent inner exit, outer exit, and killed survival; preserve initial boundary',
        'scope':'barrier and history-exponent algebra; no stochastic simulation or unconditional hitting claim'}


def exact_unforced_tests():
    x,y,z,t=s.symbols('x y z t',real=True)
    nu,A,q=s.symbols('nu A q',positive=True)
    coords=(x,y,z);amp=s.exp(-nu*t)
    u=s.Matrix([amp*s.cos(z),amp*s.sin(z),0]);G=u.jacobian(coords)
    lap=lambda v:s.Matrix([sum(s.diff(v[i],c,2) for c in coords) for i in range(3)])
    f.zero(s.trace(G),'exact periodic divergence-free heat shear')
    f.need(s.simplify(s.diff(u,t)+G*u-nu*lap(u))==s.zeros(3,1),'full unforced NS with constant pressure')
    omega=s.Matrix([s.diff(u[2],y)-s.diff(u[1],z),s.diff(u[0],z)-s.diff(u[2],x),s.diff(u[1],x)-s.diff(u[0],y)])
    f.need(s.simplify(omega+u)==s.zeros(3,1),'actual vorticity is minus the velocity')
    xi=s.Matrix([-s.cos(z),-s.sin(z),0]);S=(G+G.T)/2
    alpha=s.simplify(xi.dot(S*xi));F=s.simplify(S*xi-alpha*xi)
    f.need(F==s.zeros(3,1),'physical tangential strain vanishes')
    f.zero(sum(s.diff(xi[i],z)**2 for i in range(3))-1,'physical direction gradient is nonzero')
    c=-s.cos(z);phi=s.acos(c/A)-s.acos(1/A)
    outside=s.simplify((-nu*s.diff(phi,z,2)).subs(z,0))
    f.zero(outside-nu/s.sqrt(A*A-1),'outside the hemisphere the regularized-angle inequality fails on actual NS')
    inside=s.simplify((-nu*s.diff(phi,z,2)).subs(z,2*s.pi/3))
    f.zero(inside+nu*(A*A-1)/(2*(A*A-s.Rational(1,4))**s.Rational(3,2)),'direct actual NS angle agrees with the hemisphere subsolution')
    # For e(t)=(-cos(qt),-sin(qt),0), the angle is qt-z on 0<qt-z<pi/2.
    em=s.Matrix([-s.cos(q*t),-s.sin(q*t),0])
    f.zero(s.trigsimp(xi.dot(em))-s.cos(z-q*t),'the moving-frame angle uses actual physical direction')
    angle=q*t-z
    Langle=s.diff(angle,t)-nu*sum(s.diff(angle,c,2) for c in coords)+u.dot(s.Matrix([s.diff(angle,c) for c in coords]))
    f.zero(Langle-q,'moving-frame angular fee is attained')
    f.zero(s.diff(em,t).dot(s.diff(em,t))-q*q,'observer angular speed is q')
    return {'actual_global_solution':'u=e^(-nu t)(cos z,sin z,0), p=0 on T3, any nu>0',
        'physical_tangential_strain':'0','physical_direction_gradient_squared':'1',
        'inside_hemisphere_rate':str(inside),
        'outside_hemisphere_rate':str(outside),'outside_scope':'validates the hemisphere restriction; no NS singularity',
        'moving_frame_rate':'q=|eprime| on 0<qt-z<pi/2',
        'moving_scope':'an observer changes orientation, not a force applied to the fluid'}


def cone_consumer():
    radius,nu=s.symbols('radius nu',positive=True)
    velocity=radius/nu;time=radius**2/nu;pressure=radius**2/nu**2
    factor=radius**3/nu**2
    f.zero(velocity*time-factor,'positive-viscosity local time normalization')
    f.zero(velocity**2*radius-factor,'physical nonlinear coefficient is unchanged')
    f.zero(pressure*radius-factor,'full pressure normalization')
    f.zero(velocity*radius**2-factor*nu,'unit viscosity after physical normalization')
    vorticity=velocity*radius
    f.zero(vorticity-radius**2/nu,'vorticity and threshold scale together')
    energy=velocity**2/radius**3
    diffusion=(velocity*radius)**2/(radius**3*time)
    f.zero(diffusion-energy*nu,'local suitability energy and dissipation share a positive factor')
    gamma,c=s.symbols('gamma c',positive=True)
    gap=1-s.sqrt(1-gamma**2)
    f.zero((1-gap)**2-(1-gamma**2),'cap-to-double-cone aperture conversion')
    f.zero((1-gamma**2)-(1-c*c)-(c-gamma)*(c+gamma),
           'one shared projection lower bound controls transverse magnitude')
    phi,logradius,Lambda,k=s.symbols('phi logradius Lambda k',positive=True)
    B=2*Lambda/(nu*k);margin=(s.pi/2-phi)/2
    f.zero(B*nu*k/(2*radius**2*logradius**2)-Lambda/(radius**2*logradius**2),'angular source price matches the logarithmic barrier')
    f.zero(phi+margin-(s.pi/4+phi/2),'fixed cap may have any half-angle below pi/2')
    f.zero(s.cos(s.pi/4+phi/2)-s.sin(s.pi/4-phi/2),'positive cone margin after the angular barrier')
    v1=s.Matrix([s.sin(phi),0,s.cos(phi)]);v2=s.Matrix([-s.sin(phi),0,s.cos(phi)])
    f.zero(v1.cross(v2).dot(v1.cross(v2))-s.sin(2*phi)**2,'sharp pairwise cap angle for the rotating-axis corollary')
    example=s.simplify(1-s.sin(s.pi/4))
    f.zero(example-(1-s.sqrt(2)/2),'explicit aperture witness at half-angle pi/4')
    # A pointwise axis choice cannot replace one common axis in the cylinder.
    a,b,d=s.symbols('a b d',real=True);e=s.Matrix([a,b,d]);perp=s.Matrix([b,-a,0])
    f.zero(e.dot(perp),'a full direction circle meets every equatorial plane')
    f.zero(perp.dot(perp)-a*a-b*b,'nonvertical axes have a nonzero equatorial witness')
    x,y,z,t=s.symbols('x y z t',real=True);n=s.Integer(4)
    u=s.exp(-nu*n*n*t)*s.Matrix([s.cos(n*z),s.sin(n*z),0])
    G=u.jacobian((x,y,z));lap=s.Matrix([sum(s.diff(u[i],j,2) for j in (x,y,z)) for i in range(3)])
    f.need(s.simplify(s.diff(u,t)+G*u-nu*lap)==s.zeros(3,1),
           'the circle witness is an exact unforced periodic heat shear')
    direction=s.Matrix([-s.cos(4*z),-s.sin(4*z),0]);shared=s.Matrix([1,1,0])/s.sqrt(2)
    sampled=[]
    for point in [-s.pi/4,-s.pi/8,0,s.pi/8]:
        value=s.simplify(direction.subs(z,point).dot(shared)**2)
        f.zero(value-s.Rational(1,2),'four exact physical samples share an apparently safe cone')
        sampled.append(str(value))
    f.zero(direction.subs(z,-s.pi/16).dot(shared),'an unsampled actual high-vorticity point is perpendicular')
    f.zero(4*s.exp(-16*nu*t).subs(t,s.log(2)/(16*nu))-2,'sample and missed vorticity both exceed threshold one')
    return {'primary_theorem':'Lei--Ren--Tian2501.08976v1 Theorem1.1, local suitable weak, one fixed axis, positive threshold and aperture gap',
        'fixed_cone':'above M, |xi cross e|<=1-delta, delta>0 uniform throughout one cylinder',
        'normalization':'v(s,y)=R/nu u(T+R^2 s/nu,x0+Ry), q=R^2/nu^2 p; omega_v=R^2/nu omega_u',
        'fixed_cap_exclusion':'phi0<pi/2; 2Lambda/(nu k|logR0|)<=(pi/2-phi0)/2 gives one uniform cone and regularity under local suitability',
        'temporal_modulus':'not required for this fixed-cap regularity branch',
        'unused_transfer_inputs':'critical gradient and weak L3/2 concentration are not needed by this separate cone consumer',
        'rotating_axis_corollary':'Corollary1.6 assumes uniform pairwise separation from right angles at ALL nonzero vorticity in each time slice; no high-only replacement',
        'singularity_requires':'for every fixed axis, every aperture gap, every finite threshold and every smaller cylinder, a regular high-vorticity point escapes toward the equator',
        'sampling_scope_test':{'four_sample_projection_squares':sampled,'missed_projection':'0 at z=-pi/16','actual_vorticity_magnitude':'2 at t=log(2)/(16nu), above threshold1','meaning':'finite samples cannot certify a spacetime cone without continuum control'},
        'scope':'external PDE theorem remains analytic and not Lean-certified; arbitrary-data cone supply or renewal payment OPEN'}


if __name__=='__main__':
    print(json.dumps({'angular_chain':angular_chain(),'barriers':radial_and_history(),
        'actual_NS_tests':exact_unforced_tests(),'cone_consumer':cone_consumer(),
        'remaining_obligations':'arbitrary-data cone supply or payment for renewed equatorial escapes; the temporal modulus is only an input to the separate spatial log-modulus transfer'},
        indent=2,sort_keys=True))
