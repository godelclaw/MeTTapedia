"""Exact checks for an angular NS core-history transfer.

The parabolic comparison and stochastic stopping arguments are analytic.
The transfer retains explicit profile, inflow, cap and history hypotheses;
it is not an arbitrary-data regularity theorem or a Lean certificate.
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


if __name__=='__main__':
    print(json.dumps({'angular_chain':angular_chain(),'barriers':radial_and_history(),
        'actual_NS_tests':exact_unforced_tests(),
        'remaining_obligations':'critical profile, inflow, boundary cap, uniform inner history and actual strain bound are not derived from arbitrary data'},
        indent=2,sort_keys=True))
