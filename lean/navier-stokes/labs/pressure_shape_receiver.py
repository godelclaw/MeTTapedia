"""Exact pressure-shape identities and two actual-NS receiver tests.

Stochastic transport, PDE evolution and short-time remainders are analytic.
The published instantaneous symmetry is reused, not claimed as a discovery.
"""
import json
import sympy as s

import mixed_parent_action as f
from projective_deformation import sphere_mean


def pairing(A,B):
    return s.trace(A.T*B)


def comm(A,B):
    return A*B-B*A


def shape():
    a,b,c,d,e=s.symbols('a b c d e',real=True)
    x,y,z=s.symbols('wx wy wz',real=True)
    S=s.Matrix([[a,c,d],[c,b,e],[d,e,-a-b]])
    omega=s.Matrix([x,y,z]);W=s.Matrix([[0,-z,y],[z,0,-x],[-y,x,0]])/2
    B=S+W;G=comm(S,W)
    f.zero(s.trace(G),'the commutator is trace free')
    for q in G-G.T:f.zero(q,'the pressure-shape commutator is symmetric')
    for q in W*omega:f.zero(q,'physical vorticity lies in the rotation kernel')
    f.zero(omega.dot(G*omega),'the physical directional pressure receiver is unchanged')
    for j in range(3):f.zero(pairing(S**j,G),'strain spectral receivers annihilate the commutator')
    f.zero(pairing(W*W,G),'the rotation-square receiver annihilates the commutator')
    for j in [1,2,3]:
        derivative=sum((S**k*G*S**(j-1-k) for k in range(j)),s.zeros(3))
        f.zero(omega.dot(derivative*omega),'instantaneous mixed shape invariants are unchanged')
    n=list(s.symbols('n0:3',real=True));v=s.Matrix(n)
    alpha=v.dot(S*v);ge=v.dot(G*v)
    T1=s.Matrix(3,3,lambda i,j:4*sphere_mean(v[i]*v[j]*alpha,n))
    for q in T1-s.Rational(8,15)*S:
        f.zero(q,'the initially isotropic noisy tensor acquires its complete first variation')
    f.zero(sphere_mean(ge*alpha,n),'an initially isotropic first moment has no commutator work')
    f.zero(sphere_mean(ge*alpha**2,n),'the fourth-order source retains its exact commutator null')
    f.zero(sphere_mean(ge**2,n)-s.Rational(2,15)*pairing(G,G),
           'the angular commutator square has its complete normalized coefficient')
    P=s.Matrix([[2,3,5],[3,7,11],[5,11,13]])
    LuS=-S*S-W*W-P
    f.zero(-pairing(LuS,G)-pairing(P,G),'actual NS retains the directional pressure contribution')
    # The t^2 coefficient includes current G, not just the initial receiver.
    D=s.Matrix([[3,5,7],[5,11,13],[7,13,-14]])
    E=s.Matrix([[0,17,-19],[-17,0,23],[19,-23,0]])
    Gt=comm(D,W)+comm(S,E)
    f.zero(pairing(D,G)+pairing(S,Gt),'differentiate the current single-time null before truncation')
    f.zero(pairing(B*S+S*B.T,G)+pairing(G,G),
           'the noisy receiver rotation creates the retained signed square')
    return {'G':'[S,W]=SW-WS; the reference uses the opposite sign with a free multiplier',
            'physical_receiver':'xi.Gxi=0 for xi=omega/|omega|',
            'noisy_receiver':'T=int ee^T g; replacing P by P+gamma G changes its pressure work by gamma T:G',
            'actual_NS_startup':'T:G=(4/15)t^2(P0:G0-|G0|F^2)+O(t^3)'}


def regularized_summary():
    normP2,pg,g2,eps=s.symbols('P2 PG G2 eps',real=True)
    coefficient=pg/(g2+eps**2)
    reduced=normP2-2*coefficient*pg+coefficient**2*g2
    f.zero(normP2-reduced-pg**2*(g2+2*eps**2)/(g2+eps**2)**2,
           'a fixed positive regularizer gives a norm-decreasing pressure summary')
    return {'summary':'P_eps=P-(P:G)G/(|G|F^2+eps^2), eps>0 fixed',
            'norm_drop':'(P:G)^2(|G|F^2+2eps^2)/(|G|F^2+eps^2)^2',
            'scope':'same physical directional contraction, not necessarily a pressure Hessian or rank-two tensor'}


def exact_decaying_cell():
    x,y,z,t=s.symbols('x y z t',real=True);A,nu=s.symbols('A nu',positive=True)
    coords=s.Matrix([x,y,z]);a=A*s.exp(-nu*t)
    u=s.Matrix([-a*s.sin(y),a*s.sin(x),0]);p=-a*a*s.cos(x)*s.cos(y)
    B=u.jacobian(coords);S=(B+B.T)/2;W=(B-B.T)/2;G=comm(S,W)
    H=s.hessian(p,coords);Hdev=H-s.trace(H)*s.eye(3)/3
    lap=s.Matrix([sum(s.diff(v,q,2) for q in coords) for v in u])
    residual=u.diff(t)+B*u+s.Matrix([s.diff(p,q) for q in coords])-nu*lap
    for q in residual:f.zero(q,'the full decaying cell solves actual unforced NS at every time')
    f.zero(s.trace(B),'the actual cell is incompressible')
    at0={x:0,y:0,z:0}
    for q in G.subs(at0):f.zero(q,'the gauge direction vanishes at an actual vorticity maximum')
    f.zero(s.det(Hdev.subs(at0))+s.Rational(2,27)*a**6,
           'the actual anisotropic pressure is invertible where the gauge direction vanishes')
    rho,gamma=s.symbols('rho gamma',real=True)
    on_line={x:rho,y:0,z:0}
    determinant=s.det((Hdev+gamma*G).subs(on_line))
    roots=[2*s.cos(rho)/(3*s.sin(rho)**2),-2*s.cos(rho)/(3*s.sin(rho)**2)]
    for root in roots:f.zero(determinant.subs(gamma,root),'the near-core rank-reducing coefficients retain their singular denominator')
    for root in roots:
        f.zero(s.limit(rho*rho*root,rho,0)**2-s.Rational(4,9),
               'every rank-reducing branch diverges quadratically along the given line')
    return {'actual_flow':'u=A exp(-nu t)(-sin y,sin x,0), p=-A^2 exp(-2nu t)cosx cosy',
            'center':'G=0, |omega|=2A exp(-nu t), det(dev Hess p)=-2A^6 exp(-6nu t)/27',
            'nearby_rank_reducing_gamma':'+-2cos(rho)/(3sin(rho)^2), magnitude asymptotic 2/(3rho^2)',
            'scope':'regular actual periodic NS; refutes an everywhere finite bounded gauge, not the published generic/statistical reduction'}


def actual_cyclic_receiver():
    A,nu=s.symbols('A nu',positive=True)
    u=f.vadd(f.harmonic((0,1,0),(A,0,0),True),
             f.harmonic((0,0,1),(0,A,0),True),
             f.harmonic((1,0,0),(0,0,A),True))
    f.physical(u);N,p0=f.source(u)
    f.need(not p0,'the actual initial cyclic pressure vanishes')
    lap=[{k:-sum(q*q for q in k)*a for k,a in v.items()} for v in u]
    ut=f.vadd(f.vscale(nu,lap),N)
    _,pplus=f.source(f.vadd(u,ut));_,put=f.source(ut)
    pt=f.add(pplus,f.scale(-1,f.add(p0,put)))
    f.need(bool(pt),'the actual generated canonical pressure is not frozen')
    x,y,z=s.symbols('x y z',real=True)
    B=s.Matrix([[0,A*s.cos(y),0],[0,0,A*s.cos(z)],[A*s.cos(x),0,0]])
    S=(B+B.T)/2;W=(B-B.T)/2;G=comm(S,W)
    def mean(expr):
        for q in [x,y,z]:expr=s.integrate(s.expand_trig(s.expand(expr)),(q,-s.pi,s.pi))/(2*s.pi)
        return s.simplify(expr)
    G2=mean(pairing(G,G))
    f.zero(G2-s.Rational(3,16)*A**4,'the complete spatial commutator square is positive')
    coefficient=-s.Rational(4,15)*G2
    f.zero(coefficient+A**4/20,'the actual noisy pressure receiver leaves the shape symmetry at order two')
    e=list(s.symbols('e0:3',real=True));v=s.Matrix(e);alpha=v.dot(B*v)
    # An independent direct g PDE jet at one point uses the FULL NS tangent.
    # It retains Eulerian transport and viscosity before angular integration.
    point={x:0,y:s.pi/3,z:s.pi/2}
    coords=[x,y,z]
    def value(poly):
        return s.simplify(sum(c*s.exp(s.I*sum(k[j]*point[coords[j]] for j in range(3)))
                              for k,c in poly.items()))
    Bt=s.Matrix(3,3,lambda i,j:value(f.dx(ut[i],j)))
    B0=B.subs(point);S0=S.subs(point);W0=W.subs(point);G0=G.subs(point)
    St=(Bt+Bt.T)/2;Wt=(Bt-Bt.T)/2;Gt=comm(St,W0)+comm(S0,Wt)
    a0=alpha.subs(point);at=v.dot(Bt*v)
    u0=s.Matrix([value(poly) for poly in u])
    transport=sum(u0[j]*s.diff(alpha,coords[j]).subs(point) for j in range(3))
    lapalpha=sum(s.diff(alpha,q,2).subs(point) for q in coords)
    orient=2*(B0*v).dot(S0*v)-2*a0*a0
    gtt=4*at+16*a0*a0-4*transport-4*orient+4*nu*lapalpha
    direct=sphere_mean(v.dot(G0*v)*gtt+8*a0*v.dot(Gt*v),e)
    f.zero(direct+s.Rational(8,15)*pairing(G0,G0),
           'the direct actual NS second jet retains transport, diffusion and the current moving receiver')
    fisher_leading=4*sphere_mean(mean(sum(s.diff(alpha,q)**2 for q in [x,y,z])),e)
    f.zero(fisher_leading-s.Rational(2,5)*A*A,'the retained inverse Fisher currency has its actual leading coefficient')
    f.zero(-coefficient/(nu*fisher_leading)-A*A/(8*nu),
           'the missing receiver component has no amplitude-independent inverse-Fisher price')
    energy_rate=2*sum(f.times(a,b).get((0,0,0),0) for a,b in zip(u,ut))
    f.zero(energy_rate+3*nu*A*A,'actual physical energy decreases while the joint receiver changes')
    return {'datum':'u0=A(siny,sinz,sinx), every finite A,nu>0',
            'generated_velocity_modes':len(set().union(*N)),
            'pressure_time_derivative_modes':len(pt),'mean_G_squared':str(G2),
            'direct_second_jet_at_(0,pi/3,pi/2)':str(direct),
            'mean_T_G':'-A^4 t^2/20+O(t^3)',
            'mean_inverse_Fisher':'(2/5)A^2 t^2+O(t^3)',
            'ratio_to_nu_Fisher':'A^2/(8nu)+O(t)',
            'scope':'actual local NS and stochastic receiver transfer analytic, not a simulation or new Lean theorem'}


def actual_regularized_correction():
    A,nu,eps=s.symbols('A nu eps',positive=True)
    u=f.vadd(f.harmonic((0,1,0),(A,0,0),True),
             f.harmonic((0,0,2),(0,A,0),True),
             f.harmonic((3,0,0),(0,0,A),True))
    f.physical(u);N,p0=f.source(u)
    f.need(not p0,'the unequal-scale actual pressure also starts from zero')
    lap=[{k:-sum(q*q for q in k)*a for k,a in v.items()} for v in u]
    ut=f.vadd(f.vscale(nu,lap),N)
    _,pplus=f.source(f.vadd(u,ut));_,put=f.source(ut)
    pt=f.add(pplus,f.scale(-1,f.add(p0,put)))
    def at0(poly):return s.simplify(sum(poly.values()))
    B=s.Matrix(3,3,lambda i,j:at0(f.dx(u[i],j)))
    S=(B+B.T)/2;W=(B-B.T)/2;G=comm(S,W)
    Pt=s.Matrix(3,3,lambda i,j:at0(f.dx(f.dx(pt,i),j)))
    G2=pairing(G,G);PtG=pairing(Pt,G)
    f.zero(G2-s.Rational(49,2)*A**4,'the full unequal-scale initial commutator is retained')
    f.zero(PtG-63*A**5,'the generated actual canonical pressure sees the discarded component')
    coefficient=-(s.Rational(4,15)*G2)*PtG/(G2+eps**2)
    f.zero(coefficient+s.Rational(2058,5)*A**9/(s.Rational(49,2)*A**4+eps**2),
           'even the regularized optimal summary has a nonzero reached local pressure correction')
    return {'datum':'u0=A(siny,sin2z,sin3x)',
            'observation':'x=y=z=0, actual original prefix; no pressure or receiver reset',
            'P0':'0','P_t_G0':'63A^5','G0_squared':'49A^4/2',
            'T_P_minus_T_Peps':'-[2058A^9/(5(49A^4/2+eps^2))]t^3+O(t^4)',
            'scope':'local pointwise correction, not a global spatial sign or a full-original-data budget refutation'}


if __name__=='__main__':
    print(json.dumps({'instantaneous_shape':shape(),'regularized_summary':regularized_summary(),
                      'rank_degeneracy':exact_decaying_cell(),'actual_noisy_receiver':actual_cyclic_receiver(),
                      'actual_optimal_summary_correction':actual_regularized_correction(),
                      'global_status':'arbitrary-data R3/T3 history payment OPEN; no critical power gain claimed'},
                     indent=2,sort_keys=True))
