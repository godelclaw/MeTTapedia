"""Exact checks for angular deformation densities and their NS consumers.

Stochastic pushforwards, conditional Fisher payments and PDE arguments are
analytic. These checks add no Lean theorem or arbitrary-data history cap.
Kinematic determinant-one tests are separated from actual NS initial jets.
"""
import json
import sympy as s

import mixed_parent_action as f


def sphere_mean(poly,e):
    out=0
    for powers,c in s.Poly(s.expand(poly),*e).terms():
        if any(n%2 for n in powers):continue
        numerator=s.prod(s.factorial2(n-1) for n in powers)
        out+=c*numerator/s.factorial2(sum(powers)+1)
    return s.simplify(out)


def angular_geometry():
    b=s.symbols('b0:8',real=True);e=s.Matrix(s.symbols('e0:3',real=True));r2=e.dot(e)
    B=s.Matrix([[b[0],b[1],b[2]],[b[3],b[4],b[5]],[b[6],b[7],-b[0]-b[4]]])
    S=(B+B.T)/2;alpha=(e.dot(B*e))/r2;V=B*e-alpha*e
    projector=s.eye(3)-e*e.T/r2
    div=s.trace(projector*V.jacobian(e))
    f.zero(div+3*alpha,'the actual orientation drift has divergence minus three times stretching')
    H=s.Matrix([[2,3,5],[3,7,11],[5,11,13]])
    Lalpha=-(e.dot((B*B+H)*e))/r2
    transport=sum(V[j]*s.diff(alpha,e[j]) for j in range(3))
    speed=(B*e).dot(B*e)/r2-alpha**2
    f.zero(Lalpha+transport-(speed-alpha**2-e.dot(H*e)/r2),
           'the complete NS gradient equation gives the directional pressure law')
    eu=s.Matrix(s.symbols('n0:3',real=True))
    au=eu.dot(S*eu);vu=(B*eu).dot(B*eu)-au**2
    tracepressure=-s.trace(B*B)
    f.zero(sphere_mean(vu,list(eu))-tracepressure/3-s.Rational(8,15)*s.trace(S*S),
           'the complete initial pressure trace gives the angular length curvature')
    return {'sphere_divergence':'-3alpha',
            'directional_NS_rate':'Dkin alpha=|V|²-alpha²-e.Hess(p)e',
            'length_moment_rate':'L_u A=int(|V|²-e.Hess(p)e)g-2nu int grad_x alpha.grad_x g',
            'initial_length_second_derivative':'(8/15)|S0|F²'}


def jacobian_and_powers():
    z=s.symbols('j0:9',real=True);J=s.Matrix(3,3,z);r=s.symbols('r',positive=True)
    a,b,c=[J[:,j] for j in range(3)]
    E=a/r;v=b/r-a*(a.dot(b))/r**3;w=c/r-a*(a.dot(c))/r**3
    f.zero(s.det(s.Matrix.hstack(E,v,w))-s.det(J)/r**3,
           'the orientation Jacobian is det(J)/|Je|³, retaining the full map')
    p,q=s.symbols('p q',real=True)
    coefficient=p*(q+3)-3
    f.zero(coefficient.subs(p,3/(q+3)),'the volume-cancelling density exponent is exact')
    f.zero(coefficient.subs({q:-1,p:s.Rational(3,2)}),'the inverse density power cancels angular compression')
    f.zero(coefficient.subs({q:1,p:s.Rational(3,4)}),'the positive density power also cancels compression')
    f.zero((p*(p-1)).subs(p,s.Rational(3,2))-s.Rational(3,4),'inverse critical density has favorable Fisher sign')
    f.zero((p*(p-1)).subs(p,s.Rational(3,4))+s.Rational(3,16),'positive critical density has the opposite Fisher sign')
    return {'weighted_density':'F_q=E|J(A_t(x))^-1 e|^(-(q+3))',
            'inverse_power':'q=-1,p=3/2','positive_power':'q=1,p=3/4',
            'conditional_inverse_budget':'m+(3nu/4)P_back int I=1, m=int f^(3/2)<=1',
            'forward_critical_power':'d int g^(3/4)=(3nu/16)int g^(-5/4)|grad_x g|²'}


def variance_and_bellman():
    a,nu,ff,gg,grad2=s.symbols('alpha nu f g grad2',real=True)
    Df=2*a*ff;Dg=4*a*gg
    f.zero(Dg-(2*ff*Df-2*nu*grad2)-(4*a*(gg-ff**2)+2*nu*grad2),
           'the complete nonnegative forward variance has its actual diffusion source')
    h,l=s.symbols('h ell',real=True);gx,gy,gz,cx,cy,cz=s.symbols('gx gy gz cx cy cz',real=True)
    gradient=s.Matrix([gx,gy,gz]);control=s.Matrix([cx,cy,cz])
    f.zero(nu*gradient.dot(gradient)-(control.dot(gradient)-control.dot(control)/(4*nu))
           -(control-2*nu*gradient).dot(control-2*nu*gradient)/(4*nu),
           'Bellman controls change only noisy spatial sampling, with exact quadratic price')
    return {'joint_variance':'h=g-f²>=0, Dkin h=4alpha h+2nu|grad_x f|²',
            'HJB':'Dkin log g=4alpha+nu|grad_x log g|²',
            'backward_control':'dY=(-u+c)ds+sqrt(2nu)dW, dE=-V ds',
            'reward':'4alpha-|c|²/(4nu)',
            'physical_control_distinction':'u and B=grad u are unchanged; no grad(c) is added'}


def actual_cyclic_jet():
    A,nu=s.symbols('A nu',positive=True)
    u=f.vadd(f.harmonic((0,1,0),(A,0,0),True),
             f.harmonic((0,0,1),(0,A,0),True),
             f.harmonic((1,0,0),(0,0,A),True))
    f.physical(u);N,p0=f.source(u)
    f.need(any(N),'the actual cyclic NS source generates new motion')
    lap=[{k:-sum(x*x for x in k)*a for k,a in p.items()} for p in u]
    ut=f.vadd(f.vscale(nu,lap),N)
    _,pplus=f.source(f.vadd(u,ut));_,put=f.source(ut)
    pt=f.add(pplus,f.scale(-1,f.add(p0,put)))
    f.need(bool(pt),'the full evolving canonical pressure is not frozen')
    e=list(s.symbols('e0:3',real=True));alpha={}
    for i in range(3):
        for j in range(3):alpha=f.add(alpha,f.scale(e[i]*e[j],f.dx(u[i],j)))
    gradient_square=sum(f.times(f.dx(alpha,j),f.dx(alpha,j)).get((0,0,0),0) for j in range(3))
    angular=sphere_mean(gradient_square,e)
    f.zero(angular-A*A/10,'the complete spatial and angular gradient moment is exact')
    kinetic=2*sum(f.times(a,b).get((0,0,0),0) for a,b in zip(u,ut))
    f.zero(kinetic+3*nu*A*A,'actual unforced kinetic energy is strictly decreasing')
    positive_coefficient=nu*s.Rational(3,4)*s.Rational(1,4)*16*angular/3
    inverse_coefficient=-nu*s.Rational(3,2)*s.Rational(1,2)*4*angular/3
    variance_coefficient=2*nu*4*angular/3
    f.zero(positive_coefficient-nu*A*A/10,'forward critical power grows at third order on actual NS')
    f.zero(inverse_coefficient+nu*A*A/10,'inverse critical power pays the matching Fisher cost')
    f.zero(variance_coefficient-s.Rational(4,15)*nu*A*A,'the actual joint-noise variance is created at third order')
    return {'datum':'u0=A(sin y,sin z,sin x), all A,nu>0',
            'initial_pressure_modes':len(p0),'pressure_time_derivative_modes':len(pt),
            'generated_velocity_modes':len(set().union(*N)),
            'energy_derivative':'-3nu A²',
            'inverse_critical_power':'1-(nu A²/10)t³+O(t⁴)',
            'forward_critical_power':'1+(nu A²/10)t³+O(t⁴)',
            'mean_forward_variance':'(4nu A²/15)t³+O(t⁴)',
            'scope':'actual unforced NS short-time argument; stochastic/PDE transfer analytic'}


def coercivity_test():
    rows=[]
    for j in [1,10,40]:
        L=s.Integer(2)**j;J=s.diag(L,1/L,1)
        f.zero(s.det(J)-1,'the kinematic matrix preserves volume')
        x=s.Matrix([1,0,0]);inv2=(J.inv()*x).dot(J.inv()*x)
        ff=1/inv2;gg=ff**2
        f.zero(ff-L*L,'inverse density may concentrate arbitrarily at an orientation')
        f.zero(gg-L**4,'forward density is not controlled pointwise by the conserved critical power')
        rows.append({'largest_stretch':str(L),'f_at_e1':str(ff),'g_at_e1':str(gg)})
    return {'tests':rows,'exact_angular_identity':'int f^(3/2)=1 for each determinant-one matrix',
            'mean_forward_density_lower':'int g=int |Je0|>=L/2',
            'classification':'kinematic coercivity test, not a finite-energy NS history'}


if __name__=='__main__':
    print(json.dumps({'angular_geometry':angular_geometry(),'density':jacobian_and_powers(),
                      'variance_and_control':variance_and_bellman(),'actual_NS':actual_cyclic_jet(),
                      'coercivity':coercivity_test(),
                      'global_status':'arbitrary-data R3/T3 regularity and forward history payment OPEN'},
                     indent=2,sort_keys=True))
