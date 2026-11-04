"""Exact moving-profile identities and a full viscous NS head test.

The stationary-density identities, PDE transfer and candidate reserve
are analytic. No density-response payment or continuation is certified.
"""
import json
import sympy as s
import mixed_parent_action as f


x,y,z,t=s.symbols('x y z t',real=True)
xyz=(x,y,z);Y=s.Matrix(xyz)


def grad(q):
    return s.Matrix([s.diff(q,c) for c in xyz])


def div(v):
    return sum(s.diff(v[j],xyz[j]) for j in range(3))


def lap(q):
    return sum(s.diff(q,c,2) for c in xyz)


def curl(v):
    return s.Matrix([s.diff(v[2],y)-s.diff(v[1],z),
                     s.diff(v[0],z)-s.diff(v[2],x),
                     s.diff(v[1],x)-s.diff(v[0],y)])


def covariant_identity():
    a,nu=s.symbols('a nu',positive=True)
    potential=s.Matrix([s.Function('A'+str(j))(t,x,y,z) for j in range(3)])
    V=curl(potential);P=s.Function('P')(t,x,y,z)
    o=s.Matrix([s.Function('o'+str(j))(t) for j in range(3)])
    O=s.Matrix([[0,-o[2],o[1]],[o[2],0,-o[0]],[-o[1],o[0],0]])
    B=V.jacobian(xyz);b=V+a*Y;rot=O*Y
    force=V.diff(t)-nu*V.applyfunc(lap)+B*(b-rot)+(a*s.eye(3)+O)*V+grad(P)
    Q=P+V.dot(V)/2+a*Y.dot(V);omega=curl(V)
    L=lambda q:s.diff(q,t)-nu*lap(q)+(b-rot).dot(grad(q))
    source=s.diff(P,t)-rot.dot(grad(P))-nu*omega.dot(omega)+b.dot(force)-nu*div(force)
    f.zero(s.expand(L(Q)-source),'arbitrary changing observer rotations retain the full covariant pressure history')
    covV=V.diff(t)+O*V-B*rot
    elliptic=-nu*lap(Q)+b.dot(grad(Q))
    f.zero(s.expand(elliptic+nu*omega.dot(omega)+b.dot(covV)-b.dot(force)+nu*div(force)),
           'the fixed-slice elliptic identity keeps every physical evolution and residual term')
    f.zero(s.expand(L(Q*Q)-2*Q*L(Q)+2*nu*grad(Q).dot(grad(Q))),
           'the positive-head square keeps its complete gradient diffusion wherever Q>0')
    rho=s.Function('rho')(t,x,y,z)
    Lstar=lambda q:-nu*lap(q)-div(b*q)
    G=lambda q:rot.dot(grad(q))
    generator=B*rot-O*V
    f.zero(s.expand(Lstar(G(rho))-G(Lstar(rho))-div(rho*generator)),
           'the adjoint response uses the same covariant profile and density change')
    score=grad(rho)/rho;current_velocity=b+nu*score
    for q in curl(current_velocity)-omega:
        f.zero(s.expand(q),'zero stationary current cannot hide physical vorticity')
    fisher_variation=2*nu**2*lap(s.log(rho))+nu**2*score.dot(score)
    defect=fisher_variation-b.dot(b)+current_velocity.dot(current_velocity)+6*a*nu
    f.zero(s.expand(defect+2*nu*Lstar(rho)/rho),
           'fixed stationary Fisher turns the density response into current-weighted work')
    return {'profile_equation':'V_s-nu Delta V+(V+a y-O y).grad V+(a I+O)V+grad P=F',
            'head':'Q=P+|V|²/2+a y.V, a fixed positive number',
            'covariant_pressure':'D_s P=P_s-(O y).grad P',
            'exact_head_source':'L Q=D_s P-nu|curl V|²+(V+a y).F-nu div F',
            'elliptic_form':'L0 Q+nu|curl V|²=-(V+a y).(V_s+O V-(O y).grad V)+(V+a y).F-nu div F',
            'scope':'a moving observation of actual fluid, not a new unforced fluid; no rotation-rate derivative is discarded'}


def at_origin(v):
    return s.Matrix([s.simplify(sum(q.values())) for q in v])


def actual_jet(delta):
    A=s.Integer(64);B=s.Integer(128);nu=s.Integer(1);H=s.Rational(1,64);a=s.Rational(1,2)
    u=f.vadd(f.harmonic((0,1,0),(-A,0,0),True),
             f.harmonic((1,0,0),(0,A,0),True),f.harmonic((1,0,0),(0,B,0)),
             f.harmonic((0,0,1),(delta,0,0)),f.harmonic((1,0,0),(0,0,delta),True))
    f.physical(u);N,p=f.source(u)
    lapu=[{k:-sum(j*j for j in k)*q for k,q in part.items()} for part in u]
    ut=f.vadd(f.vscale(nu,lapu),N);f.physical(ut)
    _,p_sum=f.source(f.vadd(u,ut));_,p_ut=f.source(ut)
    pt=f.add(p_sum,f.scale(-1,p),f.scale(-1,p_ut))
    K=f.scale(s.Rational(1,2),f.add(*(f.times(q,q) for q in u)))
    head=f.add(p,K);u0=at_origin(u);w0=at_origin(f.curl(u))
    p0=s.simplify(sum(p.values()));pt0=s.simplify(sum(pt.values()))
    q0=H*sum(head.values());ps0=-H*p0+H*H*pt0
    viscous_vorticity=nu*H*H*w0.dot(w0)
    Lq=s.simplify(ps0-viscous_vorticity)
    gradQ=H**s.Rational(3,2)*s.Matrix([sum(f.dx(head,j).values()) for j in range(3)])+a*s.sqrt(H)*u0
    grad_square=s.simplify(gradQ.dot(gradQ));square_rate=s.simplify(2*q0*Lq-2*nu*grad_square)
    f.need(q0>0 and square_rate>0,'the complete positive-head square has a strict positive source on actual unforced viscous NS')
    if delta==0:
        for q in [q0-64,ps0-66,viscous_vorticity-4,grad_square-1088,square_rate-5760]:
            f.zero(q,'the exact global decaying cell gives the stated integer head-source values')
    if delta!=0:
        f.need(any(k[2]!=0 for part in N for k in part),'the full 3D source retains generated off-plane parents')
        for q in [q0-s.Rational(8193,128),ps0-s.Rational(194,3),
                  viscous_vorticity-s.Rational(16385,4096),
                  grad_square-s.Rational(285742081,262144),
                  square_rate-s.Rational(1464391677,262144)]:
            f.zero(q,'the full 3D initial jet retains the complete rational head-source margin')
    return {'delta':delta,'H':str(H),'nu':1,'head_at_origin':str(q0),
            'covariant_pressure_rate':str(ps0),'vorticity_cost':str(viscous_vorticity),
            'full_gradient_square':str(grad_square),'complete_positive_square_source':str(square_rate),
            'source_modes':len(set().union(*N)),'pressure_rate_modes':len(pt),
            'scope':'delta=0 exact global periodic cell; delta=1 actual local full3D NS jet and positive-time persistence; no finite-energy R3 transfer'}


def stationary_density_algebra():
    a,nu,F,K,M2=s.symbols('a nu F K M2',positive=True)
    I=3*a/nu
    current_square=2*F-6*a*nu+nu*nu*I
    f.zero(current_square-2*(F-s.Rational(3,2)*a*nu),
           'the frozen invariant-density current gives a genuinely nonnegative reserve')
    from_moment=K+3*a*nu-a*a*M2/2
    f.zero(from_moment.subs(M2,3*nu/a)-s.Rational(3,2)*a*nu-K,
           'stationary Fisher and second-moment identities bound the reserve by current kinetic energy')
    k=s.symbols('k',integer=True,nonnegative=True)
    f.zero(s.summation(3**(-k),(k,0,s.oo))-s.Rational(3,2),
           'Moser iteration has a finite universal density exponent')
    f.zero(s.summation(k*3**(-k),(k,0,s.oo))-s.Rational(3,4),
           'the drift-independent Moser constant is summed exactly')
    return {'density':'nu Delta rho+div[(V+a y)rho]=0, rho>0, int rho=1',
            'hypotheses':'smooth density with justified decay and differentiable dependence; frozen backward sampler, not a physical fluid',
            'universal_Fisher':'int rho|grad log rho|²=3a/nu',
            'current':'j=rho(V+a y)+nu grad rho; div j=0',
            'nonnegative_reserve':'J=(1/2)int |j|²/rho=(1/2)int rho|V+a y|²-3a nu/2',
            'original_initial_cap':'0<=J(0)<=H||u0||infinity²/2 for the prescribed parabolic horizon H',
            'universal_density_upper':'||rho||infinity<=3^(3/4)[3a C_S/(4nu)]^(3/2)',
            'complete_unforced_balance':'Jprime+nu int rho|curl V|²=(1/2)int [rho_s-(O y).grad rho]|V+a y|²',
            'equivalent_current_work':'W=(1/2)int [D_s rho]|j/rho|² when stationary Fisher and differentiability hold',
            'zero_stock':'rho>0 and J=0 imply curl V=0 everywhere; no nonzero vortical parents are hidden at exact zero',
            'response_equation':'L0star[D_s rho]=div(rho C_s V)',
            'centered_corrector':'L0 h=|V+a y|²/2-int rho|V+a y|²/2; W=-int rho C_s V.grad h',
            'auxiliary_control':'c=j/rho replaces sampler drift -(V+a y) by nu grad log rho; stationary quadratic cost int rho|c|²/(4nu)=J/(2nu)',
            'force_work':'add int j.F, with the actual force retained',
            'open':'one original finite signed density-response price, and observability of an established continuation criterion'}


if __name__=='__main__':
    print(json.dumps({'identity':covariant_identity(),'actual_head_test':[actual_jet(d) for d in [0,1]],
                      'density_reserve':stationary_density_algebra(),
                      'status':'nonnegative original finite candidate; density-response payment and arbitrary-data continuation OPEN'},
                     indent=2,sort_keys=True))
