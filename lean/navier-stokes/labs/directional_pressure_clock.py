"""Original-geometry pressure response and its unpriced nonlinear renewal.

Finite tensor/Fourier/Gaussian coefficients and a rational sign enclosure
are exact. The heat-operator estimates, actual NS payment and compact
multi-scale construction are analytic in README.md,not new Lean proofs.
"""
from fractions import Fraction as Q
import json
import sympy as s

from current_spectrum_renewal import lap, nonlinear, require, zero
from directional_parent_energy import seeds
from solenoidal_geometric_cost import add, scale, f, harmonic, pm, eqv


def mean(p):return s.Rational(pm.mean(p))
def l1(p):return sum(abs(s.re(f.QQ_I.to_sympy(c)))+abs(s.im(f.QQ_I.to_sympy(c))) for c in p.values())


def response(C):
    pieces=[]
    for i in range(3):
        for j in range(3):
            pieces.append({k:c*Q(k[i]*k[j],sum(z*z for z in k))
                           for k,c in C[i][j].items() if any(k)})
    return f.add(*pieces)


def tensor_law():
    t=s.symbols('t',real=True);delta=s.symbols('delta',positive=True)
    B,A=s.Matrix(3,3,s.symbols('B0:9',real=True)),s.Matrix(3,3,s.symbols('A0:9',real=True))
    w,v=s.Matrix(s.symbols('w0:3',real=True)),s.Matrix(s.symbols('v0:3',real=True))
    D=w.dot(w)+delta;sig=B*w
    Phi=lambda M,z:M*z*z.T/(z.dot(z)+delta)
    linear=((A*w+B*v)*w.T+sig*v.T)/D-2*w.dot(v)*sig*w.T/D**2
    hessian=(2*A*v*w.T+2*(A*w+B*v)*v.T)/D
    hessian-=4*w.dot(v)*((A*w+B*v)*w.T+sig*v.T)/D**2
    hessian-=2*v.dot(v)*sig*w.T/D**2
    hessian+=8*w.dot(v)**2*sig*w.T/D**3
    shifted=Phi(B+t*A,w+t*v)
    for z in shifted.diff(t).subs(t,0)-linear:zero(z,'full directional tensor differential')
    for z in shifted.diff(t,2).subs(t,0)-hessian:zero(z,'all mixed diffusion Hessian terms')
    H=s.Matrix(3,3,s.symbols('H0:9',real=True))
    material=linear.subs(dict(zip(list(A)+list(v),list(-B*B-H)+list(B*w))),simultaneous=True)
    expected=(sig*sig.T-H*w*w.T)/D-2*w.dot(B*w)*sig*w.T/D**2
    for z in material-expected:zero(z,'the coupled gradient-square cancellation leaves its pressure return')
    for z in Phi(-B,-w)+Phi(B,w):zero(z,'a shared phase reversal changes the response sign')
    lam=s.symbols('lambda',positive=True)
    for z in Phi(lam**2*B,lam**2*w).subs(delta,lam**4*delta)-lam**2*Phi(B,w):
        zero(z,'actual critical NS scaling retains the joint tensor')
    k,z=s.Matrix(s.symbols('k0:3',real=True)),s.Matrix(s.symbols('z0:3',real=True))
    P=s.Matrix(3,3,s.symbols('P0:9',real=True))
    zero((k.T*(z*k.T)*P*k)[0]-k.dot(z)*(k.T*P*k)[0],
         'constant projector cancellation uses the actual divergence constraint')
    return dict(
        tensor='C_delta[u]=(B omega) tensor omega/(|omega|^2+delta)=B(n tensor n)',
        response='T_delta[u]=-sum_ij partial_i partial_j(-Delta)^-1 C_ij;P=int q T_delta[u],q=tr(B^2)=-Delta p',
        geometry='a constant directional tensor cancels by div u=0;Q=n tensor n need not be idempotent;the full signed fluid is retained for evolution',
        actual_material_source='(D_t-nu Delta)C=b tensor b-2aC-(Hess(p)n)tensor n-nu sum_j D2C[(partial_jB,partial_jomega)]^2',
        heat_source='(partial_t-nu Delta)C[h]=-nu sum_j D2C[(partial_jBh,partial_jomegah)]^2',
        generated_eulerian_source='(partial_t-nu Delta)D=T[-u.grad C[u]+DC_u[-B^2-Hess(p),Bomega]-nu sum_j D2C_u+nu sum_j D2C_h],D=T_delta[u]-T_delta[h]',
        compatibility='h=H_(nu t)u0 with the ORIGINAL clock;all original heat fields overlap jointly inside C[h];no independent-parent product or restart',
        forcing='an altered momentum equation adds T[DC_u[grad(f),curl(f)]];the Qian bank also retains its kinetic and curl force work',
        trust='finite differentials exact;physical and operator evolution analytic;D(0)=0 does not pay its later work')


def gaussian_clock():
    r,t=s.symbols('r t',positive=True)
    G=(4*s.pi*t)**s.Rational(-3,2)*s.exp(-r*r/(4*t))
    grad=s.integrate(4*s.pi*r*r*(r/(2*t))*G,(r,0,s.oo))
    zero(grad-2/s.sqrt(s.pi*t),'whole-space heat gradient L1 constant')
    hs=r**4/(16*t**4)-r*r/(4*t**3)+3/(4*t*t)
    hess=s.integrate(4*s.pi*r*r*G*G*hs,(r,0,s.oo))
    zero(hess-s.Rational(15,16)/t**2*(8*s.pi*t)**s.Rational(-3,2),
         'whole-space Frobenius Hessian L2 norm squared')
    require(s.pi>3 and s.sqrt(3)<2 and s.E>2,'safe kernel constants')
    require(s.sqrt(54)<8 and s.Rational(44,3)<16,'periodic tail and split constants')
    x=s.symbols('x',positive=True)
    zero(s.diff(x*x*s.exp(1-x),x)-x*(2-x)*s.exp(1-x),
         'the large heat-time lattice envelope peaks at two')
    for power in 3,5:
        N=s.symbols('N',integer=True,positive=True);j=s.symbols('j',integer=True,nonnegative=True)
        rho=s.Rational(1,4)
        zero(s.summation(rho**(power*j),(j,0,N-1))-(1-rho**(power*N))/(1-rho**power),
             'finite geometric source resources have a uniform bound')
    return dict(
        inputs='M=||grad u0||_F,infty,L=||grad^2u0||_F,infty,Z0=||grad u0||_2^2,delta>0',
        reference='h=H_(nu t)u0;||Bh||_infty<=M,||Bh||_2<=sqrt(Z0),||grad Bh||_infty<=min(L,M/sqrt(nu t))',
        tensor_derivative='|DC_delta[B,omega][A,curl A]|_F<=(1+2sqrt(2)M/sqrt(delta))|A|_F when |B|_F<=M',
        domains='R3 Lebesgue volume or normalized 2pi T3;periodic Hessian kills the zero mode',
        operator_split='near <=4 L_C sqrt(a);middle <=3 M log(b/a);far <=(32/3)sqrt(Z0)b^(-3/4)',
        clock='Gamma(t)=16M[1+log_+(ell c_delta min(L,M/sqrt(nu t))/M)],ell=(sqrt(Z0)/M)^(2/3),c_delta=1+2sqrt(2)M/sqrt(delta)',
        endpoint='at t=0 use min=L;M=0 gives zero response separately;Gamma is finite original-data and nonincreasing',
        estimate='||T_delta[h(t)]||_infty<=Gamma(t)',
        scope='Gaussian and scalar coefficients exact;infinite heat sums,operator bounds and logarithmic clock theorem analytic,not Lean-certified')


def bank_and_consumer():
    G,R,mu,g=s.symbols('Gamma R mu g',nonnegative=True)
    rate=-s.sqrt(6)*(g*R+G*mu)
    zero(rate+s.sqrt(6)*G*mu+s.sqrt(6)*g*R,'one original declining clock times the existing bank')
    return dict(
        reused_bank='R_Q=int(sqrt(|omega|^2+delta)-sqrt(delta))+E/(2sqrt(2)nu);R_Q_prime=-int mu',
        reused_source='|q|<=sqrt(6)J_Q<=sqrt(6)mu,mu=nu A_delta+J_Q>=0;Qian and the existing pressure-source coercivity',
        paid_work='P_heat=int q_actual T_delta[H_(nu t)u0];B_heat=sqrt(6)Gamma(t)R_Q(t)>=0;B_heat_prime<=-|P_heat|',
        original_allowance='B_heat(0)<=sqrt(6)Gamma(0)[Z0/(2sqrt(delta))+E0/(2sqrt(2)nu)]<infinity',
        nonlinear_source_payment='int_0^S ||b tensor b||_F,L1=int_0^S J<=E0/(2nu),from the standard kinetic-energy bank',
        delayed_response='D_b_old(t)=int_0^max(t-tau,0) H_(nu(t-s))T[b(s)tensor b(s)]ds;||D_b_old||_infty<=C_tau=K_D(nu tau)E0/(2nu)',
        delayed_kernel='K_R3(s)=(4pi s)^(-3/2),K_T3(s)=(1+sqrt(pi/s))^3;fixed tau>0 from original data/horizon',
        delayed_boundary='(partial_t-nu Delta)D_b_old=1_(t>tau)H_(nu tau)T[b(t-tau)tensor b(t-tau)];recent part keeps the opposite boundary term',
        combined_stock='Jstar=J/2+sqrt(6)(Gamma+C_tau)R_Q;its energy inequality leaves only generated pressure beyond D_b_old and the complete viscous/stretching bill',
        consumer='the previous original-data L6 directional-strain criterion remains the named continuation consumer;generated pressure and the viscous bill remain OPEN',
        forcing='B_heat_prime gains sqrt(6)Gamma times [int omega.curl(f)/sqrt(|omega|^2+delta)+int u.f/(sqrt(2)nu)]',
        source_scope='q and R_Q belong to the FULL actual interacting fluid;only the response component is the original joint heat reference',
        status='original heat-geometry pressure and the delayed b-source contribution paid on arbitrary prefixes;not the arbitrary-data regularity theorem')


def compact_multiscale_coefficient():
    U,V,W=seeds()
    V[1]=f.scale(-1,f.mul(harmonic((1,0,0),'cos'),harmonic((0,0,1),'cos')))
    u=add(U,scale(Q(1,2),V),scale(Q(1,4),W));w=f.curl(u);sig=f.matvec(f.jac(u),w)
    M=s.Matrix([[mean(f.mul(sig[i],w[j])) for j in range(3)] for i in range(3)])
    for z in M-s.diag(0,0,s.Rational(1,16)):zero(z,'anisotropic cubic moment of the actual seed')
    x,y,z,L,weight=s.symbols('x y z L weight',real=True,positive=True)
    newton=1/(4*s.pi*s.sqrt(x*x+y*y+z*z))
    exterior=-weight*s.diff(newton,z,2)
    zero(exterior.subs({x:0,y:0,z:L})+weight/(2*s.pi*L**3),
         'far pressure-response moment has a strict sign')
    return dict(
        periodic_seed='U+(1/2)V+(1/4)W with V_y=-cos x cos z',
        cubic_moment=[[str(M[i,j]) for j in range(3)] for i in range(3)],
        compact_construction='first curl-cutoff on a large cube,then large finite delta,then far observation,then N disjoint shrinking copies;no limits interchanged',
        actual_data='u_N=sum_(j=0)^(N-1)rho^j V(x/rho^j)+rho^N U_core(x/rho^N),rho=1/4;supports are disjoint',
        same_clock='initial maximum gradient,nu,H,delta fixed;E0,Z0 uniformly bounded;curvature grows geometrically',
        exact_response='T_delta[u_N](0)=N tau+tau_core,tau>0;the core may have q(0)>0;local existence gives actual positive forward intervals',
        refuted_helper='no universal pointwise cap ||T_delta[u]||_infty<=C(||grad u0||_op,infty+1/H) on this norm ball',
        crucial_limit='this is NOT a refutation of the integrated original-clock price or full-datum allowances;data/higher norms vary with N,no single infinite history',
        trust='finite cubic/multipole coefficients exact;compactification,large-delta limit,far expansion and actual NS intervals analytic')


def taylor_green():
    sx,cx=harmonic((1,0,0)),harmonic((1,0,0),'cos')
    sy,cy=harmonic((0,1,0)),harmonic((0,1,0),'cos')
    cz=harmonic((0,0,1),'cos')
    return [f.mul(f.mul(sx,cy),cz),f.scale(-1,f.mul(f.mul(cx,sy),cz)),{}]


def actual_generated_activation():
    u=taylor_green();B=f.jac(u);w=f.curl(u);N=nonlinear(u);A=f.jac(N);v=f.curl(N)
    f.equal(pm.divergence(u),{},'actual initial incompressibility')
    require(N[2],'the third component is generated by the full nonlinearity')
    zero(mean(f.dot(u,u))-s.Rational(1,4),'exact initial normalized energy')
    zero(mean(f.dot(w,w))-s.Rational(3,4),'exact initial normalized enstrophy')
    p=f.tensor_pressure([[f.mul(u[i],u[j]) for j in range(3)] for i in range(3)])
    H=f.hess(p);sig=f.matvec(B,w);dsig=add(f.matvec(A,w),f.matvec(B,v))
    DC3=[[f.add(f.mul(dsig[i],w[j]),f.mul(sig[i],v[j])) for j in range(3)] for i in range(3)]
    q=f.add(*(f.mul(B[i][j],B[j][i]) for i in range(3) for j in range(3)))
    Bt=f.jac(add(lap(u),N))
    qt=f.scale(2,f.add(*(f.mul(B[i][j],Bt[j][i]) for i in range(3) for j in range(3))))
    cubic=f.add(*(f.mul(f.mul(B[i][j],B[j][k]),B[k][i]) for i in range(3) for j in range(3) for k in range(3)))
    gradtrace=f.add(*(f.mul(f.diff(B[i][j],k),f.diff(B[j][i],k)) for k in range(3) for i in range(3) for j in range(3)))
    rhs=f.add(f.scale(-2,cubic),f.scale(-2,f.add(*(f.mul(B[i][j],H[i][j]) for i in range(3) for j in range(3)))),f.scale(-2,gradtrace))
    f.equal(f.add(qt,f.adv(u,q),f.scale(-1,f.lap(q))),rhs,'actual full NS pressure-source evolution at nu=1')
    n1=f.add(*(f.mul(H[i][j],DC3[i][j]) for i in range(3) for j in range(3)))
    n2=f.scale(2,f.mul(f.dot(w,v),f.add(*(f.mul(H[i][j],f.mul(sig[i],w[j])) for i in range(3) for j in range(3)))))
    leading=-mean(n1)
    zero(leading-s.Rational(25,512),'strict full generated-pressure activation coefficient')
    zero(mean(f.mul(q,response(DC3)))-leading,'the signed pressure-response duality retains all modes')
    pieces={
        'new_b_source':[[f.mul(sig[i],sig[j]) for j in range(3)] for i in range(3)],
        'pressure_orientation':[[f.scale(-1,f.mul(f.matvec(H,w)[i],w[j])) for j in range(3)] for i in range(3)],
        'transport':[[f.scale(-1,f.adv(u,f.mul(sig[i],w[j]))) for j in range(3)] for i in range(3)]}
    split={name:-mean(f.add(*(f.mul(H[i][j],C[i][j]) for i in range(3) for j in range(3)))) for name,C in pieces.items()}
    require(split=={'new_b_source':0,'pressure_orientation':s.Rational(33,512),'transport':-s.Rational(1,64)},'complete first pressure-return sources changed')
    zero(sum(split.values())-leading,'favorable transport is retained before estimating the positive return')
    zero(split['pressure_orientation']-mean(f.dot(f.matvec(H,w),f.matvec(H,w))),
         'the pressure-orientation return is the actual pressure-Hessian square')
    delta=2**20;bound=(l1(n1)*l1(f.dot(w,w))+l1(n2))/delta
    require(leading-bound>s.Rational(1,32) and leading+bound<s.Rational(1,16),
            'the explicit finite-delta reciprocal error preserves strict activation')
    return dict(
        data='u0=(sin x cos y cos z,-cos x sin y cos z,0),normalized 2pi T3,any nu>0,delta=2^20 fixed',
        original_response_defect='D(0)=0,partial_t D(0)=T[DC_delta[u0](N(u0))];the initial viscosity terms cancel exactly',
        leading_delta_work_rate='25/512',delta=delta,
        leading_return_sources={name:str(value) for name,value in split.items()},
        delta_times_generated_pressure_rate_enclosure=['1/32','1/16'],
        complete_counts=dict(velocity=[len(z) for z in u],nonlinear=[len(z) for z in N],pressure=len(p),numerators=[len(n1),len(n2)]),
        actual_conclusion='int q_actual D has strictly positive initial rate,so actual unforced local NS gives positive generated-pressure work on a forward interval',
        limitation='finite activation,not a global invoice or unbounded renewal;D must be carried through later segments;all time/space estimates remain analytic')


def pressure_feedback():
    H=s.Matrix(3,3,s.symbols('h0:9',real=True))
    # No symmetry is required for this positive right-multiplication identity.
    n=s.Matrix(s.symbols('n0:3',real=True))
    contraction=sum(H[i,j]*(H*n)[i]*n[j] for i in range(3) for j in range(3))
    zero(contraction-(H*n).dot(H*n),'pressure-return quadratic form is positive')
    k=s.Matrix(s.symbols('k0:3',real=True));kk=k.dot(k)
    multiplier=k*k.T/kk
    zero(sum(z*z for z in multiplier)-1,'Hess(-Delta)^-1 is an L2 isometry on nonzero modes')
    return dict(
        operator='A_n q=-T[(Hess(-Delta)^-1 q)n tensor n]=K^*[(Kq)(n tensor n)],K=Hess(-Delta)^-1',
        exact_quadratic='int q A_n q=int |(Hess p)n|^2>=0',
        norm='0<=A_n<=I on scalar L2 for |n|<=1;mean-zero input on T3',
        physical_meaning='pressure-orientation return is a positive contraction in the CURRENT pressure source;it is not a finite ORIGINAL-data bound on that source',
        full_source='(D_t-nu Delta)q=-2tr(B^3)-2 S:Hess(p)-2nu sum_j tr((partial_jB)^2),q=tr(B^2)',
        memory='P_generated_prime also retains q_prime D,transport and mixed diffusion;no frozen-source or independent-parent return is assumed',
        forcing='if div(f)!=0 then -Delta p=tr(B^2)-div(f);that extra pressure source must be retained alongside the curl/kinetic force work')


def joint_stock():
    T0,nu,E0=s.symbols('T0 nu E0',positive=True)
    b,h,z=[s.Matrix(s.symbols(prefix+'0:3',real=True)) for prefix in ('b','h','z')]
    zero(T0*h.dot(h)/4+b.dot(b)/T0+b.dot(h)
         -(b/s.sqrt(T0)+s.sqrt(T0)*h/2).dot(b/s.sqrt(T0)+s.sqrt(T0)*h/2),
         'the actual pressure work is absorbed by one quarter of its return square')
    zero(T0*h.dot(h)/4+z.dot(z)/T0-z.dot(h)
         -(z/s.sqrt(T0)-s.sqrt(T0)*h/2).dot(z/s.sqrt(T0)-s.sqrt(T0)*h/2),
         'the matched response return keeps its remaining coercive half')
    zero((E0/(2*nu)+2*E0/nu)/T0-5*E0/(2*nu*T0),'both lower-order histories have one original price')
    r,delta=s.symbols('r delta',positive=True)
    radial=r/(r*r+delta)**s.Rational(3,2)
    zero(radial.subs(r,s.sqrt(delta/2))-2/(3*s.sqrt(3)*delta),'uniform second-normalization derivative bound')
    require(4/s.sqrt(3)<3,'safe second derivative of the normalized curl')
    return dict(
        original_time='T0=(M+1/H)^(-1) fixed,0<T0 M<=1 when M>0;H>0 prescribed',
        state='q=tr(B^2),D=T_delta[u]-T_delta[h],W=D-T0 q',
        stock='F=J/2+||W||_2^2/2>=J/2;F(0)<=Z0 since D(0)=0 and ||q0||_2^2<=M^2 Z0',
        paid_response='||T_delta[u]||_2^2<=Z;int_0^S||D||_2^2<=2E0/nu on EVERY actual prefix,using both actual and original heat energy laws',
        exact_D_source='(D_t-nu Delta)D=A_n q+F_D_rest;F_D_rest=[u.grad,T]C-u.grad T(C_h)+T[b tensor b-2aC-nu sum D2C_u+nu sum D2C_h]',
        exact_q_source='(D_t-nu Delta)q=F_q=-2tr(B^3)-2 S:Hess(p)-2nu sum_j tr((partial_jB)^2)',
        pressure_absorption='F_prime+nu(G+||grad W||_2^2)+(T0/2)||Hess(p)n||_2^2<=V+<W,F_D_rest-T0 F_q>+(J+||D||_2^2)/T0',
        lower_order_allowance='int_0^S(J+||D||_2^2)/T0<=5E0/(2nu T0)',
        reference_source_payment='-<W,u.grad T(C_h)> costs nu||grad W||^2/4+Gamma(0)^2 E0 H/nu;the heat diffusion source costs F/H and nu H c2^2 L^2 Z0/4',
        c2='c2=4sqrt(2)/sqrt(delta)+16M/delta;int||nu T sum D2C_h||_2^2<=nu c2^2 L^2 Z0/2',
        unpaid_actual_correlation='R_actual=V+<W,[u.grad,T]C+T[b tensor b-2aC-nu sum D2C_u]-T0 F_q>',
        target='an ORIGINAL every-prefix weighted signed payment of R_actual up to a fraction<1 of nu G+(3nu/4)||grad W||^2+(T0/2)||Hess(p)n||^2 remains OPEN',
        original_known_cost='F0+5E0/(2nu T0)+Gamma(0)^2 E0 H/nu+nu H c2^2 L^2 Z0/4',
        limitation='the pressure term inside F_q and all transport/diffusion correlations remain;this is an explicit candidate with a consumer,not a complete arbitrary-data reserve')


def main():
    report=dict(tensor_law=tensor_law(),heat_clock=gaussian_clock(),physical_bank=bank_and_consumer(),
                compact_multiscale=compact_multiscale_coefficient(),actual_activation=actual_generated_activation(),
                pressure_feedback=pressure_feedback(),
                joint_stock=joint_stock(),
                status='OPEN:arbitrary-data unforced R3/T3 regularity;joint pressure-response stock has an explicit actual signed-correlation target,still UNPROVED;original heat geometry and delayed b-source pressure components paid;no new Lean declarations')
    print(json.dumps(report,indent=2,sort_keys=True))


if __name__=='__main__':main()
