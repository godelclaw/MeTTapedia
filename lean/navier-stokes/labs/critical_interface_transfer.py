"""Transfer the actual parent price to the complete critical NS flux.

Reuse the lane's critical_pair_coupling increment law and helicity_renewal
balance, based on classical point splitting (Duchon--Robert,
doi:10.1088/0951-7715/13/1/312) and the helical framework discussed by
Biferale--Titi, arXiv:1303.1215. Their projected equation is not substituted
for actual NS here. Both helicity sectors and every source output remain.

For K_eps(h)=(|h|^2+eps^2)^(-2), F_eps=(1/2)int K_eps|delta u|^2 and its
complete nonlinear source B_eps, the exact three-position telescope gives
 |B_eps(u)-B_eps(w)|<=12||grad v||infty,F F_eps(u), u=v+w,
provided F_eps(w)<=F_eps(u). The constant is independent of eps. No extra
parent derivative or autonomous evolution of w is needed.

As eps->0, F_eps/pi^2 tends to M=||Lambda^(1/2)u||2^2 and B_eps/pi^2 to
4J(u), J(u)=<Lambda u_minus,u cross Lambda u_plus>. Thus
 |J(u)-J(w)|<=3||grad v||infty,F M.
An original all-prefix parent price Gamma gives the nonnegative critical
reserve6(Gamma-spent). For a fixed periodic shared line, reserve7(Gamma-spent)
also pays the gross channel energy work/E0 from joint_interface_work.
The exact weighted balance retains both slacks, full physical diffusion
and the UNPAID current cross-sector flux J(w). No all-data bound follows.

One-sign helicity cancels J at the critical limit. It need not cancel the
finite-eps source. A genuine helical field below tests this order-of-limit
requirement against full canonical NS. Initial one-sign purity is not
preserved by full NS; the accepted coherent-child counterexample is reused.

Analytic actual-prefix mixed payment with exact finite checks, not new
Lean certification or arbitrary-data global regularity on T3 or R3.
"""
import json
from math import isqrt
from fractions import Fraction as Q

import sympy as s
import pressure_history_source as f
import closed_parent_forecast as c
import shared_plane_history as h
import selected_parent_payment as sp
import joint_interface_work as ji
import helicity_renewal as hr
import critical_pair_coupling as cp


def require(ok,label):
    if not ok:
        raise ArithmeticError(label)


def zero(value,label):
    require(s.simplify(s.expand(value))==0,(label,value))


def length(k):
    r=isqrt(sum(j*j for j in k))
    require(r>0 and r*r==sum(j*j for j in k),'this exact finite fixture uses nonzero integer mode lengths')
    return r


def lam(u):
    return [{k:length(k)*z for k,z in row.items()} for row in u]


def helicity(u,sign):
    out=[{},{},{}]
    for k in hr.modes(u):
        a=hr.modal_projection(u,k,sign)
        for i in range(3):
            if a[i]:
                out[i][k]=a[i]
    return out


def J(u):
    a,b=helicity(u,1),helicity(u,-1)
    return h.heat.rational(h.pm.mean(f.dot(lam(b),hr.cross(u,lam(a)))))


def pair(u,v,age):
    # The common pi^2/eps factor cancels from all finite-eps inequalities.
    return sum(((1-age**length(k))*h.heat.rational(hr.coefficient_inner(hr.coefficient(u,k),hr.coefficient(v,k)))
                for k in hr.modes(u)),Q(0))


def source(u,age):
    return 2*pair(u,c.nonlinear(u)[0],age)


def datum():
    return h.waves([((3,0,0),(0,1,0),False),((0,4,0),(0,0,1),True),
        ((3,4,0),(0,0,-1),True),((0,0,5),(1,0,0),True)])


def full_physical_balance():
    u=datum();N,P=c.nonlinear(u)
    a,b=helicity(u,1),helicity(u,-1)
    for x,y in zip(ji.addv(a,b),u):
        f.equal(x,y,'both CURRENT helicity sectors reconstruct the full actual field')
    for sign,v in [(1,a),(-1,b)]:
        for x,y in zip(f.curl(v),ji.scalev(sign,lam(v))):
            f.equal(x,y,'exact physical curl eigenrelation, not a decimated equation')
    zero(hr.sobolev_pair(a,b),'critical orthogonality')
    M=hr.sobolev_pair(u,u);L=hr.sobolev_pair(u,u,3)
    require(M==s.Rational(17,2) and L==s.Rational(341,2) and J(u)==Q(1,2),'genuine3D critical resources and flux')
    require(s.Matrix(hr.modes(u)).rank()==3,'initial frequencies span three dimensions')
    for nu in [Q(1),Q(1,1024)]:
        du=ji.addv(N,ji.scalev(nu,[f.lap(z) for z in u]))
        zero(2*hr.sobolev_pair(u,du)+2*s.Rational(nu)*L-4*J(u),'complete actual critical NS balance')
        for v in [a,b]:
            zero(2*hr.sobolev_pair(v,du)+2*s.Rational(nu)*hr.sobolev_pair(v,v,3)-2*J(u),
                 'each actual sector keeps the SAME shared signed flux')
        if nu==Q(1,1024):
            require(2*hr.sobolev_pair(u,du)==s.Rational(1707,1024)>0,
                    'strict critical growth on an ACTUAL positive-viscosity full3D prefix')
    zero(h.heat.rational(h.pm.mean(f.dot(lam(u),f.grad(P)))),'full canonical pressure cancels in the solenoidal critical pairing')
    return dict(M=str(M),critical_diffusion=str(L),J=str(J(u)),
        actual_rate_at_nu_1_over_1024='1707/1024',source_modes=len(hr.modes(N)),pressure_modes=len(P),
        current_sector_orthogonality=True,all_nonlinear_outputs_retained=True)


def pair_law_and_telescope():
    u=datum();N,P=c.nonlinear(u);nu=Q(2,7)
    du=ji.addv(N,ji.scalev(nu,[f.lap(z) for z in u]))
    v=sp.project_line(u,(1,0,0));w=sp.subtract(u,v)
    difference=lambda a:[f.add(cp.lift(z,0),f.scale(-1,cp.lift(z,1))) for z in a]
    U,V,W,Ut=map(difference,[u,v,w,du])
    K={cp.ORIGIN6:f.QQ_I(1)}
    for k in hr.modes(u):
        value=Q(1,2)**length(k)
        K[k+tuple(-j for j in k)]=f.QQ_I(value)
        K[cp.ORIGIN6]+=value
    grad=[f.diff(K,j) for j in range(3)]
    B=lambda a,b,c:cp.mean6(f.scale(Q(1,2),f.mul(f.dot(grad,a),f.dot(b,c))))
    parts=[B(V,U,U),B(W,V,U),B(W,W,V)]
    zero(B(U,U,U)-B(W,W,W)-sum(parts),'all three increment positions and all seven mixed terms')
    F=cp.mean6(f.scale(Q(1,2),f.mul(K,f.dot(U,U))))
    expected=sum((s.Rational(K[cp.ORIGIN6].x)-s.Rational(Q(1,2)**length(k)))
                 *s.Rational(hr.coefficient_inner(hr.coefficient(u,k),hr.coefficient(u,k))) for k in hr.modes(u))
    zero(F-expected,'independent Fourier and six-dimensional observer normalization')
    D=s.Integer(0)
    for z in u:
        for j in range(3):
            dz=difference([f.diff(z,j)])[0]
            D+=cp.mean6(f.mul(K,f.mul(dz,dz)))
    rate=cp.mean6(f.mul(K,f.dot(U,Ut)))
    zero(rate+s.Rational(nu)*D-B(U,U,U),'literal full NS pair law with full synchronous diffusion')
    pressure=difference(f.grad(P))
    zero(cp.mean6(f.mul(K,f.dot(U,pressure))),'the whole pressure difference cancels without dropping modes')
    half=[f.scale(Q(1,2),z) for z in U]
    soft_parts=[B(half,U,U),B(half,half,U),B(half,half,half)]
    require(all(z!=0 for z in soft_parts),'the nonlocal physical check tests all three NONZERO mixed positions')
    zero(B(U,U,U)-B(half,half,half)-sum(soft_parts),'soft observation retains all seven mixed terms')
    return dict(observer=str(F),source=str(B(U,U,U)),mixed_terms=list(map(str,parts)),
        all_nonzero_soft_mixed_terms=list(map(str,soft_parts)),
        pressure_difference_work='0',full_actual_pair_law=True,all_diffusion_corrections_retained=True)


def mixed_sources():
    u=datum();p=(1,0,0);modes=hr.modes(u)
    soft={k:Q(1,2) if k[1:]==(0,0) else Q(1,3) for k in modes}
    splits=[('empty observer',[{},{},{}]),('full observer',u),
            ('entire actual line',sp.project_line(u,p)),('soft contractive observer',sp.multiplier(u,soft)),
            ('current negative helicity sector',helicity(u,-1))]
    rows=[]
    for label,v in splits:
        w=sp.subtract(u,v);q=ji.grad_upper(v)
        critical=4*(J(u)-J(w));M=hr.sobolev_pair(u,u)
        require(abs(critical)<=12*q*M,'complete critical mixed bound with every receiver retained')
        checks=[]
        for age in [Q(1,2),Q(3,4)]:
            Fu,Fw=pair(u,u,age),pair(w,w,age)
            require(0<=Fw<=Fu,'positive observer contractivity before the critical limit')
            Bu,Bw=source(u,age),source(w,age)
            require(abs(Bu-Bw)<=12*q*Fu,'uniform-in-eps complete mixed critical source')
            checks.append(dict(age=str(age),full_observer=str(Fu),remainder_observer=str(Fw),mixed_source=str(Bu-Bw)))
        rows.append(dict(parent=label,full_critical_norm=str(M),parent_gradient_majorant=str(q),
            mixed_critical_source=str(critical),critical_remainder_flux=str(J(w)),finite_epsilon=checks))
    # These operations commute on the same retained physical coefficients.
    for sign in [1,-1]:
        left=helicity(sp.project_line(u,p),sign)
        right=sp.project_line(helicity(u,sign),p)
        for x,y in zip(left,right):
            f.equal(x,y,'scalar spatial observation and current helicity projection commute')
    return rows


def homochiral_field():
    u=[{},{},{}]
    for k,a,phase in [((3,0,0),(0,1,f.II),1),((0,4,0),(1,0,-f.II),1),
                      ((3,4,0),(-4,3,5*f.II),f.II)]:
        for j in range(3):
            z=f.QQ_I.convert(phase*a[j])/2
            u[j][k]=z;u[j][tuple(-q for q in k)]=hr.conjugate(z)
    return [f.clean(z) for z in u]


def order_of_limits():
    u=homochiral_field()
    for x,y in zip(helicity(u,1),u):
        f.equal(x,y,'actual one-sign initial field')
    require(not any(helicity(u,-1)) and J(u)==0,'the CRITICAL one-sign self-flux vanishes exactly')
    age=s.symbols('age',positive=True)
    formal=s.simplify(sum(2*(1-age**length(k))*s.Rational(hr.coefficient_inner(
        hr.coefficient(u,k),hr.coefficient(c.nonlinear(u)[0],k))) for k in hr.modes(u)))
    zero(formal+6*age**3*(1-age)**2,'finite-epsilon source is nonzero despite exact one-sign helicity')
    eps=s.symbols('eps',positive=True)
    zero(s.limit(formal.subs(age,s.exp(-eps))/eps,eps,0,dir='+'),'the full regularized source cancels ONLY at the critical limit')
    require(source(u,Q(1,2))==Q(-3,16) and source(ji.scalev(-1,u),Q(1,2))==Q(3,16),
            'both finite-epsilon signs occur for the same positive helicity sector')
    known=hr.shared_child()
    require(known['rows'][-1]['positive_energy']=='0' and known['rows'][-1]['negative_energy']=='45000',
            'the accepted actual opposite-helicity creation counterexample remains in force')
    return dict(critical_same_sign_flux='0',regularized_source_without_pi2_over_eps='-6 age^3(1-age)^2',
        two_phases_at_age_half=['-3/16','3/16'],critical_limit_valid=True,finite_epsilon_cancellation=False,
        known_coherent_child=known,current_wrong_helicity_generation_retained=True)


def constants_and_reserve():
    r,eps=s.symbols('r eps',positive=True)
    K=(r*r+eps*eps)**(-2)
    zero(4*K+r*s.diff(K,r)-4*eps*eps/(r*r+eps*eps)**3,
         'the complete regularized kernel has the uniform radial derivative constant four')
    x,y,q=s.symbols('x y q',nonnegative=True)
    zero(12*q*x*x-4*q*(x*x+x*y+y*y)-4*q*(x-y)*(2*x+y),
         'observer contractivity and Cauchy retain the same constant12')
    A=s.Matrix(s.symbols('a0:3',real=True));B=s.Matrix(s.symbols('b0:3',real=True))
    V=A-B
    kernel=s.Matrix(s.symbols('k0:3',real=True))
    zero(kernel.dot(A)*A.dot(A)-kernel.dot(B)*B.dot(B)-
         (kernel.dot(V)*A.dot(A)+kernel.dot(B)*V.dot(A)+kernel.dot(B)*B.dot(V)),
         'complete cubic telescope before any estimate')
    Rprime,Fu,Bu,Bw,D,beta,nu,q=s.symbols('Rprime Fu Bu Bw D beta nu q',real=True)
    sigma=beta*(12*q*Fu-(Bu-Bw))+beta*(-2*Rprime-12*q)*Fu
    zero(beta*(Bu-nu*D+2*Rprime*Fu)+nu*beta*D-(beta*Bw-sigma),
         'exact weighted regularized receiver retains BOTH physical slacks')
    Gamma,spent=s.symbols('Gamma spent',positive=True)
    reserve=7*(Gamma-spent)
    zero(-s.diff(reserve,spent)*q-(6*q+q),'one joint reserve pays critical growth and normalized channel work')
    gaussian=sp.norm_certificates()
    return dict(uniform_mixed_source='abs(B_eps(u)-B_eps(w))<=12 q F_eps(u), ALL eps>0',
        critical_mixed_source='abs(J(u)-J(w))<=3 q M(u)',
        periodic_joint_reserve='7[Gamma_p-int_0^t q]>=0, E0>0; zero energy trivial',
        critical_only_reserve='6[Gamma-int_0^t q]>=0',
        exact_weighted_balance='(beta M)prime+2nu beta L=4beta J(w)-sigma, beta=exp(2(R-R0))',
        full_slack='sigma=beta[12qM-4(J(u)-J(w))]+beta[-2Rprime-12q]M>=0',
        remaining='one finite original K bounds int[4beta J(w)-(2-delta)nu beta L-sigma] on EVERY actual prefix',
        one_sector_consumer='if an ORIGINAL all-prefix int||grad u_minus||infty price exists, J(u_plus)=0 closes the critical balance; that price is OPEN',
        whole_space_observer=gaussian['whole_space_observer'],
        infinite_symbol_norm_of_full_helicity_projector_is_paid=False,
        derivative_of_filtered_field_not_used=True,all_data_payment_proved=False,new_Lean_certificate=False)


def doubling():
    u=datum();age=Q(1,2)
    double=lambda a,factor:[{tuple(2*j for j in k):factor*z for k,z in row.items()} for row in a]
    u2=double(u,2)
    for x,y in zip(c.nonlinear(u2)[0],double(c.nonlinear(u)[0],8)):
        f.equal(x,y,'full physical NS doubling')
    zero(pair(u2,u2,age)-4*pair(u,u,age*age),'finite-epsilon stock requires rescaling its observation length')
    zero(source(u2,age)-16*source(u,age*age),'finite-epsilon source keeps physical NS scaling')
    zero(hr.sobolev_pair(u2,u2)-8*hr.sobolev_pair(u,u),'critical stock scales at power three on the torus cover')
    zero(J(u2)-32*J(u),'critical flux scales at power five on the torus cover')
    return dict(full_NS_retained=True,F_eps_factor='8 F_(2eps)',B_eps_factor='32 B_(2eps)',
        whole_unknown_remainder_retained=True,strict_reduction=False)


def main():
    print(json.dumps(dict(actual_critical_balance=full_physical_balance(),full_pair_balance=pair_law_and_telescope(),
        complete_mixed_sources=mixed_sources(),order_of_limits=order_of_limits(),
        actual_history_consumer=constants_and_reserve(),doubling=doubling(),
        scope='analytic critical mixed-history payment and exact finite checks; complete arbitrary-data R3/T3 history remains OPEN'),
        indent=2,sort_keys=True))


if __name__=='__main__':
    main()
