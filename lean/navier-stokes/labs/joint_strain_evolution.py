"""Joint horizontal strain evolution and an actual generated feedback test.

The PDE identity and short-time NS transfer are analytic, not new Lean
certificates. Exact Fourier arithmetic retains canonical pressure and all
nonlinear output modes. A positive intrinsic contribution is not a bound
on the full history, nor a singularity or a failure of a finite reserve.
"""
import json
import sympy as s
import mixed_parent_action as f

Q=s.Rational
ZERO=(0,0,0)
WEIGHTS=(1,2,1)
PAIRS=((0,0),(0,1),(1,1))


def scalar_P(a, leading=False):
    return f.clean({k:(sum(j*j for j in k) if leading else 1-Q(1,2)**sum(j*j for j in k))*v
                    for k,v in a.items()})


def P(v, leading=False):
    return [scalar_P(a,leading) for a in v]


def lap(v):
    return [f.clean({k:-sum(j*j for j in k)*a for k,a in row.items()}) for row in v]


def symgrad(v):
    return [f.scale(Q(1,2),f.add(f.dx(v[i],j),f.dx(v[j],i))) for i,j in PAIRS]


def hc(a):
    symbols=(lambda x,y:-x*y,lambda x,y:Q(1,2)*(x*x-y*y),lambda x,y:x*y)
    return [f.clean({k:g(k[0],k[1])*v/(k[0]**2+k[1]**2) for k,v in a.items()
                     if k[0]**2+k[1]**2}) for g in symbols]


def hd(a):
    return [f.clean({k:Q(k[i]*k[j],k[0]**2+k[1]**2)*v for k,v in a.items()
                     if k[0]**2+k[1]**2}) for i,j in PAIRS]


def subtract(a,b):
    return [f.add(x,f.scale(-1,y)) for x,y in zip(a,b)]


def meridional_map(v,leading=False):
    # Linear joint tensor when the FULL generated normal clip is inactive.
    return f.vscale(-1,hd(f.dx(P(v,leading)[2],2)))


def direct_map(v,leading=False):
    return subtract(symgrad(P(v,leading)),hc(scalar_P(f.curl(v)[2],leading)))


def dot(a,b):
    return f.add(*(f.scale(w,f.times(x,y)) for x,y,w in zip(a,b,WEIGHTS)))


def mean_pair(a,b):
    return s.factor(sum(x*b.get(tuple(-j for j in k),0) for k,x in a.items()))


def tensor_energy(a):
    return s.factor(dot(a,a).get(ZERO,0))


def tensor_equal(a,b,label):
    for x,y in zip(a,b):
        f.need(not f.add(x,f.scale(-1,y)),label)


def cyclic():
    return f.vadd(f.harmonic((0,1,0),(1,0,0),True),
                  f.harmonic((0,0,1),(0,1,0),True),
                  f.harmonic((1,0,0),(0,0,1),True))


def evolution_fixture():
    U=cyclic();NU,_=f.source(U)
    u=f.vadd(U,f.vscale(Q(1,3),NU));h=f.vscale(Q(9,10),U)
    b=subtract(u,h);bh=P(b);eta=f.curl(b);xi=f.curl(h)
    nu=Q(1,7);Nu,p=f.source(u)
    bt=f.vadd(Nu,f.vscale(nu,lap(b)));et=f.curl(bt)
    z=eta[2];L=s.Integer(4)
    nc=f.add(z,f.scale(-1/(3*L*L),f.times(f.times(z,z),z)))
    nc1=f.add({ZERO:s.Integer(1)},f.scale(-1/(L*L),f.times(z,z)))
    nc2=f.scale(-2/(L*L),z)
    nc_t=f.times(nc1,et[2]);qc=f.add(z,f.scale(-1,nc))
    K=subtract(symgrad(bh),hc(scalar_P(nc)))
    K_hodge=subtract(hc(scalar_P(qc)),hd(f.dx(bh[2],2)))
    tensor_equal(K,K_hodge,'the smooth-clip joint observation reconstructs on the SAME field')
    F=subtract(f.adv(u,bh),P(f.adv(u,u)))
    velocity_lhs=f.vadd(P(bt),f.adv(u,bh),f.vscale(-nu,lap(bh)))
    velocity_rhs=f.vadd(f.vscale(-1,P([f.dx(p,j) for j in range(3)])),F)
    f.exact(velocity_lhs,velocity_rhs,'the actual high velocity retains full pressure and source')
    R3=f.add(*(f.times(eta[j],f.dx(u[2],j)) for j in range(3)),
             *(f.times(xi[j],f.dx(u[2],j)) for j in range(3)),
             *(f.scale(-1,f.times(u[j],f.dx(xi[2],j))) for j in range(3)))
    normal_lhs=f.add(et[2],f.adv(u,[z])[0],f.scale(-nu,lap([z])[0]))
    f.need(not f.add(normal_lhs,f.scale(-1,R3)),'the normal source comes from the actual full fluid')
    nforcing=f.add(f.times(nc1,R3),f.scale(-nu,f.times(nc2,
        f.add(*(f.times(f.dx(z,j),f.dx(z,j)) for j in range(3))))))
    chain_lhs=f.add(nc_t,f.adv(u,[nc])[0],f.scale(-nu,lap([nc])[0]))
    f.need(not f.add(chain_lhs,f.scale(-1,nforcing)),'the nonlinear clip diffusion term is retained')
    comm=subtract(f.adv(u,hc(scalar_P(nc))),hc(scalar_P(f.adv(u,[nc])[0])))
    pressure=[f.scale(-1,scalar_P(f.dx(f.dx(p,j),i))) for i,j in PAIRS]
    source=symgrad(F)
    def C(i,a):
        return f.add(*(f.times(f.dx(u[j],a),f.dx(bh[i],j)) for j in range(3)))
    deform=[f.scale(-Q(1,2),f.add(C(i,a),C(a,i))) for i,a in PAIRS]
    clip=f.vscale(-1,hc(scalar_P(nforcing)))
    comm=f.vscale(-1,comm)
    rhs=f.vadd(pressure,source,deform,clip,comm)
    Kt=subtract(symgrad(P(bt)),hc(scalar_P(nc_t)))
    lhs=f.vadd(Kt,f.adv(u,K),f.vscale(-nu,lap(K)))
    tensor_equal(lhs,rhs,'the full material joint-strain equation closes coefficient by coefficient')
    terms={name:str(tensor_energy(v)) for name,v in
           [('pressure',pressure),('source',source),('deformation',deform),('clip',clip),('commutator',comm)]}
    f.need(all(s.Rational(v)>0 for v in terms.values()),'every evolution channel is nonzero in this test')
    return {'all_terms_nonzero':True,'coefficient_identity':True,
        'term_L2_means_squared':terms,
        'equation':'L_u K=-P Hess_h p+sym grad_h F-sym C-Hcurl_s P[nprime R3-nu nsecond |grad eta3|^2]-[u.grad,Hcurl_s P]n',
        'clip_test':'polynomial C2 chain-rule fixture only; not a globally bounded clip or an actual evolved snapshot',
        'actual_smooth_clip':'use any compatible C2 n_c, q_c=eta3-n_c and the SAME K_c; a hard-clip limit needs its own justification'}


def abc_cancellation():
    U=f.vadd(cyclic(),f.harmonic((0,0,1),(1,0,0)),
             f.harmonic((1,0,0),(0,1,0)),f.harmonic((0,1,0),(0,0,1)))
    # This choice has curl U=-U; its actual unforced evolution is its heat decay.
    f.exact(f.curl(U),f.vscale(-1,U),'the original ABC field is Beltrami')
    N,p=f.source(U)
    f.need(not any(N),'the actual nonlinear velocity source is zero')
    high=lambda scalar:{k:(1-s.Rational(1,2)**sum(j*j for j in k))*v for k,v in scalar.items()}
    pressure=[f.scale(-1,high(f.dx(f.dx(p,j),i))) for i,j in [(0,0),(0,1),(1,1)]]
    F=[f.scale(-1,high(row)) for row in f.adv(U,U)]
    source=symgrad(F)
    tensor_equal(pressure,f.vscale(-1,source),'nonzero actual pressure cancels the source before pricing')
    price=tensor_energy(pressure)
    f.need(price>0,'the exact ABC cancellation has nonzero pressure')
    return {'pressure_squared_L2_mean':str(price),'joint_pressure_source':0,
        'actual_flow':'u(t)=exp(-nu t)U, curl U=-U; generated b=0',
        'scope':'actual unforced periodic calibration; separate absolute pressure/source prices overcount'}


def normal_clip_account():
    x,L=s.symbols('x L',positive=True)
    f.zero(x*x/(4*L)-(x-L)-(x-2*L)**2/(4*L),
           'normal excess is integrable from L2 without a whole-space L1 assumption')
    E,nu,loss,excess,heat_remaining,c,mu=s.symbols(
        'E nu Z Lq Bheat c mu',positive=True)
    bank=E/(2*nu)+excess+heat_remaining
    derivative=s.diff(bank,E)*(-2*nu*loss)+s.diff(bank,excess)*(loss+c-nu*mu)-s.diff(bank,heat_remaining)*c
    f.zero(derivative+nu*mu,'one original kinetic and heat account pays the complete normal crossing measure')
    z=s.symbols('z',real=True)
    # Equivalent distribution formulas avoid assigning a value at the threshold.
    nprime=1-s.Heaviside(z-L)-s.Heaviside(-z-L)
    f.zero(s.diff(nprime,z)-(s.DiracDelta(z+L)-s.DiracDelta(z-L)),
           'the signed clip source retains both threshold orientations')
    a=s.symbols('a',nonnegative=True)
    remainder=a-1+s.exp(-a)
    y=s.symbols('y',nonnegative=True)
    f.zero(s.integrate((a-y)*s.exp(-y),(y,0,a))-remainder,
           'the low-sigma gain has a positive integral remainder and is not uniform at large sigma|k|^2')
    return {'normal_source':'R3=omega.grad u3-u.grad xi3; ||R3||1<=Z_u+sqrt(E0)||grad xi3||2',
        'excess':'Lq=integral (|eta3|-L)_+, L>0 fixed originally; Lq(0)=0',
        'measure':'mu_plus+mu_minus, mu_plus=delta(eta3-L)|grad eta3|^2, mu_minus=delta(eta3+L)|grad eta3|^2',
        'original_account':'E(t)/(2nu)+Lq(t)+sqrt(E0) integral_t^H ||grad exp(nu s Delta)omega0_3||2 ds >=0',
        'all_prefix_payment':'Lq(S)+nu integral_0^S(mu_plus+mu_minus)<=Cnormal',
        'original_cap':'Cnormal=E0/(2nu)+sqrt(E0 H/(2nu))||omega0_3||2',
        'signed_clip_source':'L_u n=1_(|eta3|<L) R3+nu(mu_plus-mu_minus); its spacetime total variation is <=2Cnormal',
        'consumer':'the hard-clip source in the joint K equation; Hcurl_s P still requires its actual dual test',
        'limit':'energy-level measure payment only; no L4 or critical-power conversion is asserted',
        'reuse':'the existing above-threshold Kato/Tanaka account, adapted to generated normal curl with its original heat debit'}


def fine_feedback(small_sigma):
    U=cyclic();NU,_=f.source(U)
    u0=f.vadd(U,f.vscale(s.Rational(1,4),NU))
    V,p0=f.source(u0);zeta=f.curl(V)
    f.physical(u0);f.physical(V)
    high=lambda v:P(v,small_sigma)
    T=lambda v:direct_map(v,small_sigma)
    B=high(V);NB,pB=f.source(B)
    A=T(V)
    tensor_equal(A,meridional_map(V,small_sigma),
                 'the joint tensor retains the SAME high velocity and normal clipping')
    scalarP=lambda row:high([row])[0]
    pressure=[f.scale(-1,scalarP(f.dx(f.dx(pB,j),i))) for i,j in [(0,0),(0,1),(1,1)]]
    local=T(f.vscale(-1,f.adv(B,B)))
    total=T(NB)
    tensor_equal(total,f.vadd(pressure,local),'the fine self-pressure is assigned through the direct tensor map')
    AA=dot(A,A)
    S=mean_pair(AA,dot(A,total))
    Sp=mean_pair(AA,dot(A,pressure));Sl=mean_pair(AA,dot(A,local))
    f.zero(S-Sp-Sl,'all signed pressure and deformation contributions reconstruct')
    transport=mean_pair(AA,dot(A,f.adv(B,A)))
    f.zero(transport,'intrinsic solenoidal transport cancels only after the complete pairing')
    J=mean_pair(AA,AA);D=s.Integer(0)
    for j in range(3):
        Aj=[f.dx(a,j) for a in A]
        D+=mean_pair(AA,dot(Aj,Aj))+2*mean_pair(dot(A,Aj),dot(A,Aj))
    Z=f.energy(zeta);W=f.energy(zeta,1)
    ST=f.add(*(f.times(x,y) for x,y in zip(zeta,f.curl(NB)))).get(ZERO,0)
    energy_work=f.add(*(f.times(x,y) for x,y in zip(B,NB))).get(ZERO,0)
    f.zero(energy_work,'the complete fine self source retains kinetic energy cancellation')
    if small_sigma:
        f.zero(ST-energy_work,'the leading enstrophy transfer is the same energy cancellation, not a geometric payment')
    normalized=s.factor((4*S*Z-2*J*ST)/(Z*Z))
    diffusion_normalized=s.factor((-4*D*Z+2*J*W)/(Z*Z))
    f.need(S>0 and Sp>0 and Sl>0 and normalized>0,
           'both raw and normalized joint-strain self feedback are positive with full pressure')
    f.need(D>0 and diffusion_normalized<0,'the complete quartic diffusion is retained and depleting here')
    if small_sigma:
        f.zero(S-s.Rational(868411431,68157440000),'the small-sigma principal fine feedback coefficient')
    else:
        f.zero(S-s.Rational(5505033988100082845493,3929008913747544817795072000),
               'the finite original filter principal fine feedback coefficient')
    return {'filter':'coefficients with P/sigma tending to -Delta' if small_sigma else 'original sigma=log(2)',
        'feedback_sigma_power':6 if small_sigma else 0,
        'stock_and_diffusion_sigma_power':4 if small_sigma else 0,
        'fine_stock_feedback_mean':str(S),'pressure_feedback_mean':str(Sp),
        'deformation_feedback_mean':str(Sl),'transport_mean':str(transport),
        'quartic_stock_mean':str(J),'quartic_diffusion_mean':str(s.factor(D)),
        'generated_enstrophy_mean':str(Z),'generated_enstrophy_fine_feedback_mean':str(ST),
        'fine_kinetic_energy_transfer':str(energy_work),
        'normalized_Gamma4_fourth_feedback_coefficient':str(normalized),
        'normalized_Gamma4_fourth_diffusion_coefficient':str(diffusion_normalized),
        'initial_pressure_modes':len(p0),'fine_pressure_modes':len(pB),
        'actual_transfer':('C_sigma=sigma^6 c6+O(sigma^7); at each fixed original nu,sigma the intrinsic fine contribution to (Gamma4^4)prime is t^3 C_sigma+O(t^4)'
                           if small_sigma else 'b=t N(u0)+O(t^2); while the ORIGINAL clip is inactive, the intrinsic fine contribution to (Gamma4^4)prime is t^3 times the stated coefficient plus O(t^4)'),
        'scope':'analytic actual-prefix expansion of one identified self component, not the full time derivative or a positive excess over diffusion'}


if __name__=='__main__':
    print(json.dumps({'material_equation':evolution_fixture(),'ABC':abc_cancellation(),
        'normal_clip_account':normal_clip_account(),
        'finite_filter_feedback':fine_feedback(False),'small_sigma_feedback':fine_feedback(True),
        'actual_preferred_filter':'the positive small-sigma coefficient persists for sigma=nu/M1 at sufficiently small positive original nu',
        'full_goal':'arbitrary-data signed original reserve OPEN; no new Lean proof, simulation or forced flow'},
        indent=2,sort_keys=True))
