"""Coercive physical vorticity forecast and eliminated-gradient feedback.

Finite identities, full NS jets and the strict counterexample tangent are
exact. The smooth-profile argument, original heat payment, continuation
adapter and local PDE interval are analytic, not new Lean certification.
The finite original-data bound for complete generated history is open.
"""
import json
import sympy as s
import pressure_history_source as f
import pressure_memory_diffusion as pm
from fractions import Fraction as Q
from cyclic_pressure_history import velocity_time_jets
from joint_direction_pressure_defect import harmonic
from pressure_forecast_payment import zero,require


def add(*args):return [f.add(*row) for row in zip(*args)]
def scaled(c,v):return [f.scale(c,q) for q in v]
def mean(q):return s.Rational(str(pm.mean(q)))
def mixed(B,w):
    return [f.add(*(f.mul(f.diff(B[i][k],j),f.diff(w[k],j))
                   for j in range(3) for k in range(3))) for i in range(3)]
def grad_square(v):
    return mean(f.add(*(f.mul(f.diff(p,j),f.diff(p,j)) for p in v for j in range(3))))
def project(v):
    potential=f.scale(-1,f.green(pm.divergence(v)))
    return add(v,scaled(-1,f.grad(potential)))


def identities():
    tau,nu=s.symbols('tau nu',positive=True)
    w=s.Matrix(s.symbols('w0:3',real=True));sig=s.Matrix(s.symbols('s0:3',real=True))
    F=s.Matrix(s.symbols('F0:3',real=True));psi=w+tau*sig;chi=tau*sig;Y=w+2*tau*sig
    R=psi.dot(psi)+chi.dot(chi)
    zero(R-w.dot(w)/2-2*(tau*sig+w/2).dot(tau*sig+w/2),'pointwise coercivity is an exact square')
    zero(Y.dot(Y)+w.dot(w)-2*R,'the pressure observer and curl share one quadratic stock')
    rate=2*psi.dot(tau*F)+2*chi.dot(-sig+tau*F)
    zero(rate+2*tau*sig.dot(sig)-2*tau*Y.dot(F),'complete oscillator forecast damping and signed source')
    a,b=s.symbols('a b',real=True);A2=s.symbols('A2',positive=True)
    zero(nu*a*a/2+32*nu*tau*tau*A2*A2*b*b-8*nu*tau*A2*a*b
         -nu*(a-8*tau*A2*b)**2/2,'the original mixed term is paid with the stated Young coefficient')
    beta,D,Qsig,Rgen,slack=s.symbols('beta D Qsig Rgen slack',real=True)
    weighted_rate=beta*(Rgen-s.Rational(3,2)*nu*D-2*tau*Qsig-slack)
    spent=beta*(Rgen-nu*D/2-tau*Qsig-slack)
    zero(weighted_rate-spent+nu*beta*D+tau*beta*Qsig,'one original signed allowance leaves positive diffusion and deformation payment')
    return {'stock':'R=int(|omega+tau sigma|^2+tau^2|sigma|^2),sigma=(grad u)omega,tau=H-t',
            'coercive':'R>=Z/2, |omega|^2+|omega+2tau sigma|^2=2 density_R',
            'source':'Rprime+2nu D_R+2tau Q=-2tau int Y.Pomega-4nu tau sum int Y.(partial B)(partial omega)',
            'scope':'actual full equations and original horizon; not a reconstruction from arbitrary controls'}


def field_check(U,nu,tau):
    jets,pressures=velocity_time_jets(U,nu,2)
    B=f.jac(U);w=f.curl(U);wt=f.curl(jets[1]);sigma=f.matvec(B,w)
    st=add(f.matvec(f.jac(jets[1]),w),f.matvec(B,wt))
    psi=add(w,scaled(tau,sigma));chi=scaled(tau,sigma);Y=add(psi,chi)
    psit=add(wt,scaled(-1,sigma),scaled(tau,st));chit=add(scaled(-1,sigma),scaled(tau,st))
    R=mean(f.add(f.dot(psi,psi),f.dot(chi,chi)))
    rate=2*mean(f.add(f.dot(psi,psit),f.dot(chi,chit)))
    D=grad_square(psi)+grad_square(chi);QQ=mean(f.dot(sigma,sigma))
    pressure=-2*s.Rational(tau)*mean(f.dot(Y,f.matvec(f.hess(pressures[0]),w)))
    visc=-4*s.Rational(nu)*s.Rational(tau)*mean(f.dot(Y,mixed(B,w)))
    zero(rate+2*s.Rational(nu)*D+2*s.Rational(tau)*QQ-pressure-visc,'the full NS tangent agrees with the forecast source')
    return {'R':str(R),'rate':str(rate),'D_R':str(D),'Q':str(QQ),'pressure':str(pressure),'mixed':str(visc),
            'velocity_modes':[len(set().union(*v)) for v in jets]}


def profiles():
    x,y,z,nu=s.symbols('x y z nu',real=True)
    a=s.Function('f')(y);b=s.Function('g')(z);c=s.Function('h')(x)
    U=s.Matrix([a,b,c]);coords=(x,y,z);B=U.jacobian(coords)
    w=s.Matrix([-s.diff(b,z),-s.diff(c,x),-s.diff(a,y)])
    initial_mixed=sum((B.diff(j)*w.diff(j) for j in coords),s.zeros(3,1))
    zero(initial_mixed,'all arbitrary cyclic profile initial mixed products vanish')
    zero(s.trace(B*B),'all arbitrary cyclic profile original pressure sources vanish')
    tangent=nu*U.applyfunc(lambda v:sum(s.diff(v,j,2) for j in coords))-B*U
    zero(2*s.trace(B*tangent.jacobian(coords))+6*s.diff(a,y)*s.diff(b,z)*s.diff(c,x),
         'the full first generated pressure has its actual cyclic source, including viscosity')
    zero(s.trace(w.jacobian(coords)**2),'the initial curl has zero double-divergence stress for any pressure')
    return {'family':'ALL smooth periodic f,g,h; no oddness or fixed harmonic support',
            'initial_source':'P0=0 and sum(partial B)(partial omega)=0',
            'initial_full_rate':'Rprime0=-2nu D_R0-2H Q0<=0 for every positive viscosity and finite amplitudes',
            'pressure_first_return':'int omega0.P1omega0=0 and int sigma0.P1omega0=6int(f_prime g_prime h_prime)^2',
            'first_pressure_rate':'Rpressure_prime0=-24H^2 int(f_prime g_prime h_prime)^2',
            'proof_status':'smooth-profile integral cancellation analytic; finite exact fixtures checked separately; no all-time family theorem'}


def phase_fixture():
    U=[f.add(harmonic((0,1,0)),f.scale(Q(1,4),harmonic((0,2,0),'cos'))),
       f.add(f.scale(Q(7,10),harmonic((0,0,2))),f.scale(Q(1,5),harmonic((0,0,1),'cos'))),
       f.add(harmonic((1,0,0)),f.scale(Q(2,5),harmonic((3,0,0),'cos')))]
    jets,pressure=velocity_time_jets(U,Q(1,5),2)
    inviscid,inviscid_pressure=velocity_time_jets(U,Q(0),2)
    f.equal(pressure[1],inviscid_pressure[1],'the first physical pressure source is independent of viscosity for all cyclic phases')
    B=f.jac(U);w=f.curl(U);sig=f.matvec(B,w);P=f.hess(pressure[1])
    abc=f.mul(B[0][1],f.mul(B[1][2],B[2][0]));target=6*mean(f.mul(abc,abc))
    f.equal(f.trace(P),f.scale(6,abc),'the entire pressure trace is retained')
    require(mean(f.dot(w,f.matvec(P,w)))==0,'the whole vorticity-pressure observation cancels without odd profiles')
    require(mean(f.dot(sig,f.matvec(P,w)))==target>0,'the shared first stretching-pressure return has a phase-independent sign')
    require(all(all(k[j] for j in range(3)) for k in pressure[1]),'every first-pressure mode has all three parent frequencies')
    pairs=[]
    for i in range(3):
        for j in range(i+1,3):
            N=f.add(f.mul(sig[i],w[j]),f.mul(sig[j],w[i]))
            require(P[i][j] and N,'nonzero off-diagonal terms are tested')
            require(not mean(f.mul(N,P[i][j])),'the complete off-diagonal pair cancels by support, not even parity')
            pairs.append([i,j])
    tau=Q(3,5);Y=add(w,scaled(2*tau,sig))
    coefficient=-2*s.Rational(tau)*mean(f.dot(Y,f.matvec(P,w)))
    require(coefficient==-4*s.Rational(tau)**2*target,'the first complete pressure-source derivative retains the joint observer')
    return {'data':'cyclic two-harmonic profiles with mixed sine/cosine phases and unequal frequencies',
        'omega_P1_omega':'0','sigma_P1_omega':str(target),'pressure_source_derivative':str(coefficient),
        'off_diagonal_pairs':pairs,'scope':'finite full physical jet fixture; universal support argument is analytic'}


def original_payment():
    tau,H,nu,A0,A2,A3=s.symbols('tau H nu A0 A2 A3',positive=True)
    coefficient=8*tau*A0*A2+4*nu*tau*A3+32*nu*tau*tau*A2*A2
    ceiling=H*H*(4*A0*A2+2*nu*A3)+s.Rational(32,3)*nu*H**3*A2*A2
    zero(s.integrate(coefficient,(tau,0,H))-ceiling,'one finite exponent comes only from the original heat moments')
    return {'heat_part_bound':'R_h<=nu D_R/2+a_h R',
        'a_h':'2tau||Hess p_h||op,infty+4nu tau A3+32nu tau^2 A2^2',
        'explicit_exponent':str(ceiling),
        'full_spent':'int beta[R_gen-nu D_R/2-tau Q-sigma_h],sigma_h=nu D_R/2+a_h R-R_h>=0',
        'open_requirement':'one finite ORIGINAL B bounds full_spent at EVERY time of EVERY same-datum prefix',
        'if_paid':'Z<=2exp(explicit_exponent)(R0+B);R3 native orderEnergy1 uses this cap; mean-zero normalized 2pi T3 velocityEnergy1 cap is eight times exp(exponent)(R0+B) on every finite mode set',
        'scope':'original heat payment proved analytically on all prefixes; generated history bound remains OPEN'}


def projected_repair_test():
    A=Q(128);nu=Q(1);tau=Q(1,1024)
    U=scaled(A,[harmonic((0,1,0)),harmonic((0,0,2)),f.scale(2,harmonic((1,0,0)))])
    jets,pressures=velocity_time_jets(U,nu,1)
    B=f.jac(U);w=f.curl(U);wt=f.curl(jets[1]);sigma=f.matvec(B,w)
    st=add(f.matvec(f.jac(jets[1]),w),f.matvec(B,wt))
    S=project(sigma);G=add(sigma,scaled(-1,S));St=project(st)
    require(not pm.divergence(S),'the retained directional field is exactly solenoidal')
    pressure_force=scaled(-1,f.matvec(f.hess(pressures[0]),w))
    F=project(add(pressure_force,scaled(-2*nu,mixed(B,w)),scaled(-1,[f.adv(U,g) for g in G])))
    BtG=[f.add(*(f.mul(B[j][i],G[j]) for j in range(3))) for i in range(3)]
    gp=f.grad(pressures[0]);dw=f.jac(w)
    pressure_first_derivative=[f.add(*(f.mul(dw[j][i],gp[j]) for j in range(3))) for i in range(3)]
    alternative=project(add(pressure_first_derivative,BtG,scaled(-2*nu,mixed(B,w))))
    for a,b in zip(F,alternative):f.equal(a,b,'Helmholtz elimination retains both the pressure derivative and eliminated-gradient feedback')
    for a,b in zip(add(wt,project([f.adv(U,g) for g in w]),scaled(-nu,[f.lap(g) for g in w])),S):
        f.equal(a,b,'the actual projected material vorticity equation')
    for a,b in zip(add(St,project([f.adv(U,g) for g in S]),scaled(-nu,[f.lap(g) for g in S])),F):
        f.equal(a,b,'the actual projected material stretching equation retains its complete force')
    psi=add(w,scaled(tau,S));chi=scaled(tau,S);Y=add(psi,chi)
    psit=add(wt,scaled(-1,S),scaled(tau,St));chit=add(scaled(-1,S),scaled(tau,St))
    RR=mean(f.add(f.dot(psi,psi),f.dot(chi,chi)))
    rate=2*mean(f.add(f.dot(psi,psit),f.dot(chi,chit)));D=grad_square(psi)+grad_square(chi)
    SS=mean(f.dot(S,S));GG=mean(f.dot(G,G));force=2*s.Rational(tau)*mean(f.dot(Y,F))
    zero(rate+2*s.Rational(nu)*D+2*s.Rational(tau)*SS-force,'all projected forecast source and damping terms match the actual NS tangent')
    zero(force-2*s.Rational(tau)*GG,'the eliminated gradient supplies the exact initial feedback')
    require(RR==s.Rational(374016,5) and rate==s.Rational(2952192,5)>0,'an actual finite viscosity-one datum refutes projected-stock monotonicity')
    raw=field_check(U,nu,tau)
    require(s.Rational(raw['rate'])==-3517440,'the complete unprojected stock depletes at the SAME actual state')
    kinetic=2*mean(f.dot(U,jets[1]));require(kinetic==-147456,'physical kinetic energy still decreases')
    enstrophy=2*mean(f.dot(w,wt));require(enstrophy==-344064,'auxiliary stock increase is not physical enstrophy growth')
    return {'datum':'128(sin y,sin(2z),2sin x),nu=1,H=1/1024',
        'observer':'S=Pi[(grad u)omega],G=(I-Pi)[(grad u)omega],sigma=S+G',
        'full_projected_source':'Pi[(grad omega)^T grad p+B^T G-2nu sum(partial B)(partial omega)]',
        'projected_R0':str(RR),'projected_rate0':str(rate),'raw_forecast_rate0':raw['rate'],
        'kinetic_rate0':str(kinetic),'enstrophy_rate0':str(enstrophy),'gradient_feedback_work':str(force),
        'actual_scope':'full exact NS initial tangent and local smooth continuity give a true positive-prefix projected-stock increase; pressure0=0, no external force',
        'what_fails':'zero-cost elimination of G / projected-stock free monotonicity; not finite full-datum allowances or regularity'}


def beltrami_and_forcing():
    U=[f.add(harmonic((0,0,1)),harmonic((0,1,0),'cos')),
       f.add(harmonic((1,0,0)),harmonic((0,0,1),'cos')),
       f.add(harmonic((0,1,0)),harmonic((1,0,0),'cos'))]
    for a,b in zip(f.curl(U),U):f.equal(a,b,'the all-time calibration is the existing unit-shell Beltrami flow')
    B=f.jac(U);sig=f.matvec(B,U);P=f.hess(f.tensor_pressure(f.tensor(U,U)))
    require(mean(f.dot(U,U))==3 and mean(f.dot(sig,sig))==s.Rational(3,2),
            'exact field coefficients for the complete all-amplitude calibration')
    require(grad_square(sig)==3 and not mean(f.dot(sig,f.matvec(P,U))),
            'both stretching gradients and full pressure observation are retained')
    require(all(not z for z in project(sig)),'the solenoidal stretching observation vanishes on the calibration')
    for z in mixed(B,U):f.equal(z,{},'mixed diffusion vanishes in this calibration only')
    q,tau,nu=s.symbols('q tau nu',positive=True)
    R=3*q*q+3*tau*tau*q**4;D=3*q*q+6*tau*tau*q**4
    rate=-s.diff(R,tau)-nu*q*s.diff(R,q)
    zero(rate+2*nu*D+6*tau*q**4,'entire Beltrami forecast decreases at every finite amplitude and positive viscosity')
    w=s.Matrix(s.symbols('w0:3'));B0=s.Matrix(3,3,s.symbols('B0:9'))
    gradf=s.Matrix(3,3,s.symbols('f0:9'));curlf=s.Matrix(s.symbols('c0:3'))
    psi=w+tau*B0*w;chi=tau*B0*w
    pforce=(s.eye(3)+tau*B0)*curlf+tau*gradf*w
    cforce=tau*(gradf*w+B0*curlf)
    return {'entire_calibration':'u=a exp(-nu t)U,curl U=U;R=3q^2+3tau^2q^4,D_R=3q^2+6tau^2q^4,Rprime=-2nu D_R-6tau q^4<=0',
        'calibration_scope':'known globally regular class, arbitrary finite amplitude; not generated-parent closure',
        'force_extra':str(2*psi.dot(pforce)+2*chi.dot(cforce)),
        'force_meaning':'both grad f and curl f survive; zero kinetic force work does not remove them',
        'old_reached_weak_state':'reuse GP1--GP3: N^2 R tends to (a^2+d^2)/2;N^2 D_R tends to a^2/2+d^2;full physical source=O(N^-3),extra damping=O(N^-4),so N^2(Rprime+nu D_R) tends to -(a^2/2+d^2)<0',
        'weak_state_scope':'analytic consequence of the previously established actual triangular history; reference-generated work is not independently charged'}


def general_projection_check(U):
    nu=Q(2,7);jets,ps=velocity_time_jets(U,nu,1)
    B=f.jac(U);w=f.curl(U);sig=f.matvec(B,w);S=project(sig);G=add(sig,scaled(-1,S))
    st=add(f.matvec(f.jac(jets[1]),w),f.matvec(B,f.curl(jets[1])))
    gp=f.grad(ps[0]);dw=f.jac(w)
    a=project(scaled(-1,add(f.matvec(f.hess(ps[0]),w),scaled(2*nu,mixed(B,w)),[f.adv(U,g) for g in G])))
    b=project(add([f.add(*(f.mul(dw[j][i],gp[j]) for j in range(3))) for i in range(3)],
                  [f.add(*(f.mul(B[j][i],G[j]) for j in range(3))) for i in range(3)],scaled(-2*nu,mixed(B,w))))
    for x,y in zip(a,b):f.equal(x,y,'all pressure and hidden-gradient terms agree in the noncyclic physical field')
    direct=add(project(st),project([f.adv(U,g) for g in S]),scaled(-nu,[f.lap(g) for g in S]))
    for x,y in zip(a,direct):f.equal(x,y,'the complete projected material equation matches the full NS tangent')
    require(ps[0] and any(mixed(B,w)) and any(G),'all three terms are genuinely exercised')
    return 'full noncyclic NS field: pressure, mixed diffusion and eliminated gradient all nonzero; this is a fresh algebraic datum, not a reached-history assertion'


def main():
    U=[harmonic(k) for k in [(0,1,0),(0,0,1),(1,0,0)]]
    pure=field_check(U,Q(1,3),Q(2,7))
    require(pure['pressure']=='0' and pure['mixed']=='0','all initial sources vanish only in the cyclic calibration')
    jets,_=velocity_time_jets(U,Q(0),1)
    V=add(U,scaled(Q(1,8),jets[1]));fixture=field_check(V,Q(2,7),Q(3,5))
    require(fixture['pressure']!='0' and fixture['mixed']!='0','the full-field second fixture exercises both source terms')
    print(json.dumps({'identities':identities(),'original_payment':original_payment(),'profile_family':profiles(),'phase_fixture':phase_fixture(),'projected_repair':projected_repair_test(),'general_projection_check':general_projection_check(V),'calibration_and_filters':beltrami_and_forcing(),'initial_cyclic':pure,'noncyclic_algebraic_fixture':fixture,
        'all_data_history_payment':'OPEN','new_Lean_proof':False,'new_critical_power_gain':0},indent=2,sort_keys=True))


if __name__=='__main__':main()
