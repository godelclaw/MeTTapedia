"""Exact algebra for a bounded passive multiplier and generated pressure.

Full PDE estimates and the transfer to actual NS prefixes are analytic.
All Fourier products and canonical pressure modes used here are retained.
"""
from fractions import Fraction as Q
import json
import sympy as sp
import pressure_history_source as f
import pressure_memory_diffusion as pm
from pressure_impulse_history import vector_transport
from cyclic_pressure_history import velocity_time_jets
from joint_direction_pressure_defect import harmonic,trace_pair


def require(ok,label):
    if not bool(ok):raise ArithmeticError(label)


def zero(z,label):
    entries=list(z) if isinstance(z,sp.MatrixBase) else [z]
    for value in entries:require(sp.simplify(value)==0,(label,value))


def weight_algebra():
    t,x,y,z,nu=sp.symbols('t x y z nu',real=True)
    R=sp.Function('R')(t,x,y,z);chi=sp.Function('chi')(t,x,y,z)
    speed=sp.symbols('u0:3',real=True);coords=(x,y,z)
    L=lambda v:sp.diff(v,t)+sum(a*sp.diff(v,j) for a,j in zip(speed,coords))-nu*sum(sp.diff(v,j,2) for j in coords)
    w=sp.exp(chi/4);F=w*R**2
    gc=sp.Matrix([sp.diff(chi,j) for j in coords]);gr=sp.Matrix([sp.diff(R,j) for j in coords])
    observed=sp.expand(L(F)/w)
    expected=2*R*L(R)-2*nu*gr.dot(gr)+(R**2/4)*L(chi)-nu*R**2*gc.dot(gc)/16-nu*R*gc.dot(gr)
    zero(observed-expected,'full material diffusion and weight cross terms')
    C=sp.Matrix(3,3,lambda i,j:sp.Symbol('C'+str(i)+str(j),real=True))
    D,P,E,Fg=[sp.Matrix(3,3,lambda i,j:sp.Symbol(prefix+str(i)+str(j),real=True))
              for prefix in ['D','P','E','forcegrad']]
    tau=sp.symbols('tau',real=True);B=C+D
    norm=lambda A:sum(v*v for v in A)
    pair=lambda A,B:sum(v*z for v,z in zip(A,B))
    ray=norm(C-tau*C*B)+norm(D-tau*(D*B+P))
    r0=norm(C)+norm(D)
    signed=-4*r0*(pair(C,C*B)+pair(D,D*B)+pair(D,P))
    zero(sp.diff(ray**2,tau).subs(tau,0)-signed,'both actual parents keep the complete signed reaction')
    tangent=norm(C+tau*E)+norm(D+tau*Fg)
    zero(sp.diff(tangent**2,tau,2).subs(tau,0)-8*(pair(C,E)+pair(D,Fg))**2
         -4*r0*(norm(E)+norm(Fg)),'full joint quartic Hessian pays every spatial derivative')
    forced=norm(C-tau*C*B)+norm(D+tau*(-D*B-P+Fg))
    zero(sp.diff(forced**2,tau).subs(tau,0)-signed-4*r0*pair(D,Fg),
         'modified fluid equation retains the actual force-gradient work')
    H=sp.Matrix(sp.symbols('H0:3',real=True));M=sp.symbols('M',positive=True)
    c2=sum(v*v for v in C);h2=H.dot(H);cth=C.T*H
    gram=sum((H[i]*C[k,j]-H[k]*C[i,j])**2 for j in range(3) for i in range(3) for k in range(i+1,3))
    zero(M*M*c2-cth.dot(cth)-(M*M-h2)*c2-gram,'bounded passive Gram remainder')
    rr=sp.symbols('r',real=True);dR=sp.Matrix(sp.symbols('dr0:3',real=True));dchi=2*cth/M**2
    left=-2*nu*dR.dot(dR)-nu*rr*rr*dchi.dot(dchi)/16-nu*rr*dchi.dot(dR)-nu*rr*rr*c2/(2*M*M)
    right=-2*nu*(dR+rr*dchi/4).dot(dR+rr*dchi/4)-nu*c2*rr*rr/(4*M*M)-nu*(M*M*c2-cth.dot(cth))*rr*rr/(4*M**4)
    zero(left-right,'complete diffusion squares retain ordinary coercivity')
    a,c,d=sp.symbols('A c d',nonnegative=True)
    zero(4*d**4-(c*c+d*d)**2-(d*d-c*c)*(c*c+3*d*d),'scalar radial split when d>=c')
    zero((c+d)**2-(c*c+d*d)-2*c*d,'radial triangle bound')
    zero(nu*c*c/(8*M*M)+8*a*a*M*M/nu-2*a*c-(nu*c-8*a*M*M)**2/(8*M*M*nu),
         'original passive production absorption')
    return {'weight':'exp(|H|^2/(4M^2)) in [1,4/3]',
        'exact_sink':'4nu R G+2nu|grad R+(R/4)grad chi|^2+nu|C|^2 R^2/(4M^2)+nu(M^2|C|^2-|C^T H|^2)R^2/(4M^4)',
        'signed_source':'-4R[C:(CB)+D:(DB)+D:P]',
        'analytic_estimate':'Y_prime+positive_cost<=8K^2 M^2 Y/nu+4K integral |D|^5',
        'K':'8+(32/3)C_P, fixed Hessian Green L^(5/2) norm',
        'unpaid':'finite ORIGINAL all-prefix fifth-power D history, or a sharper signed replacement',
        'new_critical_power_gain':0,'new_Lean_proof':False}


def datum(sign):
    fy=f.add(harmonic((0,1,0)),harmonic((0,2,0)))
    gx=f.add(harmonic((1,0,0)),harmonic((2,0,0)))
    return [f.scale(sign,fy),f.add(gx,harmonic((0,0,1))),harmonic((1,0,0))]


def square(A):return pm.pair(A,A)


def pure_source(D):
    R=square(D);P=f.hess(f.green(trace_pair(D,D)))
    return f.scale(-4,f.mul(R,f.add(pm.pair(D,f.matmul(D,D)),pm.pair(D,P))))


def l1(p):return sum((abs(a.x)+abs(a.y) for a in p.values()),sp.Rational(0))


def matrix_lap(A):return [[f.lap(v) for v in row] for row in A]


def jets(sign):
    u0=datum(sign);nu=Q(1)
    velocities,pressures=velocity_time_jets(u0,nu,2)
    u,u1,u2=velocities
    H1=vector_transport(u,u,nu)
    H2=[f.add(v,f.scale(-1,f.adv(u1,h))) for v,h in zip(vector_transport(u,H1,nu),u)]
    B0,B1=f.jac(u),f.jac(u1);C0,C1,C2=f.jac(u),f.jac(H1),f.jac(H2)
    D1=pm.matrix_add(B1,pm.matrix_scale(-1,C1))
    D2=pm.matrix_add(f.jac(u2),pm.matrix_scale(-1,C2))
    P0,P1=f.hess(pressures[0]),f.hess(pressures[1])
    pressure_row_bound=max(sum(l1(v) for v in row) for row in P0)
    require(pressure_row_bound==sp.Rational(86,5),
            'full original pressure Hessian has the announced operator-norm majorant')
    f.equal(pm.divergence(u),{},'actual datum incompressible')
    require(sum(l1(v)**2 for v in u)==14,'original full-vector magnitude majorant')
    require(sum(l1(v)**2 for v in f.curl(u))==38,'one original vorticity regularizer for both phase choices')
    cx,cy=harmonic((1,0,0),'cos'),harmonic((0,1,0),'cos')
    c2x,c2y=harmonic((2,0,0),'cos'),harmonic((0,2,0),'cos')
    expectedp=f.scale(sign,f.add(f.mul(cx,cy),f.scale(Q(4,5),f.mul(c2x,cy)),
                               f.scale(Q(4,5),f.mul(cx,c2y)),f.mul(c2x,c2y)))
    f.equal(pressures[0],expectedp,'explicit full canonical pressure of the two-parent phase fixture')
    f.equal(f.green(trace_pair(B0,B0)),pressures[0],'canonical tensor and scalar pressure agree on actual fluid')
    f.equal(f.green(f.scale(2,trace_pair(B0,B1))),pressures[1],
            'first pressure derivative retains all generated actual modes')
    f.same_matrices(D1,pm.matrix_scale(-1,P0),'actual generated gradient starts from the entire pressure Hessian')
    f.same_matrices(pm.matrix_add(C1,pm.matrix_adv(u,C0),pm.matrix_scale(-nu,matrix_lap(C0))),
        pm.matrix_scale(-1,f.matmul(C0,B0)),'actual passive gradient with correct right matrix order')
    f.same_matrices(pm.matrix_add(C2,pm.matrix_adv(u1,C0),pm.matrix_adv(u,C1),pm.matrix_scale(-nu,matrix_lap(C1))),
        pm.matrix_scale(-1,pm.matrix_add(f.matmul(C1,B0),f.matmul(C0,B1))),
        'first evolving passive gradient retains changing drift')
    f.same_matrices(pm.matrix_add(D2,pm.matrix_adv(u,D1),pm.matrix_scale(-nu,matrix_lap(D1))),
        pm.matrix_add(pm.matrix_scale(-1,f.matmul(D1,B0)),pm.matrix_scale(-1,P1)),
        'first evolving generated gradient retains full canonical pressure')
    hn=f.dot(u,u);hn1=f.scale(2,f.dot(u,H1))
    f.equal(f.add(hn1,f.adv(u,hn),f.scale(-nu,f.lap(hn))),f.scale(-2*nu,square(C0)),
            'actual passive magnitude gives the bounded multiplier sink')
    I1=[f.add(a,f.scale(-1,b)) for a,b in zip(H1,u1)]
    I2=[f.add(a,f.scale(-1,b)) for a,b in zip(H2,u2)]
    reference1=f.grad(pressures[0])
    reference2=[f.scale(2*nu,f.lap(v)) for v in reference1]
    remainder1=[f.add(a,f.scale(-1,b)) for a,b in zip(I1,reference1)]
    remainder2=[f.add(a,f.scale(-1,b)) for a,b in zip(I2,reference2)]
    for a in remainder1:f.equal(a,{},'remaining pressure impulse has zero initial first derivative')
    expected2=[f.add(a,f.scale(-1,f.adv(u,b)),f.scale(-nu,f.lap(b)))
               for a,b in zip(f.grad(pressures[1]),reference1)]
    for a,b in zip(remainder2,expected2):
        f.equal(a,b,'remaining original pressure comparison retains advection and heat defects')
    at=lambda v:sp.Rational(str(f.evaluate(v)))
    B=sp.Matrix([[at(v) for v in row] for row in B0])
    require(B.det()==3*sign,'genuinely three dimensional datum')
    w=f.curl(u);wv=sp.Matrix([at(v) for v in w])
    gradw=[f.grad(v) for v in w]
    require(all(not at(v) for row in gradw for v in row),'curl gradient vanishes at the receiver')
    P=sp.Matrix([[at(v) for v in row] for row in P0])
    Hess_sq=sum(at(f.diff(f.diff(v,i),j))**2 for v in w for i in range(3) for j in range(3))
    require(Hess_sq==164,'full vorticity Hessian fixes the Brownian contribution')
    s0=wv.dot(wv)+38
    ri_t=-2*(wv.T*P*wv)[0]/s0
    ri_lap=-4*Hess_sq/s0
    A=sp.symbols('A',positive=True)
    coefficient=sp.factor(A*A*ri_t+ri_lap)
    expected=(9*A*A-164)/10 if sign==1 else -(9*A*A+164)/19
    zero(coefficient-expected,'actual pressure-history Feynman Kac second coefficient with diffusion')
    return {'sign':sign,'source':pure_source(D1),'prepared_square':square(C0),'prepared_magnitude':hn,
        'ri_time_at_A1':str(ri_t),'ri_laplacian_at_A1':str(ri_lap),
        'log_F_coefficient':str(coefficient),'at_A5':str(coefficient.subs(A,5)),
        'canonical_pressure_modes':[len(v) for v in pressures],
        'velocity_jet_mode_counts':[[len(v) for v in row] for row in velocities],
        'initial_gradient_determinant':str(B.det()),
        'after_original_pressure_payment_log_F_coefficient':str(ri_lap)}


def main():
    result=weight_algebra();plus,minus=jets(1),jets(-1)
    f.equal(plus['prepared_square'],minus['prepared_square'],'same prepared gradient size at every point')
    f.equal(plus['prepared_magnitude'],minus['prepared_magnitude'],'same weight at every original point')
    f.equal(plus['source'],f.scale(-1,minus['source']),'generated self pressure return changes sign as a complete field')
    source=plus['source'];mean=sp.Rational(str(pm.mean(source)));major=sp.Rational(str(l1(source)))
    require(mean==sp.Rational(755679628,690625),'nonzero exact mean of the pure-generated fifth-order source')
    bound0=sp.Integer(14)
    M2=bound0*(1+sp.ceiling(major/mean))
    error=bound0*major/(2*M2)
    require(error<mean/2,'bounded weight retains strict opposite signs')
    for v in (plus,minus):
        for k in ['source','prepared_square','prepared_magnitude']:del v[k]
    result['actual_phase_pair']={'data':'A[+/- (sin y+sin 2y),sin x+sin 2x+sin z,sin x]',
        'nu':1,'regularizer':'delta=38 A^2, fixed before either future',
        'same_prepared_gradient_size':True,'same_initial_weight':True,
        'pure_generated_self_source':'-4|D|^2[D:D^2+D:K tr(D^2)]',
        'actual_return':'D(t)=-t Hess(p0)+O(t^2); weighted source has opposite nonzero t^5 coefficients',
        'unweighted_coefficient':str(mean),'source_fourier_l1':str(major),
        'M_squared_over_A_squared':str(M2),'weighted_error_over_A10':str(error),
        'weighted_positive_coefficient_over_A10_lower':str(mean-error),'source_modes':len(source),
        'fixtures':[plus,minus],
        'FK_observation':'F=E_actual exp[2 integral r_I], r_I=-2omega.grad(I)omega/(|omega|^2+delta)-2nu|grad omega|^2/(|omega|^2+delta),I=H-u',
        'FK_actual_scope':'log F(t,0)=c(A)t^2+O(t^3); positive for plus A=5; finite local actual NS, no unlimited renewal'}
    t,nu,kappa,Mp,T=sp.symbols('t nu kappa M_p T',positive=True)
    ref=t*sp.exp(-nu*kappa*t)
    zero(sp.diff(ref,t)+nu*kappa*ref-sp.exp(-nu*kappa*t),'exact initial-pressure heat comparison')
    bank=2*Mp*(T*T-t*t)
    zero(sp.diff(bank,t)+4*Mp*t,'one original pressure bank pays the whole reference exponent')
    zero(2*Mp*t*t+(2*Mp*(T*T-t*t))-2*Mp*T*T,'reference payment telescopes without reset')
    result['original_pressure_payment']={
        'reference':'I_ref=t exp(nu t Delta)grad p0, J=I-I_ref; SAME original p0, no reset',
        'unforced_defect':'LJ=grad p(t)-exp(nu t Delta)grad p0-t u.grad exp(nu t Delta)grad p0',
        'bank':'2M_p(T^2-t^2)>=0, M_p originally bounds ||Hess p0||op,infinity',
        'paid_exponent':'-4n.grad(I_ref)n<=4M_p t, so log E exp(2 integral r_I)<=2M_p t^2+log E exp(2 integral r_J)',
        'phase_pair_pressure_bound':'M_p=(86/5)A^2 suffices; row-sum bound on the entire original Hessian',
        'remaining_r_J':'-2n.grad(J)n-2nu|grad omega|^2/(|omega|^2+delta)',
        'required_input':'ONE finite original K_J bounds log E_actual exp(2 integral r_J) at EVERY same-datum smooth prefix, time and point; OPEN',
        'conditional_BKM':'T sqrt(2delta) exp[1/16+4M^2T/nu+M_p T^2/2+K_J/4]',
        'full_goal':'unconditional arbitrary-data R3 AND T3, OPEN',
        'new_critical_power_gain':0}
    result['scope']='analytic all-prefix component/reference payment; full original-data remainder OPEN; no new Lean'
    print(json.dumps(result,indent=2,sort_keys=True))

if __name__=='__main__':main()
