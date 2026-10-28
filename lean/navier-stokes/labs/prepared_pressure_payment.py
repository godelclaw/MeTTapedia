"""Exact source split and original-data payment algebra.

Field estimates and NS-history payment are analytic. Finite tests reuse
canonical actual pressure jets and the complete rational first return.
"""
import json
from fractions import Fraction as Q
import sympy as sp
import pressure_history_source as f
import joint_cycle_first_return as rf
from joint_scale_first_return import original_fields, enclose
from joint_direction_pressure_defect import trace_pair, harmonic

def require(ok,label):
    if not bool(ok):raise ArithmeticError(label)

def zero(v,label):
    vals=list(v) if isinstance(v,sp.MatrixBase) else [v]
    for z in vals:require(sp.cancel(z)==0,label)

def mat(p):return sp.Matrix(3,3,lambda i,j:sp.Symbol(p+str(i)+str(j),real=True))

def split_source():
    A,D=mat('A'),mat('D');QL,QD,HH=[mat(x) for x in ['QL','QD','HH']]
    B=A+D;QQ=QL+QD
    ga,gd,transport=sp.symbols('mixed_gradient active_gradient v_grad_qh',real=True)
    nu=sp.symbols('nu',positive=True)
    full=-2*sp.trace(B**3-A**3)-2*sp.trace(A*QQ)-2*sp.trace(D*HH)-2*sp.trace(D*QQ)-4*nu*ga-2*nu*gd-transport
    pre=-6*sp.trace(A*A*D)-2*sp.trace(A*QL)-2*sp.trace(D*HH)-transport
    rem=-6*sp.trace(A*D*D)-2*sp.trace(D**3)-2*sp.trace(A*QD)-2*sp.trace(D*QQ)-4*nu*ga-2*nu*gd
    zero(full-pre-rem,'complete noncommuting pressure-source split')
    zero(sp.trace(B**2)-sp.trace(A**2)-2*sp.trace(A*D)-sp.trace(D**2),'joint pressure response split')
    n=sp.Matrix(sp.symbols('n0:3',real=True));svec=sp.Matrix(sp.symbols('s0:3',real=True))
    a=(n.T*A*n)[0];ln=A*n-a*n;fpre=-a*svec
    zero(fpre*n.T+svec*ln.T-svec*(A*n).T+2*a*svec*n.T,
         'prepared direction production retains the same n')
    M,H,T,E0,nu,C,R=sp.symbols('M0 H T E0 nu C R',positive=True)
    t=sp.symbols('t',real=True);E,EH=sp.Function('E')(t),sp.Function('EH')(t)
    Zu,Zh=sp.symbols('Zu Zh',nonnegative=True)
    bank=H*T*T*C*C*(E+EH)/nu+4*H*T*T*R*R*E0*(H-t)
    deriv=sp.diff(bank,t).subs({sp.diff(E,t):-2*nu*Zu,sp.diff(EH,t):-2*nu*Zh})
    zero(deriv+2*H*T*T*C*C*(Zu+Zh)+4*H*T*T*R*R*E0,'full remaining-energy bank derivative')
    zero(bank.subs({t:0,E:E0,EH:E0})-(2*H*T*T*C*C*E0/nu+4*H*H*T*T*R*R*E0),
         'initial bank is finite original-data cost')
    initial=2*H*T*T*C*C*E0/nu+4*H*H*T*T*R*R*E0
    scale=sp.symbols('scale',positive=True)
    for domain,volume in [('R3',scale**-3),('fixed_torus',sp.Integer(1))]:
        converted=initial.subs({H:H/scale**2,T:T/scale**2,C:scale**4*C,
                                R:scale**5*R,E0:scale**2*volume*E0},simultaneous=True)
        zero(converted-scale**4*volume*initial,domain+' bank retains the full NS scaling')
    return {'derivative_free_source':'-6tr(A^2 D)-2tr(A Q_L)-2tr(D H_h)-v.grad q_h',
            'unpaid_mixed_viscosity_retained':True,'coefficient_C_D':28,'coefficient_C_v':2,
            'direction_cost':'5 M0 F','additional_original_discount':'5M0+1/H',
            'bank_initial':'2 H T0^2 C_D^2 E0/nu+4 H^2 T0^2 C_v^2 E0'}

def multiplier_identity():
    l=sp.Matrix(sp.symbols('l0:3',real=True));q=sp.Matrix(sp.symbols('q0:3',real=True))
    ll,qq=l.dot(l),q.dot(q);P=l*l.T/ll;J=q*q.T/qq
    cross=l.cross(q)
    zero(sp.expand(sum(z*z for z in P-J)*ll*qq-2*cross.dot(cross)),
         'projection difference gives the exact all-scale multiplier estimate')
    return {'multiplier_bound':'|l| |m(l)-m(l+k)|_F <=4|k|',
            'near_case':'|k|<|l|/2; |l+k|>|l|/2',
            'far_case':'|k|>=|l|/2; projection difference at most 2',
            'zero_modes':'l=0 gives zero; l+k=0 has |l|=|k|',
            'analytic_commutator_bound':'||[h.grad,K]f||2<=4 G1 ||f||2'}

def spatial_split_fixture():
    h=[f.add(harmonic((0,1,0)),harmonic((0,0,1),'cos')),
       f.add(harmonic((0,0,1)),harmonic((1,0,0),'cos')),
       f.add(harmonic((1,0,0)),harmonic((0,1,0),'cos'))]
    v=[f.scale(a,harmonic(k)) for a,k in zip((2,3,4),[(0,2,0),(0,0,3),(2,0,0)])]
    u=[f.add(a,b) for a,b in zip(h,v)];A,D,B=map(f.jac,(h,v,u))
    HH=f.hess(f.tensor_pressure(f.tensor(h,h)));HP=f.hess(f.tensor_pressure(f.tensor(u,u)))
    require(any(z for row in HH for z in row),'spatial fixture keeps a nonzero reference pressure Hessian')
    QL=f.hess(f.green(f.scale(2,trace_pair(A,D))));QD=f.hess(f.green(trace_pair(D,D)))
    QQ=[[f.add(HP[i][j],f.scale(-1,HH[i][j])) for j in range(3)] for i in range(3)]
    f.same_matrices(QQ,[[f.add(QL[i][j],QD[i][j]) for j in range(3)] for i in range(3)],
                    'canonical full pressure retains the linear and nonlinear shared responses')
    mix=f.add(*(trace_pair([[f.diff(z,j) for z in row] for row in A],
                          [[f.diff(z,j) for z in row] for row in D]) for j in range(3)))
    dd=f.add(*(trace_pair([[f.diff(z,j) for z in row] for row in D],
                         [[f.diff(z,j) for z in row] for row in D]) for j in range(3)))
    qh=trace_pair(A,A);nu=Q(3,2)
    full=f.add(f.scale(-2,f.add(trace_pair(f.matmul(B,B),B),f.scale(-1,trace_pair(f.matmul(A,A),A)))),
               f.scale(-2,trace_pair(A,QQ)),f.scale(-2,trace_pair(D,HH)),f.scale(-2,trace_pair(D,QQ)),
               f.scale(-4*nu,mix),f.scale(-2*nu,dd),f.scale(-1,f.adv(v,qh)))
    pre=f.add(f.scale(-6,trace_pair(f.matmul(A,A),D)),f.scale(-2,trace_pair(A,QL)),
              f.scale(-2,trace_pair(D,HH)),f.scale(-1,f.adv(v,qh)))
    rem=f.add(f.scale(-6,trace_pair(A,f.matmul(D,D))),f.scale(-2,trace_pair(f.matmul(D,D),D)),
              f.scale(-2,trace_pair(A,QD)),f.scale(-2,trace_pair(D,QQ)),f.scale(-4*nu,mix),f.scale(-2*nu,dd))
    f.equal(full,f.add(pre,rem),'actual spatial pressure-source split with nonzero reference pressure')
    rL=f.scale(2,trace_pair(A,D));rD=trace_pair(D,D)
    def comm(vel,r):
        kr=f.hess(f.green(r));ka=f.hess(f.green(f.adv(vel,r)))
        return [[f.add(f.adv(vel,kr[i][j]),f.scale(-1,ka[i][j])) for j in range(3)] for i in range(3)]
    actual=comm(u,f.add(rL,rD));pieces=[comm(h,rL),comm(h,rD),comm(v,f.add(rL,rD))]
    f.same_matrices(actual,[[f.add(*(m[i][j] for m in pieces)) for j in range(3)] for i in range(3)],
                    'full pressure transport retains both velocities and their joint sources')
    return {'reference_pressure_nonzero':True,'full_source_outputs':len(full),
            'both_phase_couplings_retained':True,'role':'spatial algebra fixture, not an asserted reached NS state'}

def finite_prepared_part():
    fields=original_fields();U,B,w,D1,Q1,M1,counts=fields
    rL=f.scale(2,trace_pair(B,D1));QL=f.hess(f.green(rL));f.same_matrices(QL,Q1,'actual first pressure is the linear prepared response')
    FL=f.add(f.scale(-6,trace_pair(f.matmul(B,B),D1)),f.scale(-2,trace_pair(B,QL)))
    KFL=f.hess(f.green(FL));Kadv=f.hess(f.green(f.adv(U,rL)))
    comm=[[f.add(f.adv(U,QL[i][j]),f.scale(-1,Kadv[i][j])) for j in range(3)] for i in range(3)]
    pre_source=[[f.add(KFL[i][j],comm[i][j]) for j in range(3)] for i in range(3)]
    f.same_matrices(pre_source,M1,'entire first nondiffusive pressure source is prepared')
    n=[{1:z} for z in w];N=rf.outer(n,n)
    BB,DD,QQ,MM=map(rf.rm,(B,D1,Q1,pre_source));s=rf.mv(DD,n)
    W=rf.ma(rf.outer(s,n),rf.ms(Q(16,145),rf.mm(QQ,N)))
    a=rf.dot(n,rf.mv(BB,n));ln=rf.vadd(rf.mv(BB,n),rf.vs(-1,[rf.mul(a,z) for z in n]));ff=rf.vs(-1,[rf.mul(a,z) for z in s])
    LNA=rf.ma(rf.outer(ln,n),rf.outer(n,ln))
    psi=rf.ma(rf.mm(MM,N),rf.mm(QQ,LNA))
    pre=rf.add(rf.dot(s,ff),rf.pair(W,rf.ma(rf.outer(ff,n),rf.outer(s,ln),rf.ms(Q(16,145),psi))))
    nu=Q(1,65536);T=Q(16,145);delta=1/T**2;g=f.dot(w,w)
    r0,_=rf.coefficient(0,fields,T);rnu,dnu=rf.coefficient(nu,fields,T)
    require(not rf.minus(pre,r0),'prepared first return matches ALL viscosity-independent coefficient fields')
    remaining=rf.minus(rnu,pre)
    pl,pu,pe=enclose(pre,g,delta,20);rl,ru,re=enclose(remaining,g,delta,20)
    dl,du,de=enclose(dnu,g,delta,20)
    require(Q(-5204,10**8)<rl and ru<Q(-5203,10**8),'strict finite negative unprepared coefficient')
    M=Q(129,16);G1=Q(159,16);G2=Q(207,16);C=28*G1*G1;R=2*G1*G2;E0=Q(16401,512)
    bank=2*T*T*C*C*E0/nu+4*T*T*R*R*E0
    return {'initial_data':'(sin y,(1/4)sin(4z),(127/16)sin x)',
            'nu':str(nu),'T0':str(T),'delta':str(delta),'G1':str(G1),'G2':str(G2),
            'C_D':str(C),'C_v':str(R),'E0_normalized_mean':str(E0),'torus_volume_normalized':True,'additional_initial_bank':str(bank),'new_discount_lambda':str(8*M+3),
            'prepared2_interval':[str(pl),str(pu)],'remaining2_interval':[str(rl),str(ru)],
            'D2_interval':[str(dl),str(du)],'remaining_ratio_interval':[str(rl/du),str(ru/dl)],
            'remaining_coefficient_negative':ru<0,
            'source_modes':counts,'whole_history_active_payment':'OPEN',
            'interval_transfer':'analytic actual local smooth NS, not newly Lean-certified'}

if __name__=='__main__':
    print(json.dumps({'source_split':split_source(),'commutator':multiplier_identity(),
        'spatial_fixture':spatial_split_fixture(),'finite_witness':finite_prepared_part(),'new_Lean_proof':False,
        'prepared_payment':'analytic all-prefix theorem; critical active remainder unpaid'},indent=2,sort_keys=True))
