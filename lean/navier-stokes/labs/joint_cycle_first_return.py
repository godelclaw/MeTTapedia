"""Exact finite-normalization first-return enclosure, keeping the whole bill.

Scalar dictionaries hold finite Fourier coefficients at powers of m^-1,
where m^2=L+|curl U|^2. This is exact algebra, not a mode evolution.
"""
import json
from fractions import Fraction as Q
import pressure_history_source as f
from joint_direction_pressure_defect import harmonic,trace_pair
from cyclic_pressure_history import velocity_time_jets

def require(ok,label):
    if not ok:raise ArithmeticError(label)
def rf(v):return {0:v} if v else {}
def add(*a):
    keys=set().union(*(v for v in a))
    return {k:z for k in keys if (z:=f.add(*(v.get(k,{}) for v in a)))}
def scale(c,a):return {k:z for k,v in a.items() if (z:=f.scale(c,v))}
def mul(a,b):
    out={}
    for i,x in a.items():
        for j,y in b.items():out[i+j]=f.add(out.get(i+j,{}),f.mul(x,y))
    return {k:v for k,v in out.items() if v}
def dot(a,b):return add(*(mul(x,y) for x,y in zip(a,b)))
def pair(a,b):return dot([v for row in a for v in row],[v for row in b for v in row])
def outer(a,b):return [[mul(x,y) for y in b] for x in a]
def vadd(*v):return [add(*(u[i] for u in v)) for i in range(3)]
def vs(c,v):return [scale(c,z) for z in v]
def ma(*m):return [[add(*(z[i][j] for z in m)) for j in range(3)] for i in range(3)]
def ms(c,m):return [[scale(c,z) for z in row] for row in m]
def mv(m,v):return [dot(row,v) for row in m]
def mm(a,b):return [[add(*(mul(a[i][k],b[k][j]) for k in range(3))) for j in range(3)] for i in range(3)]
def rm(m):return [[rf(v) for v in row] for row in m]
def dv(v,j,g):return [der(z,j,g) for z in v]
def dm(m,j,g):return [[der(z,j,g) for z in row] for row in m]
def der(a,j,g):
    out={}
    for k,v in a.items():
        out[k]=f.add(out.get(k,{}),f.diff(v,j))
        if k:out[k+2]=f.add(out.get(k+2,{}),f.scale(Q(-k,2),f.mul(v,f.diff(g,j))))
    return {k:v for k,v in out.items() if v}
def avg(v):
    z=v.get(f.ORIGIN,f.ZERO);require(z.y==0,'real spatial mean')
    return Q(str(z.x))
def norm(v):
    return sum((abs(Q(str(z.x)))+abs(Q(str(z.y))) for z in v.values()),Q(0))
def minus(a,b):return add(a,scale(-1,b))

def original_fields():
    amps=(1,10,50);U=[f.scale(a,harmonic(k)) for a,k in zip(amps,[(0,1,0),(0,0,1),(1,0,0)])]
    B,w=f.jac(U),f.curl(U);jets,press=velocity_time_jets(U,1,2)
    N=[f.add(jets[1][i],f.scale(-1,f.lap(U[i]))) for i in range(3)]
    D1=f.jac(N);r1=f.scale(2,trace_pair(B,D1));P1=f.green(r1);H1=f.hess(P1)
    f.equal(P1,press[1],'complete actual positive-viscosity pressure first derivative')
    tensor2=[[f.add(f.mul(jets[2][i],U[j]),f.scale(2,f.mul(jets[1][i],jets[1][j])),f.mul(U[i],jets[2][j])) for j in range(3)] for i in range(3)]
    P2=f.tensor_pressure(tensor2);H2=f.hess(P2)
    M1=[[f.add(H2[i][j],f.adv(U,H1[i][j]),f.scale(-1,f.lap(H1[i][j])),f.scale(3,H1[i][j])) for j in range(3)] for i in range(3)]
    Kadv=f.hess(f.green(f.adv(U,r1)))
    comm=[[f.add(f.adv(U,H1[i][j]),f.scale(-1,Kadv[i][j])) for j in range(3)] for i in range(3)]
    Fdelta1=f.add(f.scale(-6,trace_pair(f.matmul(B,B),D1)),f.scale(-2,trace_pair(B,H1)),
                  f.scale(-4,f.add(*(trace_pair([[f.diff(z,j) for z in row] for row in B],
                                               [[f.diff(z,j) for z in row] for row in D1]) for j in range(3)))))
    KF=f.hess(f.green(Fdelta1))
    f.same_matrices(M1,[[f.add(KF[i][j],comm[i][j]) for j in range(3)] for i in range(3)],
                    'complete source agrees with canonical pressure plus its transport commutator')
    comm_norm=avg(f.add(*(f.mul(z,z) for row in comm for z in row)))
    require(comm_norm>0,'the actual pressure transport commutator is nonzero')
    return U,B,w,D1,H1,M1,{'first_pressure_outputs':len(P1),'second_pressure_outputs':len(P2),
                          'nonlinear_outputs':[len(v) for v in N],'commutator_squared_norm':str(comm_norm)}

def coefficient(nu,fields,T=Q(1,52)):
    U,B,w,D1,Q1,M1,_=fields;g=f.dot(w,w)
    n=[{1:z} for z in w];nmat=outer(n,n);B,D1,Q1,M1=map(rm,(B,D1,Q1,M1))
    s=mv(D1,n);p=mm(Q1,nmat);R=outer(s,n);W=ma(R,ms(T,p))
    dn=[dv(n,j,g) for j in range(3)]
    dw=[[f.diff(z,j) for z in w] for j in range(3)]
    wd=[f.dot(w,z) for z in dw]
    vv=f.add(*(f.dot(z,z) for z in dw));ww=f.add(*(f.mul(z,z) for z in wd))
    v=[]
    for i in range(3):
        v.append({3:f.scale(nu,f.add(f.scale(2,f.add(*(f.mul(dw[j][i],wd[j]) for j in range(3)))),f.mul(w[i],vv))),5:f.scale(-3*nu,f.mul(w[i],ww))})
    a=dot(n,mv(B,n));Ln=vadd(mv(B,n),vs(-1,[mul(a,z) for z in n]),v)
    ff=vadd(vs(-1,[mul(a,z) for z in s]),mv(D1,v),vs(-2*nu,vadd(*(mv(dm(D1,j,g),dn[j]) for j in range(3)))))
    LN=ma(outer(Ln,n),outer(n,Ln),ms(-2*nu,ma(*(outer(z,z) for z in dn))))
    ds=[dv(s,j,g) for j in range(3)]
    rest=ma(mm(M1,nmat),mm(Q1,LN),ms(-2*nu,ma(*(mm(dm(Q1,j,g),dm(nmat,j,g)) for j in range(3)))))
    source=ma(outer(ff,n),outer(s,Ln),ms(-2*nu,ma(*(outer(ds[j],dn[j]) for j in range(3)))),ms(T,rest))
    rho=add(dot(s,ff),pair(W,source))
    diss=add(scale(nu,add(*(dot(z,z) for z in ds))),scale(nu,add(*(pair(dm(W,j,g),dm(W,j,g)) for j in range(3)))),scale(T/2,pair(p,p)))
    for z in (rho,diss):require(all(k in (2,4,6,8) for k in z),'only the claimed even inverse powers occur')
    return rho,diss

def bound(E,V,L):
    require(2 not in E,'no inv-m-squared inviscid coefficient')
    G=Q(2601)
    center=avg(E.get(4,{}))
    error=2*G*norm(E.get(4,{}))/L
    error+=sum((norm(v)/L**(k//2-2) for k,v in E.items() if k>4),Q(0))
    error+=sum((norm(v)/L**(k//2) for k,v in V.items()),Q(0))
    return center-error,center+error,error

def main():
    fields=original_fields();rhoE,dissE=coefficient(0,fields);rho1,diss1=coefficient(1,fields)
    rhoV,dissV=minus(rho1,rhoE),minus(diss1,dissE)
    U,B,w,D1,Q1,M1,_=fields;T=Q(1,52)
    p,q,bw=f.matvec(D1,w),f.matvec(Q1,w),f.matvec(B,w)
    bb,g=f.dot(w,bw),f.dot(w,w)
    m=[f.add(x,y) for x,y in zip(f.matvec(M1,w),f.matvec(Q1,bw))]
    PA=f.add(f.scale(2,f.mul(bb,f.dot(p,q))),f.mul(g,f.dot(p,m)))
    PB=f.add(f.mul(bb,f.dot(q,q)),f.mul(g,f.dot(q,m)))
    y=[f.add(x,f.scale(T,z)) for x,z in zip(p,q)]
    f.equal(rhoE[4],f.add(f.scale(T,PA),f.scale(T*T,PB)),
            'full finite coefficient agrees with the common symbolic pressure correlation')
    f.equal(rhoE[6],f.scale(-2,f.mul(f.mul(bb,g),f.dot(y,y))),
            'all higher nonlinear normalization is retained')
    # Affine viscosity is checked at another positive value, not presumed.
    rho2,diss2=coefficient(2,fields)
    for label,a,b in [('rho',rho2,add(rhoE,scale(2,rhoV))),('Diss',diss2,add(dissE,scale(2,dissV)))]:
        require(not minus(a,b),'complete '+label+' source affine in positive viscosity')
    a,b,c=map(Q,(1,10,50));v=(a*b*c)**2;s4=a**4+b**4+c**4;s22=a*a*b*b+b*b*c*c+c*c*a*a
    cr=Q(5,24)*v*(s4-3*s22)/52;cd=v*(11*s4+14*s22)/32/52
    require(avg(rhoE[4])==cr,'complete rational source matches general symbolic formula')
    require(avg(dissE[4])==cd,'complete rational pressure square matches general formula')
    require(avg(rhoV[2])==-(a**4*b*b+b**4*c*c+c**4*a*a)/8,'mixed diffusion leading coefficient')
    L=2**25
    rl,ru,re=bound(rhoE,rhoV,Q(L));dl,du,de=bound(dissE,dissV,Q(L))
    require(rl>0 and 2*rl>du and 3*ru<2*dl,'strict finite complete-source price enclosure')
    require(Q(503,1000)<rl/du and ru/dl<Q(511,1000),'readable rational ratio bounds')
    A=L*L
    print(json.dumps({'shape':[1,10,50],'nu':'1/'+str(A),'L':str(L),
        'amplitude_A':1,'prescribed_horizon_H':1,'T0':'1/52','delta':str(L),
        'equivalent_unit_viscosity_data':{'amplitude_A':str(A),'H':'1/'+str(A),'T0':'1/'+str(52*A),'delta':str(L*A*A)},
        'actual_time_coefficient_scaling':'primary witness: enclosed values=L^2 rho2,L^2 Diss2;unit-viscosity version scales both by A^5',
        'scaled_rho_interval':[str(rl),str(ru)],'scaled_Diss_interval':[str(dl),str(du)],
        'scaling_of_enclosed_values':'L^2 times primary-witness Taylor t^2 coefficients',
        'ratio_interval':[str(rl/du),str(ru/dl)],'rho_error':str(re),'Diss_error':str(de),
        'readable_ratio_bounds':['503/1000','511/1000'],
        'whole_spatial_bill':'Diss2/2<rho2<2Diss2/3, strictly;positive viscosity and every source retained',
        'source_modes':fields[-1],
        'RF_coefficient_norms':{'rho_E':{str(k):str(norm(v)) for k,v in rhoE.items()},'rho_visc':{str(k):str(norm(v)) for k,v in rhoV.items()},'Diss_E':{str(k):str(norm(v)) for k,v in dissE.items()},'Diss_visc':{str(k):str(norm(v)) for k,v in dissV.items()}},
        'half_free_price_refuted':True,'full_original_data_JD8_refuted':False,
        'actual_solution_transfer':'analytic local smooth NS and Taylor continuity; no mode truncation evolution',
        'complete_history_payment':'OPEN','new_Lean_proof':False},indent=2,sort_keys=True))
if __name__=='__main__':main()
