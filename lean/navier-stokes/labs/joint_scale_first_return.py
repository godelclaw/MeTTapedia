"""Exact unequal-scale first-return enclosure, keeping the whole bill.

Scalar dictionaries hold finite Fourier coefficients at powers of m^-1,
where m^2=delta+|curl U|^2. A binomial enclosure includes the full infinite
tail. Transfer to an actual short-time NS interval is analytic, not Lean.
"""
import json
from fractions import Fraction as Q
import pressure_history_source as f
from joint_direction_pressure_defect import harmonic,trace_pair
from cyclic_pressure_history import velocity_time_jets

def require(ok,label):
    if not ok:raise ArithmeticError(label)
from joint_cycle_first_return import coefficient,avg,norm

def original_fields():
    amps=(Q(1),Q(1,4),Q(127,16));wave=(1,1,4);ksq=sum(k*k for k in wave);U=[f.scale(a,harmonic(k)) for a,k in zip(amps,[(0,1,0),(0,0,4),(1,0,0)])]
    B,w=f.jac(U),f.curl(U);jets,press=velocity_time_jets(U,1,2)
    N=[f.add(jets[1][i],f.scale(-1,f.lap(U[i]))) for i in range(3)]
    D1=f.jac(N);r1=f.scale(2,trace_pair(B,D1));P1=f.green(r1);H1=f.hess(P1)
    f.equal(P1,press[1],'complete actual positive-viscosity pressure first derivative')
    tensor2=[[f.add(f.mul(jets[2][i],U[j]),f.scale(2,f.mul(jets[1][i],jets[1][j])),f.mul(U[i],jets[2][j])) for j in range(3)] for i in range(3)]
    P2=f.tensor_pressure(tensor2);H2=f.hess(P2)
    M1=[[f.add(H2[i][j],f.adv(U,H1[i][j]),f.scale(-1,f.lap(H1[i][j])),f.scale(ksq,H1[i][j])) for j in range(3)] for i in range(3)]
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

def scalar_pair(a,b):
    z=sum((v*b.get(tuple(-j for j in k),f.ZERO) for k,v in a.items()),f.ZERO)
    require(z.y==0,'real constant Fourier coefficient')
    return Q(str(z.x))

def enclose(values,g,delta,degree):
    G=Q(129,16)**2;center=delta+G/2;radius=G/(2*delta+G)
    r=f.scale(1/center,f.add(g,{f.ORIGIN:f.QQ_I(-G/2)}))
    require(norm(r)==radius,'uniform exact Fourier radius')
    powers={0:{f.ORIGIN:f.QQ_I(1)}}
    for j in range(1,degree+1):powers[j]=f.mul(powers[j-1],r)
    estimate=error=Q(0)
    import math
    for k,P in values.items():
        i=k//2
        estimate+=sum(((-1)**j*math.comb(i+j-1,j)*scalar_pair(P,powers[j]) for j in range(degree+1)),Q(0))/center**i
        tail=(1-radius)**(-i)-sum((math.comb(i+j-1,j)*radius**j for j in range(degree+1)),Q(0))
        require(tail>=0,'nonnegative binomial remainder')
        error+=norm(P)*tail/center**i
    return estimate-error,estimate+error,error

def main():
    fields=original_fields();U,B,w,D1,Q1,M1,counts=fields
    mixed=f.add(*(trace_pair([[f.diff(z,j) for z in row] for row in B],
                            [[f.diff(z,j) for z in row] for row in D1]) for j in range(3)))
    f.equal(mixed,{},'the full pressure-source coefficient is independent of viscosity')
    nu=Q(1,2**16);T=Q(16,145);delta=1/T**2;g=f.dot(w,w)
    rho,diss=coefficient(nu,fields,T)
    a,b,c=Q(1),Q(1,4),Q(127,16)
    require(a*a+(4*b)**2+c*c==Q(129,16)**2,'original Frobenius gradient norm and clock')
    r0,d0=coefficient(0,fields,T);pa=avg(r0[4])/T;gg=avg(d0[4])/T
    require(pa/gg==Q(1376897400110,356768320293),
            'complete rational first return agrees with the independent symbolic scale family')
    degree=20
    rl,ru,re=enclose(rho,g,delta,degree);dl,du,de=enclose(diss,g,delta,degree)
    require(dl>0,'observed dissipation coefficient positive')
    require(Q(423,100)<rl/du and ru/dl<Q(424,100),'strict finite unequal-scale price obstruction')
    print(json.dumps({'initial_data':'(sin y,(1/4)sin(4z),(127/16)sin x)',
        'nu':str(nu),'H':1,'M0':'129/16','T0':str(T),'delta':str(delta),'leading_pressure_ratio':str(pa/gg),
        'rho2_interval':[str(rl),str(ru)],'D2_interval':[str(dl),str(du)],
        'ratio_interval':[str(rl/du),str(ru/dl)],'rho_error':str(re),'Diss_error':str(de),
        'binomial_degree':degree,'source_modes':counts,
        'readable_ratio_interval':['423/100','424/100'],
        'rho2_greater_than_D2':rl>du,
        'rho2_greater_than_half_D2':2*rl>du,
        'scope':'full finite positive-viscosity initial coefficients;actual short-time transfer analytic;not a reached old equal-frequency state',
        'JD8_with_original_allowance':'OPEN'},indent=2,sort_keys=True))
if __name__=='__main__':main()
