#!/usr/bin/env python3
"""A signed NS forecast stock and complete-age residual certificates.

For A_u=nu(-Delta)+Pi(u.grad), f_s=exp(-s A_u)u and
 C_u(f)=-2<Lambda f,Pi(u.grad f)>, define
 G=M+(1/2)integral C_u(f_s)=M/2+nu integral ||Lambda^1.5 f_s||2^2.
Hence M/2<=G<=M+||u||inf E/(2nu), on R3 and the mean-zero torus.
Its derivative retains all advector/receiver sensitivities and full pressure.
The original-data price for its complete actual NS history remains OPEN.
These all-state functional statements are analytic, not Lean-certified.

Finite Galerkin/Krylov approximants below evolve ONLY auxiliary linear
forecasts and their sensitivities. Every full PDE residual, including
out-of-space modes, is retained. Exact rational covariance/Lyapunov
identities integrate the finite models over ALL ages. Energy error bounds
then enclose the true infinite-forecast stock and physical derivative.
Stable negative finite-model predictions alone do not certify a PDE sign.

A genuine3D eight-mode datum has positive critical production. At nu=1
its complete forecast derivative is rigorously negative. At nu=1/32 the
actual critical norm initially grows; the tested certificate contains0
and is explicitly inconclusive. No arbitrary-data payment, closed NS
mode evolution or infinite-time NS trajectory is inferred.

The method uses classical residual energy bounds and finite linear-system
Gramians. All finite matrix solves are checked by independent exact
identities. The functional/PDE conversion remains analytic, not a kernel
certificate or a claim of a new regularity theorem.
Residual-certification background: Grepl--Patera,
doi:10.1051/m2an:2005006; Lyapunov/Gramian integration is standard
linear-systems analysis. The physical error bounds are derived here.
"""
import json
from functools import lru_cache
from math import isqrt

import sympy as s
from flint import fmpq, fmpq_mat
import pressure_history_source as f
import frozen_transport_reserve as fr


def require(ok,label):
    if not ok:raise ArithmeticError(label)


def solve(M,b):
    convert=lambda A:fmpq_mat([[fmpq(str(x)) for x in row] for row in A.tolist()])
    out=convert(M).solve(convert(b))
    X=s.Matrix(out.nrows(),out.ncols(),lambda i,j:s.Rational(str(out[i,j])))
    require(M*X==b,'independent exact linear-solve identity')
    return X


def pair(a,b,power=0):
    require(power%2==0,'rational even-order matrix inner product')
    value=s.Integer(0)
    for k in fr.modes(a)&fr.modes(b):
        aa,bb=fr.coef(a,k),fr.coef(b,k)
        re=sum(s.Rational(x.x*y.x+x.y*y.y) for x,y in zip(aa,bb))
        value+=s.Rational(sum(x*x for x in k))**(power//2)*re
    return value


def gram(v,w,power=0):return s.Matrix(len(v),len(w),lambda i,j:pair(v[i],w[j],power))


def lyapunov(G,R):
    n=G.rows;A=s.zeros(n*n)
    for i in range(n):
        for j in range(n):
            for k in range(n):
                A[i*n+j,k*n+j]+=G[i,k]
                A[i*n+j,i*n+k]+=G[j,k]
    column=solve(A,s.Matrix(n*n,1,list(R)));Y=s.Matrix(n,n,list(column))
    require(G*Y+Y*G.T==R,'whole infinite-age covariance identity')
    return Y


def positive_definite(M):
    require(M==M.T,'real symmetric physical energy matrix')
    require(all(M[:j,:j].det()>0 for j in range(1,M.rows+1)),
            'exact positive energy form, not numerical eigenvalues')


def linear(v,c):return fr.add(*(fr.scale(c[j],v[j]) for j in range(len(v))))


def sqrt_interval(value,bits=40):
    value=s.Rational(value);require(value>=0,'nonnegative exact square root')
    den=2**bits;num=int(value.p);div=int(value.q)
    n=isqrt(num*den*den//div)
    require(n*n*div<=num*den*den<(n+1)*(n+1)*div,'integer-square root enclosure')
    return s.Rational(n,den),s.Rational(n+1,den)


@lru_cache(None)
def squarefree(radius):
    outside=inside=1
    for prime,exponent in s.factorint(radius).items():
        outside*=int(prime)**(exponent//2);inside*=int(prime)**(exponent%2)
    require(outside*outside*inside==radius,'exact radical normalization')
    return outside,inside


def profile_pair(a,b,W,power=1):
    """Integral of the exact physical test pairing, including every parent."""
    out={}
    for i in range(len(a)):
        for j in range(len(b)):
            if not W[i,j]:continue
            for k in fr.modes(a[i])&fr.modes(b[j]):
                aa,bb=fr.coef(a[i],k),fr.coef(b[j],k)
                re=sum(s.Rational(x.x*y.x+x.y*y.y) for x,y in zip(aa,bb))
                radius=sum(x*x for x in k);factor,root=squarefree(radius)
                coefficient=W[i,j]*re*factor*radius**((power-1)//2)
                out[root]=out.get(root,0)+coefficient
    return {root:s.Rational(value) for root,value in out.items() if value}


def profile_add(*profiles):
    out={}
    for p in profiles:
        for root,value in p.items():out[root]=out.get(root,0)+value
    return {root:s.Rational(value) for root,value in out.items() if value}


def profile_scale(a,p):return {root:a*value for root,value in p.items() if a*value}


def enclosure(profile):
    lo=hi=s.Integer(0)
    for root,value in profile.items():
        lower,upper=sqrt_interval(root)
        lo+=value*(lower if value>=0 else upper)
        hi+=value*(upper if value>=0 else lower)
    return lo,hi


def infinity_upper(u):
    # Complex coefficient triangle bound, then the spatial vector norm.
    components=[sum(s.Rational(abs(z.x)+abs(z.y)) for z in row.values()) for row in u]
    return sqrt_interval(sum(x*x for x in components))[1]


def datum():
    return fr.h.waves([((1,0,0),(0,1,0),False),((0,1,0),(0,0,-1),False),
                       ((1,1,0),(0,0,1),False),((0,0,1),(1,0,0),False)])


def case(nu,dimension=4):
    require(dimension>=2,'the full initial sensitivity is retained in the basis')
    u=datum();all_v,pressures=fr.forecast_jets(u,nu,dimension);h=all_v[1]
    N,P=fr.c.nonlinear(u)
    fr.equal(h,fr.add(fr.scale(nu,fr.lap(u)),N),'the actual full unforced NS direction')
    require(len(fr.modes(N))==20 and len(P)==4 and s.Matrix(list(fr.modes(u))).rank()==3,
            'genuine3D full-source datum')
    require(all(sum(x*x for x in k)>=1 for z in all_v for k in fr.modes(z)),
            'the actual normalized mean-zero torus spectral gap')
    v=all_v[:dimension];Av=[fr.scale(-1,z) for z in all_v[1:dimension+1]]
    Bu=[fr.add(fr.scale(nu,fr.lap(v[i])),fr.scale(-1,all_v[i+1])) for i in range(dimension)]
    Bh=[fr.transport(h,z)[0] for z in v]
    M=gram(v,v);Z=gram(v,v,2);positive_definite(M);positive_definite(Z)
    G=solve(M,gram(v,Av));H=solve(M,gram(v,Bh))
    require(G.T*M+M*G==2*nu*Z,'stable full-pressure finite forecast, including transport skewness')
    bc=s.zeros(dimension,1);bc[0]=1;bd=s.zeros(dimension,1);bd[1]=1
    Y=lyapunov(G,bc*bc.T)
    X=lyapunov(G,bc*bd.T-Y*H.T)
    D=lyapunov(G,bd*bd.T-H*X-X.T*H.T)
    require(X!=s.zeros(dimension),'the shared forecast/sensitivity covariance is retained')
    Yblock=Y.row_join(X).col_join(X.T.row_join(D))
    Gb=G.row_join(s.zeros(dimension)).col_join(H.row_join(G));initial=bc.col_join(bd)
    require(Gb*Yblock+Yblock*Gb.T==initial*initial.T,'all-age joint sensitivity covariance')
    WA=[fr.add(Av[i],fr.scale(-1,linear(v,G[:,i]))) for i in range(dimension)]
    WH=[fr.add(Bh[i],fr.scale(-1,linear(v,H[:,i]))) for i in range(dimension)]
    require(gram(v,WA)==s.zeros(dimension),'zero energy work of the residual is checked, not mistaken for zero residual')
    require(gram(v,WH)==s.zeros(dimension),'full adjoint-parent residual orthogonality')
    Jf=s.trace(gram(WA,WA,-2)*Y)
    Jg=s.trace(gram(WH+WA,WH+WA,-2)*Yblock)
    require(Jf>0 and Jg>0,'all out-of-space residuals are retained')
    E=pair(u,u);If=E/(2*nu);Ie=Jf/nu**2
    require(2*nu*s.trace(Z*Y)==E,'the entire finite forecast gradient cost')
    Umax,Hmax=infinity_upper(u),infinity_upper(h)
    Ig=pair(h,h)/nu+Hmax**2*E/(2*nu**3)
    Ierr=2*Hmax**2*Jf/nu**4+2*Jg/nu**2
    IG=s.trace(Z*D);require(IG>=0,'complete sensitivity gradient observation')
    Cint=profile_scale(-2,profile_pair(v,Bu,Y))
    Dint=profile_scale(-2,profile_add(profile_pair(v,Bh,Y),profile_pair(v,Bu,X+X.T)))
    M0=profile_pair([u],[u],s.ones(1));actual_rate=profile_scale(2,profile_pair([u],[h],s.ones(1)))
    value=enclosure(profile_add(M0,profile_scale(s.Rational(1,2),Cint)))
    rate=enclosure(profile_add(actual_rate,profile_scale(s.Rational(1,2),Dint)))
    # Independent critical residual-work identity over the ENTIRE finite history.
    Lint=profile_pair(v,v,Y,3);work=profile_pair(v,WA,Y)
    require(not profile_add(Cint,profile_scale(-2*nu,Lint),M0,profile_scale(2,work)),
            'critical residual work is retained, despite zero kinetic residual work')
    error=2*Umax*sqrt_interval(Ie*If)[1]
    rate_error=2*Hmax*sqrt_interval(Ie*If)[1]+Umax*(2*sqrt_interval(Ierr*If)[1]
                 +sqrt_interval(Ie*Ig)[1]+sqrt_interval(Ie*IG)[1])
    raw_value=(value[0]-error,value[1]+error)
    mlo,mhi=enclosure(M0)
    original_cap=(mlo/2,mhi+Umax*E/(2*nu))
    certified_value=(max(raw_value[0],original_cap[0]),min(raw_value[1],original_cap[1]))
    certified_rate=(rate[0]-rate_error,rate[1]+rate_error)
    initial_rate=enclosure(actual_rate)
    if nu==1:
        require(certified_value[0]>2 and certified_value[1]<s.Rational(13,5),
                'nontrivial complete-forecast stock enclosure')
        require(certified_rate[0]>-11 and certified_rate[1]<-s.Rational(9,10),
                'true whole-forecast physical derivative is negative')
    else:
        require(nu==s.Rational(1,32) and initial_rate[0]>0,'actual critical norm initially grows')
        require(certified_rate[0]<0<certified_rate[1],'the hard-regime derivative is not certified by its negative model')
    n_union=set().union(*(fr.modes(z) for z in v));outs=set().union(*(fr.modes(z) for z in WA))-n_union
    require(outs,'omitted source modes are explicitly charged')
    # The physical doubling keeps the full same problem. Its refined lattice
    # gap scales too; dropping that factor would merely weaken the certificate.
    T=s.diag(*[2*4**j for j in range(dimension)]);Ti=T.inv()
    G2=4*Ti*G*T;H2=16*Ti*H*T
    Y2=Ti*Y*Ti;X2=4*Ti*X*Ti;D2=16*Ti*D*Ti
    require(G2*Y2+Y2*G2.T==bc*bc.T,'full forecast covariance doubles with time and frequency')
    require(G2*X2+X2*G2.T==bc*bd.T-Y2*H2.T,'shared sensitivity choices survive physical doubling')
    require(G2*D2+D2*G2.T==bd*bd.T-H2*X2-X2.T*H2.T,'the complete current derivative remains under rescaling')
    # Short rational enclosures for readable output; all checks above used exact arithmetic.
    outward=lambda x:[str(s.floor(x[0]*1000)/1000),str(s.ceiling(x[1]*1000)/1000)]
    return dict(nu=str(nu),dimension=dimension,retained_frequency_union=len(n_union),
                outside_residual_modes=len(outs),original_full_source_modes=20,original_pressure_modes=4,
                all_ages_integrated=True,full_PDE_residuals_charged=True,
                finite_model_value=outward(value),finite_model_rate=outward(rate),
                complete_value_certificate=outward(certified_value),complete_rate_certificate=outward(certified_rate),
                stock_certificate_only_original_cap=bool(certified_value==original_cap),
                covariance_doubling_checked=True,
                actual_initial_critical_rate=outward(initial_rate),
                negative_whole_rate_certified=bool(certified_rate[1]<0),
                arbitrary_history_price_proved=False,new_Lean_certification=False,
                exact_residual_energy_work='0',critical_residual_work_omitted=False,
                scope='auxiliary linear forecast and sensitivity; actual NS consequences local and analytic')


def analytic_identities():
    E,nu,U,J=s.symbols('E nu U J',positive=True)
    error=U*s.sqrt(J/nu**2)*(2*s.sqrt(E/(2*nu)))
    require(s.simplify(error-s.sqrt(2)*U*s.sqrt(E*J)/nu**s.Rational(3,2))==0,
            'all-age residual stock-error coefficient')
    M,L,C,D=s.symbols('M L C D',real=True)
    # Differentiate the entire signed forecast, not only a forecast-age germ.
    direct=(C-2*nu*L)+(-C+D)/2
    require(s.expand(direct+2*nu*L-(C+D)/2)==0,'complete signed stock bill')
    return dict(stock='G=M+(1/2)integral C=M/2+nu integral L_f',
                coercivity='G>=M/2>=0',initial_cap='G0<=M0+||u0||inf E0/(2nu)',
                actual_law='Gprime+2nu L=(Pcrit+integral D_s)/2',
                sufficient_open_price='integral[(Pcrit+integral D_s)/2]<=K0+(2-delta)nu integral L, K0 original',
                residual_value_error='sqrt(2)||u||inf sqrt(E Jf)/nu^(3/2)',
                new_Lean_certification=False,all_data_original_price=False,
                covariance_systems_are_actual_NS=False,closed_Galerkin_NS_used=False)


def main():
    print(json.dumps(dict(analytic=analytic_identities(),cases=[case(s.Integer(1)),case(s.Rational(1,32))],
        scope=dict(infinite_forecast_certificate='analytic residual-energy theorem plus exact finite covariance identities',
                   full_original_R3_T3_goal='OPEN',same_datum_all_prefix_history_paid=False,
                   physical_low_viscosity_rate_inferred_from_finite_model=False,
                   actual_NS_blowup_constructed=False,new_Lean_declarations=0,new_axioms=0)),indent=2,sort_keys=True))


if __name__=='__main__':main()
