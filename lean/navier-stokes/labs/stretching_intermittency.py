"""Full-pressure stretching and a vorticity-moment completion.

Actual local NS transfers and the continuation argument are analytic.
These exact jets do not prove an arbitrary-data history bound.
"""
import json
import sympy as s
import mixed_parent_action as f


def meanprod(a,b):
    return s.expand(sum(v*b.get(tuple(-j for j in k),0) for k,v in a.items()))


def dot(a,b):
    return f.add(*(f.times(x,y) for x,y in zip(a,b)))


def inner(a,b):
    return s.expand(sum(meanprod(x,y) for x,y in zip(a,b)))


def lap(v):
    return [{k:-sum(j*j for j in k)*a for k,a in q.items()} for q in v]


def tangent(u,v):
    adv=f.vadd(f.adv(u,v),f.adv(v,u));D=f.div(adv)
    p={k:s.expand(a/sum(j*j for j in k)) for k,a in D.items() if any(k)}
    result=f.vscale(-1,f.vadd(adv,[f.dx(p,j) for j in range(3)]))
    f.need(not f.div(result),'the complete differentiated NS source is solenoidal')
    f.need(not f.add({k:-sum(j*j for j in k)*a for k,a in p.items()},D),
           'the full generated pressure satisfies its differentiated Poisson equation')
    return result,p


def field(n):
    return f.vadd(*(f.harmonic(k,v,True) for m in range(1,2*n,2)
        for k,v in [((0,m,0),(s.Rational(1,m),0,0)),
                    ((0,0,m),(0,s.Rational(1,m),0)),
                    ((m,0,0),(0,0,s.Rational(1,m))) ]))


def pressure_vector(p,w):
    return [f.add(*(f.times(f.dx(f.dx(p,i),j),w[j]) for j in range(3))) for i in range(3)]


def first_balance(u,nu):
    N,p=f.source(u);ut=f.vadd(N,f.vscale(nu,lap(u)))
    w=f.curl(u);wt=f.curl(ut);W=f.adv(w,u)
    Wt=f.vadd(f.adv(wt,u),f.adv(w,ut));r2=dot(w,w)
    Q=inner(W,W);Q1=2*inner(W,Wt);M4=meanprod(r2,r2)
    M41=4*meanprod(r2,dot(w,wt));pressure=-2*inner(W,pressure_vector(p,w))
    cross=[f.add(*(f.times(f.dx(f.dx(u[i],j),ell),f.dx(w[j],ell))
        for j in range(3) for ell in range(3))) for i in range(3)]
    diffusionW=-4*inner(W,cross)-2*sum(inner([f.dx(a,ell) for a in W],
        [f.dx(a,ell) for a in W]) for ell in range(3))
    diffusion4=-4*sum(meanprod(r2,dot([f.dx(a,j) for a in w],
        [f.dx(a,j) for a in w])) for j in range(3))
    diffusion4-=8*sum(meanprod(dot(w,[f.dx(a,j) for a in w]),
        dot(w,[f.dx(a,j) for a in w])) for j in range(3))
    f.zero(Q1-pressure-nu*diffusionW,'the full physical pressure and mixed viscosity pay the exact stretching-vector derivative')
    f.zero(M41-4*meanprod(r2,dot(w,W))-nu*diffusion4,
           'the quartic vorticity moment retains all transport and diffusion terms')
    return {'Q':Q,'M4':M4,'pressure':pressure,'diffusionW':diffusionW,
            'Qprime':Q1,'Phi_prime':s.expand(Q1+M41/12),'pressure_modes':len(p)}


def jets(n,nu):
    u=field(n);f.physical(u);N,p=f.source(u)
    f.need(not p,'no initial pressure or external force is prepared in the cyclic datum')
    ut=f.vadd(N,f.vscale(nu,lap(u)));N1,pt=tangent(u,ut)
    utt=f.vadd(N1,f.vscale(nu,lap(ut)))
    w=f.curl(u);wt=f.curl(ut);wtt=f.curl(utt)
    W=f.adv(w,u);Wt=f.vadd(f.adv(wt,u),f.adv(w,ut))
    Wtt=f.vadd(f.adv(wtt,u),f.vscale(2,f.adv(wt,ut)),f.adv(w,utt))
    Q2=2*(inner(Wt,Wt)+inner(W,Wtt))
    r2=dot(w,w);r2t=f.scale(2,dot(w,wt));r2tt=f.scale(2,f.add(dot(wt,wt),dot(w,wtt)))
    M42=2*(meanprod(r2t,r2t)+meanprod(r2,r2tt))
    triple=f.times(f.times(f.dx(u[0],1),f.dx(u[1],2)),f.dx(u[2],0))
    expected_pt={k:-6*a/sum(j*j for j in k) for k,a in triple.items() if any(k)}
    f.need(not f.add(pt,f.scale(-1,expected_pt)),
           'the actual first generated pressure is six times the inverse Laplacian of the joint three-parent product')
    m2=s.Rational(n,2);m4=s.Rational(n*(8*n*n+1),24)
    pressure_second=-2*inner(W,pressure_vector(pt,w))
    f.zero(pressure_second+12*m2**3,'the complete generated pressure initially brakes vector stretching')
    f.zero(Q2.subs(nu,0)+12*m2**3,'all actual nonlinear vector returns match the full-pressure calculation')
    f.zero(M42.subs(nu,0)-(84*m2**3+24*m2*m4),
           'profile intermittency is retained in the full quartic moment return')
    uh=f.vscale(nu,lap(u));uhh=f.vscale(nu**2,lap(lap(u)))
    wh=f.curl(uh);whh=f.curl(uhh)
    Wh=f.vadd(f.adv(wh,u),f.adv(w,uh))
    Whh=f.vadd(f.adv(whh,u),f.vscale(2,f.adv(wh,uh)),f.adv(w,uhh))
    heat_Q2=2*(inner(Wh,Wh)+inner(W,Whh))
    r2h=f.scale(2,dot(w,wh));r2hh=f.scale(2,f.add(dot(wh,wh),dot(w,whh)))
    heat_M42=2*(meanprod(r2h,r2h)+meanprod(r2,r2hh))
    f.zero(Q2-heat_Q2-pressure_second,'the original whole-heat comparison retains every actual nonlinear and mixed viscous vector term')
    f.zero(M42-heat_M42-(84*m2**3+24*m2*m4),
           'the complete original heat comparison retains the physical quartic moment')
    first=first_balance(u,nu)
    if n==2:
        for actual,expected in [(first['Q'],3),(first['M4'],s.Rational(57,4)),
            (first['Qprime'],-60*nu),(first['Phi_prime'],-s.Rational(331,4)*nu),
            (Q2,1584*nu**2-12),(M42,6660*nu**2+150)]:
            f.zero(actual-expected,'the actual positive-viscosity second return has its exact full-field value')
        f.zero(first['Q']+first['M4']/12-s.Rational(67,16),'the initial complete reserve is positive and finite')
    return {'n':n,'derivative_kurtosis':str(m4/m2**2),'Q':str(first['Q']),
        'M4':str(first['M4']),'Phi_first':str(first['Phi_prime']),
        'Q_second':str(Q2),'M4_second':str(M42),
        'Phi_second':str(s.expand(Q2+M42/12)),
        'generated_pressure_contribution':str(pressure_second),'pressure_t_modes':len(pt)}


def unbounded_profiles():
    n,c=s.symbols('n c',positive=True);j=s.symbols('j',integer=True,positive=True)
    # The convolution of the 2n equal odd-frequency coefficients is triangular.
    count=(4*n*n+2*s.summation(j*j,(j,1,2*n-1)))/16
    m2=n/2;m4=n*(8*n*n+1)/24
    f.zero(count-m4,'the full fourth moment follows from exact pair counts, at every positive integer n')
    value=-12*m2**3+c*(84*m2**3+24*m2*m4)
    f.zero(value-n*n*(c*(8*n*n+21*n+1)-3*n)/2,
           'every fixed positive quartic coefficient has an intermittent positive return')
    for N in range(1,17):
        a={(0,0,k):s.Rational(1,2) for m in range(1,2*N,2) for k in [-m,m]}
        a2=f.times(a,a)
        f.zero(meanprod(a2,a2)-m4.subs(n,N),'independent finite Fourier counts reproduce the unbounded-family moment formula')
    # The isotropic vorticity term cancels only at c=1/12; the strain and deviatoric terms remain.
    r2,S2,g,work=s.symbols('r2 S2 g work',real=True)
    reaction=-2*work-s.Rational(2,3)*(r2/2-S2)*g+r2*g/3
    f.zero(reaction-(-2*work+s.Rational(2,3)*S2*g),'the completed physical reaction retains its entire deviatoric-pressure and strain defect')
    f.zero(-s.Rational(331,4)*400+s.Rational(1,4)*400**2-6900,
           'the uniform local positive-viscosity crossing has a strict Taylor margin')
    return {'m2':'n/2','m4':'n(8n²+1)/24','kurtosis':'(8n²+1)/(6n)',
        'Phi_c_second_inviscid':'n²[c(8n²+21n+1)-3n]/2',
        'positive_return':'for every fixed c>0, any integer n>3/(8c) suffices',
        'actual_NS_transfer':'uniform local high-Sobolev/Taylor estimates, not a closed Fourier evolution'}


def prepared(nu):
    U=field(1);N,_=f.source(U);rows={}
    for sign in [-1,1]:
        v=f.vadd(U,f.vscale(s.Rational(sign,4),N));f.physical(v)
        row=first_balance(v,nu)
        for actual,expected in [(f.energy(v),s.Rational(99,64)),
            (f.energy(v,1),s.Rational(51,32)),(row['Q'],s.Rational(3033,4096)),
            (row['M4'],s.Rational(13293,4096))]:
            f.zero(actual-expected,'the prepared phases have identical energy, enstrophy and complete initial reserve')
        f.zero(row['pressure']+sign*s.Rational(177,512),'a prepared shared phase can reverse the entire actual pressure work')
        f.zero(row['diffusionW']+s.Rational(1509,512),'the opposite phases retain the same complete viscous vector production')
        f.zero(row['Phi_prime']+sign/s.Integer(32)+s.Rational(8467,2048)*nu,
               'the complete physical reserve production includes viscosity for both phases')
        rows[str(sign)]={k:str(v) for k,v in row.items()}
    return rows


if __name__=='__main__':
    nu=s.symbols('nu',positive=True)
    print(json.dumps({'reserve':'Phi_c=int(|S omega|²+c|omega|⁴), c>=0, over the complete actual fluid',
        'cyclic_full_jets':[jets(n,nu) for n in [1,2]],'unbounded_family':unbounded_profiles(),
        'prepared_phases':prepared(nu),
        'actual_empty_pressure_crossing':'f=sin(x)+sin(3x)/3; every prescribed nu,H admits sufficiently large finite lambda with Phi(u_lambda(400nu/lambda²))>Phi(u_lambda(0)), after an initial decline',
        'continuation_consumer':'an ORIGINAL cap Q<=K implies sqrt(Z(t))<=sqrt(Z0)+H sqrt(K), hence the existing order-one consumers on both domains',
        'unpaid':'full later signed pressure and mixed diffusion, at arbitrary geometry and scales; finite original allowance remains possible',
        'classification':'analytic actual local unforced NS transfers with exact full Fourier jets, not a numerical trajectory or new Lean theorem',
        'global_status':'arbitrary-data original-history bound and global regularity on R3/T3 remain OPEN'},indent=2,sort_keys=True))
