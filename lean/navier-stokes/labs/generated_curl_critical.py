"""Actual generated curl: mixed-parent price and a born self-stretching test.

Sobolev/Leray/heat bounds, integrated payments and actual local NS
intervals are analytic. Exact Fourier laws, birth coefficients and
scaling are checked here; no arbitrary-data self-history cap is proved.
"""
import json
import sympy as s
import mixed_parent_action as f
import freeflight_critical as fc


def inner(v,w):
    return s.simplify(s.expand(sum(a*w[i].get(tuple(-j for j in k),0)
                      for i,p in enumerate(v) for k,a in p.items())))


def derivative_source(u,v):
    adv=f.vadd(f.adv(u,v),f.adv(v,u))
    div=f.div(adv)
    p={k:s.expand(a/sum(j*j for j in k)) for k,a in div.items() if any(k)}
    out=f.vscale(-1,f.vadd(adv,[f.dx(p,j) for j in range(3)]))
    f.need(not f.div(out),'complete derivative of the projected source is solenoidal')
    return out,p


def datum(c):
    U=f.vadd(f.harmonic((0,1,0),(1,0,0),True),
             f.harmonic((0,0,1),(0,1,0),True),
             f.harmonic((1,0,0),(0,0,1),True))
    N,p=f.source(U)
    f.need(not p,'the reused entrance seed has zero pressure')
    return f.vadd(U,f.vscale(c,N))


def born_family():
    c=s.symbols('c',real=True)
    u=datum(c)
    f.physical(u)
    n,p=f.source(u)
    xi=f.curl(n)
    g=fc.grad(n)
    I=s.factor(inner(xi,fc.mv(g,xi)))
    D=s.expand(f.energy(xi,1))
    f.zero(I-c*c*(5*c*c+26)/64,'entire generated-source family has its exact positive self-stretching coefficient')
    f.zero(D-(3+s.Rational(81,16)*c*c+s.Rational(9,2)*c**4),
           'complete first-born curl gradient energy')
    # Recover the actual generated velocity from the same curl, mode by mode.
    reconstructed=[]
    for i in range(3):
        row={}
        for k in set().union(*(a.keys() for a in xi)):
            if not any(k):continue
            j,l=(i+1)%3,(i+2)%3
            row[k]=s.I*(k[j]*xi[l].get(k,0)-k[l]*xi[j].get(k,0))/sum(a*a for a in k)
        reconstructed.append(f.clean(row))
    f.exact(reconstructed,n,'Biot--Savart uses the same generated curl and no hidden harmonic mode')
    return {'c_polynomial':str(I),'positive_for':'every real c!=0',
            'first_born_diffusion':str(D),
            'at_c_1_over_4':str(I.subs(c,s.Rational(1,4))),
            'source_modes':len(set().union(*(a.keys() for a in n))),
            'pressure_modes':len(p),
            'scope':'N(u0) is the actual first generated velocity, not a separately prepared child'}


def actual_second_jet():
    u=datum(s.Rational(1,4))
    nu=s.symbols('nu',positive=True)
    N,p=f.source(u)
    ut=f.vadd(N,f.vscale(nu,fc.lap(u)))
    Nt,pt=derivative_source(u,ut)
    btt=f.vadd(f.vscale(nu,fc.lap(N)),Nt)
    w=f.curl(u)
    xi=f.curl(N)
    eta2=f.curl(btt)
    heat_force_t=f.vscale(nu,f.vadd(f.adv(fc.lap(w),u),
                       f.adv(w,fc.lap(u)),f.vscale(-1,f.adv(fc.lap(u),w)),
                       f.vscale(-1,f.adv(u,fc.lap(w)))))
    rhs=f.vadd(f.adv(xi,u),f.adv(w,N),f.vscale(-1,f.adv(N,w)),heat_force_t)
    lhs=f.vadd(eta2,f.adv(u,xi),f.vscale(-nu,fc.lap(xi)))
    f.exact(lhs,rhs,'full second actual NS/heat jet retains all transport and reference interactions')
    f.exact(xi,f.vadd(f.adv(w,u),f.vscale(-1,f.adv(u,w))),
            'the complete canonical NS source creates the initial curl')
    return {'b0':'0','eta0':'0','bprime0':'N(u0)',
            'bsecond0':'nu Delta N(u0)+DN(u0)[nu Delta u0+N(u0)]',
            'first_generated_work':'(3/(2sqrt(delta))) t^3 c^2(5c^2+26)/64+O(t^4)',
            'complete_pressure_modes':[len(p),len(pt)],
            'scope':'exact initial jets; uniform local PDE remainder and born interval analytic'}


def pressure_balanced_calibration():
    A,B,C=s.symbols('A B C',real=True)
    V=f.vadd(f.vscale(A,f.vadd(f.harmonic((0,0,1),(1,0,0),True),
                                f.harmonic((0,0,1),(0,1,0)))),
             f.vscale(B,f.vadd(f.harmonic((1,0,0),(0,1,0),True),
                                f.harmonic((1,0,0),(0,0,1)))),
             f.vscale(C,f.vadd(f.harmonic((0,1,0),(0,0,1),True),
                                f.harmonic((0,1,0),(1,0,0)))))
    f.physical(V)
    f.exact(f.curl(V),V,'complete arbitrary-amplitude ABC family is Beltrami')
    N,p=f.source(V)
    f.need(not any(N),'the full canonical pressure cancels the nonlinear source')
    return {'family':'all real A,B,C; unit-shell periodic ABC fields',
            'actual_global_flow':'u(t)=exp(-nu t)V equals its original heat reference',
            'generated_velocity_curl_and_bills':'b=eta=Rref=Rself=0 at every time',
            'scope':'reused explicit regular flow; this calibration does not price interacting renewals'}


def prices_and_scaling():
    t,H=s.symbols('t H',positive=True)
    f.zero(s.integrate(t**(-s.Rational(3,4)),(t,0,H))-4*H**s.Rational(1,4),
           'strong L3/2 time kernel retains its exact finite horizon factor')
    f.need(s.integrate(1/t,(t,0,H)) is s.oo,'the stronger time endpoint cannot be inserted for free')
    r=s.symbols('r',positive=True)
    gaussian=4*s.pi/(2*(4*s.pi)**s.Rational(3,2))*s.integrate(r**3*s.exp(-r*r/4),(r,0,s.oo))
    f.zero(gaussian-2/s.sqrt(s.pi),'full three-dimensional derivative heat kernel L1 norm')
    # Scale exponents under u_lambda=lambda u(lambda^2t,lambda x) on R3.
    e={'H':-2,'E':-1,'Bmax':2,'omax':2,'gradomax':3,'Fref':2}
    bstar=e['E']
    kstar=s.Rational(e['H'],4)+s.Rational(3,2)*e['E']
    first=e['Bmax']+kstar
    second=e['gradomax']+bstar+s.Rational(2,3)*e['H']+kstar/3
    third=e['Fref']+s.Rational(2,3)*e['H']+kstar/3
    f.need(first==second==third==0,'every original mixed-parent allowance is critical and scale correct')
    # Use rational exponents above; reject silent float-based certification.
    f.need(all(isinstance(q,(int,s.Integer,s.Rational)) for q in [kstar,first,second,third]),
           'scaling check is exact rational arithmetic')
    I,D,a,mu,ss=s.symbols('I D a mu ss',positive=True)
    bound=a*I*ss**4/8-mu*a*D*ss**3/3
    f.zero(bound.subs(mu,3*I*ss/(16*D))-a*I*ss**4/16,
           'the entire born prefix retains the earlier negative diffusion')
    return {'generated_velocity_bound':'Bstar=C_Pi C_S E0/(2nu)',
            'generated_curl_bulk':'Kstar=4(C_Pi C_S C_G)^1.5 nu^(-3/4) H^(1/4)[E0/(2nu)]^1.5',
            'C_G':'2/sqrt(pi)',
            'mixed_payment':'Kref=(3/2)[(M1+C_R Omega0)Kstar+(Momega1 Bstar+Fstar)H^(2/3)Kstar^(1/3)]',
            'remaining_reserve':'Jref(t)=Kref-int_0^t |Rref(s)| ds>=0 on every actual prefix',
            'remaining_OPEN':'one original Kself bounds int_0^S [Rself-(nu/2)Deta] dt before EVERY same-datum prefix',
            'candidate_to_test':'Kself=Kref (UNPROVED; not accepted as a reduction or bound)',
            'scaling_exponents':{'Bstar':bstar,'Kstar':int(kstar),'all_Kref_terms':0},
            'zero_self_price':'false on an actual generated positive-viscosity prefix; full original allowance remains possible'}


if __name__=='__main__':
    print(json.dumps({'family':born_family(),'actual_jet':actual_second_jet(),
                      'pressure_balanced_calibration':pressure_balanced_calibration(),
                      'prices':prices_and_scaling()},indent=2,sort_keys=True))
