"""Exact tests of a normalized strain ratio and its viscous defect.

The local NS histories and uniform short-time comparison are analytic.
This tests a pointwise observer, not the open generated-history payment.
All Fourier sources and canonical pressures below are complete.
"""
import json
import sympy as s
import mixed_parent_action as f
import freeflight_critical as fc
from generated_curl_critical import datum


def scalar(k, sine=False):
    neg=tuple(-j for j in k)
    return {k:1/(2*s.I) if sine else s.Rational(1,2),
            neg:-1/(2*s.I) if sine else s.Rational(1,2)}


def family(n, delta_squared=s.Integer(3)):
    a=s.Rational(1,100)
    sig=1+delta_squared
    K=-(2*sig+3)/(2*sig-3)
    sx=scalar((1,0,0),True)
    psi=f.add(f.times(sx,scalar((0,0,1),True)),
        f.scale(a/(n*n),f.times(scalar((n,0,0),True),scalar((0,0,n),True))),
        f.scale(-a/(4*n*n),f.times(scalar((2*n,0,0),True),scalar((0,0,2*n),True))))
    fx=f.scale(s.Rational(1,3)/n,f.add(scalar((n,0,0)),f.scale(-1,scalar((2*n,0,0)))))
    gz=f.scale(s.Rational(1,3)/n,f.add(scalar((0,0,n)),f.scale(-1,scalar((0,0,2*n)))))
    cubic=f.scale(K/n,f.times(f.add({(0,0,0):s.Integer(1)},
        f.scale(-1,scalar((n,0,0)))),scalar((0,0,n),True)))
    return [f.add(f.scale(-1,f.dx(psi,2)),gz),
            f.add(sx,f.scale(-1,gz),cubic),f.add(f.dx(psi,0),fx)]


def observation(u, delta_squared=s.Integer(3)):
    G=fc.grad(u);w=f.curl(u);z=fc.mv(G,w)
    G0=fc.origin_matrix(G);w0=fc.point(w);z0=fc.point(z)
    sig=delta_squared+w0.dot(w0)
    Q=z0.dot(z0)/sig**s.Rational(3,2)
    wj=[fc.point([f.dx(a,j) for a in w]) for j in range(3)]
    zj=[fc.point([f.dx(a,j) for a in z]) for j in range(3)]
    sj=[2*w0.dot(v) for v in wj]
    grad=s.Matrix([s.simplify(2*z0.dot(zj[j])/sig**s.Rational(3,2)-3*Q*sj[j]/(2*sig)) for j in range(3)])
    Hess=s.zeros(3)
    for j in range(3):
        for k in range(3):
            wjk=fc.point([f.dx(f.dx(a,j),k) for a in w])
            zjk=fc.point([f.dx(f.dx(a,j),k) for a in z])
            sjk=2*(wj[j].dot(wj[k])+w0.dot(wjk))
            Hess[j,k]=s.simplify(2*(zj[j].dot(zj[k])+z0.dot(zjk))/sig**s.Rational(3,2)
                -3*(z0.dot(zj[j])*sj[k]+z0.dot(zj[k])*sj[j])/sig**s.Rational(5,2)
                +s.Rational(15,4)*z0.dot(z0)*sj[j]*sj[k]/sig**s.Rational(7,2)
                -3*Q*sjk/(2*sig))
    def variation(v):
        wt=fc.point(f.curl(v));Gt=fc.origin_matrix(fc.grad(v))
        zt=Gt*w0+G0*wt
        return s.simplify(2*z0.dot(zt)/sig**s.Rational(3,2)-3*Q*w0.dot(wt)/sig)
    return G,w,z,G0,w0,z0,sig,Q,wj,zj,sj,grad,Hess,variation


def general_spatial_jets():
    n=s.symbols('n',integer=True,positive=True)
    u=family(n)
    G,w,z,G0,w0,z0,sig,Q,wj,zj,sj,grad,Hess,dq=observation(u)
    f.need(G0==s.Matrix([[-1,0,0],[1,0,0],[0,0,1]]),'symbolic full visible gradient')
    f.need(Hess==s.diag(-s.Rational(69,800)*n*n-s.Rational(13,32),0,
                         -s.Rational(9,50)*n*n-s.Rational(1,4)),
           'symbolic local peak for every permitted n')
    f.zero(dq(fc.lap(u))-s.Rational(3,200)*n*n+s.Rational(21,32),
           'symbolic actual viscous rate')
    f.zero(f.energy(u)-1-s.Rational(190243,48000)/(n*n),
           'generic disjoint-mode energy law, used only for n>=8')
    q=s.symbols('q',positive=True)
    Gh=fc.origin_matrix(fc.grad(f.heat(u,q)))
    d=q*q+s.Rational(1,100)*(q**(2*n*n)-q**(8*n*n))
    c=-s.Rational(11,5)*(q**(n*n)-q**(2*n*n))
    f.need((Gh-s.Matrix([[-d,0,0],[q,0,c],[0,0,d]])).applyfunc(s.simplify)==s.zeros(3),
           'all-mode original heat gradient in the initial layer')
    return {'n_domain':'integers n>=8',
        'spatial_Hessian':'diag(-69n^2/800-13/32,0,-9n^2/50-1/4)',
        'viscous_rate':'3n^2/200-21/32',
        'full_rate_at_nu_1':'3n^2/200-1/2; general pressure identity proved analytically by parity',
        'original_energy_mean':'1+190243/(48000n^2)',
        'original_gradient_upper_bound':'367/25, uniformly in n'}


def actual_fixtures():
    reports=[]
    for n in [8,12,64]:
        u=family(n);f.physical(u)
        f.need(not any(row.get((0,0,0),0) for row in u),'original mean zero')
        G,w,z,G0,w0,z0,sig,Q,wj,zj,sj,grad,Hess,dq=observation(u)
        f.need(G0==s.Matrix([[-1,0,0],[1,0,0],[0,0,1]]),'same full visible gradient')
        f.need(w0==z0==s.Matrix([0,0,1]),'same actual vorticity and stretching')
        f.need(fc.point(u)==grad==s.zeros(3,1),'actual stagnation point and stationary ratio')
        f.need(all(v==s.zeros(3,1) for v in zj),'all stretching gradients vanish here')
        f.zero(Q-s.Rational(1,8),'common normalized observation')
        expected=s.diag(-s.Rational(69,800)*n*n-s.Rational(13,32),0,
                        -s.Rational(9,50)*n*n-s.Rational(1,4))
        f.need(Hess==expected,'local spatial maximum, with y translation symmetry')
        N,p=f.source(u)
        P=fc.origin_matrix([[f.dx(f.dx(p,i),j) for j in range(3)] for i in range(3)])
        f.zero(P[2,2]+1,'complete canonical longitudinal pressure')
        ut=f.vadd(N,fc.lap(u))
        visc=dq(fc.lap(u)); nonlin=dq(N)
        f.zero(visc-s.Rational(3,200)*n*n+s.Rational(21,32),'positive viscous rate for n>=8')
        f.zero(nonlin-s.Rational(5,32),'full nonlinear material and pressure rate')
        f.zero(dq(ut)-s.Rational(3,200)*n*n+s.Rational(1,2),'actual full NS derivative')
        f.need(visc>0 and dq(ut)>0,'strict actual forward growth with positive viscosity')
        f.zero(f.energy(u)-1-s.Rational(190243,48000)/(n*n),'uniform original kinetic energy')
        LG=sum(abs(a)*sum(abs(kj) for kj in k) for row in u for k,a in row.items())
        f.need(LG<=s.Rational(367,25),'uniform original gradient via complete Fourier l1 bound')
        reports.append({'n':n,'q0':str(Q),'viscous_rate':str(visc),'full_NS_rate':str(dq(ut)),
            'pressure_33':str(P[2,2]),'pressure_modes':len(p),'energy_mean':str(f.energy(u)),
            'scope':'actual full-fluid initial tangent and analytic forward interval, not reached generated b'})
    return reports


def forced_ratio_calibration():
    B=f.vadd(datum(s.Rational(1,4)),f.vscale(s.Rational(1,3),f.harmonic((2,1,0),(1,-2,1))),
             [{(0,0,0):s.Integer(1)},{},{}])
    F,_=f.source(datum(s.Rational(1,4)))
    nu=s.Rational(3,7)
    G,w,z,G0,w0,z0,sig,Q,wj,zj,sj,grad,Hess,dq=observation(B)
    f.need(any(x!=0 for x in sj) and grad!=s.zeros(3,1),'nontrivial normalization gradients')
    f.need(fc.point(B).dot(grad)!=0,'nontrivial actual material transport in calibration')
    NB,p=f.source(B);R=f.curl(F)
    rhs_z=f.vadd(f.vscale(-1,fc.mv([[f.dx(f.dx(p,i),j) for j in range(3)] for i in range(3)],w)),
        fc.mv(fc.grad(F),w),fc.mv(G,R))
    C=[f.add(*(f.times(f.dx(G[i][k],j),f.dx(w[k],j)) for j in range(3) for k in range(3))) for i in range(3)]
    rhs_z=f.vadd(rhs_z,f.vscale(-2*nu,C))
    bt=f.vadd(NB,F,f.vscale(nu,fc.lap(B)))
    wt=f.curl(bt)
    zt=f.vadd(fc.mv(fc.grad(bt),w),fc.mv(G,wt))
    f.exact(f.vadd(zt,f.adv(B,z),f.vscale(-nu,fc.lap(z))),rhs_z,
            'complete forced stretching law before scalar normalization')
    Lq=dq(bt)+fc.point(B).dot(grad)-nu*s.trace(Hess)
    R0=fc.point(R)
    rhs=2*z0.dot(fc.point(rhs_z))/sig**s.Rational(3,2)-3*Q*w0.dot(z0+R0)/sig
    rhs+=nu*(-2*sum(v.dot(v) for v in zj)/sig**s.Rational(3,2)
        +3*Q*sum(v.dot(v) for v in wj)/sig
        -s.Rational(15,4)*Q*sum(v*v for v in sj)/(sig*sig)
        +6*sum(z0.dot(zj[j])*sj[j] for j in range(3))/sig**s.Rational(5,2))
    f.zero(Lq-rhs,'full ratio chain law, including all force and viscous terms')
    force_price=dq(F)
    f.need(force_price!=0,'nontrivial force calibration')
    return {'Lq':str(Lq),'force_variation':str(force_price),
        'scope':'general forced spatial identity calibration; no claim of reached generated history'}


def small_regularizer_fixture():
    n=8
    ds=s.Rational(1,256);sig=1+ds;a=s.Rational(1,100)
    K=-(2*sig+3)/(2*sig-3)
    u=family(n,ds);f.physical(u)
    G,w,z,G0,w0,z0,sg,Q,wj,zj,sj,grad,Hess,dq=observation(u,ds)
    expected=s.diag(((6*a*sig-3)*n*n-(4*sig-3))/sig**s.Rational(5,2),0,
                   ((6*a*sig-6)*n*n-2*sig)/sig**s.Rational(5,2))
    f.need(Hess==expected,'same local peak with |omega|/delta=16')
    N,p=f.source(u)
    f.zero(sum(f.dx(f.dx(p,2),2).values())+1,'canonical pressure at small regularizer')
    visc=(12*a*sig*n*n-6*sig+3)/sig**s.Rational(5,2)
    f.zero(dq(fc.lap(u))-visc,'small-regularizer viscous rate')
    f.need(visc>0,'positive viscous rate also above the regularizer scale')
    f.zero(dq(f.vadd(N,fc.lap(u)))-(12*a*n*n-4)/sig**s.Rational(3,2),
           'full actual NS rate above regularizer scale')
    x=s.Rational(1023,1024)
    d=1+a*(x*x-x**8);c=K*(x-x*x);r2=1+c*c
    qh=d*d*r2/(ds+r2)**s.Rational(3,2)
    f.need(s.simplify(qh*qh-Q*Q)>0,'finite fast heat-layer increase also above regularizer scale')
    return {'delta':'1/16','vorticity_over_delta':16,'n':n,
        'viscous_rate':str(visc),'full_NS_rate':str(dq(f.vadd(N,fc.lap(u)))),
        'heat_layer_time':'log(1024/1023)/n^2',
        'heat_layer_q_strictly_exceeds_q0':True,
        'scope':'above regularizer, not above original-data strain threshold; full-fluid observer'}


def heat_layer_and_clock():
    a=s.Rational(1,100);K=-s.Rational(11,5)
    d=1+a*(s.Rational(1,4)-s.Rational(1,256))
    c=K*(s.Rational(1,2)-s.Rational(1,4));r2=1+c*c
    q=d*d*r2/(3+r2)**s.Rational(3,2)
    f.need(s.simplify(q*q-s.Rational(1,64))>0,'finite positive heat-layer gain at tau=log(2)')
    r,delta=s.symbols('r delta',positive=True)
    factor=r*r/(delta*delta+r*r)**s.Rational(3,2)
    f.zero(s.diff(factor,r).subs(r,s.sqrt(2)*delta),'unique positive normalized-energy maximum')
    f.zero(factor.subs(r,s.sqrt(2)*delta)-2/(3*s.sqrt(3)*delta),'spacetime ratio energy price')
    return {'heat_layer_q':str(q),'initial_q':'1/8',
        'actual_NS_transfer':'uniform short-time W1,infty mild estimate gives O(1/n) error at t=log(2)/n^2; analytic',
        'full_fluid_ratio_price':'integral q_delta <= E0/(3sqrt(3)nu delta)',
        'generated_ratio_price':'integral q_delta(b) <= 4E0/(3sqrt(3)nu delta)',
        'missing_correlation':'the unweighted ratio price does not pay its product with high enstrophy',
        'generated_self_cost_in_this_layer':'upper bound O(n^-5), with original heat retained; not an unpaid fine event',
        'quadratic_clock_coupling':'OPEN; no actual history counterexample to that claim here'}


if __name__=='__main__':
    print(json.dumps({'symbolic_jets':general_spatial_jets(),'actual':actual_fixtures(),'forced_identity':forced_ratio_calibration(),
        'small_regularizer':small_regularizer_fixture(),'heat_layer':heat_layer_and_clock(),'Lean':'no new declarations or axioms'},indent=2,sort_keys=True))
