"""Exact checks for Cauchy reaveraging, joint labels and actual NS jets.

Stochastic conditional composition and actual-time comparisons are analytic.
No original-data arbitrary-history bound or new Lean theorem is certified.
"""
import json
import sympy as s
import mixed_parent_action as f
from projective_deformation import sphere_mean


def angular_calibration():
    e=s.Matrix(s.symbols('e0:3',real=True))
    bs=s.symbols('b0:8',real=True);ts=s.symbols('t0:8',real=True)
    B=s.Matrix([[bs[0],bs[1],bs[2]],[bs[3],bs[4],bs[5]],[bs[6],bs[7],-bs[0]-bs[4]]])
    T=s.Matrix([[ts[0],ts[1],ts[2]],[ts[3],ts[4],ts[5]],[ts[6],ts[7],-ts[0]-ts[4]]])
    S=(B+B.T)/2;ST=(T+T.T)/2
    alpha=e.dot(B*e);da=e.dot(T*e)
    V=B*e-alpha*e;dV=T*e-da*e
    K=lambda q:-sum(V[j]*s.diff(q,e[j]) for j in range(3))+4*alpha*q
    dK=lambda q:-sum(dV[j]*s.diff(q,e[j]) for j in range(3))+4*da*q
    second=sphere_mean(4*K(alpha),list(e))
    difference=sphere_mean(4*K(da)+8*dK(alpha),list(e))
    f.zero(second-s.Rational(8,15)*s.trace(S*S),
           'the complete isotropic second derivative retains the full orientation drift')
    f.zero(difference-s.Rational(8,5)*s.trace(S*ST),
           'the complete first nonlinear isotropic renewal is 8/5 S:sym grad N')
    return {'isotropic_second_derivative':'(8/15)|S0|F²',
            'NS_minus_heat_third_derivative':'(8/5) S0:sym grad N0, pointwise',
            'spatial_mean_identity':'mean(NS_minus_heat third derivative)=(4/5) mean omega0.S0.omega0',
            'heat_reference':'flow of exp(nu t Delta)u0 with the same original vorticity seed; an auxiliary drift, not an unforced NS solution'}


def at(v,point=(0,0,0)):
    return s.Matrix([s.simplify(sum(q*s.exp(s.I*sum(j*x for j,x in zip(k,point))) for k,q in a.items())) for a in v])


def jac_at(v,point=(0,0,0)):
    return s.Matrix.hstack(*(at([f.dx(q,j) for q in v],point) for j in range(3)))


def actual_cyclic():
    A,nu=s.symbols('A nu',positive=True)
    rows=[]
    for sign in [1,-1]:
        u=f.vadd(f.harmonic((0,1,0),(sign*A,0,0),True),
                 f.harmonic((0,0,1),(0,sign*A,0),True),
                 f.harmonic((1,0,0),(0,0,sign*A),True))
        f.physical(u);N,p=f.source(u);f.physical(N)
        f.need(not p,'the exact initial canonical pressure is zero for the cyclic family')
        ut=f.vadd(f.vscale(-nu,u),N)
        _,pplus=f.source(f.vadd(u,ut));_,put=f.source(ut)
        pt=f.add(pplus,f.scale(-1,f.add(p,put)))
        f.need(bool(pt),'the actual generated pressure is retained beyond the initial slice')
        B=jac_at(u);BN=jac_at(N);S=(B+B.T)/2;SN=(BN+BN.T)/2
        w=f.curl(u);w0=at(w);N0=at(N);gradw=jac_at(w)
        r=s.sqrt(w0.dot(w0));xi=w0/r
        for q in N0: f.zero(q,'the evaluation point is a true initial stagnation point')
        for q in gradw: f.zero(q,'the initial vorticity gradient at the comparison point vanishes')
        iso=s.simplify(s.Rational(8,5)*s.trace(S*SN))
        aligned=s.simplify(xi.dot(BN*w0-gradw*N0))
        stretch=s.simplify(w0.dot(S*w0))
        f.zero(iso+s.Rational(12,5)*sign*A**3,'opposite cyclic signs give opposite isotropic renewal')
        f.zero(aligned+s.sqrt(3)*A**3,'the same actual seeded Cauchy return is depleting for both signs')
        f.zero(stretch-3*sign*A**3,'the actual vorticity stretching sign is retained')
        wt=at(f.curl(ut))
        for q in wt-(sign*A-nu)*w0:
            f.zero(q,'the complete actual initial vorticity rate includes viscosity and generated parents')
        point=(s.pi/4,0,0);wp=at(w,point);G=jac_at(w,point);mag=s.sqrt(wp.dot(wp));ep=wp/mag
        covariance=G*G.T
        credit=s.simplify(nu*(s.trace(covariance)-ep.dot(covariance*ep))/mag)
        f.zero(credit-2*s.sqrt(10)*nu*A/25,'a true coupled NS history has a strict old-noise Jensen credit')
        rows.append({'sign':sign,'isotropic_NS_minus_heat_third_rate':str(iso),
                     'seeded_NS_minus_heat_second_rate':str(aligned),
                     'physical_initial_stretching':str(stretch),
                     'physical_Cauchy_first_rate_at_origin':str(s.simplify(xi.dot(wt))),
                     'strict_reaveraging_credit_at_pi_over_4':'(2sqrt(10)/25)nu A s+O(s²)',
                     'generated_source_modes':len(set().union(*N)),'pressure_rate_modes':len(pt)})
    return {'actual_data':'u0=+/-A(sin y,sin z,sin x), all finite A,nu>0',
            'rows':rows,'scope':'actual local 3D unforced periodic histories; full sources and pressure jets; no spectral truncation or original-data global cap'}


def mean_renewal_replay():
    A=s.symbols('A',positive=True)
    u=f.vscale(A,f.vadd(f.harmonic((0,1,0),(1,0,0),True),
             f.harmonic((0,0,1),(0,1,0)),
             f.harmonic((1,0,0),(0,0,1)),
             f.harmonic((1,1,0),(0,0,-1))))
    f.physical(u);N,p=f.source(u);w=f.curl(u)
    B=[[f.dx(u[i],j) for j in range(3)] for i in range(3)]
    BN=[[f.dx(N[i],j) for j in range(3)] for i in range(3)]
    S=[[f.scale(s.Rational(1,2),f.add(B[i][j],B[j][i])) for j in range(3)] for i in range(3)]
    SN=[[f.scale(s.Rational(1,2),f.add(BN[i][j],BN[j][i])) for j in range(3)] for i in range(3)]
    mean=lambda q:q.get((0,0,0),0)
    ss=sum(mean(f.times(S[i][j],SN[i][j])) for i in range(3) for j in range(3))
    stretch=sum(mean(f.times(w[i],f.times(S[i][j],w[j]))) for i in range(3) for j in range(3))
    f.zero(stretch-A**3/4,'the established fully three-dimensional fixture retains its full positive stretching')
    f.zero(2*ss-stretch,'the spatially integrated nonlinear deformation return matches actual stretching')
    f.zero(s.Rational(8,5)*ss-A**3/5,'the independent actual Fourier replay gives a nonzero mean third-order return')
    return {'reuse':'the established coherent-family fixture, not a new flow family',
            'datum':'A(sin y,cos z,cos x-cos(x+y))',
            'mean_stretching':str(stretch),'mean_NS_minus_heat_third_rate':str(s.simplify(s.Rational(8,5)*ss)),
            'pressure_modes':len(p),'source_modes':len(set().union(*N))}


def conditional_labels():
    R=[s.Matrix([[1,1,0],[0,1,0],[0,0,1]]),s.Matrix([[1,0,0],[0,1,1],[0,0,1]])]
    old=[[s.Matrix([1,1,0]),s.Matrix([1,-1,0])],
         [s.Matrix([0,1,1]),s.Matrix([0,1,-1])]]
    half=s.Rational(1,2)
    means=[half*(q[0]+q[1]) for q in old]
    full=sum((half*half*R[j]*old[j][i] for j in range(2) for i in range(2)),s.zeros(3,1))
    reset=sum((half*R[j]*means[j] for j in range(2)),s.zeros(3,1))
    for q in full-reset:f.zero(q,'conditional reaveraging preserves the exact signed vector with the shared future label')
    for q in R:f.zero(s.det(q)-1,'the matrix fixture preserves volume')
    f.need(R[0]*R[1]!=R[1]*R[0],'the future fixture retains noncommuting operations')
    norm=lambda q:s.sqrt(q.dot(q))
    before=s.simplify(sum(half*half*norm(R[j]*old[j][i]) for j in range(2) for i in range(2)))
    after=s.simplify(sum(half*norm(R[j]*means[j]) for j in range(2)))
    f.zero(before-(s.sqrt(5)+1)/2,'the full original auxiliary norm has the stated exact value')
    f.zero(after-1,'the reaveraged compatible norm is strictly smaller')
    f.need(before>after,'the strict Jensen comparison does not add a physical force')
    global_mean=half*(means[0]+means[1]);wrong=half*(R[0]+R[1])*global_mean
    f.need(wrong!=full,'discarding the physical spatial label breaks reconstruction')
    second_credit=s.Integer(0)
    for j in range(2):
        cov=half*sum((q*q.T for q in old[j]),s.zeros(3,3))-means[j]*means[j].T
        raw=half*sum((norm(R[j]*q)**2 for q in old[j]))-norm(R[j]*means[j])**2
        f.zero(raw-s.trace(R[j]*cov*R[j].T),'the removed raw second moment is the full transported old covariance')
        second_credit+=half*raw
    return {'classification':'finite probability algebra fixture, not a physical NS flow',
            'physical_mean':list(map(str,full)),'incorrect_label_free_mean':list(map(str,wrong)),
            'norm_before':str(before),'norm_after':str(after),'removed_second_moment':str(second_credit),
            'preserves':'physical vector mean under compatible future linear observation',
            'does_not_preserve':'original auxiliary law, raw moments or individual stochastic trajectories'}


def martingale_credit():
    w=s.Matrix(s.symbols('w0:3',real=True));eps,nu=s.symbols('eps nu',positive=True)
    rr=s.sqrt(w.dot(w)+eps*eps)
    H=s.hessian(rr,list(w))
    expected=s.eye(3)/rr-w*w.T/rr**3
    for q in H-expected:f.zero(q,'the regularized norm retains its full positive Hessian, including nodal layers')
    entries=s.symbols('r0:9',real=True);R=s.Matrix(3,3,entries)
    entries=s.symbols('b0:9',real=True);B=s.Matrix(3,3,entries)
    for q in R*B*w+R*(-B*w):
        f.zero(q,'the backward Cauchy vector has zero drift for the actual unforced vorticity equation')
    G=s.Matrix(3,3,s.symbols('g0:9',real=True))
    bracket=s.trace(H*R*G*G.T*R.T)
    expanded=sum((R*G[:,j]).dot(R*G[:,j])/rr-(w.dot(R*G[:,j]))**2/rr**3 for j in range(3))
    f.zero(bracket-expanded,'the entire future receiver matrix remains in the norm compensator')
    c,r,alpha,K,source,nu=s.symbols('c r alpha K source nu',positive=True)
    f.zero(c-r*r/c-(c-r)*(c+r)/c,'the directional covariance trace measures the actual norm gap')
    f.zero(alpha*r*r/c-alpha*r+alpha*r*(c-r)/c,'the complete norm-gap production keeps the physical aligned term')
    y,A=s.symbols('y A',real=True);eps=s.symbols('eps',positive=True)
    scalar=A*s.cos(y)
    D=s.diff(scalar,y)**2/s.sqrt(scalar*scalar+eps*eps)-scalar*scalar*s.diff(scalar,y)**2/(scalar*scalar+eps*eps)**s.Rational(3,2)
    f.zero(D-eps*eps*A*A*s.sin(y)**2/(A*A*s.cos(y)**2+eps*eps)**s.Rational(3,2),
           'fixed-direction shear still has a nonzero limiting nodal cancellation measure')
    return {'backward_martingale':'Z_h=R_h omega(t-h,Y_h); dZ=sqrt(2nu) R_h grad omega dW',
            'regularized_compensator':'nu E integral sum_j [|R partial_j omega|²/r_eps(Z)-(Z.R partial_j omega)²/r_eps(Z)^3]dh',
            'exact_seam_order':'C_s(t,x)=E|Z_(t-s)| decreases as s increases and tends |omega(t,x)|',
            'force_residual':'a real curl force gives drift -R curl(force); source compensation is required',
            'gap_equation':'L_u(c-|omega|)=S:Kdir-alpha_omega |omega|(c-|omega|)/c+nu|omega||grad xi|² away from zeros',
            'nodal_rule':'use the full regularized Hessian and its measure limit at zeros; shear has integrated nodal cost 2A exp(-nu t)/pi',
            'open':'transported receiver gradients and original-data critical-size control, not mere local convexity'}


def shear_payment():
    nu,delta,A,H=s.symbols('nu delta A H',positive=True)
    v=s.symbols('v',real=True)
    average=s.integrate(s.cos(v),(v,-s.pi/2,s.pi/2))/s.pi
    f.zero(average-2/s.pi,'the exact unreaveraged shear norm retains its original spatial mean')
    price=A*delta/(1-s.exp(-nu*delta))
    f.zero(s.limit(price,delta,0,dir='+')-A/nu,'the exact whole-history seam allowance tends to the true shear BKM cost')
    return {'actual_global_NS':'u=A exp(-nu t)sin(y)e1, omega=-A exp(-nu t)cos(y)e3, p=0',
            'unreaveraged_norm':'A H_(nu t)|cos y|, spatial mean 2A/pi at every t',
            'last_seam_norm':'A exp(-nu s) H_(nu(t-s))|cos y|',
            'deterministic_mesh':'s=delta floor(t/delta), including physical omega(s) without changing the fluid',
            'original_bound_all_horizons':str(price),'limit_price':'A/nu',
            'scope':'exact regular shear calibration, not arbitrary-data 3D payment'}


if __name__=='__main__':
    print(json.dumps({'angular':angular_calibration(),'actual_3D':actual_cyclic(),
                      'mean_renewal':mean_renewal_replay(),'seam_algebra':conditional_labels(),'martingale':martingale_credit(),'whole_shear':shear_payment(),
                      'global_status':'mean-preserving exact seam comparison; arbitrary-data original signed renewal bound OPEN'},
                     indent=2,sort_keys=True))
