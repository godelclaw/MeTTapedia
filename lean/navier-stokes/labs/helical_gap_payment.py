"""Exact helical source, generated-parent and original-bank checks.

The positive kernels and all-prefix PDE payment are analytic arguments.
These finite checks do not certify them in Lean or pay the remaining NS
history. Both helicities and all physical pressure outputs are retained.
"""
import json
import sympy as s

import mixed_parent_action as f


def tidy(v):
    return [{k:b for k,a in p.items() if (b:=s.simplify(a))!=0} for p in v]


def cross(v,w):
    return [f.add(f.times(v[(j+1)%3],w[(j+2)%3]),
                  f.scale(-1,f.times(v[(j+2)%3],w[(j+1)%3]))) for j in range(3)]


def project(v):
    out=[{}, {}, {}]
    for k in set().union(*v):
        a=s.Matrix([p.get(k,0) for p in v]); kk=s.Matrix(k)
        b=a if not any(k) else a-kk*(kk.dot(a))/kk.dot(kk)
        for j in range(3):out[j][k]=s.simplify(b[j])
    return tidy(out)


def all_helical(v,sign):
    w=f.curl(v); modes=set().union(*v)
    return tidy([{k:(v[j].get(k,0)+sign*w[j].get(k,0)/s.sqrt(sum(x*x for x in k)))/2
                  for k in modes if any(k)} for j in range(3)])


def modal(v,k):
    return s.Matrix([p.get(k,0) for p in v])


def norm(v):
    return s.simplify(sum(sum(a*s.conjugate(a) for a in p.values()) for p in v))


def eigenparent(k,pol,phase=1):
    a=s.Matrix(pol)*phase/2; neg=tuple(-x for x in k)
    return [{k:a[j],neg:s.conjugate(a[j])} for j in range(3)]


def selected_fixture_source(u,N):
    """Exact squared-bin/helicity source on the fixtures' output flat regions."""
    result=[{}, {}, {}]
    for sign in [-1,1]:
        channel=all_helical(u,sign)
        bins={sum(x*x for x in k)//4 for k in set().union(*channel)}
        for j in bins:
            v=[{k:a for k,a in p.items() if sum(x*x for x in k)//4==j} for p in channel]
            B,_=f.source(v);B=tidy(B)
            for k in set().union(*B):
                f.need(4*sum(x*x for x in k)<=N*N or sum(x*x for x in k)>=N*N,
                       'the discrete fixture uses only fixed smooth output-mask flat regions')
            high=[{k:a for k,a in p.items() if sum(x*x for x in k)>=N*N} for p in B]
            result=f.vadd(result,high)
    return tidy(result)


def general_pair():
    P,Q,c,d=s.symbols('P Q c d',positive=True,real=True)
    a=s.Matrix(s.symbols('a0:3')); b=s.Matrix(s.symbols('b0:3'))
    signed=s.expand(Q*a.cross(b)+P*b.cross(a))
    f.need(all(s.simplify(x)==0 for x in signed-(Q-P)*a.cross(b)),
           'the two complete input orders retain the signed frequency gap')
    f.zero((Q-P)-((Q-c)-(P-c)),'one common curl centre can be subtracted exactly')
    f.zero((Q-P).subs(Q,P),'equal signed curl frequencies cancel at every angle')
    f.zero((Q-P).subs(Q,-P)+2*P,'equal radii with opposite signs do not cancel')
    f.zero((s.sqrt(d)-s.sqrt(c))*(s.sqrt(d)+s.sqrt(c))-(d-c),
           'a squared-radius bin gives the exact small eigenvalue difference')
    return {'same_sign_gap':'lambda_q-lambda_p',
            'equal_radius_opposite_sign_gap':'-2|p|',
            'bin_identity':'sqrt(b)-sqrt(a)=(b-a)/(sqrt(b)+sqrt(a))'}


def fixed_angle_family(N):
    R=s.sqrt(N*N+1)
    p=(N,0,0); q=(0,N,1); r=(1,0,N)
    u=f.vadd(eigenparent(p,(0,1,s.I),(3+4*s.I)/5),
             eigenparent(q,(1,s.I/R,-s.I*N/R),(5-12*s.I)/13),
             eigenparent(r,(-s.I*N/R,1,s.I/R),(8+15*s.I)/17))
    u=tidy(u); f.physical(u)
    positive=all_helical(u,1); negative=all_helical(u,-1)
    f.exact(positive,u,'all original modes have positive helicity')
    f.need(not any(negative),'the complete original negative sector is empty')
    f.zero(norm(u)-3,'the shared phases preserve normalized full energy')
    f.need(s.Matrix([p,q,r]).det()!=0,'the actual original wave vectors span three-space')
    for k in set().union(*u):
        f.need(sum(x*x for x in k)//4==N*N//4,'every parent occupies the same squared-radius bin')
    B,pressure=f.source(u); B=tidy(B)
    f.exact(selected_fixture_source(u,N),B,'the entire initial nonlinear source is selected without discarding any child')
    f.exact(B,project(cross(u,f.curl(u))),'the entire rotated source equals the full pressure-projected NS source')
    centre=s.sqrt(N*N+2)
    defect=f.vadd(f.curl(u),f.vscale(-centre,u))
    f.exact(B,project(cross(u,defect)),'the same centre cancels from the complete source')
    k=(N,N,1); child=modal(B,k)
    A=modal(u,p); C=modal(u,q)
    expected=(R-N)*A.cross(C); kv=s.Matrix(k)
    expected=expected-kv*expected.dot(kv)/kv.dot(kv)
    f.need(all(s.simplify(a-b)==0 for a,b in zip(child,expected)),
           'the high fixed-angle child keeps the exact signed gap and both phases')
    f.need(any(s.simplify(a)!=0 for a in child),'the selected high source is genuinely nonzero')
    f.need(bool(pressure),'the full physical pressure is nonzero')
    f.need(all(sum(x*x for x in k)>=N*N for k in set().union(*B)),
           'all generated outputs of this fixture pass the fixed high-output flat region')
    bm=all_helical(B,-1); bp=all_helical(B,1)
    f.exact(B,f.vadd(bm,bp),'both generated helicities reconstruct every source output')
    f.need(any(s.simplify(a)!=0 for a in modal(bm,k)),
           'the actual full source generates a nonzero opposite-helicity child')
    # Diffusion does not create negative helicity at the original time.
    nu=s.symbols('nu',positive=True)
    lap=[{k:-sum(x*x for x in k)*a for k,a in p.items()} for p in u]
    tangent=tidy(f.vadd(f.vscale(nu,lap),B))
    f.exact(all_helical(tangent,-1),bm,'the actual positive-viscosity tangent retains the entire wrong-helicity birth')
    returning=tidy(project(f.vadd(cross(bm,f.curl(u)),cross(u,f.curl(bm)))))
    f.need(any(s.simplify(a)!=0 for a in modal(returning,p)),
           'the generated opposite helicity couples back to an original parent')
    # The complete physical energy law is preserved, not a model truncation.
    kinetic=s.simplify(sum(f.times(a,b).get((0,0,0),0) for a,b in zip(u,tangent)))
    Z=norm(f.curl(u))
    f.zero(kinetic+nu*Z,'actual kinetic energy has exactly the viscous derivative')
    f.zero(Z-(3*N*N+2),'the full original enstrophy retains all parents')
    f.need(N**24>2**26,'at heat age N^-2 the actual current growing input cutoff retains every parent')
    f.need(N**26>5**13*N**5,'all selected outputs exceed the prior growing output transition')
    # The NS covering u_m(x)=m*u(mx) preserves angles, but not the paid bins.
    covered=[{tuple(2*x for x in k):2*a for k,a in field.items()} for field in u]
    full_cover,_=f.source(covered)
    expected_cover=[{tuple(2*x for x in k):8*a for k,a in field.items()} for field in B]
    f.exact(full_cover,expected_cover,'the exact NS quadratic source respects the twofold covering')
    f.need(not any(selected_fixture_source(covered,2*N)),
           'the fixed squared-bin selection disappears under the twofold covering')
    f.need(any(tidy(full_cover)),'the complete nonparallel NS source remains in the covered complement')
    covered_bins=[]
    for j in {sum(x*x for x in k)//4 for k in set().union(*covered)}:
        covered_bins.append([{k:a for k,a in field.items() if sum(x*x for x in k)//4==j}
                             for field in covered])
    f.need(len(covered_bins)==2,'the cover separates the originally coupled radii into two bins')
    a,c=covered_bins
    mixed=project(f.vadd(cross(a,f.curl(c)),cross(c,f.curl(a))))
    f.exact(full_cover,mixed,'the complete covered complement is the actual cross-bin interaction with both parents')
    return {'N':N,'energy':'3','enstrophy':str(Z),'parent_cos_angle':'0',
            'squared_radius_bin_width':4,'actual_gap':str(R-N),
            'gap_upper_bound':'1/(2N)','source_modes':len(set().union(*B)),
            'canonical_pressure_modes':len(pressure),
            'opposite_helicity_birth':'strictly nonzero',
            'feedback_to_original_parent':'strictly nonzero',
            'twofold_NS_cover':'selected source zero; full source nonzero',
            'scope':'actual NS initial tangent; not an activated-record history'}


def opposite_sign_fixture(N):
    p=(N,0,0);q=(0,N,0)
    u=tidy(f.vadd(eigenparent(p,(0,1,s.I)),eigenparent(q,(1,0,s.I))))
    f.physical(u); B,_=f.source(u)
    k=(N,N,0)
    f.need(modal(B,k)==s.Matrix([0,0,s.Rational(N,2)]),
           'opposite helicities on exactly one radius keep an order-N advective source')
    same=tidy(f.vadd(eigenparent(p,(0,1,s.I)),eigenparent(q,(1,0,-s.I))))
    Bs,_=f.source(same)
    f.need(not any(tidy(Bs)),'equal-radius same-helicity parents have no projected source')
    return {'N':N,'equal_radius_opposite_helicity_child':[0,0,str(s.Rational(N,2))],
            'equal_radius_same_helicity_source':'zero'}


def score_and_bank():
    N,delta,e,Z,z,h,E,T,nu,b=s.symbols('N delta e Z z h E T nu b',positive=True)
    rho=s.symbols('rho',positive=True)
    phi2=delta*N**s.Rational(7,2)*e*h
    phi4sq=delta**2*N**s.Rational(17,2)*e**2*h**2
    phigrad=delta**2*N**s.Rational(19,2)*e**2*h**2
    G=N*phi2
    A=s.sqrt(Z)/rho*phi4sq+2*s.sqrt(Z/rho)*phigrad
    K=4*s.sqrt(Z/rho)*G+150*(s.sqrt(Z)/rho*phi2+s.sqrt(Z)*N*N*phi2)
    Ap=s.sqrt(Z)*delta**2*e**2*h**2*N**s.Rational(21,2)*(1/z+2/s.sqrt(z))
    Kp=s.sqrt(Z)*delta*e*h*N**s.Rational(11,2)*(4/s.sqrt(z)+150/z+150)
    f.zero(s.expand(A.subs(rho,z/N**2)-Ap),'the complete score retains its value and gradient terms')
    f.zero(s.expand(K.subs(rho,z/N**2)-Kp),'the complete integration-by-parts cost is retained')
    gp=s.powsimp((Z/rho)**s.Rational(1,6)*G,force=True).subs(rho,z/N**2)/N**2
    f.zero(s.powsimp(gp,force=True)-delta*Z**s.Rational(1,6)*e*h*N**s.Rational(17,6)/z**s.Rational(1,6),
           'the gradient heat power is exact')
    vp=s.powsimp((Ap*Kp)**s.Rational(1,3)/N**2,force=True)
    expected=delta*Z**s.Rational(1,3)*e*h*N**s.Rational(10,3)
    f.zero(s.powsimp(vp/expected,force=True)-((1/z+2/s.sqrt(z))*(4/s.sqrt(z)+150/z+150))**s.Rational(1,3),
           'the value heat term keeps one full signed-gap factor')
    mg=s.Rational(17,6)-2;mv=s.Rational(10,3)-2
    q=s.Rational(1,6)+mg/2;r=1-mg/2
    f.zero(q-s.Rational(7,12),'the gradient enstrophy exponent is seven twelfths')
    f.zero(r-q,'the gradient energy exponent is also seven twelfths')
    f.zero(s.Rational(1,3)+mv/2-1,'the value exponent is exactly paid by dissipation')
    L=E**2/(4*nu);D=s.diff(L,E)*(-2*nu*Z)
    f.zero(D+E*Z,'the auxiliary remaining bank differentiates exactly')
    # Weighted AMGM after x=(T E Z/L)^(1/12).
    y=s.symbols('y',nonnegative=True)
    poly=s.Poly(7*y**12-12*y**7+5,y)
    quo,rem=s.div(poly,s.Poly((y-1)**2,y))
    f.need(rem.is_zero and all(c>0 for c in quo.all_coeffs()),'the original horizon-bank gap has a positive polynomial certificate')
    f.zero(s.diff(3*E**s.Rational(4,3)/(8*nu),E)*(-2*nu*Z)+E**s.Rational(1,3)*Z,
           'the original value bank pays its complete cost')
    alpha,beta=s.symbols('alpha beta',real=True)
    f.zero((alpha+beta-alpha*beta)+(1-alpha)*(1-beta)-1,
           'the angular and helical joint masks use exact inclusion-exclusion')
    return {'gradient_moment':str(mg),'value_moment':str(mv),
            'gradient_price':'E^(7/12)Z^(7/12)/nu','value_price':'E^(1/3)Z/(nu*b^(1/3))',
            'bank':'Cg/nu*(1/(4nu))^(7/12)*E^(7/6)*T^(5/12)+3Cv*E^(4/3)/(8nu²*b^(1/3))',
            'AMGM_polynomial':'7y^12-12y^7+5=(y-1)^2*P10(y), all coefficients positive',
            'fixed_relative_gap_value_enstrophy_exponent':'2; not paid by energy dissipation alone'}


if __name__=='__main__':
    result={'symbol':general_pair(),'fixed_angle':[fixed_angle_family(N) for N in [128,256]],
            'opposite_sign':opposite_sign_fixture(128),'score_and_bank':score_and_bank(),
            'global_status':'arbitrary-data continuation remains OPEN'}
    print(json.dumps(result,indent=2,sort_keys=True))
