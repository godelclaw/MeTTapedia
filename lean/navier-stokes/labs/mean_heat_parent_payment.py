"""A complete viscous price for an original heat-generated mean parent.

On a period-2pi torus let h=exp(nu*t*Delta)u0. Let p be the zero-initial
Stokes response to -average_z(div(h tensor h)), with the FULL mean-mode
Leray projection and all three output components retained. For every L2
original datum and nu>0, the analytic all-frequency estimate is

 int_0^infinity sum_(k_h!=0) |k_h| |p_hat(k_h,t)|_Euclidean dt
      <=108 ||u0||2^2/nu^2.

At horizontal physical phase kappa the right side has an extra kappa^-2.
The same estimate for the horizontal response to the original fluctuation
w0=u0-average_z(u0) has the sharper numerator108||w0,h||2^2. The full
vector version also prices the vertical parent of cyclic initial data.

The proof integrates both heat times BEFORE estimating the coherent pair
sum. Its pair kernel is1/(|p|^2+|q|^2), q_z=-p_z. Horizontal dyadic shells
are bounded by36*2^-|j-l|, a matrix of l2 norm at most3. No mode count,
cutoff, force-derivative bound, smallness or future NS norm is used.
Zero horizontal output is killed; equal heat rates retain t exp(-rate*t).
These are classical heat and Schur estimates; no novelty claim is made.

This original-data reference is NOT the actual nonlinear mean or an
independently forced fluid. For actual u=h+b, the remaining mean source
is -P_mean div_h average_z(h_h tensor b+b_h tensor h+b_h tensor b).
It retains common phases, pressure, normal modes and generated parents.
The known price controls one part of full enstrophy and deformation on
the SAME actual material/stochastic path. Eliminating it conjugates the
remainder; parent and remainder deformations do not commute.

Exact finite Fourier and matrix checks supplement the analytic estimate.
They are not a new Lean certificate, a complete joint-forecast payment,
an infinite-order expansion, or an arbitrary-data NS regularity bound.
"""
import json
from fractions import Fraction as Q
import sympy as s
import pressure_history_source as f
import pressure_memory_diffusion as pm
import paired_stretching_history as e
import closed_parent_forecast as parent


def require(ok,label):
    if not ok:raise ArithmeticError(label)


def zero(expr,label):
    require(s.simplify(s.expand(expr))==0,(label,expr))


def pscale(c,poly):
    return e.clean({key:c*z for key,z in poly.items()})


def equal(a,b,label):
    require(not e.add(a,pscale(-1,b)),label)


def coefficients(u):
    return {k:tuple(row.get(k,f.ZERO) for row in u) for k in set().union(*u)}


def rational(z):
    return Q(int(z.numerator),int(z.denominator))


def squared_norm(v):
    return sum((rational(z.x*z.x+z.y*z.y) for z in v),Q(0))


def energy_horizontal(u):
    return sum((squared_norm(a[:2]) for a in coefficients(u).values()),Q(0))


def generated_parent(u,nu,components=2):
    """Full compatible mean stress, projection and exact heat Duhamel response."""
    require(components in (2,3),'horizontal or complete vector mean')
    nu=Q(nu);a=coefficients(u);raw={};zero_outputs=0;resonant_pairs=0
    for p,v in a.items():
        for q,w in a.items():
            if p[2]+q[2]:continue
            k=tuple(p[j]+q[j] for j in range(3))
            if k[:2]==(0,0):zero_outputs+=1;continue
            rate=nu*(sum(j*j for j in p)+sum(j*j for j in q))
            norm=k[0]*k[0]+k[1]*k[1]
            if rate==nu*norm:resonant_pairs+=1
            vector=raw.setdefault(k,[{} for _ in range(components)])
            contraction=k[0]*v[0]+k[1]*v[1]
            for i in range(components):vector[i]=e.add(vector[i],{(rate,0):-f.II*contraction*w[i]})
    source={};solution={}
    for k,v in raw.items():
        norm=k[0]*k[0]+k[1]*k[1]
        div=e.add(*(pscale(k[i],v[i]) for i in range(2)))
        projected=tuple(e.add(v[i],pscale(Q(-k[i],norm),div)) for i in range(components))
        if not any(projected):continue
        source[k]=projected
        solution[k]=tuple(e.heat_convolution(z,nu*norm) for z in projected)
        for M,S in zip(solution[k],projected):
            equal(e.add(e.derivative(M),pscale(nu*norm,M)),S,'complete mean Stokes equation')
            require(sum((z for (_,j),z in M.items() if j==0),f.ZERO)==f.ZERO,'zero original parent')
        equal(e.add(*(pscale(k[i],projected[i]) for i in range(2))),{},'full horizontal projection is solenoidal')
    for k,v in solution.items():
        other=solution[tuple(-j for j in k)]
        for p,q in zip(v,other):
            conj={key:f.QQ_I(z.x,-z.y) for key,z in p.items()}
            equal(conj,q,'shared conjugate phases reconstruct a real parent')
    return solution,source,dict(zero_outputs_killed=zero_outputs,resonant_pairs=resonant_pairs,
        resonant_response_terms=sum(j>0 for v in solution.values() for poly in v for _,j in poly))


def kernel_and_schur():
    a,b,t,nu,kappa=s.symbols('a b t nu kappa',positive=True)
    zero((1/a-1/b)/(b-a)-1/(a*b),'complete nonresonant double heat integral')
    zero(s.integrate(t*s.exp(-a*t),(t,0,s.oo))-1/a**2,'resonant double heat integral')
    zero(kappa*kappa/(nu*kappa*kappa)**2-1/(nu*nu*kappa*kappa),'horizontal physical phase factor')
    n=s.symbols('n',positive=True)
    zero(9*n*n-(2*n+1)**2-(n-1)*(5*n+1),'uniform horizontal shell cardinality bound')
    x,y,k=s.symbols('x y k',real=True)
    zero(k*(x*x+y*y-2*x*y)-k*(x-y)**2,'Schur quadratic gap, no dropped cross phase')
    N,j=s.symbols('N j',integer=True,positive=True)
    row=1+(1-2**(-j))+(1-2**(-(N-1-j)))
    zero(row-(3-2**(-j)-2**(-(N-1-j))),'all finite Schur rows, j=0..N-1')
    for size in [1,2,7]:
        v=s.Matrix(s.symbols('a0:'+str(size),real=True))
        K=s.Matrix(size,size,lambda i,j:s.Rational(1,2)**abs(i-j))
        rows=[sum(K[i,j] for j in range(size)) for i in range(size)]
        gap=sum((3-rows[i])*v[i]**2 for i in range(size))
        gap+=sum(K[i,j]*(v[i]-v[j])**2 for i in range(size) for j in range(size))/2
        zero(3*v.dot(v)-(v.T*K*v)[0]-gap,'complete finite section Schur certificate')
    return dict(pair_integral='1/[nu^2 |k_h|^2 (|p|^2+|q|^2)], before multiplying both output derivatives',
        shell_pair_bound='36*2^-|j-l| E_j E_l',schur_norm_bound=3,universal_constant=108,
        no_scale_cutoff=True,resonances_retained=True,
        physical_price='Gamma=108 E_horizontal/(nu^2 kappa_horizontal^2)')


def packet_field():
    packets=[((1,0,1),(1,0,-1),f.QQ_I(Q(1,2))),
        ((0,2,-1),(0,1,2),f.QQ_I(0,Q(-1,2))),
        ((1,2,-1),(2,-1,0),f.QQ_I(Q(3,10),Q(1,5))),
        ((0,0,1),(1,-2,0),f.QQ_I(Q(-2,7),Q(1,7))),
        ((2,1,2),(1,0,-1),f.QQ_I(Q(1,3),Q(-1,6))),
        ((0,1,-2),(2,0,0),f.QQ_I(Q(-1,4)))]
    u=[{}, {}, {}]
    for k,a,z in packets:
        for i in range(3):
            u[i][k]=z*a[i]
            u[i][tuple(-j for j in k)]=f.QQ_I(z.x,-z.y)*a[i]
    f.equal(f.trace(f.jac(u)),{},'actual full three-dimensional transverse input')
    for field in u:f.equal(parent.mean_plane(field),{},'original fluctuation has zero coordinate mean')
    return u


def independent_source(u,nu,source,components=2):
    for age in [Q(1,2),Q(3,5)]:
        h=[{k:z*age**sum(j*j for j in k) for k,z in row.items()} for row in u]
        N,p=parent.nonlinear(h)
        f.equal(p,f.tensor_pressure(f.tensor(h,h)),'independent canonical pressure from the full heat field')
        for i in range(components):
            got={}
            for k,v in source.items():
                value=f.ZERO
                for (rate,power),z in v[i].items():
                    require(power==0 and (rate/nu).denominator==1,'source retains exact heat ages')
                    value+=z*age**int(rate/nu)
                if value:got[k]=value
            f.equal(got,parent.mean_plane(N[i]),'full NS nonlinear source and retained mean stress agree')


def scale_field(u,n,amplitude):
    return [{tuple(n*j for j in k):amplitude*z for k,z in row.items()} for row in u]


def doubling(u,nu,solution,components=2):
    scaled,_,_=generated_parent(scale_field(u,2,2),nu,components)
    require(len(scaled)==len(solution),'NS doubling retains complete outputs')
    for k,v in solution.items():
        for i,poly in enumerate(v):
            want={(4*rate,j):2*4**j*z for (rate,j),z in poly.items()}
            equal(scaled[tuple(2*j for j in k)][i],want,'exact physical NS doubling of the full reference')


def complete_fixtures():
    u=packet_field();energy=energy_horizontal(u);rows=[]
    for nu in [Q(1),Q(2,7),Q(3,2)]:
        solution,source,counts=generated_parent(u,nu)
        require(counts['resonant_response_terms']>0,'a genuine equal-rate response must survive')
        independent_source(u,nu,source);doubling(u,nu,solution)
        a=coefficients(u);upper=Q(0)
        for p,v in a.items():
            for q,w in a.items():
                if p[2]+q[2] or (p[0]+q[0],p[1]+q[1])==(0,0):continue
                l1=lambda vec:sum((rational(abs(z.x)+abs(z.y)) for z in vec[:2]),Q(0))
                upper+=l1(v)*l1(w)/Q(sum(j*j for j in p)+sum(j*j for j in q))
        require(upper<=108*energy,'rational majorant verifies the full finite kernel price')
        rows.append(dict(nu=str(nu),horizontal_energy=str(energy),mean_outputs=len(solution),
            kernel_majorant=str(upper),universal_bound=str(108*energy),**counts))
    return rows


def full_vector_fixtures():
    w=packet_field()
    original=[f.add(a,b) for a,b in zip(w,[parent.harmonic((0,1,0)),
        parent.harmonic((1,0,0),True),parent.harmonic((1,1,0))])]
    rows=[]
    for u,nu in [(w,Q(2,7)),(original,Q(3,2))]:
        solution,source,counts=generated_parent(u,nu,3)
        independent_source(u,nu,source,3);doubling(u,nu,solution,3)
        require(any(v[2] for v in solution.values()),'vertical generated parent must be retained')
        rows.append(dict(nu=str(nu),source_energy=str(sum((squared_norm(a) for a in coefficients(u).values()),Q(0))),
            full_mean_outputs=len(solution),vertical_outputs=sum(bool(v[2]) for v in solution.values()),**counts))
    u=[parent.harmonic((0,1,0)),parent.harmonic((0,0,1)),parent.harmonic((1,0,0))]
    solution,source,counts=generated_parent(u,Q(1),3)
    N,_=parent.nonlinear(u)
    for k,v in solution.items():
        for i,poly in enumerate(v):
            want={(Q(2),1):parent.mean_plane(N[i]).get(k,f.ZERO)}
            equal(poly,e.clean(want),'full resonant cyclic mean is t exp(-2nu t) times initial source')
    require(all(not v[0] and not v[1] and v[2] for v in solution.values()),'cyclic generated mean is the vertical parent')
    cost=sum(s.sqrt(sum(j*j for j in k))*s.sqrt(s.Rational(squared_norm(tuple(parent.mean_plane(N[i]).get(k,f.ZERO) for i in range(3))))) for k in solution)/4
    zero(cost-s.sqrt(2)/4,'complete cyclic vertical-parent gradient price')
    return dict(full_vector_cases=rows,cyclic_mean_price='sqrt(2)/(4nu^2)',
        cyclic_resonant_response=True,full_original_heat_source=True,
        universal_full_vector_bound='108 ||u0||2^2/(nu^2 kappa_horizontal^2)',
        actual_nonlinear_mean_identified_with_reference=False)


def original_hidden_fixture():
    result=[]
    for nu,N,A,phase in [(Q(1),1,Q(1),1),(Q(2,7),2,Q(3,2),-1),(Q(3,2),5,Q(-2),1)]:
        base=[f.mul(parent.harmonic((0,1,0)),parent.harmonic((0,0,1))),
            f.scale(phase,f.mul(parent.harmonic((2,0,0)),parent.harmonic((0,0,1)))),{}]
        w=scale_field(base,N,A);solution,_,_=generated_parent(w,nu)
        tangent,_=parent.nonlinear(w)
        acceleration=list(map(parent.mean_plane,tangent))
        kernel=e.heat_convolution({(7*nu*N*N,0):Q(1)},5*nu*N*N)
        for k,v in solution.items():
            for i,poly in enumerate(v):equal(poly,pscale(acceleration[i].get(k,f.ZERO),kernel),'entire original mean response, all heat ages')
        W1=s.Integer(0)
        for k in solution:
            norms=squared_norm(tuple(row.get(k,f.ZERO) for row in acceleration)[:2])
            W1+=s.sqrt(sum(j*j for j in k))*s.sqrt(s.Rational(norms))
        integral=s.Rational(e.integral_infinity(kernel))
        expected=s.Rational(3)*s.Rational(A*A)/(70*s.Rational(nu*nu)*N*N)
        zero(W1*integral-expected,'exact all-time parent gradient Wiener price')
        result.append(dict(nu=str(nu),frequency=N,amplitude=str(A),phase=phase,
            all_time_W1_price=str(expected),source_energy=str(energy_horizontal(w))))
    return result


def physical_remainder():
    w=packet_field()
    m=[parent.harmonic((0,1,0)),parent.harmonic((1,0,0),True),parent.harmonic((1,1,0))]
    u=[f.add(x,y) for x,y in zip(m,w)]
    N,pressure=parent.nonlinear(u)
    f.equal(pressure,f.tensor_pressure(f.tensor(u,u)),'actual full-fluid canonical pressure retained')
    h=[{k:z*Q(1,2)**sum(j*j for j in k) for k,z in row.items()} for row in w]
    b=[f.add(x,f.scale(-1,y)) for x,y in zip(w,h)]

    def force(tensor):
        raw=pm.tensor_divergence(tensor);p=f.tensor_pressure(tensor)
        return [parent.mean_plane(f.add(f.scale(-1,raw[i]),f.scale(-1,f.diff(p,i)))) for i in range(3)]

    residual=force([[f.add(f.mul(m[i],m[j]),f.mul(h[i],b[j]),f.mul(b[i],h[j]),f.mul(b[i],b[j]))
                         for j in range(3)] for i in range(3)])
    reference=force(f.tensor(h,h))
    for i in range(2):
        f.equal(parent.mean_plane(N[i]),f.add(reference[i],residual[i]),
            'full actual horizontal mean retains self-interaction and both shared cross terms')
    require(any(residual[:2]),'the nonlinear mean remainder must not disappear')
    hall=[{k:z*Q(1,2)**sum(j*j for j in k) for k,z in row.items()} for row in u]
    ball=[f.add(x,f.scale(-1,y)) for x,y in zip(u,hall)]
    full_ref=force(f.tensor(hall,hall))
    full_rem=force(pm.matrix_add(f.tensor(hall,ball),f.tensor(ball,hall),f.tensor(ball,ball)))
    for i in range(3):
        f.equal(parent.mean_plane(N[i]),f.add(full_ref[i],full_rem[i]),
            'entire vector mean remainder retains both common-phase cross terms and all components')
    pref=force(f.tensor(w,w))[:2]+[{}]
    omega=f.curl(u);B=f.jac(u);Bp=f.jac(pref)
    nu=Q(2,7);Ut=[f.add(v,f.scale(nu,f.lap(a))) for v,a in zip(N,u)]
    rate=2*rational(pm.mean(f.dot(omega,f.curl(Ut))))
    Pal=sum((rational(pm.mean(f.dot([f.diff(a,j) for a in omega],[f.diff(a,j) for a in omega]))) for j in range(3)),Q(0))
    gp=rational(pm.mean(f.dot(omega,f.matvec(Bp,omega))))
    full=rational(pm.mean(f.dot(omega,f.matvec(B,omega))))
    gr=full-gp
    require(rate+2*rational(nu)*Pal==2*gp+2*gr,'complete physical enstrophy identity with pressure and viscosity')
    d,a,Z,P,Gp,Gr,nuv=s.symbols('delta alpha Z Pal Gp Gr nu',real=True)
    rateZ=-2*nuv*P+2*Gp+2*Gr
    zero(d*rateZ-2*a*d*Z+nuv*d*P-(d*(2*Gr-nuv*P)-2*d*(a*Z-Gp)),
         'discounted full enstrophy retains its exact unused known-parent slack')
    return dict(actual_mean_equation='m_hprime=nu Delta_h m_h-P_h div_h(m_h tensor m_h+average_z(w_h tensor w_h))',
        reference_subtraction='Rprime-nu Delta_h R=-P_h div_h(m_h tensor m_h+average_z(h_h tensor b_h+b_h tensor h_h+b_h tensor b_h))',
        remainder_initial_value='R(0)=0 after retaining exp(nu t Delta_h)m_h(0) separately',
        full_vector_remainder='Rprime-nu Delta_h R=-P_mean div_h average_z(h_h tensor b+b_h tensor h+b_h tensor b), h=heat(u0), b=u-h',
        full_vector_remainder_checked=True,canonical_pressure_modes=len(pressure),nonzero_remainder_modes=len(set().union(*residual[:2])),
        full_kinetic_nonlinear_work=str(pm.mean(f.dot(u,N))),
        physical_enstrophy_identity_checked=True,
        discounted_remaining_bill='int delta*(2 int omega.grad(u-p_h).omega - nu Pal)',
        remaining_bill_paid=False,full_joint_forecast_M1_paid=False)


def same_path_factorization():
    a,b,c,d=s.symbols('a b c d',real=True)
    E=s.Matrix([[0,1],[0,0]]);F=E.T;I=s.eye(2)
    known=(I+b*F)*(I+a*E)
    full=(I+(b+d)*F)*(I+(a+c)*E)
    remainder=known.inv()*full
    for z in known*remainder-full:zero(z,'exact ordered deformation reconstruction')
    zero(known.det()-1,'known divergence-free parent determinant')
    naive=(I+d*F)*(I+c*E)
    require((known*naive-full).subs({a:1,b:1,c:1,d:1})!=s.zeros(2),'discarding conjugation must fail')
    return dict(actual_ODE='Jprime=(Bp+Br)J on the SAME actual material or additive-noise path',
        elimination='Fpprime=Bp Fp; K=Fp^-1 J; Kprime=(Fp^-1 Br Fp)K',
        original_reserve='R_p(t)=Gamma-int_0^t A1(p_h(s))ds>=0, without clock reset',
        pathwise_price='||Fp||op,||Fp^-1||op<=exp(Gamma)',
        noncommuting_remainder_retained=True,matrix_fixture_is_an_NS_solution=False,
        arbitrary_regenerated_parent_price=False)


def main():
    print(json.dumps(dict(analytic_kernel=kernel_and_schur(),full_fixtures=complete_fixtures(),
        hidden_parent_heat_response=original_hidden_fixture(),full_vector=full_vector_fixtures(),
        physical_history=physical_remainder(),
        same_actual_path=same_path_factorization(),
        scope='all-frequency analytic reference payment; exact finite checks; full actual nonlinear mean/remainder remains OPEN'),
        indent=2,sort_keys=True))

if __name__=='__main__':main()
