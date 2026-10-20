#!/usr/bin/env python3
"""Actual material-vorticity covariance, control comparison and signed payment.

Exact scalar, matrix, Lie-operator and full NS Fourier coefficients are checked.
Stochastic construction, positive parabolic comparison, all-history inequalities
and the physical continuation connection remain analytic in README.md. The
arbitrary-data original-resource price is open; no new Lean theorem is claimed.
"""

import json
import sympy as s



def zero(v,label):
    if s.simplify(s.expand(v))!=0:raise ArithmeticError((label,v))


def zero_matrix(M,label):
    for v in M:zero(v,label)


def inner(A,B):return sum(a*b for a,b in zip(A,B))


def phase_pair_closure():
    nu,N,phase=s.symbols('nu N phase',positive=True)
    w=s.Matrix(s.symbols('w0:3',real=True))
    G=s.Matrix(3,3,s.symbols('g0:9',real=True))
    dd=s.Matrix(s.symbols('dd0:3',real=True))
    qv=s.zeros(3)
    for j in range(3):
        a=s.eye(3)[:,j];k=N*s.eye(3)[:,(j+1)%3]
        B=a*k.T
        zero_matrix(B*B,'the selected vector-form stretching square vanishes')
        lie_square=s.zeros(3,1)
        for phase_function in [s.cos(phase),s.sin(phase)]:
            fp=s.diff(phase_function,phase)
            Lie=phase_function*G*a-fp*B*w
            qv+=Lie*Lie.T
            lie_square+=phase_function**2*dd-2*phase_function*fp*B*(G*a)+fp**2*B*B*w
        zero_matrix(lie_square-dd,'full two-form/vector Lie square, not the covector square')
    Q=s.diag(w[1]**2,w[2]**2,w[0]**2)
    zero_matrix(qv-G*G.T-N*N*Q,'all phase-pair covariance terms, including gradient cancellations')
    product_laplacian_extra=2*nu*G*G.T
    zero_matrix(2*nu*qv-product_laplacian_extra-2*nu*N*N*Q,
                'the complete matrix Ito closure after the diffusion product rule')
    return {'closed_equation':'L_u C=(grad u)C+C(grad u)^T+2nu N^2 diag(C22,C33,C11)',
            'scope':'same-point second moment of the actual material curl; every gradient cross term retained',
            'unclosed_physics':'the full actual velocity gradient and its original-data history price'}


def curved_phase_family():
    x=s.symbols('x0:3',real=True)
    theta=s.Function('theta')(x[1],x[2])
    w=s.Matrix([s.Function('w'+str(i))(*x) for i in range(3)])
    m=s.Matrix([s.Function('m'+str(i))(*x) for i in range(3)])
    a=s.eye(3)[:,0]
    def vec_lie(v,w):return w.jacobian(x)*v-v.jacobian(x)*w
    def form_lie(v,m):return m.jacobian(x)*v+v.jacobian(x).T*m
    vv=s.zeros(3,1);mm=s.zeros(3,1);qv=s.zeros(3)
    for f in [s.cos(theta),s.sin(theta)]:
        sigma=a*f
        vv+=vec_lie(sigma,vec_lie(sigma,w))
        mm+=form_lie(sigma,form_lie(sigma,m))
        L=vec_lie(sigma,w)
        qv+=L*L.T
    zero_matrix(vv-s.diff(w,x[0],2),'the whole curved-phase two-form Lie square')
    zero_matrix(mm-s.diff(m,x[0],2),'the whole curved-phase one-form Lie square')
    g=s.Matrix([s.diff(theta,c) for c in x])
    dw=s.diff(w,x[0])
    zero_matrix(qv-dw*dw.T-(g.dot(w))**2*a*a.T,
                'curvature does not remove the positive covariance source')
    # A continuous-frequency, everywhere balanced variant uses two
    # curved phases per carrier; no integer switching is necessary.
    N,z=s.symbols('N z',real=True)
    phase_grads=[s.diff(N*s.sin(z),z),s.diff(N*s.cos(z),z)]
    zero(sum(v*v for v in phase_grads)/2-N*N/2,
         'balanced periodic curved phases give constant covariance production')
    L=s.Matrix(3,3,s.symbols('l0:9',real=True))
    h=s.Matrix(s.symbols('h0:3',real=True));a=s.Matrix(s.symbols('a0:3',real=True))
    C=L*L.T
    source=(h.T*C*h)[0]*a*a.T
    v=s.Matrix(s.symbols('v0:3',real=True))
    zero((v.T*source*v)[0]-a.dot(v)**2*(L.T*h).dot(L.T*h),
         'every curved-phase source is positive for every positive covariance')
    return {'family':'constant a_l, sum a_l tensor a_l=I; smooth periodic cos(theta_l),sin(theta_l), a_l.grad theta_l=0',
            'exact_generator':'sum L_sigma^2=Delta for both velocity one-forms and material vorticity',
            'full_matrix_source':'Q_theta(C)=sum_l (grad theta_l)^T C(grad theta_l) a_l tensor a_l >=0',
            'whole_history_dominance':'C_theta-C_add=2nu integral T_u(t,s)[Q_theta(C_theta(s))]ds >=0, same initial law and same actual fluid; T_u is the positive additive matrix propagator',
            'scope':'all actual amplitudes and supplied smooth prefixes; deterministic smooth phase feedback allowed if the exact transverse generator identities remain valid; not arbitrary random feedback',
            'balanced_continuous_variant':'theta_j,1=N(t)sin(x_(j+1)), theta_j,2=N(t)cos(x_(j+1)), each carrier e_j/sqrt(2); Q=(N(t)^2/2)diag(C22,C33,C11)',
            'meaning':'phase controls cannot lower material-vorticity covariance relative to additive noise; this is not an ordering of velocity L4 moments',
            'zero_creation':'for nonzero a_l, trace Q=0 exactly when C grad theta_l=0 for every l; reached covariance nullspaces, not the visible physical direction alone, matter',
            'trust':'operator and positivity coefficients exact; positive parabolic propagator and full stochastic history comparison analytic'}


def regularization_seeds():
    x=s.symbols('x0:3',real=True)
    def curl(v):return s.Matrix([s.diff(v[2],x[1])-s.diff(v[1],x[2]),s.diff(v[0],x[2])-s.diff(v[2],x[0]),s.diff(v[1],x[0])-s.diff(v[0],x[1])])
    cov=s.zeros(3)
    for j in range(3):
        for phase in [s.cos(x[(j+1)%3]),s.sin(x[(j+1)%3])]:
            h=s.zeros(3,1);h[j]=phase
            v=curl(h)
            zero_matrix(curl(v)-h,'every positive covariance seed is a genuine periodic curl')
            zero(sum(s.diff(v[i],x[i]) for i in range(3)),'every seed velocity is solenoidal')
            cov+=h*h.T
    zero_matrix(cov-s.eye(3),'six finite-energy original seeds realize isotropic covariance')
    return {'construction':'m0=u0+sqrt(delta)sum_l xi_l curl(h_l), independent centered unit-variance xi_l',
            'initial_covariance':'E(curl m0 tensor curl m0)=omega0 tensor omega0+delta I; E m0=u0',
            'initial_trace_cost':'||omega0||_2^2+3delta, normalized torus volume',
            'scope':'genuine auxiliary original state with the same physical mean; extra original seed retained, not refreshed at seams; periodic only'}


def whole_history_cost():
    nu,N,a,t=s.symbols('nu N a t',positive=True)
    x=s.symbols('x0:3',real=True)
    U=s.Matrix([s.sin(x[2])+s.cos(x[1]),s.sin(x[0])+s.cos(x[2]),s.sin(x[1])+s.cos(x[0])])
    A=U.jacobian(x);S=(A+A.T)/2
    curl=s.Matrix([s.diff(U[2],x[1])-s.diff(U[1],x[2]),s.diff(U[0],x[2])-s.diff(U[2],x[0]),s.diff(U[1],x[0])-s.diff(U[0],x[1])])
    zero_matrix(curl-U,'the whole-history mean is the actual Beltrami field')
    pressure=-(U.dot(U)-3)/2
    zero_matrix(A*U+s.Matrix([s.diff(pressure,c) for c in x]),'the whole-history mean retains its canonical nonlinear pressure')
    for i in range(3):
        zero(S[i,i],'zero diagonal of the full actual strain')
        for j in range(i+1,3):
            terms=s.Add.make_args(s.expand(S[i,j]))
            if len(terms)!=2 or any(abs(term.as_coeff_Mul()[0])!=s.Rational(1,2) for term in terms):
                raise ArithmeticError('Gershgorin strain bound needs exactly two half-amplitude trigonometric terms')
    # Each off-diagonal entry is at most one in absolute value, so
    # the symmetric row bound is two. This norm step is analytic.
    exponent=2*nu*N*N*t-4*a*(1-s.exp(-nu*t))/nu
    zero(s.diff(exponent,t)-(2*nu*N*N-4*a*s.exp(-nu*t)),
         'entire actual regular-mean lower comparison, not an initial Taylor rate')
    Gamma=2*nu*N*N*t
    zero(s.diff(Gamma,t)-2*nu*N*N,'the exact original control action is carried through time')
    lam,T=s.symbols('lambda T',positive=True)
    zero((2*nu*(lam*N)**2)*(T/lam**2)-2*nu*N*N*T,
         'a scale-following critical episode has a nonzero scale-independent action')
    M,theta=s.symbols('M theta',nonnegative=True)
    # A frequency-square chosen to dominate the instantaneous strain is
    # a scalar control rule, not a proved fluid resource bound.
    desired=1+M/nu
    zero(2*nu*desired-(2*nu+2*M),'pointwise strain domination repackages its time integral')
    return {'actual_mean':'u=a exp(-nu t)U, curl U=U, with its full exact canonical Beltrami pressure',
            'strain_bound':'||S(u)||_op<=2a exp(-nu t)',
            'whole_history_lower_bound':'E||curl m(t)||_2^2 >=||omega0||_2^2 exp[2nu N^2t-(4a/nu)(1-exp(-nu t))]',
            'finite_witness':'a=nu=t=1,N=8 gives W2(t)>=3exp(124), while physical enstrophy is 3exp(-2)',
            'physical_scope':'one uninterrupted actual globally regular unforced mean at every N; growth is auxiliary material covariance, not physical blowup',
            'coercivity':'||omega(t)||_2^2<=exp(Gamma(t))integral tr R; Gamma=2nu integral N(t)^2 dt cannot be discarded',
            'fixed_frequency_filter':'under u_L=L u(L^2t,Lx), the corrected mixing rate is 2nu N^2/L^2 in rescaled variables',
            'adaptive_filter':'pointwise frequency-square>=||S||infinity/nu forces Gamma>=2 integral||S||infinity; no new original-data price follows',
            'unpaid':'finite original-data weighted strain/covariance price; no actual unforced singular history constructed'}


def actual_nonlinear_prefix_check():
    from solenoidal_geometric_cost import f,pm,Q,harmonic,add,eqv
    from cyclic_pressure_history import velocity_time_jets
    p,q,h=harmonic((1,0,1)),harmonic((0,1,-1)),harmonic((1,1,0))
    U=[f.add(f.scale(-1,p),f.scale(-1,q),f.scale(Q(1)/8,h)),
       f.add(f.scale(-1,q),f.scale(Q(-1)/8,h)),
       f.add(p,f.scale(-1,q),harmonic((1,0,0)))]
    u=[f.scale(240,p) for p in U]
    jets,pressures=velocity_time_jets(u,Q(1),1)
    w=f.curl(u);w1=f.curl(jets[1]);A=f.jac(u)
    expected=add([f.lap(p) for p in w],
                 [f.scale(-1,f.adv(u,p)) for p in w],f.matvec(A,w))
    eqv(w1,expected,'the full actual NS pressure jet gives the exact mean vorticity equation')
    N=2;noise=[]
    for j in range(3):
        k=[0,0,0];k[(j+1)%3]=N
        for kind in ['cos','sin']:
            sigma=[{},{},{}];sigma[j]=harmonic(tuple(k),kind)
            noise.append([f.add(f.adv(sigma,p),f.scale(-1,f.adv(w,sigma[i]))) for i,p in enumerate(w)])
    C=[[f.mul(w[i],w[j]) for j in range(3)] for i in range(3)]
    traces=[]
    for i in range(3):
        for j in range(3):
            direct=f.add(f.mul(w1[i],w[j]),f.mul(w[i],w1[j]),
                         f.scale(2,f.add(*(f.mul(n[i],n[j]) for n in noise))))
            rhs=f.add(f.lap(C[i][j]),f.scale(-1,f.adv(u,C[i][j])),
                      *(f.mul(A[i][k],C[k][j]) for k in range(3)),
                      *(f.mul(C[i][k],A[j][k]) for k in range(3)))
            if i==j:rhs=f.add(rhs,f.scale(2*N*N,C[(i+1)%3][(i+1)%3]))
            f.equal(direct,rhs,('full actual covariance entry',i,j))
            if i==j:traces.append(pm.mean(direct))
    Z=pm.mean(f.dot(w,w));stretch=pm.mean(f.dot(w,f.matvec(A,w)))
    if sum(traces)!=2*stretch+2*N*N*Z:
        raise ArithmeticError('whole matrix trace retains actual nonlinear stretching')
    return {'datum':'240 times the specified three-coordinate physical-burst datum, viscosity 1',
            'physical_pressure_modes':len(pressures[0]),'full_actual_tangent_modes':len(set().union(*(p.keys() for p in jets[1]))),
            'covariance_entries_checked':9,'initial_physical_enstrophy':str(Z),
            'actual_signed_stretching':str(stretch),'initial_auxiliary_vorticity_energy_rate':str(sum(traces)),
            'trust':'full actual NS jet and all generated modes exact; this validates local coefficients, not the independent full-history comparison theorem'}


def partial_covariance_correction():
    nu,r=s.symbols('nu r',positive=True)
    d0,d1,d01,d02,d12=s.symbols('d0 d1 d01 d02 d12',real=True)
    D=s.Matrix([[d0,d01,d02],[d01,d1,d12],[d02,d12,-d0-d1]])
    p0,p1,p01,p02,p12=s.symbols('p0 p1 p01 p02 p12',real=True)
    S=s.Matrix([[p0,p01,p02],[p01,p1,p12],[p02,p12,-p0-p1]])
    o0,o1,o2=s.symbols('o0:3',real=True)
    Omega=s.Matrix([[0,o0,o1],[-o0,0,o2],[-o1,-o2,0]])
    A=S+Omega;T=r*s.eye(3)/3+D
    G=s.Matrix(3,3,s.symbols('g0:9',real=True))
    physical_gradient=G*G.T
    LT=A*T+T*A.T-nu*physical_gradient
    Lr=s.trace(LT);LD=LT-Lr*s.eye(3)/3
    d2=inner(D,D)
    LPhi=Lr+inner(D,LD)/r-d2*Lr/(2*r*r)
    q=inner(T,T)/r**2
    DPhi=(s.Rational(5,6)-q/2)*s.eye(3)+T/r
    production=(s.Rational(8,3)-d2/r**2)*inner(S,D)+2*inner(S,D*D)/r
    zero(LPhi-production+nu*inner(DPhi,physical_gradient),
         'the partial-memory tensor retains the exact full physical dissipation, strain and rotation')
    phi=lambda M:s.trace(M)+inner(M-s.trace(M)*s.eye(3)/3,M-s.trace(M)*s.eye(3)/3)/(2*s.trace(M))
    H=s.Matrix(3,3,s.symbols('h0:9',real=True));eps=s.symbols('eps',real=True)
    zero(s.diff(phi(T+eps*H),eps).subs(eps,0)-inner(DPhi,H),
         'the exact matrix derivative used for comparison and physical palinstrophy')
    p=s.symbols('p0:3',nonnegative=True);q=sum(v*v for v in p)
    for i in range(3):
        gi=s.Rational(5,6)-q/2+p[i]
        zero(gi-s.Rational(1,3)-((1-q)/2+p[i]),'the lower positive matrix-derivative coefficient')
        zero(s.Rational(4,3)-gi-((1-p[i])**2+sum(p[j]**2 for j in range(3) if j!=i))/2,
             'the upper matrix-derivative bound is a sum of squares')
    zero((sum(p))**2-q-2*sum(p[i]*p[j] for i in range(3) for j in range(i+1,3)),
         'unit-trace positive eigenvalues have q<=1')
    q0,delta=s.symbols('q0 delta',nonnegative=True)
    r0=q0+3*delta/2
    initial=r0+q0*q0/(3*r0)
    zero(4*q0/3+3*delta/2-initial-delta*q0/(2*r0),
         'finite original-data stock with the single retained isotropic seed')
    x=s.symbols('x',real=True)
    rx=s.Function('r')(x);ds=[s.Function('d'+str(j))(x) for j in range(5)]
    Dx=s.Matrix([[ds[0],ds[2],ds[3]],[ds[2],ds[1],ds[4]],[ds[3],ds[4],-ds[0]-ds[1]]])
    phix=rx+inner(Dx,Dx)/(2*rx)
    chain=-nu*s.diff(phix,x,2)+nu*(1-inner(Dx,Dx)/(2*rx**2))*s.diff(rx,x,2)
    chain+=nu*inner(Dx,s.diff(Dx,x,2))/rx
    matching=s.diff(Dx,x)-Dx*s.diff(rx,x)/rx
    zero(chain+nu*inner(matching,matching)/rx,'the complete partial-stock diffusion coefficient')
    Pi,d,theta=s.symbols('Pi d theta',real=True)
    zero((Pi-d)-(Pi-theta*d)+(1-theta)*d,'the carried signed payment retains its fixed physical diffusion share')
    return {'state':'T=(C_add+omega tensor omega)/2=omega tensor omega+(1/2)Cov(curl m)',
            'complete_tensor_equation':'L_u T=(grad u)T+T(grad u)^T-nu sum_j partial_j omega tensor partial_j omega',
            'stock':'Phi(T)=r+|dev T|^2/(2r), J=integral Phi(T)',
            'coercivity':'(4/3)|omega|^2<=Phi(T); I/3<=D Phi(T)<=4I/3 for positive-semidefinite T with positive trace',
            'whole_history_control_dominance':'the same partial stock from any admissible transverse phase family is no smaller than the additive one, pointwise in space and time',
            'complete_signed_production':'Pi=integral[(8/3-|D|^2/r^2)S:D+2 S:D^2/r]',
            'complete_dissipation':'d=nu integral D Phi(T):sum_j partial_j omega tensor partial_j omega +(nu/r)sum_j|partial_j D-(D/r)partial_j r|^2; Jprime+d=Pi',
            'positive_physical_share':'d >=(nu/3)||grad omega||_2^2 plus the full covariance-shape diffusion',
            'finite_initial_stock':'J0<=(4/3)||omega0||_2^2+(3/2)delta, normalized torus volume; the seed is added only once',
            'main_OPEN_price':'fix 0<=theta<1 before the future; integral_0^t(Pi-theta*d)<=B(u0,nu,H) for every actual prefix and every t<=S<=H',
            'conditional_consumer':'a finite original B implies physical enstrophy<=Z0+(9/8)delta+(3/4)B on every prefix; no new L4 adapter is required',
            'trust':'full matrix derivative and reaction coefficients exact; stochastic covariance, comparison, integral identities and H1 adapter remain analytic, not new Lean certification',
            'limitation':'the signed original-data price is not proved; retaining one-half of the covariance does not automatically control later feedback'}


def uninterrupted_partial_history():
    z,t,nu,a,k=s.symbols('z t nu a k',positive=True)
    r0=a*a*k*k;rho=s.exp(-4*nu*k*k*t);decay=s.exp(-2*nu*k*k*t)
    u=a*s.exp(-nu*k*k*t)*s.Matrix([s.sin(k*z),s.cos(k*z),0])
    A=s.zeros(3);A[:,2]=s.diff(u,z)
    w=k*u
    C=r0*s.Matrix([[1-rho*s.cos(2*k*z),rho*s.sin(2*k*z),0],
                   [rho*s.sin(2*k*z),1+rho*s.cos(2*k*z),0],[0,0,0]])/2
    zero_matrix(s.diff(u,t)-nu*s.diff(u,z,2),'the entire coherent physical evolution is unforced NS')
    zero_matrix(s.diff(C,t)-nu*s.diff(C,z,2)-A*C-C*A.T,'the same actual additive covariance solves its whole evolution')
    zero_matrix(C.subs(t,0)-w.subs(t,0)*w.subs(t,0).T,'the coherent covariance starts from the actual deterministic curl')
    T=(C+w*w.T)/2;r=s.trace(T)
    zero_matrix(s.diff(T,t)-nu*s.diff(T,z,2)-A*T-T*A.T+nu*s.diff(w,z)*s.diff(w,z).T,
                'the partial-memory tensor retains the complete physical gradient source')
    D=T-r*s.eye(3)/3
    Phi=s.simplify(s.trigsimp(r+inner(D,D)/(2*r)))
    q=s.simplify(s.trigsimp(inner(T,T)/r**2))
    DPhi=(s.Rational(5,6)-q/2)*s.eye(3)+T/r
    physical=s.simplify(s.trigsimp(nu*inner(DPhi,s.diff(w,z)*s.diff(w,z).T)))
    matching=s.diff(D,z)-D*s.diff(r,z)/r
    shape=s.simplify(s.trigsimp(nu*inner(matching,matching)/r))
    S=(A+A.T)/2
    Pi=(s.Rational(8,3)-inner(D,D)/r**2)*inner(S,D)+2*inner(S,D*D)/r
    zero(Pi,'the complete signed production vanishes over the uninterrupted actual coherent history')
    zero(Phi-r0*(1+decay)*(13+3*decay**2)/24,'the corrected whole-history stock')
    zero(physical-nu*r0*k*k*decay*(s.Rational(13,12)-decay/2-decay**2/4),
         'the retained physical palinstrophy is actually paid')
    zero(shape-nu*r0*k*k*(1+decay)*decay**2,'the distinct geometric covariance diffusion is actually paid')
    zero(s.diff(Phi,t)+physical+shape,'one original stock pays BOTH costs along the complete actual history')
    return {'actual_mean':'same exact unforced helical heat family, all amplitudes and positive integer physical frequencies k',
            'same_initial_state':'deterministic original curl, r>0 throughout; no extra seed and no resetting',
            'stock':'J=(a^2 k^2/24)(1+s)(13+3s^2), s=exp(-2nu k^2t)',
            'physical_payment':'nu a^2 k^4 s(13/12-s/2-s^2/4)',
            'shape_payment':'nu a^2 k^4(1+s)s^2',
            'identity':'Jprime+physical_payment+shape_payment=0 for every t>=0',
            'original_allowance':'B=0, J0=(4/3)a^2 k^2; both payments use this one original account',
            'scope':'entire actual known regular family, not a nonperturbative interacting-parent payment or arbitrary-data theorem'}


def original_energy_closure():
    nu=s.symbols('nu',positive=True)
    kappa,E,J,Z,d=s.symbols('kappa E J Z d',nonnegative=True)
    Pi=s.symbols('Pi',real=True)
    multiplier=s.exp(kappa*E/(2*nu))
    rate=s.diff(multiplier,E)*(-2*nu*Z)*J+multiplier*(Pi-d)
    zero(rate-multiplier*(Pi-d-kappa*Z*J),
         'the original physical energy integrating factor retains the entire unpaid production')
    D=s.Matrix([[s.Symbol('d00'),s.Symbol('d01'),s.Symbol('d02')],
                [s.Symbol('d01'),s.Symbol('d11'),s.Symbol('d12')],
                [s.Symbol('d02'),s.Symbol('d12'),s.Symbol('d22')]])
    force=s.Matrix(s.symbols('f0:3',real=True));omega=s.Matrix(s.symbols('w0:3',real=True))
    zero(inner(D,force*omega.T+omega*force.T)-2*force.dot(D*omega),
         'the full curl-force work survives even when kinetic force work is zero')
    return {'candidate':'R=exp(kappa_init*||u||_2^2/(2nu))*J, with kappa_init fixed from original data, viscosity and horizon',
            'exact_rate':'Rprime=exp(kappa_init*E/(2nu))*(Pi-d-kappa_init*Z*J)',
            'sufficient_OPEN_estimate':'Pi<=(1/2)d+kappa_init*Z*J along every actual compatible history',
            'conditional_continuation_bound':'Z(t)<=(3/4)J0 exp(kappa_init*E0/(2nu)) on every prefix',
            'forced_defect':'the tensor equation adds curl(f) tensor omega+omega tensor curl(f), the scalar production adds 2curl(f).D Phi(T)omega, and the energy law adds 2 integral u.f; zero kinetic work does not remove the curl-force term',
            'limitation':'neither a finite original-data kappa_init satisfying the inequality nor the weaker full signed-history price is proved; a coefficient read from uncontrolled future norms is not a solution'}


if __name__=='__main__':
    print(json.dumps({'phase_pair_closure':phase_pair_closure(),
                      'transverse_phase_family':curved_phase_family(),
                      'genuine_initial_regularization':regularization_seeds(),
                      'whole_history_noise_cost':whole_history_cost(),
                      'actual_nonlinear_prefix':actual_nonlinear_prefix_check(),
                      'partial_covariance_correction':partial_covariance_correction(),
                      'uninterrupted_partial_history':uninterrupted_partial_history(),
                      'original_energy_closure':original_energy_closure(),
                      'status':'material covariance comparison and partial-memory balance analytic with exact checks; complete original-data signed production price OPEN'},indent=2,sort_keys=True))
