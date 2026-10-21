"""Regularized directional strain, signed pressure work and an actual NS test.

Finite tensor/Fourier identities and a rational sign enclosure are exact.
The PDE identities, continuation implication and actual local interval are
analytic in README.md, not new Lean certification or a full-history payment.
"""
from fractions import Fraction as Q
import json
import sympy as s

from current_spectrum_renewal import lap, nonlinear, tangent, require, zero
from cyclic_pressure_history import velocity_time_jets
from helicity_renewal import modes
from solenoidal_geometric_cost import add, scale, eqv, f, harmonic, pm


def mean(v): return s.Rational(pm.mean(v))
def derivative(v, j): return [f.diff(z, j) for z in v]
def pointwise_product(a, v): return [f.mul(a, z) for z in v]


def quotient_law():
    delta, nu = s.symbols('delta nu', positive=True)
    w = s.Matrix(s.symbols('w0:3', real=True))
    B = s.Matrix(3, 3, s.symbols('B0:9', real=True))
    H = s.Matrix(3, 3, s.symbols('H0:9', real=True))
    dw = [s.Matrix(s.symbols(f'dw{j}_0:3', real=True)) for j in range(3)]
    dB = [s.Matrix(3, 3, s.symbols(f'dB{j}_0:9', real=True)) for j in range(3)]
    m2 = w.dot(w)+delta
    m, n = s.sqrt(m2), w/s.sqrt(m2)
    spin=s.Matrix([[0,-w[2]/2,w[1]/2],[w[2]/2,0,-w[0]/2],[-w[1]/2,w[0]/2,0]])
    for z in spin*n:zero(z,'the physical skew gradient annihilates its own curl direction')
    dn = [n.jacobian(w)*v for v in dw]
    dm = [w.dot(v)/m for v in dw]
    K = sum(v.dot(v)/m2-w.dot(v)**2/m2**2 for v in dw)
    zero(K-sum(v.dot(v) for v in dn)-delta*sum(v*v for v in dm)/m2**2,
         'the nonnegative diffusion defect keeps normalization gradients')
    a = (n.T*B*n)[0]
    chain_n = n.jacobian(w)*(B*w)-nu*s.Matrix([
        sum((v.T*s.hessian(z, w)*v)[0] for v in dw) for z in n])
    drift = sum((w.dot(v)/m2*dn[j] for j, v in enumerate(dw)), s.zeros(3, 1))
    expected_n = B*n-a*n+nu*K*n+2*nu*drift
    for z in chain_n-expected_n:
        zero(z, 'full quotient diffusion and vorticity production')
    chain_b = (-B*B-H)*n+B*chain_n-2*nu*sum(
        (dB[j]*dn[j] for j in range(3)), s.zeros(3, 1))
    expected_b = -a*B*n-H*n+nu*K*B*n+2*nu*B*drift-2*nu*sum(
        (dB[j]*dn[j] for j in range(3)), s.zeros(3, 1))
    for z in chain_b-expected_b:
        zero(z, 'B squared cancels only with the actual NS vorticity equation')
    force = s.Matrix(s.symbols('curlf0:3', real=True))
    gradf = s.Matrix(3, 3, s.symbols('gradf0:9', real=True))
    residual = gradf*n+B*force/m-(B*n)*w.dot(force)/m2
    for z in gradf*n+B*n.jacobian(w)*force-residual:
        zero(z, 'a modified momentum equation retains its full force residual')
    return dict(
        definitions='delta>0 fixed,m=sqrt(|omega|^2+delta),n=omega/m,B=grad u,b=Bn=Sn,a=n.Sn',
        law='(D_t-nu Delta)b=-a b-Hess(p)n+nu K b+2nu B[(gradlog m.grad)n]-2nu sum_j(partial_jB)(partial_jn)',
        nonnegative_K='K=sum_j[|partial_jomega|^2/m^2-(omega.partial_jomega)^2/m^4]=|grad n|^2+delta|grad m|^2/m^4',
        stock='J_delta=int |b|^2 is nonnegative,J_delta(0)<=Z0;this does not give its future bound',
        force_residual='grad(f)n+B curl(f)/m-b[omega.curl(f)/m^2]',
        scope='chain rules exact;actual unforced PDE identities analytic;delta never resets with the evolving flow')


def pressure_product_rule():
    b = s.Matrix(s.symbols('b0:3', real=True))
    n = s.Matrix(s.symbols('n0:3', real=True))
    gp = s.Matrix(s.symbols('gp0:3', real=True))
    db = s.Matrix(3, 3, s.symbols('db0:9', real=True))
    dn = s.Matrix(3, 3, s.symbols('dn0:9', real=True))
    H = s.Matrix(3, 3, s.symbols('Hp0:9', real=True))
    eta = s.symbols('eta', real=True)
    de = s.Matrix(s.symbols('de0:3', real=True))
    flux_div = sum(de[i]*b[i]*n[j]*gp[j]+eta*db[i, i]*n[j]*gp[j]
                   +eta*b[i]*dn[j, i]*gp[j]+eta*b[i]*n[j]*H[i, j]
                   for i in range(3) for j in range(3))
    defect = eta*(s.trace(db)*n+dn*b).dot(gp)+b.dot(de)*n.dot(gp)
    zero(flux_div-defect-eta*(b.T*H*n)[0], 'localized signed pressure product rule')
    return dict(
        whole_domain='-int b.Hess(p)n=int[(div b)n+(b.grad)n].grad p',
        divergence='div b=sum_ij(partial_i n_j)(partial_j u_i),using div u=0',
        localized_extra='int(b.grad eta)(n.grad p);energy also retains (1/2)int(partial_t eta+u.grad eta+nu Delta eta)|b|^2',
        retained_information='both strain components and normalization gradients;n need not be a unit vector',
        exact_cancellation='spatially constant n cancels whole-domain pressure work;constant unit direction alone need not make regularized n constant',
        unpaid='signed direction/normalization pressure work and all viscous correlations remain;no free absorption asserted')


def seeds():
    sx, cx = harmonic((1, 0, 0)), harmonic((1, 0, 0), 'cos')
    sz, cz = harmonic((0, 0, 1)), harmonic((0, 0, 1), 'cos')
    U = [cz, sz, {}]
    V = [f.mul(cx, sz), {}, f.add(cx, f.scale(-1, f.mul(sx, cz)))]
    W = [harmonic((0, 1, 0)), {}, {}]
    for v in U, V, W:
        f.equal(pm.divergence(v), {}, 'each actual seed is incompressible')
    eqv(nonlinear(U), [{}, {}, {}], 'the reference has zero nonlinear acceleration')
    return U, V, W


def shape_coefficients():
    U, V, W = seeds()
    B, C = f.jac(U), f.jac(V)
    w, v = f.curl(U), f.curl(V)
    eqv(w, scale(-1, U), 'the exact Beltrami reference')
    f.equal(f.dot(w, w), {(0, 0, 0): f.QQ_I(1)}, 'unit reference vorticity')
    sig = add(f.matvec(B, v), f.matvec(C, w))
    p = f.tensor_pressure([[f.add(f.mul(U[i], V[j]), f.mul(V[i], U[j]))
                            for j in range(3)] for i in range(3)])
    sx = harmonic((1, 0, 0)); sz = harmonic((0, 0, 1))
    cx = harmonic((1, 0, 0), 'cos')
    expected_p = f.add(f.mul(sx, sz), f.scale(Q(1, 5), f.mul(cx, harmonic((0, 0, 2)))))
    f.equal(p, expected_p, 'the canonical pressure first variation')
    P = -mean(f.dot(sig, f.matvec(f.hess(p), w)))
    zero(P-s.Rational(3, 40), 'positive signed pressure coefficient before normalization')
    zero(mean(f.dot(sig, sig))-s.Rational(1, 2), 'first directional-parent norm')
    rates = []
    for nu in Q(0), Q(1):
        ut0 = scale(-nu, U)
        ut1 = add(scale(nu, lap(V)), tangent(U, V))
        sigt = add(f.matvec(f.jac(ut0), v), f.matvec(f.jac(ut1), w),
                   f.matvec(B, f.curl(ut1)), f.matvec(C, f.curl(ut0)))
        rates.append(mean(f.dot(sig, sigt)))
    zero(rates[0]-P, 'complete Euler tangent agrees with signed pressure work')
    zero(rates[1]-rates[0]+s.Rational(5, 4), 'complete viscous tangent')
    grad_sig = sum(mean(f.dot(derivative(sig, j), derivative(sig, j))) for j in range(3))
    c = f.dot(w, v)
    nn1 = add(v, scale(Q(-1, 2), pointwise_product(c, w)))
    comm = []
    for j in range(3):
        dB = [[f.diff(z, j) for z in row] for row in B]
        dC = [[f.diff(z, j) for z in row] for row in C]
        comm.extend([f.matvec(dB, derivative(nn1, j)), f.matvec(dC, derivative(w, j))])
    comm_work = -mean(f.dot(sig, add(*comm)))
    zero(comm_work, 'the leading viscous commutator work in this fixture vanishes')
    drift = f.matvec(B, add(*(pointwise_product(f.scale(Q(1, 2), f.diff(c, j)), derivative(w, j)) for j in range(3))))
    zero(mean(f.dot(sig, drift)), 'the leading normalization-drift work vanishes here')
    zero(-grad_sig/2+s.Rational(1, 8)+comm_work+s.Rational(1, 2), 'all leading viscous terms sum to minus one half')
    kappa, A, nu = s.symbols('kappa A nu', positive=True)
    M = 1+kappa
    rate = A**3*rates[0]/M+nu*A**2*((rates[1]-rates[0])/M+s.Rational(1, 2)/M**2)
    expected = A**2*(3*A/(40*M)-nu*(3+5*kappa)/(4*M**2))
    zero(rate-expected, 'datum-fixed delta=kappa A squared retains the full rate')
    zero(rate.subs({A:16, nu:1, kappa:1})/16**2-s.Rational(1,10), 'strict leading positive margin')
    x,y,z,e,rho=s.symbols('x y z e rho', real=True)
    vv=s.Matrix([s.cos(z)+e*s.cos(x)*s.sin(z)+e**2*s.sin(y),
                 s.sin(z)-rho*e*s.cos(x)*s.cos(z),e*(s.cos(x)-s.sin(x)*s.cos(z))])
    zero(vv.jacobian((x,y,z)).det().subs({x:s.pi/2,y:0,z:0})+e**3,
         'the actual perturbation depends on all three spatial directions')
    return dict(
        actual_data='u0=A[U+epsilon V+epsilon^2 W],U=(cos z,sin z,0),V=(cos x sin z,0,cos x-sin x cos z),W=(sin y,0,0)',
        pressure_shape_coefficient='sin x sin z+(1/5)cos x sin(2z)',
        pressure_modes=len(p),unnormalized_sigma_energy='1/2',unnormalized_pressure_work='3/40',
        delta1_pressure_work='3/80',delta1_viscous_terms={'gradient':'-5/8','K':'1/8','drift':'0','commutator':'0','total':'-1/2'},
        full_half_energy_rate='(1/2)J_delta_prime=A^2 epsilon^2[3A/(40(1+kappa))-nu(3+5kappa)/(4(1+kappa)^2)]+O(epsilon^3),delta=kappa A^2',
        damping='int a_+|b|^2=O(epsilon^3),so no universal free pressure absorption by that damping and quadratic viscous terms',
        actual_scope='strict finite forward local NS burst;no Galerkin closure,common lifetime or arbitrary-history payment')


def l1(v):
    """Rational upper bound on Fourier absolute coefficient sum."""
    return sum(abs(s.re(f.QQ_I.to_sympy(c)))+abs(s.im(f.QQ_I.to_sympy(c))) for c in v.values())


def explicit_actual_fixture(coupled=False):
    U,V,W=seeds();e=Q(1,10**6);A=Q(16)/(e*e) if coupled else Q(16);nu=Q(1)
    if coupled:
        V[1]=f.scale(-1,f.mul(harmonic((1,0,0),'cos'),harmonic((0,0,1),'cos')))
    u=add(U,scale(e,V),scale(e*e,W))
    ut=add(scale(A,nonlinear(u)),scale(nu,lap(u)))
    # This is u_actual_t/A for u_actual=A u,with all nonlinear modes.
    jets,pressures=velocity_time_jets(scale(A,u),nu,1)
    eqv(jets[1],scale(A,ut),'independent full NS time jet with canonical pressure')
    w,wt=f.curl(u),f.curl(ut)
    B=f.jac(u);sig=f.matvec(B,w)
    sigt=add(f.matvec(f.jac(ut),w),f.matvec(B,wt))
    pnum=f.dot(sig,sigt);qnum=f.mul(f.dot(sig,sig),f.dot(w,wt))
    D=f.add(f.dot(w,w),{(0,0,0):f.QQ_I(1)})
    w0,v=f.curl(U),f.curl(V);B0,C=f.jac(U),f.jac(V)
    sig1=add(f.matvec(B0,v),f.matvec(C,w0))
    ut0=scale(-nu,U);ut1=add(scale(A,tangent(U,V)),scale(nu,lap(V)))
    sigt1=add(f.matvec(f.jac(ut0),v),f.matvec(f.jac(ut1),w0),
               f.matvec(B0,f.curl(ut1)),f.matvec(C,f.curl(ut0)))
    p2=f.dot(sig1,sigt1);q2=f.scale(-nu,f.dot(sig1,sig1))
    leading=mean(p2)/2-mean(q2)/4
    expected_leading=11*s.Rational(A)/160-s.Rational(27,64) if coupled else s.Rational(1,10)
    zero(leading-expected_leading,'leading coefficient in explicit datum')
    tp=l1(f.add(pnum,f.scale(-e*e,p2)))
    tq=l1(f.add(qnum,f.scale(-e*e,q2)))
    d=l1(f.add(D,{(0,0,0):f.QQ_I(-2)}))
    require(0<=d<1,'uniform reciprocal denominator gap')
    err1=d/(2*(2-d));err2=d*(4+d)/(4*(2-d)**2)
    error=tp/2+tq/4+l1(pnum)*err1+l1(qnum)*err2
    rate_scale=s.Rational(A) if coupled else s.Integer(1)
    upper=s.Rational(1,10) if coupled else s.Rational(3,20)
    require((leading-error/s.Rational(e)**2)/rate_scale>s.Rational(1,20),
            'rational Fourier lower bound must retain a strict derivative margin')
    require((leading+error/s.Rational(e)**2)/rate_scale<upper,
            'rational Fourier upper bound must retain the stated interval')
    pressure=f.scale(Q(1,A*A),pressures[0])
    pwork=f.scale(-1,f.dot(sig,f.matvec(f.hess(pressure),w)))
    pshape=f.tensor_pressure([[f.add(f.mul(U[i],V[j]),f.mul(V[i],U[j]))
                              for j in range(3)] for i in range(3)])
    pwork2=f.scale(-1,f.dot(sig1,f.matvec(f.hess(pshape),w0)))
    zero(mean(pwork2)-(s.Rational(11,80) if coupled else s.Rational(3,40)),
         'the complete pressure shape coefficient in each variant')
    g2=mean(f.add(f.dot(w0,f.matvec(C,v)),f.dot(v,sig1)))
    zero(g2-(s.Rational(1,4) if coupled else 0),'the actual global stretching shape coefficient')
    perr=l1(f.add(pwork,f.scale(-e*e,pwork2)))/2+l1(pwork)*err1
    require(perr<s.Rational(e)**2/80,'the complete pressure work stays positive')
    damping=l1(f.dot(w,sig))*l1(f.dot(sig,sig))/(2-d)**2
    require(damping<s.Rational(e)**2/80,'positive a damping cannot absorb pressure in this explicit shape')
    zero(2*mean(f.dot(u,ut))+2*nu*mean(f.dot(w,w)), 'actual total energy decreases despite J growth')
    require(mean(f.dot(w,w))>0,'nontrivial actual dissipation')
    g=mean(f.dot(w,sig));D2=mean(f.dot(lap(u),lap(u)))
    zero(mean(f.dot(w,wt))-A*g+nu*D2,
         'the full actual vorticity tangent matches its stretching and dissipation')
    if coupled:
        require(A*g>nu*D2,'the full physical enstrophy derivative is strictly positive in the coupled example')
        require(s.Rational(1,5)<g/s.Rational(e)**2<s.Rational(3,10),
                'strict rational global stretching enclosure')
        require(A*g-nu*D2>nu,'strict full initial enstrophy growth margin')
    else:
        zero(g,'the simpler stock-growth calibration has zero initial global stretching')
    return dict(amplitude=str(A),nu='1',epsilon='1/1000000',delta=str(A*A),
        variant='V_y=-cos x cos z' if coupled else 'V_y=0',
        half_rate_denominator='A^3 epsilon^2' if coupled else 'A^2 epsilon^2',
        half_rate_enclosure=['1/20',str(upper)],
        pressure_work_divided_by_A3_epsilon2_lower='1/40',
        positive_a_damping_divided_by_A3_epsilon2_upper='1/80',
        method='complete exact Fourier numerator;uniform reciprocal remainder bounded by rational coefficient sums;no grid or floating sign decision',
        complete_mode_counts={'initial':len(modes(u)),'time_derivative':len(modes(ut)),'pressure':len(pressures[0]),'first_numerator':len(pnum),'second_numerator':len(qnum)},
        actual_conclusion=('J_delta_prime(0)>A^3 epsilon^2/10>0;Z_prime(0)>0;E_prime(0)<0;all persist on an actual local NS interval' if coupled else
                          'J_delta_prime(0)>A^2 epsilon^2/10>0;initial g=0,Z_prime(0)<0,E_prime(0)<0;continuity gives an actual positive forward interval'),
        limitation='finite burst with a full original datum;not unbounded renewal,RS refutation or a singularity')


def continuation_and_filters():
    # A sum of squares proves the conservative scalar Young coefficient.
    t=s.symbols('t',positive=True)
    zero(t**4-2*s.sqrt(2)*t+2-(t*t-1)**2-2*(t-1/s.sqrt(2))**2,
         'the enstrophy consumer Young inequality is a sum of squares')
    U,V,W=seeds();u=add(U,V,W)
    doubled=[{tuple(2*j for j in k):2*c for k,c in row.items()} for row in u]
    expected=[{tuple(2*j for j in k):8*c for k,c in row.items()} for row in nonlinear(u)]
    eqv(nonlinear(doubled),expected,'torus doubling retains the complete NS nonlinearity')
    return dict(
        high_low_split='g<=sqrt(2)int |b||omega|^2+sqrt(delta/2)Z;uses ||S||_2^2=Z/2',
        enstrophy_consumer='Z_prime+nu D2<=[2 S_D^(2/3)nu^(-1/3)||b||_6^(4/3)+sqrt(2delta)]Z',
        original_payment_needed='one original finite L_b bounding int_0^S ||b||_6^2 for EVERY same-datum prefix;not a future supremum',
        resulting_cap='Z<=Z0 exp[sqrt(2delta)H+2 S_D^(2/3)nu^(-1/3)H^(1/3)L_b^(2/3)]',
        energy_price_needed='J(S)+2nu int_0^S|grad b|^2<=J0+2R0 from one ORIGINAL R0 paying the full signed production on every prefix',
        already_paid='J<=Z and E_prime=-2nu Z imply int_0^S J<=E0/(2nu) on EVERY actual prefix;the existing kinetic-energy bank is not reset',
        next_signed_estimate='int_0^S R<=theta nu int_0^S G+B0+C0 int_0^S J,theta<1;B0,C0 finite original-data constants remain UNPROVED',
        if_signed_estimate_paid='J(S)+2(1-theta)nu int_0^S G<=M0=J0+2B0+C0 E0/nu;periodic L6 conversion keeps the already-paid int J mean term',
        domains='homogeneous Sobolev for curl on R3;mean-zero curl Sobolev on T3;for b itself the periodic L6 bound must additionally carry int J',
        scaling='u_lambda=lambda u(lambda x,lambda^2 t),delta_lambda=lambda^4 delta,n_lambda=n,b_lambda=lambda^2 b;doubling is not a strict reduction',
        Tao_filter='modified nonlinearity adds grad(f)n+B curl(f)/m-b[omega.curl(f)/m^2];energy cancellation alone does not remove it',
        status='analytic continuation implication only;complete original pressure/viscous history price R0 and L_b remain OPEN;no new Lean declarations')


def main():
    result=dict(physical_law=quotient_law(),pressure_cancellation=pressure_product_rule(),
                actual_shape_family=shape_coefficients(),explicit_actual_datum=explicit_actual_fixture(),
                explicit_stretching_datum=explicit_actual_fixture(coupled=True),
                continuation_and_filters=continuation_and_filters(),
                status='OPEN:arbitrary-data unforced R3/T3 regularity;bare directional-parent monotonicity and free absorption refuted,not full-datum reserves or regularity')
    print(json.dumps(result,sort_keys=True,indent=2))


if __name__=='__main__':main()
