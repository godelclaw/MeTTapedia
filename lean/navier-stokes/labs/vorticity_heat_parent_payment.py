"""Pay original-heat derivatives in a physical NS vorticity forecast.

On R3 or a fixed flat three-torus, let u be any smooth unforced NS prefix
with viscosity nu>0 and the admitted finite Sobolev norms. Prescribe H>0,
set h=exp(nu*t*Delta)u0, b=u-h, B=grad u, omega=curl u, s=B*omega,
tau=2H-t, a=tau/H, and use the physical stock and complete diffusion

    V=||omega+tau*s||2^2+a||omega||2^2,
    D=||grad(omega+tau*s)||2^2+a||grad omega||2^2.

They retain the same full current fluid. For C_k=partial_k B and
e_k=partial_k omega, the exact mixed viscous source splits as

    M1 = M_heat + M_generated,
    M_heat = sum int s.[C_h,k e_k+C_k e_h,k-C_h,k e_h,k],
    M_generated = sum int s.C_b,k e_b,k.

The full stretching s and joint phases remain in every term. Whole-field
Hodge and the Schur completion V>=tau^2*a/(a+1)*||s||2^2 give the analytic
estimate, uniformly on every actual prefix ending by H,

    |4nu*tau^2*M_heat| <= nu*D/4 + k_m*V + j_m,
    k_m = 1/H + 96nu*H^2*alpha_h^2,
    j_m = 24nu^2*H^3*b_h^2,

where alpha_h=||grad B_h||inf,F+||grad omega_h||inf,F and
b_h=||sum C_h,k e_h,k||2. These depend only on the ORIGINAL heat field.
For a domain Sobolev constant C_S, G0=||grad u0||H2^2 and
Pal0=||grad curl u0||2^2, heat dissipation gives

    int_0^H k_m <= 1+48(3+2sqrt2)*C_S*H^2*G0,
    int_0^H j_m <= 12*C_S*nu*H^3*Pal0*G0.

Thus one finite original-data bank pays this named channel throughout
the entire history, without restarting when parents return. With the
original heat-pressure price retained, the exact remaining bill contains
S_Pgenerated-4nu*tau^2*M_generated-(3/4)nu*D and both price slacks. Its
finite upper bound from arbitrary original data remains OPEN.

This is a relative price with its specified diffusion share and known
integrating factor, not an absolute accumulated-work bound while V is
uncontrolled.

The source uses the same-field Miller cancellation represented in
LocalWeightedCurlCancellation; see arXiv:2407.02691v2. No separately
split M0 cancellation, favorable viscous sign or autonomous reduced NS
system is assumed. Forcing would add its own unpaid evolution terms.

This file checks finite algebra and actual local NS derivatives. The
Euler-steady datum (exp(n cos z)sin y,exp(-n cos z)sin x,0) has viscosity-
driven stretching growth and generates a vertical component at order t^2.
The true NS flow is not constrained to remain horizontal. The continuum
Sobolev payment and local-history arguments remain analytic, not new Lean
certificates. No arbitrary-data regularity theorem or novelty is claimed.

Run: python3 lean/navier-stokes/labs/vorticity_heat_parent_payment.py
"""
import importlib.util
import json
from pathlib import Path
import sympy as s


def require(ok,label):
    if not ok:
        raise ArithmeticError(label)


def zero(value,label):
    entries=list(value) if isinstance(value,s.MatrixBase) else [value]
    residual=[s.factor(s.trigsimp(s.expand(v))) for v in entries]
    require(all(v==0 for v in residual),(label,residual))


def price_algebra():
    a,H,nu=s.symbols('a H nu',positive=True)
    w=s.Matrix(s.symbols('w:3',real=True))
    stretch=s.Matrix(s.symbols('s:3',real=True))
    tau=a*H
    V=(w+tau*stretch).dot(w+tau*stretch)+a*w.dot(w)
    zero(V-tau*tau*a/(a+1)*stretch.dot(stretch)
         -(a+1)*(w+tau*stretch/(a+1)).dot(w+tau*stretch/(a+1)),
         'sharp Schur coercivity for the current full stretching')
    zero(6-a*(a+1)-(2-a)*(a+3),'full-horizon coefficient bound')
    X,Y,A,b=s.symbols('X Y A b',nonnegative=True)
    # X=sqrt(D), Y=sqrt(V); inequalities are squares with known coefficients.
    zero(nu*X*X/4+96*nu*H*H*A*A*Y*Y-4*s.sqrt(6)*nu*H*A*X*Y
         -(s.sqrt(nu)*X/2-4*s.sqrt(6*nu)*H*A*Y)**2,
         'one-quarter of the SAME full diffusion budget')
    zero(Y*Y/H+24*nu*nu*H**3*b*b-4*s.sqrt(6)*nu*H*b*Y
         -(Y/s.sqrt(H)-2*s.sqrt(6)*nu*H**s.Rational(3,2)*b)**2,
         'known coefficient and original additive heat bank')
    Ch,Cb,eh,eb,full_stretch=s.symbols('Ch Cb eh eb full_stretch',commutative=False)
    C=Ch+Cb;e=eh+eb
    zero(s.expand(full_stretch*C*e-full_stretch*(Ch*e+C*eh-Ch*eh)
                  -full_stretch*Cb*eb),
         'joint generated-gradient pair and every shared choice retained')
    stock,D,PG,MG,credit,sh,sm,jm,km,kp=s.symbols(
        'stock D PG MG credit sh sm jm km kp',real=True)
    heat=nu*D/4+km*stock+jm-sm
    rate=(1/H+kp)*stock+PG+heat-4*nu*tau*tau*MG-credit-sh-2*nu*D
    discounted=rate-(1/H+kp+km)*stock
    remainder=PG-4*nu*tau*tau*MG-s.Rational(3,4)*nu*D-credit-sh-sm
    zero(discounted+nu*D-jm-remainder,'exact remaining discounted continuation bill')
    zero(96*(1+s.sqrt(2))**2/2-48*(3+2*s.sqrt(2)),
         'integrated heat Sobolev coefficient')
    lam=s.symbols('lam',positive=True)
    # Integer torus-cover scaling: V~lam^4, D~lam^6, alpha~lam^3,b_h~lam^6.
    zero(96*nu*(H/lam**2)**2*(lam**3*A)**2
         -lam**2*96*nu*H**2*A**2,'exact NS scaling of the known relative rate')
    zero(24*nu**2*(H/lam**2)**3*(lam**6*b)**2
         -lam**6*24*nu**2*H**3*b**2,'exact NS scaling of the additive heat rate')
    return dict(
        heat_split='M1=M_heat+M_generated; M_generated=sum int s.(partial B_b)(partial omega_b)',
        physical_stretch='s=(grad u)curl u throughout, not independently summarized legs',
        source_price='|4nu tau^2 M_heat|<=nu D/4+k_m V+j_m',
        k_m='1/H+96nu H^2 alpha_h^2',j_m='24nu^2 H^3 b_h^2',
        alpha_h='||grad B_h||inf,F+||grad omega_h||inf,F',
        b_h='||sum (partial B_h)(partial omega_h)||2',
        original_bank='int_0^H j_m<=12 C_S nu H^3 Pal0 ||grad u0||H2^2',
        coefficient_integral='int k_m<=1+48(3+2sqrt2)C_S H^2 ||grad u0||H2^2',
        unpaid='joint generated pressure and generated-gradient source on all actual histories')


def cellular_test():
    x,y,z=s.symbols('x y z',real=True)
    n,nu=s.symbols('n nu',positive=True)
    coords=[x,y,z]
    u=s.Matrix([s.exp(n*s.cos(z))*s.sin(y),s.exp(-n*s.cos(z))*s.sin(x),0])
    grad=lambda v:s.Matrix([s.diff(v,q) for q in coords])
    jac=lambda v:s.Matrix([[s.diff(v[i],q) for q in coords] for i in range(3)])
    lap=lambda v:v.applyfunc(lambda e:sum(s.diff(e,q,2) for q in coords))
    curl=lambda v:s.Matrix([s.diff(v[2],y)-s.diff(v[1],z),
                            s.diff(v[0],z)-s.diff(v[2],x),
                            s.diff(v[1],x)-s.diff(v[0],y)])
    dot=lambda v,w:sum(v[i]*w[i] for i in range(3))
    X,Y,Z=s.symbols('X Y Z',nonzero=True)
    def avg_xy(e):
        e=s.expand(e.subs({s.sin(x):(X-X**-1)/(2*s.I),s.cos(x):(X+X**-1)/2,
                          s.sin(y):(Y-Y**-1)/(2*s.I),s.cos(y):(Y+Y**-1)/2}))
        return s.simplify(e.coeff(X,0).coeff(Y,0))
    def avg(e):
        e=avg_xy(e)
        require(not e.has(s.exp(n*s.cos(z))) and not e.has(s.exp(-n*s.cos(z))),
                'only exact unweighted trig averages used')
        e=s.expand(e.subs({s.sin(z):(Z-Z**-1)/(2*s.I),s.cos(z):(Z+Z**-1)/2}))
        return s.simplify(e.coeff(Z,0))
    B=jac(u);omega=curl(u);stretch=s.simplify(B*omega)
    p=s.cos(x)*s.cos(y);P=jac(grad(p))
    zero(s.trace(B),'actual periodic incompressibility')
    zero(-sum(s.diff(p,q,2) for q in coords)-s.trace(B*B),'full canonical pressure')
    zero(B*u+grad(p),'Euler-steady exact nonlinear tangent, no forcing')
    target=-n*s.sin(z)*s.Matrix([s.sin(y)*s.cos(x),s.sin(x)*s.cos(y),0])
    zero(stretch-target,'actual nonzero stretching vector')
    ut=nu*lap(u)
    pt=nu*(n*n-2)*s.cos(x)*s.cos(y)-nu*n*n*s.cos(x)*s.cos(y)*s.cos(2*z)/3
    zero(-sum(s.diff(pt,q,2) for q in coords)-2*s.trace(B*jac(ut)),
         'actual first pressure derivative, including z dependence')
    generated=-jac(ut)*u-B*ut-grad(pt)
    K=s.Rational(2,3)*s.Matrix([s.sin(x)*s.cos(y)*s.cos(2*z),
                               s.sin(y)*s.cos(x)*s.cos(2*z),
                               -s.cos(x)*s.cos(y)*s.sin(2*z)])
    zero(generated-nu*n*n*K,'full generated three-dimensional second NS derivative')
    zero(s.trace(jac(K)),'generated parent is solenoidal')
    mixed=sum((s.diff(B,q)*s.diff(omega,q) for q in coords),s.zeros(3,1))
    M0=avg(dot(omega,mixed));M1=avg(dot(stretch,mixed))
    S2=avg(dot(stretch,stretch))
    Ds=avg(sum(dot(s.diff(stretch,q),s.diff(stretch,q)) for q in coords))
    P0=avg(dot(omega,P*omega));P1=avg(dot(stretch,P*omega))
    zero(M0,'same full-field Miller cancellation')
    zero(S2-n*n/4,'stretching mass')
    zero(Ds-3*n*n/4,'complete stretching diffusion')
    zero(M1+3*n**4/16,'signed mixed viscous work can be positive at arbitrary n')
    zero(P0-S2,'actual favorable first pressure pairing')
    zero(P1,'actual second pressure pairing vanishes')
    st_heat=jac(lap(u))*omega+B*curl(lap(u))
    heat_rate=2*avg(dot(stretch,st_heat))
    zero(avg(dot(omega,stretch)),'initial integrated cubic stretching')
    zero(avg(dot(curl(lap(u)),stretch)+dot(omega,st_heat)),
         'heat derivative of the integrated cross term')
    zero(heat_rate-s.Rational(3,4)*n*n*(n*n-2),'direct heat growth, independent of the source balance')
    zero(heat_rate+2*Ds+4*M1,'viscous source retains the full diffusion')
    amp,H=s.symbols('amp H',positive=True)
    enstrophy,pal=s.symbols('enstrophy pal',nonnegative=True)
    V=3*amp**2*enstrophy+4*H**2*amp**4*S2
    D=3*amp**2*pal+4*H**2*amp**4*Ds
    credit=4*amp**2*enstrophy/H+4*H*amp**4*S2
    physical_rate=V/H-credit-4*H*amp**4*P0-16*nu*H**2*amp**4*M1-2*nu*D
    zero(physical_rate+amp**2*(enstrophy/H+6*nu*pal)
         -amp**4*n*n*(3*nu*H*H*(n*n-2)-H),
         'full actual inventory rate with pressure, clock and viscosity')
    # Elementary original-norm bounds, not decimal quadrature of exponentials.
    # At n=2, exp(4)<3^4=81, Z<405 and Pal<3645.
    Z_upper,Pal_upper=s.Integer(405),s.Integer(3645)
    amp=s.Integer(64)
    growth_lower=20*amp**4-(Z_upper+6*Pal_upper)*amp**2
    require(growth_lower==244305920 and growth_lower>0,
            'a fully specified positive-viscosity actual stock-growth fixture')
    return dict(
        velocity='U_n=(exp(n cos z)sin y,exp(-n cos z)sin x,0)',
        pressure='p=cos x cos y',nonlinear_tangent='zero exactly',
        stretching_norm_squared=str(S2),stretching_diffusion=str(Ds),M0=str(M0),M1=str(M1),
        pressure_pairings=[str(P0),str(P1)],heat_stretch_rate=str(heat_rate),
        actual_second_NS_derivative='u_tt=nu^2 Delta^2 U_n+nu n^2 K; K_3=-(2/3)cos x cos y sin2z',
        actual_amplitude_A='u0=A U_n; u_t=A nu Delta U_n; (u-h)_tt=A^2 nu n^2 K',
        actual_stock_rate='Vprime=-A^2(Z/H+6nu Pal)+A^4 n^2[3nu H^2(n^2-2)-H]',
        actual_positive_fixture=dict(n=2,A=64,nu=1,H=1,Z_upper='405',Pal_upper='3645',
                                     Vprime_strict_lower=str(growth_lower)),
        viscosity_only_scope='every fixed rho is exceeded by choosing n^2>rho then a finite A; no claim about the original-data heat bank',
        later_parent='vertical velocity generated at order t^2, not a closed horizontal NS flow',
        scope='all fixed finite A,n,nu local actual NS derivatives; no global family payment')


def actual_generated_jets():
    spec=importlib.util.spec_from_file_location('actual_source',
        str(Path(__file__).with_name('pressure_history_source.py')))
    f=importlib.util.module_from_spec(spec);spec.loader.exec_module(f)
    sine=lambda k:{k:-f.II/2,tuple(-v for v in k):f.II/2}
    base=[sine(tuple(1 if i==axis else 0 for i in range(3))) for axis in [1,2,0]]
    Nbase=[f.scale(-1,f.adv(base,v)) for v in base]
    u=[f.scale(-16,f.add(v,f.scale(f.QQ_I(1)/4,w))) for v,w in zip(base,Nbase)]
    B=f.jac(u);p=f.green(f.trace(f.matmul(B,B)))
    N=[f.scale(-1,f.add(f.adv(u,u[i]),f.grad(p)[i])) for i in range(3)]
    BN=f.jac(N);omega=f.curl(u);omegaN=f.curl(N)
    stretch=f.matvec(B,omega)
    mean=lambda a,b:sum((v*b.get(tuple(-x for x in k),f.ZERO) for k,v in a.items()),f.ZERO)
    inner=lambda v,w:sum((mean(v[i],w[i]) for i in range(3)),f.ZERO)
    addv=lambda *vs:[f.add(*(v[i] for v in vs)) for i in range(3)]
    diffmat=lambda M,k:[[f.diff(v,k) for v in row] for row in M]
    mix=lambda C,v:addv(*(f.matvec(diffmat(C,k),[f.diff(q,k) for q in v]) for k in range(3)))
    Mgen2=inner(stretch,mix(BN,omegaN))
    Pg1=f.hess(f.scale(2,f.green(f.trace(f.matmul(B,BN)))))
    psi=addv(omega,[f.scale(2,v) for v in stretch])
    pressure1=-4*inner(psi,f.matvec(Pg1,omega))
    require(Mgen2==f.QQ_I(-6600960),'matched NS generated-gradient coefficient')
    require(pressure1==-f.QQ_I(5191180288)/55,'matched NS generated-pressure coefficient')
    # A nontrivial split fixture tests all shared factors. It is not assigned
    # to a future NS time: the physically matched statements are the jets above.
    full=addv(u,N);C=f.jac(full);w=f.curl(full);sfull=f.matvec(C,w)
    allmix=mix(C,w)
    split=addv(mix(B,w),mix(C,omega),[f.scale(-1,v) for v in mix(B,omega)],mix(BN,omegaN))
    for i in range(3):
        f.equal(allmix[i],split[i],('complete same-factor heat/generated split',i))
    nonlinear_next=f.scale(2,f.green(f.trace(f.matmul(B,BN))))
    nextN=[f.scale(-1,f.add(f.adv(u,N[i]),f.adv(N,u[i]),f.grad(nonlinear_next)[i])) for i in range(3)]
    return dict(
        initial_datum='accepted existing-RS fixture with full canonical pressure',
        actual_generated_gradient_work='M_generated=t^2*coefficient+O(t^3)',
        generated_gradient_coefficient=str(Mgen2),
        actual_generated_pressure_work='S_Pg=t*coefficient+O(t^2), H=1',
        generated_pressure_coefficient=str(pressure1),
        complete_next_parent_modes=[len(v) for v in nextN],
        shared_factor_split='checked coefficientwise with nonzero heat and generated parts',
        split_fixture_scope='kinematic algebra; actual prefix claims use the matched NS derivatives, not a guessed future state')


def main():
    print(json.dumps(dict(price=price_algebra(),cellular=cellular_test(),
        actual_generated_jets=actual_generated_jets(),
        status='original-heat mixed-viscous channel paid analytically; complete generated history OPEN'),
        indent=2,sort_keys=True))


if __name__=='__main__':
    main()
