"""Exact fixtures for radial-noise, heat-phase and mean-closure differences.

The stochastic and PDE arguments are analytic, not certified by these
finite identities. No deterministic arbitrary-data payment is asserted.
"""
import json
import sympy as s


def need(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value, label):
    need(s.simplify(s.trigsimp(s.expand_trig(value))) == 0, label)


def phase_and_radial_noise():
    z1,z2,beta = s.symbols('z1 z2 beta', real=True)
    z = s.Matrix([z1,z2])
    H = s.hessian(s.log(z.dot(z))/2,(z1,z2))
    tangent = s.Matrix([-z2,z1])
    zero((z.T*H*z)[0]+1,'radial noise has a negative logarithmic Ito contribution')
    zero((tangent.T*H*tangent)[0]-1,'phase noise has the opposite Hessian sign')
    zero(-beta**2/2+beta**2*(tangent.T*H*tangent)[0]/2,
         'the actual Ito phase drift cancels this correction; the pathwise mode modulus is constant')
    b,q = s.symbols('b q', positive=True)
    Z = s.symbols('Z',real=True)
    zero(b*Z-b*b/2-Z*Z/2+(Z-b)**2/2,
         'Gaussian exponential tilting retains the rare mass exactly')
    logmoment = (q*q-q)*b*b/2
    zero(logmoment.subs(q,1),'the radial exponential martingale has mean one')
    zero(s.diff(s.exp(logmoment),q).subs(q,1)-b*b/2,
         'relative entropy exactly charges half the radial quadratic variation')
    zero(logmoment.subs(q,6)-15*b*b,'the sixth moment grows despite typical logarithmic decay')
    zero((b/4-b)+3*b/4,'the rare-tail weighted mass has shifted Gaussian threshold')
    return {
      'log_Hessian_radial_contraction':-1,
      'log_Hessian_phase_contraction':1,
      'heat_mode':'Z_t=exp(i sqrt(2nu) k.W_t) Z0, |Z_t|=|Z0|; E Z_t=exp(-nu |k|^2 t) Z0',
      'radial_factor':'M_t=exp(beta W_t-beta^2 t/2), E M_t=1',
      'rare_event':'A_beta={M_T>exp(-beta^2 T/4)}',
      'rare_probability':'P(A_beta)=1-Phi(beta sqrt(T)/4) ->0',
      'rare_mean_mass':'E[M_T 1_A_beta]=Phi(3 beta sqrt(T)/4) ->1',
      'entropy':'H(M_T dP|dP)=beta^2 T/2, not a free contraction',
      'scope':'random phase representation and external radial fluid noise are distinct mechanisms',
    }


def mean_preserving_augmentation():
    r=s.symbols('r',positive=True)
    weights=[s.Rational(1,2),s.Rational(1,2)]
    factors=[s.Rational(1,2),s.Rational(3,2)]
    zero(sum(p*m for p,m in zip(weights,factors))-1,
         'the auxiliary scalar augmentation has conditional mean one')
    zero(sum(p*m*r for p,m in zip(weights,factors))-r,
         'positive homogeneous expected Cauchy norm is unchanged')
    B=s.Rational(5,4)*r
    augmented_excess=sum(p*s.Max(m*r-B,0) for p,m in zip(weights,factors))
    zero(augmented_excess-r/8,
         'independent mean-one augmentation creates excess above an inactive original observation')
    return {
      'general_hypotheses':'Z integrable actual seeded Cauchy vector, M>=0 with E[M|Z]=1; independent mean-one M suffices',
      'physical_mean':'E[M Z]=E Z',
      'expected_norm':'E|M Z|=E|Z|, with no improvement',
      'convex_threshold_cost':'E(|M Z|-B)_+ >= E(|Z|-B)_+ for every B>=0, by conditional Jensen',
      'fixed_conditional_example':'M=1/2 or3/2 with equal probabilities; |Z|=r,B=5r/4: original excess0, augmented expected excess=r/8',
      'domain_and_quantifiers':'both domains, every supplied smooth prefix and every full-original-data threshold; augmentation is auxiliary, not a physical Jacobian',
      'remaining_option':'correlated control without E[M|Z]=1 needs its actual reconstruction defect and change-of-measure cost; it is not excluded by this result',
    }


def exact_actual_shear():
    x,y,z,t = s.symbols('x y z t',real=True)
    A,nu,beta = s.symbols('A nu beta',positive=True)
    coords = (x,y,z)
    u = A*s.exp(-nu*t)*s.Matrix([0,0,s.sin(x)])
    lap = lambda v:v.applyfunc(lambda a:sum(s.diff(a,c,2) for c in coords))
    for value in u.diff(t)+u.jacobian(coords)*u-nu*lap(u):
        zero(value,'actual global unforced periodic shear, with pressure zero')
    zero(s.trace(u.jacobian(coords)),'physical incompressibility')
    avg6=s.integrate(s.sin(x)**6,(x,-s.pi,s.pi))/(2*s.pi)
    zero(avg6-s.Rational(5,16),'the normalized physical sixth moment')
    moment6=avg6*A**6*s.exp((-6*nu+15*beta**2)*t)
    deterministic_total=avg6*A**6/(6*nu)
    zero(deterministic_total-5*A**6/(96*nu),'actual deterministic component integral')
    alpha=s.symbols('alpha',positive=True)
    damping_ratio=s.simplify(deterministic_total/(A*A/(4*alpha)))
    zero(damping_ratio-5*alpha*A**4/(24*nu),
         'the quintic damping debit is not supplied by ordinary viscosity uniformly in the datum')
    H=s.symbols('H',positive=True)
    expected_BKM=s.integrate(A*s.exp(-nu*t),(t,0,H))
    zero(expected_BKM-A*(1-s.exp(-nu*H))/nu,
         'mean BKM does not inherit the radial negative logarithmic drift')
    return {
      'actual_deterministic_velocity':'u=A exp(-nu t) sin x e3, p=0',
      'exact_external_noise_solution':'U_beta=M_t u, dU=(nu Delta U-P div(U tensor U))dt+beta K U dW; K U=U',
      'same_mean':'E U_beta=u exactly for this shear; nonlinear self-interaction is zero',
      'expected_BKM_on_H':str(expected_BKM),
      'deterministic_integral_L6_sixth':str(deterministic_total),
      'external_noise_expected_spatial_L6_sixth':str(moment6),
      'high_probability_small_integral':'I_beta law=(5A^6/(16beta^2)) integral_0^infinity exp(6B_s-(3+6nu/beta^2)s)ds ->0 in probability',
      'opposite_mean_behavior':'E I_beta=infinity if 15beta^2>=6nu, although I_beta is finite almost surely',
      'ratio_to_uniform_quintic_damping_allowance':str(damping_ratio),
      'scope':'ordinary viscosity does not supply a datum-uniform quintic damping debit; full-datum allowances remain possible',
    }


def covariance_on_actual_Beltrami_reference():
    x,y,z,t=s.symbols('x y z t',real=True)
    xyz=(x,y,z)
    A,nu,beta=s.symbols('A nu beta',positive=True)
    X,Y=x+z,y+z
    a1=s.Matrix([-1,0,1]);a2=s.Matrix([0,-1,1])
    k1=s.Matrix([1,0,1]);k2=s.Matrix([0,1,1])
    e3=s.Matrix([0,0,1])
    P=lambda k:s.eye(3)-k*k.T/k.dot(k)
    W=s.Matrix([-s.cos(X)-s.sqrt(2)*s.sin(Y),
                 s.sqrt(2)*s.sin(X)-s.cos(Y),s.cos(X)+s.cos(Y)])
    curl=lambda v:s.Matrix([s.diff(v[2],y)-s.diff(v[1],z),
                            s.diff(v[0],z)-s.diff(v[2],x),
                            s.diff(v[1],x)-s.diff(v[0],y)])
    lap=lambda v:v.applyfunc(lambda q:sum(s.diff(q,c,2) for c in xyz))
    grad=lambda q:s.Matrix([s.diff(q,c) for c in xyz])
    for q in curl(W)-s.sqrt(2)*W:
        zero(q,'two nonparallel helical modes form the actual Beltrami datum')
    th1,th2=s.symbols('th1 th2',real=True)
    phase_field=W.subs({x:th1-z,y:th2-z},simultaneous=True)
    phase_average=s.integrate(phase_field.dot(phase_field),
                              (th1,-s.pi,s.pi),(th2,-s.pi,s.pi))/(2*s.pi)**2
    zero(phase_average-4,'the complete physical pressure has zero mean')
    zero(s.Matrix([X,Y,z]).jacobian(xyz).det()-1,
         'the phase average is exactly the physical torus average')
    u=A*s.exp(-2*nu*t)*W
    pressure=-(u.dot(u)-4*A*A*s.exp(-4*nu*t))/2
    for q in u.diff(t)+u.jacobian(xyz)*u+grad(pressure)-nu*lap(u):
        zero(q,'the full deterministic reference and its pressure solve actual unforced NS')
    zero(s.trace(u.jacobian(xyz)),'actual reference incompressibility')
    V=(a1*s.cos(X)+a2*s.cos(Y))/2
    for q in V-P(k1)*e3*s.cos(X)-P(k2)*e3*s.cos(Y):
        zero(q,'the exact projected vertical noise coefficient K W')
    pV=s.cos(X-Y)/8-s.cos(X+Y)/24
    B=V.jacobian(xyz)
    zero(sum(s.diff(pV,c,2) for c in xyz)+s.trace(B*B),
         'all canonical pressure modes of the accessible self-interaction')
    NV=-B*V-grad(pV)
    expected_NV=s.Matrix([-1,-1,1])*s.sin(X+Y)/6
    for q in NV-expected_NV:
        zero(q,'the complete covariance force retains every projected output')
    zero(s.trace(NV.jacobian(xyz)),'the full nonlinear covariance force is solenoidal')
    CV=curl(NV).applyfunc(lambda q:s.trigsimp(s.expand_trig(q)))
    point={x:s.pi/4,y:0,z:0}
    sample=CV.subs(point).applyfunc(s.simplify)
    need(any(v!=0 for v in sample),'the ensemble mean has a genuine curl defect')
    eps=s.symbols('eps',real=True)
    datum=W+eps*expected_NV
    noise=V+eps*expected_NV/3
    for q in P(k1+k2)*e3/2-s.Matrix([-1,-1,1])/6:
        zero(q,'the new output lies in the accessible poloidal channel')
    zero((1-(k1+k2)[2]**2/(k1+k2).dot(k1+k2))-s.Rational(1,3),
         'its projected vertical noise eigenvalue is one third')
    average=lambda q:s.integrate(s.expand_trig(q.subs(z,0)),
                                (x,-s.pi,s.pi),(y,-s.pi,s.pi))/(2*s.pi)**2
    work=average(-datum.dot(noise.jacobian(xyz)*noise))
    zero(work-eps/72,'the required covariance feedback has both signs at equal initial energies')
    energy=s.simplify(average(datum.dot(datum)))
    injection=s.simplify(average(noise.dot(noise)))
    zero(energy-4-eps**2/24,'opposite signed fixtures have equal full kinetic energy')
    zero(injection-s.Rational(1,2)-eps**2/216,
         'opposite signed fixtures have equal initial quadratic noise injection')
    return {
      'actual_reference':'u=A exp(-2nu t) W, curl W=sqrt2 W, Delta W=-2W',
      'reference_W':str(W),
      'reference_pressure':'-(|u|^2-4A^2 exp(-4nu t))/2, zero mean',
      'projected_noise_KW':str(V),
      'canonical_pressure_of_KW':str(pV),
      'full_covariance_force_divided_by_beta2A2':str(expected_NV),
      'curl_of_covariance_force_divided_by_beta2A2':str(CV),
      'same_curl_at_pi4_0_0':str(sample),
      'mean_equation':'bar u_t=nu Delta bar u-P div(bar u tensor bar u+C), C=E[(U-bar u) tensor (U-bar u)]',
      'initial_covariance_derivative':'Cprime(0)=beta^2 A^2 (K W) tensor (K W)',
      'mean_acceleration_defect':'bar u_tt(0)-u_tt(0)=beta^2 A^2 N(K W), with nonzero curl',
      'required_common_feedback_for_mean_identification':'+P div C in every auxiliary velocity equation; it cancels -P div C in the mean, provided existence and moments are justified',
      'remaining_feedback_bill':'expected feedback energy work is -integral grad(bar u):C, with no automatic sign; radial rare tails and all moments remain to be controlled',
      'feedback_sign_fixture':'u0=W+eps N(V); K u0=V+(eps/3)N(V); mean u0.N(K u0)=eps/72',
      'feedback_sign_fixture_initial_energy':str(energy),
      'feedback_sign_fixture_quadratic_noise_energy':str(injection),
      'feedback_work_initial_rate_divided_by_beta2':'-eps/72, either sign; this is a local ensemble-generator fixture, not a renewed deterministic NS history',
      'scope':'mean equation wherever a common integrable smooth ensemble is justified; jets justified by smooth localization near the initial field. Stopped means retain stopping indicators. No common global lifetime or deterministic blowup claim',
    }


print(json.dumps({
 'phase_radial_and_entropy':phase_and_radial_noise(),
 'mean_preserving_augmentation':mean_preserving_augmentation(),
 'actual_shear':exact_actual_shear(),
 'actual_Beltrami_and_covariance':covariance_on_actual_Beltrami_reference(),
 'scope':'finite symbolic fixtures plus analytic identities; no new Lean result or arbitrary-data history payment',
},indent=2,sort_keys=True))
