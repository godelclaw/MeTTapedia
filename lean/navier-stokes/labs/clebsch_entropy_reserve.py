"""Exact checks for a Clebsch entropy reserve and its physical defects.

The global lift, stochastic calculus, Sobolev pairing and actual-history
arguments are analytic, not new Lean proofs or an NS regularity result.
"""
import json
import sympy as s

import mixed_parent_action as f


def wave(k, sine=False):
    opposite=tuple(-j for j in k)
    return {k:1/(2*s.I),opposite:-1/(2*s.I)} if sine else {k:s.Rational(1,2),opposite:s.Rational(1,2)}


def grad(p):
    return [f.dx(p,j) for j in range(3)]


def lap(p):
    return f.clean({k:-sum(j*j for j in k)*a for k,a in p.items()})


def project(v):
    divergence=f.div(v)
    potential={k:-a/sum(j*j for j in k) for k,a in divergence.items() if any(k)}
    result=f.vadd(v,f.vscale(-1,grad(potential)))
    f.need(not f.div(result),'the complete Leray projection is solenoidal')
    f.exact(f.curl(result),f.curl(v),'projection retains every curl source')
    return result


def scalar_inner(p,q,order=0):
    return s.simplify(sum((1+sum(j*j for j in k))**order*s.conjugate(a)*q.get(k,0)
                          for k,a in p.items()))


def entropy_and_force():
    P,Q,x,y=s.symbols('P Q x y',positive=True)
    f.zero(Q*x*x/P+P*y*y/Q-2*x*y-(s.sqrt(Q/P)*x-s.sqrt(P/Q)*y)**2,
           'the original product reserve pays the joint first-gradient product')
    a=s.Matrix(s.symbols('a0:3',real=True));b=s.Matrix(s.symbols('b0:3',real=True))
    z=s.Matrix(s.symbols('z0:3',real=True))
    f.zero(a.dot(z.cross(a)),'antisymmetric scalar flux does no entropy work')
    h=s.symbols('h',real=True)
    entropy=(1+h)*s.log(1+h)-h
    f.zero(entropy.subs(h,0),'normalized Shannon deficit starts at zero')
    f.zero(s.diff(entropy,h).subs(h,0),'its first variation at the constant density is zero')
    f.zero(s.diff(entropy,h,2)-1/(1+h),'on |h|<=1/2 the entropy is at most h²')
    hp=s.Matrix([[s.Symbol('p'+str(min(i,j))+str(max(i,j)),real=True) for j in range(3)] for i in range(3)])
    hq=s.Matrix([[s.Symbol('q'+str(min(i,j))+str(max(i,j)),real=True) for j in range(3)] for i in range(3)])
    bracket=hq*a-hp*b
    for value in 2*hq*a-bracket-(hp*b+hq*a):
        f.zero(value,'the viscous product defect retains the Lie bracket modulo a gradient')
    B=s.Matrix(3,3,s.symbols('B0:9',real=True))
    residual=(-B.T*a).cross(b)+a.cross(-B.T*b)-B*a.cross(b)+s.trace(B)*a.cross(b)
    for value in residual:
        f.zero(s.expand(value),'two jointly transported covectors give the correct vector stretching')
    return {'product_reserve':'sum ||p||2 ||q||2, with constants removed',
            'conditional_entropy_payment':'C_pair(t)+2nu int sum ||grad p||2 ||grad q||2<=C_pair(0)',
            'paid_observation':'time integral of L1 curl, not a continuation norm',
            'full_projected_force':'P sum[(Lp)grad q-(Lq)grad p-2nu Hess(q)grad p]',
            'missing_global_lift':'the projected force must vanish; scalar entropy alone does not ensure this'}


def oscillatory_frames():
    n=s.symbols('n',integer=True,positive=True)
    base=f.vadd(f.harmonic((0,1,0),(1,0,0),True),
                f.harmonic((1,0,0),(0,0,1),True))
    cyclic=f.vadd(base,f.harmonic((0,0,1),(0,1,0),True))
    rows=[]
    for name,u in [('triangular_reference',base),('fully_coupled_initial_field',cyclic)]:
        restored=[{}, {}, {}];normalized=[{}, {}, {}];potential={};pairs=0;entropy_upper=0
        for j,component in enumerate(u):
            if not component:continue
            k=tuple(n if i==j else 0 for i in range(3))
            sn,cs=wave(k,True),wave(k)
            for p,q in [(f.times(component,cs),f.scale(1/n,sn)),
                        (f.scale(-1,f.times(component,sn)),f.scale(1/n,cs))]:
                f.need((0,0,0) not in p and (0,0,0) not in q,'each fixture label has zero mean')
                restored=f.vadd(restored,[f.times(p,d) for d in grad(q)])
                pp=f.add({(0,0,0):s.Integer(1)},f.scale(1/s.sqrt(n),p))
                qq=f.add({(0,0,0):s.Integer(1)},f.scale(s.sqrt(n),q))
                normalized=f.vadd(normalized,[f.times(pp,d) for d in grad(qq)])
                potential=f.add(potential,f.scale(s.sqrt(n),q))
                f.zero(scalar_inner(p,p)-s.Rational(1,4),'all scalar momentum norms are exact')
                f.zero(scalar_inner(q,q)-1/(2*n*n),'all winding-label norms are exact')
                entropy_upper+=scalar_inner(f.scale(1/s.sqrt(n),p),f.scale(1/s.sqrt(n),p))
                entropy_upper+=scalar_inner(f.scale(s.sqrt(n),q),f.scale(s.sqrt(n),q))
                f.need(all(s.simplify(sum(a*a for a in mode)-n*n-1)==0 for mode in p),
                       'every momentum label has exact squared frequency n²+1')
                f.need(all(s.simplify(sum(a*a for a in mode)-n*n)==0 for mode in q),
                       'every coordinate label has exact squared frequency n²')
                pairs+=1
        f.exact(restored,u,'the entire physical velocity is unchanged for every integer winding')
        f.exact(f.curl(restored),f.curl(u),'vorticity and every shared phase reconstruct exactly')
        f.exact(normalized,f.vadd(u,grad(potential)),
                'positive unit-mass labels preserve the same velocity after the complete Leray projection')
        f.zero(entropy_upper-3*pairs/(4*n),'the total normalized Shannon deficit tends to zero for the same fluid')
        N,pressure=f.source(restored)
        f.need(any(N),'the same complete physical nonlinearity is nonzero')
        rows.append({'field':name,'pairs':pairs,'C_s':str(pairs)+'/(sqrt(8)n)*[(n²+1)(n²+2)]^(s/2)',
                     'C_0':str(pairs)+'/(sqrt(8)n)','physical_velocity_changes':False,
                     'positive_unit_mass_entropy_upper_bound':str(3*pairs)+'/('+str(4)+'n), n>=4 for these unit fixtures',
                     'physical_source_modes':len(set().union(*N)),'pressure_modes':len(pressure)})
    t=s.symbols('theta',real=True);g=s.Matrix(s.symbols('g0:3',real=True));v=s.symbols('v',real=True)
    for value in v*(s.cos(t)**2+s.sin(t)**2)*g-v*g:
        f.zero(s.trigsimp(value),'the same reconstruction survives any smooth common pullback before expectation')
    omega=s.Matrix([-4/s.sqrt(2),-1/s.sqrt(2),-1])
    derivative=s.Matrix([4/s.sqrt(2),1/s.sqrt(2),0])
    f.zero(omega.dot(omega)-s.Rational(19,2),'the reference T=4 point is above twice the original threshold')
    f.zero(omega.cross(derivative).dot(omega.cross(derivative))-s.Rational(17,2),
           'the same actual-history reference has strictly positive unheated angular action')
    f.need(s.Rational(19,2)>8 and s.Rational(17,2)>0,'strict local margins survive the known viscous transfer')
    return {'frames':rows,'asymptotic_C_s':'constant*n^(2s-1)',
            'intrinsic_infimum_for_0_le_s_lt_half':'zero for every smooth periodic velocity',
            'half_derivative_collapse':'excluded by the separate distributional pairing bound',
            'actual_NS_consumer':'same fixed a382 positive-renewal datum and prefix; only auxiliary labels vary'}


def heat_product_failure():
    sx,cx=wave((1,0,0),True),wave((1,0,0))
    sy,cy=wave((0,1,0),True),wave((0,1,0))
    p0=f.add({(0,0,0):s.Integer(3)},sx,sy);q0=f.times(p0,p0)
    m0=[f.times(p0,d) for d in grad(q0)]
    f.need(not any(project(m0)),'the original physical velocity is exactly zero')
    r=s.symbols('r',positive=True)
    p=f.heat([p0,{},{}],r)[0];q=f.heat([q0,{},{}],r)[0]
    incorrect=[f.times(p,d) for d in grad(q)]
    expected=f.scale(2*r**3*(1-r*r),f.times(f.times(cx,cy),f.add(sx,f.scale(-1,sy))))
    f.exact(f.curl(incorrect),[{}, {}, expected],
            'separately averaged labels create an exact nonphysical curl')
    correct_joint=f.heat(m0,r)
    f.need(not any(project(correct_joint)),'the shared translated joint pair reconstructs the actual zero fluid')
    nu=s.symbols('nu',positive=True)
    mt=f.vscale(nu,f.vadd([f.times(lap(p0),d) for d in grad(q0)],
                          [f.times(p0,d) for d in grad(lap(q0))]))
    raw=[f.scale(-2*nu,f.add(*(f.times(f.dx(p0,j),f.dx(f.dx(q0,i),j))
                              for j in range(3)))) for i in range(3)]
    f.exact(project(mt),project(raw),'the complete projected first force is the viscous product defect')
    expected_first=f.scale(4*nu,f.times(f.times(cx,cy),f.add(sx,f.scale(-1,sy))))
    f.exact(f.curl(mt),[{}, {}, expected_first],'the initial force has nonzero curl and cannot be pressure')
    return {'original_p':'3+sin x+sin y','original_q':'p²; both labels positive',
            'correct_physical_NS_history':'u=0 for all time',
            'incorrect_mean_product_curl':'2r³(1-r²)cos x cos y(sin x-sin y)e_z, r=exp(-nu t)',
            'same_noise_joint_curl':'zero','classification':'a reconstruction counterexample, not an NS singularity'}


def half_derivative_pairing():
    k=s.Matrix(s.symbols('k0:3',real=True));ell=s.Matrix(s.symbols('ell0:3',real=True))
    f.zero(s.expand(2*(1+k.dot(k))*(1+ell.dot(ell))-(1+(k-ell).dot(k-ell))
                    -1-(k+ell).dot(k+ell)-2*k.dot(k)*ell.dot(ell)),
           'the Fourier weight transfer has an explicit sum-of-squares deficit')
    return {'M_test':'2 sum_l (1+|l|²)^(1/4)|test_hat(l)|',
            'pairing_bound':'|<u,test>|<=M_test sum ||p||H^(1/2)||q||H^(1/2)',
            'nondegeneracy_for_fixed_nonzero_smooth_u':'C_half>=||u||2²/M_u>0',
            'continuation_criterion_implied':False}


def fractional_transport():
    sx=wave((1,0,0),True);cx=wave((1,0,0));sy=wave((0,1,0),True)
    theta=f.add(sx,f.scale(-1,f.times(sy,cx)))
    A,nu=s.symbols('A nu',positive=True);sigma=s.symbols('sigma',real=True)
    advection=f.scale(-A,f.times(sy,f.dx(theta,0)))
    full=f.add(advection,f.scale(nu,lap(theta)))
    rate=2*scalar_inner(theta,full,sigma)
    claim=A*(3**sigma-2**sigma)/2-nu*(2**sigma+3**sigma)
    f.zero(s.expand(rate-claim),'the actual tracer rate retains every created Fourier output')
    f.need((1,2,0) in full,'the newly generated sideband is retained, not closed away')
    value=s.simplify(rate.subs({sigma:s.Rational(1,2),A:32*nu}))
    f.zero(value-nu*(15*s.sqrt(3)-17*s.sqrt(2)),'the mean half-derivative norm increases at positive viscosity')
    f.need(15**2*3>17**2*2,'the positive margin is certified without floating point')
    f.zero(rate.subs(sigma,0)+2*nu,'the scalar variance still dissipates')
    joint=2*scalar_inner(theta,advection,sigma)
    f.zero(s.expand(joint-A*(3**sigma-2**sigma)/2),'common translation noise has no direct global Sobolev expenditure')
    return {'actual_unforced_NS_drift':'u=A exp(-nu t) sin y e_x, pressure constant',
            'original_passive_scalar':'sin x-sin y cos x',
            'mean_Hhalf_rate_at_A_32nu':str(value),
            'mean_L2_rate':'-2nu','joint_Hs_rate_at_time_zero':str(s.factor(joint)),
            'missing_payment':'the full physical/auxiliary drift commutator, plus joint covariance',
            'arbitrary_interacting_parent_payment':'OPEN'}


def compatible_joint_frame_growth():
    sx,cx=wave((1,0,0),True),wave((1,0,0))
    sy=wave((0,1,0),True)
    A,nu=s.symbols('A nu',positive=True);sigma=s.symbols('sigma',real=True)
    velocity=f.harmonic((0,1,0),(A,0,0),True)
    N,pressure=f.source(velocity)
    f.need(not any(N) and not pressure,'the test drift is an exact unforced heat-decaying NS family')
    f.exact([lap(a) for a in velocity],f.vscale(-1,velocity),'positive viscosity gives the stated decay rate')
    def T(a):
        return f.scale(-A,f.times(sy,f.dx(a,0)))
    p=f.scale(A,f.times(sy,cx));q=sx
    rows=[]
    for name,a in [('p',p),('q',q)]:
        first=2*scalar_inner(a,T(a),sigma)
        f.zero(first,'the canonical joint-frame first Sobolev rate vanishes')
        h=f.add(T(a),f.scale(nu,lap(a)))
        # Full Ito generator of G(a)=2<As a,As T a>, including u_t=-nu u.
        second=(2*scalar_inner(h,T(a),sigma)+2*scalar_inner(a,T(h),sigma)-nu*first
                +4*nu*sum(scalar_inner(f.dx(a,j),T(f.dx(a,j)),sigma) for j in range(3)))
        inviscid=2*scalar_inner(T(a),T(a),sigma)+2*scalar_inner(a,T(T(a)),sigma)
        f.zero(s.expand(second-inviscid),'all viscosity and shared-noise terms are retained and cancel here')
        claim=(A**4*(2*2**sigma+6**sigma-3*3**sigma)/8 if name=='p'
               else A*A*(3**sigma-2**sigma)/2)
        f.zero(s.expand(second-claim),'the reached joint-frame curvature uses every generated sideband')
        rows.append(s.simplify(second.subs(sigma,s.Rational(1,2))))
    f.need(64*3>13**2,'2sqrt2+sqrt6>3sqrt3, by squaring positive quantities')
    f.need(3>2,'the second coordinate-label norm also grows')
    P0=A*3**s.Rational(1,4)/2;Q0=2**s.Rational(-1,4)
    product_second=s.simplify(Q0*rows[0]/P0+P0*rows[1]/Q0)
    return {'actual_unforced_NS':'A exp(-nu t)sin y e_x, every A,nu>0',
            'physical_above_original_threshold_action':'zero',
            'compatible_initial_pairs':'(A sin y cos x,sin x),(-A sin y sin x,cos x)',
            'initial_joint_C_half':str(s.simplify(2*P0*Q0)),
            'joint_C_half_first_rate':0,
            'expected_joint_C_half_second_rate':str(product_second),
            'second_rate_strictly_positive':True,
            'missing_payment':'harmless transported-frame distortion is charged as well as physical renewal'}


def main():
    print(json.dumps({'entropy_and_force':entropy_and_force(),
                      'oscillatory_frames':oscillatory_frames(),
                      'heat_product':heat_product_failure(),
                      'half_derivative':half_derivative_pairing(),
                      'fractional_transport':fractional_transport(),
                      'compatible_joint_frame':compatible_joint_frame_growth(),
                      'new_Lean_certification':False,'arbitrary_data_R3_T3_regularity':'OPEN'},
                     indent=2,sort_keys=True))


if __name__=='__main__':
    main()
