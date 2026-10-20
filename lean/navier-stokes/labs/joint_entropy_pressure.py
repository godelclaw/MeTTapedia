#!/usr/bin/env python3
"""Joint entropy payment, actual pressure endpoint and material-noise tests.

The scalar and operator identities and regular-flow coefficients are exact.
The entropy reserve pays a sampling-gradient cost; its naive pressure
coefficient diverges on an actual global regular flow. A volume-preserving
phase-pair repair retains the physical mean covector equation. Stochastic
construction, integral estimates and continuation remain analytic in
README.md, not new Lean proofs or an arbitrary-data payment theorem.
"""

import itertools
import json
import sympy as s


def zero(value, label):
    if s.simplify(s.expand(value)) != 0:
        raise ArithmeticError((label, value))


def entropy_balance():
    x, y = s.symbols('x y', real=True)
    nu = s.symbols('nu', positive=True)
    coordinates = [x, y]
    q, c = s.Function('q')(x, y), s.Function('c')(x, y)
    A = s.Matrix([[1, c], [c, 1]])
    rhs = nu*sum(s.diff(A[i,j]*q, coordinates[i], coordinates[j])
                 for i in range(2) for j in range(2))
    entropy_time = (1+s.log(q))*rhs
    flux = [nu*sum((1+s.log(q))*A[i,j]*s.diff(q, coordinates[j])
                    +q*s.log(q)*s.diff(A[i,j], coordinates[j]) for j in range(2))
            for i in range(2)]
    fisher = sum(A[i,j]*s.diff(q, coordinates[i])*s.diff(q, coordinates[j])/q
                 for i in range(2) for j in range(2))
    production = nu*q*sum(s.diff(A[i,j], coordinates[i], coordinates[j])
                          for i in range(2) for j in range(2))
    zero(entropy_time-sum(s.diff(flux[i], coordinates[i]) for i in range(2))
         +nu*fisher-production, 'the full local entropy flux and mixed adjoint production')
    zero(production-2*nu*q*s.diff(c, x, y), 'the same controller density source is retained')
    g, source, dissipation = s.symbols('g source dissipation', real=True)
    entropy_rate=source-nu*dissipation
    reserve_rate=entropy_rate-g
    zero(reserve_rate+nu*dissipation-(source-g), 'the carried entropy reserve pays the complete Fisher cost')
    a, b, d = s.symbols('a b d', real=True)
    gx, gy = s.Matrix(s.symbols('gx0:2', real=True)), s.Matrix(s.symbols('gy0:2', real=True))
    C = s.Matrix([[a,b],[b,d]])
    energy=(gx.dot(gx)+gy.dot(gy)+2*(gx.T*C*gy)[0])
    remainder=((gx-gy).T*(s.eye(2)-C)*(gx-gy))[0]+((gx+gy).T*C*(gx+gy))[0]
    zero(2*energy-(gx+gy).dot(gx+gy)-remainder,
         'positive symmetric correlations pay the matching common gradient without an ellipticity gap')
    return {
        'full_joint_entropy_law': 'Ent(q)_prime+nu Fisher_A(q)=integral c_C q',
        'actual_drift': 'both actual particle drifts are solenoidal; no pressure or strain bound enters entropy production',
        'source': 'c_C=2nu sum_ij partial_xi partial_yj C_ij',
        'nonnegative_carried_reserve': 'R=Ent(q)+B0-G>=0, R0=B0, R_prime+nu Fisher_A<=0',
        'hypotheses': 'the same positive joint density q0=1 and original controller budget G<=B0 from the accepted pair bridge',
        'matched_common_gradient': 'for symmetric 0<=C<=I, integral_0^S integral |(grad_x+grad_y)q|^2/q <=2B0/nu, uniformly as the covariance approaches common noise',
        'scope': 'a complete original sampling-budget payment, not an original-fluid vorticity payment',
        'trust': 'local flux, source, reserve and matrix identity exact; full stochastic construction and entropy integration remain analytic',
    }


def pressure_identity():
    # Product rule for the common derivative; pressure and velocity are
    # literal differences, with div_common delta_u=0 and grad_common K=0.
    q, K, dp = s.symbols('q K delta_p', real=True)
    v=s.Matrix(s.symbols('v0:3', real=True))
    gq=s.Matrix(s.symbols('gq0:3', real=True))
    gp=s.Matrix(s.symbols('gp0:3', real=True))
    flux_div=K*(dp*v.dot(gq)+q*v.dot(gp))
    zero(-K*q*v.dot(gp)+flux_div-K*dp*v.dot(gq),
         'the complete pressure product rule in the common direction')
    return {
        'exact_pressure_pairing': 'P_q=-integral K q delta_u.delta_grad_p=integral K delta_p delta_u.(grad_x+grad_y)q',
        'naive_entropy_estimate': 'integral|P_q| <=sqrt(2B0/nu)*[integral q K_epsilon^2 (delta_p)^2 |delta_u|^2]^(1/2) for positive symmetric correlations',
        'unpaid_term': 'the last physical squared coefficient must have a uniform original-data bound; entropy alone does not provide it',
    }


def taylor_green():
    x,y,z,t=s.symbols('x y z t', real=True)
    nu=s.symbols('nu', positive=True)
    coords=[x,y,z]
    u=s.exp(-2*nu*t)*s.Matrix([s.sin(x)*s.cos(y),-s.cos(x)*s.sin(y),0])
    p=s.exp(-4*nu*t)*(s.cos(2*x)+s.cos(2*y))/4
    grad=u.jacobian(coords)
    lap=u.applyfunc(lambda f:sum(s.diff(f,c,2) for c in coords))
    for value in u.diff(t)+grad*u+s.Matrix([s.diff(p,c) for c in coords])-nu*lap:
        zero(value,'the exact global unforced Taylor-Green solution at positive viscosity')
    zero(s.trace(grad),'the actual example is solenoidal')
    g=s.Matrix([s.diff(p,c) for c in coords])
    at0={t:0}
    A=grad.subs(at0); pg=g.subs(at0)
    coeff=s.expand(pg.dot(pg)*sum(v*v for v in A)+2*(A*pg).dot(A*pg))
    mean=lambda f:s.integrate(s.integrate(s.expand_trig(f),(x,-s.pi,s.pi)),(y,-s.pi,s.pi))/(4*s.pi**2)
    value=s.simplify(mean(coeff))
    zero(value-s.Rational(3,8),'the complete physical pressure-gradient and velocity-gradient coefficient')
    r,eps=s.symbols('r eps',positive=True)
    radial=s.integrate(r**6/(r*r+eps*eps)**4,(r,0,s.oo))
    zero(radial-5*s.pi/(32*eps),'the exact singular radial integral')
    volume=(2*s.pi)**3
    coefficient=s.simplify(volume*eps*radial*(4*s.pi/15)*value)
    zero(coefficient-s.pi**5/8,'the actual normalized torus pressure coefficient')
    # Fourth spherical moments give this contraction for all actual
    # pressure and velocity gradients, rather than a selected direction.
    n=s.symbols('n0:3',real=True)
    av=s.Matrix(s.symbols('a0:3',real=True))
    M=s.Matrix(3,3,s.symbols('m0:9',real=True))
    poly=s.Poly(s.expand((av.dot(s.Matrix(n)))**2*(M*s.Matrix(n)).dot(M*s.Matrix(n))),*n)
    sphere=0
    for powers,c in poly.terms():
        if any(v%2 for v in powers):continue
        factor=1 if max(powers)==4 else s.Rational(1,3)
        sphere +=c*factor
    expected=av.dot(av)*sum(v*v for v in M)+2*(M*av).dot(M*av)
    zero(3*sphere-expected,'the full fourth-sphere contraction, with normalization 4pi/15')
    positive_radius=s.symbols('R',positive=True)
    finite=s.integrate(r**4/(r*r+eps*eps)**2,(r,0,positive_radius))
    zero(s.limit(finite,eps,0,dir='+')-positive_radius,
         'the unsquared actual pressure pairing is locally integrable')
    return {
        'actual_fluid': 'u=e^(-2nu t)(sin x cos y,-cos x sin y,0)',
        'canonical_pressure': 'p=e^(-4nu t)(cos 2x+cos 2y)/4',
        'viscosity': 'any nu>0; actual globally regular unforced flow',
        'full_angular_contraction': '4pi/15[|grad p|^2|grad u|^2+2|(grad u)grad p|^2]',
        'exact_original_mean': str(value),
        'exact_radial_integral': str(radial),
        'critical_measurement_failure': 'epsilon integral K_epsilon^2 (delta_p)^2 |delta_u|^2 ->pi^5 exp(-12nu t)/8 for product volume',
        'correct_joint_law': 'q>=exp(-B0) gives the same positive lower divergence coefficient multiplied by exp(-B0), including on an actual positive-time interval',
        'physical_cost': 'for a fixed smooth correctly constructed q, the unsquared pressure pairing stays locally integrable at epsilon=0',
        'scope': 'counterexample to a uniform bound on this squared measuring coefficient, not to entropy payment, NS regularity or every use of signed pressure',
        'trust': 'actual PDE, full coefficient and radial integral exact; localization and the limiting-integral argument analytic',
    }


def exact_zero_pressure_coupling():
    r,t=s.symbols('r t',real=True)
    nu,sigma=s.symbols('nu sigma',positive=True)
    x=s.symbols('x0:3',real=True);y=s.symbols('y0:3',real=True)
    separation=x[2]-y[2]
    q=s.Function('q')(t,separation)
    theta=sigma*(1+s.cos(separation))/2
    u=lambda a:s.exp(-2*nu*t)*s.Matrix([s.sin(a[0])*s.cos(a[1]),-s.cos(a[0])*s.sin(a[1]),0])
    drift=sum(u(x)[i]*s.diff(q,x[i])+u(y)[i]*s.diff(q,y[i]) for i in range(3))
    zero(drift,'the literal full Taylor-Green drift preserves the one-dimensional joint-law ansatz')
    diffusion=nu*sum(s.diff(q,c,2) for c in x+y)+2*nu*s.diff(theta*q,x[2],y[2])
    q1=s.Function('q')(t,r)
    reduced=2*nu*s.diff((1-sigma*(1+s.cos(r))/2)*q1,r,2)
    zero(diffusion-reduced.subs(r,separation),'the complete six-coordinate FP diffusion reduces to the actual relative-coordinate equation')
    for i in range(3):
        zero(s.diff(q,x[i])+s.diff(q,y[i]),'every component of the common gradient vanishes')
    zero(2*nu*s.diff(theta,x[2],y[2])-nu*sigma*s.cos(separation),
         'the same original density-production budget is retained')
    leading=2*(1-sigma*(1+s.cos(r))/2)*(nu*sigma*s.sin(r))**2
    leading_mean=s.integrate(s.expand_trig(leading),(r,-s.pi,s.pi))/(2*s.pi)
    zero(leading_mean-(1-sigma/2)*nu**2*sigma**2,
         'the actually generated total Fisher cost is positive although common Fisher and pressure work vanish')
    return {
        'actual_coupling': 'C=(sigma/2)(1+cos(x3-y3)) e3 e3^T, 0<sigma<1; start q0=1',
        'joint_density': 'q(t,x3-y3), with the actual one-dimensional FP equation; both marginals correct',
        'original_budget': 'g=nu*sigma, B0=nu*sigma*H',
        'pressure_payment': 'P_q=0 exactly for every time and every epsilon, because (grad_x+grad_y)q=0',
        'contrast': 'the total entropy Fisher is nonzero after coupling activation, while its common-direction part and actual pressure work vanish; the raw squared measuring coefficient still diverges',
        'leading_total_Fisher': '(1-sigma/2)*nu^2*sigma^2*t^2+O(t^3)>0, at every fixed nu>0 and 0<sigma<1',
        'scope': 'actual global unforced flow and actually reached joint density from product volume, not a substituted stationary input',
    }


def phase_pair_material_repair():
    a=s.Matrix(s.symbols('a0:3',real=True));k=s.Matrix(s.symbols('k0:3',real=True))
    kap=a.dot(k);B=k*a.T
    for v in B*B-kap*B:zero(v,'the complete one-form rank-one stretching identity')
    phase=s.symbols('phase',real=True)
    m=s.Matrix(s.symbols('m0:3',real=True));dm=s.Matrix(s.symbols('d0:3',real=True));ddm=s.Matrix(s.symbols('dd0:3',real=True))
    total=s.zeros(3,1)
    for f in [s.cos(phase),s.sin(phase)]:
        fp=s.diff(f,phase);fpp=s.diff(f,phase,2)
        total+=f*f*ddm+f*fp*(kap*dm+2*B*dm)+kap*f*fpp*B*m+fp*fp*B*B*m
    for v in total-ddm:zero(v,'the whole phase-pair Lie-square on a velocity one-form')
    x=s.symbols('x0:3',real=True);y=s.symbols('y0:3',real=True);N=s.symbols('N',positive=True)
    noises=[]
    for j in range(3):
        for f in [s.cos(N*x[(j+1)%3]),s.sin(N*x[(j+1)%3])]:
            v=s.zeros(3,1);v[j]=f;noises.append(v)
            zero(sum(s.diff(v[i],x[i]) for i in range(3)),'every selected material noise preserves volume')
    resolution=sum((v*v.T for v in noises),s.zeros(3))
    for v in resolution-s.eye(3):zero(v,'the full ordinary Brownian covariance is retained')
    C=sum((v*v.subs(dict(zip(x,y))).T for v in noises),s.zeros(3))
    source=sum(s.diff(C[i,j],x[i],y[j]) for i in range(3) for j in range(3))
    zero(source,'the exact joint-density production vanishes without frequency cost')
    G=s.Matrix(3,3,s.symbols('g0:9',real=True));H=s.Matrix(3,3,s.symbols('h0:9',real=True))
    sigma=s.Matrix(s.symbols('s0:3',real=True));omega=s.Matrix([G[2,1]-G[1,2],G[0,2]-G[2,0],G[1,0]-G[0,1]])
    lie=G*sigma+H.T*m;gradient=H.T*m+G.T*sigma
    for v in lie-gradient+sigma.cross(omega):zero(v,'the exact Cartan identity before physical Leray projection')
    w=s.Matrix(s.symbols('w0:3',real=True))
    cross_square=sum(v.cross(w).dot(v.cross(w)) for v in noises)
    zero(cross_square-2*w.dot(w),'the projected noise bound needs no noise derivatives')
    return {'checked': 'divergence, resolution I, full one-form Lie-square, joint-density source zero, Cartan '
                'projected identity and uniform cross-square bound',
     'family': 'sigma_(j,c)=e_j cos(N x_(j+1)), sigma_(j,s)=e_j sin(N x_(j+1)), positive integer N',
     'joint_identity': 'one common volume-preserving material flow, q0=1 stays q=1 even for arbitrarily '
                       'large N; earlier longitudinal sampling charge is not a universal cost for all '
                       'controls',
     'mean_identity': 'sum L_sigma^2=Delta, and P L_sigma annihilates exact gradients; the projected mean '
                      'covector equation remains actual NS under the stated stochastic construction',
     'noise_quadratic_bound': 'sum ||P L_sigma v||_2^2<=2||curl v||_2^2, with no N derivative loss',
     'trust': 'elementary operator coefficients exact; material stochastic representation, Leray identities '
              'and physical moment conclusions remain analytic; no global price',
     'unpaid': 'full projected quartic drift, quadratic variation and joint evolving covariance; the L2 '
               'noise bound cannot be inserted pointwise into weighted L4 work'}


def projected_moment_identity():
    v=s.Matrix(s.symbols('v0:3',real=True))
    eta=s.Matrix(s.symbols('eta0:3',real=True))
    nu=s.symbols('nu',positive=True)
    fourth=v.dot(v)**2
    hess=s.hessian(fourth,list(v))
    quadratic=nu*(eta.T*hess*eta)[0]
    zero(quadratic-4*nu*v.dot(v)*eta.dot(eta)-8*nu*v.dot(eta)**2,
         'the complete projected fourth-moment Ito coefficients')
    return {
        'state': 'm is the inverse-flow pullback of u0; v=P m and physical u=E v on the actual unforced prefix',
        'projected_Ito_equation': 'dv=(nu Delta v-P L_u v)dt-sqrt(2nu)sum_l B_l v dW_l, B_l=P L_sigma_l',
        'full_fourth_moment_rate': '-4 E integral |v|^2 v.P L_u v -4nu E integral |v|^2|grad v|^2 -8nu E integral sum_j(v.partial_j v)^2 +4nu E integral sum_l |v|^2|B_l v|^2 +8nu E integral sum_l(v.B_l v)^2',
        'quadratic_control_bound': 'sum_l||B_l v||_2^2<=2||curl v||_2^2, but this L2 inequality does not control the weighted fourth-moment terms pointwise',
        'physical_consumer': '||u||_4^4<=E||v||_4^4 by Jensen; a uniform original-data fourth-moment bound and its continuation adapter remain required',
        'forcing_defect': 'an independently applied solenoidal force or averaged-model residual remains in the mean equation and adds its full fourth-moment work; no force is removed by selecting a noise frame',
        'unpaid': 'complete physical mean-strain/pressure drift, joint evolving covariance and noise quadratic variation over arbitrary histories',
        'trust': 'Ito coefficients exact; stochastic pullback, projection, expectations and physical identification analytic, not new Lean-certified stochastic theorems',
    }


def generated_fluctuation_source():
    nu,Du,gap=s.symbols('nu Du gap',nonnegative=True)
    hom=s.symbols('hom',real=True)
    physical_energy_rate=-2*nu*Du
    noise_source=2*nu*(2*Du-gap)
    zero(noise_source+2*physical_energy_rate+2*nu*gap,
         'the full original physical energy pays direct fluctuation injection')
    zero(hom+noise_source+2*physical_energy_rate-(hom-2*nu*gap),
         'the remaining covariance feedback is retained in the complete balance')
    a=s.Matrix(s.symbols('a0:3',real=True))
    b=s.Matrix(s.symbols('b0:3',real=True))
    zero((a+b).dot(a+b)-a.dot(a)-b.dot(b)-2*a.dot(b),
         'only the mean-zero fluctuation removes the quadratic source cross term')
    return {
        'state':'z=v-u, E z=0, z0=0; use the same fixed deterministic material-noise frame',
        'complete_equation':'dz=(nu Delta z-P L_u z)dt-sqrt(2nu)sum_l[B_l u+B_l z]dW_l',
        'complete_variance_rate':'V2_prime=-2 E integral z^T(grad u)^T z -2nu E||grad z||_2^2 +2nu E sum_l||B_l z||_2^2 +2nu sum_l||B_l u||_2^2',
        'paid_direct_source':'integral_0^S 2nu sum_l||B_l u||_2^2 <=2||u0||_2^2 for every actual smooth unforced prefix',
        'carried_quantity':'V2+2||u||_2^2>=0 starts at 2||u0||_2^2, but its full rate still contains the unpaid homogeneous covariance feedback',
        'why_cross_term_vanishes':'B_l is deterministic and linear, so E B_l z=B_l E z=0; this is not asserted for arbitrary random feedback coefficients',
        'unpaid':'signed mean-strain/covariance work and fluctuation noise minus diffusion; the paid unweighted source does not control the weighted fourth-moment terms',
        'trust':'scalar spending and cross-term algebra exact; complete stochastic energy identity and its physical prefix price analytic, not new Lean certification',
    }


def actual_projected_moment_tests():
    # The Fourier helpers retain every generated mode, including the
    # projected constant mode at resonance. They use exact rationals.
    from solenoidal_geometric_cost import f, pm, Q, harmonic, projection, add, eqv

    def lie(sigma, v):
        jac=f.jac(sigma)
        return add([f.adv(sigma,p) for p in v],
                   f.matvec([list(row) for row in zip(*jac)],v))

    def moment(v, N, waves):
        v2=f.dot(v,v)
        fourth=pm.mean(f.mul(v2,v2))
        drift=-4*pm.mean(f.mul(v2,f.dot(v,projection(lie(v,v)))))
        viscous=4*pm.mean(f.mul(v2,f.dot(v,[f.lap(p) for p in v])))
        qv1=qv2=pm.mean({})
        modes=[]
        for j,wave in enumerate(waves):
            for kind in ['cos','sin']:
                sigma=[{},{},{}]
                sigma[j]=harmonic(tuple(N*n for n in wave),kind)
                B=projection(lie(sigma,v))
                qv1+=4*pm.mean(f.mul(v2,f.dot(B,B)))
                vb=f.dot(v,B)
                qv2+=8*pm.mean(f.mul(vb,vb))
                modes.append(len(set().union(*(p.keys() for p in B))))
        return {'N':N,'initial_M4':str(fourth),'actual_drift_work':str(drift),
                'viscous_work':str(viscous),'noise_qv1':str(qv1),
                'noise_qv2':str(qv2),'complete_rate':str(drift+viscous+qv1+qv2),
                'generated_projected_mode_counts':modes}

    U=[f.add(harmonic((0,0,1)),harmonic((0,1,0),'cos')),
       f.add(harmonic((1,0,0)),harmonic((0,0,1),'cos')),
       f.add(harmonic((0,1,0)),harmonic((1,0,0),'cos'))]
    eqv(f.curl(U),U,'the actual Beltrami mean has curl U=U')
    eqv(projection(lie(U,U)),[{},{},{}],
        'the complete physical projected drift vanishes')
    v2=f.dot(U,U)
    pressure=f.add(f.scale(Q(-1)/2,v2),{(0,0,0):Q(3)/2})
    eqv(add([f.adv(U,p) for p in U],f.grad(pressure)),[{},{},{}],
        'the complete actual nonlinear mean has its canonical pressure')
    eqv([f.lap(p) for p in U],[f.scale(-1,p) for p in U],
        'the actual Beltrami mean decays by heat at every amplitude')
    if pm.mean(pressure)!=0 or pm.mean(f.mul(v2,v2))!=12:
        raise ArithmeticError('actual canonical pressure and fourth-moment normalization')
    tensor={}
    for ids in itertools.product(range(3),repeat=4):
        p=f.mul(f.mul(U[ids[0]],U[ids[1]]),f.mul(U[ids[2]],U[ids[3]]))
        counts=sorted(ids.count(j) for j in range(3))
        expected=Q(9,4) if counts==[0,0,4] else Q(7,8) if counts==[0,2,2] else Q(0)
        actual=pm.mean(p)
        if actual!=expected:
            raise ArithmeticError(('full physical fourth tensor',ids,str(actual)))
        tensor[ids]=s.Rational(str(actual))
    for i in range(3):
        for j in range(3):
            if pm.mean(f.mul(v2,f.mul(U[i],U[j])))!=4*int(i==j):
                raise ArithmeticError('all weighted second-tensor entries are retained')

    b=s.Matrix(s.symbols('b0:3',real=True))
    n=s.Matrix(s.symbols('n0:3',real=True))
    mixed=sum(tensor[ids]*b[ids[0]]*b[ids[1]]*n[ids[2]]*n[ids[3]]
              for ids in itertools.product(range(3),repeat=4))
    sym_squares=sum((b[i]*n[j]+b[j]*n[i])**2 for i in range(3) for j in range(i+1,3))
    zero(mixed-s.Rational(11,16)*b.dot(b)*n.dot(n)
         -s.Rational(25,16)*b.dot(n)**2-s.Rational(3,16)*sym_squares,
         'the full tensor gives a uniform positive mixed fourth moment')
    # Analytic Fourier projection estimates in README use these exact
    # constants. The norm inequalities themselves are not CAS proofs.
    N0=32768
    delta=s.Rational(20,N0-1)
    error=1152*(8*delta+delta**2)
    if not s.Rational(33,2)-error>10:
        raise ArithmeticError('uniform finite-frequency margin')

    beltrami=[moment(U,N,[(0,1,0),(0,0,1),(1,0,0)]) for N in [1,2,3,5]]
    if [row['complete_rate'] for row in beltrami]!=['27/2','324/25','837/50','6525/338']:
        raise ArithmeticError('complete Beltrami moment rates, including resonance')
    shear=[harmonic((0,1,0)),{},{}]
    sigma=[harmonic((0,1,0),'cos'),{},{}]
    B=projection(lie(sigma,shear))
    if [str(p.get((0,0,0),0)) for p in B]!=['0','-1/2','0']:
        raise ArithmeticError('the resonance generates a genuine projected mean')
    coherent=[moment(shear,N,[(0,1,0),(1,0,0),(1,0,0)]) for N in [1,2,5]]
    if [row['complete_rate'] for row in coherent]!=['-1/4','-6/5','-75/52']:
        raise ArithmeticError('complete coherent-shear moment rates')

    p,q,z=harmonic((1,0,1)),harmonic((0,1,-1)),harmonic((1,1,0))
    growth=[f.add(f.scale(-1,p),f.scale(-1,q),f.scale(Q(1)/8,z)),
            f.add(f.scale(-1,q),f.scale(Q(-1)/8,z)),
            f.add(p,f.scale(-1,q),harmonic((1,0,0)))]
    f.equal(pm.divergence(growth),{},'the actual growth datum is divergence-free')
    u2=f.dot(growth,growth)
    adv=[f.adv(growth,p) for p in growth]
    pressure=f.green(pm.divergence(adv))
    tangent=add([f.lap(p) for p in growth],
                [f.scale(-1,p) for p in adv],
                [f.scale(-1,p) for p in f.grad(pressure)])
    f.equal(pm.divergence(tangent),{},'the complete actual NS tangent is solenoidal')
    nonlinear=-4*pm.mean(f.mul(u2,f.dot(growth,projection(adv))))
    pressure_work=-4*pm.mean(f.mul(u2,f.dot(growth,f.grad(pressure))))
    viscous=4*pm.mean(f.mul(u2,f.dot(growth,[f.lap(p) for p in growth])))
    if (pm.mean(pressure)!=0 or nonlinear!=Q(3559,7680)
            or nonlinear!=pressure_work or viscous!=Q(-94563,1024)
            or 240*nonlinear+viscous!=Q(19325,1024)):
        raise ArithmeticError('actual canonical pressure gives positive physical fourth-moment growth')
    return {
        'normalization':'Beltrami and coherent-shear table rates use unit amplitude and viscosity; multiply those rates by nu*a^4',
        'actual_Beltrami_mean':beltrami,
        'actual_coherent_shear_mean':coherent,
        'full_tensor_entries_checked':len(tensor),
        'uniform_transverse_frame_obstruction':{
            'class':'finite constant frames a_l,k_l with integer k_l!=0, a_l.k_l=0 and sum a_l tensor a_l=I; cosine/sine noise pairs at frequency N',
            'limiting_complete_rate_lower_bound':'33nu*a^4/2, for every such frame',
            'finite_frequency_threshold':N0,
            'finite_frequency_complete_rate_lower_bound':'10nu*a^4',
            'exact_error_at_threshold':str(error),
            'scope':'analytic norm and limiting arguments using the checked full tensor; a counterexample to universal initial moment depletion, not to a finite original-data allowance',
        },
        'physical_distinction':'the actual Beltrami fluid fourth moment decreases at rate -48nu*a^4; the growing quantity is the projected stochastic fourth moment',
        'actual_initial_growth':{
            'datum':'U=(-f-g+h/8,-g-h/8,f-g+sin x1), f=sin(x1+x3), g=sin(x2-x3), h=sin(x1+x2); u0=a U',
            'spatial_dependence':'the three wavevectors (1,0,1),(0,1,-1),(1,0,0) span all three spatial coordinates',
            'full_pressure_modes':len(pressure),
            'nonlinear_fourth_moment_work':str(nonlinear),
            'viscous_fourth_moment_work':str(viscous),
            'actual_rate':'a^5*(3559/7680)-nu*a^4*(94563/1024); at a=240nu this is (19325/1024)nu*a^4>0',
            'control_consequence':'Jensen and equality at deterministic initialization exclude nonincreasing projected M4 for ANY exact stochastic representation on this actual local history; a positive original allowance remains possible',
            'trust':'full initial pressure and NS tangent exact; realization by the local smooth NS solution is analytic, not a global solution construction',
        },
        'trust':'exact full Fourier tangents and all 81 tensor entries; actual global fluid identification and stochastic moment/large-frequency conclusions analytic, not new Lean theorems',
    }


if __name__=='__main__':
    print(json.dumps({'entropy_reserve':entropy_balance(),'physical_pressure_identity':pressure_identity(),
                      'actual_regular_flow_test':taylor_green(),
                      'actual_zero_pressure_coupling':exact_zero_pressure_coupling(),
                      'phase_pair_material_repair':phase_pair_material_repair(),
                      'projected_moment_identity':projected_moment_identity(),
                      'generated_fluctuation_source':generated_fluctuation_source(),
                      'actual_projected_moment_tests':actual_projected_moment_tests(),
                      'status':'joint entropy payment survives; naive pressure coefficient and universal material-noise moment depletion fail on actual regular flows; full original-fluid history estimate OPEN'},sort_keys=True,indent=2))
