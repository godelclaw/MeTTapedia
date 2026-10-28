"""Exact parent phases for pressure renewal at an actual vorticity maximum.

The uniform actual NS interval, running-max and stochastic small-viscosity
arguments are analytic. No finite Fourier closure is assumed.
"""
from fractions import Fraction as Q
import json
import sympy as sp
import pressure_history_source as f
import pressure_memory_diffusion as pm
from joint_direction_pressure_defect import harmonic,trace_pair
from cyclic_pressure_history import velocity_time_jets
from pressure_impulse_history import vector_transport


def require(v,label):
    if not bool(v):raise ArithmeticError(label)


def zero(v,label):
    for z in (list(v) if isinstance(v,sp.MatrixBase) else [v]):
        require(sp.simplify(z)==0,(label,z))


def joint_pressure_return():
    a,b,c,px,py,pz=sp.symbols('a b c px py pz',real=True)
    delta=sp.symbols('delta',positive=True)
    B=sp.Matrix([[0,a,0],[0,0,b],[c,0,0]])
    omega=sp.Matrix([-b,-c,-a]);P=sp.diag(px,py,pz)
    sigma=B*omega
    zero(sigma.dot(P*omega)-a*b*c*sp.trace(P),
         'joint pressure sees the full trace independently of the scalar projection')
    source=sp.expand(sigma.dot(P*omega).subs(pz,6*a*b*c-px-py))
    zero(source-6*(a*b*c)**2,'canonical unforced trace fixes the depleting first return')
    pxy,pxz,pyz=sp.symbols('pxy pxz pyz',real=True)
    fullP=sp.Matrix([[px,pxy,pxz],[pxy,py,pyz],[pxz,pyz,pz]])
    zero(sigma.dot(fullP*omega)-a*b*c*sp.trace(fullP)-a*(b*b+c*c)*pxy
         -c*(a*a+b*b)*pxz-b*(a*a+c*c)*pyz,
         'all off-diagonal pressure defects remain in the joint observation')

    zero(omega.dot(sigma)*omega.dot(P*omega)+omega.cross(sigma).dot(omega.cross(P*omega))
         -omega.dot(omega)*sigma.dot(P*omega),'parallel and turning pressure observations retain their shared choices')
    x,y,z,nu=sp.symbols('x y z nu',real=True)
    ff=sp.Function('f')(y);gg=sp.Function('g')(z);hh=sp.Function('h')(x)
    U=sp.Matrix([ff,gg,hh]);coords=(x,y,z);grad=U.jacobian(coords)
    lap=sp.Matrix([sum(sp.diff(v,j,2) for j in coords) for v in U])
    tangent=nu*lap-grad*U
    zero(2*sp.trace(grad*tangent.jacobian(coords))
         +6*sp.diff(ff,y)*sp.diff(gg,z)*sp.diff(hh,x),
         'generic cyclic profile keeps the complete nonlinear pressure source and cancels only its actual heat part')
    return {'family':'arbitrary smooth odd 2pi-periodic f,g,h; U=(f(y),g(z),h(x)); a=f_prime(0),b=g_prime(0),c=h_prime(0)',
        'canonical_pressure':'p0=0,p1=-6Green[f_prime g_prime h_prime]; Hess p1(0) diagonal by parity,trace=6abc',
        'full_unnormalized_return':'(Bomega).P1omega=6(abc)^2>=0',
        'regularized_return':'(Bn).P1n=6(abc)^2/(a^2+b^2+c^2+delta)',
        'whole_torus_integral':'integral (Bomega).P1omega/(|omega|^2+delta)=6 integral (f_prime g_prime h_prime)^2/(|omega|^2+delta)>=0; off-diagonals integrate to zero by joint parity',
        'physical_consumer':'L b=-a_current b-Pn+all retained direction/diffusion terms; pressure contributes -b.Pn to half-energy',
        'scope':'first generated pressure only, not total energy monotonicity or invariant all-time profile family',
        'new_Lean_proof':False,'all_history_payment':'OPEN'}


def main():
    c,eta=sp.symbols('c eta',real=True);T3=lambda z:4*z**3-3*z
    zero(1-T3(c)**2-(1-c*c)*(4*c*c-1)**2,'Chebyshev range certificate')
    F0=T3(c**3);F=(1-eta)*F0+eta*c
    zero(1-F*F-((1-eta)*(1-F0*F0)+eta*(1-c*c)+eta*(1-eta)*(F0-c)**2),
         'strict peak certificate after the shared convex mixture')
    x=sp.symbols('x',real=True);eta0=Q(1,100);b=Q(1,10)
    coeffs={1:Q(-859,3200),3:Q(891,1600),5:Q(891,1600),7:Q(891,6400),9:Q(99,6400)}
    formal=sum(sp.Rational(a.numerator,a.denominator)*sp.cos(k*x) for k,a in coeffs.items())
    zero(sp.expand_trig(formal-(1-sp.Rational(1,100))*T3(sp.cos(x)**3)-sp.cos(x)/100),
         'complete fixed harmonic expansion')
    require(sum(coeffs.values())==1,'the original derivative has its global maximum at zero')
    curvature=-sum(k*k*v for k,v in coeffs.items())
    require(curvature==Q(-1337,50),'nondegenerate original maximum curvature')
    U=[harmonic((0,1,0)),f.scale(b,harmonic((0,0,1))),
       f.add(*(f.scale(a/k,harmonic((k,0,0))) for k,a in coeffs.items()))]
    B,w=f.jac(U),f.curl(U)
    f.equal(pm.divergence(U),{},'actual original incompressibility')
    f.equal(f.tensor_pressure(f.tensor(U,U)),{},'original canonical pressure is exactly zero')
    B0=sp.Matrix([[sp.Rational(str(f.evaluate(z))) for z in row] for row in B])
    require(B0.det()==sp.Rational(1,10),'all three directions participate in the actual initial gradient')
    kinetic=sp.Rational(str(pm.mean(f.dot(U,U))))
    f.equal(trace_pair(B,B),{},'zero scalar canonical pressure source at every original point')
    Ffield=f.add(*(f.scale(a,harmonic((k,0,0),'cos')) for k,a in coeffs.items()))
    f.equal(f.diff(U[2],0),Ffield,'the original primitive retains every harmonic')
    w0=sp.Matrix([sp.Rational(str(f.evaluate(z))) for z in w])
    require(w0==sp.Matrix([-sp.Rational(1,10),-1,-1]),'actual peak curl direction')
    delta=Q(201,100);require(w0.dot(w0)==sp.Rational(delta.numerator,delta.denominator),'exact original global vorticity maximum')
    velocities,pressures=velocity_time_jets(U,Q(0),2)
    require(f.diff(velocities[1][0],2),'actual nonlinear evolution immediately leaves the separable profile family')
    f.equal(pressures[0],{},'full Euler pressure starts at zero')
    product=f.mul(harmonic((0,1,0),'cos'),f.mul(harmonic((0,0,1),'cos'),Ffield))
    expected=f.scale(-6*b,f.green(product))
    f.equal(pressures[1],expected,'first generated pressure retains the full canonical source')
    viscous_velocities,viscous_pressures=velocity_time_jets(U,Q(1),2)
    f.equal(viscous_pressures[1],pressures[1],'the generated first pressure is retained at positive viscosity')
    H1v=vector_transport(U,U,Q(1))
    H2v=[f.add(a,f.scale(-1,f.adv(viscous_velocities[1],h)))
          for a,h in zip(vector_transport(U,H1v,Q(1)),U)]
    for a,z in zip(H1v,viscous_velocities[1]):f.equal(a,z,'viscous original impulse has zero first derivative')
    for a,z,q in zip(H2v,viscous_velocities[2],f.grad(viscous_pressures[1])):
        f.equal(f.add(a,f.scale(-1,z)),q,'positive-viscosity full impulse second derivative retains generated pressure')
    energy_rate=f.scale(2,f.dot(U,viscous_velocities[1]))
    require(pm.mean(f.add(energy_rate,f.scale(2,f.dot(w,w))))==0,
            'the complete unforced kinetic-energy tangent retains viscous dissipation')
    f.equal(pressures[1],f.green(f.scale(2,trace_pair(B,f.jac(velocities[1])))),
            'independent scalar Poisson check with the actual full tangent')
    P1=f.hess(pressures[1]);P10=sp.Matrix([[sp.Rational(str(f.evaluate(z))) for z in row] for row in P1])
    S=sum(a/Q(k*k+2) for k,a in coeffs.items());ss=sp.Rational(S.numerator,S.denominator)
    expectedP=sp.Rational(3,5)*sp.diag(1-2*ss,ss,ss)
    zero(P10-expectedP,'physical anisotropic generated pressure at the running-maximum site')
    contraction=(w0.T*P10*w0)[0]
    require(ss<0 and contraction<0,'the self-consistent generated pressure reinforces this peak direction')
    gamma=sp.factor(-2*contraction/(3*(w0.dot(w0)+sp.Rational(delta.numerator,delta.denominator))))
    require(gamma>0,'positive inviscid logarithmic stochastic reward coefficient')
    joint=joint_pressure_return()
    sigma=B0*w0;square0=w0.dot(w0)
    pressure_pair=sp.factor(sigma.dot(P10*w0)/square0)
    parallel=sp.factor(w0.dot(sigma)*w0.dot(P10*w0)/square0**2)
    turning=sp.factor(w0.cross(sigma).dot(w0.cross(P10*w0))/square0**2)
    require(pressure_pair==sp.Rational(2,67),'the actual adverse spectrum has depleting full unit-direction pressure work')
    require(parallel<0 and turning>0,'pressure-induced turning compensates the adverse scalar curvature')
    zero(parallel+turning-pressure_pair,'the entire actual pressure pairing retains the angular compensation')
    regularized=sp.factor(sigma.dot(P10*w0)/(square0+sp.Rational(delta.numerator,delta.denominator)))
    require(regularized==sp.Rational(1,67),'actual regularized pressure-energy contribution has strict favorable margin')
    abcfield=f.mul(B[0][1],f.mul(B[1][2],B[2][0]))
    sigmafield=f.matvec(B,w);denominator=f.add(f.dot(w,w),{f.ORIGIN:f.QQ_I(delta)})
    diagonal=f.add(*(f.mul(f.mul(sigmafield[i],w[i]),P1[i][i]) for i in range(3)))
    f.equal(f.trace(P1),f.scale(6,abcfield),'full pressure trace supplies the physical global first-return identity')
    f.equal(diagonal,f.scale(6,f.mul(abcfield,abcfield)),
            'whole spatial diagonal pressure work is nonnegative before integration')
    reflected=lambda poly,j:{tuple(-v if k==j else v for k,v in enumerate(mode)):a for mode,a in poly.items()}
    parity_pairs=[]
    for i in range(3):
        for j in range(i+1,3):
            numerator=f.add(f.mul(sigmafield[i],w[j]),f.mul(sigmafield[j],w[i]))
            f.equal(reflected(numerator,i),numerator,'shared normalized pressure numerator is even')
            f.equal(reflected(denominator,i),denominator,'the one physical denominator is even')
            f.equal(reflected(P1[i][j],i),f.scale(-1,P1[i][j]),'full off-diagonal pressure is odd')
            require(P1[i][j],'the parity cancellation tests a nonzero actual pressure field')
            parity_pairs.append([i,j])
    cubic_square_mean=sp.Rational(str(pm.mean(f.mul(abcfield,abcfield))))
    global_lower=sp.factor(6*cubic_square_mean/(2*sp.Rational(delta.numerator,delta.denominator)))
    require(global_lower>0,'complete spatial pressure-energy return has a strict exact lower bound')
    joint['adversarial_global_pairing']={'off_diagonal_parity_pairs':parity_pairs,
        'mean_parent_product_square':str(cubic_square_mean),'regularized_global_pressure_return_lower':str(global_lower),
        'physical_contribution':'-integral b(t).P(t)n(t)=-C_delta t+O(t^2),C_delta>=the displayed positive lower bound'}
    joint['adversarial_spectrum']={'parallel_pressure_work':str(parallel),'turning_pressure_work':str(turning),
        'unit_direction_total':str(pressure_pair),'regularized_total':str(regularized),
        'pressure_half_energy_rate':'-t/67+O(t^2) at base amplitude1, with viscosity positive allowed'}

    H1=vector_transport(U,U,Q(0))
    H2=[f.add(a,f.scale(-1,f.adv(velocities[1],h))) for a,h in zip(vector_transport(U,H1,Q(0)),U)]
    I1=[f.add(a,f.scale(-1,z)) for a,z in zip(H1,velocities[1])]
    I2=[f.add(a,f.scale(-1,z)) for a,z in zip(H2,velocities[2])]
    for z in I1:f.equal(z,{},'zero original-pressure impulse derivative')
    for a,z in zip(I2,f.grad(pressures[1])):f.equal(a,z,'actual first nonzero impulse uses the generated full pressure')
    gradw=[f.grad(z) for z in w]
    require(all(f.evaluate(z)==0 for row in gradw for z in row),'local direction diffusion is zero at the symmetry point')
    Hessg=sp.Matrix([[sp.Rational(str(f.evaluate(f.diff(f.diff(f.dot(w,w),i),j)))) for j in range(3)] for i in range(3)])
    zero(Hessg-sp.diag(-sp.Rational(1337,25),-2,-sp.Rational(1,50)),'nondegenerate global-peak Hessian')
    inviscid_rate=2*sum(sp.Rational(str(f.evaluate(a)))*sp.Rational(str(f.evaluate(z))) for a,z in zip(w,f.curl(velocities[1])))
    require(inviscid_rate==sp.Rational(3,5),'strict actual initial record growth')
    visc_rate=2*sum(sp.Rational(str(f.evaluate(a)))*sp.Rational(str(f.evaluate(f.lap(z)))) for a,z in zip(w,w))
    require(visc_rate==-sp.Rational(111,2),'entire viscous record cost')
    A,nu=sp.symbols('A nu',positive=True)
    rate=A*A*(sp.Rational(3,5)*A-sp.Rational(111,2)*nu)
    require(rate.subs({A:100,nu:1})==45000,'explicit positive-viscosity new-record tangent')
    actual_viscous_rate=2*sum(sp.Rational(str(f.evaluate(a)))*sp.Rational(str(f.evaluate(z)))
                            for a,z in zip(w,f.curl(viscous_velocities[1])))
    require(actual_viscous_rate==sp.Rational(3,5)-sp.Rational(111,2),
            'independent complete positive-viscosity tangent matches the claimed record rate')
    Hessw=sum(sp.Rational(str(f.evaluate(f.diff(f.diff(z,i),j))))**2 for z in w for i in range(3) for j in range(3))
    diffusion_coefficient=sp.factor(-4*Hessw/(2*sp.Rational(delta.numerator,delta.denominator)))
    require(diffusion_coefficient<0,'Brownian sampling initially depletes despite later adverse generated pressure')
    # Whole-field symmetries extend to actual solutions by uniqueness.
    for m in [(0,0,0),(0,1,1),(1,0,1),(1,1,0)]:
        signs=tuple((-1)**q for q in m)
        diag=(1,signs[1],signs[1]*signs[2])
        translated=[{k:c*(1 if sum(a*b for a,b in zip(k,m))%2==0 else -1) for k,c in v.items()} for v in U]
        reflected=[{tuple(a*b for a,b in zip(k,diag)):diag[j]*c for k,c in v.items()} for j,v in enumerate(U)]
        for a,bv in zip(translated,reflected):f.equal(a,bv,'full initial orthogonal/translation symmetry at record sites')
    for v in U:
        f.equal({tuple(-a for a in k):c for k,c in v.items()},f.scale(-1,v),
                'oddness fixes actual stagnation sites under PDE uniqueness')
    print(json.dumps({'joint_first_return':joint,'data':'U=(sin y,(1/10)sin z,h(x)), h_prime=(99/100)T3(cos^3 x)+(1/100)cos x',
       'derivative_coefficients':{str(k):str(v) for k,v in coeffs.items()},
       'heat_parent_resolvent':str(ss),'initial_pressure':0,'original_squared_L2':str(kinetic),
       'initial_gradient_determinant':'1/10','initial_global_vorticity_square':str(delta),
       'generated_pressure_direction_contraction':str(contraction),'Euler_log_reward_cubic':str(gamma),
       'initial_Brownian_log_reward_quadratic':str(diffusion_coefficient),
       'initial_global_peak_Hessian':str(Hessg),'record_rate':'A^2[(3/5)A-(111/2)nu]','record_tangent_at_A100_nu1':'45000',
       'optimized_finite_A0_asserted':False,'component_maximum_asserted':False,
       'physical_family':'u_A(t)=A V^(1/A)(A t), viscosity=1, delta_A=(201/100)A^2',
       'canonical_pressure_mode_counts':[len(z) for z in pressures],
       'velocity_jet_mode_counts':[[len(z) for z in v] for v in velocities],
       'analytic_conclusion':'for fixed sufficiently small tau0 and all sufficiently large finite A, t=tau0/A is a running global maximum and log F_J(t,0)>0; p0=0 so J=I',
       'scope':'actual local periodic histories, not an arbitrary higher-datum threshold, full original allowance obstruction or singularity',
       'new_critical_power_gain':0,'new_Lean_proof':False},indent=2,sort_keys=True))

if __name__=='__main__':main()
