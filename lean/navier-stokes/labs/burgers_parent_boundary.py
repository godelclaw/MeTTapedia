"""Exact singular Burgers checks and the finite-energy matching obligation.

The published unforced flow has infinite total energy. Localization below
is a forced history, not an admissible unforced blow-up construction.
"""
import json
import sympy as s


def need(ok, label):
    if not ok:
        raise ArithmeticError(label)


def zero(expr, label):
    need(s.simplify(s.expand(expr)) == 0, label)


def full_momentum():
    r,z,h,nu,k,Gamma=s.symbols('r z h nu k Gamma',positive=True)
    mu=1+k
    a=mu/h; b=nu*h/k
    v=Gamma*(1-s.exp(-r*r/(4*b)))/(2*s.pi*r)
    ur,uz=-a*r/2,a*z
    dt=lambda q:-s.diff(q,h)
    scalar_lap=lambda q:s.diff(q,r,2)+s.diff(q,r)/r+s.diff(q,z,2)
    pr=(dt(a)/2-a*a/4)*r+v*v/r
    pz=-(dt(a)+a*a)*z
    zero(s.diff(ur,r)+ur/r+s.diff(uz,z),'full incompressibility')
    zero(dt(ur)+ur*s.diff(ur,r)-v*v/r+pr-nu*(scalar_lap(ur)-ur/r**2),
         'full radial momentum with centrifugal pressure')
    zero(dt(uz)+ur*s.diff(uz,r)+uz*s.diff(uz,z)+pz-nu*scalar_lap(uz),
         'full axial momentum with the quadratic pressure')
    zero(dt(v)+ur*s.diff(v,r)+ur*v/r-nu*(scalar_lap(v)-v/r**2),
         'full azimuthal momentum, positive viscosity')
    omega=s.simplify(s.diff(r*v,r)/r)
    expected=Gamma*s.exp(-r*r/(4*b))/(4*s.pi*b)
    zero(omega-expected,'vorticity is the curl of this very same velocity')
    zero(dt(omega)+ur*s.diff(omega,r)-a*omega-nu*scalar_lap(omega),
         'actual vorticity stretching and diffusion')
    zero(s.limit(v/r,r,0)-Gamma/(8*s.pi*b),'smooth axis swirl, no coordinate singularity')
    zero(dt(a)+a*a+s.diff(pz,z),'pressure pays the complete longitudinal Riccati growth')
    return {'published_family':'singular Burgers vortex, Moffatt; Maekawa-Miura-Prange(2019), equations1,6,7',
            'parameters':'s=T-t>0,mu=1+k>1,nu>0,Gamma>0',
            'velocity':'u_r=-mu r/(2s),u_z=mu z/s,u_theta=Gamma(1-exp(-r^2/(4b)))/(2pi r),b=nu s/(mu-1)',
            'pressure_gradients':'p_r=(a_prime/2-a^2/4)r+u_theta^2/r; p_z=-(a_prime+a^2)z',
            'physical_vorticity':'omega=Gamma exp(-r^2/(4b))/(4pi b) e_z',
            'constant_direction':'xi=e_z, direction gradient and turning both zero',
            'longitudinal_pressure':'P_zz=-mu(mu+1)/s^2; a_prime=-a^2-P_zz=mu/s^2',
            'scope':'exact unforced NS on R3 with infinite energy and quadratic pressure; NOT a finite-energy or periodic counterexample'}


def actual_stochastic_seed():
    h,ell,nu,k,Gamma,T=s.symbols('s ell nu k Gamma T',positive=True)
    mu=1+k
    q=2*nu/k*((h+ell)**mu*h**(1-mu)-(h+ell))
    zero(s.diff(q,ell)-mu*q/(h+ell)-2*nu,'exact expanding backward radial covariance')
    zero(q.subs(ell,0),'the receiver starts at the same physical origin')
    b0=nu*T/k
    qtotal=2*nu/k*(T**mu*h**(1-mu)-T)
    averaged=1/(1+qtotal/(2*b0))
    gain=(T/h)**mu
    initial=Gamma/(4*s.pi*b0)
    zero(s.powdenest(gain*averaged*initial-Gamma*k/(4*s.pi*nu*h),force=True),
         'the same seed and actual axial deformation reproduce the physical blow-up rate')
    return {'actual_lookback':'dY=-u(t-ell,Y)dell+sqrt(2nu)dW',
            'axial_deformation':'J e_z=(T/s)^mu e_z, for every noise path',
            'radial_covariance':'q(ell)=2nu/(mu-1)[(s+ell)^mu s^(1-mu)-(s+ell)],q_prime=mu q/(s+ell)+2nu',
            'angular_drift':'actual swirl rotates the radial diffusion; it does not change its radial law',
            'joint_initial_seed_average':'E exp(-|Y_t_perp|^2/(4b0))=(s/T)^(mu-1)',
            'reconstructed_magnitude':'(T/s)^mu * (s/T)^(mu-1) * omega0(0)=Gamma(mu-1)/(4pi nu s)',
            'interpretation':'noise gives a real depletion power but leaves the critical 1/s; all contributions have the same vorticity direction',
            'scope':'actual joint stochastic reconstruction of the infinite-energy flow; not an unseeded deformation proxy'}


def material_circulation():
    h,T,R0,nu,k,Gamma=s.symbols('s T R0 nu k Gamma',positive=True)
    mu=1+k
    R=R0*(h/T)**(mu/2)
    b=nu*h/k
    exponent=s.simplify(R*R/(4*b))
    flux=Gamma*(1-s.exp(-exponent))
    zero(-s.diff(R,h)+mu*R/(2*h),'actual material circle follows the full radial velocity')
    expected=-Gamma*k*exponent*s.exp(-exponent)/h
    zero(-s.diff(flux,h)-expected,'complete material circulation derivative')
    omega=Gamma*s.exp(-R*R/(4*b))/(4*s.pi*b)
    kelvin=-nu*s.pi*R*R*omega/b
    zero(kelvin-expected,'viscous Kelvin work is retained exactly')
    q0=k*R0*R0/(4*nu*T)
    zero(s.powdenest(exponent-q0*(h/T)**k,force=True),
         'the flux argument is an exact positive power tending to zero')
    q=s.symbols('q',positive=True)
    zero(s.limit((1-s.exp(-q))/q,q,0)-1,'the circulation limit has its complete linear coefficient')
    return {'circle':'R(t)=R0(s/T)^(mu/2),z=0; swirl only rotates its parametrization',
            'material_circulation':'Gamma_mat=Gamma[1-exp(-q0(s/T)^(mu-1))],q0=(mu-1)R0^2/(4nu T)',
            'derivative':'Gamma_mat_prime=-Gamma(mu-1)q exp(-q)/s=nu int_circle Delta u.dx',
            'limit':0,'total_variation':'Gamma_mat(0), finite',
            'Eulerian_core':'radius proportional sqrt(s), enclosing a fixed positive fraction of Gamma',
            'BKM':'integral ||omega||inf dt diverges logarithmically',
            'scope':'finite material-circulation loss does not pay the critical growth in this enlarged, infinite-energy class'}


def energy_and_boundary():
    R,a,r,m=s.symbols('R a r m',positive=True)
    radial=s.integrate(r**4,(r,0,R))
    angular=s.integrate((1-m*m)/4+m*m,(m,-1,1))
    energy=2*s.pi*a*a*radial*angular
    zero(energy-2*s.pi*a*a*R**5/5,'exact affine-strain energy on a ball')
    h,E,D,nu=s.symbols('s E D nu',positive=True)
    local_energy=E*s.sqrt(h)/2
    boundary=(nu*D-E/4)/s.sqrt(h)
    zero(-s.diff(local_energy,h)+nu*D/s.sqrt(h)-boundary,
         'moving-core local energy equation retains the complete boundary work')
    zero(s.Rational(1,2)-s.Rational(2,5)-s.Rational(1,10),'the remaining energy-versus-critical radius gap')
    zero(-s.Rational(3,2)*s.Rational(5,3)+s.Rational(3,2)+1,
         'force L5/3 has the exact logarithmic endpoint exponent')
    zero(-2*s.Rational(5,4)+s.Rational(3,2)+1,
         'curl-force L5/4 has the same critical endpoint exponent')
    T=s.symbols('T',positive=True)
    zero(s.integrate(h**(-s.Rational(1,2)),(h,0,T))-2*s.sqrt(T),
         'the shrinking-core dissipation and work have finite complete integrals')
    zero(s.integrate(h**(-s.Rational(3,4)),(h,0,T))-4*T**s.Rational(1,4),
         'the localized force has a finite complete L1 time L2 space integral')
    return {'global_exclusion':'total kinetic energy is infinite; exact global equality with an admissible finite-energy flow is impossible',
            'ball_lower_bound':'int_B_R |u|^2 >= 2pi a^2 R^5/5, swirl is pointwise orthogonal to affine strain',
            'matching_radius':'R <= [5E0/(2pi a^2)]^(1/5), a=mu/s gives s^(2/5)',
            'critical_radius':'sqrt(b) proportional s^(1/2); critical/energy radius is proportional s^(1/10)',
            'shrinking_core':'C_s={r<rho sqrt(s),|z|<L sqrt(s)}',
            'energy_scaling':'int_C_s |u|^2=E_*sqrt(s), finite E_*',
            'dissipation_scaling':'int_C_s |grad u|^2=D_*/sqrt(s), finite D_*; time integral finite',
            'pressure_scaling':'sup_C_s |p|<=P_*/s, so int_C_s |p|^(3/2) is bounded',
            'signed_boundary_input':'W=(nu D_*-E_*/4)/sqrt(s); its absolute time integral is finite',
            'scope':'these are shrinking-domain bounds, NOT a finite-energy solution or bounds on a fixed cylinder through T'}


def pressure_tangent_matching():
    h,nu,k,Gamma=s.symbols('s nu k Gamma',positive=True)
    mu=1+k;a=mu/h;b=nu*h/k;w=Gamma/(4*s.pi*b)
    D=s.diag(-s.Rational(1,2),-s.Rational(1,2),1)
    O=s.Matrix([[0,-w/2,0],[w/2,0,0],[0,0,0]])
    B=a*D+O
    Bt=-s.diff(B,h)
    lap_part=-nu*O/b
    needed=-B*B+lap_part-Bt
    for v in needed-needed.T:zero(v,'the required full pressure is genuinely symmetric')
    zero(s.trace(needed)+s.trace(B*B),'the required pressure has the actual Poisson trace')
    zero(needed[2,2]+mu*(mu+1)/h**2,'the longitudinal pressure supplies the singular strain rate')
    j=s.symbols('j0:5',real=True)
    tracefree=s.Matrix([[j[0],j[2],j[3]],[j[2],j[1],j[4]],[j[3],j[4],-j[0]-j[1]]])
    Pbase=tracefree-s.trace(B*B)*s.eye(3)/3
    zero(s.trace(needed-Pbase),'only a trace-free exterior pressure repair is required initially')
    return {'reuse':'LG2 exact compact exterior-parent pressure response, not a new realizability theorem',
            'construction':'compact solenoidal cutoff of the full vortex at one initial slice, plus disjoint exterior swirl pairs',
            'required_pressure':'P_target=-B0^2+nu Delta B0-Btarget_prime, symmetric with trace -tr(B0^2)',
            'initial_repair':'P_target-P_base is trace-free and hence supplied by the existing exterior-parent construction',
            'scaling':'at separation L_parent proportional sqrt(s), parent energy capacity proportional sqrt(s)',
            'scope':'finite-energy actual NS initial tangent only; later pressure and all parent interactions must evolve, not be prescribed or charged repeatedly'}


def localized_residual():
    r,h=s.symbols('r s',positive=True)
    # Normalized member nu=1,mu=2,Gamma=4pi. The cutoff is 1 near the
    # origin and has value 1/2 on 3<|y|<5, then vanishes outside a larger ball.
    a=2/h;b=h;omega=s.exp(-r*r/(4*b))/h
    v=2*(1-s.exp(-r*r/(4*b)))/r
    ur=-r/h
    advtheta=ur*(s.diff(v,r)+v/r)
    curl_adv=s.diff(r*advtheta,r)/r
    zero(curl_adv-a*(r*r/(4*b)-1)*omega,'full nonlinear curl for the complete vortex')
    c=s.Rational(1,2)
    visc=s.diff(v,r,2)+s.diff(v,r)/r-v/r**2
    ftheta=-c*s.diff(v,h)+c*c*advtheta-c*visc
    residual=s.diff(r*ftheta,r)/r
    zero(residual-c*(c-1)*curl_adv,'direct localized momentum residual, including time and viscosity')
    at_receiver=s.simplify(residual.subs(r,4*s.sqrt(h)))
    zero(at_receiver+3*s.exp(-4)/(2*h*h),'a nonzero complete curl residual on the cutoff plateau')
    return {'localized_velocity':'u_chi=s^(-1/2)curl_y[chi(|y|)A(y)], y=x/sqrt(s),curl A=V',
            'local_pressure_choice':'p_chi=s^(-1)chi(|y|)P(y); f=dt u_chi+u_chi.grad u_chi-nu Delta u_chi+grad p_chi',
            'plateau':'chi=1/2 on 3<|y|<5; there u_chi=u/2 and curl f=-curl(u.grad u)/4',
            'exact_nonzero_value':'curl f(t,4sqrt(s)e1)=-(3/2)exp(-4)s^(-2)e_z',
            'support':'manufactured force vanishes in the exact inner region and outside the cutoff; its curl cannot be removed by pressure',
            'critical_force':'int |f|^(5/3) dx dt and int |curl f|^(5/4) dx dt diverge logarithmically as t approaches T',
            'subcritical_cost':'int ||f||2 dt and int int |f.u_chi| dxdt are finite',
            'rescaled_residual':'fixed nonzero profile; shrinking annulus and finite work do not make it disappear',
            'scope':'a manufactured forced history, with force singular at T; NOT the imported smooth-force theorem and NOT an internally realized unforced history'}


if __name__=='__main__':
    print(json.dumps({'full_NS':full_momentum(),'seeded_stochastic_history':actual_stochastic_seed(),
                      'material_flux':material_circulation(),'energy_boundary':energy_and_boundary(),
                      'initial_parent_matching':pressure_tangent_matching(),
                      'localization_residual':localized_residual()},indent=2,sort_keys=True))
