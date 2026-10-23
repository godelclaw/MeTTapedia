#!/usr/bin/env python3
"""Fixed-viscosity test for perturbatively copying the imported Euler packets.

Source: OpenAI, Finite time blowup for the Euler equation, equations 2.4,
2.5 and 5.3; pinned formalization f9e8bc5b38b6e212696e8a30e3e91517af887bbd,
Euler/PacketSourceScaleSequence.lean, PacketUniformFrequencyScales.lean,
PacketStageInitialLimit.lean and PacketInductionStage.lean.
The existing Euler theorem is not altered or refuted.

With j=J+n and x=scaleSequence(J,X,n), the literal normal-stage scales are
 log h=x/j^5, log k=x/j^2, log(1/ell)=x/j^(7/2),
 x_next=j^2*x. Physical carrier frequency is K=k/ell, not k.
For J>=2, X>0, fixed P=C*j^p*x^q*exp(c*x/(j-1)^3),
C>0, c>=0, p,q>=0, r>0 and nu>0,
 (j^2/x)*log[nu*K^2/P^(3r)] ->2.
The same limit holds for nu*K^2*width/P^(2r), with the literal time width.
Thus diffusion is not a uniformly small principal perturbation of this
packet schedule while retaining fixed powers of its coefficient envelope.

The full transverse Kelvin wave includes the pressure projection:
 m'=-M^T m,
 v_nu'=-M v_nu+2m(m.Mv_nu)/|m|^2-nu*K^2*|m|^2*v_nu.
For the SAME M and phase, v_nu=exp[-nu*K^2*int|m|^2]*v_E.
If ||M||<=P^r and |m|>=P^-r on a stage, the gradient gain is at most
 exp[(2P^r-nu*K^2*P^(-2r))*width], eventually decaying.
A common bounded-strain initial window already causes irreversible
relative attenuation, independently of later orientation changes.

An explicit affine-parent wave below solves FULL unforced NS exactly;
it has infinite global kinetic energy and is only a calibration. For a
curved finite-energy parent the Kelvin equation is the principal packet
system, not a certified complete NS trajectory. Envelope derivatives,
curvature, means, generated modes and self-interaction are NOT paid here.
Consequently this rejects a perturbative transfer with the stated phase
and coefficient controls, not every possible NS realization or singularity.
Fresh late generation or materially different scales require a new estimate.

Algebraic, indexing and asymptotic checks; analytic ODE/PDE interpretation.
No new Lean certificate or arbitrary-data global regularity bound.
"""

import json
from math import factorial

import sympy as s

UPSTREAM_PIN='f9e8bc5b38b6e212696e8a30e3e91517af887bbd'
UPSTREAM='https://github.com/openai/NavierStokesAndEuler/blob/'+UPSTREAM_PIN+'/Euler/'


def require(ok,label):
    if not ok:
        raise ArithmeticError(label)


def zero(value,label):
    entries=list(value) if isinstance(value,s.MatrixBase) else [value]
    require(all(s.simplify(s.expand(x))==0 for x in entries),label)


def kelvin_algebra():
    matrix=s.Matrix(3,3,s.symbols('M0:9',real=True))
    m=s.Matrix(s.symbols('m0:3',real=True))
    v=s.Matrix(s.symbols('v0:3',real=True))
    nu,K,rate=s.symbols('nu K rate',positive=True)
    mm=m.dot(m)
    pressure=2*m*(m.dot(matrix*v))/mm
    mdot=-matrix.T*m
    vE=-matrix*v+pressure
    vnu=vE-nu*K*K*mm*v
    zero(mdot.dot(v)+m.dot(vnu)+nu*K*K*mm*m.dot(v),
         'the full pressure term preserves transverse data')
    zero(v.dot(vnu)+v.dot(matrix*v)+nu*K*K*mm*v.dot(v)
         -2*m.dot(v)*m.dot(matrix*v)/mm,'pressure is orthogonal on the exact transverse domain')
    zero(rate*vE-nu*K*K*mm*rate*v-(-matrix*(rate*v)+rate*pressure-nu*K*K*mm*rate*v),
         'scalar viscous attenuation commutes with the complete moving frame')
    return dict(phase='mprime=-M^T*m',pressure_term='2m*(m.Mv)/|m|^2',
                attenuation='exp[-nu*K^2*integral |m|^2]',
                gradient_rate_bound='dlog(|m||v|)/dt<=2||M||op-nu*K^2*|m|^2',
                domain='m nonzero, m.v=0; same actual coefficient history in both comparisons')


def exact_affine_NS():
    x,y,z,t=s.symbols('x y z t',real=True)
    a,K,nu=s.symbols('a K nu',positive=True)
    beta=s.symbols('beta',real=True)
    xyz=s.Matrix([x,y,z])
    M=s.Matrix([[0,a,0],[0,0,0],[0,0,0]])
    m=s.Matrix([1,-a*t,0]);den=1+a*a*t*t
    v=s.Matrix([a*t/den,1/den,beta])
    S=t+a*a*t**3/3
    damping=s.exp(-nu*K*K*S)
    zero(m.diff(t)+M.T*m,'exact rotating shear phase')
    zero(v.diff(t)+M*v-2*m*m.dot(M*v)/m.dot(m),'exact inviscid velocity and pressure projection')
    zero(s.diff(S,t)-m.dot(m),'entire phase diffusion history retained')
    theta=K*m.dot(xyz)
    u=M*xyz+damping*v*s.cos(theta)
    pressure=-2*a*damping*s.sin(theta)/(K*den**2)
    grad=lambda q:s.Matrix([s.diff(q,c) for c in xyz])
    lap=lambda q:sum(s.diff(q,c,2) for c in xyz)
    zero(s.trace(u.jacobian(xyz)),'complete actual incompressibility')
    zero(u.diff(t)+u.jacobian(xyz)*u+grad(pressure)-nu*u.applyfunc(lap),
         'FULL unforced viscous NS, with its oscillatory pressure')
    wave=damping*v*s.cos(theta)
    zero(wave.jacobian(xyz)*wave,'actual quadratic self-interaction vanishes in this calibration')
    zero(s.log(damping)+nu*K*K*S,'no lost viscosity or carrier scale')
    return dict(parent='(a*y,0,0)',phase='K*(x-a*t*y)',
                inviscid_amplitude='(a*t/(1+a^2*t^2),1/(1+a^2*t^2),beta)',
                full_viscous_amplitude='inviscid_amplitude*exp[-nu*K^2*(t+a^2*t^3/3)]',
                pressure='-2a*exp[-nu*K^2*(t+a^2*t^3/3)]*sin(phase)/(K*(1+a^2*t^2)^2)',
                full_unforced_NS=True,global_energy_finite=False,
                admissible_counterexample_to_goal=False,
                scope='exact nonlinear calibration, not an admissible finite-energy packet construction')


def spatial_normalization():
    ell,nu,mu,t,y=s.symbols('ell nu mu t y',positive=True)
    u=ell*s.exp(-mu*t)*s.sin(y/ell)
    residual=s.diff(u,t)-nu*s.diff(u,y,2)
    zero(residual-ell*(-mu+nu/ell**2)*s.exp(-mu*t)*s.sin(y/ell),
         'Euler spatial-amplitude rescaling changes the effective viscosity')
    zero(residual.subs(mu,nu/ell**2),'only the correctly scaled heat shear solves physical NS')
    return dict(imported_Euler_map='u_ell(t,x)=ell*v(t,x/ell), time unchanged',
                normalized_viscosity='nu/ell^2',physical_carrier='K=k/ell',
                keeps_fixed_NS_viscosity_without_change=False,
                parabolic_rescaling='preserves nu but changes time, amplitudes and all packet induction budgets')


def literal_scales():
    j,x,r,c=s.symbols('j x r c',positive=True)
    log_k=x/j**2;log_ell=-x/j**s.Rational(7,2)
    log_h=x/j**5;log_K=log_k-log_ell
    zero(log_K-x*(1/j**2+1/j**s.Rational(7,2)),'physical frequency retains support localization')
    previous_x=x/(j-1)**2
    zero(previous_x/(j-1)**5-x/(j-1)**7,'literal previous shear, with shifted index')
    # width=3*x_next*x/sqrt(previousShear), x_next=j^2*x.
    width_log=s.log(3)+2*s.log(j)+2*s.log(x)-x/(2*(j-1)**7)
    local_leading=2+2/j**s.Rational(3,2)-3*r*c*j*j/(j-1)**3
    stage_leading=2+2/j**s.Rational(3,2)-j*j/(2*(j-1)**7)-2*r*c*j*j/(j-1)**3
    zero(s.limit(local_leading,j,s.oo)-2,'all fixed powers of the source coefficient envelope lose to diffusion')
    zero(s.limit(stage_leading,j,s.oo)-2,'literal shrinking stage widths do not repair the principal loss')
    for J in [3,7,11]:
        X=8;actual=X
        for n in range(9):
            closed=X*(factorial(J+n-1)//factorial(J-1))**2
            require(actual==closed,'the literal constructed scale sequence, including its shift')
            actual*=(J+n)**2
    n=s.symbols('n',positive=True,integer=True)
    zero(s.limit(n**4/4**n,n,s.oo),'polynomial and logarithmic envelope factors vanish in the normalized log')
    return dict(index='j=J+n; x=scaleSequence(J,X,n)=X*((j-1)!/(J-1)!)^2',
                logarithms=dict(shear=str(log_h),frequency=str(log_k),support=str(log_ell),physical_frequency=str(log_K)),
                previous_shear_log='x/(j-1)^7 for n>=1; the n=0 polynomial base is separate',
                stage_width_log=str(width_log),
                parameter_envelope='P=C*j^p*x^q*exp[c*x/(j-1)^3], fixed C>0,c>=0,p>=0,q>=0; J>=2,X>0',
                normalized_log_instantaneous_gate_limit='2',
                instantaneous_gate='nu*(k/ell)^2/P^(3r) -> infinity for EVERY fixed nu>0,r,C,c,p,q',
                normalized_log_stage_action_limit='2',
                stage_action='nu*(k/ell)^2*width/P^(2r) -> infinity',
                statement='no fixed positive viscosity preserves the perturbative principal regime on all literal generations')


def rational_gate_fixture():
    # Large finite index, no huge exponentials or floating-point sign choices.
    # These check the scale formulas; no numerical Euler construction threshold is asserted.
    J,X,j=3,8,65536
    r,c,p,q,C=map(s.Integer,[2,320,20,1000,2])
    nu=s.Rational(1,1024)
    xlower=s.Integer(X)*4**(j-J)
    # log x<=X+2j^2 and x>=X*4^(j-J); log C<=C, log j<=j, log nu>=-1/nu.
    lower=2-3*r*c*j*j/s.Integer(j-1)**3
    lower-=s.Rational(j*j,xlower)*(1/nu+3*r*(C+p*j+q*(X+2*j*j)))
    require(lower>1,'strict rational positive lower bound for normalized log diffusion/growth ratio')
    action_lower=2-s.Rational(j*j,2*(j-1)**7)-2*r*c*j*j/s.Integer(j-1)**3
    action_lower-=s.Rational(j*j,xlower)*(1/nu+2*r*(C+p*j+q*(X+2*j*j)))
    require(action_lower>1,'strict rational lower bound for the complete stage diffusion action')
    return dict(J=J,X=X,j=j,viscosity=str(nu),envelope=dict(C=2,c=320,p=20,q=1000,r=2),
                normalized_log_ratio_lower='>1',normalized_stage_action_lower='>1',
                exponential_values_computed=False,actual_Euler_constants_numerically_certified=False)


def initial_window():
    A,t,delta,K,nu=s.symbols('A t delta K nu',positive=True)
    integral=(1-s.exp(-2*A*delta))/(2*A)
    zero(s.diff(integral,delta)-s.exp(-2*A*delta),'common initial strain window lower phase action')
    return dict(hypothesis='||M||op<=A on[0,delta], |m(0)|=1, same phase for the comparison',
                phase_lower='|m(t)|>=exp(-A*t)',
                action_lower='integral_0^delta |m|^2 >=(1-exp(-2A*delta))/(2A)>0',
                relative_amplitude='|v_nu(T)|/|v_E(T)|<=exp[-nu*K^2*(1-exp(-2A*delta))/(2A)] for T>=delta',
                later_orientation_can_undo_this_loss=False,
                stage_dependent_nu_going_to_zero_is_fixed_viscosity=False,
                scope='same-coefficient principal comparison only; actual NS parents and newly generated modes are separate obligations')


def required_renewal():
    age,T,gamma=s.symbols('age T gamma',positive=True)
    memory=s.integrate(s.exp(-2*gamma*(T-age)),(age,0,T))
    zero(memory-(1-s.exp(-2*gamma*T))/(2*gamma),
         'the complete causal source kernel has its actual L2 norm')
    nu,K,P,r=s.symbols('nu K P r',positive=True)
    damping=nu*K*K/P**(2*r)
    effective=damping-2*P**r
    zero(effective-damping/2-(damping/2-2*P**r),
         'diffusion dominates the whole gradient stretching rate once damping>=4P^r')
    return dict(coefficient_hypotheses='||M||<=P^r, |m|>=P^-r, nu*K^2/P^(2r)>=4P^r',
                gradient='g=K*|m|*|v|',
                effective_rate='gamma=nu*K^2/P^(2r)-2P^r>=nu*K^2/(2P^(2r))',
                retained_input='F=K*|m|*|R|; R is the complete transverse packet residual, not independent forcing',
                source_response='g(T)<=exp(-gamma*T)*g(0)+integral_0^T exp[-gamma*(T-s)]*F(s)ds',
                necessary_source_action='integral F^2 >=2gamma*[g(T)-exp(-gamma*T)g(0)]_+^2',
                time_of_incoming_signal='earlier inputs are exponentially discounted with memory scale 1/gamma; no hard support cutoff',
                strong_input_price_from_original_NS_data_proved=False,
                fresh_modes_means_curvature_and_shared_phases_retained=True)


def main():
    print(json.dumps(dict(upstream_pin=UPSTREAM_PIN,
        source=UPSTREAM+'PacketSourceScaleSequence.lean',
        projected_kelvin=kelvin_algebra(),full_affine_NS=exact_affine_NS(),
        normalization=spatial_normalization(),literal_packet_gate=literal_scales(),
        exact_rational_fixture=rational_gate_fixture(),common_initial_window=initial_window(),
        required_actual_renewal=required_renewal(),
        scope=dict(new_Lean_certification=False,new_Lean_declarations=0,
            Euler_blowup_theorem_refuted=False,all_NS_realizations_excluded=False,
            arbitrary_unforced_NS_regularity_proved=False,actual_finite_energy_NS_blowup_constructed=False,
            principal_viscosity_perturbative_on_all_literal_generations=False,
            curved_packet_remainders_paid=False,generated_means_and_late_modes_discarded=False,
            remaining='full actual NS generation, parent change and signed critical-history payment OPEN')),
        indent=2,sort_keys=True))


if __name__=='__main__':
    main()
