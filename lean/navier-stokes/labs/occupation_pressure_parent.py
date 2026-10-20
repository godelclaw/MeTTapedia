#!/usr/bin/env python3
"""Exact checks accompanying an original-heat-parent pressure payment.

The diffusion, Lorentz, BMO and div--curl estimates are analytic in
README.md and reuse classical results. Finite checks do not certify
those functional estimates. Full NS pressure and generated modes are
retained in the algebra; no truncated evolution is performed.
Causal norm-duality and bounded-policy arguments are also analytic.
"""

import json

import sympy as s

from green_history_payment import datum, constant
from solenoidal_geometric_cost import (
    f, pm, Q, add, scale, cross, harmonic, projection, eqv,
    velocity_time_jets,
)
from vorticity_direction_payment import reserve_slack, zero


def nash_and_occupation():
    Y, M, nu, heat, level = s.symbols('Y M nu heat level', positive=True)
    radius_squared = (3*s.pi**2*Y/M**2)**s.Rational(2, 3)
    lower_gradient = radius_squared*Y/2
    Cn = 2/(3*s.pi**2)**s.Rational(2, 3)
    zero(Cn*lower_gradient*M**s.Rational(4, 3)-Y**s.Rational(5, 3),
         'whole-space Fourier-splitting Nash constant')
    rate = -2*nu*Y**s.Rational(5, 3)/(Cn*M**s.Rational(4, 3))
    zero(s.diff(Y**(-s.Rational(2, 3)), Y)*rate
         - 4*nu/(3*Cn*M**s.Rational(4, 3)), 'Nash differential inequality')
    heat_constant = (3*Cn/2)**s.Rational(3, 2)
    zero(heat_constant-s.sqrt(3)/s.pi**2, 'whole-space two-interval smoothing')
    age = s.symbols('age', positive=True)
    split = (4*heat/(nu**s.Rational(3, 2)*level))**2
    tail = s.integrate(heat/(nu*age)**s.Rational(3, 2), (age, split, s.oo))
    zero(tail-level/2, 'far-age occupation is below half the level')
    for near_mass in (1, 2):
        volume_upper = 2*near_mass*split/level
        zero(volume_upper-32*near_mass*heat**2/(nu**3*level**3),
             ('weak L3 distribution bound', near_mass))
    # The zero-mean torus Nash proof separates Y<=54 M^2 from the
    # Fourier-splitting case R>=1, using Poincare in the first case.
    Ctorus = 2*s.Integer(54)**s.Rational(2, 3)
    torus_R_squared = (Y/(54*M**2))**s.Rational(2, 3)
    zero(Ctorus*(torus_R_squared*Y/2)*M**s.Rational(4, 3)
         -Y**s.Rational(5, 3), 'zero-mean torus Fourier-splitting constant')
    return {
        'R3_Nash_constant': '2/(3*pi^2)^(2/3)',
        'R3_heat_L1_Linfinity_constant': 'sqrt(3)/pi^2',
        'torus_zero_mean_Nash_constant': '2*54^(2/3), period 2*pi, normalized volume',
        'occupation_bound': '||W||_(3,infinity)<=C_R3/nu; ||W-(S-t)||_(3,infinity)<=C_T3/nu',
        'uniform_in': ['drift size', 'drift derivatives', 'horizon', 'observation path', 'mollifier'],
        'scope': 'constants and scalar algebra checked; PDE smoothing and function-space estimates analytic',
        'signed_extension': 'the same bound holds for signed sources with L1 norm at most one on each time slice',
        'signed_torus_mean': 'subtract mean W(s)=integral_s^S integral phi(t), which need not equal S-s',
    }


def endpoint_sharpness():
    r, horizon, nu = s.symbols('r horizon nu', positive=True)
    W = s.erfc(r/(2*s.sqrt(nu*horizon)))/(4*s.pi*nu*r)
    heat = s.exp(-r*r/(4*nu*horizon))/(4*s.pi*nu*horizon)**s.Rational(3, 2)
    zero(s.diff(W, horizon)-heat, 'exact zero-fluid heat occupation kernel')
    zero(s.limit(r*W, r, 0)-1/(4*s.pi*nu), 'critical inverse-distance singularity')
    eps, outer = s.symbols('eps outer', positive=True)
    logarithmic = s.integrate(4*s.pi*r*r/(4*s.pi*nu*r)**3, (r, eps, outer))
    zero(logarithmic-s.log(outer/eps)/(16*s.pi**2*nu**3),
         'strong L3 logarithmic divergence')
    return {
        'actual_fluid': 'u=0, p=0',
        'point_occupation': 'erfc(r/(2sqrt(nu*S)))/(4pi*nu*r)',
        'endpoint': 'weak L3 is finite; strong L3 is not uniformly finite over mollifiers',
        'scope': 'kernel endpoint obstruction, not a singular fluid',
    }


def direct_level_set_constants():
    K, level, output, mass, C2, C4 = s.symbols(
        'K level output mass C2 C4', positive=True)
    t = s.symbols('t', positive=True)
    high = level**2*(K/level)**3+s.integrate(2*t*(K/t)**3, (t, level, s.oo))
    low = s.integrate(4*t**3*(K/t)**3, (t, 0, level))
    zero(high-3*K**3/level, 'weak-L3 high part belongs to L2')
    zero(low-4*K**3*level, 'weak-L3 low part belongs to L4')
    estimate = 4*C2**2*high/output**2+16*C4**4*low/output**4
    zero(estimate.subs(level, output)
         -(12*C2**2+64*C4**4)*K**3/output**3,
         'distribution proof of the singular-integral weak-L3 bound')
    cut = K/mass**s.Rational(1, 3)
    local = mass*cut**2+s.integrate(2*t*(K/t)**3, (t, cut, s.oo))
    zero(local-3*K**2*mass**s.Rational(1, 3),
         'local L2 norm from the weak-L3 distribution')
    return {
        'singular_integral_weak_constant_cubed': '12*C2^2+64*C4^4',
        'local_square_integral': 'integral_A |h|^2<=3*K^2*measure(A)^(1/3)',
        'Sobolev_level_form': 'integral |v|^2|h|^2<=48*C_S^2*K^2*||grad v||_2^2',
        'pressure_identity': 'integral q Z=-integral ((u-c).grad)u . grad Z',
        'benefit': 'the pressure bound does not require constructing a Hardy/BMO formal theory',
        'scope': 'scalar constants checked; dyadic truncation and functional bounds analytic',
    }


def pressure_split_case(c):
    u = datum(c)
    jets, pressures = velocity_time_jets(u, Q(1), 2)
    nonlinear = projection(cross(u, f.curl(u)))
    heat_first = [f.lap(p) for p in u]
    heat_second = [f.lap(p) for p in heat_first]
    remainder_first = add(jets[1], scale(-1, heat_first))
    remainder_second = add(jets[2], scale(-1, heat_second))
    eqv(remainder_first, nonlinear, ('generated remainder is the full nonlinear source', c))
    DN = projection(add(cross(jets[1], f.curl(u)), cross(u, f.curl(jets[1]))))
    eqv(remainder_second, add([f.lap(p) for p in nonlinear], DN),
        ('second generated tangent retains complete pressure and parents', c))
    b = f.add(constant(2), harmonic((1, 0, 0)),
              harmonic((0, 1, 0), 'cos'), harmonic((0, 0, 1)))
    weight = f.scale(Q(2)/11, f.mul(b, b))
    if pm.mean(weight) != 1:
        raise AssertionError('nonnegative test weight has unit mass')
    q = f.scale(-1, f.lap(pressures[0]))
    outcomes = {}
    for name, v in [('original_carrier', u), ('generated_tangent', remainder_first)]:
        f.equal(pm.divergence(v), {}, (name, 'solenoidal carrier'))
        source = pm.divergence([f.mul(p, weight) for p in v])
        Z = f.green(source)
        left = pm.mean(f.mul(pressures[0], f.adv(v, weight)))
        right = pm.mean(f.mul(q, Z))
        if left != right or not left:
            raise AssertionError((name, 'nonzero complete signed pressure pairing'))
        direct = -pm.mean(f.dot([f.adv(u, p) for p in u], f.grad(Z)))
        if direct != right:
            raise AssertionError((name, 'direct pressure cancellation'))
        shifted_advector = add(u, [constant(1), constant(-2), constant(3)])
        shifted_direct = -pm.mean(f.dot([f.adv(shifted_advector, p) for p in u], f.grad(Z)))
        if shifted_direct != direct:
            raise AssertionError((name, 'any spatial constant can be removed from the advector'))
        if pm.mean(f.dot(v, f.grad(pressures[0]))) != 0:
            raise AssertionError((name, 'the pressure flux has zero spatial mean'))
        shifted = f.add(weight, constant(7))
        f.equal(source, pm.divergence([f.mul(p, shifted) for p in v]),
                (name, 'constant occupation mean is invisible'))
        if any(pm.mean(p) for p in remainder_first):
            raise AssertionError('generated source has zero mean')
        outcomes[name] = str(left)
    # Independent div--curl decomposition of the actual pressure source.
    B = f.jac(u)
    div_curl = f.add(*(f.mul(B[i][j], B[j][i])
                       for i in range(3) for j in range(3)))
    f.equal(q, div_curl, ('same physical pressure source', c))
    return {
        'phase': c, 'signed_pressure_pairings': outcomes,
        'initial_remainder': 'zero',
        'complete_remainder_second_mode_count': len(set().union(*(p.keys() for p in remainder_second))),
        'scope': 'actual initial PDE jets and exact pairing, not a full-history remainder bound',
    }


def resource_and_consumer():
    C, speed0, E, D, nu = s.symbols('C speed0 E D nu', positive=True)
    reserve = C*speed0*E/(2*nu**3)
    paid_rate = C*speed0*D/nu**2
    zero(s.diff(reserve, E)*(-2*nu*D)+paid_rate,
         'actual energy loss pays the complete original-carrier pressure rate')
    E0, E1, E2 = s.symbols('E0 E1 E2', nonnegative=True)
    J = lambda e: C*speed0*e/(2*nu**3)
    zero((J(E0)-J(E1))+(J(E1)-J(E2))-(J(E0)-J(E2)),
         'one reserve telescopes across compatible segments')
    initial, occupied, cost, parent, generated = s.symbols(
        'initial occupied cost parent generated', real=True)
    identity = occupied+cost-initial-parent-generated
    B = s.symbols('B', nonnegative=True)
    zero(identity.subs({parent: J(E0)-J(E1), generated: cost/2+B})
         -(occupied+cost/2+J(E1)-initial-J(E0)-B),
         'the generated signed price is still required by the continuation consumer')
    return {
        'reserve': 'J_a(t)=C_D*||u0||_infty*||u(t)||_2^2/(2nu^3)',
        'paid_rate': '|Pi_a(t)|<=C_D*||u0||_infty*||grad u(t)||_2^2/nu^2',
        'composition': 'the same original heat parent and energy reserve telescope; no reset',
        'remaining': 'Pi_r-(1/2) integral W*mu needs its own original-data price',
        'BKM_if_remaining_paid': 'H*A0+H*sqrt(delta)+J_a(0)+B_r(u0,nu,H,delta)',
    }


def aged_carrier():
    speed0, E0, nu, age = s.symbols('speed0 E0 nu age', positive=True)
    old_speed = s.sqrt(E0)/(8*s.pi*nu*age)**s.Rational(3, 4)
    intrinsic = nu/speed0**2
    ratio = speed0*E0/nu**3
    zero(old_speed.subs(age, intrinsic)
         - speed0*s.sqrt(ratio)/(8*s.pi)**s.Rational(3, 4),
         'original-data bound for every lagged heat carrier')
    x = s.symbols('x', real=True)
    h = s.exp(-x*x/(4*nu*age))/s.sqrt(4*s.pi*nu*age)
    heat_norm_squared = s.integrate(h*h, (x, -s.oo, s.oo))**3
    zero(heat_norm_squared-(8*s.pi*nu*age)**(-s.Rational(3, 2)),
         'whole-space heat kernel L2 norm')
    return {
        'exact_carrier': 'b_age(t)=heat(min(t,age))*u(max(0,t-age))',
        'recent': 'u-b_age=integral_max(0,t-age)^t heat(t-s)*N(u(s)) ds',
        'R3_speed_upper': 'max(M0,sqrt(E0)/(8*pi*nu*age)^(3/4))',
        'torus_speed_upper': 'max(M0,C_T*sqrt(E0)*(1+(nu*age)^(-3/4)))',
        'reserve': 'C_D*M_age*||u(t)||_2^2/(2nu^3), one fixed bank',
        'intrinsic_age': 'nu/M0^2 when M0>0; zero datum is trivial',
        'limitation': 'the recent nonlinear history remains unpaid; no uniform bound as age tends to zero',
    }


def causal_recent_diagnostic():
    H = s.symbols('H', positive=True)
    zero(H*s.sqrt(H**-2)-1, 'a fixed horizon smoothing threshold costs only one')
    occupied, initial, parent, recent, cost = s.symbols(
        'occupied initial parent recent cost', real=True)
    balance = occupied+cost-initial-parent-recent
    diagnostic = s.symbols('diagnostic', real=True)
    zero(balance.subs(recent, diagnostic+cost/2)
         -(occupied+cost/2-initial-parent-diagnostic),
         'causal recent field carries exactly the remaining signed history')
    r, delta = s.symbols('r delta', positive=True)
    zero(s.sqrt(r*r+delta)-s.sqrt(delta)
         -r*r/(s.sqrt(r*r+delta)+s.sqrt(delta)),
         'fixed-threshold density is integrable from enstrophy')
    R0, R, m = s.symbols('R0 R m', real=True)
    invariant = m-(R-R0)/2
    zero(s.diff(invariant, R)*(-cost)+s.diff(invariant, m)*(-cost/2),
         'geometric expenditure and diagnostic mean obey the same account')
    return {
        'equation': 'Xi_t+u.grad Xi-nu Delta Xi=-c_age.grad p/(sqrt(2)nu)-mu_(H^-2)/2, Xi(0)=0',
        'exact_observation': 'integral phi Xi=integral Pi_recent-(1/2)integral W mu',
        'sufficient_unpaid_bound': 'integral_0^S ||Xi_+(t)||_infty dt<=B_recent(u0,nu,H)',
        'BKM_if_proved': 'H*A0+1+J_age(0)+B_recent',
        'global_geometric_allowance': 'R_delta(0)<=||omega0||_2^2/(2sqrt(delta))+E0/(2sqrt(2)nu)',
        'diagnostic_mean': 'integral Xi(t)=(R_delta(t)-R_delta(0))/2<=0',
        'scope': 'Xi is a signed causal diagnostic, not a proved nonnegative reserve or a future-defined allowance',
    }


def generated_activation_constants():
    """Constants for an analytic, actual-history zero-allowance test."""
    u = datum(-1)
    nonlinear = projection(cross(u, f.curl(u)))
    _, pressures = velocity_time_jets(u, Q(1), 1)

    def evaluate(field):
        value = sum((s.Rational(a.x)+s.I*s.Rational(a.y))
                    *s.exp(-s.I*s.pi*k[0]/4) for k, a in field.items())
        return s.simplify(s.expand_complex(value))

    for row in f.jac(u):
        for entry in row:
            zero(evaluate(entry), 'zero initial velocity gradient at the generated-activation point')
    w = f.curl(u)
    for entry in w:
        zero(evaluate(entry), 'zero initial vorticity at the generated-activation point')
    zero(sum(evaluate(entry)**2 for row in f.jac(w) for entry in row)-s.Rational(9, 2),
         'complete regularized-magnitude diffusion coefficient')
    zero(-evaluate(f.dot(nonlinear, f.grad(pressures[0])))-s.Rational(1, 18),
         'first generated carrier has positive local pressure production')
    kappa, t, S = s.symbols('kappa t S', positive=True)
    zero(s.integrate(t*(S-t), (t, 0, S))-S**3/6,
         'full time triangle for generated pressure work')
    zero(s.integrate(S-t, (t, 0, S))-S**2/2,
         'full time triangle for local cost')
    excess = kappa**3/(108*s.sqrt(2))-9*kappa**2/8
    zero(excess/kappa**2-(kappa/(108*s.sqrt(2))-s.Rational(9, 8)),
         'actual scaled excess coefficient')
    chosen = 256
    if not (s.Rational(chosen, 108)**2 > 2*s.Rational(9, 8)**2):
        raise AssertionError('the chosen fixed kappa has strictly positive excess')
    return {
        'datum': 'a U_-1, nu=1, delta=a^2',
        'observation': 'normalized bump of radius 1/a at (-pi/4,0,0)',
        'horizon': 'S=kappa/a^3, kappa=256, a sufficiently large',
        'limits': {
            'a^5_integrated_generated_pressure': 'kappa^3/(108sqrt(2))',
            'a^5_integrated_local_cost': '9kappa^2/4',
        },
        'refuted': 'zero additional allowance for the generated signed term',
        'scope': 'uniform short-time PDE and adjoint asymptotics are analytic, not finite-check certificates or indefinite renewal',
    }


def causal_policy_bank():
    """Scalar checks for a causal payment using the SAME physical pressure."""
    C, B, nu = s.symbols('C B nu', positive=True)
    E0, E, spent, tail = s.symbols('E0 E spent tail', nonnegative=True)
    J0 = C*B*E0/(2*nu**3)
    J = C*B*E/(2*nu**3)
    bank = J0-spent
    zero(bank-J-(J0-J-spent),
         'the signed-observer estimate makes the remaining causal bank nonnegative')
    zero((bank-tail)-(J0-(spent+tail)),
         'existing corrector and cumulative expenditure compose without reset')
    chi, u, head = s.symbols('chi u head', real=True)
    low = chi*u+(1-chi)*head
    high = (1-chi)*(u-head)
    transfer = chi*(u-head)
    zero(low+high-u, 'bounded policy preserves the full physical velocity')
    zero(low-head-transfer, 'policy differs from the lagged carrier by one bounded field')
    zero((u-head)-high-transfer, 'old and new unpaid carriers have the same bounded difference')
    x = s.symbols('x', real=True)
    weight = 1-3*x*x+2*x**3
    zero(weight-(1-x)**2*(1+2*x), 'nonnegative cutoff on its transition interval')
    zero(1-weight-x*x*(3-2*x), 'nonnegative complementary cutoff')
    for endpoint, expected in [(0, 1), (1, 0)]:
        zero(weight.subs(x, endpoint)-expected, 'temporal cutoff endpoint')
        zero(s.diff(weight, x).subs(x, endpoint), 'cutoff has no endpoint derivative jump')
    pressure, cost = s.symbols('pressure cost', real=True)
    root = s.symbols('root', positive=True)
    old_source = -(u-head)*pressure/root-cost/2
    new_source = -high*pressure/root-cost/2
    transfer_source = -transfer*pressure/root
    zero(old_source-new_source-transfer_source,
         'old and policy diagnostics differ by exactly the paid causal corrector')
    threshold, speed, D = s.symbols('threshold speed D', nonnegative=True)
    zero(speed*D-threshold*D-(speed-threshold)*D,
         'layer-cake decomposition on the high-speed time set')
    return {
        'causal_corrector': 'L_u Y_b=-b.grad p/(sqrt(2)nu), Y_b(0)=0',
        'signed_duality_payment': 'integral_0^S ||Y_b(t)||_infty dt<=C_D*B*(E0-E(S))/(2nu^3)',
        'remaining_bank': 'C_D*B*E0/(2nu^3)-integral_0^t ||Y_b||_infty >= C_D*B*E(t)/(2nu^3)>=0',
        'cutoff': 'A=M_lag fixed from original data; chi(M/A)=1 for M<=A and 0 for M>=2A',
        'bounded_carrier': 'b=chi*u+(1-chi)*b_lag, ||b||_infty<=2A',
        'unpaid_carrier': 'c=(1-chi)*c_lag, retaining the full recent nonlinear source',
        'diagnostic_equivalence': 'Xi_old=Xi_policy+Y_d, d=chi*c_lag, ||d||_infty<=3A',
        'resource_bound': 'policy and old positive-peak prices differ by at most a fixed original-data multiple of Q0',
        'memory': 'carry Y_b, Xi, actual recent state and cumulative spending; never reset at re-entry',
        'unpaid': 'the signed high-speed recent history, over all compatible actual continuations',
        'scope': 'scalar identities checked; signed-test norm duality, causal PDE and nonnegativity theorem analytic',
    }


def main():
    reserve_slack()
    print(json.dumps({
        'status': 'all exact checks passed',
        'occupation': nash_and_occupation(),
        'endpoint': endpoint_sharpness(),
        'direct_level_set_proof': direct_level_set_constants(),
        'physical_cases': [pressure_split_case(c) for c in (-1, 1)],
        'resource': resource_and_consumer(),
        'lagged_heat_carrier': aged_carrier(),
        'causal_recent_diagnostic': causal_recent_diagnostic(),
        'generated_activation': generated_activation_constants(),
        'causal_policy_bank': causal_policy_bank(),
        'formal_status': 'analytic partial physical payment with exact fixtures; no new Lean theorem',
    }, indent=2))


if __name__ == '__main__':
    main()
