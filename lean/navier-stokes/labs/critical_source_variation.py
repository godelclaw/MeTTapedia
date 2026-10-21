"""Critical self-return and the actual internal source's variation.

Finite identities and positivity constants are exact. The complete-history
source-variation estimate is analytic; arbitrary-data continuation is open.
"""
import json
from math import isqrt
import sympy as s
from critical_pair_flux import inner, probe_fields
from parent_history_packet import conv, reference_jets
from cyclic_pressure_history import velocity_time_jets
from solenoidal_geometric_cost import add, eqv, f, harmonic, scale
from current_spectrum_renewal import lap, require, zero


def nc(e):
    return inner(e, scale(-1, conv(e, e)), 1)


def dnc(e, q):
    return s.simplify(inner(q, scale(-1, conv(e, e)), 1)
        +inner(e, scale(-1, add(conv(q, e), conv(e, q))), 1))


def independent_derivative(e, q):
    # Exact polarization of a homogeneous cubic, independent of dnc's
    # differentiated formula. No finite-difference approximation.
    return s.simplify((nc(add(e, q))-nc(add(e, scale(-1, q))))/2-nc(q))


def radical_lower(expr):
    value, remainder = s.Rational(0), s.expand(expr)
    bounds = {}
    for n in [2, 5, 6, 10, 14, 22]:
        c = s.expand(expr).coeff(s.sqrt(n))
        if not c:
            continue
        require(c.is_Rational, 'radical coefficient is rational')
        k = isqrt(n*1000**2)
        lo, hi = s.Rational(k, 1000), s.Rational(k+1, 1000)
        require(lo**2 <= n < hi**2, 'exact rational square-root enclosure')
        value += c*(lo if c > 0 else hi)
        remainder -= c*s.sqrt(n)
        bounds[str(n)] = [str(lo), str(hi)]
    require(s.simplify(remainder) == 0, 'every radical retained in sign certificate')
    require(value > 0, 'strict quartic sign certified without floating arithmetic')
    return value, bounds


def self_return():
    original = [harmonic((0, 1, 0)), harmonic((0, 0, 1)), harmonic((1, 0, 0))]
    U, _ = velocity_time_jets(original, s.Rational(1), 3)
    _, V = reference_jets(original, s.Rational(1), 3)
    W = scale(s.Rational(1, 6), add(U[3], scale(-1, V[3])))
    N = scale(-1, conv(W, W))
    canonical, pressure = velocity_time_jets(W, s.Rational(1), 1)
    eqv(add(canonical[1], scale(-1, lap(W))), N, 'quartic return retains the canonical self-pressure')
    direct = dnc(W, N)
    zero(direct-independent_derivative(W, N), 'complete independent cubic polarization')
    expected = (-s.Rational(5053, 31933440)*s.sqrt(6)+s.sqrt(22)/270336+s.sqrt(5)/61440
                +11*s.sqrt(14)/516096+5*s.sqrt(10)/110592+101*s.sqrt(2)/663552)
    zero(direct-expected, 'all quartic receiver terms and modes retained')
    lower, bounds = radical_lower(direct)
    return dict(Q4=str(direct), rational_lower_bound=str(lower), root_enclosures=bounds,
        component_mode_counts_W=[len(z) for z in W], component_mode_counts_N=[len(z) for z in N],
        pressure_mode_counts=[len(z) for z in pressure],
        actual_component='Q4(e(t))=A^4(At)^12 Q4(W)+O(A^4(At)^13)>0 on the inherited original local interval;analytic,periodic',
        failed_claim='universal algebraic self-depletion DNc(e)[-P((e.grad)e)]<=0 is false',
        scope='positive self-component on an actual reached local history;complete Nc derivative also contains source,transport and viscosity;NOT an Rcrit counterexample')


def grad(v, j):
    matrix = f.jac(v)
    return [row[j] for row in matrix]


def physical_variation():
    nu, u, v, h = probe_fields()
    e, d = add(u, scale(-1, v)), add(u, scale(-1, h))
    U, _ = velocity_time_jets(u, nu, 2)
    udot, uddot = U[1], U[2]
    hdot = scale(nu, lap(h))
    Qref = conv(h, v)
    vdot = add(scale(nu, lap(v)), scale(-1, Qref))
    vddot = add(scale(nu, lap(vdot)), scale(-1, conv(hdot, v)), scale(-1, conv(h, vdot)))
    q, qdot = add(udot, scale(-1, vdot)), add(uddot, scale(-1, vddot))
    source = conv(d, v)
    source_dot = add(conv(add(udot, scale(-1, hdot)), v), conv(d, vdot))
    commutator = add(scale(nu, lap(source)), conv(scale(-1, conv(u, u)), v),
                     scale(-1, conv(d, Qref)),
                     scale(-2*nu, add(*(conv(grad(d, j), grad(v, j)) for j in range(3)))))
    eqv(source_dot, commutator, 'complete internal source derivative,including viscous commutator and pressure')
    parts = dict(viscosity=scale(nu, lap(e)), self_return=scale(-1, conv(e, e)),
                 reference_transport=scale(-1, conv(v, e)), internal_source=scale(-1, source))
    eqv(q, add(*parts.values()), 'canonical relative tangent retains every physical part')
    eqv(qdot, add(scale(nu, lap(q)), scale(-1, conv(udot, e)),
                 scale(-1, conv(u, q)), scale(-1, source_dot)), 'complete second physical tangent')
    variation = {name: dnc(e, val) for name, val in parts.items()}
    zero(sum(variation.values())-independent_derivative(e, q), 'full critical production variation by independent polarization')
    Tv_dot = inner(q, conv(v, e), 1)+inner(e, add(conv(vdot, e), conv(v, q)), 1)
    WA_dot = inner(q, source, 1)+inner(e, source_dot, 1)
    half_X_second = inner(q, q, 1)+inner(e, qdot, 1)
    Dc_dot = 2*inner(e, q, 3)
    F2_dot = 2*inner(source, source_dot, -1)
    zero(half_X_second+nu*Dc_dot-sum(variation.values())+Tv_dot+WA_dot,
         'complete second critical energy equation retains source and reference covariance')
    Csecond = nu*Dc_dot/4+F2_dot/nu-sum(variation.values())
    return dict(variation={k: str(v) for k, v in variation.items()}, source_action_derivative=str(F2_dot),
        credit_second_derivative=str(s.simplify(Csecond)),
        complete_source_derivative='A_t=nuDelta A+B(N(u),V)-B(u-h,B(h,V))-2nu sum_j B(partial_j(u-h),partial_j V)',
        weak_source_equation='A_t=T_V[nuDelta(u-h)+N(u)]+T_(V_t)(u-h)',
        component_source_modes=[len(z) for z in source], component_source_derivative_modes=[len(z) for z in source_dot],
        scope='exact full instantaneous operator probe,not a claimed reached history;all source derivatives are derived,not assumed')


def variation_bank():
    y, nu, rho, mu, CG, E0, Z = s.symbols('y nu rho mu CG E0 Z', positive=True)
    zero(s.expand((2*y-3)**2*(4*y**2+4*y+3)/32)-(s.Rational(27, 32)-y**3+y**4/2),
         'nonnegative quartic Young certificate pays the nonlinear weak momentum term')
    r = s.symbols('r', positive=True)
    zero(nu*(rho*r-mu)**2/(2*rho)
         -(rho*nu*r*r/2+nu*mu*mu/(2*rho)-nu*mu*r), 'square Young certificate pays the viscous weak momentum term')
    alpha = mu*CG*E0**s.Rational(1, 4)
    zero(27*alpha**4/(32*(rho*nu)**3)-27*mu**4*CG**4*E0/(32*rho**3*nu**3),
         'all nonlinear clock constants are original-data quantities')
    return dict(norm='H^-1_kappa uses multiplier(kappa^2+|xi|^2)^(-1/2);rho=kappa^(3/2)',
        actual_weak_rate='||A_t||H^-1_kappa<=mu[nu(||grad u||2+||grad h||2)+||u||4^2]+2sqrt(E0) M_t/kappa',
        original_mu='mu=M_bar+M2_bar/kappa;V_m<=||u0||Hm exp(Cm||u0||H(m+1)H) fixes M_bar,M2_bar,M_t_bar before actual u;no force derivative assumption',
        L4='||u||4^2<=CG[chi_D E0+E0^(1/4)Z_u^(3/4)];chi_R3=0,chi_T3=1 retains a possible nonzero mean',
        known_clock='b_A=nu mu sqrt(Z0)+nu mu^2/(2rho)+27mu^4 CG^4 E0/(32rho^3 nu^3)+mu CG chi_D E0+2sqrt(E0) M_t_bar/kappa;all constants fixed from full original datum',
        actual_nonnegative_bank='R_A(t)=rho||u(t)||2^2/2+(H-t)b_A>=0;R_Aprime<=-||A_t||H^-1_kappa',
        original_initial_cost='R_A(0)=rho E0/2+H b_A;finite from full u0,nu,H,kappa before the unknown evolution',
        source_action_variation='int|d/dt||Lambda^-1/2 A||2^2|<=4sqrt(E0) Q R_A(0),Q=sup(kappa U_V+M_V)',
        scope='analytic payment for actual source variation on EVERY actual prefix,BOTH domains;not the open critical self-production payment')


def critical_phase_variation():
    a, b, k, delta, radius = s.symbols('a b k delta radius', positive=True)
    optimal = s.sqrt(a*k*delta/(2*b*b))
    zero((4*b*b*radius+2*a*k*delta/radius).subs(radius, optimal)-4*s.sqrt(2)*b*s.sqrt(a*k*delta),
         'whole-space low frequencies retained in the optimized critical interpolation')
    cap = 16*a**3/k+64*a*k*b*b
    zero((8*a*a*delta**2+64*a*k*b*b*delta).subs(delta, 2*a/k)
         -(cap*delta).subs(delta, 2*a/k), 'uniform L2 cap gives exact fourth-variation coefficient')
    first = [harmonic((0, 0, 1)), {}, {}]
    second = [{}, harmonic((0, 0, 1)), {}]
    zero(inner(first, first, -1)-inner(second, second, -1), 'equal scalar source action can hide different phase')
    zero(inner(add(first, scale(-1, second)), add(first, scale(-1, second)), -1)-1,
         'critical joint source observation retains the phase change')
    return dict(original_caps='a=2sqrt(E0)sup M_V,b=2sqrt(E0)sup U_V;mean(A)=0 on torus',
        whole_space_increment='||Lambda^-1/2(A_b-A_a)||2^4<=L4||A_b-A_a||H^-1_kappa,L4=16a^3/kappa+64a kappa b^2',
        whole_space_payment='sum_partition||Lambda^-1/2 delta A||2^4<=L4 R_A(0)',
        periodic_payment='sum_partition||Lambda^-1/2 delta A||2^2<=2a sqrt(1+kappa^2) R_A(0),period2pi normalized;unit-period factors fixed separately',
        retained='joint vector source and all phases;scalar source-action variation alone misses equal-norm phase changes',
        limitation='prices resolved critical source changes,not every stretching renewal inside an autonomous generated fluid;renewal-to-source-change implication UNPROVED')


def main():
    print(json.dumps(dict(self_return=self_return(), physical_variation=physical_variation(),
        variation_bank=variation_bank(), critical_phase_variation=critical_phase_variation(),
        status='OPEN:unconditional arbitrary-data unforced R3/T3 regularity;Rcrit,R2,Bself remain open;finite identities exact,source-variation payment analytic,not new Lean'),
        indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
