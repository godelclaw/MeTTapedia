"""Complete parent-feedback packets and the unpaid generated self-stretching.

Finite Fourier, time-convolution, positivity and pressure coefficients are
exact. Actual prefix energy payments, local PDE sign comparisons and
continuation implications are analytic in README.md, not new Lean proofs.
Finite amplitude packets are not finite-amplitude NS solutions.
"""
import itertools
import json
import math
from fractions import Fraction as Q

import sympy as sp
import paired_stretching_history as ep
from pressure_control_envelope import cascade_parts
from current_spectrum_renewal import lap, nonlinear, require, zero
from cyclic_pressure_history import velocity_time_jets
from solenoidal_geometric_cost import add, eqv, f, harmonic, pm, projection, scale


def mean(p):
    return sp.Rational(pm.mean(p))


def conv(u, v):
    return projection([f.adv(u, p) for p in v])


def trilinear(a, b, c):
    return mean(f.dot(f.curl(a), f.matvec(f.jac(b), f.curl(c))))


def dg(u, v):
    return sum(trilinear(*[v if k == j else u for k in range(3)]) for j in range(3))


def reference_jets(u, nu, order):
    heat, ref = [u], [u]
    for n in range(order):
        if n:
            heat.append(scale(nu, lap(heat[-1])))
        source = add(*(scale(math.comb(n, r), conv(heat[r], ref[n-r])) for r in range(n+1)))
        ref.append(add(scale(nu, lap(ref[-1])), scale(-1, source)))
    heat.append(scale(nu, lap(heat[-1])))
    return heat, ref


def joint_shell_cancellation():
    ring = f.QQ_I.poly_ring('a', 'b', 'c')
    a, b, c = ring.gens
    u = [f.scale(a, harmonic((0, 1, 0))), f.scale(b, harmonic((0, 0, 1))),
         f.scale(c, harmonic((1, 0, 0)))]
    N = scale(-1, conv(u, u))
    C = scale(-1, conv(u, N))
    eqv(conv(N, u), [{}, {}, {}], 'the whole left three-leaf return is a pressure gradient')
    require({sum(q*q for q in k) for row in N for k in row} == {2}, 'generated parent is a full heat shell')
    require({sum(q*q for q in k) for row in C for k in row} == {1, 5}, 'all later packet shells retained')
    returns = {}
    for shell in [1, 5]:
        part = [{k: v for k, v in row.items() if sum(q*q for q in k) == shell} for row in C]
        ret = scale(-1, conv(part, u))
        value = ring.to_sympy(f.dot(N, ret).get((0, 0, 0), ring.zero))
        returns[shell] = value
    aa, bb, cc = sp.symbols('a b c')
    zero(returns[1]+sp.Rational(3, 8)*aa**2*bb**2*cc**2, 'full fundamental-shell return has a negative shared coefficient')
    zero(returns[5], 'fifth-shell field has zero observation, not zero field')
    zero(ring.to_sympy(f.dot(N, nonlinear(N)).get((0, 0, 0), ring.zero)),
         'balanced packet observation vanishes by exact nonlinear kinetic cancellation')
    return dict(ordered_operator='B(a,b)=-int_0^t H_(nu(t-s))P[(a.grad)b](s)ds',
        datum='u0=(a sin y,b sin z,c sin x)',
        exact_zero='B(B(h,h),h)=0 for the complete time history, h=heat u0',
        zero_propagation='any finite ordered interaction tree containing this exact three-leaf subtree vanishes by bilinearity;new parents are not assumed to satisfy the same hypothesis',
        source_shells=[2], next_shells=[1, 5],
        observed_returns={str(k): str(v) for k, v in returns.items()},
        retained='the fifth-shell and balanced packet fields remain in the full remainder despite zero leading observation')


def spine_fields(heat, order):
    V = [{}, heat]
    for n in range(2, order+1):
        source, _ = ep.project(ep.advection(heat, V[-1]))
        V.append({k: tuple(ep.heat_convolution(a, sum(q*q for q in k)) for a in row)
                  for k, row in source.items()})
    return V


def complete_packets():
    U, _, pressures = ep.amplitude_fields((1, 1, 1), order=6)
    V = spine_fields(U[1], 6)
    G6 = ep.add(ep.literal_cubic(U, 6), ep.scale(-1, ep.literal_cubic(V, 6)))
    G8 = ep.add(ep.literal_cubic(U, 8), ep.scale(-1, ep.literal_cubic(V, 8)))
    inner = ep.heat_convolution({(3, 1): Q(1)}, 1)
    returned = ep.heat_convolution(ep.multiply({(1, 0): Q(1)}, inner), 2)
    explicit = ep.scale(Q(-3, 8), ep.multiply({(2, 0): Q(1)}, returned))
    require(G6 == explicit, 'every sixth-degree convolution agrees with the complete signed packet factorization')
    require(ep.integral_infinity(G6) == Q(-1, 1536) and ep.jet(G6, 3) == Q(-3, 8),
            'complete packet matches the previous local NS comparison')
    positive, negative, certificate = cascade_parts(G8)
    require(not negative and positive == G8 and certificate['levels'] == 16,
            'entire next feedback packet has a positive convolution certificate')
    require(ep.integral_infinity(G8) == Q(39971, 163840000)
            and ep.jet(G8, 5) == Q(2599, 160), 'the first renewed packet has positive full-history cost')
    bank = ep.tail_integral(G8)
    require(not ep.add(ep.derivative(bank), G8), 'one original packet bank pays every interval without restart')
    require(ep.jet(bank, 0) == Q(39971, 163840000), 'initial complete packet reserve is finite')
    # Sign flips of each parent, cyclic permutation and exact two-parent
    # reconstruction force the general degree-eight amplitude factor.
    W, _, _ = ep.amplitude_fields((1, 2, 3), order=6)
    O = spine_fields(W[1], 6)
    require(ep.add(ep.literal_cubic(W, 6), ep.scale(-1, ep.literal_cubic(O, 6))) == ep.scale(36, G6),
            'independent unequal-amplitude complete sixth-degree fixture')
    require(ep.add(ep.literal_cubic(W, 8), ep.scale(-1, ep.literal_cubic(O, 8))) == ep.scale(168, G8),
            'shared degree-eight factor (abc)^2(a^2+b^2+c^2)/3 retains the unequal choices')
    threshold = -ep.integral_infinity(G6)/ep.integral_infinity(G8)
    require(threshold == Q(320000, 119913)
            and ep.integral_infinity(G6)+4*ep.integral_infinity(G8) > 0,
            'negative first credit cannot cover the next bill at all amplitudes')
    return dict(actual_coefficient_mode_counts=list(map(len, U)), reference_mode_counts=list(map(len, V)),
        retained_pressure_counts=list(map(len, pressures)),
        sixth_profile=ep.encode(G6), eighth_profile=ep.encode(G8),
        sixth_all_time='G6(t)=-(3(abc)^2/8)e^(-4nu t)int_0^t r(t-r)e^(-2nu r)dr<=0',
        sixth_integral='-(abc)^2/(1536nu^4)',
        eighth_all_time='G8(t)=(abc)^2(a^2+b^2+c^2)/(3nu^5)*gamma8(nu t)>0 if abc!=0,t>0',
        eighth_integral='39971(abc)^2(a^2+b^2+c^2)/(491520000nu^6)',
        eighth_positive_certificate=certificate, eighth_tail_reserve=ep.encode(bank),
        common_amplitude_credit_threshold_squared=str(threshold),
        exact_remainder='u=P4+R_u,V=S4+R_V;R_u=B(u,R_u)+B(R_u,P4)+sum_(i+j>=5,i,j<=4)B(U_i,U_j);R_V=B(h,R_V)+B(h,V4);no infinite series convergence or discarded nonlinear remainder',
        scope='complete homogeneous Duhamel contributions,not a full finite-amplitude NS trajectory or an arbitrary-history bound')


def actual_scale_and_memory():
    u = [harmonic((0, 2, 0)), harmonic((0, 0, 3)), harmonic((1, 0, 0))]
    records = []
    for nu in [sp.Rational(1, 2), sp.Rational(1), sp.Rational(3, 2), sp.Rational(2)]:
        actual, pressures = velocity_time_jets(u, nu, 3)
        heat, ref = reference_jets(u, nu, 3)
        d = [add(a, scale(-1, b)) for a, b in zip(actual, heat)]
        memory = [add(*(scale(math.comb(n, r), conv(d[r], ref[n-r])) for r in range(n+1)))
                  for n in range(3)]
        N = [add(actual[j+1], scale(-nu, lap(actual[j]))) for j in range(2)]
        Qref = [add(scale(nu, lap(ref[j])), scale(-1, ref[j+1])) for j in range(2)]
        for n in [0, 1]:
            source = []
            for r in range(n+1):
                cross = add(*(conv([f.diff(p, k) for p in d[r]],
                                  [f.diff(p, k) for p in ref[n-r]]) for k in range(3)))
                source.append(scale(math.comb(n, r), add(conv(N[r], ref[n-r]),
                              scale(-1, conv(d[r], Qref[n-r])), scale(-2*nu, cross))))
            eqv(add(memory[n+1], scale(-nu, lap(memory[n]))), add(*source),
                'full evolving memory source retains pressure,viscosity and differentiated parent covariances')
        e2 = add(actual[2], scale(-1, ref[2]))
        e3 = add(actual[3], scale(-1, ref[3]))
        eqv(e2, scale(-1, memory[1]), 'the first actual parent-memory birth is retained')
        second = dg(u, e2)
        third = dg(u, e3)+3*sum(trilinear(*p) for p in itertools.permutations([u, actual[1], e2]))
        zero(second, 'all second-order observer cross terms retained')
        zero(third-sp.Rational(133, 8), 'changed frequency scales amplify the actual first return')
        zero(dg(u, actual[1])-sp.Rational(49, 4), 'actual stretching remains positive')
        zero(mean(f.dot(e2, e2))-sp.Rational(181, 56), 'the changed-scale parent is not a pressure gradient')
        zero(-mean(f.dot(e2, memory[1]))/2-sp.Rational(181, 112),
             'actual generated kinetic energy is fed while the full fluid remains unforced')
        records.append(dict(nu=str(nu), g_second_difference='0', g_third_difference='133/8',
            memory_first_energy='181/56', memory_modes=[[len(p) for p in a] for a in memory],
            pressure_modes=[len(p) for p in pressures]))
    return dict(datum='u0=A(sin(2y),sin(3z),sin x)', exact_positive_viscosity_fixtures=records,
        all_viscosities='third jets are polynomials of degree<=3 in nu;four distinct exact positive values certify the constant;amplitude homogeneity supplies A^6',
        actual_local_result='g_NS(t)-g_V(t)=(133A^6/48)t^3+o(t^3)>0;g_NS(t)=(49A^4/4)t+O(t^2)>0',
        memory_evolution='(partial_t-nuDelta)A=P[(N(u).grad)V-(u-h).grad Qref-2nu sum_j((partial_j(u-h)).grad)partial_jV],Qref=P[(h.grad)V]',
        actual_kinetic_source='-<e,A>=(181A^6/112)t^3+o(t^3)>0;this is an internal relative-state account,not an external force in u',
        limitation='refutes scale-independent depletion of this forecast;positive finite bursts do not refute a full-data reserve or regularity')


def source_payment_and_consumer():
    E0, Z0, nu, M, Mstar, Bself, theta = sp.symbols('E0 Z0 nu M Mstar Bself theta', positive=True)
    I2 = sp.symbols('I2', nonnegative=True)
    known = 2*E0*(Mstar+I2)/nu
    Z_e_cap = 2*(Bself+known)
    Z_u_cap = 2*Z_e_cap+2*(Z0+M*E0/nu)
    zero(Z_u_cap-(4*(Bself+known)+2*(Z0+M*E0/nu)), 'the actual order-one consumer has one original bound')
    r = sp.symbols('r', nonnegative=True)
    zero(2*(1+r*r)-(1+r)**2-(r-1)**2,
         'the periodic formal order-one weight also retains the known kinetic term')
    return dict(
        actual_state='d=u-h,e=u-V,A=P[(d.grad)V],all from the same unforced prefix and original datum',
        reference_clock='M_V(t)=||grad V(t)||F,infty,L_V(t)=||grad^2V(t)||F,infty;known linear original-data bounds on prescribed [0,H]',
        kinetic_work='0<=int_0^S-<e,A>=||e(S)||2^2/2+nu int_0^S||grad e||2^2<=4E0',
        absolute_bank='B_A(t)=4E0 int_t^H M_V(s)ds>=0;B_A_prime<=-|<e,A>|;no clock or parent reset',
        source_norm='int||A||2^2<=4E0 int M_V^2;int||grad A||2^2<=4E0 Mstar^2/nu+8E0 int L_V^2',
        actual_relative_enstrophy='Z_e_prime/2+nu D_e=g(e)-int partial_j e_i partial_j V_k partial_k e_i+<Delta e,A>',
        paid_lower_terms='after half the viscous D_e is spent on A,known C0=(2E0/nu)(Mstar+int_0^H M_V^2);int Z_e<=2E0/nu',
        one_open_target='int_0^S g(e)<=theta*(nu/2)int_0^S D_e+Bself(u0,nu,H),0<=theta<1,on EVERY actual prefix on BOTH domains;OPEN',
        continuation_cap='Z_u<=4(Bself+C0)+2[Z0+M E0/nu] would feed the existing whole-space and periodic order-one consumers',
        periodic_weight_adapter='on the unit torus,velocityEnergy1(F)<=2E0+2Z_u/(2pi)^2 by Parseval and (1+|k|)^2<=2(1+|k|^2);keep the original zero-mean/admissibility hypotheses',
        forcing_filter='an external force adds P f to e dynamics and P[((P f).grad)V] to the memory evolution,plus the original kinetic force work;none is silently removed',
        circularity='the generated field still has its full nonlinear self-stretching;the paid kinetic/source norms are not regularity and torus doubling does not reduce the open problem')


def main():
    print(json.dumps(dict(joint_cancellation=joint_shell_cancellation(), complete_packets=complete_packets(),
        actual_scale_and_memory=actual_scale_and_memory(), source_payment=source_payment_and_consumer(),
        status='OPEN:unconditional arbitrary-data unforced R3/T3 regularity;complete first packet depletes,next packet is positive and paid separately;changed-scale actual NS return amplifies;critical generated self-stretching remains UNPROVED;no new Lean declarations'),
        indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
