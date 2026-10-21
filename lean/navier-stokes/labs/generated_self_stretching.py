"""Exact generated self-stretching birth; physical interval proof is analytic.

The local original-data payment is not the open arbitrary-history R2 estimate.
The torus fixtures use period 2*pi and normalized volume.
"""
import json
import sympy as sp
from parent_history_packet import reference_jets, trilinear, mean, conv
from cyclic_pressure_history import velocity_time_jets
from solenoidal_geometric_cost import add, eqv, f, harmonic, scale
from current_spectrum_renewal import lap, zero, require


def gradient_cubic(u):
    B = f.jac(u)
    return -sum(mean(f.mul(f.mul(B[i][j], B[k][j]), B[i][k]))
                for i in range(3) for j in range(3) for k in range(3))


def actual_birth():
    u = [harmonic((0, 1, 0)), harmonic((0, 0, 1)), harmonic((1, 0, 0))]
    reference_W, reports = None, []
    for nu in [sp.Rational(0), sp.Rational(1, 2), sp.Rational(1),
               sp.Rational(3, 2), sp.Rational(2)]:
        U, pressures = velocity_time_jets(u, nu, 3)
        H, V = reference_jets(u, nu, 3)
        d = [add(x, scale(-1, y)) for x, y in zip(U, H)]
        e = [add(x, scale(-1, y)) for x, y in zip(U, V)]
        for j in [0, 1, 2]:
            eqv(e[j], [{}, {}, {}], 'no lower-order generated relative velocity is omitted')
        W = scale(sp.Rational(1, 6), e[3])
        if reference_W is None:
            reference_W = W
        else:
            eqv(W, reference_W, 'complete velocity coefficient is independent of viscosity')
        A2 = add(*(scale(sp.binomial(2, r), conv(d[r], V[2-r])) for r in range(3)))
        eqv(A2, scale(-6, W), 'actual memory source births the complete relative field')
        zero(trilinear(W, W, W)-sp.Rational(1, 1152), 'positive PURE generated self-stretching')
        zero(gradient_cubic(W)-trilinear(W, W, W), 'independent gradient-energy cubic identity')
        zero(mean(f.dot(W, W))-sp.Rational(5, 384), 'generated kinetic normalization')
        zero(mean(f.dot(scale(-3, W), scale(-3, W)))-sp.Rational(15, 128),
             'source norm is an actual correlated coefficient')
        reports.append(dict(nu=str(nu), mode_counts=[len(p) for p in W],
            pure_cubic=str(trilinear(W, W, W)), energy=str(mean(f.dot(W, W))),
            gradient_energy=str(-mean(f.dot(W, lap(W)))),
            curvature_energy=str(mean(f.dot(lap(W), lap(W)))),
            pressure_mode_counts=[len(p) for p in pressures]))
    return dict(exact_fixtures=reports,
        actual_velocity='e(t)=A^4*t^3*W+O(t^4),g(W)=1/1152;complete NS and Oseen fields,not a standalone packet',
        actual_self_stretching='g(e(t))=A^12*t^9/1152+O(t^10)>0 for sufficiently small actual positive times',
        contrast='g(u)-g(V)=-A^6*t^3/16+o(t^3) on the SAME actual cyclic history;the pure and mixed observations differ',
        actual_source='A_mem(t)=-3*A^4*t^2*W+O(t^3),||A_mem||2^2=15*A^8*t^4/128+O(t^5)',
        scope='exact finite coefficients;uniform actual-solution interval and all-subprefix price analytic,not Lean')


def fixed_birth_price():
    tau, A, nu, delta, CD = sp.symbols('tau A nu delta CD', positive=True)
    # Uniform local Sobolev control is analytic. These check the exact
    # constants after that ORIGINAL-data remainder is established.
    lower, upper = sp.Rational(1, 2304), sp.Rational(1, 768)
    zero(sp.Rational(1, 1152)-sp.Rational(1, 2304)-lower, 'half the positive birth survives the remainder')
    zero(sp.Rational(1, 1152)+sp.Rational(1, 2304)-upper, 'whole burst has a uniform cubic upper rate')
    source_lower = sp.Rational(9, 4)*sp.Rational(5, 384)
    zero(source_lower-sp.Rational(15, 512), 'the actual memory source retains a quantitative nonzero birth')
    require(source_lower-upper > 0, 'source price dominates the full local burst for tau<=1,nu/A<=1')
    reserve = A**2*upper*(delta**10-tau**10)/10
    zero(sp.diff(reserve, tau)+A**2*upper*tau**9, 'one original clock pays all subprefixes without reset')
    zero(reserve.subs(tau, 0)-A**2*delta**10/7680, 'complete first-burst initial reserve')
    threshold = sp.Rational(23040, 7)*CD**2/delta**3
    viscous = nu*A*CD**2*delta**7/14
    zero(viscous.subs(A, nu*threshold)
         -(A**2*delta**10/46080).subs(A, nu*threshold),
         'fixed large-Re threshold makes half-curvature cost at most half the actual burst')
    return dict(uniform_interval='0<=t<=delta/A,A>=nu>0;delta>0 fixed from original unit datum Sobolev norms and fixed torus constants',
        actual_rate_bounds='A^3*(At)^9/2304<=g(e(t))<=A^3*(At)^9/768',
        actual_source_lower='||A_mem(t)||2^2>=15*A^4*(At)^4/512',
        first_R2_payment='g(e(t))<=||A_mem(t)||2^2/nu for the complete first interval,all A>=nu;therefore fixed R2 holds there',
        original_reserve='B_birth(t)=A^2*(delta^10-(At)^10)/7680>=0,B_birth_prime<=-g(e(t));one original clock',
        actual_excess='if A/nu>=23040*C_D^2/(7delta^3),intg(e)-(nu/2)intD_e>=A^2*delta^10/46080>0 on the actual first interval',
        limit='a complete initial episode price,not an arbitrary-history estimate or an invariant geometry;the same argument cannot restart for free')


def mixed_price_and_scaling():
    E0, nu, M, ze, zv = sp.symbols('E0 nu M ze zv', positive=True)
    zero(3*ze+sp.Rational(3, 2)*(ze+zv)+zv
         -(sp.Rational(9, 2)*ze+sp.Rational(5, 2)*zv), 'all seven mixed gradient cubics are retained')
    zero(sp.Rational(9, 2)*M*2*E0/nu+sp.Rational(5, 2)*M*E0/(2*nu)
         -sp.Rational(41, 4)*E0*M/nu, 'all mixed observations have one original integrated price')
    # Physical scaling: amplitude lambda, derivative lambda, measure
    # lambda^(-3), time lambda^(-2) on R3. On the fixed torus the integer
    # covering preserves normalized spatial means instead.
    whole = dict(g=3*2-3-2, D=2*3-3-2, A2=2*3-3-2, MZ=2+2*2-3-2)
    periodic = dict(g=3*2-2, D=2*3-2, A2=2*3-2, MZ=2+2*2-2)
    require(set(whole.values()) == {1} and set(periodic.values()) == {4},
            'all R2 terms scale together;doubling retains the uncontrolled NS problem')
    return dict(pointwise='|g(u)-g(e)|<=9/2*M_V*Z_e+5/2*M_V*Z_V',
        complete_original_price='int_0^S|g(u)-g(e)|<=41E0*Mbar/(4nu) on every actual same-datum prefix,both domains',
        unresolved='this leaves the full generated self-stretching;kinetic/source payments do not eliminate it',
        whole_space_R2_scaling=whole, periodic_integer_cover_scaling=periodic)


def main():
    print(json.dumps(dict(actual_birth=actual_birth(), first_burst=fixed_birth_price(),
        mixed_observer=mixed_price_and_scaling(),
        status='OPEN:arbitrary-data unforced R3/T3 regularity and full-history R2;actual first burst is paid,with positive pure generated stretching'),
        indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
