"""Complete forecast credit after an actual oscillatory-parent release.

Finite source coefficients and full NS initial derivatives are exact.
The initial layer, positive-time smoothing and reached interval reuse
the analytic release argument; they are not newly Lean-certified here.
Positive local expenditure does not refute an integrated original allowance.
This cold-descendant test retains the original energy credit. Its general
pointwise price is refuted by the later horizon construction; an integrated
original-data allowance remains open.
"""
import json
from fractions import Fraction as Q
import sympy as s
import pressure_history_source as f
from caloric_tangent_projection import normalize
from current_spectrum_renewal import nonlinear
from oscillatory_parent_release import horizontal_seed
from cyclic_pressure_history import velocity_time_jets
from joint_direction_pressure_defect import harmonic
from pressure_forecast_payment import require, zero
from coercive_vorticity_forecast import add, scaled, mixed, grad_square, mean


def coefficients(V):
    w = normalize(nonlinear(V))
    B, omega = f.jac(w), f.curl(w)
    sigma, M = f.matvec(B, omega), mixed(B, omega)
    P = f.hess(f.tensor_pressure(f.tensor(w, w)))
    require(any(w[2]), 'the complete descendant has vertical motion')
    zero(mean(f.dot(omega, M)), 'same-field unweighted cancellation')
    cross = sum(mean(f.dot([f.diff(a, j) for a in omega],
                          [f.diff(a, j) for a in sigma])) for j in range(3))
    return w, dict(Z=mean(f.dot(omega, omega)),
        g=mean(f.dot(omega, sigma)), Q=mean(f.dot(sigma, sigma)),
        Pal=grad_square(omega), C=cross, Gsigma=grad_square(sigma),
        T=mean(f.dot(sigma, M)),
        Pww=mean(f.dot(omega, f.matvec(P, omega))),
        Psw=mean(f.dot(sigma, f.matvec(P, omega))))


def child_replay(w, c):
    a, tau = s.Integer(64), s.Integer(1)
    U = scaled(int(a), w)
    jets, p = velocity_time_jets(U, Q(1), 1)
    B, omega = f.jac(U), f.curl(U)
    wt = f.curl(jets[1])
    sigma = f.matvec(B, omega)
    st = add(f.matvec(f.jac(jets[1]), omega), f.matvec(B, wt))
    psi, chi = add(omega, scaled(tau, sigma)), scaled(tau, sigma)
    psit = add(wt, scaled(-1, sigma), scaled(tau, st))
    chit = add(scaled(-1, sigma), scaled(tau, st))
    R = mean(f.add(f.dot(psi, psi), f.dot(chi, chi)))
    rate = 2*mean(f.add(f.dot(psi, psit), f.dot(chi, chit)))
    D = grad_square(psi)+grad_square(chi)
    QQ = mean(f.dot(sigma, sigma))
    Y = add(psi, chi)
    pressure = -2*tau*mean(f.dot(Y, f.matvec(f.hess(p[0]), omega)))
    viscous = -4*tau*mean(f.dot(Y, mixed(B, omega)))
    zero(R-a*a*c['Z']-2*tau*a**3*c['g']-2*tau*tau*a**4*c['Q'],
         'the entire descendant stock agrees with the homogeneous coefficients')
    zero(D-a*a*c['Pal']-2*tau*a**3*c['C']-2*tau*tau*a**4*c['Gsigma'],
         'both changing gradient observations are retained')
    zero(pressure+2*tau*a**4*c['Pww']+4*tau*tau*a**5*c['Psw'],
         'both physical pressure observations are retained')
    zero(viscous+8*tau*tau*a**4*c['T'], 'the complete remaining mixed work')
    zero(rate+2*D+2*tau*QQ-pressure-viscous, 'independent full NS time derivative')
    bill = pressure+viscous-D-tau*QQ
    zp = 2*mean(f.dot(omega, wt))
    ep = 2*mean(f.dot(U, jets[1]))
    require(rate > 10**14 and bill > 10**14,
            'strict original-horizon-one intrinsic forecast and billed growth')
    require(zp == s.Rational(2713903104, 119) > 2*10**7 and ep == -3629056,
            'the same actual child has growing enstrophy and decreasing kinetic energy')
    require(pressure > 0 and viscous < 0,
            'generated pressure drives this burst while the mixed term opposes it')
    return {k: str(v) for k, v in dict(amplitude=a, tau=tau, R=R, D_R=D,
        Q=QQ, Rprime=rate, intrinsic_bill=bill, Zprime=zp, Eprime=ep,
        pressure_source=pressure, mixed_source=viscous).items()}


def original_carriers(V):
    rows = []
    for N in (4, 8, 16):
        carrier = f.scale(16*N, harmonic((0, 0, N), 'cos'))
        U = [f.mul(carrier, a) for a in V]
        f.equal(f.trace(f.jac(U)), {}, 'each original physical carrier is solenoidal')
        E0, Z0 = mean(f.dot(U, U)), grad_square(U)
        zero(E0-4672*N*N, 'the full original energy is retained')
        zero(Z0-4672*N**4-24448*N*N, 'every carrier and envelope derivative is retained')
        rows.append({'N': N, 'E0': str(E0), 'Z0': str(Z0)})
    return rows


def energy_credit():
    nu, beta, weight, R, source, D, tau, QQ, ah, kappa, Z = s.symbols(
        'nu beta weight R source D tau Q ah kappa Z', positive=True)
    raw = source-2*nu*D-2*tau*QQ-ah*R
    # Eprime=-2nu Z, so differentiating exp(kappa E/(2nu)) contributes -kappa Z.
    paid_rate = weight*beta*(raw-kappa*Z*R)
    price = source-nu*D-tau*QQ-ah*R-kappa*Z*R
    zero(paid_rate-weight*beta*(price-nu*D-tau*QQ),
         'the original energy account pays exactly the proposed price')
    N, Zv, Rv, L = s.symbols('N Z_v R_v L', positive=True)
    kN = 2**36*(4672*N**4+24448*N*N)
    zero(s.limit((L-kN*Zv*Rv)/N**4, N, s.oo)+2**36*4672*Zv*Rv,
         'the actual released state keeps the original quartic carrier credit')
    return {'kappa0': '2^36 Z0/nu^3, fixed from original data',
        'candidate_price': 'R_full<=nu D_R+tau Q+(a_h+kappa0 Z)R on EVERY original prefix/time',
        'reserve': 'W=exp(kappa0 E(t)/(2nu)) beta(t) R(t)>=0',
        'if_price_proved': 'Wprime<=-exp(kappa0 E/(2nu)) beta(nu D_R+tau Q)',
        'conditional_enstrophy_cap': 'Z<=2exp(A_H+kappa0 E0/(2nu))R0',
        'released_price_limit': 'N^-4 price -> -2^36*4672 Z(v)R(v)<0 for nu1,epsilon16',
        'scope': 'conditional accounting and exact limit; general pointwise price refuted by forecast_horizon_obstruction.py; integrated allowance OPEN'}


def main():
    V = normalize(horizontal_seed())
    w, c = coefficients(V)
    require(c['Psw'] < 0 and c['T'] > 0, 'the complete coupled descendant retains opposing sources')
    print(json.dumps({'descendant_coefficients': {k: str(v) for k, v in c.items()},
        'full_NS_child_replay': child_replay(w, c), 'original_carriers': original_carriers(V),
        'energy_credit': energy_credit(),
        'actual_transfer': 'reuse release262--268 with nu1,epsilon16,H1: u_N(t_N+s)->v(s),v0=64N(V); original heat decays at each fixed positive s',
        'derivative_transfer': 'only after fixed positive s, not at t_N',
        'pointwise_heat_only_price_refuted': True,
        'integrated_S_full_cap_refuted': False, 'finite_original_B_gen_refuted': False,
        'no_uniform_beta_lower_bound_across_N_claimed': True,
        'no_particular_release_N_certified': True, 'new_Lean_proof': False,
        'all_data_history_payment': 'OPEN', 'new_critical_power_gain': 0},
        indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
