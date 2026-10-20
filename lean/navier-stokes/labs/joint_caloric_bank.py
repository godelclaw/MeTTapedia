#!/usr/bin/env python3
"""Joint coarse-caloric work, a kinetic bank and the unpaid fine-scale cost.

Checks exact projection and spectral algebra, inherited full NS/pressure
jets, rational active-scale enclosures and actual shear coefficients.
The all-prefix functional payment and local PDE conclusions are analytic
in README.md, not certified by this checker or newly in Lean.
"""
import json
from fractions import Fraction as Q

import sympy as s

from caloric_tangent_projection import active_parent_counter, normalize, projection_value
from current_spectrum_renewal import moment, require, zero
from solenoidal_geometric_cost import f, harmonic


def heat_loss_identity():
    M, Z, L, D, nu, zeta, Da = s.symbols('M Z L D nu zeta Da', positive=True)
    C, C2 = s.symbols('C C2', real=True)
    phi, gamma, _ = projection_value(M, Z, zeta, C, nu)
    ridge = nu**2*Z**2/M
    ridge_rate = -4*nu**2*Z*D/M+2*nu**2*Z**2*L/M**2
    zero(ridge_rate+2*nu**2*(Z/M)*(2*D-(Z/M)*L),
         'the complete ridge heat derivative has its spectral-covariance sign')
    heat_rate = sum(s.diff(phi, v)*dv for v, dv in zip(
        (M, Z, zeta, C), (-2*L, -2*D, -2*Da, -2*C2)))
    residual = L-2*gamma*C2+gamma**2*Da
    zero(heat_rate+17*L-16*residual+8*gamma**2*ridge_rate,
         'the signed common-heat loss is bounded by seventeen times physical L')
    x, y = s.symbols('x y', nonnegative=True)
    zero(x**4*y+y**4*x-x**3*y**2-y**3*x**2-x*y*(x+y)*(x-y)**2,
         'D M-L Z is the integral of a nonnegative spectral pair kernel')
    delta, r = s.symbols('delta r', positive=True)
    multiplier = r*s.exp(-2*delta*r*r)
    zero(s.diff(multiplier, r)*s.exp(2*delta*r*r)-(1-4*delta*r*r),
         'the heat multiplier has one global maximum')
    c = 1/(2*s.sqrt(s.E*delta))
    zero(multiplier.subs(r, 1/(2*s.sqrt(delta)))-c,
         'the same exact smoothing constant pays M from E and L from Z')
    return {
        'spectral_covariance': 'D M-L Z=1/2 integral integral rho sigma(rho+sigma)(rho-sigma)^2 dmu(rho)dmu(sigma)>=0',
        'ridge_sign': 'partial_tau r=-2nu^2 beta(2D-beta L)<=0, beta=Z/M',
        'signed_square': 'partial_tau Phi+17L=16||Lambda^1.5v-gamma Lambda^.5b||2^2-8gamma^2 partial_tau r>=0',
        'smoothing': 'c_delta=1/(2sqrt(e delta)); M_tau<=c_delta E and L_tau<=c_delta Z_full at every tau>=delta',
        'scope': 'spectral and scalar coefficients exact; Hilbert-space inequalities and heat calculus analytic',
    }


def original_joint_bank():
    nu, c, Z, L, q, Adot, kappa, B = s.symbols('nu c Z L q Adot kappa B', real=True)
    E, A = s.symbols('E A', real=True)
    Cdelta = 17*c/2
    bank = Cdelta*E-A
    bank_rate = Cdelta*(-2*nu*Z)-Adot
    slack_branch = Adot-q+17*nu*L
    slack_heat = c*Z-L
    zero(bank_rate+q+slack_branch+17*nu*slack_heat,
         'one nonnegative original-energy bank pays every active joint coarse bill')
    w = s.exp(kappa*E/(2*nu))
    weighted_rate = w*bank_rate+s.diff(w, E)*(-2*nu*Z)*bank
    zero(weighted_rate+w*q+w*(slack_branch+17*nu*slack_heat+kappa*Z*bank),
         'the same carried energy discount only adds favorable nonnegative-bank credit')
    return {
        'observer': 'A_delta=sup_tau>=delta Phi_tau, Active_delta=all its maximizing lags',
        'actual_bill': 'q_delta=max_Active_delta[A P+Bz S+16gammaK-8gamma^2T], with FULL H_tau P+ N(u),H_tau P+ DN(u)[a]',
        'fixed_original_parameters': 'nu>0,k0>0,delta>0 chosen before the future; no perturbative reference or optimizer-variation budget',
        'original_bank': 'B_delta=C_delta E-A_delta>=0, C_delta=17/(4sqrt(e delta)); B_delta0<=C_delta E0',
        'complete_payment': 'B_delta_prime+q_delta=-a_delta-17nu b_delta<=0; integral_0^S q_delta<=B_delta0-B_delta(S)<=B_delta0, EVERY actual unforced prefix, BOTH domains',
        'nonnegative_slacks': 'a_delta=A_delta_prime-q_delta+17nu L_delta>=0, b_delta=c_delta Z_full-L_delta>=0',
        'weighted_payment': '(weight B_delta)prime+weight q_delta=-weight(a_delta+17nu b_delta+kappa0 Z_full B_delta)<=0',
        'histories': 'arbitrary tied active selections need no AC/TV assumption; shared full u,a,delta,k0,original kappa and prior signed expenditure must cross every actual join',
        'not_paid': 'positive variation, selector rectification that discards off-episode credit, unfiltered P_hi or arbitrary fine scales',
        'trust': 'arbitrary-prefix payment analytic and self-reviewed; no new Lean PDE declaration',
    }


def actual_positive_joint_bill():
    inherited = active_parent_counter()
    x = s.symbols('x', positive=True)
    M = 3*x/2+x**256/512
    Z = 3*x/2+x**256/32
    lower_zeta = 3*x/2+x**256/2+3*s.Rational(1414, 1000)*x*x/8
    near = s.Rational(999, 1000)
    M1, Z1 = M.subs(x, 1), Z.subs(x, 1)
    zmin = lower_zeta.subs(x, near)
    near_upper = M1/2+8*M1*Z1*Z1/(M1*zmin+Z1*Z1)
    require(near_upper < s.Rational(57, 10),
            'the whole near-zero-heat interval is excluded from the maximizing set')
    E0, Z0 = s.Rational(3, 2)+s.Rational(1, 8192), s.Rational(49, 32)
    delta = s.log(s.Rational(1000, 999))/2
    Cdelta = 17/(4*s.sqrt(s.E*delta))
    require(delta > 0 and Cdelta > 0,
            'the prescribed positive heat cutoff and bank constant are finite original data')
    u = normalize([f.add(harmonic((0, 1, 0)), f.scale(Q(1, 64), harmonic((0, 16, 0)))),
                   harmonic((0, 0, 1)), harmonic((1, 0, 0))])
    zero(moment(u, 0)-E0, 'the bank uses the full actual original kinetic energy')
    zero(moment(u, 2)-Z0, 'the actual complete kinetic dissipation supplies the bank spending')
    return {
        'full_pressure_modes': inherited['full_pressure_modes'],
        'full_frequency_rank': inherited['full_frequency_rank'],
        'datum': 'u0=(sin y+sin16y/64,sin z,sin x),nu=k0=1',
        'prescribed_delta': 'log(1000/999)/2, from original data only',
        'new_near_zero_upper': str(near_upper),
        'inherited_active_certificate': inherited['certificate_numbers'],
        'every_active_lag': '19/20<x=exp(-2tau)<999/1000; all global maximizers strictly exceed delta and remain interior for the coarse observer',
        'physical_positive_bill': 'q_delta>1/200 at t0 and a short reached interval; full pressure and actual DN retained',
        'bank_payment_at_t0': 'B_delta_prime+q_delta=-2C_delta Z0<0, since heat_Phi=0 at EVERY active lag',
        'initial_energy': str(E0), 'initial_Z': str(Z0),
        'scope': 'active-set numbers and full time jets exact; actual local interval and all-prefix bank theorem analytic; no complete fine-scale payment claimed',
    }


def actual_heat_baseline():
    x = s.symbols('x', positive=True)
    M = x/2+x**256/512
    Z = x/2+x**256/32
    L = x/2+x**256/2
    phi = M/2+8*M*Z*Z/(M*L+Z*Z)
    far, near = s.Rational(19, 20), s.Rational(999, 1000)
    require(far**255 < s.Rational(1, 100000), 'the entire far heat interval is bounded')
    mbar = s.Rational(1, 2)+s.Rational(1, 512*100000)
    zbar = s.Rational(1, 2)+s.Rational(1, 32*100000)
    far_upper = far*(mbar/2+8*mbar*zbar*zbar/(mbar/2+zbar*zbar))
    M1, Z1 = M.subs(x, 1), Z.subs(x, 1)
    near_upper = M1/2+8*M1*Z1*Z1/(M1*L.subs(x, near)+Z1*Z1)
    point_lower = phi.subs(x, s.Rational(49, 50))
    require(far_upper < s.Rational(109, 50) and near_upper < s.Rational(109, 50)
            and point_lower > s.Rational(219, 100),
            'every global heat maximum lies between the prescribed coarse and far lags')
    return {
        'actual_NS': 'u=(A exp(-nu t)sin y+(A/64)exp(-256nu t)sin16y,0,0),p=N=DN[a]=0, all finite A,nu>0',
        'certificate': {'far_upper': str(far_upper), 'near_upper': str(near_upper),
                        'point_lower_exceeds219over100': True},
        'original_delta': 'log(1000/999)/2; largest maximizing lag tau_star lies in(delta,log(20/19)/2)',
        'whole_interval': 'V(t)=sup_tau>=0 Phi_tau(t) stays equal V0 for0<=t<=tau_star/nu; A_delta0=V0 but A_delta(tau_star/nu)<V0',
        'actual_fine_growth': 'V-A_delta starts0 and becomes positive under PURE viscosity with q_delta=0; the carried coarse baseline supplies the exact compensation',
        'failed_shortcut': 'fine-excess growth alone is dangerous nonlinear renewal, or removing a coarse observer loses no signed seam credit',
        'scope': 'global-max rational bounds exact; actual entire heat trajectory, largest-max argument and strict tail gap analytic; this is a known regular calibration, not the global gate',
    }


def sharp_energy_only_endpoint():
    k, E, nu, tau = s.symbols('k E nu tau', positive=True)
    decay = s.exp(-2*tau*k*k)
    phi, _, _ = projection_value(k*E*decay, k*k*E*decay,
                                 nu**2*k**3*E*decay, -nu*k*k*E*decay, nu)
    zero(phi-s.Rational(9, 2)*k*E*decay,
         'the actual single-shell shear retains its compulsory kinetic decay in the projection')
    value = phi.subs(tau, 1/(4*k*k))
    universal = 17*E/(4*s.sqrt(s.E/(4*k*k)))
    zero(value/universal-s.Rational(9, 17),
         'the delta^-1/2 order of the coarse-energy coefficient is sharp even on actual unforced heat flows')
    return {
        'actual_periodic_fixture': 'k0=1,u0=sqrt2 sin(k y)e1,E0=1,N=p=0; actual evolution exp(-nu k^2t)u0 for every integerk>=1 and nu>0',
        'delta_k': '1/(4k^2)',
        'observer_value': 'A_delta_k=9k/(2sqrt(e)), exactly9/17 of C_delta_k E0; diverges at fixed initial energy',
        'whole_space_test': 'k0=1,unit-energy solenoidal Schwartz u with Fourier support1<=|xi|<=2; u_lambda=lambda^(3/2)u(lambda x),lambda>=1 has M_(delta/lambda^2)=lambda M_delta; actual local NS exists and A>=M_delta/2 forces the same divergent initial-stock order',
        'refuted_claim': 'C_delta E-A_delta stays nonnegative for all actual data with C_delta uniformly bounded as delta tends0; this is an initial-stock obstruction, not a divergent-q history',
        'not_refuted': 'a full-initial-datum allowance, a signed fine-scale correction, Ben stochastic geometry or unforced regularity',
        'fixed_period_filter': 'u=2v(2x,4t) still retains FULL NS/DN, as in the preceding checked packet; coarse payment is not a strict reduction',
    }


def fine_consumer():
    E, Mhi, V, A, k0, Cdelta = s.symbols('E Mhi V A k0 Cdelta', real=True)
    old = Mhi/2+V+k0*E
    bank = Cdelta*E-A
    combined = Mhi/2+(V-A)+(k0+Cdelta)*E
    zero(old+bank-combined, 'the same coarse baseline is carried in every fine history')
    F, q, a, b, nu, kappa, Z, L = s.symbols('F q a b nu kappa Z L', real=True)
    exact_fine = F-q-a-17*nu*b-kappa*Z*bank
    old_rate = F-nu*L+kappa*Z*old
    bank_rate = -q-a-17*nu*b
    combined_weighted_rate = old_rate+bank_rate-kappa*Z*combined+nu*L
    zero(combined_weighted_rate-exact_fine,
         'all favorable shared-bank dissipation remains in the exact fine invoice')
    return {
        'combined_stock': 'J_plus=J_total+B_delta=M_hi/2+(V-A_delta)+(k0+C_delta)E>=J_total>=M_full; initial<=9M0+(k0+C_delta)E0',
        'exact_remaining_bill': 'F_fine=F_cal-q_delta-a_delta-17nu b_delta-kappa0 Z_full B_delta, with the SAME original energy weight and critical viscous cost',
        'equivalence': 'weighted J_plus-weighted J_total=weight B_delta lies in[0,W0 C_delta E0]; their exact signed integrated prices differ by this bounded endpoint corrector',
        'unpaid': 'one finite ORIGINAL-DATA allowance for integral weight F_fine on EVERY same-datum prefix,BOTH domains, remains OPEN; no formula or finiteness proof accepted',
        'consumer': 'such a payment bounds M_full+nu integral L_full and feeds the SAME analytic495 and certified H1 continuation consumers; no new continuation theorem needed',
        'warning': 'charging only coarse-active episodes or dropping the carried off-episode baseline changes this identity and is not the proved price',
    }


def force_screen():
    M, Z, zeta, nu = s.symbols('M Z zeta nu', positive=True)
    C = s.symbols('C', real=True)
    phi, gamma, _ = projection_value(M, Z, zeta, C, nu)
    p, ss, k, tt = s.symbols('p ss k tt', real=True)
    fp, fs, fk, ft = s.symbols('fp fs fk ft', real=True)
    weights = [s.diff(phi, v) for v in (M, Z, C, zeta)]
    total = sum(w*(v+f) for w, v, f in zip(weights, (p, ss, k, tt), (fp, fs, fk, ft)))
    physical = sum(w*v for w, v in zip(weights, (p, ss, k, tt)))
    forcing = sum(w*f for w, f in zip(weights, (fp, fs, fk, ft)))
    zero(total-physical-forcing, 'actual forcing and its time derivative retain their full joint observer work')
    vg, bg = s.symbols('vg bg', real=True)
    zero(forcing.subs({fp: 0, fs: 0, fk: vg, ft: 2*bg})
         -16*gamma*(vg-gamma*bg),
         'zero instantaneous force still leaves the exact force-derivative observer pairing')
    return {
        'forced_rates': 'fP=2<Lambda v,H_tau P+f>,fS=2<Lambda^2v,H_tau P+f>,fK=<H_tau P+f,b>+<v,H_tau P+f_t>,fT=2<Lambda^-1b,H_tau P+f_t>',
        'extra_observer_work': 'F_Phi=A fP+Bz fS+16gamma fK-8gamma^2 fT',
        'kinetic_work_is_different': 'f(t0)=0 gives zero direct kinetic work but f_t(t0) still supplies16gamma<v-gamma Lambda^-1b,H_tau P+f_t>',
        'scope': 'this is the exact forced defect, not a transferred unforced theorem or a claim about any particular forced construction; actual unforced requires both initial lift residual and applied force derivative absent',
    }


def main():
    print(json.dumps({
        'heat_loss': heat_loss_identity(), 'joint_original_bank': original_joint_bank(),
        'actual_positive_bill': actual_positive_joint_bill(),
        'actual_heat_baseline': actual_heat_baseline(),
        'energy_only_endpoint': sharp_energy_only_endpoint(),
        'fine_consumer': fine_consumer(),
        'forcing_defect': force_screen(),
        'status': 'joint coarse nonlinear payment analytic; exact coefficients passed; full arbitrary-data fine/critical history price OPEN',
    }, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
