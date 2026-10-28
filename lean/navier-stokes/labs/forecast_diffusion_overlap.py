"""Exact mixed-diffusion work in the physical vorticity forecast.

The unweighted curl/strain cancellation is reused from Miller and the
existing formal library. Its application here, uniform profile argument
and actual local PDE intervals are analytic, not new Lean certification.
Full finite NS tangents retain canonical pressure and generated velocity.
The arbitrary-data, original-data history allowance remains open.
"""
import json
from fractions import Fraction as Q
import sympy as s
import pressure_history_source as f
import pressure_memory_diffusion as pm
from cyclic_pressure_history import velocity_time_jets
from joint_direction_pressure_defect import harmonic
from pressure_forecast_payment import zero, require
from coercive_vorticity_forecast import add, scaled, mixed, grad_square, mean


ONE = {f.ORIGIN: f.QQ_I.one}


def power(a, n):
    result = ONE
    for _ in range(n):
        result = f.mul(result, a)
    return result


def parents(m, amplitude=1):
    c = harmonic((0, 0, 1), 'cos')
    F = power(f.add(ONE, c), m)
    G = power(f.add(ONE, f.scale(-1, c)), m)
    return scaled(amplitude, [f.mul(F, harmonic((0, 1, 0))),
                              f.mul(G, harmonic((1, 0, 0))), {}])


def miller_corollary(U):
    B = f.jac(U)
    w = f.curl(U)
    S = [[f.scale(Q(1, 2), f.add(B[i][j], B[j][i]))
          for j in range(3)] for i in range(3)]
    MB, MS = mixed(B, w), mixed(S, w)
    for a, b in zip(MB, MS):
        f.equal(a, b, 'the skew-gradient part cancels pointwise')
    lapS = [[f.lap(a) for a in row] for row in S]
    pairing = mean(f.dot(w, f.matvec(lapS, w)))
    zero(2*mean(f.dot(w, MB))+pairing,
         'the complete mixed pairing agrees with integration by parts')
    zero(pairing, 'the same actual field satisfies unweighted Miller cancellation')
    return {'omega_M': '0', 'laplacian_strain_pairing': '0',
            'scope': 'finite fixture of the existing all-field theorem; corollary uses whole-domain integration'}


def profile_formulas():
    m, c, n = s.symbols('m c n', real=True)
    P = (-3*(1-c)**3*(1+c)-3*(m-1)*c*(1-c)**3
         +(m-1)*(m-2)*(1-c)**4+m*c*(1-c)**2*(1+c)
         +m*(m-1)*(1-c)**2*(1+c)**2)
    even = s.expand((P+P.subs(c, -c))/2)
    N = 16*m**4-32*m**3-5*m*m+10*m+3
    average = (even.coeff(c, 0)+even.coeff(c, 2)/(4*m-2)
               +3*even.coeff(c, 4)/((4*m-2)*4*m))
    zero(s.cancel(average-N/(4*m*(2*m-1))), 'exact sine-moment reduction of the heat rate')
    zero(N.subs(m, n+2)-(16*n**4+96*n**3+187*n*n+118*n+3),
         'the heat rate is strictly positive for every integer m>=2')
    qratio = m*(4*m+1)*(4*m-3)/(8*(4*m-2))
    rate_ratio = 4*N/((4*m-3)*(4*m+1))
    zero(s.cancel(m*m*average/qratio-rate_ratio), 'the complete relative heat rate')
    grad_ratio = 2+4*m*(4*m*m-m-1)/((4*m-3)*(4*m+1))
    bad_ratio = s.factor((rate_ratio+2*grad_ratio)/(4*grad_ratio))
    require(s.limit(bad_ratio/m, m, s.oo) == 1,
            'the adverse mixed pairing cannot be absorbed by a universal gradient fraction')
    return {'I_n': 'binomial(2n,n)/4^n = mean sin(z)^(2n)',
            'Q_m': 'm(4m+1) I_(2m-1)/8',
            'heat_rate_over_Q': str(s.factor(rate_ratio)),
            'gradient_over_Q': str(s.factor(grad_ratio)),
            'negative_mixed_over_gradient': str(bad_ratio),
            'negative_mixed_over_m_gradient_limit': '1',
            'normalization': 'multiplication by 2^(-m) gives velocity supremum<=1 and energy<=1/2; both quartic ratios are unchanged',
            'scope': 'uniform smooth-profile integrals and normalization proof analytic; displayed polynomial identities exact'}


def field_record(m, amplitude=1, H=1):
    U = parents(m, amplitude)
    require(not pm.divergence(U), 'the actual datum is solenoidal')
    all_modes = set().union(*U)
    require(s.Matrix(sorted(all_modes)).rank() == 3,
            'the datum depends on three independent spatial directions')
    require(all((k[0]+k[1]) % 2 for k in all_modes),
            'one common half-period translation reverses the whole velocity')
    jets, p = velocity_time_jets(U, Q(1), 1)
    B, w = f.jac(U), f.curl(U)
    wt = f.curl(jets[1])
    sigma, M = f.matvec(B, w), mixed(B, w)
    st = add(f.matvec(f.jac(jets[1]), w), f.matvec(B, wt))
    lapU = [f.lap(a) for a in U]
    sheat = add(f.matvec(f.jac(lapU), w), f.matvec(B, f.curl(lapU)))
    QQ, Gsig = mean(f.dot(sigma, sigma)), grad_square(sigma)
    T = mean(f.dot(sigma, M))
    heat_rate = 2*mean(f.dot(sigma, sheat))
    actual_rate = 2*mean(f.dot(sigma, st))
    P = f.hess(p[0])
    Pww = mean(f.dot(w, f.matvec(P, w)))
    Psw = mean(f.dot(sigma, f.matvec(P, w)))
    zero(mean(f.dot(w, M)), 'the full unweighted mixed pairing vanishes')
    zero(Psw, 'the full first pressure return has odd common translation parity')
    zero(mean(f.dot(w, sigma)), 'initial integrated cubic stretching is zero')
    zero(actual_rate-heat_rate, 'all pressure and transport terms retained in the actual NS derivative')
    zero(heat_rate+2*Gsig+4*T, 'the complete heat-product balance')
    I = s.binomial(4*m-2, 2*m-1)/4**(2*m-1)
    q_formula = s.Rational(m*(4*m+1), 8)*I*amplitude**4
    N = 16*m**4-32*m**3-5*m*m+10*m+3
    rate_ratio = s.Rational(4*N, (4*m-3)*(4*m+1))
    grad_ratio = 2+s.Rational(4*m*(4*m*m-m-1), (4*m-3)*(4*m+1))
    zero(QQ-q_formula, 'full Fourier field agrees with the uniform profile integral')
    zero(heat_rate-rate_ratio*QQ, 'all derivative outputs agree with the relative heat rate')
    zero(Gsig-grad_ratio*QQ, 'all gradient outputs agree with the uniform profile law')
    require(0 < Pww <= QQ, 'the actual scalar pressure work is depleting and bounded')
    require(p[0] and jets[1][2], 'canonical pressure and newly generated vertical motion are nonzero')
    psi, chi = add(w, scaled(H, sigma)), scaled(H, sigma)
    Y = add(psi, chi)
    psit = add(wt, scaled(-1, sigma), scaled(H, st))
    chit = add(scaled(-1, sigma), scaled(H, st))
    R = mean(f.add(f.dot(psi, psi), f.dot(chi, chi)))
    D = grad_square(psi)+grad_square(chi)
    rate = 2*mean(f.add(f.dot(psi, psit), f.dot(chi, chit)))
    pressure = -2*H*mean(f.dot(Y, f.matvec(P, w)))
    viscous = -4*H*mean(f.dot(Y, M))
    zero(viscous+8*H*H*T, 'only the sigma mixed pairing remains after Miller cancellation')
    zero(rate+2*D+2*H*QQ-pressure-viscous, 'the entire actual forecast source matches its time derivative')
    return {k: str(v) for k, v in dict(m=m, amplitude=amplitude, H=H,
        E=mean(f.dot(U, U)), Z=mean(f.dot(w, w)), Pal=grad_square(w),
        Q=QQ, Gsigma=Gsig, sigmaM=T, Qprime=actual_rate,
        pressure_omega=Pww, pressure_sigma=Psw, R=R, D_R=D, Rprime=rate,
        pressure_source=pressure, mixed_source=viscous,
        Eprime=2*mean(f.dot(U, jets[1])), Zprime=2*mean(f.dot(w, wt))).items()}


def main():
    family = [field_record(m) for m in range(1, 5)]
    first = family[1]
    require(first['Qprime'] == '3/16' and first['sigmaM'] == '-25/16'
            and first['Gsigma'] == '97/32', 'the smallest informative profile has a strict diffusion counterexample')
    actual = field_record(3, 3, 1)
    require(actual['Rprime'] == '12799809/9728'
            and actual['R'] == '440937/1024', 'a fixed viscosity-one horizon-one raw reserve grows on an actual local history')
    require(s.Rational(actual['Eprime']) < 0 and s.Rational(actual['Zprime']) < 0,
            'physical energy and enstrophy initially decrease in that same history')
    print(json.dumps({'profile_law': profile_formulas(), 'finite_family': family,
        'generic_cancellation': miller_corollary(f.fixture()),
        'horizon_one_actual_counterexample': actual,
        'actual_scope': 'full exact NS initial derivatives plus local smooth continuity; no finite-mode evolution or external force',
        'earned_heat_credit': 'R_gen(0)=0, so full credited S_prime(0)=-nu D_R/2-H Q-slack_h<=0 despite the raw R increase',
        'raw_R0_cap_refuted': True, 'universal_mixed_gradient_absorption_refuted': True,
        'raw_R0_cap_scope': 'general smooth solenoidal periodic data; the earlier pure cyclic-family cap is not refuted here',
        'full_original_allowance_refuted': False, 'all_data_history_payment': 'OPEN',
        'new_Lean_proof': False, 'new_critical_power_gain': 0}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
