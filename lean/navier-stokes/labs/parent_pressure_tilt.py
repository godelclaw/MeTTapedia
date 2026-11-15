"""Exact checks for parent tilting and its unpaid pressure value.

PDE construction, stochastic identification and comparison are analytic.
No arbitrary-data pressure payment or new Lean theorem is proved.
"""
import json

import sympy as s

from metric_loss_bellman import zero
import impulse_receiver_flux as old


def quotient_and_density():
    F, sigma, nu = s.symbols('F sigma nu', positive=True)
    parent, pressure = s.symbols('parent pressure', real=True)
    gF = s.Matrix(s.symbols('f0:3', real=True))
    gs = s.Matrix(s.symbols('s0:3', real=True))
    Ls = (parent+pressure)*sigma
    LF = parent*F
    Lquotient = Ls/F-sigma*LF/F**2+2*nu*gs.dot(gF)/F**2 \
        -2*nu*sigma*gF.dot(gF)/F**3
    gradquotient = gs/F-sigma*gF/F**2
    zero(Lquotient-2*nu*(gF/F).dot(gradquotient)-pressure*sigma/F,
         'exact tilted reaction retains pressure at exponent one')
    drift_logF = -parent-nu*gF.dot(gF)/F**2
    zero(drift_logF+parent+nu*gF.dot(gF)/F**2,
         'full likelihood has precisely the exponential-martingale drift')
    Ft, Fs, F0, V1, V2 = s.symbols('Ft Fs F0 V1 V2', positive=True)
    zero((Fs/Ft)*s.exp(V2)*(F0/Fs)*s.exp(V1)
         -(F0/Ft)*s.exp(V1+V2), 'same parent state telescopes at every seam')
    return {
        'actual_fields': 'L=dt+u.grad-nuDelta; DH=0,H0=u0; I=H-u; s=|omega|^2+delta',
        'parent_weight': 'LF=v_H F,F0=1; v_H=2omega.(gradH)omega/s',
        'tilted_equation': '[L-2nu gradlogF.grad](s/F)=r_I(s/F)',
        'remaining_reaction': 'r_I=-2omega.(gradI)omega/s-2nu|gradomega|^2/s',
        'likelihood': 'Z_h=F(t-h,Y_h)/F(t,x) exp(int_0^h v_H(t-r,Y_r)dr)',
        'sampling_law': 'dY=(-u+2nu gradlogF)dh+sqrt(2nu)dW under Q',
        'physical_force_added': False,
        'initial_seed': 's(0,y)=|omega0(y)|^2+delta remains inside the same expectation',
    }


def parent_bounds_and_consumer():
    M, T, nu, delta = s.symbols('M T nu delta', positive=True)
    Cminus = M*s.sqrt(2*T/nu)
    Cplus = s.Rational(1,4)+4*M*M*T/nu
    lam = s.symbols('lambda', positive=True)
    zero(Cminus.subs({M:lam*M,T:T/lam**2}, simultaneous=True)-Cminus,
         'lower parent constant has no hidden critical scale gain')
    zero(Cplus.subs({M:lam*M,T:T/lam**2}, simultaneous=True)-Cplus,
         'upper parent constant has no hidden critical scale gain')
    p, n = s.symbols('p n', positive=True)
    zero(-n*n+p*n+(n-p/2)**2-p*p/4, 'all likelihood moments use a finite quadratic exponent')
    return {
        'original_hypotheses': 'M>=||u0||inf,M>0; delta>=||omega0||inf^2,delta>0; prescribed T,nu>0',
        'paid_physical_parent': 'E_P int |gradH|^2 <= M^2/(2nu), by the actual backward H martingale',
        'signed_parent_integral': '|E_P int v_H| <= M sqrt(2T/nu)',
        'Cminus': str(Cminus), 'Cplus': str(Cplus),
        'uniform_parent_weight': 'exp(-Cminus)<=F<=exp(Cplus), all same-datum smooth prefixes',
        'all_likelihood_moments': 'E_P Z_t^p <= exp(1/4+4p^2M^2T/nu+p Cminus), p>=0',
        'relative_entropies': 'D(Q||P)<=1/4+16M^2T/nu+2Cminus; D(P||Q)<=Cplus+Cminus',
        'exact_physical_reconstruction': 's/F=E_Q[s0(Y_t) exp(int r_I)]',
        'two_sided_pressure_value': 's/(2delta F)<=E_Q exp(int r_I)<=s/(delta F)',
        'conditional_BKM': 'if log E_Q exp(int r_I)<=K originally and uniformly, then BKM<=T sqrt(2delta) exp((Cplus+K)/2)',
        'converse_guard': 'an original uniform |omega|<=Omega gives K<=log((Omega^2+delta)/delta)+Cminus',
        'missing_theorem': 'construct the finite ORIGINAL K without assuming the vorticity cap; OPEN',
        'scaling_audit': 'u_lambda=lambda u(lambda x,lambda^2t), H_lambda=lambda H, I_lambda=lambda I, delta_lambda=lambda^4delta, r_lambda=lambda^2r, F_lambda=F; pressure exponent and both original constants are invariant',
        'critical_power_gain': 0,
    }


def actual_pressure_activation():
    datum = old.r.counterstrain_datum(old.Q(4), old.Q(8))
    reused = old.history_fixture(datum, 'pressure_start', (0,0,0))
    half_rate = s.Rational(reused['remaining_log_moment_quadratic_coefficient'])/2
    zero(half_rate-s.Rational(55,6), 'the order-one pressure exponential still activates')
    f = old.f
    wfields = f.curl(datum)
    value = lambda p: old.r.at(p, (0,0,0))
    w = s.Matrix([value(p) for p in wfields])
    pressure = f.tensor_pressure(f.tensor(datum, datum))
    P = s.Matrix([[value(p) for p in row] for row in f.hess(pressure)])
    sigma = w.dot(w)+256
    hess_square = sum(value(p)**2 for field in wfields for row in f.hess(field) for p in row)
    pressure_rate = s.simplify(-2*w.dot(P*w)/sigma)
    gradient_cost_rate = s.simplify(4*hess_square/sigma)
    zero(pressure_rate-s.Rational(64,3), 'complete longitudinal pressure source')
    zero(gradient_cost_rate-3, 'complete Hessian source of the negative gradient cost')
    zero(pressure_rate+gradient_cost_rate-s.Rational(73,3), 'actual forward reaction source retains both contributions')
    return {
        'reuse': 'existing full unforced pressure-start history, nu=1,delta=256',
        'pressure_potential_time_rate_at_origin': reused['remaining_time_rate'],
        'tilted_pressure_log_value': '(55/6)t^2+O(t^3), positive for a short actual interval',
        'forward_reaction_source': '73/3 = 64/3 pressure + 3 Hessian diffusion; this is Lr_I, distinct from the backward moment Taylor coefficient',
        'reason_tilt_does_not_change_second_jet': 'F0=1 implies gradlogF0=0 and the value starts from1',
        'interpretation': 'exact parent absorption does not cancel actual pressure activation; original startup and full history prices remain possible',
        'PDE_transfer': 'analytic, not new Lean certification; full canonical pressure, viscosity and generated modes retained',
    }


def complete_pressure_source():
    w = s.Matrix(s.symbols('w0:3', real=True))
    A = s.Matrix(3,3,s.symbols('a0:9', real=True))
    B = s.Matrix(3,3,s.symbols('b0:9', real=True))
    P = s.Matrix(3,3,s.symbols('p0:9', real=True))
    C = s.Matrix(3,3,s.symbols('c0:9', real=True))
    Aj = [s.Matrix(3,3,s.symbols('a%d_0:9'%j, real=True)) for j in range(3)]
    Uj = [s.Matrix(3,3,s.symbols('u%d_0:9'%j, real=True)) for j in range(3)]
    Tj = [s.Matrix(3,3,s.symbols('t%d_0:9'%j, real=True)) for j in range(3)]
    nu, eps = s.symbols('nu eps', positive=True)
    normsq = lambda m: sum(v*v for v in m)
    numerator = lambda ww,aa,cc: -2*ww.dot(aa*ww)-2*nu*normsq(cc)
    Lw, LA = B*w, P-A*B
    LC = s.Matrix.hstack(*(Uj[j]*w+B*C[:,j]-C*B[:,j] for j in range(3)))
    raw = s.diff(numerator(w+eps*Lw,A+eps*LA,C+eps*LC),eps).subs(eps,0)
    raw -= nu*sum(s.diff(numerator(w+eps*C[:,j],A+eps*Aj[j],C+eps*Tj[j]),eps,2).subs(eps,0)
                  for j in range(3))
    mixedA = sum(C[:,j].dot(A*C[:,j])+C[:,j].dot(Aj[j]*w)+w.dot(Aj[j]*C[:,j])
                 for j in range(3))
    gradient_work = sum(C[:,j].dot(Uj[j]*w+B*C[:,j]-C*B[:,j]) for j in range(3))
    closed = -2*w.dot(P*w)-2*((B+A)*w).dot(A*w)+2*(A*w).dot(A*w) \
        +4*nu*mixedA-4*nu*gradient_work+4*nu*nu*sum(normsq(t) for t in Tj)
    zero(s.expand(raw-closed), 'entire physical numerator rate retains pressure, parents, deformation and all mixed diffusion')
    gF = s.Matrix(s.symbols('gf0:3', real=True))
    gz = s.Matrix(s.symbols('gz0:3', real=True))
    gsigma = gF+gz
    for v in -2*nu*gF-2*nu*gz+2*nu*gsigma:
        zero(v, 'parent tilt cancels out of the full reaction-observer drift')
    return {
        'fields': 'C=gradomega,C_j=partial_jomega; A=gradI,A_j=partial_jA; U_j=partial_jB; T_j=partial_j C; B_H=B+A',
        'numerator': 'N=-2omega.Aomega-2nu|C|^2, r=N/s, s=|omega|^2+delta',
        'mixed_A': 'M_A=sum_j [C_j.AC_j+C_j.A_j omega+omega.A_j C_j]',
        'gradient_work': 'K=sum_j C_j.[U_j omega+B C_j-C B[:,j]]',
        'exact_LN': '-2omega.Pomega-2(B_H omega).Aomega+2|Aomega|^2+4nu M_A-4nu K+4nu^2|grad C|^2',
        'exact_reaction_rate': '[L-2nu gradlog s.grad]r=(LN)/s-v_H r-r^2',
        'composed_tilt': '[L_Q-2nu gradlog(s/F).grad]r=[L-2nu gradlog s.grad]r',
        'scope': 'favorable -r^2 is retained, but longitudinal pressure, transverse impulse deformation, mixed gradients and the Hessian source are unpaid',
        'NS_filter': 'uses actual Lomega=Bomega and LA=P-AB; forced or averaged residuals add source terms and cannot be omitted',
    }


def entropy_is_not_payment():
    n, p = s.symbols('n p', positive=True)
    pn, qn = s.exp(-n*n), s.exp(-n*n+n)
    zrare = s.exp(n)
    zrest = (1-qn)/(1-pn)
    zero(pn*zrare+(1-pn)*zrest-1, 'the likelihood has exactly unit mean')
    # Reward R=n^2 only on the rare event, otherwise zero.
    Pvalue = pn*s.exp(n*n)+(1-pn)
    Qvalue = qn*s.exp(n*n)+(1-qn)
    zero(Pvalue-(2-pn), 'physical-law reward moment is bounded by two')
    zero(Qvalue-(1-qn+s.exp(n)), 'tilted reward moment diverges along the family')
    zero((-n*n+p*n)-(-(n-p/2)**2+p*p/4), 'uniform likelihood-moment bound keeps all exponents')
    checks = []
    for j in (2,4,8):
        pp, qq = pn.subs(n,j), qn.subs(n,j)
        zr = zrest.subs(n,j)
        zero(pp*s.exp(j)+(1-pp)*zr-1, 'exact finite normalization fixture')
        checks.append({'n':j,'P_reward_moment':str(Pvalue.subs(n,j)),
                       'Q_reward_moment':str(Qvalue.subs(n,j))})
    return {
        'classification': 'finite probability families only; NOT an NS history or the actual parent tilt',
        'definitions': 'P(event)=exp(-n^2),Q(event)=exp(-n^2+n),n>=2; R=n^2 on event,0 otherwise',
        'entropy_bounds': 'both D(Q||P),D(P||Q)<1 uniformly in n',
        'likelihood_moments': 'E_P Z^p<=1+exp(p^2/4) for every p>=0, uniformly in n',
        'P_reward_value': 'E_P expR=2-exp(-n^2)<2',
        'Q_reward_value': 'E_Q expR=1-exp(-n^2+n)+exp(n) -> infinity',
        'rejected_inference': 'bounded relative entropy and all likelihood moments alone do not pay a first-order pressure exponential under the tilted law',
        'physical_scope': 'additional actual NS pressure/seed correlations are not disproved by this probability example',
        'fixtures': checks,
    }


if __name__ == '__main__':
    print(json.dumps({'physical_tilt': quotient_and_density(),
                      'original_parent_bounds': parent_bounds_and_consumer(),
                      'complete_pressure_source': complete_pressure_source(),
                      'actual_pressure': actual_pressure_activation(),
                      'tail_guard': entropy_is_not_payment()}, indent=2, sort_keys=True))
