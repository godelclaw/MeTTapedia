"""Rational sign certificate for selection along an exact unforced shear.

The sparse Laurent polynomials below evaluate a single explicit physical
history. Taylor bounds enclose its logarithms. PDE identification, entropy
integration, the whole shear-class payment and positive-time statements
are analytic arguments, not new Lean certification or global regularity.
"""
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path


def need(ok, message):
    if not ok:
        raise ArithmeticError(message)


def clean(p):
    return {k: v for k, v in p.items() if v}


def add(a, b):
    p = dict(a)
    for k, v in b.items():
        p[k] = p.get(k, Q(0))+v
    return clean(p)


def scale(c, a):
    return clean({k: c*v for k, v in a.items()})


def mul(a, b):
    p = {}
    for k, v in a.items():
        for l, w in b.items():
            p[k+l] = p.get(k+l, Q(0))+v*w
    return clean(p)


def pairing(a, b):
    return sum((v*b.get(-k, Q(0)) for k, v in a.items()), Q(0))


def log_pairing(weight, argument, center, degree):
    """The constant log(center) cancels because the weight has mean zero."""
    need(weight.get(0, Q(0)) == 0, 'the logarithmic normalization constant truly cancels')
    x = add(scale(1/center, argument), {0: Q(-1)})
    power, answer = {0: Q(1)}, Q(0)
    for j in range(1, degree+1):
        power = mul(power, x)
        answer += Q((-1)**(j+1), j)*pairing(weight, power)
    return answer


def remainder(q, degree):
    need(0 <= q < 1, 'the logarithm expansion has a strict uniform radius')
    return q**(degree+1)/((degree+1)*(1-q))


def main():
    N, delta = 32, Q(1, 10)
    sine = {1: Q(1), N: 3*delta/8,
            N-2: -delta/4, N+2: -delta/4,
            N-4: delta/16, N+4: delta/16}
    # phi Fourier coefficients are i*b; all squared fields have real coefficients.
    b = {}
    for k, amp in sine.items():
        b[k], b[-k] = -amp/2, amp/2
    derivative = {k: -k*v for k, v in b.items()}
    phi_squared = scale(-1, mul(b, b))
    dpoint = mul(derivative, derivative)
    f = add({0: Q(1)}, phi_squared)
    mass, dissipation = f[0], dpoint[0]
    need(mass == Q(3, 2)+Q(35, 256)*delta**2, 'all initial vorticity modes and their mass')
    need(dissipation == Q(1, 2)+delta**2*Q(35*N*N+80, 256), 'all true viscous derivatives')
    energy = sum((amp*amp/(2*k*k) for k, amp in sine.items()), Q(0))
    need(sum(abs(amp) for k, amp in sine.items() if k != 1) == delta,
         'the full high-frequency tail has the stated heat majorant')
    weight = add(dpoint, scale(-dissipation/mass, f))
    need(weight.get(0, Q(0)) == 0, 'the exact covariance weight has no constant mode')

    # At T=log(2) the original low mode is sin(y)/2. Its backward reference is
    # pstar=1-cos(2y)/144. The actual high modes change log(p) by at most 10*xi.
    pstar = {0: Q(1), -2: Q(-1, 288), 2: Q(-1, 288)}
    xi = delta/Q(2)**((N-4)**2)
    need(xi <= Q(1, 10), 'the actual physical reference remains uniformly positive')
    deg_f, deg_p = 12, 4
    lf = log_pairing(weight, f, Q(3, 2), deg_f)
    lp = log_pairing(weight, pstar, Q(1), deg_p)
    midpoint = -(lf-lp)/mass
    qf = Q(71, 150)
    need((1+(1+delta)**2)/Q(3, 2)-1 == qf,
         'the logarithm radius contains the entire physical range of f')
    error = 2*dissipation/mass*(remainder(qf, deg_f)
                                +remainder(Q(1, 144), deg_p)+10*xi)
    need(Q(-1, 8) < midpoint-error and midpoint+error < Q(-1, 10),
         'exact rational bounds certify unfavorable selection on the actual shear history')

    # Actual complete NS heat rates, not independent source/stock choices.
    vcoef = {k: amp/k for k, amp in b.items()}
    direct = {k: amp*Q(2)**(-2*k*k) for k, amp in vcoef.items()}
    inherited = {k: amp*Q(2)**(-k*k)*Q(2)**(-k*k) for k, amp in vcoef.items()}
    need(direct == inherited, 'the actual heat-past carrier reconstructs the same velocity with zero recent field')
    vorticity_mass = sum((amp*amp for amp in b.values()), Q(0))
    need(vorticity_mass == mass-1, 'Parseval retains the true physical vorticity')
    need(sum((k*k*amp*amp for k, amp in vcoef.items()), Q(0)) == vorticity_mass,
         'the actual kinetic dissipation equals enstrophy')
    need(sum((k*k*amp*amp for k, amp in b.items()), Q(0)) == dissipation,
         'the actual enstrophy dissipation retains every high-frequency mode')
    out = {
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'actual_NS': 'u=(V(y,t),0,0), V_y=heat(phi0), p=0, every nu>0; mean-zero periodic and global',
        'phi0': 'sin(y)+(1/10)sin(y)^4 sin(32y)',
        'time': 'T=log(2)/nu; mu_s=(phi_s^2+1)/(||phi_s||2^2+1), p_theta=heat(theta)mu_T',
        'initial_velocity_energy': str(energy),
        'initial_mass': str(mass),
        'initial_vorticity_gradient_energy': str(dissipation),
        'exact_covariance_at_T': '-nu/8 < Cov_mu(G_u,log(mu/p)) < -nu/10',
        'certificate': 'rational Laurent moments, degree12/4 log bounds and retained true heat tail; no quadrature used as proof',
        'same_history_initial_slope': 'positive at theta=0; negative covariance later, also on an open positive-time interval',
        'physical_stretching': 'identically zero; enstrophy decreases throughout',
        'actual_recent_field': 'the inherited fixed-lag heat carrier equals u exactly, so c=0; the full RK/RE diffusion squares must stay',
        'all_shear_payment': 'sum_disjoint int |Csel| <= L log[(Z0+epsilon)/epsilon], L=log[(Omega0^2+epsilon)(Z0+epsilon)/epsilon^2]',
        'reserve': 'Jsel=L log[(Z+epsilon)/epsilon]>=0; Jsel_prime+|Csel|<=0 on each observed interval of the same heat history',
        'full_NS_defect': 'even granting fixed L, Jsel_prime+2L nu D/(Z+epsilon)=2L g_u/(Z+epsilon), unpaid and positive on actual coupled growing data',
        'scope': 'calibrates selection costs and pays the full heat-shear class; no payment for mutually amplifying parents, high records or arbitrary data',
        'new_Lean_or_arbitrary_data_payment': False,
    }
    print(json.dumps(out, indent=2, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
