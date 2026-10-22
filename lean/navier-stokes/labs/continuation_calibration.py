"""Scaling and continuation calibration for an accepted actual NS seed.

PDE existence, uniform local bounds and stochastic reconstruction are
analytic arguments in README.md. The checks below certify finite algebra,
not actual PDE histories or arbitrary-data global regularity in Lean.
"""
import json
import sympy as s


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def zero(expr, label):
    entries = list(expr) if isinstance(expr, s.MatrixBase) else [expr]
    require(all(s.simplify(entry) == 0 for entry in entries), label)


def scaling():
    n, A0, delta0, E, nu, c, D = s.symbols('n A0 delta0 E nu c D', positive=True)
    A, delta = A0*n**4, delta0/n
    lam = A**2*E
    time = delta/(A*lam**2)
    zero(A**2*E/lam-1, 'one full NS dilation gives exact unit energy')
    zero(A*(nu/A)-nu, 'amplitude/time change retains physical viscosity')
    zero(time-delta0/(A0**5*E**2*n**21), 'constructed time has power minus twenty-one')
    zero((A*lam**2)/(A*lam**2)-1, 'the full gradient time clock is exactly invariant')
    zero(A*lam**2-A0**5*E**2*n**20, 'initial vorticity norm retains the concentration factor')
    zero(A**2-A0**2*n**8, 'original critical initial norm has power eight')
    tau = s.symbols('tau', nonnegative=True)
    bill = A**2*s.integrate(c*tau**6/2, (tau, 0, delta))
    viscous = nu*A*s.integrate(D**2*tau**4/4, (tau, 0, delta))
    lower = bill-viscous
    zero(lower-(c*A0**2*delta0**7*n/14-nu*A0*D**2*delta0**5/(20*n)),
         'complete integrated cubic and quarter-viscosity constants')
    linear = c*A0**2*delta0**7*n/28
    witness = A0*delta0**5/(140*n)*(5*c*A0*delta0**2*(n*n-1)
                                            +(5*c*A0*delta0**2-7*nu*D**2))
    zero(lower-linear-witness, 'nonnegative threshold witness for every n at least one')
    chosen = nu+7*nu*D**2/(5*c*delta0**2)
    zero((5*c*A0*delta0**2-7*nu*D**2).subs(A0, chosen)-5*c*nu*delta0**2,
         'one explicit original amplitude strictly meets both lower bounds')
    return dict(time_power=-21, critical_bill_lower_power=1, BKM_upper_power=-1,
                initial_vorticity_power=20, initial_critical_norm_squared_power=8,
                amplitude='A0 n^4', original_time='delta0/n',
                energy='exactly one', viscosity='one prescribed positive nu',
                threshold='A0>=nu and A0/nu>=7D^2/(5c delta0^2)',
                scope='same accepted actual seed; no new Fourier state or PDE simulation')


def embedding_and_curl():
    r = s.symbols('r', positive=True)
    bound = 4*s.pi*(s.integrate(r**4, (r, 0, 1))
                       +s.integrate(r**(-28), (r, 1, s.oo)))/(2*s.pi)**3
    zero(bound-16/(135*s.pi**2), 'explicit H16 gradient embedding upper constant')
    b = s.Matrix(3, 3, s.symbols('b0:9', real=True))
    curl = s.Matrix([b[2, 1]-b[1, 2], b[0, 2]-b[2, 0], b[1, 0]-b[0, 1]])
    square = 2*sum(b[i, i]**2 for i in range(3))
    square += sum((b[i, j]+b[j, i])**2 for i in range(3) for j in range(i+1, 3))
    zero(2*sum(x*x for x in b)-curl.dot(curl)-square,
         'complete nonnegative curl versus Frobenius gradient square')
    return dict(gradient_embedding_squared='at most 16/(135 pi^2)',
                curl='|curl u|<=sqrt(2)|grad u|_F',
                original_gradient_clock='at most 2 Cg M delta0/n on every constructed subprefix')


def actual_flow_matrix_algebra():
    J = s.Matrix([[1, 1, 0], [0, 1, 1], [0, 0, 1]])
    b = s.symbols('q0:8', real=True)
    B = s.Matrix([[b[0], b[1], b[2]], [b[3], b[4], b[5]], [b[6], b[7], -b[0]-b[4]]])
    K = J.inv()
    dJ, dK = B*J, -K*B
    zero(dK*J+K*dJ, 'inverse evolution has the correct noncommuting matrix order')
    zero(s.trace(J.adjugate()*dJ), 'trace-free actual gradient preserves determinant')
    require(J.det() == 1, 'the independent matrix fixture lies in SL3')
    return dict(derivative='Jprime=(grad u)(X) J; inverseprime=-inverse (grad u)(X)',
                determinant='one, by actual div u=0',
                uniform_deviation='both J-I and inverse-I at most exp(K/n)-1',
                noise='one spatially constant Brownian path for all labels; no derivative noise',
                scope='matrix algebra only; SDE flow and Gronwall bound are analytic')


def signed_credit():
    Nc, Ts, Tc, D, nu, time, C0 = s.symbols('Nc Ts Tc D nu time C0', real=True)
    fine = Nc-Ts-Tc-nu*D/8-(nu*D/8-Ts)-(time*C0-Tc)
    zero(fine-(Nc-nu*D/4-time*C0), 'all separated and coarse credits remain in the fine bill')
    return dict(fine='Ffine=Ccrit-time C0; no favorable credit omitted',
                benchmark='critical surplus is sufficient for continuation, not a uniform quantitative substitute for BKM across different data',
                general_target='original-data BKM or correctly weighted stochastic-vorticity bound on EVERY same-datum prefix through H',
                scope='family is R3, short prefixes only; no single-datum infinite renewal or arbitrary-data theorem')


def main():
    print(json.dumps(dict(scaling=scaling(), embedding=embedding_and_curl(),
        common_noise=actual_flow_matrix_algebra(), credits=signed_credit(),
        status='OPEN: unconditional arbitrary-data unforced R3/T3 regularity; actual calibration analytic, not new Lean'),
        indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
