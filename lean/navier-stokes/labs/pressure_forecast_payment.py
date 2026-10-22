"""Exact algebra for a physical vorticity forecast and its unpaid history cost.

The complete PDE payment for arbitrary data is open.  This checks matrix,
Fourier and scalar identities, not that payment or stochastic/PDE existence
in Lean.  The all-time Beltrami calibration is an already regular class.
"""

import json

import sympy as s


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def zero(value, label):
    entries = list(value) if isinstance(value, s.MatrixBase) else [value]
    require(all(s.expand(v) == 0 for v in entries), label)


def matrix_and_covariance():
    tau, nu = s.symbols('tau nu', positive=True)
    B = s.Matrix(3, 3, s.symbols('b0:9'))
    H = s.Matrix(3, 3, s.symbols('h0:9'))
    w = s.Matrix(s.symbols('w0:3'))
    Mroot = s.Matrix(3, 3, s.symbols('r0:9'))
    M = Mroot*Mroot.T
    C = w*w.T+M
    W = s.eye(3)+tau*B
    psi = W*w
    zero(s.trace(W*C*W.T)-s.trace(W*M*W.T)-psi.dot(psi),
         'full same-sample centered covariance is subtracted exactly')
    T = (C+w*w.T)/2
    zero(s.trace(W*T*W.T)-s.trace(W*M*W.T)/2-psi.dot(psi),
         'the previous half-covariance state gives the same physical observer')
    G = s.Matrix(3, 3, s.symbols('g0:9'))
    LC = B*C+C*B.T
    LM = B*M+M*B.T+2*nu*G*G.T
    zero(LC-LM-(B*w*w.T+w*w.T*B.T-2*nu*G*G.T),
         'physical diffusion returns when centered covariance is retained')
    gradB = s.Matrix(3, 3, s.symbols('d0:9'))
    gradw = s.Matrix(s.symbols('v0:3'))
    LB, Lw = -B*B-H, B*w
    Lpsi = Lw-B*w+tau*(LB*w+B*Lw-2*nu*gradB*gradw)
    zero(Lpsi+tau*H*w+2*nu*tau*gradB*gradw,
         'full noncommuting strain square cancels, mixed diffusion stays')
    forcegrad = s.Matrix(3, 3, s.symbols('f0:9'))
    forcecurl = s.Matrix(s.symbols('c0:3'))
    forced = (B*w+forcecurl)-B*w+tau*((LB+forcegrad)*w
                    +B*(B*w+forcecurl)-2*nu*gradB*gradw)
    zero(forced-Lpsi-tau*forcegrad*w-W*forcecurl,
         'both force gradient and force curl must be paid')
    return dict(observer='psi=(I+(H-t)grad u)omega',
                covariance='trace(W C W^T)-trace(W M W^T)=|psi|^2; no independent means',
                complete_source='-tau Hess(p)omega-2nu tau sum_j(partial_jB)(partial_jomega)',
                forced_extra='tau(grad f)omega+W curl f',
                scope='finite algebra; actual shared-path identification is analytic')


def physical_jets_and_beltrami():
    from solenoidal_geometric_cost import f, pm, Q, harmonic, add, eqv
    from cyclic_pressure_history import velocity_time_jets, seed

    def mean(p):
        return s.Rational(str(pm.mean(p)))

    def mv(A, v):
        return f.matvec(A, v)

    def mixed(A, v):
        return [f.add(*(f.mul(f.diff(A[i][k], j), f.diff(v[k], j))
                         for j in range(3) for k in range(3))) for i in range(3)]

    def scaled(c, v):
        return [f.scale(c, p) for p in v]

    nu, tau = Q(1)/3, Q(2)/7
    jets, pressure = velocity_time_jets(seed(1), nu, 2)
    B = [f.jac(u) for u in jets]
    w = [f.curl(u) for u in jets]
    H = [[[f.diff(f.diff(p, i), j) for j in range(3)] for i in range(3)]
         for p in pressure]
    psi = add(w[0], scaled(tau, mv(B[0], w[0])))
    psi1 = add(w[1], scaled(-1, mv(B[0], w[0])),
               scaled(tau, add(mv(B[1], w[0]), mv(B[0], w[1]))))
    psi2 = add(w[2], scaled(-2, add(mv(B[1], w[0]), mv(B[0], w[1]))),
               scaled(tau, add(mv(B[2], w[0]), scaled(2, mv(B[1], w[1])), mv(B[0], w[2]))))
    rhs = add(scaled(-tau, mv(H[0], w[0])), scaled(-2*nu*tau, mixed(B[0], w[0])))
    direct = add(psi1, [f.adv(jets[0], p) for p in psi], scaled(-nu, [f.lap(p) for p in psi]))
    eqv(direct, rhs, 'actual full NS forecast evolution')
    rhs1 = add(mv(H[0], w[0]), scaled(-tau, add(mv(H[1], w[0]), mv(H[0], w[1]))),
               scaled(2*nu, mixed(B[0], w[0])),
               scaled(-2*nu*tau, add(mixed(B[1], w[0]), mixed(B[0], w[1]))))
    direct1 = add(psi2, [f.adv(jets[1], p) for p in psi],
                  [f.adv(jets[0], p) for p in psi1], scaled(-nu, [f.lap(p) for p in psi1]))
    eqv(direct1, rhs1, 'same evolving nonlinear NS history, including generated pressure')
    D = mean(f.add(*(f.mul(f.diff(p, j), f.diff(p, j)) for p in psi for j in range(3))))
    require(2*mean(f.dot(psi, psi1))+2*nu*D == 2*mean(f.dot(psi, rhs)),
            'the complete integrated physical energy balance')

    sn = lambda k: harmonic(k, 'sin')
    cs = lambda k: harmonic(k, 'cos')
    U = [f.add(sn((0, 0, 1)), cs((0, 1, 0))),
         f.add(sn((1, 0, 0)), cs((0, 0, 1))),
         f.add(sn((0, 1, 0)), cs((1, 0, 0)))]
    BU = f.jac(U)
    eqv(f.curl(U), U, 'reused three-coordinate unit-shell Beltrami field')
    p = f.scale(Q(-1)/2, f.add(f.dot(U, U), {f.ORIGIN: f.QQ_I(-3)}))
    adv = mv(BU, U)
    eqv(adv, scaled(-1, [f.diff(p, j) for j in range(3)]), 'full canonical nonlinear pressure')
    eqv(mixed(BU, U), [{}, {}, {}], 'the mixed term vanishes on this calibration only')
    Hp = [[f.diff(f.diff(p, i), j) for j in range(3)] for i in range(3)]
    ZZ, QQ = mean(f.dot(U, U)), mean(f.dot(adv, adv))
    require(ZZ == Q(3) and QQ > 0, 'positive exact all-time coefficients')
    require(mean(f.dot(U, adv)) == 0, 'no hidden cubic term in the full history')
    require(mean(f.dot(U, mv(Hp, U))) == QQ, 'pressure curvature supplies the signed return')
    require(mean(f.dot(adv, mv(Hp, U))) == 0, 'the full quintic pressure contribution cancels')
    require(mean(f.add(*(f.mul(f.diff(v, j), f.diff(v, j)) for v in adv for j in range(3)))) == 2*QQ,
            'all derivative modes of the nonlinear pressure field are retained')
    q, t, Hh, visc = s.symbols('q t Hh visc', positive=True)
    lag = Hh-t
    ZZ, QQ = s.Rational(str(ZZ)), s.Rational(str(QQ))
    J = ZZ*q*q+QQ*lag*lag*q**4
    Jprime = s.diff(J, t)-visc*q*s.diff(J, q)
    Dcal = ZZ*q*q+2*QQ*lag*lag*q**4
    zero(Jprime+2*visc*Dcal+2*QQ*lag*q**4,
         'exact entire-history pressure payment for all finite amplitudes')
    return dict(actual_jet_modes=[len(set().union(*(p.keys() for p in u))) for u in jets],
                pressure_modes=[len(p) for p in pressure],
                jet_scope='finite full NS tangent identities, not a numerically constructed history',
                calibration='u=q(t)U, q=a exp(-nu t), p=q^2 p_U, every finite a and nu>0',
                exact_forecast=f'J={ZZ}q^2+{QQ}(H-t)^2 q^4',
                exact_dissipation=f'Dpsi={ZZ}q^2+{2*QQ}(H-t)^2 q^4',
                pressure_work=f'-{2*QQ}(H-t)q^4',
                limitation='known regular heat-Beltrami class; generated remainder is zero; arbitrary interacting-parent price not tested')


def original_payment_and_consumer():
    nu, tau, d, K, Z, L, J, P = s.symbols('nu tau d K Z L J P', nonnegative=True)
    x, y = s.symbols('x y', real=True)
    zero((nu*x*x/2+8*nu*tau*tau*K*K*y*y)-4*nu*tau*K*x*y
         -nu*(x-4*tau*K*y)**2/2, 'exact Young square for the original mixed diffusion')
    a = tau*(P+2*nu*L)
    b = a+8*nu*tau*tau*K*K
    zero((nu*d/2+a*J+b*Z)
         -(nu*d/2+(tau*P+2*nu*tau*L)*(J+Z)+8*nu*tau*tau*K*K*Z),
         'all original pressure and Laplacian terms retain their coefficients')
    beta, E, bstar, rem, slack = s.symbols('beta E bstar rem slack', real=True)
    Jprime = -3*nu*d/2+a*J+b*Z+rem-slack
    Yprime = beta*(Jprime-a*J-bstar*Z-a*bstar*E/(2*nu))
    expected = beta*(rem-3*nu*d/2-slack-(bstar-b)*Z-a*bstar*E/(2*nu))
    zero(Yprime-expected, 'same original kinetic bank and every positive heat slack')
    theta = s.symbols('theta', real=True)
    zero(Yprime-beta*(rem-theta*nu*d)
         +beta*((s.Rational(3, 2)-theta)*nu*d+slack+(bstar-b)*Z+a*bstar*E/(2*nu)),
         'complete reserve carries already spent signed work, not a renewed budget')
    g, pal, q = s.symbols('g pal q', real=True)
    Zprime = 2*g-2*nu*pal
    zero((Z+2*tau*g+tau*tau*q)-(Z+tau*Zprime+2*nu*tau*pal+tau*tau*q),
         'forecast coercivity uses the actual enstrophy equation, not W inverse')
    t, H, Z0, KJ = s.symbols('t H Z0 KJ', positive=True)
    bound = (1-t/H)*Z0+(t/H)*KJ
    zero(bound+(H-t)*s.diff(bound, t)-KJ, 'exact barrier for every supplied prefix below H')
    r = s.symbols('r', positive=True)
    zero(4*r*r-(1+r)**2-(r-1)*(3*r+1),
         'mean-zero integer modes have inhomogeneous order-one weight at most four times enstrophy')
    return dict(original_bounds='P_h<=4 A0(h) A2(h), |grad B_h|<=A2(h), |Delta B_h|<=A3(h)',
                known_bank='Y=beta[J+b_star E/(2nu)], beta=exp(-int a), all constants from original heat field',
                full_generated_bill='Rgen=-2tau int psi.Hess(p-p_h)omega-4nu tau sum_j int psi.(partial_j(B-B_h))(partial_jomega)',
                OPEN='int beta[Rgen-(nu/2)Dpsi]<=finite ORIGINAL Bgen on EVERY same-datum prefix',
                consumer='J<=KJ implies Z(t)<=(1-t/H)Z0+(t/H)KJ; no invertibility or existence through H assumed',
                exact_endpoints='R3 orderEnergy 1 is gradient energy=Z; mean-zero normalized 2pi Fourier velocityEnergy 1 on every finite set is at most 4Z',
                goal='arbitrary-data unforced R3/T3 original payment remains OPEN')


def main():
    print(json.dumps(dict(matrix_and_covariance=matrix_and_covariance(),
                         physical_checks=physical_jets_and_beltrami(),
                         original_payment=original_payment_and_consumer(),
                         status='finite exact identities and analytic partial payment; no new Lean certification or arbitrary-data theorem'),
                     indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
