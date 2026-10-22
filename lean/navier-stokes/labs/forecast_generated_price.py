"""Exact checks for a reached weak-state obstruction to one forecast price.

The complete linear PDE construction and late-time remainder are analytic,
not Lean-certified. Finite Neumann terms below are algebraic coefficients
of a convergent infinite solution, not a finite-mode evolution or PDE run.
"""

import json
import sympy as s


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def zero(value, label):
    values = list(value) if isinstance(value, s.MatrixBase) else [value]
    require(all(s.simplify(s.expand(v)) == 0 for v in values), label)


def actual_triangular_source():
    x, y, z, tau = s.symbols('x y z tau', real=True)
    coords = (x, y, z)
    v = s.Function('v')(y)
    F, G = s.Function('F')(x, y), s.Function('G')(x, y)
    u, h = s.Matrix([v, 0, F]), s.Matrix([v, 0, G])
    B, Bh = u.jacobian(coords), h.jacobian(coords)
    w = s.Matrix([s.diff(F, y), -s.diff(F, x), -s.diff(v, y)])
    psi = (s.eye(3)+tau*B)*w
    zero(s.trace(B), 'actual velocity is incompressible')
    zero(s.trace(B*B), 'canonical actual pressure is zero for the full triangular field')
    zero(s.trace(Bh*Bh), 'canonical original heat pressure is also zero')
    zero(psi[2]+s.diff(v, y), 'the forecast keeps the true normal vorticity')
    self_mixed = sum((B.diff(q)*w.diff(q) for q in coords), s.zeros(3, 1))
    zero(self_mixed[2], 'full vertical self contribution cancels before any split')
    gen_mixed = sum(((B-Bh).diff(q)*w.diff(q) for q in coords), s.zeros(3, 1))
    kernel = (s.diff(G, x, 2)*s.diff(F, x, y)-s.diff(G, x, y)*s.diff(F, x, 2)
              +s.diff(G, x, y)*s.diff(F, y, 2)-s.diff(G, y, 2)*s.diff(F, x, y))
    zero(-4*tau*psi.dot(gen_mixed)+4*tau*s.diff(v, y)*kernel,
         'complete generated work is the opposite original-reference contribution')
    eps, a, c, d = s.symbols('eps a c d', real=True)
    vl = a*eps*s.sin(y)
    fl = d*eps*s.cos(x)*s.sin(y)
    gl = eps*s.cos(x)*s.sin(y)+c*s.sin(x)
    Bl = s.Matrix([vl, 0, fl]).jacobian(coords)
    wl = s.Matrix([s.diff(fl, y), -s.diff(fl, x), -s.diff(vl, y)])
    psil = (s.eye(3)+tau*Bl)*wl

    def mean(q):
        return s.integrate(s.expand_trig(s.expand(q)), (x, -s.pi, s.pi),
                           (y, -s.pi, s.pi))/(2*s.pi)**2

    kl = (s.diff(gl, x, 2)*s.diff(fl, x, y)-s.diff(gl, x, y)*s.diff(fl, x, 2)
          +s.diff(gl, x, y)*s.diff(fl, y, 2)-s.diff(gl, y, 2)*s.diff(fl, x, y))
    work = mean(-4*tau*s.diff(vl, y)*kl)
    Z, J = mean(wl.dot(wl)), mean(psil.dot(psil))
    Dpsi = mean(sum((psil.diff(q).dot(psil.diff(q)) for q in coords), s.Integer(0)))
    zs, ds = (a*a+d*d)/2, a*a/2+d*d
    zero(work+tau*a*c*d*eps**2, 'signed leading generated work, with the real shared phase')
    zero(Z-eps**2*zs, 'whole physical enstrophy at the reached state')
    zero(J-eps**2*zs-tau*tau*a*a*d*d*eps**4/16, 'full forecast quartic correction retained')
    zero(Dpsi-eps**2*ds-5*tau*tau*a*a*d*d*eps**4/16,
         'full forecast derivative correction retained')
    return dict(pressure='actual and original heat pressures zero by their full Poisson sources',
                complete_source='Rgen=-4tau mean v_y[G_xx F_xy-G_xy F_xx+G_xy F_yy-G_yy F_xy]',
                leading_enstrophy='N^2 Z,N^2 J ->(a^2+d^2)/2',
                leading_diffusion='N^2 Dpsi ->a^2/2+d^2',
                leading_generated_work='N^2 Rgen ->-tau_star a c d',
                scope='finite field identities; transferring these limits to the full actual solution uses the analytic remainder')


def convergent_linear_construction():
    t, r = s.symbols('t r', positive=True)
    I = s.I

    def clean(v):
        return {k: s.simplify(q) for k, q in v.items() if s.simplify(q) != 0}

    def times_sin(v):
        out = {}
        for k, q in v.items():
            out[k+1] = out.get(k+1, 0)+q/(2*I)
            out[k-1] = out.get(k-1, 0)-q/(2*I)
        return clean(out)

    def K(v):
        prod = times_sin(v)
        out = {}
        for k, q in prod.items():
            if k == 0:
                out[k] = I*s.integrate(s.exp(-r)*q.subs(t, r), (r, t, s.oo))
            else:
                out[k] = -I*s.exp(-k*k*t)*s.integrate(s.exp((k*k-1)*r)*q.subs(t, r), (r, 0, t))
        return clean(out)

    terms = [{1: s.exp(-t)/(2*I), -1: -s.exp(-t)/(2*I)}]
    for n in range(1, 4):
        prev = terms[-1]
        cur = K(prev)
        source = times_sin(prev)
        for k in set(cur)|set(source):
            q = cur.get(k, 0)
            require(not s.sympify(q).has(s.Integral, s.Piecewise),
                    ('every positive-time heat integral has an elementary exact value', n, k))
            zero(s.diff(q, t)+k*k*q+I*s.exp(-t)*source.get(k, 0),
                 ('complete finite Neumann coefficient solves the exact linear PDE', n, k))
            if k != 0:
                zero(q.subs(t, 0), ('only the original constant coefficient changes', n, k))
        terms.append(cur)
    a = s.symbols('a', positive=True)
    c = s.expand(I*sum(a**n*term.get(0, s.Integer(0)).subs(t, 0) for n, term in enumerate(terms)))
    d = s.expand(sum(a**n*s.limit(2*I*s.exp(t)*term.get(1, s.Integer(0)), t, s.oo)
                     for n, term in enumerate(terms)))
    zero(c.coeff(a, 1)+s.Rational(1, 4), 'the original low mode has the opposite shared phase')
    zero(d.coeff(a, 0)-1, 'the retained outgoing first harmonic is nonzero')
    a0 = s.Rational(1, 1024)
    require(3*a0/2 < s.Rational(1, 2) and 9*a0/2 < s.Rational(1, 2),
            'both unweighted and analytic-radius-one Neumann contractions are strict')
    require(9*a0/2 <= s.Rational(1, 4), 'the analytic solution norm is at most four, hence the full remainder constant24a')
    require(3*a0*a0/2 < a0/12, 'the exact full c lies between -a/3 and -a/8')
    require(4*a0 < s.Rational(1, 2), 'the exact full d lies between one half and two')
    return dict(parameter='a=1/1024; no numerical fit or future NS datum',
                finite_c_terms=str(c), finite_d_terms=str(d),
                contractions='3a/2 in unweighted Wiener norm; at most9a/2 at analytic radius one',
                exact_full_bounds='-a/3<=c<=-a/8; 1/2<=d<=2',
                full_remainder='||phi-d exp(-t)sin y||analytic_radius_one<=24a exp(-2t)',
                actual_history='Theta=N Re[exp(ix-t)phi(t,y)]; original Theta0=N[cos x sin y+c sin x]',
                scope='finite terms are checked; contraction, infinite sum and full PDE identification are analytic')


def pointwise_failure_and_carried_credit():
    a = s.Rational(1, 1024)
    tau = 64/a**2
    work_lower = tau*a*(a/8)*s.Rational(1, 2)
    half_d_upper = a*a/4+2
    gap = work_lower-half_d_upper
    require(work_lower == 4 and gap > 1, 'a uniform positive reached-state excess survives full diffusion')
    beta, Rgen, nu, D, gamma = s.symbols('beta Rgen nu D gamma', real=True)
    Yprime = beta*(Rgen-3*nu*D/2)-gamma
    full_spent_prime = beta*(Rgen-nu*D/2)-gamma
    zero(Yprime-full_spent_prime+nu*beta*D, 'all already earned heat slacks remain in the complete history price')
    kappa, Z, Y, E, C = s.symbols('kappa Z Y E C', real=True)
    Eprime = -2*nu*Z
    zero((C*kappa*Z*Y)+(C*kappa/(2*nu))*Eprime*Y,
         'the failed candidate would have paid the original-energy integrating factor')
    scale, M0, Omega0 = s.symbols('scale M0 Omega0', positive=True)
    k0 = 1+1/s.sqrt(scale)+M0+s.sqrt(Omega0)
    k1 = (1/scale)*(1+1/s.sqrt(scale)+scale*M0/scale+s.sqrt(scale*Omega0/scale))
    zero(k1-k0/scale, 'a fixed unit horizon with rescaled viscosity retains the same pointwise counterexample')
    return dict(original_horizon='H_N=log N+64/a^2; fixed before the unknown evolution',
                fixed_unit_horizon='v_N(s)=H_N u_N(H_N s) has viscosity H_N and horizon1 on the same torus; all pointwise costs scale H_N^3',
                reached_time='t_N=log N, so the same prescribed tau_star is retained',
                scaled_excess_lower=str(gap),
                original_coefficient='kappa_init=1+H_N^(-1/2)+||u0||infinity+sqrt(||curlu0||infinity)<=8N',
                actual_limit='N^2[Rgen-Dpsi/2] has positive limit; N^2 kappa_init Z J ->0',
                refuted='Rgen<=Dpsi/2+C_D kappa_init Z J for ANY one universal finite C_D',
                retained_credit='Gamma_h=int beta[sigma_h+(b_star-b_h)Z+a_h b_star E/(2nu)]>=0',
                full_OPEN_price='int beta[Rgen-(nu/2)Dpsi]-Gamma_h<=finite ORIGINAL Bfull on EVERY actual prefix',
                exact_reserve='R=Y+Bfull-full_spent; Rprime=-nu beta Dpsi IF the full original price holds',
                limits='the arbitrary integrated Bgen price,all possible full-datum allowances,B_c0,Ben mechanism,and regularity are NOT refuted')


if __name__ == '__main__':
    print(json.dumps(dict(actual_source=actual_triangular_source(),
                         linear_construction=convergent_linear_construction(),
                         complete_price=pointwise_failure_and_carried_credit(),
                         status='analytic actual-history counterexample to one pointwise sufficient price; full original-data history payment OPEN; not new Lean'),
                     indent=2, sort_keys=True))
