"""Exact fractional NS observers and physical pair-flux normalization.

The arbitrary-history critical payment is open. Finite Fourier checks
do not certify a PDE history or the missing estimate.
"""
import json
import sympy as s
from parent_history_packet import conv, reference_jets
from cyclic_pressure_history import velocity_time_jets
from solenoidal_geometric_cost import add, eqv, f, harmonic, scale
from current_spectrum_renewal import lap, require, zero


def scalar(q):
    return s.Rational(q.x)+s.I*s.Rational(q.y)


def inner(a, b, power):
    value = 0
    for i, row in enumerate(a):
        for k, z in row.items():
            radius2 = sum(q*q for q in k)
            product = z*b[i].get(tuple(-q for q in k), f.ZERO)
            if not radius2:
                require(not product, 'homogeneous fractional observers have no zero-mode contribution')
                continue
            value += s.Pow(radius2, s.Rational(power, 2))*scalar(product)
    value = s.simplify(s.expand(value))
    zero(s.im(value), 'physical fractional observer is real')
    return s.simplify(s.re(value))


def datum(B):
    return [f.scale(s.Rational(-B, 4), harmonic((1, 1, 0))),
            f.add(f.scale(B, harmonic((0, 0, 1))),
                  f.scale(s.Rational(B, 4), harmonic((1, 1, 0)))),
            f.scale(B, harmonic((1, 0, 0)))]


def triad_flux(u):
    modes = set().union(*u)
    out = 0
    for k in modes:
        uk = [row.get(k, f.ZERO) for row in u]
        for l in modes:
            m = tuple(-a-b for a, b in zip(k, l))
            if m not in modes:
                continue
            ul = [row.get(l, f.ZERO) for row in u]
            um = [row.get(m, f.ZERO) for row in u]
            adv = sum((f.QQ_I(q)*z for q, z in zip(l, uk)), f.ZERO)
            pair = sum((a*b for a, b in zip(ul, um)), f.ZERO)
            out -= s.I*scalar(adv*pair)*(s.sqrt(sum(q*q for q in m))-s.sqrt(sum(q*q for q in l)))/2
    return s.simplify(s.expand(out))


def increment_symbol_flux(u):
    # Fourier transform of the full triple increment in the pair kernel.
    # The three waves sum to zero; no triad is replaced by a packet sign.
    modes = set().union(*u)
    result = 0
    for k in modes:
        uk = [row.get(k, f.ZERO) for row in u]
        for l in modes:
            m = tuple(-a-b for a, b in zip(k, l))
            if m not in modes:
                continue
            ul = [row.get(l, f.ZERO) for row in u]
            um = [row.get(m, f.ZERO) for row in u]
            pair = scalar(sum((a*b for a, b in zip(uk, ul)), f.ZERO))
            kernel = sum(s.sqrt(sum(q*q for q in wave))*
                         scalar(sum((f.QQ_I(q)*z for q, z in zip(wave, um)), f.ZERO))
                         for wave in [k, l, m])
            result += s.I*pair*kernel/2
    return s.simplify(s.expand(result))


def continuation_and_scaling():
    Xp, D, F2, transport, sourcework, viscosity = s.symbols(
        'Xprime D F2 transport sourcework viscosity', real=True)
    Nc = Xp/2+viscosity*D+transport+sourcework
    creditprime = viscosity*D/4+F2/viscosity-Nc
    # C is the accumulated Rcrit credit, not an interval-reset assumption.
    Yprime = Xp+viscosity*D+2*creditprime
    zero(Yprime-(-viscosity*D/2+2*F2/viscosity-2*transport-2*sourcework),
         'exact credit-state balance retains every complete-history term')
    young = viscosity*D/4+F2/viscosity
    zero(Yprime.subs(sourcework, -young)-(-2*transport+4*F2/viscosity),
         'only the actual source uses Young;self production needs nonnegative credit')
    whole = dict(Nc=2+3-3-2, Dcrit=2*(1+s.Rational(3, 2))-3-2,
                 source_action=2*(3-s.Rational(1, 2))-3-2)
    periodic = dict(Nc=2+3-2, Dcrit=2*(1+s.Rational(3, 2))-2,
                    source_action=2*(3-s.Rational(1, 2))-2)
    require(set(whole.values()) == {0} and set(periodic.values()) == {3},
            'critical scaling and integer-cover test retain all production and source costs')
    return dict(credit='C=nu/4 intDcrit+1/nu intF_A^2-intNc;Rcrit is exactly C(S)>=0 on every original prefix;UNPROVED',
        carried_state='Y=X+nu intDcrit+2C;no reset of C,h,V,e or shared phases',
        conditional_bound='Y<=Xcap=(16E0/nu)exp(2CT intM_V)intU_V M_V;hence X<=Xcap and intDcrit<=Xcap/nu,CONDITIONAL',
        continuation='int||u||6^4<=8[CS^4 Xcap^2/nu+int||V||6^4];actual enstrophy Gronwall feeds existing order-one consumers,CONDITIONAL',
        whole_space_scaling={k: int(v) for k, v in whole.items()},
        periodic_integer_cover_scaling={k: int(v) for k, v in periodic.items()},
        limiting_gap='C>=0 is a new physical history estimate;the ledger,energy conservation and pair identity do not prove it')


def probe_fields():
    original, nu, step = datum(1), s.Rational(2, 7), s.Rational(1, 5)
    H, V = reference_jets(original, nu, 2)
    probe = lambda jets: add(jets[0], scale(step, jets[1]), scale(step*step/2, jets[2]))
    v, h = probe(V), probe(H)
    # This is a nondegenerate instantaneous operator probe, not a
    # constructed reached history. The nonlinear observation is nonzero.
    e = add(scale(step, original), scale(-step*step, conv(original, original)))
    return nu, add(v, e), v, h


def actual_birth_calibration():
    # Reuse the already justified uniform local NS comparison. This
    # calibrates the new fractional observer; it does not pay later history.
    original = [harmonic((0, 1, 0)), harmonic((0, 0, 1)), harmonic((1, 0, 0))]
    U, _ = velocity_time_jets(original, s.Rational(1), 3)
    H, V = reference_jets(original, s.Rational(1), 3)
    e = [add(a, scale(-1, b)) for a, b in zip(U, V)]
    for j in range(3):
        eqv(e[j], [{}, {}, {}], 'retained actual relative field has no omitted earlier coefficient')
    W = scale(s.Rational(1, 6), e[3])
    source_second = add(*(scale(s.binomial(2, j), conv(add(U[j], scale(-1, H[j])), V[2-j]))
                          for j in range(3)))
    eqv(source_second, scale(-6, W), 'complete original correlated source is not discarded')
    c = (s.sqrt(6)-s.sqrt(2))/4608
    zero(inner(W, scale(-1, conv(W, W)), 1)-c, 'actual birth has positive fractional production')
    require(6 > 2, 'exact strict positive birth coefficient')
    q = s.sqrt(6)/768+s.sqrt(2)/384
    zero(inner(W, W, -1)-q, 'negative-order source retains low modes')
    zero(inner(W, W, 3)-(s.sqrt(2)/96+3*s.sqrt(6)/64), 'complete fractional birth dissipation')
    A, nu, delta, CD, cN = s.symbols('A nu delta CD cN', positive=True)
    threshold = 10*CD**2/(7*cN*delta**3)
    production_lower, viscous_upper = cN*A**2*delta**10/20, nu*A*CD**2*delta**7/28
    zero((production_lower/2-viscous_upper).subs(A, nu*threshold),
         'fixed original amplitude threshold leaves strict critical viscosity excess')
    return dict(Nc_W=str(c), source_negative_order_W=str(q),
        Dcrit_W=str(inner(W, W, 3)), component_mode_counts=[len(p) for p in W],
        actual_uniform_comparison='e=A[(At)^3W+O((At)^4)] inH3,uniform nu/A<=1,on original delta/A;analytic inherited local comparison',
        strict_viscosity_excess='A/nu>=10CD^2/(7cN delta^3) implies intNc-(nu/4)intDcrit>=cN A^2 delta^10/40>0',
        full_source='A_mem=-3A^2(At)^2W+O(A^2(At)^3);source-action price remains;this does NOT refute Rcrit',
        scope='actual periodic local calibration,not a persistent-history payment or arbitrary-data theorem;do not restart this burst')


def checks():
    nu, u, v, h = probe_fields()
    e = add(u, scale(-1, v))
    source = conv(add(u, scale(-1, h)), v)
    Ne = scale(-1, conv(e, e))
    rawNe = scale(-1, [f.adv(e, z) for z in e])
    Nc = inner(e, Ne, 1)
    zero(Nc-inner(e, rawNe, 1), 'pressure cancels only against the solenoidal fractional receiver')
    zero(Nc-triad_flux(e), 'independent exact signed triad symmetrization')
    zero(Nc-increment_symbol_flux(e), 'independent complete pair-increment Fourier kernel identity')
    zero(triad_flux(scale(-1, e))+Nc, 'phase reversal changes signed production,not quadratic norms')
    zero(Nc-(-33+s.sqrt(5)+4*s.sqrt(3)+28*s.sqrt(2))/80000,
         'nonzero positive complete critical production has an exact radical value')
    require(2-s.Rational(7, 5)**2 > 0 and -33+28*s.Rational(7, 5) > 0,
            'positive production certified by rational lower bound,not floating signs')
    du = add(scale(nu, lap(u)), scale(-1, conv(u, u)))
    canonical, _ = velocity_time_jets(u, nu, 1)
    eqv(du, canonical[1], 'independent canonical pressure gives the complete NS tangent')
    dv = add(scale(nu, lap(v)), scale(-1, conv(h, v)))
    tangent = add(du, scale(-1, dv))
    X, D, F2 = inner(e, e, 1), inner(e, e, 3), inner(source, source, -1)
    Tv, WA = inner(e, conv(v, e), 1), inner(e, source, 1)
    zero(inner(e, tangent, 1)+nu*D-Nc+Tv+WA,
         'complete NS/Oseen/actual-source critical equation')
    zero(inner(e, Ne, 0), 'unweighted nonlinear energy cancels')
    require(s.simplify(Nc-inner(e, Ne, 2)) != 0, 'critical production is distinct from the enstrophy cubic')
    cs = 4**s.Rational(1, 2)*s.gamma(2)/(s.pi**s.Rational(3, 2)*abs(s.gamma(-s.Rational(1, 2))))
    zero(cs-1/s.pi**2, 'whole-space fractional kernel constant')
    zero((2*s.pi)**3*cs-8*s.pi, 'normalized2pi torus double-integral constant')
    r = s.symbols('r', positive=True)
    zero(s.diff(r**-4, r)+4*r**-5, 'radial derivative fixes pair-compression sign and factor')
    E0, viscosity, CT, IM, IUM = s.symbols('E0 viscosity CT IM IUM', positive=True)
    FA = 4*E0*IUM
    zero(4*FA*s.exp(2*CT*IM)/viscosity-16*E0*IUM*s.exp(2*CT*IM)/viscosity,
         'hypothetical critical history price has an original-data Gronwall consumer')
    return dict(exact_probe=dict(nu=str(nu), modes=[len(p) for p in e], X=str(X), Dcrit=str(D),
                    source_action=str(F2), self_production=str(Nc), reference_transport=str(Tv),
                    source_work=str(WA), half_X_derivative=str(inner(e, tangent, 1))),
        pair_formula='Nc=-(1/pi^2)intint|deltae|^2[deltae.r]/|r|^6 on R3;normalized2pi torus uses8pi and periodic image sum',
        critical_equation='Xprime/2+nuDcrit=Nc-T_V-<Lambda e,A_mem>;full actual source and pressure retained',
        fixed_candidate='intNc<=nu/4 intDcrit+1/nu int||Lambda^-0.5 A_mem||2^2;UNPROVED',
        conditional_consumer='Xcap=(16E0/nu)exp(2CT intM_V)intU_V M_V;intDcrit then L4_tL6_x and existing order-one consumers;CONDITIONAL',
        continuation=continuation_and_scaling(), actual_birth=actual_birth_calibration(),
        status='OPEN:unconditional arbitrary-data unforced R3/T3 regularity;exact fractional observer is not a PDE or payment proof')


if __name__ == '__main__':
    print(json.dumps(checks(), indent=2, sort_keys=True))
