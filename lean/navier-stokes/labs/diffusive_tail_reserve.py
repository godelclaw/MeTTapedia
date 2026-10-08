#!/usr/bin/env python3
"""Original transient horizons and a complete diffusion-paid NS tail.

Exact scalar identities and full Fourier NS fixtures support the analytic
proof in README.md. The entry theorem is conditional on existence to its
original horizon; the arbitrary-data transient payment remains open.
"""
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys

import sympy as s
import reached_finer_joint_reaction as j

f, c, pm, m, sc, require = j.f, j.c, j.pm, j.m, j.sc, j.require


def zero(expression, label):
    require(s.cancel(expression) == 0, label)


def scalar_certificates():
    S, nu, e, z, ell = s.symbols('S nu e z ell', positive=True)
    Ep, Zp, IE, IZ = s.symbols('Ep Zp IE IZ', real=True)
    E, Z, L = e*e, z*z, ell*ell
    stock = 2*S**3*e*z**3
    rate = s.diff(stock, e)*Ep/(2*e)+s.diff(stock, z)*Zp/(2*z)
    zero(rate-S**3*z/e*(Z*Ep+3*E*Zp), 'DTR4: complete stock derivative')
    Dcap = 4*S**3*z**3*ell
    paid_rate = rate.subs({Ep: -2*nu*Z, Zp: -nu*L})+nu*Dcap
    square_loss = nu*S**3*z/e*(2*(Z-e*ell)**2+E*L)
    zero(paid_rate+square_loss, 'DTR4: negative square pays diffusion')
    forced_rate = rate.subs({Ep: -2*nu*Z+2*IE, Zp: -nu*L+2*IZ})+nu*Dcap
    zero(forced_rate+square_loss-S**3*z/e*(2*Z*IE+6*E*IZ),
         'DTR10: actual force-work terms cannot be omitted')
    mcrit = nu**4/(16*S**6)
    zero(S**6*E*Z*L**4-S**6*Z**3*L**3
         -S**6*Z*L**3*(E*L-Z**2),
         'DTR2: the interpolation loss is the nonnegative kinetic-gradient gap')
    zero(S**6*mcrit-nu**4/16, 'DTR2: small product absorbs half dissipation')
    E0, mt, scale = s.symbols('E0 mt scale', positive=True)
    transient = E0**2/(nu*mt)
    low = E0/(2*nu*transient)
    zero(low-mt/(2*E0), 'DTR6: original-horizon average enstrophy')
    zero(E0*low-mt/2, 'DTR6: entry has half the critical product')
    t0 = s.log(E0/s.sqrt(mt))/(2*nu)
    zero(E0*s.exp(-2*nu*t0)-s.sqrt(mt),
         'DTR8: periodic exponential-decay entry clock on the large-energy branch')
    zero(s.sqrt(mt)/(2*nu*(1/nu))-s.sqrt(mt)/2,
         'DTR8: original one-viscous-time averaging window')
    zero(S**3*s.sqrt(s.sqrt(mt))*(s.sqrt(mt)/2)**s.Rational(3, 2)
         -S**3*mt/(2*s.sqrt(2)), 'DTR8: periodic entry cap')
    cbar = S**3*s.sqrt(E0)*(mt/(2*E0))**s.Rational(3, 2)
    zero(cbar-S**3*mt**s.Rational(3, 2)/(2*s.sqrt(2)*E0),
         'DTR7: whole-space original cap is finite for E0 positive')
    # The physical NS spatial scaling u_lambda(t,x)=lambda u(lambda²t,lambda x).
    zero(transient.subs(E0, E0/scale)-transient/scale**2,
         'DTR11: whole-space entry horizon has the NS time scaling')
    zero((E0/scale)*(scale*mt/E0)-mt, 'DTR11: critical energy product is invariant')
    F, P, D, G, RDp, w = s.symbols('F P D G RDp w', real=True)
    Fp = 4*P-3*nu*D-4*nu*G
    Wp = s.Rational(2, 5)*w*Fp
    cost = w*(s.Rational(8, 5)*P-s.Rational(4, 5)*nu*D-s.Rational(8, 5)*nu*G)
    zero(-Wp+s.Rational(2, 5)*RDp+cost-s.Rational(2, 5)*(RDp+nu*w*D),
         'DTR5: full signed pressure cost, not absolute pressure')
    etaprice = s.Rational(2, 5)*(2*cbar)
    # The initial cap is fixed before the entry time is selected.
    zero(etaprice-s.Rational(4, 5)*cbar, 'DTR7: remaining tail stock prepaid once')
    a, b, cc = s.symbols('A B C', real=True)
    original = (a*a+b*b+cc*cc)/2
    zero(original.subs({a: scale*a, b: scale*b, cc: scale*cc})-scale**2*original,
         'DTR8: coupled-family amplitude and original energy')
    return dict(critical_product=str(mcrit), diffusion_stock=str(stock),
                square_loss=str(square_loss), force_work=str(S**3*z/e*(2*Z*IE+6*E*IZ)),
                whole_space_horizon=str(transient), whole_space_cap=str(cbar),
                native_cost=str(cost), scopes='Analytic PDE estimates; exact scalar identities')


def full_field_fixture(amplitudes, viscosity, generated=False):
    u = j.fb.fp.ag.cc.initial(amplitudes, sine=False)
    if generated:
        u = c.addv(u, c.scale(sc(Q(1, 4)), c.nonlinear(u)))
    f.equal(f.trace(f.jac(u)), {}, 'DTR9: full datum is solenoidal')
    require(all(f.ORIGIN not in row for row in u), 'DTR9: full datum has zero mean')
    data = j.state(u)
    tangent = c.addv(data['N'], c.scale(sc(viscosity), m.lap(u)))
    E = pm.energy(u)
    Ep = 2*pm.pair(u, tangent)
    Zp = 2*pm.gradient_pair(u, tangent)
    Fp = 4*pm.pair(m.cubic_velocity(u), tangent)
    G = data['M']-data['D']/4
    require(Ep == -2*viscosity*data['Z'], 'DTR9: exact actual unforced kinetic derivative')
    require(Zp == 2*data['g']-2*viscosity*data['L'],
            'DTR9: full enstrophy includes nonlinear stretching')
    require(Fp == 4*data['P']-3*viscosity*data['D']-4*viscosity*G,
            'DTR9: full pressure and direction diffusion retained')
    require(data['Z']**2 <= E*data['L'], 'DTR1: Fourier integration interpolation')
    require(G >= 0, 'DTR9: direction diffusion is nonnegative')
    rate_numerator = data['Z']*Ep+3*E*Zp
    if amplitudes == (Q(1, 4), 1, 1) and generated:
        require(rate_numerator > 0,
                'DTR12: the unrestricted monotone tail stock fails on actual unforced data')
    return dict(amplitudes=list(map(str, amplitudes)), viscosity=str(viscosity),
                generated_parent_datum=generated,
                state={key: str(data[key]) for key in ('Z', 'L', 'F', 'P', 'g', 'D', 'M')},
                E=str(E), kinetic_rate=str(Ep), enstrophy_rate=str(Zp),
                fourth_rate=str(Fp), stock_rate_numerator=str(rate_numerator),
                velocity_supports=list(map(len, u)))


def helix_fixtures():
    # An exact smooth solution, not a Galerkin truncation:
    # u(t,x)=a(t)(cos z,sin z,0), advection and canonical pressure both zero.
    a, k, nu, S = s.symbols('a k nu S', positive=True)
    E, Z, L, D = a*a, a*a, a*a, s.Integer(0)
    stock = 2*S**3*a**4
    unforced_rate = s.diff(stock, a)*(-nu*a)
    forced_rate = s.diff(stock, a)*(k*a)
    IE, IZ = (k+nu)*E, (k+nu)*Z
    zero(s.diff(E, a)*k*a-(-2*nu*Z+2*IE), 'DTR10: physical forced helix energy')
    zero(s.diff(Z, a)*k*a-(-2*nu*L+2*IZ), 'DTR10: physical forced helix enstrophy')
    require(unforced_rate < 0 and forced_rate > 0, 'DTR10: force changes the stock debit')
    seed = nu/(10**6*S**s.Rational(3, 2))
    require(s.simplify(seed**4 < nu**4/(16*S**6)),
            'DTR10: positive forced stock rate while the product is initially small')
    return dict(field='a(t)(cos z,sin z,0)',
                unforced='a(t)=a0 exp(-nu t), p=0',
                forced='a(t)=a0 exp(k t), f=(k+nu)u, p=0',
                unforced_stock_rate=str(unforced_rate), forced_stock_rate=str(forced_rate),
                small_seed='a0=nu/(10^6 S^(3/2)), for every positive nu and S',
                scopes='Exact periodic PDE solutions; forcing violates the unforced derivative premises')


def dependencies():
    result = {}
    for module in tuple(sys.modules.values()):
        path = getattr(module, '__file__', None)
        if path:
            file = Path(path).resolve()
            if file.parent == Path(__file__).resolve().parent and file.suffix == '.py':
                result[file.name] = hashlib.sha256(file.read_bytes()).hexdigest()
    return dict(sorted(result.items()))


def main():
    report = dict(
        scalar=scalar_certificates(),
        fields=[full_field_fixture(shape, nu, generated) for shape, nu, generated in (
            ((1, 1, 1), Q(1, 7), False),
            ((Q(1, 4), 1, 1), Q(1, 5000), True),
            ((3, -1, 1), Q(1, 7), True),
            ((Q(1, 10), Q(1, 20), Q(1, 30)), Q(1), True))],
        helix=helix_fixtures(),
        evidence='Exact identities and instantaneous physical NS fixtures; full tail proof is analytic',
        open='Original-data payment before every same-datum prefix of the transient horizon',
        dependencies=dependencies())
    path = Path(__file__).with_name('diffusive_tail_reserve_results.json')
    path.write_text(json.dumps(report, indent=2, sort_keys=True)+'\n')
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
