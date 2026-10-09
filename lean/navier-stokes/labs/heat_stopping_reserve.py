#!/usr/bin/env python3
"""Selective heat payment preserves the original geometric onset.

The stopping value observes explicit heat evolution. Exact operators retain
its nonlinear and both-parent recharge; auxiliary cooling is not identified
with a nonlinear fluid history. The value construction and PDE transfer are
analytic, not a new Lean certificate or a full coupled-family payment.
"""
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys

import sympy as sym
import positive_head_reserve as ph

f, tr, ctr, old, rc, se = ph.f, ph.tr, ph.ctr, ph.old, ph.rc, ph.se
require = ph.require
ROOT = Path(__file__).resolve().parent
PINS = {
    'positive_head_reserve_results.json': 'c55e868ecf94ca5c6c13fe11f8f1c95327318e847c0addbd9ce1fc0b060d4ccc',
    'tracefree_thermal_reserve_results.json': '7fcff9436ebf014d21e231dde815d0e670da66812b5089e2890fe9fc48583f71',
    'original_head_birth_results.json': '7594420ddd75e1d861a70a082b60f7e3045784666c4bb594d2f89a9d2ca39263',
    'evolved_head_reversal_results.json': '1c201e63fb9564f5f6d3d08f974c7f3a3816b5a2157b7dd2355499301ec77dd4',
}


def inputs():
    records = {}
    for name, pin in PINS.items():
        path = ROOT/name
        require(hashlib.sha256(path.read_bytes()).hexdigest() == pin,
                'HSR1: accepted physical receipts retain their literal bytes')
        record = json.loads(path.read_text())
        source = ROOT/name.replace('_results.json', '.py')
        require(hashlib.sha256(source.read_bytes()).hexdigest() == record['source_sha256'],
                'HSR1: each accepted physical source is unchanged')
        for dependency, digest in record['dependencies_sha256'].items():
            require(Path(dependency).name == dependency
                    and hashlib.sha256((ROOT/dependency).read_bytes()).hexdigest() == digest,
                    'HSR1: complete mathematical inputs retain their accepted bytes')
        records[name] = record
    return records


def heat_fields(w):
    s = f.dot(w, w)
    b = f.add(old.pressure(w), f.scale(Q(1, 2), s))
    jac = f.jac(w)
    matrix = [[f.add(*(f.mul(jac[i][j], jac[k][j]) for j in range(3)))
               for k in range(3)] for i in range(3)]
    d = f.add(f.trace(matrix), f.scale(2, f.tensor_pressure(matrix)))
    return b, d


def variation(w, a):
    b, d = heat_fields(w)
    db = f.add(se.sp.old.pressure_cross(w, a), f.dot(w, a))
    jw, ja = f.jac(w), f.jac(a)
    dm = [[f.add(*(f.add(f.mul(jw[i][j], ja[k][j]),
                        f.mul(ja[i][j], jw[k][j])) for j in range(3)))
           for k in range(3)] for i in range(3)]
    dd = f.add(f.trace(dm), f.scale(2, f.tensor_pressure(dm)))
    return -6*(tr.pair(db, d)+tr.pair(b, dd))


def lap(w):
    return [f.lap(row) for row in w]


def derivative(w, j):
    return [f.diff(row, j) for row in w]


def commutator_checks():
    w = se.Series.vsum(f.fixture(), old.original(Q(3, 2), -1, Q(2, 5)))
    U = old.original(Q(2, 3), 0, Q(-3, 5))
    require(not rc.divergence(w) and not rc.divergence(U),
            'HSR2: complete cooling inputs are actual solenoidal fields')
    N = rc.bilinear(w, w)
    direct = se.Series.vsum(lap(N), se.Series.vscale(-1, rc.bilinear(lap(w), w)),
                           se.Series.vscale(-1, rc.bilinear(w, lap(w))))
    expected = se.Series.vsum(*(se.Series.vscale(2, rc.bilinear(derivative(w, j),
                                        derivative(w, j))) for j in range(3)))
    rc.equal_vectors(direct, expected,
                     'HSR2: cooling/nonlinearity commutator retains all generated outputs')
    require(any(direct), 'HSR2: cooling cannot be interchanged with complete nonlinear evolution')
    rows = []
    for a, b in [(U, w), (w, U)]:
        actual = se.Series.vsum(lap(rc.bilinear(a, b)),
                   se.Series.vscale(-1, rc.bilinear(lap(a), b)),
                   se.Series.vscale(-1, rc.bilinear(a, lap(b))))
        expected = se.Series.vsum(*(se.Series.vscale(2, rc.bilinear(derivative(a, j),
                                             derivative(b, j))) for j in range(3)))
        rc.equal_vectors(actual, expected,
                         'HSR2: each separate pressure-parent commutator is retained')
        require(any(actual), 'HSR2: both parent commutators are exercised')
        rows.append(dict(modes=len(set().union(*actual)),
                         squared_L2=str(tr.inner(actual, actual))))
    return dict(intrinsic_modes=len(set().union(*direct)),
        intrinsic_squared_L2=str(tr.inner(direct, direct)), both_parent_commutators=rows,
        exact_intrinsic='Delta N(w)-DN(w)[Delta w]=2 sum_j N(partial_j w)',
        exact_parent='Delta B(a,b)-B(Delta a,b)-B(a,Delta b)=2 sum_j B(partial_j a,partial_j b)',
        full_recharge='For a=N(w)+L_Uw, use E_s a; do not replace it by N(E_s w)+L_(E_s U)(E_s w).')


def variation_checks():
    w = se.Series.vsum(f.fixture(), old.original(Q(1, 3), Q(2, 5), Q(-3, 7)),
                      [{f.ORIGIN: f.QQ_I(20)}, {}, {}])
    U = old.original(Q(3, 2), 0, Q(-2, 3))
    b, _ = heat_fields(w)
    mean = tr.br.rational(b.get(f.ORIGIN, f.ZERO))
    rest = ph.scalar_size({k: z for k, z in b.items() if any(k)})
    require(mean > rest, 'HSR3: independent complete variation fixture has b>0')
    directions = [('heat', lap(w)), ('intrinsic', rc.bilinear(w, w)),
                  ('first_parent', rc.bilinear(U, w)),
                  ('second_parent', rc.bilinear(w, U))]
    rows = []
    def unclipped_heat(v):
        b, d = heat_fields(v)
        return -6*tr.pair(b, d)
    for name, a in directions:
        require(not rc.divergence(a) and all(f.ORIGIN not in row for row in a),
                'HSR3: each actual unforced direction preserves solenoidality and the periodic mean')
        samples = {j: unclipped_heat(se.Series.vsum(w, se.Series.vscale(j, a)))
                   for j in [-2, -1, 1, 2]}
        direct = (samples[-2]-8*samples[-1]+8*samples[1]-samples[2])/12
        expected = variation(w, a)
        require(direct == expected,
                'HSR3: full quartic polarization independently checks the '+name+' recharge')
        rows.append(dict(direction=name,derivative=str(expected),
                         modes=len(set().union(*a))))
    require(all(Q(row['derivative']) != 0 for row in rows if 'parent' in row['direction']),
            'HSR3: both physical parent variations remain nonzero')
    return rows


def stock_checks():
    Ds, Z, gradplus, nu = sym.symbols('Ds Z gradplus nu', nonnegative=True)
    C = sym.Rational(5, 2)*nu*(2*Ds+4*Z)-nu*(Ds/2+Z+6*gradplus)
    gradcap = sym.Rational(3, 2)*Z+sym.Rational(3, 8)*Ds
    require(sym.expand(C-sym.Rational(9, 4)*nu*Ds
                        -6*nu*(gradcap-gradplus)) == 0,
            'HSR4: the full clipped heat margin retains all gradient directions')
    epsilon = Q(1,256)
    db = 3*epsilon+Q(3,2)*epsilon**2
    dd = 6*epsilon+3*epsilon**2
    error = 6*(db+(Q(1,2)+db)*dd)
    require(error < Q(3,16),
            'HSR4: a uniform complete near-shear bound keeps every cooling horizon negative')
    x, B = sym.symbols('x B', real=True)
    F = sym.Rational(3,8)*B**4
    b = B**2*sym.cos(x)**2/2
    d = B**2*sym.sin(x)**2
    h = sym.integrate(-6*b*d, (x,0,2*sym.pi))/(2*sym.pi)
    require(sym.expand(h+sym.Rational(3,8)*B**4) == 0,
            'HSR4: original shear has an exact strictly favorable complete heat source')
    return dict(nonnegative_bound='0<=Vheat<=5F/2-Jplus; Jplus+Vheat<=5F/2',
        complete_heat='Vheat(E_a w)+integral_0^a h(E_s w)ds<=Vheat(w), h=Hplus/nu',
        original_shear_heat=str(h), original_shear_stock=str(F),
        near_shear_radius='||w-B cos(z)e1||_A1<=|B|/256, mean zero',
        near_shear_error=str(error), near_shear_margin='h(E_s w)<=-3 B^4 exp(-4s)/16',
        original_value='Vheat(B cos(z)e1)=0; Vheat remains0 on a common actual original short interval for each fixed finite A,B,C,nu.',
        favorable_intrinsic='On that interval the full original Iplus coefficient remains -607*A^2*B^6*C^2*t^5/5645376+O(t^6).',
        restriction='The interval depends on the full original datum. This does not pay subsequent nonlinear recharge or all horizons.')


def norm_prices(w):
    result = {}
    for name, weight in [('U',lambda k:1), ('G',lambda k:sum(abs(j) for j in k)),
                         ('D0',lambda k:sum(j*j for j in k)),
                         ('D1',lambda k:sum(j*j for j in k)*sum(abs(j) for j in k))]:
        result[name] = sum(Q(weight(k))*(abs(Q(str(z.x)))+abs(Q(str(z.y))))
                           for row in w for k,z in row.items())
    return result


def positive_cooling_value(records):
    # Recompute the complete accepted adverse datum, not a sampled selector.
    m,n,epsilon = 8,4096,Q(1,64)
    one={f.ORIGIN:f.QQ_I(1)}
    g=f.add(ctr.wave((1,0,0)),ctr.wave((2,0,0)))
    phi=ctr.power(f.scale(Q(1,2),f.add(one,ctr.wave((1,0,0)))),m)
    w=[f.scale(epsilon,f.mul(phi,ctr.wave((0,n,0)))),
       f.add(g,f.scale(-epsilon/n,f.mul(f.diff(phi,0),ctr.wave((0,n,0),True)))),{}]
    require(not rc.divergence(w),'HSR5: the positive cooling-value datum is fully solenoidal')
    b,d=heat_fields(w);b0=f.scale(Q(1,2),f.mul(g,g))
    delta=ph.scalar_size(f.add(b,f.scale(-1,b0)))
    squared=tr.pair(d,d);normd=ctr.bh.root(squared)
    require(normd**2>=squared,'HSR5: the complete heat-source square root is enclosed')
    lower=-6*tr.pair(b,d)-6*delta*normd
    accepted=records['positive_head_reserve_results.json']['actual_nonlocal_obstruction']
    require(lower==Q(accepted['positive_head_heat_lower']) and lower>Q(93869,100),
            'HSR5: complete physical fields replay the accepted clipped positive heat source')
    caps=norm_prices(w);U,G,D0,D1=[caps[k] for k in ['U','G','D0','D1']]
    a,c=3*U*D0+Q(3,2)*D0**2,6*G*D1+3*D1**2
    lipschitz=6*(a*3*G**2+(Q(3,2)*U**2+a)*c)
    horizon=min(Q(1),lower/(2*lipschitz))
    require(lipschitz*horizon<=lower/2,
            'HSR5: all complete cooling fields retain the positive source throughout one interval')
    value_lower=lower*horizon/2
    require(value_lower>0,'HSR5: the selective heat reserve is genuinely positive where required')
    return dict(datum=accepted['datum'],source_lower=str(lower),
        explicit_fourier_caps={k:str(v) for k,v in caps.items()},
        complete_heat_variation_lipschitz=str(lipschitz),cooling_horizon=str(horizon),
        positive_value_lower=str(value_lower),
        scope='An explicit finite original state has Vheat>0. Cooling is auxiliary viscosity, not its full nonlinear NS trajectory.')


def main():
    records=inputs()
    report=dict(complete_stock=stock_checks(),complete_commutators=commutator_checks(),
        independent_full_variations=variation_checks(),positive_cooling_value=positive_cooling_value(records),
        original_receipts_sha256=PINS,
        actual_recharge='Dini(S)+Dplus<=Iplus+Pplus+Vheat^circ(w;N(w)+L_Uw), S=Jplus+Vheat. The Clarke term is relative to the solenoidal physical space with the conserved periodic mean fixed, and retains complete joint cooling memory and both parents.',
        full_independent_family_closed=False,general_data_closed=False,
        trust='Exact full operators and rational bounds; stopping value, weak calculus, PDE transfer and actual-source inequality analytic, not newly Lean-certified.',
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    report['dependencies_sha256']=dict(sorted((p.name,hashlib.sha256(p.read_bytes()).hexdigest())
        for mod in tuple(sys.modules.values()) if (name:=getattr(mod,'__file__',None))
        and (p:=Path(name).resolve()).parent==ROOT and p!=Path(__file__).resolve()))
    Path(__file__).with_name('heat_stopping_reserve_results.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(status='Selective heat stopping reserve checks passed',
        near_shear_margin=report['complete_stock']['near_shear_margin'],
        intrinsic_commutator_modes=report['complete_commutators']['intrinsic_modes'],
        both_parent_commutators=report['complete_commutators']['both_parent_commutators'],
        positive_cooling_value_lower=report['positive_cooling_value']['positive_value_lower'],
        full_independent_family_closed=False,source_sha256=report['source_sha256']),indent=2),flush=True)


if __name__=='__main__':
    main()
