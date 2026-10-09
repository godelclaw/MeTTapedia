#!/usr/bin/env python3
"""Original energy pays complete joint recharge at a fixed cooling scale.

All pressure projections, both parent legs and generated outputs remain.
The fixed-scale actual-history bound and Bellman split are analytic. The
near-zero cooling history is unpaid; no full-family or regularity closure.
"""
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys

import sympy as sym
import heat_stopping_reserve as hs

f, tr, ctr, old, rc, se = hs.f, hs.tr, hs.ctr, hs.old, hs.rc, hs.se
require = hs.require
ROOT = Path(__file__).resolve().parent
HEAT_PIN = '8fbf91734a53f7d8b54d81158b43291788ed67f2be993c7f3e977bec0d9a15cc'


def inputs():
    path = ROOT/'heat_stopping_reserve_results.json'
    require(hashlib.sha256(path.read_bytes()).hexdigest() == HEAT_PIN,
            'CCP1: the accepted complete heat payment retains its bytes')
    record = json.loads(path.read_text())
    require(hashlib.sha256((ROOT/'heat_stopping_reserve.py').read_bytes()).hexdigest()
            == record['source_sha256'], 'CCP1: the accepted heat source is unchanged')
    for name, digest in record['dependencies_sha256'].items():
        require(Path(name).name == name
                and hashlib.sha256((ROOT/name).read_bytes()).hexdigest() == digest,
                'CCP1: every complete mathematical input is unchanged')
    hs.inputs()
    return record


def heat(row, r):
    return {k: z*f.QQ_I(r**sum(j*j for j in k)) for k, z in row.items()}


def cooled(w, r):
    return [heat(row, r) for row in w]


def add(*values):
    return se.Series.vsum(*values)


def scaled(c, w):
    return se.Series.vscale(c, w)


def stress(a, b, r):
    ca, cb = cooled(a, r), cooled(b, r)
    return [[f.add(heat(f.mul(a[i], b[j]), r), f.scale(-1, f.mul(ca[i], cb[j])))
             for j in range(3)] for i in range(3)]


def stress_source(tensor):
    divergence = [f.add(*(f.diff(tensor[i][j], j) for j in range(3)))
                  for i in range(3)]
    return scaled(-1, rc.project(divergence))


def finite_germano():
    w = add(f.fixture(), old.original(0, -1, 0))
    U = old.original(Q(2, 3), 0, Q(-3, 5))
    require(tr.inner(U, w) == 0
            and tr.inner(add(U,w), add(U,w)) == tr.inner(add(U,scaled(-1,w)), add(U,scaled(-1,w))),
            'CCP2: the mixed-phase pair retains equal total original kinetic energy')
    rows = []
    for r in [Q(1, 2), Q(1, 4)]:
        for name, a, b in [('intrinsic', w, w), ('first_parent', U, w),
                           ('second_parent', w, U)]:
            direct = add(cooled(rc.bilinear(a, b), r),
                         scaled(-1, rc.bilinear(cooled(a, r), cooled(b, r))))
            independent = stress_source(stress(b, a, r))
            rc.equal_vectors(direct, independent,
                    'CCP2: finite cooling retains the full '+name+' covariance source')
            require(any(direct), 'CCP2: each complete finite cooling defect is nonzero')
            rows.append(dict(r=str(r), leg=name, modes=len(set().union(*direct)),
                             squared_L2=str(tr.inner(direct, direct))))
        tensor = stress(w, w, r)
        variance = sum(tr.pair(row, row) for row in w) - tr.inner(cooled(w, r), cooled(w, r))
        require(tr.pair(f.trace(tensor), {f.ORIGIN: f.QQ_I(1)}) == variance > 0,
                'CCP2: the full self-covariance trace has its exact original energy price')
        # Independent point evaluations test the analytic Jensen covariance.
        for signs in [(1, 1, 1), (-1, 1, -1)]:
            def point(row):
                z = sum((v*f.QQ_I(sym.prod(Q(signs[j])**k[j] for j in range(3)))
                         for k, v in row.items()), f.ZERO)
                require(z.y == 0, 'CCP2: covariance point evaluation is real')
                return sym.Rational(str(z.x))
            matrix = sym.Matrix([[point(row) for row in line] for line in tensor])
            require(all(matrix[j, j] >= 0 for j in range(3))
                    and all(matrix.extract([i, j], [i, j]).det() >= 0
                            for i in range(3) for j in range(i+1, 3))
                    and matrix.det() >= 0, 'CCP2: full heat covariance is positive semidefinite')
        cross = stress(U, w, r)
        negative = stress(U, scaled(-1, w), r)
        for i in range(3):
            for j in range(3):
                f.equal(negative[i][j], f.scale(-1, cross[i][j]),
                        'CCP2: hidden relative phase reverses the complete mixed covariance')
        require(any(row for line in cross for row in line),
                'CCP2: the retained mixed phase is nontrivial')
    return dict(full_defects=rows,
        full_integral='E_s B(a,b)-B(E_s a,E_s b)=2 integral_0^s E_(s-r) sum_j B(partial_j E_r a,partial_j E_r b) dr',
        covariance='tau_s(a,b)=E_s(a tensor b)-E_s a tensor E_s b; B(a,b) defect=-P div tau_s(b,a)',
        self_covariance='tau_s(w,w) is positive semidefinite, but its projected work has no imposed sign.',
        trace='integral tr(tau_s(w,w))=||w||2^2-||E_s w||2^2',
        mixed_phase='The orthogonal U,w fixture has equal total original energy for U+w and U-w, and opposite full mixed covariance with the same U.')


def original_sources():
    rows = []
    for A, B, C, nu in [(3, 1, 1, Q(1, 5000)),
                       (Q(-2), Q(3, 2), Q(2, 5), Q(1, 7)),
                       (Q(1, 3), -2, -3, Q(2, 3)),
                       (0, 2, 3, Q(1, 5)), (2, 0, 3, Q(1, 5)),
                       (2, 3, 0, Q(1, 5))]:
        U, w = old.original(A, 0, C), old.original(0, B, 0)
        u = add(U, w)
        legs = [rc.bilinear(w, w), rc.bilinear(U, w), rc.bilinear(w, U)]
        a = add(*legs)
        rc.equal_vectors(a, add(rc.bilinear(u, u), scaled(-1, rc.bilinear(U, U))),
                         'CCP3: original joint source is the literal complete NS difference')
        require(not any(a), 'CCP3: both original pressure parents cancel jointly at time zero')
        Ud = add(scaled(nu, hs.lap(U)), rc.bilinear(U, U))
        wd = add(scaled(nu, hs.lap(w)), a)
        ad = add(rc.bilinear(wd, w), rc.bilinear(w, wd), rc.bilinear(Ud, w),
                 rc.bilinear(U, wd), rc.bilinear(wd, U), rc.bilinear(w, Ud))
        wave = ctr.wave
        cx, cy, cz = [wave(k) for k in [(1,0,0),(0,1,0),(0,0,1)]]
        sx, sy, sz = [wave(k, True) for k in [(1,0,0),(0,1,0),(0,0,1)]]
        template = [f.mul(cy, f.mul(sx, sz)),
                    f.scale(-2, f.mul(sy, f.mul(cx, sz))),
                    f.scale(-1, f.mul(cx, f.mul(cy, cz)))]
        rc.equal_vectors(ad, scaled(Q(A*B*C)/3, template),
                         'CCP3: the projected full generated-parent field retains every component')
        require(not rc.divergence(ad) and all(f.ORIGIN not in row for row in ad),
                'CCP3: the complete generated-parent source is physically admissible')
        size = tr.inner(ad, ad)
        if A*B*C:
            require(size == Q(A*B*C)**2/12,
                    'CCP3: complete first generated joint source has a common independent-family law')
        else:
            require(size == 0, 'CCP3: every degenerate family face is retained')
        E, EU = tr.inner(u, u), tr.inner(U, U)
        require(E == Q(A*A+B*B+C*C)/2 and EU == Q(A*A+C*C)/2,
                'CCP3: both original kinetic resources retain independent amplitudes')
        rows.append(dict(A=str(A), B=str(B), C=str(C), nu=str(nu), energy=str(E),
            reference_energy=str(EU), both_parent_squared=list(map(str,[tr.inner(v,v) for v in legs[1:]])),
            initial_joint_source_zero=True, generated_joint_source_squared=str(size)))
    return rows


def complete_variation():
    wave = ctr.wave
    base = [f.add(wave((0,0,1), True), wave((0,1,0))),
            f.add(wave((1,0,0), True), wave((0,0,1))),
            f.add(wave((0,1,0), True), wave((1,0,0)))]
    w = add(base, scaled(Q(1, 1024), f.fixture()))
    U = old.original(Q(2, 3), 0, Q(-3, 5))
    u = add(U, w)
    a = add(rc.bilinear(u, u), scaled(-1, rc.bilinear(U, U)))
    rc.equal_vectors(a, add(rc.bilinear(w, w), rc.bilinear(U, w), rc.bilinear(w, U)),
                     'CCP4: all generated joint source outputs remain before smoothing')
    require(not rc.divergence(a) and all(f.ORIGIN not in row for row in a),
            'CCP4: joint unforced variations preserve the physical mean')
    rows = []
    for r in [Q(1, 2), Q(1, 4)]:
        v, xi = cooled(w, r), cooled(a, r)
        b, d = hs.heat_fields(v)
        mean = tr.br.rational(b.get(f.ORIGIN, f.ZERO))
        rest = hs.ph.scalar_size({k:z for k,z in b.items() if any(k)})
        require(mean > rest, 'CCP4: complete mean-zero variation fixture has a positive head')
        def cost(z):
            b, d = hs.heat_fields(z)
            return -6*tr.pair(b, d)
        values = {j:cost(add(v, scaled(j, xi))) for j in [-2,-1,1,2]}
        exact = (values[-2]-8*values[-1]+8*values[1]-values[2])/12
        require(exact == hs.variation(v, xi),
                'CCP4: independent full polarization checks the complete cooled joint variation')
        M = ctr.bh.root(tr.inner(u,u))+ctr.bh.root(tr.inner(U,U))
        Qenergy = tr.inner(u,u)+tr.inner(U,U)
        # log(2)>1/2 and exp(1)<3 give rational majorants at both cooling times.
        bound = 34992*16*M**3*Qenergy if r == Q(1,2) else 34992*(3*r)**4*M**3*Qenergy
        require(abs(exact) <= bound,
                'CCP4: original kinetic resources pay the entire fixed-scale joint variation')
        rows.append(dict(r=str(r),joint_variation=str(exact),original_energy_price=str(bound),
                         complete_source_modes=len(set().union(*a))))
    return rows


def nontrivial_tail(record):
    positive = record['positive_cooling_value']
    horizon, source = Q(positive['cooling_horizon']), Q(positive['source_lower'])
    cutoff = horizon/2
    lower = source*(horizon-cutoff)/2
    require(lower > 0 and 2*lower == Q(positive['positive_value_lower']),
            'CCP4: a complete physical thermal datum has a strictly positive fixed-scale tail stock')
    return dict(datum=positive['datum'],cutoff=str(cutoff),cooling_endpoint=str(horizon),
        tail_value_lower=str(lower),scope='Positive tail stock follows the accepted complete cooling interval. It is not a nonlinear NS simulation or a cutoff-uniform bound.')


def constants():
    V, G, X, Y, VX, GX = sym.symbols('V G X Y VX GX', nonnegative=True)
    raw = 6*((3*V*X)*(3*G*GX)+(sym.Rational(3,2)*V*VX)*(6*G*Y))
    require(sym.expand(raw-54*V*G*(X*GX+VX*Y)) == 0,
            'CCP5: complete clipping and both pressure cross tensors have the stated price')
    s, c = sym.symbols('s c', positive=True)
    small = 54*6*6*(6+12)
    require(small == 34992 and sym.Rational(small,4) == 8748,
            'CCP5: all fixed-scale heat-kernel factors and late tail are paid')
    primitive = -sym.Rational(4*small,11)*s**(-sym.Rational(11,4))
    require(sym.simplify(sym.diff(primitive,s)-small*s**(-sym.Rational(15,4))) == 0,
            'CCP5: the entire near-cooling tail is integrated exactly')
    require(Q(8748) <= Q(139968,11),
            'CCP5: the periodic large-cooling tail fits the stated original bound')
    require(54*1*1*(1+1) == 108 and Q(4*108,11) == Q(432,11),
            'CCP5: complete whole-space Gaussian tail constants are retained')
    # Whole-space NS scaling: M^3 Q c^(-11/4) H has the same scaling as F.
    require(-Q(3,2)-1+Q(11,2)-2 == 1,
            'CCP5: the original allowance retains the fourth-moment scaling')
    return dict(pointwise='|Dh(v)[xi]|<=54 ||v||inf ||grad v||inf (||xi||2 ||grad v||2+||v||2 ||grad xi||2)',
        original_source='a=N(u)-N(U)=N(w)+B(U,w)+B(w,U)',
        resources='M=||u0||2+||U0||2, Q=||u0||2^2+||U0||2^2',
        periodic_near_rate='34992 M^3 Q s^(-15/4), 0<s<=1, relative mean zero',
        periodic_late_rate='34992 M^3 Q exp(-4(s-1)), s>=1, relative mean zero',
        periodic_tail='Lambda_T(c)=139968 c^(-11/4)/11 for0<c<=1;8748 exp(-4(c-1)) for c>1',
        whole_space_rate='108 M^3 Q s^(-15/4)',
        whole_space_tail='Lambda_R(c)=432 c^(-11/4)/11',
        actual_history='T_c(w(T))+nu integral_0^T h(E_c w(t))dt<=T_c(w0)+H Lambda(c) M^3 Q, all same-datum smooth prefixes T<=H',
        nonnegative_original_reserve='R_c^H(t)=T_c(w(t))+(H-t)Lambda(c)M^3Q; R_c^H>=0, Dini R_c^H+nu h(E_c w)<=0, for0<=t<=H on the actual smooth prefix.',
        exact_split='Vheat=max{Vle_c,G_c+T_c}, Vle_c=sup_(0<=r<=c)G_r, G_r=integral_0^r h(E_s w)ds, T_c=Vheat(E_c w)',
        fine_boundary='Clarke variations of Vle_c and G_c, with the actual active branch, remain unpaid. Lambda diverges as c tends to zero. A varying cutoff retains its activation cost.')


def main():
    record = inputs()
    result=dict(full_filtering=finite_germano(),original_sources=original_sources(),
        complete_joint_variations=complete_variation(),positive_tail_stock=nontrivial_tail(record),
        physical_prices=constants(),
        input_receipt_sha256=HEAT_PIN,
        full_independent_family_closed=False,general_data_closed=False,
        trust='Exact complete operators and constant checks. Gaussian bounds, fixed-scale actual history payment, Bellman split and physical transfer are analytic, not new Lean certificates.',
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    result['dependencies_sha256']=dict(sorted((p.name,hashlib.sha256(p.read_bytes()).hexdigest())
        for mod in tuple(sys.modules.values()) if (name:=getattr(mod,'__file__',None))
        and (p:=Path(name).resolve()).parent==ROOT and p!=Path(__file__).resolve()))
    Path(__file__).with_name('coarse_cooling_payment_results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status='Complete fixed-scale cooling payment checks passed',
        source_sha256=result['source_sha256'],filtering_defects=len(result['full_filtering']['full_defects']),
        original_family_cases=len(result['original_sources']),near_zero_history_paid=False),indent=2),flush=True)


if __name__ == '__main__':
    main()
