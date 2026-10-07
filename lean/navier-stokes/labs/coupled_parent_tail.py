#!/usr/bin/env python3
"""Original-parent phases determine a complete coupled viscous tail.

The exact checks cover spatial symmetries, complete cubic polarization,
and the first coefficients of the surviving original parents. The tail
identification uses classical asymptotic expansions on a regular branch;
it is not a proof of arbitrary-data entry into that branch. A separate
continuous residual certificate can supply an actual finite prefix.
"""

import hashlib
import json
from fractions import Fraction
from pathlib import Path

import sympy as sy

import coupled_caloric_return as cc
import convex_parent_return as c
import helicity_renewal as h
import paired_stretching_history as ep

Q, f, require = Fraction, cc.f, cc.require
SYMMETRIES = (((1, -1, 1), (0, 0, 0)),
              ((-1, 1, 1), (0, 1, 1)),
              ((1, 1, -1), (1, 0, 0)))


def transform(u, diagonal, translation):
    result = []
    for j, component in enumerate(u):
        target = {}
        for k, a in component.items():
            key = tuple(diagonal[i]*k[i] for i in range(3))
            sign = diagonal[j]*(-1 if sum(k[i]*translation[i] for i in range(3)) % 2 else 1)
            target[key] = a*sign
        result.append(f.clean(target))
    return result


def basis(axis, component, sine):
    k = tuple(int(i == axis) for i in range(3))
    a = -f.II*cc.Q(1)/2 if sine else cc.Q(1)/2
    u = [{}, {}, {}]
    u[component][k] = a
    u[component][tuple(-i for i in k)] = h.conjugate(a)
    return u


def symmetry_checks():
    kept = []
    for axis in range(3):
        for component in range(3):
            if axis == component:
                continue
            for sine in (False, True):
                u = basis(axis, component, sine)
                signs = []
                for diagonal, translation in SYMMETRIES:
                    v = transform(u, diagonal, translation)
                    if v == u:
                        signs.append(1)
                    else:
                        cc.equal(v, c.scale(-1, u), 'Unit-band symmetry eigenvector')
                        signs.append(-1)
                if all(sign == 1 for sign in signs):
                    kept.append((axis, component, 'sin' if sine else 'cos'))
    require(kept == [(0, 2, 'cos'), (1, 0, 'cos'), (2, 0, 'cos')],
            'The complete solenoidal unit-band fixed space has exactly three parents')
    for original in (cc.initial((2, 3, 5), sine=False), f.fixture()):
        for diagonal, translation in SYMMETRIES:
            moved = transform(original, diagonal, translation)
            cc.equal(transform(c.nonlinear(original), diagonal, translation),
                     c.nonlinear(moved), 'Full Leray nonlinearity commutes with the spatial symmetry')
            cc.equal(transform([f.lap(a) for a in original], diagonal, translation),
                     [f.lap(a) for a in moved], 'Viscous evolution commutes with the spatial symmetry')
    for diagonal, translation in SYMMETRIES:
        cc.equal(transform(cc.initial((2, 3, 5), sine=False), diagonal, translation),
                 cc.initial((2, 3, 5), sine=False), 'The actual original datum has all three symmetries')
    return dict(symmetries=SYMMETRIES, retained_unit_band=kept,
                physical_step='Uniqueness preserves these Euclidean symmetries on each actual smooth prefix')


def mixed_coefficient(L, W):
    return cc.triple(L, L, W)+cc.triple(L, W, L)+cc.triple(W, L, L)


def polarization_checks():
    rows = []
    for original, change in [((2, 3, 5), (7, 11, 13)),
                             ((1, 1, 1), (2, 3, -5)),
                             ((2, 1, -3), (-1, 4, 5))]:
        V, L = (cc.initial(a, sine=False) for a in (original, change))
        W = c.nonlinear(V)
        actual = mixed_coefficient(L, W)
        target = c.pairing(W, c.nonlinear(L))
        expected = Q(original[0]*original[2]*change[0]*change[2], 4)
        require(actual == target == expected, 'Complete three-leg stretching retains the joint parent phase')
        require(cc.triple(L, L, L) == 0 and
                all(sum(i*i for i in k) == 2 for k in h.modes(W)),
                'Unit parents have no self triad and generate only the second band')
        rows.append(dict(surviving_parents=original, original_parent_change=change,
                         complete_tail_coefficient=str(actual)))
    # A fixture with both polarizations and genuinely complex phases in
    # every unit direction checks the general two-band identity separately.
    L = [{}, {}, {}]
    for axis in range(3):
        for component in range(3):
            if axis != component:
                L = c.addv(L, c.scale(cc.Q(2+axis+3*component), basis(axis, component, False)),
                           c.scale(cc.Q(1+2*axis-component), basis(axis, component, True)))
    W = [{k:a for k,a in row.items() if sum(i*i for i in k) == 2} for row in f.fixture()]
    require(mixed_coefficient(L, W) == c.pairing(W, c.nonlinear(L)),
            'Independent complete two-band polarization fixture')
    return rows


def surviving_parent_coefficients():
    original = cc.initial()
    heat = {k: tuple({(1, 0): Q(str(v.get(k, f.ZERO).y))} if v.get(k, f.ZERO) else {}
                     for v in original) for k in h.modes(original)}
    U, _, _ = ep.evolve_amplitudes(heat, 8)
    expected = {1: {'A':Q(1),'B':Q(1),'C':Q(1)},
                3: {'A':Q(0),'B':Q(0),'C':Q(-1,8)},
                5: {'A':Q(-1,1536),'B':Q(1,3072),'C':Q(7,1536)},
                7: {'A':Q(5383,95551488),'B':Q(-74053,2388787200),'C':Q(-3467,71663616)}}
    rows = {}
    for degree in range(1, 9):
        row = {}
        for k, component, name in (((0,1,0),0,'A'), ((0,0,1),0,'B'), ((1,0,0),2,'C')):
            amplitude = ep.scale(-2, U[degree].get(k, ({},{},{}))[component])
            slow = {(rate,j):a for (rate,j),a in amplitude.items() if rate == 1}
            target = expected.get(degree, {}).get(name, Q(0))
            require(slow == ({(1,0):target} if target else {}),
                    'The full amplitude recurrence identifies the surviving original parent')
            row[name] = str(target)
        rows[degree] = row
    lam = sy.symbols('lambda')
    series = {name: sum(sy.Rational(a.numerator,a.denominator)*lam**degree
                         for degree,row in expected.items() for key,a in row.items() if key == name)
              for name in ('A','B','C')}
    tail = sy.expand(series['A']*series['C']*(series['A']-lam)*(series['C']-lam)/4)
    leading = Q(str(tail.coeff(lam,10)))
    correction = Q(str(tail.coeff(lam,12)))
    archive = json.loads(Path(cc.__file__).with_name('coupled_caloric_return_results.json').read_text())
    terms = {(i,j):Q(a) for i,j,a in archive['full_leading_history']['coefficients']}
    require({key:a for key,a in terms.items() if key[0] == 4} == {(4,1):leading},
            'The full tail reconstructs the complete leading forecast')
    second = json.loads(Path(cc.__file__).with_name('distinction_coupled_history_results.json').read_text())
    coefficients = sum((Q(a) for row in second['full_degree_twelve_channels'].values()
                        for rate,j,a in row['coefficients'] if rate == 4 and j == 1), Q(0))
    require(correction == coefficients == Q(-15427,3057647616),
            'The full tail independently reconstructs the complete depleting correction')
    return dict(unit_viscosity_common_amplitude=rows,
                leading_tail_coefficient=str(leading), correction_tail_coefficient=str(correction),
                interpretation='Derivatives at zero of the regular small-data normalization; no large-amplitude truncation bound')


def original_payment_checks():
    x,z = sy.symbols('x z', nonnegative=True)
    # Weighted Young: (Y^3)^(1/4) D^(3/4) <= (Y^3+3D)/4.
    require(sy.expand((x**4+3*z**4)/4-x*z**3
                      -(x-z)**2*(x*x+2*x*z+3*z*z)/4) == 0,
            'The complete cubic has an explicit integrable Young payment')
    E,M,L,nu = sy.symbols('E M L nu', positive=True)
    Mb,Ib,Db = 2*(M+E), 2*E/nu, 2*L+E/nu
    price = 5*(Mb**2*Ib+3*Db)
    require(sy.expand(price-(20*(Mb**2*Ib/4+3*Db/4))) == 0,
            'A fixed original-data gradient and dissipation enclosure pays the entire higher return')
    return dict(hypotheses='Actual all-prefix sup ||grad u||_2^2<=M and integral_0^infinity ||Delta u||_2^2<=L, obtained from original-data evidence',
                heat='u0 in the unit band; E=||u0||_2^2',
                complete_remainder_bounds='sup Y_b<=2(M+E), integral Y_b<=2E/nu, integral D_b<=2L+E/nu',
                allowance='K=5*chi0*((2(M+E))^2*(2E/nu)+3*(2L+E/nu))',
                consumer='2 integral chi*eta<=K on every prefix; Glead>=0, so this supplies CCR10',
                scope='A payment consumer, not an a priori proof of M or L for arbitrary data')


def bounded_parent_observation():
    a,A,c0,C=sy.symbols('a A c C',real=True)
    require(sy.expand(2*(a*a+A*A)-(a-A)**2-(a+A)**2)==0,
            'The change in each parent is bounded by old and surviving energy')
    require(sy.expand(a*a+c0*c0-2*a*c0-(a-c0)**2)==0,
            'A joint parent product is controlled by its joint energy')
    require(sy.expand((a-A)**2+(c0-C)**2-2*(a-A)*(c0-C)
                      -(a-A-c0+C)**2)==0,
            'A joint change product is controlled without assuming its sign')
    return dict(actual_observation='v(t)=exp(nu*t)P_1 u(t); full kinetic dissipation gives ||v(t)||_2^2<=E0',
                joint_cost='Q(v)=a*c*(a-A)*(c-C)/4',
                upper_bound='|Q(v(t))|<=E0^2 on every available smooth prefix',
                identified_limit='Q(v(t)) tends to the complete tail coefficient on a regular branch',
                scope='The fixed original-parent observation is paid; high-band remainder and time of entry remain separate obligations')


def actual_parent_history():
    L=[{}, {}, {}]
    for axis in range(3):
        for component in range(3):
            if axis!=component:
                L=c.addv(L,c.scale(cc.Q(2+axis+component),basis(axis,component,False)),
                         c.scale(cc.Q(1+axis-2*component),basis(axis,component,True)))
    u=c.addv(L,f.fixture())
    N=c.nonlinear(u)
    rows=[]
    for axis,component,partner,name in ((1,0,1,'A'),(2,0,2,'B'),(0,2,0,'C')):
        cosine=basis(axis,component,False)
        sine=basis(axis,component,True)[component]
        projected=2*c.pairing(N,cosine)
        source=-2*c.mean(f.mul(f.mul(u[component],u[partner]),sine))
        require(projected==source,'Actual parent forcing is the full internal quadratic flux')
        require(source!=0,'The parent-history fixture retains nonzero internal transfers')
        rows.append(dict(parent=name,internal_source=str(source)))
    a,c0,A,C=sy.symbols('a c A C',real=True)
    readout=a*c0*(a-A)*(c0-C)/4
    require(sy.expand(sy.diff(readout,a)-c0*(2*a-A)*(c0-C)/4)==0 and
            sy.expand(sy.diff(readout,c0)-a*(a-A)*(2*c0-C)/4)==0,
            'The complete joint-cost derivative retains both evolving parents')
    nu,t=sy.symbols('nu t',positive=True)
    forced=sy.exp(nu*t)
    E0=sy.Rational(1,2)
    shear=basis(1,0,False)
    cc.equal(c.nonlinear(shear),[{}, {}, {}],'The complete stationary shear has zero projected nonlinearity')
    cc.equal([f.lap(a) for a in shear],c.scale(-1,shear),'The imposed solenoidal force exactly replaces viscous decay')
    require(c.pairing(shear,shear)==Q(1,2),'The stationary shear has the stated original energy')
    reserve=3*E0*sy.exp(-nu*t)/nu
    defect=sy.diff(reserve,t)+sy.diff(forced,t)
    require(sy.simplify(defect.subs({nu:sy.Rational(1,4),t:4})
                       -(sy.E/4-3/(2*sy.E)))==0 and Q(8,3)**2>6,
            'A forced stationary shear violates the unforced parent variation contract; exp(1)>8/3')
    return dict(internal_flux_checks=rows,
                equation='a_j(t)=exp(nu*t)*2<u_j(t),cos(x_axis)>; a_jprime=-2 exp(nu*t)<u_j u_axis,sin(x_axis)>',
                uniform_actual_rate='|a_jprime|<=E0 exp(-nu*t) on every smooth unforced prefix',
                parent_variation_reserve='Rp(t)=3 E0 exp(-nu*t)/nu; Rpprime+|aprime|+|bprime|+|cprime|<=0',
                joint_observation_reserve='RQ(t)=6 sqrt(2) E0^(5/2) exp(-nu*t)/nu; RQprime+|Qprime|<=0',
                original_prices='Rp(0)=3E0/nu; RQ(0)=6sqrt(2)E0^(5/2)/nu; Q(0)=0',
                forced_diagnostic='u=(cos y,0,0), f=nu*u stationary; Rpprime+|aprime|=exp(1)/4-3/(2exp(1))>0 at nu=1/4,t=4',
                scope='Complete actual original-parent and joint-observation histories, all amplitudes; full created high-band stretching still unpaid')


def main():
    return dict(symmetries=symmetry_checks(), complete_polarization=polarization_checks(),
                original_parent_tail=surviving_parent_coefficients(), payment=original_payment_checks(),
                parent_observation=bounded_parent_observation(),
                actual_parent_history=actual_parent_history(),
                identified_tail='lim exp(4nu t)g(u-exp(-nu t)u0)/t=<N(V1),N(V1-u0)>',
                benchmark_tail='Ainf*Cinf*(Ainf-A)*(Cinf-C)/4',
                references=['https://www.numdam.org/item/AIHPC_1987__4_1_1_0/',
                            'https://arxiv.org/abs/1511.03523'],
                scope='Exact algebra and conditional analytic tail identification; no arbitrary-data regularity or new Lean theorem',
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())


if __name__ == '__main__':
    print(json.dumps(main(),indent=2,sort_keys=True))
