#!/usr/bin/env python3
"""Actual coherent-parent payment and the generated remainder's self-return.

Exact full Fourier operators check the relative NS equation, every pressure
leg, quartic diffusion and independent-amplitude Taylor coefficients. The
original-energy Wiener estimate, physical Bellman comparison, smooth local
transfer and continuation implication are analytic, not new Lean PDE
theorems. A finite payment of the remaining self-history is still open.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys

import sympy as sym
import coherent_memory_payment as cp

cc = cp.cc
f, rc, old, se = cc.f, cc.rc, cc.old, cc.se
require, add, scaled = cc.require, cc.add, cc.scaled
ROOT = Path(__file__).resolve().parent
MEMORY_PIN = '3d0e28b016801df53f8914499b3f66a88f820ca496c13253ed1e1fe5a2e8939d'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs():
    path = ROOT/'coherent_memory_payment_results.json'
    require(digest(path) == MEMORY_PIN,
            'PRP1: the accepted original memory receipt retains its bytes')
    record = json.loads(path.read_text())
    require(digest(ROOT/'coherent_memory_payment.py') == record['source_sha256'],
            'PRP1: the accepted physical memory source is unchanged')
    for name, pin in record['dependencies_sha256'].items():
        require(Path(name).name == name and digest(ROOT/name) == pin,
                'PRP1: every inherited mathematical source is unchanged')
    cp.inputs()


def axis_test(v):
    """The transverse, zero-mean axis projection of an arbitrary test."""
    return [{k:z for k,z in row.items()
             if sum(q != 0 for q in k) == 1 and k[i] == 0}
            for i, row in enumerate(v)]


def stress_source(a, b):
    stress = f.tensor(b, a)
    p = f.tensor_pressure(stress)
    return [f.scale(-1, f.add(*(f.diff(stress[i][j],j) for j in range(3)),
                             f.diff(p,i))) for i in range(3)]


def tensor_add(*matrices):
    return [[f.add(*(m[i][j] for m in matrices)) for j in range(3)]
            for i in range(3)]


def pairing(a, b):
    return sum(cc.ctr.pc.scalar_pair(x,y) for x,y in zip(a,b))


def receiver(r):
    return [f.mul(f.dot(r,r),row) for row in r]


def complete_balance():
    records = []
    base, perturb = cc.base_and_perturbation()
    cases = []
    for phase in [1, -1]:
        U = add(old.original(Q(3,2),0,Q(-2,3)),
                scaled(Q(2,5),f.fixture()))
        w = add(base,scaled(Q(phase,7),perturb),scaled(Q(phase,11),f.fixture()))
        cases.append(('joint_phase_'+str(phase),U,w))
    seed = f.fixture()
    w = add(base,scaled(Q(1,11),seed),
            scaled(Q(1,29),cc.mixed(rc.bilinear(seed,seed))))
    cases.append(('arbitrary_periodic_zero_reference',[{} for _ in range(3)],w))
    for name,U,w in cases:
        v, r = cc.axis(w), cc.mixed(w)
        K, u = add(U,v),add(U,w)
        for z in [U,w,v,r,K,u]:
            require(not rc.divergence(z) and all(f.ORIGIN not in a for a in z),
                    'PRP2: every complete physical state is incompressible and mean-zero')
        full = add(rc.bilinear(u,u),scaled(-1,rc.bilinear(U,U)))
        self_source = cc.mixed(rc.bilinear(r,r))
        cross = add(rc.bilinear(K,r),rc.bilinear(r,K))
        born = add(rc.bilinear(v,v),rc.bilinear(U,v),rc.bilinear(v,U))
        parents = cc.mixed(add(cross,born))
        rc.equal_vectors(cc.mixed(full),add(self_source,parents),
                         'PRP2: the actual remainder keeps both evolving parents and all generated modes')
        rc.equal_vectors(add(cross,born),add(stress_source(K,r),stress_source(r,K),
            stress_source(v,v),stress_source(U,v),stress_source(v,U)),
            'PRP2: full stress reconstruction retains every cross-pressure leg')
        psi = receiver(r)
        psi_m = add(psi,scaled(-1,axis_test(psi)))
        require(pairing(psi,cc.mixed(full)) == pairing(psi_m,full),
                'PRP2: the arbitrary cubic test retains the transverse axis projection')
        require(any(axis_test(psi)) and cc.axis(psi) != axis_test(psi),
                'PRP2: a non-solenoidal receiver cannot use a plain axis mask')
        solenoidal_test = rc.project(psi_m)
        stress = tensor_add(f.tensor(r,r),f.tensor(r,K),f.tensor(K,r),
                            f.tensor(v,v),f.tensor(v,U),f.tensor(U,v))
        by_parts = sum(cc.ctr.pc.scalar_pair(f.diff(solenoidal_test[i],j),stress[i][j])
                       for i in range(3) for j in range(3))
        require(by_parts == pairing(psi,cc.mixed(full)),
                'PRP2: the complete Leray pressure is retained in the gradient test')
        nu = Q(2,7)
        rt = add(scaled(nu,cc.hs.lap(r)),cc.mixed(full))
        square,F,radial,direction = old.quartic(r)
        Z = direction+radial/4
        D = nu*(radial/2+Z)
        require(not (pairing(psi,scaled(nu,cc.hs.lap(r)))+D) and D > 0,
                'PRP2: complete radial and direction diffusion give the exact quartic loss')
        own, coupled = pairing(psi,self_source),pairing(psi,parents)
        require(pairing(psi,rt)+D == own+coupled,
                'PRP2: the actual quartic derivative equals the full self and coupled works')
        adv = [f.scale(-1,f.adv(r,row)) for row in r]
        require(not pairing(psi,adv),
                'PRP2: self-transport cancels; self-pressure and projection return remain')
        if name == 'arbitrary_periodic_zero_reference':
            require(own and any(parents),
                    'PRP2: the zero-reference case exercises nonzero self-pressure and coherent feeding')
        records.append(dict(name=name,remainder_modes=cc.mode_count(r),
            complete_source_modes=cc.mode_count(cc.mixed(full)),quartic=str(F),
            complete_diffusion=str(D),projected_self_work=str(own),
            complete_parent_work=str(coupled),quartic_rate=str(pairing(psi,rt))))
    return records


def energy_prices():
    A, F, z, C, nu, M = sym.symbols('A F z C nu M', positive=True)
    # Each Young remainder is an exact nonnegative square; z=sqrt(Z_r).
    first = (sym.sqrt(nu)*z/2-6*C*A*sym.sqrt(F)/sym.sqrt(nu))**2
    second = (sym.sqrt(nu)*z/2-3*C*A**2*F**sym.Rational(1,4)/sym.sqrt(nu))**2
    require(sym.expand(first-(nu*z*z/4+36*C*C*A*A*F/nu
                -6*C*A*sym.sqrt(F)*z)) == 0,
            'PRP3: complete linear mixed stress uses one quarter of diffusion')
    require(sym.expand(second-(nu*z*z/4+9*C*C*A**4*sym.sqrt(F)/nu
                -3*C*A**2*F**sym.Rational(1,4)*z)) == 0,
            'PRP3: complete parent-parent source uses one quarter of diffusion')
    require(sym.expand((F+M**4)/(2*M*M)-sym.sqrt(F)
                -(sym.sqrt(F)-M*M)**2/(2*M*M)) == 0,
            'PRP3: the remaining quadratic cost uses an original kinetic scale')
    Er = sym.symbols('Er',positive=True)
    c = 144*C*C*A*A/nu+18*C*C*A**4/(nu*M*M)
    right = 36*C*C*A*A*4*Er/nu+9*C*C*A**4*(4*Er+M**4)/(2*nu*M*M)
    slack = sym.expand(c*(Er+M**4/4)-right)
    require(slack == 36*C*C*A*A*M**4/nu,
            'PRP3: one carried growth price pays both full parent stress bounds')
    x,y = sym.symbols('x y',nonnegative=True)
    require(sym.expand(2*(x*x+y*y)-(x+y)**2-(x-y)**2) == 0
            and sym.expand(8*(x**4+y**4)-(x+y)**4
                -(x-y)**2*(7*x*x+10*x*y+7*y*y)) == 0,
            'PRP3: complete time-price constants have nonnegative exact remainders')
    t = sym.symbols('t',real=True)
    e,s = sym.Function('e')(t),sym.Function('spent')(t)
    require(sym.simplify(sym.diff(sym.exp(-s)*(e+M**4/4),t)
            -sym.exp(-s)*(sym.diff(e,t)-sym.diff(s,t)*(e+M**4/4))) == 0,
            'PRP3: the physical discount keeps the entire spent original history')
    a,b,d = sym.symbols('spent0 spent1 spent2')
    require(sym.simplify(sym.exp(-(b-a))*sym.exp(-(d-b))-sym.exp(-(d-a))) == 0,
            'PRP3: compatible segments compose the same discount without fresh credit')
    return dict(wiener_channel='W0(v_j)^2<=2pi ||v_j||2||partial_j v_j||2',
        original_time_prices='integral Av^2<=6pi M sqrt(HQ/nu); integral Av^4<=36pi^2 M^2 Q/nu',
        parent_cap='Ubar=|A0|+|C0| for the actual triangular reference by its stochastic scalar maximum principle',
        complete_amplitude='A(t)=Av(t)+Ubar, Av=W0(v)',
        I2='12pi M sqrt(HQ/nu)+2H Ubar^2',
        I4='288pi^2 M^2 Q/nu+8H Ubar^4',
        fixed_multiplier='CP>=1 bounds Leray on L^(4/3) vector and matrix-column fields; C=4CP. Fixed periodic domain constant, not1 or a future norm.',
        growth='c(t)=144C^2 A(t)^2/nu+18C^2 A(t)^4/(nu M^2)',
        original_budget='B_H=144C^2 I2/nu+18C^2 I4/(nu M^2); 0<=spent(t)=integral c<=B_H',
        actual_balance='E_r prime+D_r=T_r+W_c; |W_c|<=D_r/2+c(t)(E_r+M^4/4)',
        physical_bellman='(beta(E_r+M^4/4)) prime+beta D_r/2<=beta T_r; beta=exp(-spent)',
        paid_scope='All retained-channel and known-parent legs are absorbed by this original finite growth budget and half diffusion; it is not an absolute original bound for integral W_c without the remaining self-payment.',
        open_payment='ONE original R_H and theta<1 must pay integral beta T_r<=R_H+theta integral beta D_r/2 before ALL same-datum prefixes',
        conditional_quartic='E_r(T)+M^4/4<=exp(B_H)(E_r(0)+M^4/4+max(R_H,0))',
        general_periodic_scope='The same complete coupled-growth bound applies to every smooth mean-zero periodic datum with U=0 and Ubar=0; r0 need not vanish. It does not pay the remaining purely mixed self-history.',
        zero_case='M=0 gives u=U=0 from the kinetic inequality; no division is used',
        quantifiers='Every independent finite original A0,B0,C0, nu>0 and H>0; also arbitrary smooth mean-zero periodic data with U=0. One original budget before all smooth prefixes, all interior times and all compatible seams.')


def stress_jets(initial, nu, order):
    values = [initial]
    for degree in range(order):
        terms = [scaled(nu,cc.hs.lap(values[degree]))]
        terms.extend(stress_source(values[j],values[degree-j]) for j in range(degree+1))
        values.append(scaled(Q(1,degree+1),add(*terms)))
    return values


def original_self_birth():
    ring = f.QQ_I.poly_ring('A','B','C','nu')
    A,B,C,nu = ring.gens
    U0 = add(scaled(A,old.original(1,0,0)),scaled(C,old.original(0,0,1)))
    u0 = add(U0,scaled(B,old.original(0,1,0)))
    u,U = old.coefficient_jets(u0,nu,5),old.coefficient_jets(U0,nu,5)
    for initial,jets in [(u0,u),(U0,U)]:
        for direct,independent in zip(jets,stress_jets(initial,nu,5)):
            rc.equal_vectors(direct,independent,
                'PRP4: independent complete stress and projected-advection recurrences agree')
    r = [cc.mixed(add(a,scaled(-1,b))) for a,b in zip(u,U)]
    require(all(not any(z) for z in r[:2]),
            'PRP4: the actual original generated remainder starts at degree two')
    series = se.Series(3);R = r[2:6]
    own_full = series.bilinear(R,R)
    own = [cc.mixed(z) for z in own_full]
    returned = [cc.axis(z) for z in own_full]
    square = series.dot(R,R)
    psi = [add(*([f.mul(square[j],a) for a in R[n-j]] for j in range(n+1)))
           for n in range(4)]
    coefficients = []
    ordinary = []
    returned_work = []
    for n in range(4):
        vals = [sum(pairing(psi[j],source[n-j]) for j in range(n+1))
                for source in [own,own_full,returned]]
        require(vals[0] == vals[1]-vals[2],
                'PRP4: ordinary self-pressure and channel return reconstruct the projected cost')
        coefficients.append(vals[0]);ordinary.append(vals[1]);returned_work.append(vals[2])
    common = A**6*B**6*C**6
    expected = common*f.QQ_I(Q(1537953176197,1126086072356044800))
    require(all(not z for z in coefficients[:3]) and coefficients[3] == expected,
            'PRP4: the complete original projected self-return has its positive degree-thirteen law')
    require(all(not z for z in ordinary[:3])
            and ordinary[3] == common*f.QQ_I(Q(1403078986747,1126086072356044800))
            and all(not z for z in returned_work[:3])
            and returned_work[3] == -common*f.QQ_I(Q(103,859963392)),
            'PRP4: genuine self-pressure is positive and the retained-channel return strengthens it')
    F0 = cc.ctr.pc.scalar_pair(square[0],square[0])
    D0 = -nu*pairing(psi[0],cc.hs.lap(R[0]))
    require(F0 == A**4*B**4*C**4*f.QQ_I(Q(5,6144))
            and D0 == A**4*B**4*C**4*nu*f.QQ_I(Q(5,2048)),
            'PRP4: complete diffusion starts five time degrees before self-renewal')
    show = lambda z:str(ring.to_sympy(ring.convert(z)))
    return dict(degrees=list(range(10,14)),projected=list(map(show,coefficients)),
        ordinary_pressure=list(map(show,ordinary)),axis_return=list(map(show,returned_work)),
        remainder_mode_counts=list(map(cc.mode_count,r)),quartic_t8=show(F0),diffusion_t8=show(D0),
        actual_local_law='T_r(t)=1537953176197 A^6 B^6 C^6 t^13/1126086072356044800+O(t^14), positive for each fixed nonzero A,B,C and nu>0 on a datum-specific interval',
        precise_failure='Permanent projected self-depletion is false. Diffusion dominates sufficiently early at fixed positive viscosity. Uniform smooth local bounds as nu tends to0 also refute a universal zero-allowance instantaneous subunit diffusion rule; finite signed history payment remains possible.',
        scope='Complete independent-parameter finite NS jets and analytic smooth local transfer. No spatial Galerkin truncation, arbitrary horizon, blowup, new fluid force or new Lean PDE theorem.')


def dependency_pins():
    return dict(sorted((p.name,digest(p)) for mod in tuple(sys.modules.values())
        if (name:=getattr(mod,'__file__',None)) and (p:=Path(name).resolve()).parent == ROOT
        and p != Path(__file__).resolve()))


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--out',type=Path,default=Path(__file__).with_name('projected_remainder_payment_results.json'))
    p.add_argument('--write',action='store_true')
    args = p.parse_args(); inputs()
    report = dict(status='Complete original coupled-growth budget and positive generated self-return',
        exact_balance=complete_balance(),original_prices=energy_prices(),
        original_self_birth=original_self_birth(),input_receipt_sha256=MEMORY_PIN,
        source_sha256=digest(Path(__file__)),full_independent_family_closed=False,
        general_data_closed=False,new_Lean_declarations=False,new_axioms=False,
        trust='Exact full operators and complete independent Taylor jets; original-energy/Wiener and multiplier estimates, Bellman comparison, smooth local transfer and continuation are analytic. Weighted remainder self-history payment remains open.')
    report['dependencies_sha256'] = dependency_pins()
    if args.write:
        args.out.write_text(json.dumps(report,indent=2)+'\n')
    else:
        require(json.loads(args.out.read_text()) == report,
                'PRP1--PRP4: every complete operator, parameter, original price and source pin replays')
    print(json.dumps(dict(status=report['status'],projected_t13=report['original_self_birth']['projected'][-1],
        original_coupled_growth_paid=True,remaining_self_history_paid=False,
        full_independent_family_closed=False),indent=2),flush=True)


if __name__ == '__main__':
    main()
