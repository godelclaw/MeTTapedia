#!/usr/bin/env python3
"""One original allowance pays the complete transverse channel return.

Full Fourier operators retain the averaged stress, cubic receiver and
canonical pressure. Original kinetic dissipation and weighted quartic
diffusion give the analytic all-prefix payment. The remaining ordinary
three-dimensional self-pressure history is open. These exact checks are
not new Lean PDE theorems and do not run a numerical NS evolution.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys

import sympy as sym
import projected_remainder_payment as pr

cc, f, rc, old = pr.cc, pr.f, pr.rc, pr.old
require, add, scaled, pair = pr.require, pr.add, pr.scaled, pr.pairing
ROOT = Path(__file__).resolve().parent
REMAINDER_PIN = '611bcf73cd6197a9fd0093c88fb6560fae6a0f018dce7426c53339ff1352b59b'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs():
    path = ROOT/'projected_remainder_payment_results.json'
    require(digest(path) == REMAINDER_PIN,
            'ARP1: the accepted complete coupling and self-return receipt is unchanged')
    record = json.loads(path.read_text())
    require(digest(ROOT/'projected_remainder_payment.py') == record['source_sha256'],
            'ARP1: the accepted actual remainder source is unchanged')
    for name, pin in record['dependencies_sha256'].items():
        require(Path(name).name == name and digest(ROOT/name) == pin,
                'ARP1: all complete mathematical dependencies retain their bytes')
    pr.inputs()
    return record


def channel(v, j):
    return cc.axis(pr.axis_test(v), j)


def conditional_profile(v, j):
    """Transverse conditional average, retaining its constant mode."""
    return [{k:z for k,z in row.items()
             if all(k[d] == 0 for d in range(3) if d != j)}
            if i != j else {} for i,row in enumerate(v)]


def complete_profiles(r):
    psi = pr.receiver(r)
    N = rc.bilinear(r,r)
    works, records = [], []
    for j in range(3):
        stress = [f.mul(r[i],r[j]) for i in range(3)]
        S = conditional_profile(stress,j)
        q = conditional_profile(psi,j)
        rc.equal_vectors([f.diff(a,j) for a in S],
                         [f.diff(a,j) for a in channel(stress,j)],
                'ARP2: retaining the conditional stress mean leaves its full source unchanged')
        source = scaled(-1,[f.diff(a,j) for a in S])
        rc.equal_vectors(cc.axis(N,j),source,
                'ARP2: full canonical pressure gives the entire transverse channel source')
        work = pair([f.diff(a,j) for a in q],S)
        require(work == pair(psi,cc.axis(N,j)),
                'ARP2: complete averaged receiver and stress preserve joint channel work')
        records.append(dict(axis=j,stress_modes=cc.mode_count(S),receiver_modes=cc.mode_count(q),
                            retained_stress_mean=any(f.ORIGIN in row for row in S),
                            complete_work=str(work)))
        works.append(work)
    total = pair(psi,cc.axis(N))
    require(total == sum(works),
            'ARP2: the three exact channel pairs reconstruct the complete return')
    ordinary = pair(psi,N)
    p = old.pressure(r)
    gradient_pressure = scaled(-1,f.grad(p))
    require(ordinary == pair(psi,gradient_pressure),
            'ARP2: self-transport cancels; ordinary pressure remains explicit')
    require(ordinary-total == pair(psi,cc.mixed(N)),
            'ARP2: actual projected self-work retains ordinary pressure minus all channel returns')
    return dict(channels=records,complete_axis_return=str(total),ordinary_pressure=str(ordinary),
                projected_self_work=str(ordinary-total))


def physical_profiles():
    seed = f.fixture()
    r = add(cc.mixed(seed),scaled(Q(1,29),cc.mixed(rc.bilinear(seed,seed))))
    rows = []
    for phase in [1,-1]:
        v = scaled(phase,r)
        require(all(row.get(tuple(-d for d in k),0)
                    == f.QQ_I(f.QQ_I.convert(z).x,-f.QQ_I.convert(z).y)
                    for row in v for k,z in row.items()),
                'ARP2: every complete physical fixture has Hermitian reality')
        require(not rc.divergence(v) and not any(pr.axis_test(v))
                and all(f.ORIGIN not in row for row in v),
                'ARP2: complete test fields are actual admissible purely mixed periodic data')
        row = complete_profiles(v)
        require(Q(row['complete_axis_return']) != 0 and Q(row['ordinary_pressure']) != 0,
                'ARP2: the complete stress and pressure costs are both exercised')
        require(any(v['retained_stress_mean'] for v in row['channels']),
                'ARP2: the conditional stress retains the mean used by its analytic L1 bound')
        row.update(phase=phase,energy=str(cc.tr.inner(v,v)),modes=cc.mode_count(v))
        rows.append(row)
    require(rows[0]['energy'] == rows[1]['energy']
            and Q(rows[0]['complete_axis_return']) == -Q(rows[1]['complete_axis_return'])
            and Q(rows[0]['ordinary_pressure']) == -Q(rows[1]['ordinary_pressure']),
            'ARP2: a phase-independent payment permits both actual initial transfer directions')
    return rows


def exact_prices():
    rv = sym.Matrix(sym.symbols('r1:4',real=True))
    hv = sym.Matrix(sym.symbols('h1:4',real=True))
    s = rv.dot(rv);dpsi = s*hv+2*rv.dot(hv)*rv
    gap = 9*s*s*hv.dot(hv)-dpsi.dot(dpsi)
    wedge = sum((rv[i]*hv[j]-rv[j]*hv[i])**2 for i in range(3) for j in range(i+1,3))
    require(sym.expand(gap-8*s*wedge) == 0,
            'ARP3: the complete cubic receiver Jacobian has its sharp positive norm remainder')
    for j in range(3):
        dS = rv[j]*hv+hv[j]*rv
        slack = 2*(s-rv[j]**2)*hv.dot(hv)+2*s*(hv.dot(hv)-hv[j]**2)
        slack += (rv[j]*hv-hv[j]*rv).dot(rv[j]*hv-hv[j]*rv)
        require(sym.expand(4*s*hv.dot(hv)-dS.dot(dS)-slack) == 0,
                'ARP3: every full stress-column derivative has a nonnegative exact norm remainder')
    M,G,z,nu,eps = sym.symbols('M G z nu epsilon',positive=True)
    a = 3*sym.sqrt(3)*M**3;b = 12*sym.pi*M*M*G
    young = (sym.sqrt(eps*nu/2)*z-a/sym.sqrt(2*eps*nu))**2
    young += (sym.sqrt(eps*nu/2)*z-b/sym.sqrt(2*eps*nu))**2
    ell = 27*M**6/(2*eps*nu)+72*sym.pi**2*M**4*G**2/(eps*nu)
    require(sym.expand(young-(eps*nu*z*z+ell-(a+b)*z)) == 0,
            'ARP3: all channel work fits the stated diffusion fraction and original price')
    H,Q0 = sym.symbols('H Q0',positive=True)
    Lambda = 27*H*M**6/(2*eps*nu)+72*sym.pi**2*M**4*Q0/(eps*nu**2)
    require(sym.simplify(H*ell.subs(G,0)
             +(ell-ell.subs(G,0)).subs(G**2,Q0/(H*nu))*H-Lambda) == 0,
            'ARP3: the whole actual gradient history is paid from original two-fluid dissipation')
    require(sym.simplify(Lambda.subs(eps,sym.Rational(1,4))
             -(54*H*M**6/nu+288*sym.pi**2*M**4*Q0/nu**2)) == 0,
            'ARP3: the quarter-diffusion special case retains the complete price')
    L,a0,a1,a2 = sym.symbols('Lambda bill0 bill1 bill2')
    require(sym.expand((L-a0)-(L-a2)-((a1-a0)+(a2-a1))) == 0,
            'ARP3: compatible history seams retain the same original spent return bank')
    return dict(profiles='q_j=P_j A_j(|r|^2r); S_j=P_j A_j[(r tensor r)e_j], including their means; QPi=sum_j<partial_j q_j,S_j>',
        normalized_circle='||S_j||infinity<=||S_j||1+2pi||partial_j S_j||1',
        complete_stress='||S_j||1<=M^2; ||partial_j S_j||1<=2M G_j; ||S_j||infinity<=M^2+4pi M G_j',
        complete_receiver='||partial_j q_j||1<=3M sqrt(Z_j), Z_j=integral |r|^2|partial_jr|^2',
        full_return='abs QPi<=3sqrt(3)M^3sqrt(Z)+12piM^2 G sqrt(Z)',
        pointwise_payment='abs QPi<=epsilon D_r+ell_epsilon(t)',
        running_price='ell_epsilon=27M^6/(2epsilon nu)+72pi^2 M^4||grad r||2^2/(epsilon nu)',
        original_allowance='Lambda_epsilon,H=27H M^6/(2epsilon nu)+72pi^2 M^4 Q/(epsilon nu^2)',
        actual_gradient_resource='integral_0^T||grad r||2^2<=Q/nu on ALL common same-datum smooth prefixes T<=H',
        weighted_payment='integral beta absQPi<=epsilon integral betaD_r+Lambda_epsilon,H, 0<epsilon<1/2 fixed before the unknown future',
        nonnegative_original_bank='R_Pi(t)=Lambda_epsilon,H-integral_0^t beta ell_epsilon>=0; R_Pi prime=-beta ell_epsilon',
        complete_balance='[beta(E_r+kappa)+R_Pi] prime+(1/2-epsilon)betaD_r<=beta P_r; P_r=<|r|^2r,N(r)> is ordinary canonical self-pressure',
        conditional_remaining='ONE finite original R_H and 0<=theta<1 must pay integral betaP_r<=R_H+theta(1/2-epsilon)integral betaD_r',
        conditional_quartic='E_r(T)+kappa<=exp(B_H)[E_r0+kappa+Lambda_epsilon,H+max(R_H,0)]',
        scope='All finite independent coupled-family amplitudes and arbitrary smooth mean-zero periodic data with U=0. Original c,beta,H,M,Q and complete actual states are carried; the ordinary self-history remains OPEN.',
        whole_space='No localized or moving-projector transfer is claimed; their boundary and activation costs remain charged.')


def original_channel_birth():
    ring = f.QQ_I.poly_ring('A','B','C','nu');A,B,C,nu = ring.gens
    U0 = add(scaled(A,old.original(1,0,0)),scaled(C,old.original(0,0,1)))
    u0 = add(U0,scaled(B,old.original(0,1,0)))
    u,U = old.coefficient_jets(u0,nu,5),old.coefficient_jets(U0,nu,5)
    R = [cc.mixed(add(a,scaled(-1,b))) for a,b in zip(u,U)][2:6]
    ser = pr.se.Series(3);sq = ser.dot(R,R)
    psi = [add(*([f.mul(sq[j],a) for a in R[n-j]] for j in range(n+1)))
           for n in range(4)]
    N = ser.bilinear(R,R)
    works, conditional, ordinary = [], [], []
    for n in range(4):
        direct = sum(pair(psi[k],cc.axis(N[n-k])) for k in range(n+1))
        ordinary.append(sum(pair(psi[k],N[n-k]) for k in range(n+1)))
        value = 0
        for j in range(3):
            S = [conditional_profile(add(*([f.mul(R[k][i],R[d-k][j]) for i in range(3)]
                    for k in range(d+1))),j) for d in range(4)]
            qs = [conditional_profile(v,j) for v in psi]
            value += sum(pair([f.diff(a,j) for a in qs[k]],S[n-k]) for k in range(n+1))
        require(value == direct,
                'ARP4: complete conditional stress and original NS jets give the same actual return')
        works.append(direct);conditional.append(value)
    require(all(not z for z in works[:3])
            and works[3] == -A**6*B**6*C**6*f.QQ_I(Q(103,859963392)),
            'ARP4: the actual original later channel bill has its unchanged independent-amplitude law')
    require(all(not z for z in ordinary[:3]) and ordinary[3]
            == A**6*B**6*C**6*f.QQ_I(Q(1403078986747,1126086072356044800)),
            'ARP4: the unpaid positive ordinary pressure return is reproduced from full actual NS jets')
    show = lambda v:str(ring.to_sympy(ring.convert(v)))
    return dict(degrees=list(range(10,14)),axis_return=list(map(show,works)),
        conditional_joint_return=list(map(show,conditional)),
        ordinary_pressure=list(map(show,ordinary)),
        trust='Full actual NS Taylor recurrence with all spatial outputs; smooth local transfer analytic. The finite all-prefix bank pays the channel return, not the positive ordinary pressure return.')


def dependency_pins():
    return dict(sorted((p.name,digest(p)) for mod in tuple(sys.modules.values())
        if (name:=getattr(mod,'__file__',None)) and (p:=Path(name).resolve()).parent == ROOT
        and p != Path(__file__).resolve()))


def main():
    p = argparse.ArgumentParser();p.add_argument('--write',action='store_true')
    p.add_argument('--out',type=Path,default=Path(__file__).with_name('axis_return_payment_results.json'))
    args = p.parse_args();accepted = inputs()
    birth = original_channel_birth()
    require(birth['axis_return'] == accepted['original_self_birth']['axis_return'],
            'ARP4: accepted actual original birth and independent full profiles agree')
    require(birth['ordinary_pressure'] == accepted['original_self_birth']['ordinary_pressure'],
            'ARP4: the current complete ordinary pressure agrees with the accepted original family')
    report = dict(status='Complete original channel-return payment with ordinary self-pressure retained',
        input_receipt_sha256=REMAINDER_PIN,physical_profiles=physical_profiles(),
        exact_prices=exact_prices(),original_channel_birth=birth,
        source_sha256=digest(Path(__file__)),complete_channel_return_paid=True,
        ordinary_self_history_paid=False,full_independent_family_closed=False,general_data_closed=False,
        new_Lean_declarations=False,new_axioms=False,
        trust='Exact complete stress/receiver/pressure identities and original NS jets; original-energy and circle-variation bounds, weighted payment and physical continuation transfer analytic. Not a new Lean PDE theorem or full arbitrary-history reserve.')
    report['dependencies_sha256'] = dependency_pins()
    if args.write:
        args.out.write_text(json.dumps(report,indent=2)+'\n')
    else:
        require(json.loads(args.out.read_text()) == report,
                'ARP1--ARP4: every full physical field, original constant, history and source pin replays')
    print(json.dumps(dict(status=report['status'],complete_channel_return_paid=True,
        ordinary_self_history_paid=False,full_independent_family_closed=False),indent=2),flush=True)


if __name__ == '__main__':
    main()
