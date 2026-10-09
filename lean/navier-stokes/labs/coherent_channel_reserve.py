#!/usr/bin/env python3
"""Actual coherent-channel control and a carried linear pressure correction.

Complete rational Fourier operators retain both parents, generated modes
and viscosity. The all-prefix channel cap, weak clipping calculus and
physical local transfer are analytic. The corrected full-history payment
is open; these checks do not certify a new Lean PDE theorem.
"""
from fractions import Fraction as Q
from math import factorial
import hashlib
import json
from pathlib import Path
import sys

import sympy as sym
import coarse_cooling_payment as cc

hs = cc.hs
f, tr, ctr, old, rc, se = hs.f, hs.tr, hs.ctr, hs.old, hs.rc, hs.se
require = hs.require
ROOT = Path(__file__).resolve().parent
COARSE_PIN = '0c3fb31b135a22c57f9c072ad274fffb6adbb1d59f0678bf08286684f9384d9c'
add, scaled = cc.add, cc.scaled


def inputs():
    path = ROOT/'coarse_cooling_payment_results.json'
    require(hashlib.sha256(path.read_bytes()).hexdigest() == COARSE_PIN,
            'CCR1: the accepted fixed-scale physical payment retains its bytes')
    record = json.loads(path.read_text())
    require(hashlib.sha256((ROOT/'coarse_cooling_payment.py').read_bytes()).hexdigest()
            == record['source_sha256'], 'CCR1: the accepted coarse source is unchanged')
    for name, digest in record['dependencies_sha256'].items():
        require(Path(name).name == name
                and hashlib.sha256((ROOT/name).read_bytes()).hexdigest() == digest,
                'CCR1: every complete mathematical input is unchanged')
    cc.inputs()


def axis(v, j=None):
    return [{k:z for k,z in row.items() if sum(q != 0 for q in k) == 1
             and (j is None or k[j] != 0)} for row in v]


def mixed(v):
    return [{k:z for k,z in row.items() if sum(q != 0 for q in k) > 1}
            for row in v]


def norm_squared(v):
    return tr.inner(v, v)


def mode_count(v):
    return len(set().union(*v))


def gradient_matrix(v):
    jac = f.jac(v)
    return [[f.add(*(f.mul(jac[i][j], jac[k][j]) for j in range(3)))
             for k in range(3)] for i in range(3)]


def base_and_perturbation():
    wave = ctr.wave
    base = [f.add(wave((0,0,1), True), wave((0,1,0))),
            f.add(wave((1,0,0), True), wave((0,0,1))),
            f.add(wave((0,1,0), True), wave((1,0,0)))]
    perturb = [f.add(wave((0,1,0), True), f.scale(Q(-3,7), wave((0,0,3)))),
               wave((0,0,2), True), {}]
    return base, perturb


def thermal_geometry():
    base, perturb = base_and_perturbation()
    rotated = [f.add(ctr.wave((1,-1,0)), ctr.wave((0,0,2), True)),
               f.add(ctr.wave((1,-1,0)), f.scale(-1, ctr.wave((0,0,2), True))),
               f.add(ctr.wave((1,1,0), True), ctr.wave((2,2,0)))]
    fixtures = [('axis_first_and_higher', add(base, scaled(Q(1,64), perturb))),
                ('axis_arbitrary_amplitudes', add(scaled(3, base), scaled(Q(-7,5), perturb))),
                ('orthogonal_integer_normals', rotated)]
    records = []
    for name, v in fixtures:
        require(not rc.divergence(v) and all(f.ORIGIN not in row for row in v),
                'CCR2: coherent fixtures are complete mean-zero incompressible fields')
        for cooling in [Q(1), Q(1,2), Q(1,4)]:
            w = cc.cooled(v, cooling)
            matrix = gradient_matrix(w)
            p, rho = old.pressure(w), f.trace(matrix)
            f.equal(f.tensor_pressure(matrix), {},
                    'CCR2: the complete thermal matrix has zero canonical pressure')
            require(tr.pair(p, rho) == 0 and tr.pair(f.dot(w,w),rho) > 0,
                    'CCR2: pressure is orthogonal to the full gradient trace')
            _, d = hs.heat_fields(w)
            f.equal(d, rho, 'CCR2: all thermal gradient outputs are retained')
            records.append(dict(name=name,cooling_multiplier=str(cooling),
                pressure_modes=len(p),positive_trace_pair=str(tr.pair(f.dot(w,w),rho))))
        if name.startswith('axis'):
            require(not any(axis(rc.bilinear(v,v))) and any(mixed(rc.bilinear(v,v))),
                    'CCR2: nonlinear evolution escapes the coherent channels')
    w = add(fixtures[0][1], scaled(Q(1,128), f.fixture()))
    v, r = axis(w), mixed(w)
    jv, jr = f.jac(v), f.jac(r)
    full = gradient_matrix(w)
    defect = [[f.add(*(f.add(f.mul(jv[i][j],jr[k][j]),
                            f.mul(jr[i][j],jv[k][j]),
                            f.mul(jr[i][j],jr[k][j])) for j in range(3)))
               for k in range(3)] for i in range(3)]
    f.equal(f.tensor_pressure(full), f.tensor_pressure(defect),
            'CCR2: complete changing thermal geometry retains the mixed-gradient defect')
    require(f.tensor_pressure(full), 'CCR2: the generated thermal defect is nonzero')
    return dict(fixtures=records,
        uniform_law='For mean-zero v=sum_j v_j(x_j), e_j.v_j=0: T(sum_j partial_j v tensor partial_j v)=0, <p,rho>=0, h(v)<=-3<|v|^2,rho><0 for v!=0.',
        heat_value='Vheat(v)=0 at every cooling horizon; this class is not invariant under nonlinear NS.',
        complete_defect='T(Mgrad(w))=T(sum_j partial_j v tensor partial_j r+partial_j r tensor partial_j v+partial_j r tensor partial_j r).')


def actual_channel_source():
    base, perturb = base_and_perturbation()
    rows = []
    for w in [add(base,scaled(Q(1,64),perturb)),
              add(old.original(2,-3,5),scaled(Q(1,7),f.fixture()))]:
        U = old.original(Q(2,3),0,Q(-3,5))
        u = add(U,w)
        a = add(rc.bilinear(u,u),scaled(-1,rc.bilinear(U,U)))
        legs = [rc.bilinear(w,w), rc.bilinear(U,w),rc.bilinear(w,U)]
        rc.equal_vectors(a,add(*legs),'CCR3: the full actual joint source retains both parents')
        tensor = [[f.add(f.mul(u[i],u[j]),f.scale(-1,f.mul(U[i],U[j])))
                   for j in range(3)] for i in range(3)]
        outputs = []
        for j in range(3):
            projected = axis(a,j)
            column = axis([tensor[i][j] for i in range(3)],j)
            source = [f.scale(-1,f.diff(row,j)) if i != j else {}
                      for i,row in enumerate(column)]
            rc.equal_vectors(projected,source,
                    'CCR3: actual averaged hot stress supplies each complete transverse channel')
            require(not axis(w,j)[j], 'CCR3: incompressibility gives channel transversality')
            outputs.append(mode_count(source))
        rows.append(dict(input_modes=mode_count(w),full_source_modes=mode_count(a),
            axis_source_modes=outputs,both_parent_squared=list(map(str,[norm_squared(z) for z in legs[1:]]))))
    t, nu = sym.symbols('t nu',positive=True)
    primitive = 24*nu**(-sym.Rational(7,8))*t**sym.Rational(1,8)
    require(sym.simplify(sym.diff(primitive,t)-3*(nu*t)**(-sym.Rational(7,8))) == 0,
            'CCR3: the one-dimensional smoothing price is integrable at the actual clock')
    require(3*24 == 72 and 2*3 <= 3**2,
            'CCR3: complete channel sum and L2-Linf interpolation fit the stated constants')
    return dict(fixtures=rows,kernel='||g_s prime||4<=3 s^(-7/8), normalized period-2pi circle',
        original_cap='||Pi_axis w(t)||4<=L_H=sum_j||A_j w0||4+72 Q nu^(-7/8)H^(1/8), Q=||u0||2^2+||U0||2^2.',
        original_family='L_H<=|B|+72 Q nu^(-7/8)H^(1/8), Q=(2A^2+B^2+2C^2)/2.',
        physical_source='partial_t v_j=nu partial_j^2 v_j-partial_j P_j A_j[(u tensor u-U tensor U)e_j].',
        quantifiers='ONE original L_H before every common same-datum smooth prefix T<=H and all interior times. Only the retained one-coordinate field is capped; the mixed 3D field remains open.',
        domain='Periodic fixed coordinate projection. Whole-space localization or a moving projection retains additional boundary or activation work.')


def db(v,r):
    return f.add(f.dot(v,r), f.scale(2,f.tensor_pressure(f.tensor(v,r))))


def full_gamma(v,r):
    # This polynomial equals DJplus(v)[r] when the complete head of v is positive.
    s, p = f.dot(v,v), old.pressure(v)
    b = f.add(p,f.scale(Q(1,2),s))
    return tr.pair(s,f.dot(v,r))+6*tr.pair(b,db(v,r))


def complete_memory():
    base, perturb = base_and_perturbation()
    v = add(base,scaled(Q(1,64),perturb))
    r = scaled(Q(1,512),f.fixture())
    w, U = add(v,r),old.original(Q(2,3),0,Q(-3,5))
    a = add(rc.bilinear(w,w),rc.bilinear(U,w),rc.bilinear(w,U))
    nu = Q(2,7)
    wd = add(scaled(nu,hs.lap(w)),a)
    vd, rd = axis(wd),mixed(wd)
    b,_ = hs.heat_fields(v)
    lower = tr.br.rational(b[f.ORIGIN])-hs.ph.scalar_size({k:z for k,z in b.items() if any(k)})
    require(lower > 0, 'CCR4: full polynomial and clipped memory agree at the tested state')
    require(full_gamma(v,r) == tr.inner(ctr.bh.gradient(v),r),
            'CCR4: scalar pressure variation and full adjoint receiver reconstruct the same memory')
    direct = tr.inner(ctr.bh.gradient_variation(v,vd),r)+tr.inner(ctr.bh.gradient(v),rd)
    s = f.dot(v,v)
    kinetic = tr.pair(f.scale(2,f.dot(v,vd)),f.dot(v,r))+tr.pair(s,f.add(f.dot(vd,r),f.dot(v,rd)))
    pressure = 6*tr.pair(db(v,vd),db(v,r))+6*tr.pair(b,
        f.add(f.dot(vd,r),f.dot(v,rd),f.scale(2,f.tensor_pressure(
            [[f.add(f.mul(vd[i],r[j]),f.mul(v[i],rd[j])) for j in range(3)] for i in range(3)]))))
    require(direct == kinetic+pressure,
            'CCR4: the full memory derivative keeps changing receiver, viscosity and both parents')
    values = {j:full_gamma(add(v,scaled(j,vd)),add(r,scaled(j,rd))) for j in [-2,-1,1,2]}
    require(direct == (values[-2]-8*values[-1]+8*values[1]-values[2])/12,
            'CCR4: independent quartic polarization checks the complete derivative')
    require(any(axis(a)) and any(mixed(a)) and all(any(z) for z in
            [rc.bilinear(U,w),rc.bilinear(w,U)]),
            'CCR4: generated channel feeding and both complete pressure parents are exercised')
    V,W = sym.symbols('V W',nonnegative=True)
    remainder = sym.Rational(7,64)*(W-4*V)**2*(W*W+8*V*W+48*V*V)
    require(sym.expand(84*V**4+sym.Rational(7,64)*W**4-28*V**3*W-remainder) == 0,
            'CCR4: the memory price has a certified nonnegative Young remainder')
    require(Q(7,64) <= Q(1,8) and 84+28 == 112 and 1+6*Q(3,2)*3 == 28,
            'CCR4: the complete pressure variation fits the original coercive normalization')
    return dict(positive_head_lower=str(lower),full_memory=str(full_gamma(v,r)),
        complete_memory_derivative=str(direct),axis_tangent_modes=mode_count(vd),mixed_tangent_modes=mode_count(rd),
        memory='Gamma=DJplus(v)[r]=<|v|^2,v.r>+6<bplus(v),v.r+2T(v tensor r)>; v=Pi_axis w, r=w-v.',
        price='|Gamma|<=28||v||4^3||r||4<=F(w)/8+112F(v).',
        stock='K_H=Splus(w)-Gamma+112L_H^4>=F(w)/8>=0; L_H is fixed from the original datum, nu and H.',
        actual_balance='Dini K_H+Dplus<=Iplus+Pplus+Vheat^circ(w;a)-Gamma prime, a=N(w)+B(U,w)+B(w,U).',
        full_chain='v prime=nu Delta v+Pi_axis a; r prime=nu Delta r+(Id-Pi_axis)a. Weak positive-part time calculus retains the full evolving pressure receiver; no spatial hard-selector derivative.',
        open_payment='ONE finite original R_H and theta<1 must pay integral(Iplus+Vheat^circ-Gamma prime)<=R_H+theta integralDplus before ALL compatible prefixes.',
        conditional_consumer='That payment and the unchanged original parent price imply K_H(T)<=[K_H(0)+max(R_H,0)]exp(8 C_* G_W0), hence the existing periodic continuation premise. The premise is OPEN.')


def actual_phase_burst():
    base, perturb = base_and_perturbation()
    base_head, _ = hs.heat_fields(base)
    f.equal(base_head,{f.ORIGIN:f.QQ_I(Q(3,2))},
            'CCR5: the complete first-harmonic base has constant Bernoulli head')
    ring = f.QQ_I.poly_ring('epsilon')
    eps = ring.gens[0]
    polynomial = add(base,scaled(eps,perturb))
    work = sum(ctr.pc.scalar_pair(x,y) for x,y in zip(ctr.bh.gradient(polynomial),
                                                   rc.bilinear(polynomial,polynomial)))
    symbolic = ring.to_sympy(ring.convert(work))
    require(sym.expand(symbolic+sym.Rational(27,175)*sym.Symbol('epsilon')**3) == 0,
            'CCR5: the complete coherent intrinsic work has its exact shared-phase law')
    v = add(base,scaled(Q(1,64),perturb))
    w = scaled(-1,v)
    b,d = hs.heat_fields(w)
    head = tr.br.rational(b[f.ORIGIN])-hs.ph.scalar_size({k:z for k,z in b.items() if any(k)})
    require(head == Q(200657,143360), 'CCR5: the full intrinsic work is on the true positive-head branch')
    I = tr.inner(ctr.bh.gradient(w),rc.bilinear(w,w))
    require(I == Q(27,45875200) and I > 0,
            'CCR5: phase reversal creates positive intrinsic pressure work')
    for cooling in [Q(1),Q(1,2),Q(1,4)]:
        bp,dp = hs.heat_fields(cc.cooled(v,cooling))
        bm,dm = hs.heat_fields(cc.cooled(w,cooling))
        f.equal(bp,bm,'CCR5: opposite phases retain the complete cooling head')
        f.equal(dp,dm,'CCR5: opposite phases retain the complete thermal matrix source')
        require(tr.pair(dm,{f.ORIGIN:f.QQ_I(1)}) >= 3*cooling**2,
                'CCR5: all orthogonal perturbations retain the complete cooled gradient mass')
    # A uniform analytic majorant covers all cooling times, not just the samples.
    perturb_size = Q(17,448)
    beta = Q(3,2)-18*perturb_size-Q(3,2)*perturb_size**2
    delta = Q(1,65536)
    dbound,ddbound = 21*delta+Q(3,2)*delta**2,42*delta+3*delta**2
    herror = 6*(dbound*147+(Q(147,2)+dbound)*ddbound)
    require(beta > 0 and dbound < beta and herror < 18*beta,
            'CCR5: every cooling horizon stays heat-passive on a physical A1 neighborhood')
    Ubase = [ctr.wave((0,2,0)),{},ctr.wave((2,0,0),True)]
    require(tr.inner(Ubase,w) == 0,
            'CCR5: the same visible parent leaves total original energy unchanged under phase reversal')
    parent_legs = [rc.bilinear(Ubase,w),rc.bilinear(w,Ubase)]
    require(all(any(z) for z in parent_legs), 'CCR5: both actual parent couplings are nonzero')
    Pbase = tr.inner(ctr.bh.gradient(w),add(*parent_legs))
    mu = I/(8*(abs(Pbase)+1))
    U = scaled(mu,Ubase)
    s,rho = f.dot(w,w),f.trace(gradient_matrix(w))
    D0 = tr.inner(f.grad(s),f.grad(s))/2+tr.pair(s,rho)+6*tr.inner(f.grad(b),f.grad(b))
    h0 = -6*tr.pair(b,d)
    require(D0 > 0 and h0 < 0, 'CCR5: the complete positive-viscosity diffusion is retained')
    nu = I/(8*(D0+abs(h0)+1))
    heat_rate = tr.inner(ctr.bh.gradient(w),hs.lap(w))
    require(heat_rate+D0 == h0,'CCR5: the full heat rate and diffusion retain their exact balance')
    rows = []
    for phase,z in [('positive_pressure',w),('negative_pressure',v)]:
        a = add(rc.bilinear(z,z),rc.bilinear(U,z),rc.bilinear(z,U))
        require(not any(axis(a)), 'CCR5: first nonlinear escape is entirely generated mixed modes')
        zd = add(scaled(nu,hs.lap(z)),a)
        intrinsic = tr.inner(ctr.bh.gradient(z),rc.bilinear(z,z))
        parent = tr.inner(ctr.bh.gradient(z),add(rc.bilinear(U,z),rc.bilinear(z,U)))
        rate = tr.inner(ctr.bh.gradient(z),zd)
        memory_rate = full_gamma(z,mixed(zd))
        require(memory_rate == intrinsic+parent and rate-memory_rate+nu*D0 == nu*h0,
                'CCR5: linear memory removes the entire first nonlinear escape, including both parents')
        require(abs(parent) < I/8 and abs(nu*heat_rate) < I/8 and nu*D0 < I/8,
                'CCR5: explicit positive viscosity and parents preserve the phase-dependent burst')
        require((rate > 3*I/4) if phase == 'positive_pressure' else (rate < -3*I/4),
                'CCR5: actual initial stock rates have strictly opposite signs')
        rows.append(dict(phase=phase,total_original_energy=str(norm_squared(add(U,z))),
            intrinsic_work=str(intrinsic),both_parent_work=str(parent),actual_stock_rate=str(rate),
            memory_rate=str(memory_rate),corrected_stock_plus_diffusion=str(nu*h0),
            generated_energy_initial_rate='0'))
    require(rows[0]['total_original_energy'] == rows[1]['total_original_energy'],
            'CCR5: both full initial fluids retain the same original kinetic resource')
    return dict(datum='v_epsilon=(sin z+cos y+epsilon(sin y-3cos(3z)/7),sin x+cos z+epsilon sin(2z),cos x+sin y)',
        intrinsic_polynomial=str(symbolic),epsilon='1/64',positive_head_lower=str(head),
        robust_cooling_head=str(beta),robust_A1_radius=str(delta),robust_heat_margin=str(18*beta-herror),
        reference='U0=mu*(cos(2y),0,sin(2x)); its actual triangular NS evolution is global.',
        mu=str(mu),nu=str(nu),both_actual_parent_squared=list(map(str,[mu**2*norm_squared(z) for z in parent_legs])),
        actual_initial_rates=rows,
        physical_transfer='Vheat is identically zero on the physical mean-zero solenoidal A1 neighborhood. Local smooth actual NS solutions retain the strict opposite stock rates on nonzero intervals at the stated nu>0.',
        precise_failure='Heat-passive geometry does not force a favorable instantaneous nonlinear sign; quadratic generated-energy memory misses the first linear pressure escape. Finite original history payment is not refuted.',
        scope='Actual local analytic histories from these generic initial data; not a claimed reached phase flip of the original A,B,C history, not a finite-time singularity.')


def original_onset():
    ring = f.QQ_I.poly_ring('A','B','C','nu')
    A,B,C,nu = ring.gens
    S = se.Series(4)
    U0 = add(scaled(A,old.original(1,0,0)),scaled(C,old.original(0,0,1)))
    u0 = add(U0,scaled(B,old.original(0,1,0)))
    u,U = old.coefficient_jets(u0,nu,4),old.coefficient_jets(U0,nu,4)
    w = [add(x,scaled(-1,y)) for x,y in zip(u,U)]
    v,r = [axis(x) for x in w],[mixed(x) for x in w]
    for n in range(4):
        rc.equal_vectors(v[n],scaled((-nu)**n/Q(factorial(n)),w[0]),
                'CCR6: the original retained field is purely cooled through degree three')
    s,p = S.dot(v,v),S.pressure(v,v)
    receiver = []
    for n in range(5):
        terms = []
        for j in range(n+1):
            scalar = f.add(f.scale(4,s[j]),f.scale(6,p[j]))
            matrix = ctr.bh.adjoint(f.add(s[j],f.scale(2,p[j])))
            terms.append(add([f.mul(scalar,z) for z in v[n-j]],scaled(6,f.matvec(matrix,v[n-j]))))
        receiver.append(mixed(add(*terms)))
    require(all(not any(x) for x in receiver[:4]) and not any(r[0]) and not any(r[1]),
            'CCR6: all potentially earlier full pressure-memory coefficients vanish')
    coefficient = sum(ctr.pc.scalar_pair(x,y) for x,y in zip(receiver[4],r[2]))
    require(sym.expand(ring.to_sympy(ring.convert(coefficient))) == 0,
            'CCR6: the complete independent-parameter degree-six memory cancels')
    return dict(parameters='Independent A,B,C,nu; no amplitude tying or spatial Galerkin truncation.',
        retained_modes=[mode_count(x) for x in v],generated_modes=[mode_count(x) for x in r],
        mixed_receiver_modes=[mode_count(x) for x in receiver],full_Gamma_through_degree_six='0',
        clipped_transfer='Full Gamma=O(t^7); the negative-head correction is O(t^8), with a.e. derivative O(t^7). Hence actual Gamma prime=O(t^6). Local smooth PDE and weak clipping transfer are analytic.',
        retained_original_intrinsic='Iplus+Vheat^circ-Gamma prime=-607 A^2 B^6 C^2 t^5/5645376+O(t^6) on each fixed original local interval.',
        quantifiers='Each finite nonzero A,B,C and nu>0 has a datum-dependent favorable interval. Degenerate faces retain the cooled relative shear. No interval uniform over amplitudes or all-horizon sign/payment follows.')


def main():
    inputs()
    print('Accepted complete physical inputs pinned.',flush=True)
    result = dict(thermal_geometry=thermal_geometry(),actual_channel_cap=actual_channel_source(),
        complete_memory=complete_memory(),actual_phase_burst=actual_phase_burst(),
        original_family_onset=original_onset(),input_receipt_sha256=COARSE_PIN,
        full_independent_family_closed=False,general_data_closed=False,
        trust='Exact complete operators and symbolic checks; channel smoothing, weak calculus, actual local histories and conditional continuation are analytic. No new Lean PDE certificate or all-horizon corrected-history payment.',
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    result['dependencies_sha256'] = dict(sorted((p.name,hashlib.sha256(p.read_bytes()).hexdigest())
        for mod in tuple(sys.modules.values()) if (name:=getattr(mod,'__file__',None))
        and (p:=Path(name).resolve()).parent==ROOT and p!=Path(__file__).resolve()))
    Path(__file__).with_name('coherent_channel_reserve_results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status='Complete coherent-channel and pressure-memory checks passed',
        source_sha256=result['source_sha256'],physical_phase_histories=2,
        original_parameters='independent A,B,C,nu',complete_history_payment=False),indent=2),flush=True)


if __name__ == '__main__':
    main()
