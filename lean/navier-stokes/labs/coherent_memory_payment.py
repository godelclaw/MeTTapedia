#!/usr/bin/env python3
"""One original allowance pays the complete carried pressure-memory term.

Actual periodic channel smoothing and the L3 pressure multiplier estimate
give an all-prefix analytic payment at every finite amplitude. A complete
observer enclosure tests a later endpoint of the original unforced history.
The full mixed renewal contract remains open. No new Lean PDE theorem is
claimed; optional archive input only replays stored fields, not NS dynamics.
"""
import argparse
from fractions import Fraction as Q
import gc
import hashlib
import json
from pathlib import Path
import sys
import time

import numpy as np
import sympy as sym
import coherent_channel_reserve as cc
import evolved_head_reversal as ehr
import gradient_original_prefix as g
from pressure_operator_enclosure import Ball, linear, resize
from pressure_polynomial_enclosure import signed_inner

ROOT = Path(__file__).resolve().parent
INDEX, GRID, ZGRID, BAND = 44, 128, 1024, 21
CHANNEL_PIN = '85dbbb05fa69b2e77e36771a3fdbd1ce060f229c8504f08758345cb652f9f40e'
EVOLVED_PIN = '1c201e63fb9564f5f6d3d08f974c7f3a3816b5a2157b7dd2355499301ec77dd4'
RAW_PIN = '241031bc3dcbe8b27d977f3398052c016dff378be577e3aa16ea43d8efd360a4'
require = g.require


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs():
    for name, pin in [('coherent_channel_reserve', CHANNEL_PIN),
                      ('evolved_head_reversal', EVOLVED_PIN)]:
        path = ROOT/(name+'_results.json')
        require(digest(path) == pin, 'CMP1: accepted physical inputs retain their bytes')
        record = json.loads(path.read_text())
        require(digest(ROOT/(name+'.py')) == record['source_sha256'],
                'CMP1: accepted mathematical sources are unchanged')
    cc.inputs()
    original, prefix = ehr.inputs()
    require(original['records'][INDEX]['reference_sha256'] == RAW_PIN,
            'CMP1: the original later observer uses its literal carried slab')
    return original, prefix


def replay_original_errors(original, prefix):
    X = Y = 0.; h2 = Q(0)
    lowernu = float(g.pc.down(.0002))
    change = abs(g.NU-Q(.0002))
    kappa = 27*(26*Q(22,7))**2/(32*Q(lowernu)**3)
    for index in range(INDEX+1):
        row = dict(original['records'][index])
        row['epsilon0'] = g.pc.add(row['epsilon0'], float(g.bw.upper(change*Q(row['D']))))
        row['epsilon1'] = g.pc.add(row['epsilon1'], float(g.bw.upper(37*change*Q(row['D']))))
        ctl = g.pc.control_step(X,Y,row,float(g.STEP),lowernu)
        X,Y = ctl['X'],ctl['Y']
        require(ctl == prefix['records'][index]['original_control'],
                'CMP1: every incoming original velocity and gradient error is carried')
        x,y = Q(ctl['Xmax']),Q(ctl['Ymax'])
        h2 += g.STEP*(4*Q(row['S'])*y*y+2*Q(row['D'])*x*y
                      +2*kappa*y**6+2*Q(row['epsilon1'])*y)
    require(g.actual_price(prefix['records'][INDEX]['fields'],ctl,h2/g.NU)
            == prefix['records'][INDEX]['error'],
            'CMP1: the complete original comparison bill replays')


def exact_payment_checks():
    t, nu, C3 = sym.symbols('t nu C3', positive=True)
    primitive = 36*nu**(-sym.Rational(11,12))*t**sym.Rational(1,12)
    require(sym.simplify(sym.diff(primitive,t)-3*(nu*t)**(-sym.Rational(11,12))) == 0,
            'CMP2: the actual channel L6 heat singularity is integrable')
    require(sym.Rational(1,3)*sym.Rational(3,4)+sym.Rational(2,3) == sym.Rational(11,12)
            and 2*3**2 < 3**3 and 3*36 == 108,
            'CMP2: L2/Linfinity interpolation and all three channel prices are retained')
    CG = 1+6*(1+2*C3)*(sym.Rational(1,2)+C3)
    require(sym.expand(CG-(4+12*C3+12*C3**2)) == 0,
            'CMP2: the complete cubic receiver has the stated L3 multiplier price')
    f, tr = cc.f, cc.tr
    base, perturb = cc.base_and_perturbation()
    v = cc.add(base,cc.scaled(Q(1,64),perturb))
    s, pv = f.dot(v,v), cc.old.pressure(v)
    b = f.add(pv,f.scale(Q(1,2),s))
    lower = tr.br.rational(b[f.ORIGIN])-cc.hs.ph.scalar_size({k:z for k,z in b.items() if any(k)})
    require(lower > 0, 'CMP3: the exact receiver fixture retains its complete positive head')
    receiver = cc.add([f.mul(s,row) for row in v],
        cc.scaled(6,[f.mul(b,row) for row in v]),
        cc.scaled(12,f.matvec(cc.ctr.bh.adjoint(b),v)))
    cc.rc.equal_vectors(receiver,cc.ctr.bh.gradient(v),
                        'CMP3: the adjoint pressure receiver is the full physical derivative')
    r = cc.scaled(Q(1,4096),cc.mixed(receiver))
    memory = cc.full_gamma(v,r)
    require(memory == tr.inner(receiver,r) and memory > 0,
            'CMP3: the generated-mode receiver and scalar pressure reconstruct the same nonzero memory')
    require(cc.full_gamma(v,cc.scaled(-1,r)) == -memory,
            'CMP3: equal generated energy can retain opposite pressure-memory phase')
    complete = cc.complete_memory()
    # Symbolic seam identity, not a claim that arbitrary states are connected
    # by actual NS. Physical seams must use the same actual pressure memory.
    G, a, b1, c = sym.symbols('G gamma0 gamma1 gamma2')
    require(sym.expand((G+a)-(G+c)-((a-b1)+(b1-c))) == 0,
            'CMP3: compatible seams spend one carried original reserve')
    return dict(kernel='||g_s prime||6<=3s^(-11/12), normalized period-2pi circle',
        original_channel_cap='L6_H=sum_j||A_jw0||6+108Q nu^(-11/12)H^(1/12)',
        original_resources='Q=||u0||2^2+||U0||2^2; M=||u0||2+||U0||2; ||r(t)||2<=M',
        fixed_domain_multiplier='C3>=1 bounds both T:tensors->scalars and T*:scalars->tensors in periodic L3, using Frobenius norm. Finite by Ruzhansky-Wirth Theorem1; not asserted to be1 or selected from the future flow.',
        receiver='chi_plus(v)=|v|^2v+6bplus(v)v+12(T*bplus(v))v',
        receiver_price='||chi_plus(v)||2<=CG||v||6^3, CG=4+12C3+12C3^2',
        original_memory_cap='|Gamma(t)|<=G_H=CG L6_H^3 M on ALL common same-datum smooth prefixes t<=H',
        reserve='R_Gamma(t)=G_H+Gamma(t)>=0; R_Gamma prime+(-Gamma prime)=0 almost everywhere',
        complete_payment='integral_0^T(-Gamma prime)=Gamma0-GammaT<=G_H+Gamma0; original independent A,B,C family has Gamma0=0',
        normalization='K6_H=Splus-Gamma+G_H>=Splus>=F(w)/4; K6_H+R_Gamma=Splus+2G_H',
        remaining_open='ONE original R_H and theta<1 must still pay integral(Iplus+Vheat^circ)<=R_H+theta integralDplus; mixed3D self-renewal is not paid by this memory theorem.',
        conditional_consumer='K6_H(T)<=[K6_H(0)+max(R_H,0)+G_H+Gamma0]exp(4C_*G_W0) under that OPEN payment and the unchanged original parent price.',
        positive_head_lower=str(lower),opposite_memory_values=[str(memory),str(-memory)],
        full_NS_memory_derivative=complete['complete_memory_derivative'],
        both_parent_derivative_retained=True,
        physical_scope='Actual smooth same-viscosity unforced periodic u,U; mean-zero w; one fixed axis observation; every finite independent original amplitude. Whole-space localization and moving observations retain unpaid extra costs.')


def actual_price(row, prefix):
    full = tuple(map(Q,row['complete_polynomial_Gamma_interval']))
    negative, dbnorm = Q(row['head_negative_L2_upper']),Q(row['complete_db_L2_upper'])
    U, R2 = Q(row['axis_W0_upper']),Q(row['generated_L2_upper'])
    ctl = prefix['records'][INDEX]['original_control']
    X,Y = Q(ctl['Xmax'])+g.THETA_L2,Q(ctl['Ymax'])+g.THETA_H1
    # Three signed coordinate axes have sum |k|^-2=pi^2. Thus the actual
    # H1 error becomes a uniform Wiener error after this fixed projection.
    delta = Q(22,7)*Y; V = U+delta
    full_error = 84*V**2*delta*R2+28*V**3*X
    head_error = 3*V*delta
    db_error = 3*delta*R2+3*V*X
    actual_clip = 6*(negative+head_error)*(dbnorm+db_error)
    actual = full[0]-full_error-actual_clip,full[1]+full_error+actual_clip
    return dict(original_X=str(X),original_Y=str(Y),axis_uniform_error=str(delta),
        full_pressure_comparison_error=str(full_error),actual_clipping_error=str(actual_clip),
        actual_Gamma_interval=list(map(str,actual)))


def observe_endpoint(archive):
    started = time.monotonic()
    original, prefix = inputs(); replay_original_errors(original,prefix)
    g.pc.arithmetic_check(); theta, theta_receipt = g.known_reference()
    with np.load(archive/f'slab-{INDEX}.npz') as a:raw = a['raw']
    rawhash = hashlib.sha256(raw.tobytes()).hexdigest()
    require(rawhash == RAW_PIN, 'CMP4: the literal original later slab is pinned')
    z = g.relative_coefficients(raw,INDEX,theta[INDEX])[0]; del raw
    ops = g.CompleteCost().ops; bw,pc = g.bw,g.pc
    mask = np.sum(ops.K != 0,axis=-1) == 1
    v = Ball(resize(z.center,GRID)*mask[...,None],z.radius)
    r = Ball(resize(z.center,GRID)*(~mask)[...,None],z.radius)
    vp,rp = ops.physical(v),ops.physical(r)
    U,R2 = ops.wiener(v,BAND),bw.normball(r)
    sv,vr = bw.dot(vp,vp),bw.dot(vp,rp)
    pv = ops.physical(ops.pressure_tensor(ops.outer(vp,vp),2*BAND))
    pvr = ops.physical(ops.pressure_tensor(ops.outer(vp,rp),2*BAND))
    b = linear([sv,pv],[Q(1,2),Q(1)])
    db = linear([vr,pvr],[Q(1),Q(2)])
    full = bw.interval_sum(bw.inner(sv,vr),bw.scale(bw.inner(b,db),Q(6)))
    dbnorm = bw.normball(db); bs = ops.spectral(b,2*BAND)
    del vp,rp,sv,vr,pv,pvr,b,db; gc.collect()
    print(json.dumps(dict(stage='Complete polynomial observer',index=INDEX,
                         full_Gamma=list(map(float,full)))),flush=True)

    # Convex multilinear interpolation and Jensen bound the continuous
    # negative-head L2 norm. Its entire second-derivative error is paid;
    # this does not differentiate or assume a fixed clipping selector.
    center = bs.center[...,0]; M = []
    for j in range(3):
        nominal = Q(pc.total_upper(pc.up(ops.K[...,j]**2*pc.vector_sizes(bs.center))))
        fourth = sum(k**4 for k in range(-2*BAND,2*BAND+1))*(4*BAND+1)**2
        M.append(nominal+bw.root(Q(fourth))*Q(bs.radius))
    fft = ehr.PlaneFFT(GRID); zroots,zerror = ehr.roots(ZGRID)
    modes = np.arange(-2*BAND,2*BAND+1); ids = modes%GRID; pos = np.ix_(ids,ids)
    small = center[np.ix_(ids,ids,ids)]
    W = pc.total_upper(pc.vector_sizes(small[...,None]))
    norm2 = Q(0); node_error = Q(0)
    for k in range(ZGRID):
        plane = np.sum(small*zroots[(k*modes)%ZGRID][None,None,:],axis=-1)
        zround = Q(pc.mul(pc.add(zerror,128*2*BAND*pc.U),W))
        padded = np.zeros((GRID,GRID),complex); padded[pos] = plane
        values,fr = fft.physical(padded)
        negative = np.maximum(-values,0)
        _,hi = signed_inner(negative,negative)
        norm2 += hi/(GRID*GRID)
        node_error = max(node_error,zround+Q(fr))
    norm2 /= ZGRID
    sampling = bw.root(norm2)+node_error
    interp = Q(22,7)**2/Q(2)*(M[0]/GRID**2+M[1]/GRID**2+M[2]/ZGRID**2)
    negative_upper = sampling+interp+Q(bs.radius)
    clipprice = 6*negative_upper*dbnorm
    reference = full[0]-clipprice,full[1]+clipprice
    row = dict(index=INDEX,time_exact=str((Q(INDEX)+Q(1,2))*g.STEP),
        raw_sha256=rawhash,complete_polynomial_Gamma_interval=list(map(str,full)),
        complete_db_L2_upper=str(dbnorm),axis_W0_upper=str(U),generated_L2_upper=str(R2),
        interpolation_grid=[GRID,GRID,ZGRID],head_second_derivative_bounds=list(map(str,M)),
        head_nodal_negative_L2_upper=str(sampling),head_interpolation_error=str(interp),
        head_polynomial_L2_radius=str(Q(bs.radius)),head_negative_L2_upper=str(negative_upper),
        reference_clipping_error=str(clipprice),reference_Gamma_interval=list(map(str,reference)),
        full_triangular_reference=theta_receipt,original_Gamma_zero=True)
    row['actual'] = actual_price(row,prefix)
    print(json.dumps(dict(stage='Original actual endpoint',
        interval=list(map(float,map(Q,row['actual']['actual_Gamma_interval']))),
        seconds=time.monotonic()-started)),flush=True)
    return row


def dependency_pins():
    return dict(sorted((p.name,digest(p)) for mod in tuple(sys.modules.values())
        if (name:=getattr(mod,'__file__',None)) and (p:=Path(name).resolve()).parent == ROOT
        and p != Path(__file__).resolve()))


def verify(report):
    original,prefix = inputs(); replay_original_errors(original,prefix)
    require(report['source_sha256'] == digest(Path(__file__)),
            'CMP1: the accepted observer and payment source matches')
    require(report['dependencies_sha256'] == dependency_pins(),
            'CMP1: every loaded mathematical dependency matches')
    require(report['exact_checks'] == exact_payment_checks(),
            'CMP2--CMP3: independent full operators and payment constants replay')
    row = report['endpoint']
    require(row['index'] == INDEX and row['time_exact'] == '89/128'
            and row['raw_sha256'] == RAW_PIN and row['original_Gamma_zero'],
            'CMP4: the same original field, clock and initial memory are retained')
    require(row['interpolation_grid'] == [GRID,GRID,ZGRID],
            'CMP4: the full observer interpolation domain is explicit')
    M = list(map(Q,row['head_second_derivative_bounds']))
    interp = Q(22,7)**2/Q(2)*(M[0]/GRID**2+M[1]/GRID**2+M[2]/ZGRID**2)
    negative = Q(row['head_nodal_negative_L2_upper'])+interp+Q(row['head_polynomial_L2_radius'])
    require(interp == Q(row['head_interpolation_error'])
            and negative == Q(row['head_negative_L2_upper']),
            'CMP4: every interpolation and finite-field tail cost is retained')
    full = tuple(map(Q,row['complete_polynomial_Gamma_interval']))
    clip = 6*negative*Q(row['complete_db_L2_upper'])
    require(clip == Q(row['reference_clipping_error'])
            and row['reference_Gamma_interval'] == list(map(str,[full[0]-clip,full[1]+clip])),
            'CMP4: the complete weak clipping correction is priced')
    require(row['actual'] == actual_price(row,prefix),
            'CMP5: original NS and full reference errors reproduce the entire physical price')
    upper = Q(row['actual']['actual_Gamma_interval'][1])
    require(upper < -Q(68,10**7) and not report['full_independent_family_closed']
            and not report['general_data_closed'],
            'CMP5: a strict actual carried-memory bill is distinct from full renewal failure')
    print(json.dumps(dict(status=report['status'],actual_original_memory_bill_lower=float(-upper),
                         complete_memory_paid=True,full_renewal_paid=False),indent=2),flush=True)


def main():
    p = argparse.ArgumentParser(); p.add_argument('--archive',type=Path)
    p.add_argument('--out',type=Path,default=Path(__file__).with_name('coherent_memory_payment_results.json'))
    args = p.parse_args()
    if args.archive:
        endpoint = observe_endpoint(args.archive)
        report = dict(status='Complete original pressure-memory payment and actual later bill',
            endpoint=endpoint,exact_checks=exact_payment_checks(),source_sha256=digest(Path(__file__)),
            complete_pressure_memory_paid=True,full_independent_family_closed=False,general_data_closed=False,
            trust='Analytic all-prefix periodic L6 smoothing, standard L3 multiplier and signed memory payment; complete enclosed original endpoint plus analytic PDE comparison. Not a new Lean PDE theorem, instantaneous sign or full geometric renewal bound.')
        report['dependencies_sha256'] = dependency_pins()
        args.out.write_text(json.dumps(report,indent=2)+'\n')
    else:
        report = json.loads(args.out.read_text())
    verify(report)


if __name__ == '__main__':
    main()
