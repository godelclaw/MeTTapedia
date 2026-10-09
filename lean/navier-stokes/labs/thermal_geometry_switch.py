#!/usr/bin/env python3
"""Complete thermal/geometric blending and its actual activation cost.

Exact cellular fields and all-order envelope moments test fixed weights.
The original coupled-family law and complete moving-control balance retain
every parent and clock leg. Actual PDE transfer and history payments are
analytic; no arbitrary-family or new Lean certificate is asserted.
"""
from fractions import Fraction as Q
import hashlib
import json
from math import comb
from pathlib import Path
import sys

import sympy as sym
import tracefree_thermal_reserve as tr

ctr, f, br, old, rc = tr.ctr, tr.f, tr.br, tr.old, tr.rc
require = tr.require
DELTA = Q(5, 2)
GEOMETRIC_CUTOFF = Q(607, 5227)
INHERITED_RECEIPT = '7fcff9436ebf014d21e231dde815d0e670da66812b5089e2890fe9fc48583f71'


def ratio(q, shift):
    value = sym.Integer(1)
    if shift >= 0:
        for j in range(shift):
            value *= (2*q+2*j+1)/(2*q+2*j+2)
    else:
        for j in range(1, 1-shift):
            value *= (2*q-2*j+2)/(2*q-2*j+1)
    return sym.factor(value)


def closed_moments(m):
    x, y = sym.symbols('x y', real=True)
    s = 4*x*(1-x)+4*y*(1-y)
    b = 1-2*(x+y-1)**2
    rho = (2*x-1)**2+(2*y-1)**2
    g = (1-x)/x+(1-y)/y

    def lap(v):
        return sum(z*(1-z)*sym.diff(v,z,2)+(sym.Rational(1,2)-z)*sym.diff(v,z)
                   for z in (x,y))

    def expectation(v, q):
        # Multiplication by xy clears the only negative powers.
        terms = sym.Poly(sym.expand(v*x*y), x, y).terms()
        return sym.factor(sum(c*ratio(q,i-1)*ratio(q,j-1) for (i,j),c in terms))

    return dict(b_chi2=expectation(b,2*m), s_chi2=expectation(s,2*m),
        b_gradient=m*m*expectation(b*g,2*m),
        s_gradient=m*m*expectation(s*g,2*m), rho_chi2=expectation(rho,2*m),
        chi2_gradient=m*m*expectation(g,4*m),
        correction_chi2=expectation(rho-lap(s)-6*lap(b),2*m),
        moment_chi2=expectation(s/2+3*b,2*m), lap_s_chi2=expectation(lap(s),2*m))


def exact_mean(m):
    return Q(comb(2*m,m),4**m)


def constants(m):
    c=closed_moments(sym.Integer(m))
    M2,M4=exact_mean(2*m)**2,exact_mean(4*m)**2
    result={name:Q(value)*(M4 if name=='chi2_gradient' else M2)
            for name,value in c.items()}
    result.update(chi2=M2,chi4=M4)
    return result


def full_constants(m, horizontal, chi):
    s=f.dot(horizontal,horizontal)
    b=f.add(old.pressure(horizontal),f.scale(Q(1,2),s))
    rho=f.add(*(f.mul(v,v) for row in f.jac(horizontal) for v in row))
    chi2,chi4=ctr.power(chi,2),ctr.power(chi,4)
    g=f.dot(f.grad(chi),f.grad(chi))
    return dict(chi2=tr.pair(chi,chi),chi4=tr.pair(chi2,chi2),
        b_chi2=tr.pair(b,chi2),s_chi2=tr.pair(s,chi2),
        b_gradient=tr.pair(b,g),s_gradient=tr.pair(s,g),rho_chi2=tr.pair(rho,chi2),
        chi2_gradient=tr.pair(chi2,g),
        correction_chi2=tr.pair(chi2,f.add(rho,f.scale(-1,f.lap(s)),f.scale(-6,f.lap(b)))),
        moment_chi2=tr.pair(chi2,f.add(f.scale(Q(1,2),s),f.scale(3,b))),
        lap_s_chi2=tr.pair(chi2,f.lap(s)))


def rates(m):
    c=constants(m)
    n,epsilon=m**3,Q(1,m)
    require(n>2*m+2,'TGS1: all fast harmonics lie outside every slow product output')
    H,D,J=ctr.separated_prices(Q(1),epsilon,Q(1),n,c)
    hF=(-5+epsilon**2*(-2*c['s_chi2']-2*c['s_gradient']
          -2*n*n*c['s_chi2']+c['lap_s_chi2'])
          -epsilon**4*(Q(9,2)*c['chi2_gradient']+Q(3,2)*n*n*c['chi4']))
    C=-DELTA*hF-D
    E=epsilon**2*c['chi2']/2
    return H,D,J,hF,C,E


def concentrated_fields():
    horizontal,accepted_chi,_=ctr.geometry()
    one={f.ORIGIN:f.QQ_I(1)}
    sx,sy=ctr.wave((1,0,0),True),ctr.wave((0,1,0),True)
    base=f.scale(Q(1,4),f.mul(f.add(one,sx),f.add(one,f.scale(-1,sy))))
    rows=[]
    for m in (2,3,4):
        chi=ctr.power(base,m)
        if m==2:f.equal(chi,accepted_chi,'TGS1: the envelope generalizes the accepted actual witness')
        require(full_constants(m,horizontal,chi)==constants(m),
                'TGS1: complete rational Fourier fields independently verify every moment')
        if m==2:
            continue
        n,epsilon=m**3,Q(1,m)
        w=[horizontal[0],horizontal[1],f.scale(epsilon,f.mul(chi,ctr.wave((n,0,0))))]
        record=tr.physical_fixture('concentrated_'+str(m),w,[{},{},{}],Q(1))
        H,D,J,hF,C,E=rates(m)
        require(Q(record['complete_heat'])==H and Q(record['complete_diffusion'])==D
                and Q(record['J'])==J and Q(record['retained_thermal_margin'])==C
                and Q(record['intrinsic_joint'])==0 and Q(record['intrinsic_pressure_work'])==0,
                'TGS2: the actual full NS rate equals the complete separated heat bill')
        cutoff=H/(H+C)
        require(H>0 and C>0 and cutoff>GEOMETRIC_CUTOFF
                and H-GEOMETRIC_CUTOFF*(H+C)>0,
                'TGS2: every weight retaining the coupled first depletion fails on this actual heat history')
        record.update(m=m,n=n,epsilon=str(epsilon),full_heat_quartic_rate=str(hF),
            failed_weight_interval='0<=beta<'+str(cutoff),cutoff=str(cutoff),
            strict_margin_at_coupled_cutoff=str(H-GEOMETRIC_CUTOFF*(H+C)),
            existing_all_time_original_allowance=str(Q(11,3)*E))
        rows.append(record)
    return rows


def unbounded_weight_test():
    m=sym.symbols('m',positive=True,integer=True)
    beta=sym.symbols('beta',nonnegative=True)
    sigma,tau=sym.symbols('sigma tau',nonnegative=True)
    c=closed_moments(m);n=m**3
    require(sym.factor(c['b_chi2']+(8*m**3-6*m-1)/(2*(m+1)*(2*m+1)**2))==0
            and sym.factor(c['s_chi2']-(4*m+1)/((m+1)*(2*m+1)))==0
            and sym.factor(c['chi2_gradient']-2*m*m/(8*m-1))==0,
            'TGS3: exact concentrated Bernoulli, speed and derivative moments')
    H=-sym.Rational(9,4)*sigma/m**4-6*(
        (c['b_gradient']/2+n*n*c['b_chi2']/2+c['rho_chi2']/4)/m**6
        +tau*(3*c['chi2_gradient']/16+n*n/16)/m**8)
    D=sym.Rational(23,4)*sigma/m**4+(
        c['s_gradient']/2+n*n*c['s_chi2']/2+c['correction_chi2']/2)/m**6
    D+=9*tau*(3*c['chi2_gradient']/8+n*n/8)/m**8
    hF=-5*sigma/m**4+(-2*c['s_chi2']-2*c['s_gradient']
        -2*n*n*c['s_chi2']+c['lap_s_chi2'])/m**6
    hF-=tau*(sym.Rational(9,2)*c['chi2_gradient']+sym.Rational(3,2)*n*n)/m**8
    C=-sym.Rational(5,2)*hF-D
    for cap in (0,(4*m+1)**2):
        for fourth in (0,1):
            corner={sigma:cap,tau:fourth}
            require(sym.factor(sym.limit(H.subs(corner),m,sym.oo)-3)==0
                    and sym.factor(sym.limit(C.subs(corner),m,sym.oo))==0,
                    'TGS3: all moment-cap corners give complete heat limit three and margin limit zero')
    bill=sym.factor((1-beta)*H-beta*C)
    sigma_price=-sym.Rational(9,4)*(1+2*beta)/m**4
    tau_price=-(1+6*beta)*(sym.Rational(9,8)*c['chi2_gradient']/m**8
                          +sym.Rational(3,8)/m**2)
    require(sym.factor(sym.diff(bill,sigma)-sigma_price)==0
            and sym.factor(sym.diff(bill,tau)-tau_price)==0,
            'TGS3: elementary moment caps give a signed complete lower bill')
    lower=sym.factor(bill.subs({sigma:(4*m+1)**2,tau:1}))
    require(sym.factor(sym.limit(lower,m,sym.oo)-3*(1-beta))==0,
            'TGS3: every fixed weight below one has an actual large-envelope positive heat bill')
    return dict(moment_caps='0<=M4/M2<=1; 1/M2<=(4m+1)^2 from the largest binomial coefficient',
        normalized_bill='[(1-beta)H-beta*C_heat]/(m^4*M2)',
        normalized_heat_limit='3',normalized_thermal_margin_limit='0',
        complete_lower_bound=str(lower),limit='3*(1-beta)',
        actual_scope='Every fixed 0<=beta<1: sufficiently large integer m gives positive full initial NS bill W_beta\'+D_J on a globally regular actual cellular history; analytic continuity supplies a positive interval.',
        not_refuted='Finite original allowances, datum-dependent/evolving weights, original-family reachability or global regularity.')


def evolving_control_test():
    U=old.original(Q(3,2),0,Q(-2,3))
    w=tr.se.Series.vsum(f.fixture(),old.original(Q(1,3),Q(2,5),Q(-3,7)),
        [{f.ORIGIN:f.QQ_I(Q(1,11))},{f.ORIGIN:f.QQ_I(Q(-2,7))},
         {f.ORIGIN:f.QQ_I(Q(3,13))}])
    physical=tr.physical_fixture('activation_nonzero',w,U,Q(2,7))
    s=f.dot(w,w);b=f.add(old.pressure(w),f.scale(Q(1,2),s))
    F,J=tr.pair(s,s),tr.pair(s,s)/4+3*tr.pair(b,b)
    R=DELTA*F-J;receiver=ctr.bh.gradient(w)
    heat=[f.scale(Q(2,7),f.lap(v)) for v in w]
    N=rc.bilinear(w,w)
    L1,L2=rc.bilinear(U,w),rc.bilinear(w,U)
    L=tr.se.Series.vsum(L1,L2)
    full=tr.se.Series.vsum(heat,N,L)
    rc.equal_vectors(full,tr.se.Series.vsum(old.rhs(tr.se.Series.vsum(U,w),Q(2,7)),
        tr.se.Series.vscale(-1,old.rhs(U,Q(2,7)))),
        'TGS4: both pressure-projected parent legs reconstruct the actual relative NS equation')
    Ds=tr.inner(f.grad(s),f.grad(s))
    Z=tr.pair(s,f.add(*(f.mul(v,v) for row in f.jac(w) for v in row)))
    D=Q(2,7)*(Ds/2+Z+6*tr.inner(f.grad(b),f.grad(b)))

    def variation(v):
        ws=f.dot(w,v)
        dF=4*tr.pair(s,ws)
        dp=tr.se.sp.old.pressure_cross(w,v)
        dJ=dF/4+6*tr.pair(b,f.add(dp,ws))
        require(dJ==tr.inner(receiver,v),
                'TGS4: complete pressure-leg and projected-receiver variations agree')
        return dF,dJ

    hF,hJ=variation(heat);nF,I=variation(N);pF,P=variation(L)
    p1F,p1J=variation(L1);p2F,p2J=variation(L2)
    C,H=-DELTA*hF-D,hJ+D
    require(all(value!=0 for value in (R,nF,I,p1F,p1J,p2F,p2J))
            and pF==p1F+p2F and P==p1J+p2J
            and Q(physical['complete_heat'])==H
            and Q(physical['retained_thermal_margin'])==C,
            'TGS4: nonzero intrinsic, activation and both interacting parents exercise the full balance')
    rows=[]
    for beta,speed in [(Q(0),Q(0)),(GEOMETRIC_CUTOFF,Q(1,7)),
                       (GEOMETRIC_CUTOFF,Q(-2,9)),(Q(1),Q(0))]:
        gradient=tr.se.Series.vsum(tr.se.Series.vscale(1-beta,receiver),
                tr.se.Series.vscale(10*beta,[f.mul(s,v) for v in w]))
        direct=tr.inner(gradient,full)+speed*R+D
        intrinsic=(1-beta)*I+DELTA*beta*nF
        thermal=(1-beta)*H-beta*C
        parents=(1-beta)*P+DELTA*beta*pF
        require(direct==intrinsic+thermal+parents+speed*R,
                'TGS4: the complete actual source retains both parents and full activation work')
        fullR=DELTA*(hF+nF+pF)-(hJ+I+P)
        parentR=DELTA*pF-P
        require(intrinsic+thermal+speed*R-(I+H)
                    ==beta*fullR+speed*R-beta*parentR,
                'TGS4: composing complete switches telescopes; activation cannot create fresh credit')
        rows.append(dict(beta=str(beta),speed=str(speed),complete_intrinsic=str(intrinsic),
            complete_heat=str(thermal),complete_parent=str(parents),
            activation_work=str(speed*R),full_bill=str(direct)))
    return dict(full_3D_fixtures=rows,
        physical=physical,
        independent_parent_legs=[dict(quartic_rate=str(p1F),joint_rate=str(p1J)),
                                 dict(quartic_rate=str(p2F),joint_rate=str(p2J))],
        exact_balance='W_beta\'+D_J=(1-beta)I_J+10beta Q_p+(1-beta)H_J-beta C_heat+P_beta+beta\'R',
        complete_switch_identity='C_beta-(I_J+H_J)=(beta R)\'-beta DR[L_Uw]; C_beta includes beta\'R.',
        parent='P_beta=(1-beta)DJ[L_Uw]+(5/2)beta DF[L_Uw]',
        seam='Full fluid, reference, beta, phases and spent original account must match; beta\'R is not new credit.',
        conditional_consumer='If one original R_H and 0<=theta<1 pay integral(C_beta-E_alpha)<=R_H+theta integralD_alpha before every same-datum prefix, W_beta>=F/4 and |P_beta|<=4C_*g_W W_beta give W_beta(T)<=[W_beta(0)+max(R_H,0)]exp(4C_*G_W0), hence the existing periodic continuation premise. The history premise is OPEN.',
        paid_cellular_calibration='For every C1 beta in[0,1] on the invariant cellular class, W_beta(T)+integralD_J<=10*(J0+R_cell0), by the accepted full all-time cellular payment. Analytic; signed bills including activation remain, no fresh bank.',
        remaining='Full independent original coupled-family renewal and general data are OPEN.')


def main():
    physical=concentrated_fields()
    root=Path(__file__).resolve().parent
    predecessor=root/'tracefree_thermal_reserve_results.json'
    require(hashlib.sha256(predecessor.read_bytes()).hexdigest()==INHERITED_RECEIPT,
            'TGS5: the accepted complete original-family receipt is unchanged')
    certified=json.loads(predecessor.read_text())
    require(certified['source_sha256']==hashlib.sha256((root/'tracefree_thermal_reserve.py').read_bytes()).hexdigest(),
            'TGS5: original full coupled-family recurrence source is pinned')
    for name,digest in certified['dependencies_sha256'].items():
        require(hashlib.sha256((root/name).read_bytes()).hexdigest()==digest,
                'TGS5: inherited exact physical inputs remain unchanged')
    require(certified['original_coupled_family']['formal']['intrinsic_joint'][-1]
                =='-607*A**2*B**6*C**2/5645376'
            and certified['original_coupled_family']['formal']['intrinsic_reserve_recharge'][-1]
                =='5227*A**2*B**6*C**2/5645376',
            'TGS5: the full inherited family law gives the exact fixed-weight threshold')
    report=dict(actual_concentrated_fields=physical,unbounded_weights=unbounded_weight_test(),
        evolving_control=evolving_control_test(),
        original_family_first_coefficient='(5227*beta-607)*A^2*B^6*C^2/5645376',
        geometric_depletion_weights='0<=beta<607/5227',
        fixed_blend_obstruction='No fixed beta in[0,1] both pays every complete 3D heat bill instantaneously and retains the negative first original coupled-family intrinsic coefficient.',
        trust='Exact complete moments, fields, variational directions and inherited NS recurrences; actual local intervals, all-time calibration, asymptotic barrier and conditional continuation analytic, not new Lean.',
        full_family_closed=False,general_data_closed=False,
        inherited_receipt_sha256=hashlib.sha256(predecessor.read_bytes()).hexdigest(),
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    report['dependencies_sha256']=dict(sorted((p.name,hashlib.sha256(p.read_bytes()).hexdigest())
        for module in tuple(sys.modules.values()) if (name:=getattr(module,'__file__',None))
        and (p:=Path(name).resolve()).parent==root and p!=Path(__file__).resolve()))
    Path(__file__).with_name('thermal_geometry_switch_results.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(status='Complete thermal activation and fixed-blend checks passed',
        actual_fields=len(physical),fixed_geometric_cutoff=str(GEOMETRIC_CUTOFF),
        actual_heat_cutoffs=[r['cutoff'] for r in physical],source_sha256=report['source_sha256']),indent=2),flush=True)


if __name__=='__main__':main()
