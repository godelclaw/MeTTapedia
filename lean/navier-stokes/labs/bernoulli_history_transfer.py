#!/usr/bin/env python3
"""Signed Bernoulli-work transfer with viscosity-paid derivative errors.

Complete rational Fourier identities check the first variations. The
general perturbation estimates and actual NS transfer are analytic, not
Lean PDE certificates. Optional field receipts retain their input hashes.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys

import signed_pressure_speed as sp
from reciprocal_pattern_cycles import inner, mean, vector_add, vector_scale
from pressure_polynomial_enclosure import sqrt_upper

f, rc, r = sp.f, sp.rc, sp.r
require = sp.require


def adjoint(scalar):
    return [[{k: -f.QQ_I.convert(Q(k[i]*k[j], sum(q*q for q in k)))*a
              for k,a in scalar.items() if any(k) and k[i]*k[j]}
             for j in range(3)] for i in range(3)]


def gradient(w):
    square, p = f.dot(w,w), r.pressure(w)
    matrix = adjoint(f.add(square, f.scale(2,p)))
    return vector_add([f.mul(f.add(f.scale(4,square),f.scale(6,p)),v) for v in w],
                      vector_scale(6,f.matvec(matrix,w)))


def gradient_variation(w,v):
    square, p = f.dot(w,w), r.pressure(w)
    ds, dp = f.scale(2,f.dot(w,v)), sp.old.pressure_cross(w,v)
    return vector_add(vector_add(
        [f.mul(f.add(f.scale(4,ds),f.scale(6,dp)),q) for q in w],
        [f.mul(f.add(f.scale(4,square),f.scale(6,p)),q) for q in v]),
        vector_scale(6,vector_add(f.matvec(adjoint(f.add(ds,f.scale(2,dp))),w),
                                 f.matvec(adjoint(f.add(square,f.scale(2,p))),v))))


def rational(x):
    if isinstance(x,(int,Q)):
        return Q(x)
    require(not x.y,'Real complete Fourier zero mode')
    return Q(int(x.x.numerator),int(x.x.denominator))


def root(x):
    return Q(sqrt_upper(x))


def wiener(vector,order=0):
    result=Q(0)
    for k in set().union(*vector):
        square=sum(Q(str(a.x))**2+Q(str(a.y))**2
                   for row in vector if (a:=row.get(k,f.ZERO)))
        result+=root(square*sum(q*q for q in k)**order)
    return result


def exact_checks():
    cases=[(r.original(1,1,1),f.fixture()),
           (f.fixture(),r.original(Q(2,3),1,-1)),
           (vector_add(f.fixture(),r.original(0,1,0)),r.original(1,-1,2))]
    reports=[]
    for w,e in cases:
        a=gradient(w);N=rc.bilinear(w,w);aP=rc.project(a)
        H=gradient_variation(w,N)
        transpose=[f.add(*(f.mul(f.diff(w[j],i),aP[j]) for j in range(3))) for i in range(3)]
        GN=vector_add(H,vector_add([f.adv(w,v) for v in aP],vector_scale(-1,transpose)))
        da=gradient_variation(w,e)
        dN=vector_add(rc.bilinear(w,e),rc.bilinear(e,w))
        first=rational(inner(da,N)+inner(a,dN))
        require(first==rational(inner(GN,e)),
                'The intrinsic first error moves its derivative onto the complete reference')
        require(rational(inner(a,e))==sp.joint(sp.variation(w,e)[0]),
                'The full signed stock has the stated variational gradient')
        lap=[f.lap(v) for v in w]
        heatG=vector_add(gradient_variation(w,lap),[f.lap(v) for v in a])
        heatG=vector_add(heatG,vector_scale(-4,[f.mul(f.lap(f.dot(w,w)),v) for v in w]))
        def paid_heat(v):
            return sp.joint(sp.variation(v,[f.lap(q) for q in v])[0])+r.quartic(v)[2]
        # Exact polynomial interpolation: the heat functional is quartic;
        # its derivative at zero equals the signed first-variation coefficient.
        values=[paid_heat(vector_add(w,vector_scale(Q(k),e))) for k in range(5)]
        slope=(-Q(25,12)*values[0]+4*values[1]-3*values[2]
               +Q(4,3)*values[3]-Q(1,4)*values[4])
        require(slope==rational(inner(heatG,e)),
                'Complete heat and radial diffusion retain their signed first variation')
        # Cubic receiver coefficients and all five nonlinear return powers.
        square,p=f.dot(w,w),r.pressure(w)
        s1,p1=f.scale(2,f.dot(w,e)),sp.old.pressure_cross(w,e)
        s2,p2=f.dot(e,e),r.pressure(e)
        a2=vector_add(vector_add(
            [f.mul(f.add(f.scale(4,s1),f.scale(6,p1)),v) for v in e],
            [f.mul(f.add(f.scale(4,s2),f.scale(6,p2)),v) for v in w]),
            vector_scale(6,vector_add(f.matvec(adjoint(f.add(s1,f.scale(2,p1))),e),
                                     f.matvec(adjoint(f.add(s2,f.scale(2,p2))),w))))
        aa=[a,da,a2,gradient(e)];nn=[N,dN,rc.bilinear(e,e)]
        coeff=[sum(rational(inner(aa[i],nn[k-i])) for i in range(4) if 0<=k-i<3) for k in range(6)]
        for t in (Q(-1,3),Q(1,5),Q(3,2)):
            v=vector_add(w,vector_scale(t,e))
            require(rational(inner(gradient(v),rc.bilinear(v,v)))==sum(c*t**k for k,c in enumerate(coeff)),
                    'Every nonlinear error power and every generated Fourier output remains')
        require(coeff[1]==first,'The Taylor stock retains the same signed first error')
        U,G=wiener(w),wiener(w,1)
        pressure=r.pressure(w)
        T=adjoint(f.add(square,f.scale(2,pressure)))
        C=60*U*U+6*wiener([pressure])+6*wiener([q for row in T for q in row])
        X,Y=root(inner(e,e)),root(sum(inner([f.diff(v,j) for v in e],
                                             [f.diff(v,j) for v in e]) for j in range(3)))
        z=wiener(e);A,Nsize=root(inner(a,a)),root(inner(N,N))
        require(inner(da,da)<=(C*X)**2 and inner(a2,a2)<=(84*U*z*X)**2
                and inner(aa[3],aa[3])<=(28*z*z*X)**2,
                'Complete cubic receiver powers satisfy the stated L2 error prices')
        b=U*Y+G*X
        K=wiener(aP,1)
        bounds=[min(A*z*Y,K*X*X)+C*X*b+84*U*z*X*Nsize,
                C*X*z*Y+84*U*z*X*b+28*z*z*X*Nsize,
                84*U*z*z*X*Y+28*z*z*X*b,28*z**3*X*Y]
        require(all(abs(coeff[k+2])<=bill for k,bill in enumerate(bounds)),
                'Each complete higher pressure-return coefficient is paid separately')
        reports.append(dict(first_intrinsic_variation=str(first),
                            complete_intrinsic_error_polynomial=list(map(str,coeff)),
                            higher_return_bounds=list(map(str,bounds)),
                            heat_variation=str(slope),source_modes=len(set().union(*w))))
    # Scalar integral prices use only positive powers of the declared caps.
    CA=26*Q(22,7);Y,Z,L=Q(1,100),Q(1,50),Q(1,4);A=L*Z**2
    bounds=agmon_bills(Y,A,L,CA)
    for j,bill in enumerate(bounds,1):
        require(bill**4 >= (L**4*(CA*Y*Z)**(2*j)),
                'The constant-derivative scalar fixture is paid by the full Agmon/Hölder price')
    return dict(complete_field_fixtures=reports,scalar_agmon_fixture=list(map(str,bounds)),
                scope='Exact algebra and scalar checks; general PDE estimates are analytic')


def agmon_bills(Y,A,L,CA=26*Q(22,7)):
    q=lambda x:root(root(x))
    return (root(CA*Y)*root(L)*q(L)*q(A),
            CA*Y*root(L*A),CA*Y*root(CA*Y)*q(L)*root(A)*q(A))


def remainder(X,Y,z,U,G,C,A,N):
    b=U*Y+G*X
    return A*z*Y+C*X*b+(84*U*X*N+C*X*Y+84*U*X*b)*z \
        +(28*X*N+28*X*b+84*U*X*Y)*z*z+28*X*Y*z**3


def window_transfer(fields,comparison):
    require(fields['nu_exact']=='1/500' and fields['window_exact']==['2047/1024','2'],
            'The declared observer uses the same original viscosity and clock')
    require(fields['reference_sha256']==comparison['reference_sha256']
            and comparison['nu_exact']=='1/500' and comparison['index']==63
            and comparison['amplitudes_exact']==['1','1','1'],
            'The complete NS errors belong to the literal same reference and original seed')
    c={k:Q(v) for k,v in fields['constants'].items()}
    poly=[{k:Q(v) for k,v in p.items()} for p in fields['time_coefficients']]
    nu,L=Q(1,500),Q(1,1024)
    sums=lambda key,start=1:sum(p[key]*L**k for k,p in enumerate(poly) if k>=start)
    X,Y,Z,d0,d1=sums('L2'),sums('H1'),sums('H2'),sums('W0'),sums('W1')
    U,G,C,A0,N=c['U0'],c['L0'],c['C0'],c['a0'],c['N0']
    linear=max(abs(Q(v)) for v in fields['DR'])*L+c['GN']*sums('L2',2)
    rem=remainder(X,Y,d0,U,G,C,A0,N)
    Rlo,Rhi=Q(fields['R'][0])-linear-rem,Q(fields['R'][1])+linear+rem
    hlinear=(C*c['Lap0']+c['Lap_a']+4*U*c['Lap_s'])*X
    hrem=C*X*Z+84*U*X*c['Lap0']*d0+84*U*X*d0*Z \
         +28*X*c['Lap0']*d0**2+28*X*d0**2*Z+2*c['Lap_s_sup']*X**2 \
         +4*(G*X+U*Y)**2+8*(G*X+U*Y)*d0*Y+4*d0**2*Y**2
    refpaid=Rhi+Q(fields['Hpaid'][1])+nu*(hlinear+hrem)
    Ub,Gb,Wb,W1b=U+d0,G+d1,c['W0']+d0,c['W1']+d1
    pchange=2*c['W0']*d0+d0**2
    Cb=60*Ub**2+6*(c['P0']+pchange)+6*(c['T0']+3*pchange)
    da=C*X+84*U*d0*X+28*d0*d0*X
    ga=c['ga']+C*Y+2*(120*U*G+6*c['PW1']+6*c['TW1'])*X \
       +168*(G*d0*X+U*d1*X+U*d0*Y)+56*(2*d0*d1*X+d0*d0*Y)
    Nb=N+U*Y+G*X+d0*Y
    GNb=Cb*Nb+Ub*ga+Gb*(A0+da)
    Lapb=c['Lap0']+Z
    GHb=Cb*Lapb+c['Lap_a']+3*63**2*da \
        +4*Ub*(c['Lap_s']+3*42**2*(2*U*X+d0*X))
    Lapsupb=2*Wb*(c['W2']+sums('W2'))+2*W1b**2
    xe=Q(comparison['control']['Xmax'])+Q(4,10**8)
    ye=Q(comparison['control']['Ymax'])+Q(1,10**6)
    ae=(root(Q(comparison['integrated_H2_upper']))+root(L)*Q(1,10**4))**2
    E1,E2,E3=agmon_bills(ye,ae,L)
    b=Ub*ye+Gb*xe
    EN=GNb*xe*L+84*Wb**2*W1b*xe**2*L+Cb*xe*b*L \
       +(84*Ub*xe*Nb+Cb*xe*ye+84*Ub*xe*b)*E1 \
       +(28*xe*Nb+28*xe*b+84*Ub*xe*ye)*E2+28*xe*ye*E3
    EdeltaZ=root(26*Q(22,7)*ye)*root(root(L))*root(ae)*root(root(ae))
    EH=nu*(GHb*xe*L+Cb*xe*root(L*ae)+84*Ub*xe*Lapb*E1 \
       +84*Ub*xe*EdeltaZ+28*xe*Lapb*E2+28*xe*(26*Q(22,7))*ye*ae \
       +2*Lapsupb*xe**2*L+4*b*b*L+8*b*ye*E1+4*ye**2*E2)
    lower,upper=L*Rlo-EN,L*refpaid+EN+EH
    price=Q(2,5)*(EN+EH)
    require(Rlo>0 and refpaid<0 and lower>0 and upper<0 and price<Q(1,10**6),
            'Actual later intrinsic return, full signed viscous payment and the predeclared original credit')
    return {k:str(v) for k,v in dict(reference_intrinsic_lower=Rlo,reference_paid_upper=refpaid,
        intrinsic_transfer_error=EN,heat_transfer_error=EH,GN_uniform_upper=GNb,GH_uniform_upper=GHb,
        original_X_cap=xe,original_Y_cap=ye,original_integrated_H2_cap=ae,
        actual_integrated_intrinsic_lower=lower,actual_integrated_paid_upper=upper,
        original_weighted_cost_upper=price,fixed_original_credit=Q(1,10**6)).items()}


def main(args):
    report=dict(exact_checks=exact_checks(),
                scope='Analytic viscosity-paid transfer with exact arithmetic; no new Lean PDE theorem or full-family payment')
    fields=comparison=None
    if args.fields or args.comparison:
        require(args.fields and args.comparison,'Both matching field and original NS comparison receipts are required')
        fields=json.loads(args.fields.read_text());comparison=json.loads(args.comparison.read_text())
    else:
        archive=Path(__file__).with_name('bernoulli_history_transfer_results.json')
        if archive.exists():
            previous=json.loads(archive.read_text())
            fields,comparison=previous.get('field_enclosure'),previous.get('comparison')
    if fields is not None:
        require(comparison is not None,'A field receipt retains its matching original comparison')
        rootdir=Path(__file__).resolve().parent
        pins=dict(fields['dependencies_sha256'])
        pins['bernoulli_window_enclosure.py']=fields['source_sha256']
        for name,expected in pins.items():
            require(Path(name).name==name and (rootdir/name).is_file(),
                    'Field source pins name local mathematical dependencies')
            require(hashlib.sha256((rootdir/name).read_bytes()).hexdigest()==expected,
                    'The supplied field receipt matches its complete arithmetic source')
        report['window_transfer']=window_transfer(fields,comparison)
        report['field_enclosure']=fields
        report['comparison']=comparison
    rootdir=Path(__file__).resolve().parent
    report['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    report['dependencies_sha256']=dict(sorted((p.name,hashlib.sha256(p.read_bytes()).hexdigest())
        for mod in tuple(sys.modules.values()) if (name:=getattr(mod,'__file__',None))
        and (p:=Path(name).resolve()).parent==rootdir and p!=Path(__file__).resolve()))
    args.out.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(status='Complete Bernoulli-work transfer checks passed',
                         field_fixtures=len(report['exact_checks']['complete_field_fixtures']),
                         actual_window='window_transfer' in report,source_sha256=report['source_sha256']),indent=2),flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--fields',type=Path);p.add_argument('--comparison',type=Path)
    p.add_argument('--out',type=Path,default=Path(__file__).with_name('bernoulli_history_transfer_results.json'))
    main(p.parse_args())
