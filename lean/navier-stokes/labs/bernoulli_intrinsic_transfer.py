#!/usr/bin/env python3
"""Complete intrinsic Bernoulli renewal and diffusion-paid comparison errors.

Exact Fourier checks retain every source variation. The general perturbation
estimate and transfer to actual NS are analytic, not Lean PDE certificates.
"""
import sys
from pathlib import Path
from fractions import Fraction as Q
from math import comb
import json
import argparse
import hashlib
import sympy as sym
import bernoulli_source_evolution as se
br, f, rc, r = se.br, se.f, se.rc, se.r
add, scale, pair = br.vector_add, br.vector_scale, br.inner
root = br.root

def adjoint_linear(v, a):
    ap=rc.project(a)
    return add([f.adv(v,q) for q in ap],scale(-1,
        [f.add(*(f.mul(f.diff(v[j],i),ap[j]) for j in range(3))) for i in range(3)]))

def second(w,e,h):
    s,p=f.dot(w,w),r.pressure(w)
    se1,sh= f.scale(2,f.dot(w,e)),f.scale(2,f.dot(w,h))
    pe,ph=br.sp.old.pressure_cross(w,e),br.sp.old.pressure_cross(w,h)
    seh,peh=f.scale(2,f.dot(e,h)),br.sp.old.pressure_cross(e,h)
    c=lambda ds,dp:f.add(f.scale(4,ds),f.scale(6,dp))
    t=lambda ds,dp:br.adjoint(f.add(ds,f.scale(2,dp)))
    return add(add([f.mul(c(seh,peh),q) for q in w],
                   add([f.mul(c(se1,pe),q) for q in h],[f.mul(c(sh,ph),q) for q in e])),
               scale(6,add(f.matvec(t(seh,peh),w),
                            add(f.matvec(t(se1,pe),h),f.matvec(t(sh,ph),e)))))

def source(w):
    N=rc.bilinear(w,w)
    return br.rational(pair(br.gradient_variation(w,N),N)
                       +pair(br.gradient(w),rc.linear(w,N)))

def source_gradient(w):
    N=rc.bilinear(w,w);a=br.gradient(w);HN=br.gradient_variation(w,N)
    return add(add(second(w,N,N),br.gradient_variation(w,rc.linear(w,N))),
               add(adjoint_linear(N,a),adjoint_linear(w,add(HN,se.return_gradient(w)))))


def quadratic(X,Y,c):
    V,U,G,C,C1,N,A0,A1,H1,L1,K=[c[k] for k in
        ['V','U','G','C','C1','N','A0','A1','H1','L1','K']]
    b=U*Y+G*X
    return (C*b*b+2*H1*X*X+336*V*N*X*b+84*N*N*X*X+L1*X*X
            +(A1*X+A0*Y)*b+(U*(C*Y+C1*X)+G*C*X)*b
            +N*((C*Y+C1*X)*X+C*X*Y)+84*V*K*X*X)

def higher(X,Y,V,G,Iz):
    total=Q(0)
    for k in range(3,7):
        for j in range(3):
            i=k-j
            if not 0<=i<=4:continue
            if j==2:term=comb(4,i)*V**(4-i)*Y*Y*Iz[i]
            elif j==1:term=2*comb(4,i)*V**(4-i)*G*X*Y*Iz[i-1]
            else:term=comb(4,i)*V**(4-i)*G*G*X*X*Iz[i-2]
            total+=196*term
    return total

def gradient_change(X,Y,z,g,c):
    # Differentiate the positive quadratic price in a solenoidal mean-zero
    # supported test direction Xh=1,Yh=M. The projected gradient has support105.
    M=root(Q(3*105**2));V,G=c['V'],c['GW']
    a=quadratic(Q(1),Q(0),c);d=quadratic(Q(0),Q(1),c)
    b=quadratic(Q(1),Q(1),c)-a-d
    result=2*a*X+b*(Y+M*X)+2*d*M*Y
    # Higher polarized powers have one supported test factor in l2
    # and one time-difference factor in l2; all other inputs use l1.
    for i in range(4):
        for j in range(3):
            if i+j<2:continue
            coeff=4*comb(3,i)*comb(2,j)*V**(3-i)*G**(2-j)
            if j:term=coeff*z**i*g**(j-1)*Y
            else:term=coeff*z**(i-1)*X
            result+=196*term
    for i in range(5):
        for j in range(2):
            if i+j<2:continue
            coeff=2*comb(4,i)*V**(4-i)*G**(1-j)*M
            if j:term=coeff*z**i*Y
            else:term=coeff*z**(i-1)*X
            result+=196*term
    return result


def transfer(fields,old):
    br.require(fields['grid']==256 and fields['input_band']==21,
               'Complete retained source supports fit the alias-free enclosure')
    assert fields['reference_sha256']==old['field_enclosure']['reference_sha256']
    c0={k:Q(v) for k,v in old['field_enclosure']['constants'].items()}
    c=dict(V=c0['W0'],GW=c0['W1'],U=c0['U0'],G=c0['L0'],C=c0['C0'],
           C1=2*(120*c0['U0']*c0['L0']+6*c0['PW1']+6*c0['TW1']),
           N=Q(fields['N_W0']),A0=Q(fields['a_W0']),A1=Q(fields['a_W1']),
           H1=Q(fields['HN_W1']),L1=Q(fields['adj0_W1']),K=Q(fields['DN_W0']))
    L=Q(1,4096)
    coefficients=[{k:Q(v) for k,v in row.items()} for row in old['field_enclosure']['time_coefficients']]
    sums=lambda k:sum(row[k]*L**j for j,row in enumerate(coefficients) if j)
    xt,yt,zt,gt=[sums(k) for k in ['L2','H1','W0','W1']]
    gs=Q(fields['source_gradient_L2_upper'])
    time_linear=gs*xt
    time_quad=quadratic(xt,yt,c)
    time_high=higher(xt,yt,c['V'],c['GW'],[zt**j for j in range(5)])
    reference_lo=Q(fields['source'][0])-time_linear-time_quad-time_high
    gs_uniform=gs+gradient_change(xt,yt,zt,gt,c)
    # Reference coefficient bounds are increased over the time window.
    V,G=c['V']+zt,c['GW']+gt
    U,Gsup=c['U']+zt,c['G']+gt
    # Complete Wiener receiver bounds price time variation of a,N,HN,DN,
    # and the entire L_w*a rather than silently resetting reference state.
    da=[28*((c['V']+zt)**3-c['V']**3),
        84*((c['V']+zt)**2*(c['GW']+gt)-c['V']**2*c['GW'])]
    dn=(V*G-c['V']*c['GW'])
    dN1=(G*G+V*(c0['W2']+sums('W2'))-c['GW']**2-c['V']*c0['W2'])
    h1_change=84*(2*V*G*(c['N']+dn)+V*V*(c0['W1']**2+c['V']*c0['W2']+dN1)
                  -2*c['V']*c['GW']*c['N']-c['V']**2*(c0['W1']**2+c['V']*c0['W2']))
    # Bound the complete gradient-bearing degree-four fields by their
    # known endpoint norm plus the positive degree-four Wiener increment.
    dW2=sums('W2');V2=c0['W2']
    old_a2=168*c['V']*c['GW']**2+84*c['V']**2*V2
    new_a2=168*V*G**2+84*V**2*(V2+dW2)
    l1_change=V*new_a2+2*G*(84*V**2*G)+(V2+dW2)*(28*V**3) \
              -(c['V']*old_a2+2*c['GW']*(84*c['V']**2*c['GW'])+V2*(28*c['V']**3))
    cnew=dict(c,V=V,GW=G,U=U,G=Gsup,
              C=60*U*U+6*(c0['P0']+2*c['V']*zt+zt*zt)
                           +6*(c0['T0']+3*(2*c['V']*zt+zt*zt)),
              C1=2*(120*U*Gsup+6*(c0['PW1']+2*(c['V']*gt+c['GW']*zt+zt*gt))
                                 +6*(c0['TW1']+6*(c['V']*gt+c['GW']*zt+zt*gt))),
              N=c['N']+dn,A0=c['A0']+da[0],A1=c['A1']+da[1],
              H1=c['H1']+h1_change,L1=c['L1']+l1_change,
              K=c['K']+zt*Q(fields['N_W1'])+V*dN1+gt*c['N']+G*dn)
    X,Y,A=[Q(old['window_transfer'][k]) for k in ['original_X_cap','original_Y_cap','original_integrated_H2_cap']]
    CA=Q(156)
    Iz=[L,root(CA*Y)*root(L)*root(root(L))*root(root(A)),
        CA*Y*root(L*A),(CA*Y)*root(CA*Y)*root(root(L))*root(A)*root(root(A)),
        (CA*Y)**2*A]
    linear=gs_uniform*X*L;quad=quadratic(X,Y,cnew)*L
    high=higher(X,Y,V,G,Iz)
    lower=reference_lo*L-linear-quad-high
    row=dict(window_exact=[str(Q(2)-L),'2'],reference_source_lower=str(reference_lo),
             solenoidal_source_gradient_uniform_upper=str(gs_uniform),time_linear=str(time_linear),
             time_quadratic=str(time_quad),time_higher=str(time_high),
             original_X_cap=str(X),original_Y_cap=str(Y),original_integrated_H2_cap=str(A),
             source_linear_error=str(linear),source_quadratic_error=str(quad),source_higher_error=str(high),
             actual_integrated_source_lower=str(lower),scope='Analytic same-original NS transfer with exact arithmetic; no new Lean PDE theorem or complete family payment')
    return row

def exact_checks():
    from math import comb
    weights=sym.Matrix([[i**j for j in range(7)] for i in range(7)]).inv()
    records=[]
    for w,e in [(r.original(1,2,3),r.original(2,-1,1)),
                (add(f.fixture(),r.original(0,1,0)),r.original(Q(2,3),1,-1))]:
        N=rc.bilinear(w,w);a=br.gradient(w);HN=br.gradient_variation(w,N)
        s,p=f.dot(w,w),r.pressure(w);T=br.adjoint(f.add(s,f.scale(2,p)))
        W=br.wiener;V,G=W(w),W(w,1);P0,P1=W([p]),W([p],1)
        T0,T1=W([q for row in T for q in row]),W([q for row in T for q in row],1)
        c=dict(V=V,GW=G,U=V,G=G,C=60*V**2+6*P0+6*T0,
               C1=2*(120*V*G+6*P1+6*T1),N=W(N),A0=W(a),A1=W(a,1),
               H1=W(HN,1),L1=W(adjoint_linear(w,a),1),K=W(rc.linear(w,N)))
        X=br.root(pair(e,e));Y=br.root(sum(pair([f.diff(v,j) for v in e],
                                                 [f.diff(v,j) for v in e]) for j in range(3)))
        Z=br.root(pair([f.lap(v) for v in e],[f.lap(v) for v in e]));z=W(e)
        br.require(z*z<=156*Y*Z,'Mean-zero Fourier-Wiener interpolation')
        vals=sym.Matrix([source(add(w,scale(i,e))) for i in range(7)])
        coeff=list(map(Q,weights*vals));gs=source_gradient(w)
        br.require(coeff[0]==br.rational(pair(se.return_gradient(w),N)),
                   'Both complete intrinsic-source forms agree')
        br.require(coeff[1]==br.rational(pair(gs,e)),
                   'Independent sextic interpolation identifies the complete source gradient')
        val=[br.gradient(add(w,scale(i,N))) for i in range(4)]
        want=scale(2,val[0])
        for k,v in zip([-5,4,-1],val[1:]):want=add(want,scale(k,v))
        rc.equal_vectors(second(w,N,N),want,'Independent cubic second variation')
        q=quadratic(X,Y,c)
        br.require(abs(coeff[2])<=q,'Both pressure and convection legs obey the quadratic price')
        bounds=[]
        for k in range(3,7):
            bound=Q(0)
            for j in range(3):
                i=k-j
                if not 0<=i<=4:continue
                if j==2:b=comb(4,i)*V**(4-i)*Y**2*z**i
                elif j==1:b=2*comb(4,i)*V**(4-i)*G*X*Y*z**(i-1)
                else:b=comb(4,i)*V**(4-i)*G**2*X**2*z**(i-2)
                bound+=196*b
            br.require(abs(coeff[k])<=bound,'Every complete higher source-error power is priced')
            bounds.append(str(bound))
        records.append(dict(coefficients=list(map(str,coeff)),quadratic_price=str(q),
                            higher_prices=bounds,complete_gradient_modes=len(set().union(*gs))))
    return records


def verify_pins(data,source):
    root=Path(__file__).resolve().parent
    pins=dict(data['dependencies_sha256']);pins[source]=data['source_sha256']
    for name,expected in pins.items():
        br.require(Path(name).name==name and (root/name).is_file(),
                   'Source pins name local mathematical dependencies')
        br.require(hashlib.sha256((root/name).read_bytes()).hexdigest()==expected,
                   'The field receipt matches its complete arithmetic source')


def main(args):
    report=dict(exact_checks=exact_checks(),
                scope='Exact algebra and prices; general actual-flow transfer is analytic, not a Lean PDE certificate')
    root=Path(__file__).resolve().parent
    if args.fields:
        fields=json.loads(args.fields.read_text())
        old=json.loads((root/'bernoulli_history_transfer_results.json').read_text())
        verify_pins(fields,'bernoulli_intrinsic_enclosure.py')
        verify_pins(old,'bernoulli_history_transfer.py')
        verify_pins(old['field_enclosure'],'bernoulli_window_enclosure.py')
        result=transfer(fields,old)
        br.require(Q(result['actual_integrated_source_lower'])>0,
                   'Complete actual intrinsic reinforcement on the predeclared original window')
        report.update(actual_transfer=result,field_enclosure=fields,
                      original_history=old)
    report['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    report['dependencies_sha256']=dict(sorted((p.name,hashlib.sha256(p.read_bytes()).hexdigest())
        for mod in tuple(sys.modules.values()) if (name:=getattr(mod,'__file__',None))
        and (p:=Path(name).resolve()).parent==root and p!=Path(__file__).resolve()))
    args.out.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(status='Complete intrinsic-source checks passed',
                         physical_fixtures=len(report['exact_checks']),
                         actual_transfer='actual_transfer' in report,
                         source_sha256=report['source_sha256']),indent=2),flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--fields',type=Path)
    p.add_argument('--out',type=Path,default=Path(__file__).with_name('bernoulli_intrinsic_transfer_results.json'))
    main(p.parse_args())
