"""Reached self-pressure and the complete next signed heat return.

Every Fourier output and heat age is retained. Exact algebra checks the
physical jets and signs for every nonnegative heat discount. Actual local
PDE intervals and the functional identities are analytic, not Lean proofs.
No original-data history allowance is refuted or established.
"""
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import sympy as s
import passive_projection_return as p

f=p.f
Q=p.Q


def need(ok,message):
    if not ok:
        raise ArithmeticError(message)


def radius(k):
    return sum(j*j for j in k)


def grade(v,h=None):
    # A directional input has its OWN output frequency's heat age.
    rows=[]
    for j in range(3):
        row={(k,radius(k),0):a for k,a in v[j].items()}
        if h is not None:
            row.update({(k,radius(k),1):a for k,a in h[j].items()})
        rows.append(row)
    return rows


def add(*rows):
    out=defaultdict(lambda:f.ZERO)
    for row in rows:
        for key,a in row.items():
            out[key]+=a
    return {k:a for k,a in out.items() if a}


def mul(left,right):
    out=defaultdict(lambda:f.ZERO)
    for (k,t,d),a in left.items():
        for (ell,lag,e),b in right.items():
            if d+e<=1:
                key=(tuple(x+y for x,y in zip(k,ell)),t+lag,d+e)
                out[key]+=a*b
    return {k:a for k,a in out.items() if a}


def diff(row,j):
    return {key:f.II*key[0][j]*a for key,a in row.items() if key[0][j]}


def green(row):
    return {key:a/radius(key[0]) for key,a in row.items() if radius(key[0])}


def profile(u,h):
    v=grade(u,h)
    speed=add(*(mul(row,row) for row in v))
    receiver=add(*(diff(mul(speed,v[j]),j) for j in range(3)))
    pressure=green(add(*(diff(diff(mul(v[i],v[j]),i),j)
                         for i in range(3) for j in range(3))))
    index=defaultdict(list)
    for (k,t,d),a in receiver.items():
        index[k].append((t,d,a))
    out=defaultdict(lambda:f.ZERO)
    for (k,t,d),a in pressure.items():
        for lag,e,b in index[tuple(-x for x in k)]:
            if d+e<=1:
                out[(t+lag,d+e)]+=4*a*b
    out={key:a for key,a in out.items() if a}
    need(all(not a.y for a in out.values()),'all scalar heat coefficients are real')
    return out


def direct(u,h):
    pressure=f.tensor_pressure(f.tensor(u,u))
    speed=f.dot(u,u)
    weighted=[f.mul(speed,a) for a in u]
    ph=f.tensor_pressure([[f.add(f.mul(h[i],u[j]),f.mul(u[i],h[j]))
                          for j in range(3)] for i in range(3)])
    wh=[f.add(f.mul(speed,h[i]),f.scale(2,f.mul(f.dot(u,h),u[i])))
        for i in range(3)]
    return (-4*p.inner(weighted,f.grad(pressure)),
            -4*(p.inner(wh,f.grad(pressure))+p.inner(weighted,f.grad(ph))))


def rational_sign(coefficients,sign):
    # For eta>=0 every factor eta+h is positive. A coefficientwise sign
    # certificate for the numerator therefore covers EVERY discount.
    x=s.Symbol('eta')
    denominator=s.Poly(s.prod(x+h for h in coefficients),x)
    numerator=s.Poly(0,x)
    for h,a in coefficients.items():
        quotient,remainder=s.div(denominator,s.Poly(x+h,x))
        need(remainder.is_zero,'every heat denominator is retained exactly')
        numerator+=s.Rational(str(a.x))*quotient
    values=numerator.all_coeffs()
    need(all(sign*c>0 for c in values),'the complete rational numerator has its strict sign')
    encoded=json.dumps([str(c) for c in values],separators=(',',':')).encode()
    return {'sign':sign,'numerator_degree':numerator.degree(),
            'denominator_degree':denominator.degree(),
            'numerator_coefficients_sha256':hashlib.sha256(encoded).hexdigest(),
            'constant_numerator':str(numerator.TC()),
            'leading_numerator':str(numerator.LC())}


def main():
    U=p.vsum(p.sine((0,1,0),(1,0,0)),p.sine((0,0,1),(0,1,0)),
             p.sine((1,0,0),(0,0,1)))
    u=p.vsum(U,p.scale(Q(1)/4,p.sine((0,1,1),(1,0,0))))
    p.physical(u)
    need({(1,0,0),(0,1,0),(0,0,1)}<=set().union(*u),
         'the actual initial datum has three independent frequency directions')
    pressure=f.tensor_pressure(f.tensor(u,u))
    gp=f.grad(pressure)
    B=f.jac(u)
    K=p.project([f.add(*(f.mul(B[j][i],gp[j]) for j in range(3)))
                 for i in range(3)])
    p.physical(K)
    need(all(not row.get((0,0,0),f.ZERO) for v in (u,K) for row in v),
         'the physical seed and complete generated coefficient are mean zero')
    for nu in (Q(1),Q(2)/7):
        ut=p.vsum(p.source(u),p.scale(nu,p.lap(u)))
        ht=p.vsum(p.scale(-Q(1),p.adv(u,u)),p.scale(nu,p.lap(u)))
        utt=p.vsum(p.scale(-Q(1),p.project(p.vsum(p.adv(ut,u),p.adv(u,ut)))),
                    p.scale(nu,p.lap(ut)))
        htt=p.vsum(p.scale(-Q(1),p.vsum(p.adv(ut,u),p.adv(u,ht))),
                    p.scale(nu,p.lap(ht)))
        p.equal(p.vsum(ut,p.scale(-Q(1),p.project(ht))),[{},{},{}],
                'the reached remainder has zero first derivative')
        p.equal(p.vsum(utt,p.scale(-Q(1),p.project(htt))),p.scale(-Q(1),K),
                'the full actual second derivative is -K')
    N=p.source(K)
    p.physical(N)
    pr=profile(K,N)
    heat=profile(K,p.lap(K))
    g,gn=direct(K,N)
    need(sum((a for (h,d),a in pr.items() if d==0),f.ZERO)==g,
         'full heat coefficients recover direct canonical pressure work')
    need(sum((a for (h,d),a in pr.items() if d==1),f.ZERO)==gn,
         'the full next return equals an independent direct differentiation')
    ages={h for h,d in heat}|{h for h,d in pr if d==0}
    for h in ages:
        need(heat.get((h,0),f.ZERO)==pr.get((h,0),f.ZERO),
             'changing the derivative label does not alter the base heat profile')
        need(heat.get((h,1),f.ZERO)==-h*pr.get((h,0),f.ZERO),
             'the heat homological identity holds at EACH age, for every discount')
    base={h:a for (h,d),a in pr.items() if d==0}
    derivative={h:a for (h,d),a in pr.items() if d==1}
    need(g==-Q(252827004469)/209336513450803200,'exact signed self-pressure coefficient')
    c0=sum((a/Q(h) for h,a in base.items()),f.ZERO)
    need(c0==-Q(79105532175221)/957923885550875443200,'exact zero-discount correction')
    next0=sum((a/Q(h) for h,a in derivative.items()),f.ZERO)
    speed=f.dot(K,K)
    result={
        'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'dependencies_sha256':{Path(m.__file__).name:hashlib.sha256(Path(m.__file__).read_bytes()).hexdigest()
                               for m in (p,f)},
        'original_u0':'(sin y+sin(y+z)/4,sin z,sin x)',
        'K':'P[(grad u0)^T grad p0]',
        'actual_remainder':'Z(t)=-t^2 K/2+O(t^3), H(0)=u0, DH=0',
        'K_modes':len(set().union(*K)), 'full_N_K_modes':len(set().union(*N)),
        'G_K':str(g.x),'C5_K':str(c0.x),'Q6_K':str(next0.x),
        'K_F4':str(p.meanprod(speed,speed).x),'K_D4':str(p.quartic_diffusion(K).x),
        'correction_sign_all_eta_nonnegative':rational_sign(base,-1),
        'next_return_sign_all_eta_nonnegative':rational_sign(derivative,1),
        'correction_heat_coefficients':{str(h):str(a.x) for h,a in sorted(base.items())},
        'next_return_heat_coefficients':{str(h):str(a.x) for h,a in sorted(derivative.items())},
        'scope':'exact full operators; analytic actual local periodic NS transfer',
        'limitation':'positive finite return, not a failed diffusion price, history allowance, or blowup',
    }
    print(json.dumps(result,indent=2,sort_keys=True),flush=True)


if __name__=='__main__':
    main()
