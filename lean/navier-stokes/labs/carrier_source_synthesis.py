"""Exact source synthesis and the complete multi-carrier viscous layer.

The local NS realization and its approximation estimates are analytic,
not certified by these finite identities. Initial resources may diverge
with frequency and accuracy. No arbitrary-data continuation is proved.
"""
import hashlib
import json
from fractions import Fraction as F
from pathlib import Path
import sympy as s

import passive_projection_return as p
from reciprocal_pattern_cycles import mode

f,Q=p.f,p.Q
PINS = {
    'passive_projection_return.py': '5dcd7988b9b111dbe05b2baf1ab7d5c6a0d1eac7716960f8d4cdc9cde3ba6f8e',
    'pressure_history_source.py': 'd3310b3afa4bdf02edf9eee8f523edfea9b04f51d1e5f27c01e41c01634a6e42',
    'reciprocal_pattern_cycles.py': 'cf3e44749952fbd3542436424e63e4c0f2efbce2a36cfa514798e41f33a5f97b',
}

cross=lambda a,b:(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
add=lambda a,b:tuple(x+y for x,y in zip(a,b))
scale=lambda c,a:tuple(c*x for x in a)

def project(k,a):
    d=dot(k,k)
    return add(a,scale(-F(dot(k,a),d),k)) if d else a

def wave(k,a,sine):
    return [mode(k,x,sine) if x else {} for x in a]

def pair(n,k,h,lam,cosine=False):
    r=add(k,scale(-1,h));a=scale(lam,cross(n,h));b=cross(n,r)
    if cosine:
        C=p.vsum(p.scale(-Q(1),wave(h,a,True)),wave(r,b,False))
        D=p.vsum(wave(h,a,False),p.scale(-Q(1),wave(r,b,True)))
    else:
        C=p.vsum(wave(h,a,False),wave(r,b,False))
        D=p.vsum(wave(h,a,True),p.scale(-Q(1),wave(r,b,True)))
    A=scale(dot(n,cross(h,k)),cross(n,add(k,scale(-2,h))))
    S=project(k,A)
    for V in (C,D):
        p.physical(V)
        p.need(not f.add(*(f.scale(Q(n[j]),V[j]) for j in range(3))), 'each envelope is transverse to n')
    wanted=wave(k,scale(lam,S),not cosine)
    p.equal(p.vsum(p.source(C),p.source(D)),wanted,'joint phase cancellation reconstructs precisely one target mode')
    return [C,D],S

def compile_mode(n,k,b,cosine=False):
    p.need(dot(k,b)==0 and dot(n,k)!=0 and any(cross(n,k)), 'generic axis and solenoidal target')
    h=next(e for e in ((1,0,0),(0,1,0),(0,0,1)) if dot(n,cross(e,k)))
    _,S=pair(n,k,h,F(1),cosine)
    _,T=pair(n,k,scale(-1,h),F(1),cosine)
    det=dot(S,S)*dot(T,T)-dot(S,T)**2
    D=dot(n,cross(h,k))
    p.need(det==F(16*D**6*dot(n,k)**2,dot(k,k)) and det>0,
           'the exact Gram law proves the two projected polarizations span the target plane')
    c=(dot(b,S)*dot(T,T)-dot(b,T)*dot(S,T))/det
    d=(dot(b,T)*dot(S,S)-dot(b,S)*dot(S,T))/det
    A,_=pair(n,k,h,c,cosine);B,_=pair(n,k,scale(-1,h),d,cosine)
    p.equal(p.vsum(*(p.source(v) for v in A+B)),wave(k,b,not cosine),'complete target polarization is reconstructed')
    return A+B,dict(k=k,b=tuple(map(str,b)),cosine=cosine,c=str(c),d=str(d),gram=str(det))

def choose_axis(modes):
    # For each nonzero k, n(t).k has at most two roots. Since n(t)'s
    # first coordinate is 1, n(t) parallel to k excludes at most one t.
    for t in range(1,3*len(modes)+2):
        n=(1,t,t*t)
        if all(dot(n,k)!=0 and any(cross(n,k)) for k in modes): return n
    raise ArithmeticError('the finite exceptional-axis bound failed')


def compile_target(target,mu):
    p.physical(target)
    p.need(all(f.ORIGIN not in row for row in target),'the target has zero conserved mean')
    modes=sorted(k for k in set().union(*target) if k>tuple(-x for x in k))
    p.need(bool(modes) and mu>0,'the nonzero fixture and viscosity have their stated signs')
    n=choose_axis(modes);envelopes=[];rows=[]
    for k in modes:
        z=tuple(row.get(k,f.ZERO) for row in target)
        for b,cosine in ((tuple(2*F(str(v.x)) for v in z),True),
                         (tuple(-2*F(str(v.y)) for v in z),False)):
            if not any(b):continue
            vs,row=compile_mode(n,k,scale(4*mu,b),cosine)
            envelopes+=vs;rows.append(row)
    p.equal(p.vsum(*(p.source(v) for v in envelopes)),p.scale(Q(4*mu),target),
            'all channels jointly synthesize the same real target with the heat-lifetime weight')
    return n,envelopes,rows

# A phase-profile key is (decay_rate, polynomial_degree, k1,k2,k3,l),
# representing tau^degree exp(-mu*decay_rate*tau) exp(i(k.x+l theta)).
# Multiplication adds all six indices; the time derivative is explicit.
def put(row,k,z):
    if z:row[k]=row.get(k,f.ZERO)+z

def clean(v):return [{k:z for k,z in row.items() if z} for row in v]

def derivative(v,j):
    return [{k:f.II*k[j+2]*z for k,z in row.items() if k[j+2]} for row in v]

def adv(v,w):
    return [f.add(*(f.mul(v[j],derivative(w,j)[i]) for j in range(3))) for i in range(3)]

def projection(v,n,N=None):
    out=[{},{},{}]
    for k in set().union(*v):
        wave=(n if N is None and k[5] else
              tuple(k[j+2]+(N*k[5]*n[j] if N is not None else 0) for j in range(3)))
        vector=tuple(row.get(k,f.ZERO) for row in v);norm=sum(x*x for x in wave)
        c=sum((Q(x)*z for x,z in zip(wave,vector)),f.ZERO)/Q(norm) if norm else f.ZERO
        for j,z in enumerate(vector):put(out[j],k,z-Q(wave[j])*c)
    return clean(out)

def mean(v):return [{k:z for k,z in row.items() if not k[5]} for row in v]

def integral(v,mu):
    out=[{},{},{}]
    for i,row in enumerate(v):
        for k,z in row.items():
            rate,degree=k[:2];p.need(degree==0,'the layer sources are exponential sums')
            heat=k[5]**2
            if rate==heat:put(out[i],(rate,1,*k[2:]),z)
            else:
                c=z/Q(mu*(heat-rate))
                put(out[i],k,c);put(out[i],(heat,0,*k[2:]),-c)
    return clean(out)

def heat_operator(v,mu):
    out=[{},{},{}]
    for i,row in enumerate(v):
        for k,z in row.items():
            rate,degree=k[:2]
            put(out[i],k,Q(mu*(k[5]**2-rate))*z)
            if degree:put(out[i],(rate,degree-1,*k[2:]),degree*z)
    return clean(out)

def fixture(mu):
    target=[{},{},{}]
    specifications=[((1,1,1),(F(1),F(-1),F(0)),False),
                    ((2,-1,1),(F(1),F(1),F(-1)),True)]
    for k,b,cs in specifications:
        target=p.vsum(target,wave(k,b,not cs))
    n,envelopes,rows=compile_target(target,mu)
    H=[{},{},{}];carriers=[]
    for ell,V in enumerate(envelopes,1):
        single=[{},{},{}]
        for i,row in enumerate(V):
            for k,z in row.items():
                for l in (-ell,ell):put(single[i],(ell*ell,0,*k,l),Q(ell)*z/2)
        single=clean(single);carriers.append(single);H=p.vsum(H,single)
    H=clean(H)
    raw=adv(H,H);S=p.scale(-Q(1),projection(raw,n));R0=integral(S,mu);M=mean(R0)
    diagonal=p.vsum(*(p.scale(-Q(1),projection(adv(v,v),n)) for v in carriers))
    cross_source=p.vsum(S,p.scale(-Q(1),diagonal))
    p.need(any(cross_source) and not any(mean(cross_source)),
           'cross-carrier interactions vanish only in the mean and remain in the fast correction')
    longitudinal=f.add(*(f.scale(Q(n[j]),M[j]) for j in range(3)))
    returned=p.scale(-Q(1),[f.mul(longitudinal,z) for z in derivative(H,3)])
    p.need(any(returned),'the generated longitudinal motion returns into the fast carrier')
    R=p.vsum(R0,integral(returned,mu))
    p.equal(heat_operator(R,mu),p.vsum(S,returned),'the full coupled layer equation holds at every encoded time')
    fast=[{k:z for k,z in row.items() if k[5]} for row in R]
    p.need(not f.add(*(f.scale(Q(n[j]),fast[j]) for j in range(3))), 'every fast correction is transverse to n')
    limit=[{} for _ in range(3)]
    for i,row in enumerate(M):
        for k,z in row.items():
            p.need(k[1]==0 and k[0]>=0,'the slow mean contains no secular growth')
            if not k[0]:put(limit[i],k[2:5],z)
    limit=clean(limit)
    p.equal(limit,target,'different carrier rates cancel undesired slow outputs in the complete limiting mean')
    # Complete finite-N pressure projection keeps P_N P_infinity F0=P_N F0.
    F0=p.vsum(p.scale(-Q(1),raw),returned)
    for N in (8,11):
        p.equal(projection(projection(F0,n),n,N),projection(F0,n,N),'the leading complete pressure source survives exact finite-N projection')
    # All generated components start at zero, including resonant return terms.
    atzero=[{} for _ in range(3)]
    for i,row in enumerate(R):
        for k,z in row.items():
            if not k[1]:put(atzero[i],k[2:],z)
    p.need(not any(clean(atzero)),'the profile imports no prepared mean')
    # The physical original field is exactly divergence-free, mean zero,
    # and spectrally remote; the finite check does not certify a PDE N.
    energy=sum((Q(ell*ell)*p.inner(V,V) for ell,V in enumerate(envelopes,1)),f.ZERO)/2
    for N in (17,31):
        original=[{},{},{}]
        for ell,V in enumerate(envelopes,1):
            carrier=mode(tuple(N*ell*j for j in n),N*ell)
            original=p.vsum(original,[f.mul(carrier,z) for z in V])
        p.physical(original)
        p.need(all(dot(k,k)>2500 for k in set().union(*original)),
               'every initial frequency lies strictly above the displayed cutoff fifty')
        p.need(p.inner(original,original)==Q(N*N)*energy,
               'the physical initial energy includes all prepared carrier resources')
    return dict(mu=str(mu),axis=n,carriers=len(envelopes),heat_terms=sum(map(len,H)),
                complete_source_terms=sum(map(len,S)),return_terms=sum(map(len,returned)),
                profile_terms=sum(map(len,R)),target_modes=len(set().union(*target)),
                full_layer_equation=True,mean_limit_reconstructed=True,
                pressure_projection_retained=True,return_nonzero=True,
                initial_energy_over_N_squared=str(energy.x),source_channels=rows)


def symbolic_span():
    n=s.Matrix(s.symbols('n1:4'));k=s.Matrix(s.symbols('k1:4'));h=s.Matrix(s.symbols('h1:4'))
    D=n.dot(h.cross(k));norm=k.dot(k)
    def zero(v,label):
        p.need(all(s.expand(z)==0 for z in v),label)
    zero((n.cross(k)).cross(n.cross(h))+D*n,'general vector triple product')
    a=s.Matrix(s.symbols('a1:4'));b=s.Matrix(s.symbols('b1:4'))
    Ka=norm*a-k*k.dot(a);Kb=norm*b-k*k.dot(b)
    zero(Ka.cross(Kb)-norm*k*k.dot(a.cross(b)),'general projected cross product')
    Ap=D*n.cross(k-2*h);Am=-D*n.cross(k+2*h)
    zero(Ap.cross(Am)-4*D**3*n,'all-mode polarization determinant')
    P,R=s.symbols('P R',real=True)
    p.need(s.trigsimp(s.cos(P)*s.sin(R)+s.sin(P)*s.cos(R)-s.sin(P+R))==0,
           'the paired phases cancel the unwanted difference harmonic before projection')
    return 'Gram(Pk Ap,Pk Am)=16 D^6 (n dot k)^2/|k|^2'


def additional_targets():
    # Include a mode perpendicular to n(1), a mode parallel to n(1),
    # coordinate modes, and both real phases of the same wavevector.
    specifications=[((1,-1,0),(F(1),F(1),F(0)),True),
                    ((1,1,1),(F(2),F(-1),F(-1)),False),
                    ((0,0,1),(F(1),F(0),F(0)),True),
                    ((0,0,1),(F(0),F(1),F(0)),False)]
    target=p.vsum(*(wave(k,b,not cs) for k,b,cs in specifications))
    n,vs,rows=compile_target(target,F(3,5))
    return dict(axis=n,channels=len(rows),envelopes=len(vs),
                complete_target_reconstructed=True)


def main():
    root=Path(__file__).resolve().parent
    for name,pin in PINS.items():
        p.need(hashlib.sha256((root/name).read_bytes()).hexdigest()==pin,
               'the reused exact source has its recorded content')
    result=dict(symbolic_gram_law=symbolic_span(),additional_targets=additional_targets(),
                fixtures=[fixture(F(1)),fixture(F(2,7))],
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                dependency_sha256=PINS,
                scope='exact source synthesis and full phase-layer identities; local PDE estimates remain analytic',
                arbitrary_data_regularity=False,new_Lean_certificate=False)
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__=='__main__':main()
