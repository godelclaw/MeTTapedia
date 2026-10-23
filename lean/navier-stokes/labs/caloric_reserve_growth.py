#!/usr/bin/env python3
"""An all-mode counterexample to bare caloric-reserve monotonicity.

On the normalized period-2pi torus, at viscosity1, set
  W=(sin z,sin x,sin y), u0=16(W-N(W)), N(u)=-Pi(u.grad u).
This real, mean-zero, divergence-free datum genuinely depends on3 spatial
coordinates. Its full nonlinear source has54 modes and its canonical
pressure has32. The actual unforced energy and critical moment initially
decrease. Nevertheless its caloric-parent reserve has right derivative
strictly greater than250 along the actual local unforced NS solution.

The reserve and its derivative identity are the analytic constructions in
caloric_parent_forecast, not new Lean declarations. With a_s=exp(s Delta)u,
  f_s=Delta f-Pi(a_s.grad f), f_0=u,
  Rc(u)=2 integral_0^infinity ||Lambda^(3/2)f_s||_2^2 ds.
For actual NS velocity h=Delta u+N(u), the relative sensitivity obeys
  z_s=Delta z-Pi(a_s.grad z)-Pi((exp(s Delta)N(u)).grad f), z_0=0.
Writing C_a(b,c)=-2<Lambda b,Pi(a.grad c)> and L=||Lambda^(3/2)u||_2^2,
  Rcprime+2L=I_c=integral[C_n(f,f)+C_a(z,f)+C_a(f,z)]ds.
The heated full nonlinear source is retained, rather than substituted by
N(exp(s Delta)u). Both receiver positions and their shared phases remain.

The integrator proposes dyadic coefficients. The represented curve is an
exact continuous degree7 polynomial on each interval: its higher
coefficients are stored dyadics, while its two lower coefficients enforce
literal shared endpoints. Complete H^-1 residuals include every output
of the projected Fourier operators, both inside and outside the head.
An exact odd quotient reduces cost while preserving the full3D equation.
The extension Pi(a.grad Pi f) is skew on the whole mean-zero state space;
the exact physical trajectory remains transverse. Approximate transverse
error is therefore charged without assuming projected rounded endpoints.

The inherited IEEE binary64 norm, summation and combination primitives
come from pressure_prefix_certificate. Matrix assembly and sparse dot
roundoff have explicit operator norm bounds. Exponentials have rational
Taylor/range-reduction enclosures. A degree8 centered exponential
polynomial makes the observed integrand degree22;12-point Gauss-Legendre
quadrature is exact for that polynomial. Its nodes are enclosed by12
disjoint rational sign brackets exhausting the roots of P12; weights,
node perturbations, polynomial evaluations and signed sums are enclosed.
The exponential replacement error is charged separately in both residual
and output. No solver tolerance is a PDE hypothesis.

If the complete residual costs are Jf,Jg, energy comparison gives
  integral ||grad(f-F)||_2^2 <= Jf,
  integral ||grad(z-Z)||_2^2 <= 2V^2 Jf+2Jg,
where U=40,V=896 are proved pointwise caps for the heated parent/source.
Put If=576/2,Ie=Jf,Iz=V^2 If,Ieps=2V^2 Jf+2Jg. The full output error is
 4V sqrt(Ie If)+2V Ie+4U sqrt(Ieps If)
 +4U sqrt(Ie Iz)+4U sqrt(Ie Ieps).
This includes the products of both approximate-state errors. Endpoint
energy errors and the exact source shells1,2,5,6 pay every remaining age.
Thus the finite witness supplies an analytic/computational PDE certificate,
not merely a finite-mode forecast and not a Lean kernel certificate.

A positive result refutes Rcprime<=0 and the stronger universal static
price I_c<=theta L with theta<2 and zero allowance. It does not refute a
finite original-data payment for complete histories, construct blowup, or
supply a finite-energy whole-space example. The NS velocity is not replaced
by the auxiliary linear evolution: its actual local tangent supplies the
sensitivity equation. The arbitrary-data history estimate remains open.
"""

import argparse
from fractions import Fraction as Q
from math import factorial, comb
import json
import time
import numpy as np
from scipy.integrate import DOP853
from scipy.sparse import vstack
import sympy as s
from scipy.sparse import coo_matrix
import frozen_transport_reserve as fr
from pressure_prefix_certificate import (add, mul, norm, total_upper, up, down,
                                        combine, arithmetic_check, require, U as UNIT)
from pressure_polynomial_enclosure import rational_upper as ru, sqrt_upper as su

def datum():
    W=fr.h.waves([((0,0,1),(1,0,0),False),((1,0,0),(0,1,0),False),
                  ((0,1,0),(0,0,1),False)])
    nonlinear,_=fr.c.nonlinear(W)
    return fr.add(W,fr.scale(-1,nonlinear))


def zero(expr,label):
    if s.simplify(s.expand(expr))!=0:raise ArithmeticError(label)


def source_geometry():
    f=fr.f
    S=[fr.c.harmonic(tuple(int(i==j) for i in range(3)),False) for j in range(3)]
    C=[fr.c.harmonic(tuple(int(i==j) for i in range(3)),True) for j in range(3)]
    mul=lambda *xs:__import__('functools').reduce(f.mul,xs)
    u=[f.add(S[(i+2)%3],mul(S[(i+1)%3],C[(i+2)%3])) for i in range(3)]
    for i in range(3):fr.f.equal(u[i],datum()[i],'the fixed datum agrees in both exact representations')
    N,p=fr.c.nonlinear(u)
    expected=f.add(f.scale(2,mul(*C)),f.scale(-s.Rational(1,3),f.add(*(
        mul(S[i],C[(i+1)%3],S[(i+2)%3],C[(i+2)%3]) for i in range(3)))))
    f.equal(p,expected,'the complete pressure with all quartic input interactions')
    for i in range(3):
        j=(i+1)%3;k=(i+2)%3
        F=mul(S[j],f.add(f.scale(-1,C[k]),mul(S[j],S[k])))
        T1=f.scale(s.Rational(1,3),mul(f.add(mul(C[i],C[i]),f.scale(-1,mul(S[i],S[i]))),S[j],C[k]))
        T2=f.scale(s.Rational(2,3),mul(C[j],S[k],f.add(mul(S[i],S[j]),f.scale(-1,mul(C[i],C[k])))))
        f.equal(N[i],f.add(F,T1,T2),'full nonlinear source has the claimed pressure cancellation')
    shell=lambda field,rate:[{k:z for k,z in row.items() if sum(x*x for x in k)==rate} for row in field]
    W=[S[(i+2)%3] for i in range(3)]
    N0=[f.scale(-1,mul(S[(i+1)%3],C[(i+2)%3])) for i in range(3)]
    f5=[f.scale(-s.Rational(1,2),mul(
        fr.c.harmonic(tuple(2*int(j==(i+1)%3) for j in range(3)),True),S[(i+2)%3])) for i in range(3)]
    for i in range(3):
        f.equal(shell(N,1)[i],f.scale(s.Rational(1,2),W[i]),'exact first-shell nonlinear parent')
        f.equal(shell(N,2)[i],N0[i],'exact second-shell nonlinear parent')
        f.equal(shell(N,5)[i],f5[i],'exact fifth-shell nonlinear parent')
    if set(sum(x*x for x in k) for k in fr.modes(N))!={1,2,5,6}:raise ArithmeticError('all source shells retained')
    a,b,c=s.symbols('a b c',real=True)
    scalar=a+b+c-a*b-b*c-c*a
    zero(1-scalar-((1-a)*(1-b)*(1-c)+a*b*c),'base cyclic source norm at most1')
    T=(1-b)*c*(1+b-c)+(1-c)*a*(1+c-a)+(1-a)*b*(1+a-b)
    vandermonde=(a-b)*(b-c)*(c-a)
    zero(T-a*(1-a)-b*(1-b)-c*(1-c)-vandermonde,'the cyclic pressure-tail estimate')
    zero(s.Rational(1,4)-a*(1-a)-(a-s.Rational(1,2))**2,'three unit-interval quadratic gaps')
    d,t=s.symbols('d t',nonnegative=True)
    zero(d**3/4-d*t*(d-t)-d*(t-d/2)**2,'ordered unit-interval Vandermonde bound')
    zero((1-d**3)/4-(1-d)*(1+d+d*d)/4,'range at most1 bounds the cubic gap')
    x,y,z,w=s.symbols('x y z w',real=True)
    zero((x*x+y*y)*(z*z+w*w)-(x*z-y*w)**2-(x*w+y*z)**2,
         'the pointwise two-factor Cauchy identity')
    zero(2*fr.hr.sobolev_pair(u,N,0),'actual nonlinear kinetic work vanishes')
    critical=2*fr.hr.sobolev_pair(u,N)
    zero(critical-s.Rational(3,2)*(1-s.sqrt(2)),'the actual critical moment initially depletes at every amplitude')
    return dict(input_modes=len(fr.modes(u)),nonlinear_modes=len(fr.modes(N)),pressure_modes=len(p),
                energy=str(fr.hr.sobolev_pair(u,u,0)),gradient_energy=str(fr.hr.sobolev_pair(u,u,2)),
                critical=str(fr.hr.sobolev_pair(u,u)),dissipation=str(fr.hr.sobolev_pair(u,u,3)),
                nonlinear_critical_work=str(s.simplify(critical)),
                parent_infinity_cap='5/2',nonlinear_infinity_cap='7/2',
                cap_proof='pointwise unit-circle Cauchy; norm F<=sqrt6, norm T1<=1/3, norm T2<=2/3',
                physical_NS_kinetic_energy_decreases=True,physical_NS_critical_moment_decreases=True,
                source_checks_only=True)


def model(N):
    u=datum();source,pressure=fr.c.nonlinear(u)
    for v in [u,source]:
        require(all(not z.x for row in v for z in row.values()),'Exact odd imaginary coefficients')
        for k in fr.modes(v):
            require(fr.coef(v,tuple(-x for x in k))==[-z for z in fr.coef(v,k)],'Exact odd Fourier parity')
    allpoints=[(x,y,z) for x in range(-N,N+1) for y in range(-N,N+1) for z in range(-N,N+1) if x or y or z]
    points=[q for q in allpoints if q>(0,0,0)];index={q:i for i,q in enumerate(points)}
    fullindex={q:(index[q] if q>(0,0,0) else index[tuple(-x for x in q)],1 if q>(0,0,0) else -1) for q in allpoints}
    d0=np.array([sum(t*t for t in q) for q in points],float);d=np.repeat(d0,3)
    outside=set()
    for a in [u,source]:
        for p in fr.modes(a):
            for k in allpoints:
                q=tuple(p[j]+k[j] for j in range(3))
                if q>(0,0,0) and q not in index:outside.add(q)
    outpoints=sorted(outside);outindex={q:i for i,q in enumerate(outpoints)}
    outd=np.repeat(np.array([sum(t*t for t in q) for q in outpoints],float),3)
    P={q:np.eye(3)-np.outer(q,q)/sum(t*t for t in q) for q in points}
    Po={q:np.eye(3)-np.outer(q,q)/sum(t*t for t in q) for q in outpoints}
    def matrices(a):
        inside={};outside_rows={}
        for p in fr.modes(a):
            rate=sum(x*x for x in p);ap=np.array([float(z.y) for z in fr.coef(a,p)])
            for k in allpoints:
                q=tuple(p[i]+k[i] for i in range(3))
                if q<=(0,0,0):continue
                j,sign=fullindex[k];coefficient=-sign*ap.dot(k)
                if coefficient==0:continue
                positive_k=points[j];box=inside if q in index else outside_rows
                ix=index if q in index else outindex;pq=P[q] if q in index else Po[q]
                block=coefficient*(pq@P[positive_k]);rows=box.setdefault(rate,[])
                for a1 in range(3):
                    for b1 in range(3):
                        if block[a1,b1]!=0:rows.append((3*ix[q]+a1,3*j+b1,block[a1,b1]))
        def assemble(box,n):
            result={}
            for rate,rows in box.items():
                i,j,v=zip(*rows);result[rate]=coo_matrix((v,(i,j)),shape=(3*n,3*len(points))).tocsr()
            return result
        return assemble(inside,len(points)),assemble(outside_rows,len(outpoints))
    B,Bo=matrices(u);H,Ho=matrices(source)
    for M in list(B.values())+list(H.values()):
        anti=M.T+M
        require(not anti.nnz or np.max(np.abs(anti.data))<1e-10,'Construction diagnostic; exact skewness follows from projection and divergence')
    def vector(v):
        a=np.zeros(3*len(points))
        for k in fr.modes(v):
            if k<(0,0,0):continue
            require(k in index,'The fixed input and complete nonlinear source fit the retained head')
            a[3*index[k]:3*index[k]+3]=[float(z.y) for z in fr.coef(v,k)]
        return a
    init=vector(u);actual=vector(fr.add(fr.lap(u),source))
    require(np.max(np.abs(-d*init-sum((M@init for M in B.values()),np.zeros_like(init))-actual))<1e-10,'Initial vector-field construction diagnostic')
    E=float(fr.hr.sobolev_pair(u,u,0));L=float(fr.hr.sobolev_pair(u,u,3))
    require(abs(2*np.vdot(init,init)-E)<1e-10,'Odd half-space energy normalization')
    bound=lambda a:sum(np.linalg.norm([float(z.y) for z in fr.coef(a,k)]) for k in fr.modes(a))
    U,V=bound(u),bound(source)
    return locals()


TINY=1e-280


def qlo(x):
    y=float(x)
    return float(down(y)) if Q(y)>x else y


def exp_bounds(x):
    """Exact rational enclosure of exp(-x), x>=0, by range reduction."""
    require(x>=0,'Nonnegative exponential argument')
    count=0;y=x
    while y>Q(1,16):y/=2;count+=1
    term=value=Q(1)
    for j in range(1,21):term*=-y/j;value+=term
    other=value+term*(-y)/21
    lo,hi=min(value,other),max(value,other)
    # Quantize outward to keep exact rational sizes bounded under squaring.
    scale=2**160
    def box(a,b):return Q((a*scale).__floor__(),scale),Q((b*scale).__ceil__(),scale)
    lo,hi=box(lo,hi)
    for _ in range(count):lo,hi=box(lo*lo,hi*hi)
    require(0<=lo<=hi<=1,'Positive range-reduced exponential box')
    return lo,hi


def scalar_poly(values,x):
    ans=Q(0)
    for c in reversed(values):ans=ans*x+c
    return ans


def imul(a,b):
    values=[x*y for x in a for y in b]
    return min(values),max(values)


def interval_poly(values,box):
    ans=(Q(0),Q(0))
    for c in reversed(values):
        a,b=imul(ans,box);ans=a+c,b+c
    return ans


def gauss_nodes():
    """12 disjoint rational sign brackets; degree12 exhausts the roots."""
    import sympy as s
    x=s.Symbol('x');pol=s.Poly(s.legendre(12,x),x)
    p=[Q(str(c)) for c in reversed(pol.all_coeffs())]
    dp=[(j+1)*p[j+1] for j in range(12)]
    proposals,_=np.polynomial.legendre.leggauss(12)
    boxes=[]
    for value in proposals:
        a,b=Q(float(value))-Q(1,2**44),Q(float(value))+Q(1,2**44)
        require(scalar_poly(p,a)*scalar_poly(p,b)<0,'A simple Gauss root bracket')
        for _ in range(35):
            mid=(a+b)/2
            if scalar_poly(p,a)*scalar_poly(p,mid)<0:b=mid
            else:a=mid
        boxes.append((a,b))
    require(all(boxes[i][1]<boxes[i+1][0] for i in range(11)),
            'Twelve distinct roots, exhausting degree12')
    result=[]
    for a,b in boxes:
        dlo,dhi=interval_poly(dp,(a,b));require(dlo*dhi>0,'Derivative away from zero')
        dlo,dhi=min(dlo*dlo,dhi*dhi),max(dlo*dlo,dhi*dhi)
        xlo,xhi=min(a*a,b*b),max(a*a,b*b)
        # Legendre weight2/((1-x^2)Pprime^2), then halve the interval.
        wlo=1/((1-xlo)*dhi);whi=1/((1-xhi)*dlo)
        result.append(((a/2,b/2),(wlo,whi)))
    return result


def column_norms(a):return np.array([norm(a[:,j]) for j in range(a.shape[1])])


class Poly:
    def __init__(self,a,r=None):
        self.a=np.ascontiguousarray(a)
        self.r=np.zeros(a.shape[1]) if r is None else np.array(r,float)
        self.n=column_norms(self.a)
        require(np.isfinite(self.r).all() and (self.r>=0).all(),'Finite nonnegative coefficient radii')
    def bound(self,x=Q(1,2),derivative=False):
        terms=[]
        for j in range(self.a.shape[1]):
            if derivative and j==0:continue
            factor=ru(j*x**(j-1) if derivative else x**j)
            terms.append(mul(factor,add(self.n[j],self.r[j])))
        return total_upper(np.array(terms)) if terms else 0.
    def evaluate(self,node):
        a,b=node;center=float((a+b)/2);delta=max(abs(Q(center)-a),abs(Q(center)-b))
        maxx=max(abs(a),abs(b));out=np.zeros(self.a.shape[0])
        for j in range(self.a.shape[1]-1,-1,-1):out=out*center+self.a[:,j]
        base=self.bound(abs(Q(center)))
        intrinsic=total_upper(np.array([mul(self.r[j],ru(abs(Q(center))**j))
                                       for j in range(self.a.shape[1])]))
        radius=add(intrinsic,mul(ru(delta),self.bound(maxx,True)))
        # The explicitly spelled-out Horner scheme has <=2d operations per term.
        radius=add(radius,add(mul(64*UNIT,base),TINY))
        return out,radius,add(base,radius)


def centered_curve(dense,left,right):
    """High coefficients are dyadics; low ones enforce exact shared endpoints."""
    size=len(left);a=np.zeros((size,8));degree=0
    for i,v in enumerate(reversed(dense.F)):
        a[:,0]+=v
        old=a.copy();a.fill(0);sign=1 if i%2==0 else -1
        a[:,:degree+1]+=.5*old[:,:degree+1]
        a[:,1:degree+2]+=sign*old[:,:degree+1]
        degree+=1
    a[:,0]+=dense.y_old
    rad=np.zeros(8)
    even=[j for j in range(2,8) if j%2==0]
    oddjs=[j for j in range(3,8) if j%2]
    a[:,0],rad[0]=combine([left,right]+[a[:,j] for j in even],
                          [0.]*(2+len(even)),[Q(1,2),Q(1,2)]+[-Q(1,2)**j for j in even])
    a[:,1],rad[1]=combine([right,left]+[a[:,j] for j in oddjs],
                          [0.]*(2+len(oddjs)),[Q(1),Q(-1)]+[-Q(1,2)**(j-1) for j in oddjs])
    return a,rad


class Matrix:
    """Ball around the exact projected rational Fourier transport matrix.

    Each parent is a shift followed by a3x3 projected multiplier. Integer
    frequencies are <=34, projectors use <=3 dot terms, and there are <=64
    parent coefficients. The factor32768u dominates coefficient conversion,
    dot products, both projectors and duplicate-entry assembly, including the
    two possible input signs in the exact odd quotient. This is an operator
    norm bound, not a per-vector empirical comparison. It also bounds entries
    dropped when their computed approximation is zero. A matrix-vector
    product has the separately enclosed row-dot roundoff below.
    """
    def __init__(self,inside,outside,N,l1,scale):
        self.a=vstack([inside,outside],format='csr')*scale
        require(2<=N<=32 and self.a.shape[0]<2**28 and scale in (16,256)
                and np.isfinite(self.a.data).all(),'Declared finite arithmetic range')
        self.delta=ru(Q(32768)*Q(UNIT)*N*l1*scale)
        absolute=abs(self.a)
        rows=np.asarray(absolute.sum(axis=1)).ravel();cols=np.asarray(absolute.sum(axis=0)).ravel()
        self.width=int(max(np.max(np.diff(self.a.indptr)),np.max(np.diff(absolute.tocsc().indptr))))
        gamma=Q(4*(self.width+1),2**53-4*(self.width+1))
        # Sums are nonnegative with at most width entries each.
        schur=su(Q(float(rows.max()))*Q(float(cols.max()))*(1+gamma)**2)
        self.approx=schur;self.op=add(schur,self.delta)
        self.dot_error=ru(gamma*Q(schur))
    def apply(self,P):
        value=self.a@P.a
        errors=[add(mul(self.op,P.r[j]),add(mul(add(self.delta,self.dot_error),P.n[j]),TINY))
                for j in range(P.a.shape[1])]
        return Poly(value,errors)


def add_term(center,radius,magnitude,j,value,error,size,coefficient=Q(1)):
    scalar=float(coefficient);absolute=ru(abs(coefficient))
    center[:,j]+=scalar*value
    radius[j]=add(radius[j],add(mul(absolute,error),mul(16*UNIT,add(magnitude[j],mul(absolute,size)))))
    radius[j]=add(radius[j],TINY)
    magnitude[j]=add(magnitude[j],mul(absolute,size))


def residual(P,Qpoly,BP,BQ,HP,exps,h,d,dfull,l1b,l1h):
    count=len(d);dimension=len(dfull);degree=16
    rc=[np.zeros((dimension,degree)),np.zeros((dimension,degree))]
    rr=[np.zeros(degree),np.zeros(degree)];mag=[np.zeros(degree),np.zeros(degree)]
    for which,state in enumerate([P,Qpoly]):
        for j in range(8):
            v=np.zeros(dimension);v[:count]=d*state.a[:,j]
            err=add(mul(float(d.max()),state.r[j]),mul(4*UNIT,mul(float(d.max()),state.n[j])))
            add_term(rc[which],rr[which],mag[which],j,v,err,mul(float(d.max()),state.n[j]))
            if j:
                v=np.zeros(dimension);v[:count]=state.a[:,j]
                add_term(rc[which],rr[which],mag[which],j-1,v,state.r[j],state.n[j],Q(j)/h)
    for which,groups in enumerate([[(BP,l1b)],[(BQ,l1b),(HP,l1h)]]):
        for group,_ in groups:
            for rate,action in group.items():
                coeff,err=exps[rate]
                for j in range(8):
                    for ell,e in enumerate(coeff):
                        add_term(rc[which],rr[which],mag[which],j+ell,action.a[:,j],action.r[j],action.n[j],e)
    invsqrt=np.empty_like(dfull)
    for eigenvalue in set(dfull):
        root=Q(float(np.sqrt(eigenvalue)));gap=Q(1,2**40)
        require((root-gap)**2<=Q(float(eigenvalue))<=(root+gap)**2,
                'Certified inverse sqrt multiplier on every residual mode')
        invsqrt[dfull==eigenvalue]=ru(1/(root-gap))
    bounds=[]
    for which in range(2):
        norms=[]
        for j in range(degree):
            # Division by sqrt(dfull) is enclosed above. Its rounding and
            # the scalar coefficient radius cost no worse than the L2 radius.
            weighted=rc[which][:,j]*invsqrt
            sizes=add(norm(weighted),add(rr[which][j],mul(8*UNIT,mag[which][j])))
            norms.append(mul(2.**(-j),sizes))
        value=total_upper(np.array(norms))
        brem=total_upper(np.array([mul(ru(exps[r][1]),ru(l1b.get(r,Q(0)))) for r in l1b]))
        value=add(value,mul(brem,[P,Qpoly][which].bound()))
        if which:
            hrem=total_upper(np.array([mul(ru(exps[r][1]),ru(l1h.get(r,Q(0)))) for r in l1h]))
            value=add(value,mul(hrem,P.bound()))
        bounds.append(ru(2*h*Q(value)**2))
    return bounds


def dot_ball(a,ar,an,b,br,bn,weight,weight_error):
    require(a.size<2**28 and np.max(weight)<2**30,'Inner product arithmetic range')
    center=float(np.sum(weight*(a*b)))
    gamma=Q(8*(a.size+1),2**53-8*(a.size+1))
    radius=ru(gamma*Q(float(np.max(weight)))*Q(an)*Q(bn)+Q(TINY))
    wmax=add(float(np.max(weight)),weight_error)
    radius=add(radius,mul(weight_error,mul(an,bn)))
    radius=add(radius,mul(wmax,add(mul(ar,bn),add(mul(br,an),mul(ar,br)))))
    return Q(center)-Q(radius),Q(center)+Q(radius)


def output(P,Z,BP,BZ,HP,exps,h,nodes,weight,weight_error,count):
    total=(Q(0),Q(0))
    for node,wbox in nodes:
        fv,fr,fn=P.evaluate(node);zv,zr,zn=Z.evaluate(node)
        value=(Q(0),Q(0))
        for group,left in [(HP,(fv,fr,fn)),(BP,(zv,zr,zn)),(BZ,(fv,fr,fn))]:
            for rate,A in group.items():
                av,ar,an=A.evaluate(node)
                lo,hi=dot_ball(*left,av[:count],ar,an,weight,weight_error)
                heat=interval_poly(exps[rate][0],node)
                lo,hi=imul((lo,hi),heat)
                value=value[0]+lo,value[1]+hi
        lo,hi=imul(value,wbox)
        total=total[0]+lo,total[1]+hi
    return -4*h*total[1],-4*h*total[0]


def group_l1(field,scale):
    result={}
    for k in fr.modes(field):
        require(max(map(abs,k))<=2,'Parent shifts within the certified construction range')
        r=sum(x*x for x in k)
        for z in fr.coef(field,k):
            require(not z.x,'Exact odd imaginary Fourier coefficients')
            q=Q(str(z.y));zfloat=float(q)
            require(abs(Q(zfloat)-q)<=abs(q)*Q(UNIT),'Declared rational coefficient conversion')
            result[r]=result.get(r,Q(0))+abs(q)*scale
    require(len(fr.modes(field))<=64,'At most64 parent shifts')
    return result


def setup_exp(rates,mid,h):
    result={}
    for r in rates:
        lo,hi=exp_bounds(r*mid);beta=float((lo+hi)/2)
        coefficients=[Q(beta)*(-r*h)**j/factorial(j) for j in range(9)]
        x=Q(r)*h/2
        require(x<=Q(1,2),'Taylor exponential range')
        delta=2*max(abs(Q(beta)-lo),abs(Q(beta)-hi))+2*Q(beta)*x**9/factorial(9)
        result[r]=(coefficients,delta)
    return result


def final_bounds(jf,jg,bill,terminal,E,U,V,T,L):
    If=Q(E)/2;Ie=Q(jf);Ieps=2*Q(V)**2*Ie+2*Q(jg);Iz=Q(V)**2*If
    error=4*Q(V)*Q(su(Ie*If))+2*Q(V)*Ie+4*Q(U)*Q(su(Ieps*If))
    error+=4*Q(U)*Q(su(Ie*Iz))+4*Q(U)*Q(su(Ie*Ieps))
    f,z=terminal
    ef=(Q(su(2*Q(norm(f))**2))+Q(su(Ie)))**2
    ez=(Q(su(2*Q(norm(z))**2))+Q(su(Ieps)))**2
    e={r:exp_bounds(Q(r)*Q(T))[1] for r in [1,2,5,6]}
    sqrt3=Q(su(Q(3)))
    Ut=16*(sqrt3*e[1]+e[2]);Vt=256*(sqrt3*e[1]/2+e[2]+sqrt3*e[5]/2+e[6])
    tail=Vt*ef+4*Ut*Q(su((ef/2)*(ez+Vt*Vt*ef/2)))
    lower=Q(bill[0])-error-tail-2*Q(L)
    return dict(residual_F_upper=jf,residual_Z_upper=jg,output_lower=qlo(bill[0]),
                output_upper=ru(bill[1]),full_PDE_output_error_upper=ru(error),age_tail_upper=ru(tail),
                reserve_derivative_lower=qlo(lower),exact_viscous_cost_upper=ru(2*Q(L)),
                full_PDE_sign_certified=lower>0)


def run(N,T,tol,maxsteps=0):
    arithmetic_check();require(T>0 and tol>0,'Positive age and proposal tolerance')
    start=time.monotonic();geometry=source_geometry();m=model(N)
    n=len(m['d']);d=m['d'];dfull=np.concatenate([d,m['outd']]);weight=np.sqrt(d)
    werr=2.**-40
    for value in set(d):
        sq=Q(float(np.sqrt(value)))
        require((sq-Q(werr))**2<=Q(float(value))<=(sq+Q(werr))**2,'Certified sqrt multiplier')
    l1b=group_l1(m['u'],16);l1h=group_l1(m['source'],256)
    groups={}
    for name,out,sc,l1 in [('B','Bo',16,l1b),('H','Ho',256,l1h)]:
        groups[name]={r:Matrix(M,m[out][r],N,l1[r]/sc,sc) for r,M in m[name].items()}
    nodes=gauss_nodes();y=np.zeros(2*n);y[:n]=16*m['init']
    # The actual initial coefficients are exactly dyadic, not rounded inputs.
    for k in fr.modes(m['u']):
        if k<(0,0,0):continue
        i=m['index'][k]
        for j,z in enumerate(fr.coef(m['u'],k)):
            require(Q(float(y[3*i+j]))==16*Q(str(z.y)),'Exact initial datum')
    def combo(box,t,v,scale):
        ans=np.zeros(n)
        for r,M in box.items():ans+=scale*np.exp(-r*t)*(M@v)
        return ans
    def rhs(t,state):
        f,z=state[:n],state[n:]
        return np.concatenate([-d*f-combo(m['B'],t,f,16),
                               -d*z-combo(m['B'],t,z,16)-combo(m['H'],t,f,256)])
    solver=DOP853(rhs,0.,y,T,rtol=tol,atol=tol/100)
    jf=jg=0.;bill=(Q(0),Q(0));steps=0
    print(json.dumps(dict(status='validation started',N=N,T=T,dimension=n,
                         source_modes=len(fr.modes(m['source'])),pressure_modes=len(m['pressure']),
                         matrix_rounding_enclosed=True,physical_NS_integrator=False,source_geometry=geometry)),flush=True)
    while solver.status=='running':
        left=solver.y.copy();tleft=Q(solver.t);solver.step()
        require(solver.status!='failed','Proposal solver did not fail')
        right=solver.y.copy();tright=Q(solver.t);h=tright-tleft;mid=(tright+tleft)/2
        coeff,rad=centered_curve(solver.dense_output(),left,right)
        P=Poly(coeff[:n],rad);Z=Poly(coeff[n:],rad)
        BF={r:M.apply(P) for r,M in groups['B'].items()};BZ={r:M.apply(Z) for r,M in groups['B'].items()}
        HF={r:M.apply(P) for r,M in groups['H'].items()}
        exps=setup_exp(sorted(set(l1b)|set(l1h)),mid,h)
        r0,r1=residual(P,Z,BF,BZ,HF,exps,h,d,dfull,l1b,l1h)
        jf=add(jf,r0);jg=add(jg,r1)
        lo,hi=output(P,Z,BF,BZ,HF,exps,h,nodes,weight,werr,n)
        da=sum(exps[r][1]*l1b[r] for r in l1b)
        dn=sum(exps[r][1]*l1h[r] for r in l1h)
        pf,pz=Q(P.bound()),Q(Z.bound())
        # Output uses the degree8 exponential polynomial. Pay its separate
        # error against the actual heated parent and nonlinear source.
        exp_output_error=4*h*Q(float(d.max()))*dn*pf*pf+8*h*Q(float(d.max()))*da*pf*pz
        lo-=exp_output_error;hi+=exp_output_error
        # Compress rational interval endpoints outward after each slab.
        bill=(Q(qlo(bill[0]+lo)),Q(ru(bill[1]+hi)))
        steps+=1
        if steps%20==0:
            print(json.dumps(dict(status='continuous slabs enclosed',steps=steps,time=solver.t,
                                  Jf=jf,Jg=jg,I_lower=float(bill[0]),I_upper=float(bill[1]),
                                  seconds=time.monotonic()-start)),flush=True)
        if maxsteps and steps>=maxsteps:break
    L=256*(Q(3,2)+Q(3,2)*Q(su(Q(2))))
    result=final_bounds(jf,jg,bill,(right[:n],right[n:]),576,40,896,solver.t,L)
    result.update(status='complete age enclosed' if solver.status=='finished' else 'partial test only',
                  N=N,T=solver.t,steps=steps,seconds=time.monotonic()-start,
                  analytic_computational_not_Lean=True)
    if solver.status!='finished':result['full_PDE_sign_certified']=False
    if solver.status=='finished':
        require(result['reserve_derivative_lower']>250,
                'The complete PDE enclosure must leave the claimed strict margin')
    print(json.dumps(result,sort_keys=True),flush=True)
    return result


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--N',type=int,default=14);p.add_argument('--T',type=float,default=3.)
    p.add_argument('--tol',type=float,default=1e-11);p.add_argument('--maxsteps',type=int,default=0)
    a=p.parse_args();run(a.N,a.T,a.tol,a.maxsteps)
