"""Exact projected-reference parent work, with rational quadrature receipts.

This supplies a named physical signed-cost consumer. Full velocity-prefix
enclosures remain separate premises, and are never inferred from samples.
"""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
import hashlib
import json
from math import comb
from pathlib import Path
import time
import numpy as np
from scipy.special import roots_legendre

import finer_pressure_reversal as fp
import pressure_prefix_certificate as pc
from pressure_gradient_certificate import shared_velocity
from pressure_operator_enclosure import Ball,linear,product,resize,support_squares
from pressure_polynomial_enclosure import rational_upper,signed_inner,sqrt_upper


def plus(a,b):return a[0]+b[0],a[1]+b[1]
def times(a,b):
    v=[x*y for x in a for y in b];return min(v),max(v)
def scale(a,q):return times(a,(q,q))
def inverse(a):
    pc.require(a[0]*a[1]>0,'Interval reciprocal excludes zero')
    return min(1/a[0],1/a[1]),max(1/a[0],1/a[1])
def power(a,n):
    v=(Q(1),Q(1))
    for _ in range(n):v=times(v,a)
    return v
def evaluate(p,x):
    a=(Q(0),Q(0))
    for c in p[::-1]:a=plus(times(a,x),(c,c))
    return a


def compact(a,bits=112):
    scale=2**bits
    lo=(a[0]*scale).__floor__();hi=(a[1]*scale).__ceil__()
    return Q(lo,scale),Q(hi,scale)


def fifth(q,upper):
    pc.require(q>0,'Positive exact fifth-root argument')
    x=float(q)**.2
    pc.require(np.isfinite(x) and x>0,'Finite root proposal')
    move=np.inf if upper else -np.inf
    while (Q(x)**5<q if upper else Q(x)**5>q):x=float(np.nextafter(x,move))
    return Q(x)


def weight(F):
    lo,hi=F;lo=max(Q(0),lo);hi=max(lo,hi)
    return fifth(1/(1+hi)**3,False),fifth(1/(1+lo)**3,True)


def potential(F):
    lo,hi=F;lo=max(Q(0),lo);hi=max(lo,hi)
    return fifth((1+lo)**2,False),fifth((1+hi)**2,True)


@lru_cache(maxsize=4)
def gauss(n):
    # Numerical roots are proposals only. Exact signs isolate all n roots.
    p0,p1=[Q(1)],[Q(0),Q(1)]
    for k in range(1,n):
        p=[Q(0)]*(k+2)
        for j,a in enumerate(p1):p[j+1]+=(2*k+1)*a/(k+1)
        for j,a in enumerate(p0):p[j]-=k*a/(k+1)
        p0,p1=p1,p
    derivative=[(j+1)*a for j,a in enumerate(p1[1:])]
    proposals=roots_legendre(n)[0];rows=[]
    for node in proposals:
        center=Q(float(node));radius=Q(1,2**48)
        for _ in range(12):
            interval=(center-radius,center+radius)
            a=evaluate(p1,(interval[0],interval[0]))[0]
            b=evaluate(p1,(interval[1],interval[1]))[0]
            if a*b<0:break
            radius*=2
        else:raise ArithmeticError('Root proposal does not have an exact sign bracket')
        pc.require(-1<interval[0]<interval[1]<1 and
                   (not rows or rows[-1]['interval'][1]<interval[0]),
                   'Disjoint n sign brackets exhaust the degree-n roots')
        dp=evaluate(derivative,interval)
        denom=times(plus((Q(1),Q(1)),scale(power(interval,2),Q(-1))),power(dp,2))
        pc.require(denom[0]>0,'Positive Gauss weight denominator')
        rows.append(dict(center=center,interval=interval,radius=radius,
                         weight=compact(scale(inverse(denom),Q(2)))))
    # Norm of the monic Legendre polynomial; Hermite remainder plus Cauchy.
    error=Q(2**(2*n+1),(2*n+1)*comb(2*n,n)**2)
    return rows,error


class ParentEnclosure:
    def __init__(self,n):
        pc.require(n>=16 and n&(n-1)==0,'Power-of-two reference support')
        self.n,self.band=n,(n-1)//3
        self.K=pc.frequency_grid(n);self.k2=np.sum(self.K*self.K,axis=-1)
        self.fft=pc.EnclosedFFT(n);self.large=pc.EnclosedFFT(2*n)
        self.kmax=sqrt_upper(Q(3*self.band**2))
        self.low=(self.k2>0)&(self.k2<=2)
        _,_,shapes=fp.geometry();self.basis=[];self.indices=[]
        for fields in shapes:
            a=np.zeros((n,n,n,3),complex)
            for j,field in enumerate(fields):
                for k,z in field.items():
                    v=complex(float(z.x),float(z.y))
                    pc.require(Q(v.real)==Q(str(z.x)) and Q(v.imag)==Q(str(z.y)),
                               'Exactly represented joint basis coefficients')
                    a[tuple(i%n for i in k)+(j,)]=v
            self.basis.append(a);self.indices.append(np.nonzero(a))
        pc.require(2*self.band+2<n,'Aliased u.grad u outputs cannot enter the parent frequencies')
        pc.require(self.band+2<n//2 and 3*self.band<n,
                   'Full material-parent outputs fit on n; cubic finer fields fit on 2n')

    def projection(self,a):
        # Exact target is the orthogonal low-plus-joint map applied to a.
        moments=[signed_inner(a.center[ix],basis[ix])
                 for basis,ix in zip(self.basis,self.indices)]
        coefficients=[scale(plus(scale(moments[0],Q(16)),scale(moments[1],Q(-8))),Q(1,3)),
                      scale(plus(scale(moments[1],Q(16)),scale(moments[0],Q(-8))),Q(1,3)),
                      scale(moments[2],Q(4))]
        terms=[Ball(a.center*self.low[...,None],0.)];weights=[Q(1)];price=Q(0)
        for basis,(lo,hi) in zip(self.basis,coefficients):
            center=float((lo+hi)/2)
            price+=max(Q(center)-lo,hi-Q(center))/2 # basis norm = 1/2
            terms.append(Ball(basis,0.));weights.append(Q(center))
        b=linear(terms,weights)
        return Ball(b.center,pc.add(pc.add(a.radius,b.radius),rational_upper(price)))

    def finer(self,a):return linear([a,self.projection(a)],[Q(1),Q(-1)])

    def helmholtz(self,a):
        inv=np.divide(1.,self.k2,out=np.zeros_like(self.k2,dtype=float),where=self.k2!=0)
        b=self.K*inv[...,None]*np.sum(self.K*a.center,axis=-1)[...,None]
        return Ball(b,pc.add(a.radius,pc.add(pc.mul(64*pc.U,a.size),1.e-290)))

    def physical(self,a,large=False):
        fft=self.large if large else self.fft
        b,r=fft.physical(resize(a.center,fft.n),a.radius)
        return Ball(b,r,True)

    def derivative(self,a,j,band=None):
        band=self.band if band is None else band
        b=1j*self.K[...,j,None]*a.center
        r=pc.add(pc.mul(band,a.radius),pc.mul(8*pc.U*band,a.size))
        return Ball(b,pc.add(r,1.e-290))

    def spectral(self,a):
        b,r=self.fft.fourier(a.center,a.radius);return Ball(b,r)

    def adv(self,a,db):
        terms=[product(Ball(a.center[...,j:j+1],a.radius,True),db[j],'transport') for j in range(3)]
        return self.spectral(linear(terms,[Q(1)]*3))

    def parent_source(self,u):
        p=self.projection(u);r=linear([u,p],[Q(1),Q(-1)])
        up,rp=self.physical(u),self.physical(r)
        du=[self.physical(self.derivative(u,j)) for j in range(3)]
        dp=[self.physical(self.derivative(p,j,2)) for j in range(3)]
        adv=self.adv(up,du)
        N=linear([adv,self.helmholtz(adv)],[Q(-1),Q(1)])
        # N is used ONLY through its parent projection. Its aliases cannot
        # reach that support, as verified in __init__.
        a,b=self.adv(up,dp),self.adv(rp,dp)
        H=linear([self.projection(N),a,self.helmholtz(a),self.helmholtz(b)],
                 [Q(1),Q(1),Q(-1),Q(-1)])
        H.center[np.any(abs(self.K)>self.band+2,axis=-1)]=0
        return H

    def mean(self,a):
        lo,hi=signed_inner(a.center,np.ones_like(a.center))
        return lo/self.large.volume-Q(a.radius),hi/self.large.volume+Q(a.radius)

    def observations(self,u):
        r=self.finer(u);rp=self.physical(r,True)
        H=self.parent_source(u);hp=self.physical(H,True)
        squares=[]
        for j in range(3):
            a=Ball(rp.center[...,j:j+1],rp.radius,True)
            squares.append(product(a,a,'transport'))
        f=linear(squares,[Q(1)]*3)
        cubic=product(f,rp,'transport')
        F=self.mean(product(f,f,'transport'))
        work=[]
        for j in range(3):
            work.append(product(Ball(cubic.center[...,j:j+1],cubic.radius,True),
                                Ball(hp.center[...,j:j+1],hp.radius,True),'transport'))
        J=self.mean(linear(work,[Q(1)]*3))
        return F,J

    def sizes(self,a,band=None):
        band=self.band if band is None else band
        pc.require(not a.physical and np.all(a.center[np.any(abs(self.K)>band,axis=-1)]==0),
                   'Supported Fourier target and midpoint')
        roots=list(map(lambda z:sqrt_upper(Q(z)),support_squares(band)))
        return dict(L2=pc.add(a.size,a.radius),
                    W0=pc.add(pc.total_upper(pc.vector_sizes(a.center)),pc.mul(roots[0],a.radius)),
                    W1=pc.add(pc.wiener(a.center,self.k2,1),pc.mul(roots[1],a.radius)))

    def caps(self,raw):
        velocity,_=shared_velocity(raw)
        finer=[self.finer(a) for a in velocity]
        vs=[self.sizes(a) for a in velocity];rs=[self.sizes(a) for a in finer]
        rv=self.physical(finer[0],True)
        U0=pc.add(float(pc.vector_sizes(rv.center).max()),pc.mul(self.large.sqrt_volume,rv.radius))
        U0=pc.add(U0,rational_upper(Q(11)*Q(rs[0]['W1'])/(2*self.large.n)))
        U=Q(U0)+sum((Q(a['W0']) for a in rs[1:]),Q(0))
        Er=sum((Q(a['L2']) for a in rs),Q(0))
        Ev=sum((Q(a['L2']) for a in vs),Q(0))
        change=sum((Q(a['L2']) for a in vs[1:]),Q(0))
        H0=self.parent_source(velocity[0])
        H=Q(pc.add(H0.size,H0.radius))+2*Q(sqrt_upper(Q(198)))*(2*Q(vs[0]['L2'])+change)*change
        UrC=sum((Q(2**j)*Q(a['W0']) for j,a in enumerate(rs)),Q(0))
        ErC=sum((Q(2**j)*Q(a['L2']) for j,a in enumerate(rs)),Q(0))
        EvC=sum((Q(2**j)*Q(a['L2']) for j,a in enumerate(vs)),Q(0))
        FC=UrC**2*ErC**2
        pc.require(FC<Q(1,2),'The complete complex disc keeps the weight holomorphic')
        M=4*Q(sqrt_upper(Q(198)))*UrC**2*ErC*EvC**2
        return dict(U=U,Er=Er,Ev=Ev,H=H,M=M,FC=FC)

    def point(self,raw,s):
        tau=(s+1)/2
        coefficients=[Q(comb(5,j))*tau**j*(1-tau)**(5-j) for j in range(6)]
        pairs=[pc.reconstruct(v,self.K,self.k2) for v in raw]
        return Ball(*pc.combine([v for v,_ in pairs],[r for _,r in pairs],coefficients))

    def integrate(self,raw,h,order=None):
        caps=self.caps(raw)
        if order is None:
            for proposal in [8,10,12,14,16,18,20]:
                _,error=gauss(proposal)
                if Q(h)*error*caps['M']/2<Q(1,10**10):
                    order=proposal;break
            pc.require(order is not None,'A complete Cauchy quadrature price fits this slab')
        nodes,error=gauss(order)
        work=(Q(0),Q(0));location_error=Q(0)
        for node in nodes:
            F,J=self.observations(self.point(raw,node['center']))
            value=times(weight(F),J)
            work=compact(plus(work,times(node['weight'],value)))
            location_error+=node['weight'][1]*caps['M']*node['radius']
        price=Q(h)*(error*caps['M']+location_error)/2
        work=scale(work,Q(h)/2)
        work=compact((work[0]-price,work[1]+price))
        caps['gauss_order']=Q(order)
        return work,caps,price


def transfer(row,caps):
    x,y=Q(row['Xmax']),Q(row['Ymax']);U,H=caps['U'],caps['H']
    sy=17*y;rootx=Q(sqrt_upper(x));rooty=Q(sqrt_upper(sy))
    dC=3*U*U*x+3*U*rootx*sy*rooty+sy**3
    dF=4*U**3*x+6*U*U*x*x+4*U*x*rootx*sy*rooty+x*sy**3
    DH=2*Q(sqrt_upper(Q(198)))*(Q(sqrt_upper(Q(11,2)))+caps['Ev'])
    C=U*U*caps['Er']
    dg=dC*(H+DH*x)+C*DH*x+Q(3,5)*dF*C*H
    return dF,dg


def scalar_checks():
    pc.arithmetic_check()
    for n in [4,8,10,12,14,16,18,20]:
        rows,error=gauss(n)
        for degree in range(2*n):
            value=(Q(0),Q(0))
            for row in rows:value=plus(value,times(row['weight'],power(row['interval'],degree)))
            exact=Q(2,degree+1) if degree%2==0 else Q(0)
            pc.require(value[0]<=exact<=value[1],'Every exact Gauss polynomial moment is enclosed')
    for q in [Q(1),Q(3,2),Q(123,100)]:
        pc.require(fifth(q,False)**5<=q<=fifth(q,True)**5,'Independently verified scalar fifth roots')
    return dict(status='Rational roots, weights, exact moments and fifth-root checks passed')


def field_checks():
    finer,legs,shapes=fp.geometry()
    base=fp.ag.cc.initial((3,1,1),sine=False)
    W=fp.c.nonlinear(base)
    seed=fp.evaluate_vector(legs,(3,1,1,Q(1,18),Q(1,12),Q(1,12)))
    tail=fp.m.symmetrize(fp.gp.ap.wave((3,2,1),(2,-3,0),sine=True))
    u=fp.c.addv(base,W,shapes[0],fp.c.scale(fp.scalar(Q(1,2)),shapes[1]),
                 fp.c.scale(2,shapes[2]),seed,tail)
    enc=ParentEnclosure(16);rows=[]
    for sign in [1,-1]:
        field=fp.c.scale(sign,u)
        center=np.zeros((16,16,16,3),complex);square=Q(0)
        for j,a in enumerate(field):
            for k,z in a.items():
                v=complex(float(z.x),float(z.y));center[tuple(i%16 for i in k)+(j,)]=v
                square+=(Q(v.real)-Q(str(z.x)))**2+(Q(v.imag)-Q(str(z.y)))**2
        ball=Ball(center,sqrt_upper(square))
        r=finer(field);v=fp.c.addv(field,fp.c.scale(-1,r))
        N=fp.c.nonlinear(field);pn=fp.c.addv(N,fp.c.scale(-1,finer(N)))
        h=fp.c.addv(pn,fp.hr.solenoidal(fp.hr.adv(field,v)),
                       fp.c.scale(-1,fp.hr.projection(fp.hr.adv(r,v))))
        s=fp.f.dot(r,r)
        Fexact=Q(str(fp.f.mul(s,s).get(fp.f.ORIGIN,fp.f.ZERO).x))
        Jexact=Q(str(fp.pm.pair(fp.m.cubic_velocity(r),h)))
        F,J=enc.observations(ball)
        pc.require(F[0]<=Fexact<=F[1] and J[0]<=Jexact<=J[1],
                   'Full scalar moments enclose independent Gaussian-rational material operators')
        pc.require(Fexact>0 and Jexact!=0,'Informative finer field and complete parent work')
        rows.append(dict(sign=sign,Fexact=str(Fexact),Jexact=str(Jexact),
                         F_width=float(F[1]-F[0]),J_width=float(J[1]-J[0])))
    pc.require(Q(rows[0]['Jexact'])==-Q(rows[1]['Jexact']),
               'The complete source is quadratic while the shared cubic observation changes sign')
    return dict(status='Complete coupled parent and moment fixtures passed',rows=rows,
                scope='Independent exact field fixtures; benchmark reachability is not asserted.')


def joint_source_checks():
    """Independent exact quadratic source and polarized L2 comparisons."""
    finer, _, shapes = fp.geometry()

    def parent(u):
        return fp.c.addv(u, fp.c.scale(-1, finer(u)))

    def source(u):
        r, v, N = finer(u), parent(u), fp.c.nonlinear(u)
        pN = parent(N)
        a, b = fp.hr.adv(u, v), fp.hr.adv(r, v)
        sol = fp.c.addv(pN, fp.hr.solenoidal(a))
        grad = fp.c.scale(-1, fp.hr.projection(b))
        return fp.c.addv(sol, grad), pN, fp.c.addv(fp.hr.solenoidal(a), grad), sol, grad

    base = fp.ag.cc.initial((3, 1, 1), sine=False)
    rows = []
    for frequency in [1, 4, 16]:
        tail = fp.m.symmetrize(fp.gp.ap.wave(
            (3*frequency, 2*frequency, frequency), (2, -3, 0), sine=True))
        u = fp.c.addv(base, shapes[0], fp.c.scale(2, shapes[2]), tail)
        v = fp.c.addv(fp.c.scale(fp.scalar(Q(5, 7)), base),
                     fp.c.scale(fp.scalar(Q(2, 3)), shapes[1]),
                     fp.c.scale(fp.scalar(Q(-1, 5)), tail))
        difference = fp.c.addv(source(u)[0], fp.c.scale(-1, source(v)[0]))
        a, b = fp.c.addv(u, v), fp.c.addv(u, fp.c.scale(-1, v))
        polarized = fp.c.scale(fp.scalar(Q(1, 4)), fp.c.addv(
            source(fp.c.addv(a, b))[0],
            fp.c.scale(-1, source(fp.c.addv(a, fp.c.scale(-1, b)))[0])))
        fp.hr.same(difference, polarized, 'Complete shared quadratic polarization')
        for field in [u, v, a, b]:
            h, pN, mixed, sol, grad = source(field)
            E, Ev, Er = map(fp.pm.energy, [field, parent(field), finer(field)])
            pc.require(E == Ev+Er and fp.pm.pair(sol, grad) == 0,
                       'Parent/remainder and solenoidal/gradient orthogonality')
            pc.require(fp.pm.energy(pN) <= 198*E**2 and
                       fp.pm.energy(mixed) <= 198*Ev*(E+Er) <= 198*E**2 and
                       fp.pm.energy(h) <= 792*E**2,
                       'Complete diagonal source price retains both material legs')
        price = 792*fp.pm.energy(a)*fp.pm.energy(b)
        actual = fp.pm.energy(difference)
        pc.require(0 < actual <= price, 'Complete frequency-independent L2 comparison')
        rows.append(dict(error_frequency=frequency,
                         source_difference_squared=str(actual),
                         polarized_price_squared=str(price)))
    return dict(status='Complete quadratic source and polarized L2 fixtures passed',
                rows=rows, scope='Independent exact fixtures; the general estimate is analytic.')


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    group = p.add_mutually_exclusive_group()
    group.add_argument('--field-check', action='store_true')
    group.add_argument('--source-check', action='store_true')
    args = p.parse_args()
    result = (field_checks() if args.field_check else
              joint_source_checks() if args.source_check else scalar_checks())
    print(json.dumps(result, indent=2))
