#!/usr/bin/env python3
"""Complete field arithmetic for a later signed Bernoulli window.

The input is a stored normalized dyadic Bernstein velocity slab. Its
actual NS comparison is a separate receipt; no PDE or full-family proof
is inferred from the approximate curve. Explicit FFTs retain all outputs.
"""
import sys
from pathlib import Path
from fractions import Fraction as Q
from math import comb, factorial
import argparse
import hashlib,json,time
import numpy as np
import pressure_prefix_certificate as pc
from pressure_operator_enclosure import Ball,resize,linear,product
from pressure_polynomial_enclosure import signed_inner,sqrt_upper,rational_upper

nu=Q(1,500);band=21;grid=128;h=Q(1,32);window=Q(1,1024)
def rq(x):return Q(float(x))
def root(x):return Q(sqrt_upper(x))
def upper(x):return rational_upper(x)
def normball(a):return rq(a.size)+rq(a.radius)
def inner(a,b):
    lo,hi=signed_inner(a.center,b.center)
    volume=grid**3 if a.physical else 1
    err=normball(a)*rq(b.radius)+normball(b)*rq(a.radius)
    return lo/volume-err,hi/volume+err
def interval_sum(*rows):return sum(r[0] for r in rows),sum(r[1] for r in rows)
def scale(row,c):return (c*row[0],c*row[1]) if c>=0 else (c*row[1],c*row[0])
def absinterval(row):return max(abs(row[0]),abs(row[1]))

def exp_mid(t):
    x=-nu*t
    value=sum(x**j/Q(factorial(j)) for j in range(11))
    return float(value)
def theta_rhs_derivative(t,r,value):
    j=np.arange(-band,band+1)
    adjacent=np.zeros_like(value);adjacent[1:]+=value[:-1];adjacent[:-1]+=value[1:]
    result=-.5j*exp_mid(t)*float((-nu)**r)*adjacent
    if r==0:result-=float(nu)*(j*j+1)*value
    return result
def theta_derivatives(t,value,count):
    values=[value]
    for n in range(count):
        values.append(sum(comb(n,r)*theta_rhs_derivative(t,r,values[n-r]) for r in range(n+1)))
    return values
def theta_endpoint():
    steps=8192;dt=Q(1,4096);value=np.zeros(43,complex);value[21]=1
    maximum=Q(0)
    for k in range(steps):
        ds=theta_derivatives(k*dt,value,4)
        value=sum(float(dt**r/Q(factorial(r)))*ds[r] for r in range(5))
        maximum=max(maximum,rq(pc.norm(value)))
    # The exact finite ODE propagator is an L2 contraction. A step has
    # fewer than1024 elementary norm-error factors, including exp conversion.
    b=[nu*(band*band+1)+1]+[nu**j for j in range(1,5)]
    der=[Q(1)]
    for k in range(5):der.append(sum(comb(k,r)*b[r]*der[k-r] for r in range(k+1)))
    error=steps*(Q(1024,2**53)*2+der[5]*2*dt**5/120)
    assert maximum<=2 and error<Q(1,10**8)
    tail=Q(23**2*2**22,factorial(22))*Q(8,7)
    reference_error=2*error+2*tail+der[5]*2*window**5/120+Q(1,10**12)
    assert tail<Q(1,10**10) and reference_error<Q(4,10**8)
    assert 22*reference_error+tail<Q(1,10**6)
    assert 442*reference_error+tail<Q(1,10**4)
    return value,dict(step_exact=str(dt),steps=steps,maximum_L2_upper=str(maximum),
                      fifth_derivative_upper=str(der[5]),global_L2_error_upper=str(error),
                      full_reference_W2_tail_upper=str(tail),
                      complete_reference_error_upper=str(reference_error),
                      declared_complete_L2_cap='1/25000000',declared_complete_H1_cap='1/1000000',
                      declared_complete_H2_cap='1/10000')

class Ops:
    def __init__(self):
        self.fft=pc.EnclosedFFT(grid);self.K=pc.frequency_grid(grid)
        self.k2=np.sum(self.K*self.K,axis=-1)
        self.inv=np.divide(1.,self.k2,out=np.zeros_like(self.k2,float),where=self.k2!=0)
    def physical(self,a):return Ball(*self.fft.physical(resize(a.center,grid),a.radius),True)
    def spectral(self,a,support):
        c,r=self.fft.fourier(a.center,a.radius)
        c[np.any(abs(self.K)>support,axis=-1)]=0
        return Ball(c,r)
    def derivative(self,a,axis,support):
        c=1j*self.K[...,axis,None]*a.center
        return Ball(c,upper(support*rq(a.radius)+Q(8,2**53)*support*normball(a)+Q(1,10**290)))
    def laplace(self,a,support):
        c=-self.k2[...,None]*a.center
        return Ball(c,upper(3*support**2*rq(a.radius)+Q(8,2**53)*3*support**2*normball(a)+Q(1,10**290)))
    def project(self,a):
        c,r=pc.project(a.center,self.K,self.k2)
        return Ball(c,pc.add(a.radius,r))
    def outer(self,a,b):
        c=(a.center[..., :,None]*b.center[...,None,:]).reshape(a.center.shape[:3]+(9,))
        r=pc.sum_upper([pc.mul(a.maximum,b.radius),pc.mul(b.maximum,a.radius),
                        pc.mul(self.fft.sqrt_volume,pc.mul(a.radius,b.radius)),
                        pc.mul(32*pc.U,pc.mul(a.maximum,b.size))])
        return Ball(c,pc.add(r,1e-290),True)
    def times(self,a,b):
        # Matrix times vector, with Frobenius/operator norm <=1.
        mat=a.center.reshape(a.center.shape[:3]+(3,3))
        c=np.sum(mat*b.center[...,None,:],axis=-1)
        r=pc.sum_upper([pc.mul(a.maximum,b.radius),pc.mul(b.maximum,a.radius),
                        pc.mul(self.fft.sqrt_volume,pc.mul(a.radius,b.radius)),
                        pc.mul(64*pc.U,pc.mul(a.maximum,b.size))])
        return Ball(c,pc.add(r,1e-290),True)
    def pressure_tensor(self,a,support):
        spec=self.spectral(a,support)
        c=np.zeros(self.k2.shape+(1,),complex)
        for i in range(3):
            for j in range(3):c[...,0]-=self.K[...,i]*self.K[...,j]*self.inv*spec.center[...,3*i+j]
        c[0,0,0]=0
        r=pc.add(spec.radius,pc.add(128*pc.U*spec.size,1e-290))
        return Ball(c,r)
    def adjoint(self,a,support):
        spec=self.spectral(a,support)
        c=np.stack([-self.K[...,i]*self.K[...,j]*self.inv*spec.center[...,0]
                    for i in range(3) for j in range(3)],axis=-1)
        return Ball(c,pc.add(spec.radius,pc.add(64*pc.U*spec.size,1e-290)))
    def wiener(self,a,support,order=0):
        k2=self.k2 if a.center.shape[0]==grid else np.sum(pc.frequency_grid(64)**2,axis=-1)
        center=pc.total_upper(pc.up(pc.up(np.sqrt(k2))**order*pc.vector_sizes(a.center)))
        # Exact support count and a uniform integer derivative multiplier.
        rad=root(Q((2*support+1)**3)*(3*support**2)**order)*rq(a.radius)
        return rq(center)+rad
    def maximum(self,a,spectral,support,order=0):
        # At a true maximum of any supporting unit projection its first
        # derivative vanishes. Nearest-grid displacement has squared norm
        # <=3pi^2/n^2, so the second-order extension pays its whole maximum.
        W=self.wiener(spectral,support,order+2)
        return rq(a.maximum)+root(Q(grid**3))*rq(a.radius)+Q(3,2)*Q(22,7)**2/grid**2*W
    def norm(self,a):return normball(a)
    def gradnorm(self,a,support):
        lo,hi=signed_inner(a.center,a.center,self.k2[...,None])
        return root(hi)+root(Q(3*support**2))*rq(a.radius)

def dot(a,b):return linear([product(a,b,'fourth')],[Q(1,4)])

def make_reference(ops,theta,slab):
    raw=np.load(slab)['raw']
    K=pc.frequency_grid(64);k2=np.sum(K*K,axis=-1)
    pc.require(raw.shape==(6,64,64,64,3) and raw.dtype==np.dtype('complex128')
               and np.isfinite(raw).all() and np.all(raw[:,np.any(abs(K)>21,axis=-1)]==0),
               'The literal complete alias-free original Bernstein slab')
    pairs=[Ball(*pc.reconstruct(v,K,k2)) for v in raw]
    coeff=[]
    th=theta_derivatives(Q(2),theta,4)
    for r in range(6):
        weights=[Q(comb(5,r)*comb(r,i)*(-1)**(r-i))/h**r for i in range(r+1)]
        q=linear([pairs[5-i] for i in range(r+1)],weights)
        U=np.zeros(q.center.shape,complex)
        U[0,1,0,0]=U[0,-1,0,0]=exp_mid(Q(2))*float(nu**r/Q(2*factorial(r)))
        if r<5:
            for j,value in zip(range(-21,22),th[r]*(-1)**r/factorial(r)):
                U[1,j%64,0,2]+=.5*value;U[-1,(-j)%64,0,2]+=.5*value.conjugate()
        coeff.append(linear([q,Ball(U,1e-13)],[Q(1),Q(-1)]))
    digest=hashlib.sha256(b''.join(v.tobytes() for v in raw)).hexdigest()
    return coeff,digest

def main(args):
    start=time.monotonic();pc.arithmetic_check();theta,theta_report=theta_endpoint();ops=Ops()
    coeff,digest=make_reference(ops,theta,args.slab)
    v=Ball(resize(coeff[0].center,grid),coeff[0].radius);w=ops.physical(v)
    grad=[ops.physical(ops.derivative(v,j,21)) for j in range(3)]
    square=dot(w,w);ph=ops.pressure_tensor(ops.outer(w,w),42);p=ops.physical(ph)
    gradp=Ball(np.stack([ops.physical(ops.derivative(ph,j,42)).center[...,0] for j in range(3)],axis=-1),
               upper(sum(rq(ops.physical(ops.derivative(ph,j,42)).radius) for j in range(3))),True)
    adv=linear([product(Ball(w.center[...,j:j+1],w.radius,True),grad[j],'transport') for j in range(3)], [Q(1)]*3)
    N=linear([adv,gradp],[Q(-1),Q(-1)])
    source=linear([square,p],[Q(1),Q(2)]);Th=ops.adjoint(source,42);T=ops.physical(Th)
    a=linear([product(linear([square,p],[Q(4),Q(6)]),w,'transport'),ops.times(T,w)], [Q(1),Q(6)])
    ah=ops.spectral(a,63);aP=ops.project(ah)
    R=inner(a,N)
    heat=ops.physical(ops.laplace(v,21))
    ds=linear([dot(w,heat)],[Q(2)])
    D=(Q(0),Q(0))
    for g in grad:
        z=linear([dot(w,g)],[Q(2)]);D=interval_sum(D,inner(z,z))
    H=scale(inner(a,heat),nu)
    Hpaid=interval_sum(H,scale(D,nu))
    U0=ops.maximum(w,v,21)
    # Frobenius gradient maximum and its same exact second-order grid gain.
    gfield=Ball(np.concatenate([g.center for g in grad],axis=-1),upper(sum(rq(g.radius) for g in grad)),True)
    L0=rq(gfield.maximum)+root(Q(grid**3))*rq(gfield.radius)+Q(3,2)*Q(22,7)**2/grid**2*ops.wiener(v,21,3)
    P0=ops.maximum(p,ph,42);T0=ops.maximum(T,Th,42)
    C0=60*U0**2+6*P0+6*T0
    a0=normball(a);ga=ops.gradnorm(aP,63);N0=normball(N);Lap0=normball(heat)
    GN=C0*N0+U0*ga+L0*a0
    # Exact directional derivative of the quintic along the reference
    # time coefficient; every degree-five zero mode is alias-free on128.
    tangent=ops.physical(coeff[1]);ds1=linear([dot(w,tangent)],[Q(2)])
    dp1h=ops.pressure_tensor(linear([ops.outer(w,tangent)],[Q(2)]),42);dp1=ops.physical(dp1h)
    dT=ops.physical(ops.adjoint(linear([ds1,dp1],[Q(1),Q(2)]),42))
    da=linear([product(linear([ds1,dp1],[Q(4),Q(6)]),w,'transport'),
               product(linear([square,p],[Q(4),Q(6)]),tangent,'transport'),
               ops.times(dT,w),ops.times(T,tangent)],[Q(1),Q(1),Q(6),Q(6)])
    gradtan=[ops.physical(ops.derivative(Ball(resize(coeff[1].center,grid),coeff[1].radius),j,21)) for j in range(3)]
    adv1=linear([product(Ball(tangent.center[...,j:j+1],tangent.radius,True),grad[j],'transport') for j in range(3)]
                +[product(Ball(w.center[...,j:j+1],w.radius,True),gradtan[j],'transport') for j in range(3)], [Q(1)]*6)
    N1=ops.physical(ops.project(ops.spectral(adv1,42)))
    DR=interval_sum(inner(da,N),scale(inner(a,N1),Q(-1)))
    names=dict(U0=U0,L0=L0,P0=P0,T0=T0,C0=C0,a0=a0,ga=ga,N0=N0,Lap0=Lap0,GN=GN,
               W0=ops.wiener(v,21),W1=ops.wiener(v,21,1),W2=ops.wiener(v,21,2),PW1=ops.wiener(ph,42,1),TW1=ops.wiener(Th,42,1),
               Lap_a=ops.norm(ops.laplace(ah,63)))
    sh=ops.spectral(square,42);names['Lap_s']=ops.norm(ops.laplace(sh,42));names['Lap_s_sup']=ops.wiener(sh,42,2)
    bounds=[]
    for k,b in enumerate(coeff):
        q=Ball(resize(b.center,grid),b.radius)
        bounds.append(dict(k=k,L2=normball(b),H1=ops.gradnorm(q,21),H2=ops.norm(ops.laplace(q,21)),
                           W0=ops.wiener(b,21),W1=ops.wiener(b,21,1),W2=ops.wiener(b,21,2)))
    output=dict(scope='Complete field arithmetic; time/actual transfer checked separately',nu_exact=str(nu),
                window_exact=[str(Q(2)-window),'2'],reference_sha256=digest,theta=theta_report,
                R=list(map(str,R)),Hpaid=list(map(str,Hpaid)),DR=list(map(str,DR)),
                constants={k:str(v) for k,v in names.items()},time_coefficients=[{k:str(v) for k,v in row.items()} for row in bounds],
                seconds=time.monotonic()-start)
    output['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    rootdir=Path(__file__).resolve().parent
    output['dependencies_sha256']=dict(sorted((p.name,hashlib.sha256(p.read_bytes()).hexdigest())
        for mod in tuple(sys.modules.values()) if (name:=getattr(mod,'__file__',None))
        and (p:=Path(name).resolve()).parent==rootdir and p!=Path(__file__).resolve()))
    args.out.write_text(json.dumps(output,indent=2)+'\n')
    print(json.dumps(dict(R=list(map(float,R)),Hpaid=list(map(float,Hpaid)),DR=list(map(float,DR)),
                         constants={k:float(v) for k,v in names.items()},seconds=output['seconds'])),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--slab',type=Path,required=True)
    parser.add_argument('--out',type=Path,required=True)
    main(parser.parse_args())
