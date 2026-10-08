#!/usr/bin/env python3
"""Full-velocity reference enclosures for the coupled finer-pressure benchmark.

The Galerkin integrator proposes an exactly stored dyadic Bernstein curve.
The reused whole-slab verifier retains every continuum nonlinear output,
roundoff and inherited L2/H1 error. Its arithmetic model is documented in
pressure_prefix_certificate; the PDE comparison is analytic, not Lean.
The signed-cost consumer is finer_pressure_cost_certificate.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import time
import numpy as np
from scipy.fft import fftn, ifftn
from reciprocal_parent_history import Flow
import finer_pressure_reversal as fp
import pressure_prefix_certificate as pc

def fft(a):
    return fftn(a, axes=(0, 1, 2), workers=1)

def physical(a):
    return ifftn(a, axes=(0, 1, 2), workers=1).real

def wavevectors(n):
    ax = np.rint(np.fft.fftfreq(n)*n)
    return np.stack(np.meshgrid(ax, ax, ax, indexing='ij'), axis=-1)

def array(rows, n):
    a = np.zeros((n, n, n, 3), complex)
    for j, field in enumerate(rows):
        for k, v in field.items():
            a[tuple(i % n for i in k)+(j,)] = complex(float(v.x), float(v.y))*n**3
    return a

class Scan:
    step = Flow.step

    def __init__(self, n, nu, amps, shapes):
        self.n, self.nu = n, nu
        self.K = wavevectors(n)
        self.k2 = np.sum(self.K**2, axis=-1)
        self.inv = np.divide(1., self.k2, out=np.zeros_like(self.k2), where=self.k2 > 0)
        self.heat = -nu*self.k2
        self.mask = np.all(abs(self.K) < n/3, axis=-1)
        self.high = np.any(abs(self.K) > .8*n/3, axis=-1) & self.mask
        self.initial = array(fp.ag.cc.initial(tuple(amps), sine=False), n)
        self.basis = list(map(lambda v: array(v, n), shapes))
        self.Kd = wavevectors(2*n)
        kd2 = np.sum(self.Kd**2, axis=-1)
        self.invd = np.divide(1., kd2, out=np.zeros_like(kd2), where=kd2 > 0)
        self.energy0 = sum(x*x for x in amps)/2
        if np.max(abs(self.finer(self.initial))) > 1e-10:
            raise ArithmeticError('Initial finer field must be empty')

    def rhs(self, state):
        u = physical(state)
        adv = sum(u[..., j, None]*physical(1j*self.K[..., j, None]*state) for j in range(3))
        h = fft(-adv)*self.mask[..., None]
        h -= self.K*self.inv[..., None]*np.sum(self.K*h, axis=-1)[..., None]
        return h, np.array([0.])

    def finer(self, state):
        h = state*(self.k2 > 2)[..., None]
        a, b, c = [np.sum(np.conj(v)*h).real/self.n**6 for v in self.basis]
        return h-(16*a-8*b)/3*self.basis[0]-(16*b-8*a)/3*self.basis[1]-4*c*self.basis[2]

    def doubled(self, state):
        pad = self.n//2
        return np.fft.ifftshift(np.pad(np.fft.fftshift(state, axes=(0, 1, 2)),
            ((pad, pad), (pad, pad), (pad, pad), (0, 0))), axes=(0, 1, 2))*8

    def observe(self, t, state):
        rh = self.doubled(self.finer(state))
        r = physical(rh)
        f = np.sum(r*r, axis=-1)
        F = float(np.mean(f*f))
        fh = fft(f)
        D = sum(float(np.mean(physical(1j*self.Kd[..., j]*fh)**2)) for j in range(3))
        numerator = np.zeros(f.shape, complex)
        for i in range(3):
            for j in range(i, 3):
                numerator += (1 if i == j else 2)*self.Kd[..., i]*self.Kd[..., j]*fft(r[..., i]*r[..., j])
        ph = -self.invd*numerator
        pressure = physical(1j*self.Kd*ph[..., None])
        P = -float(np.mean(f*np.sum(r*pressure, axis=-1)))
        w = (1+F)**(-.6)
        cost = w*((8*P-4*self.nu*D)/5)
        density = np.sum(abs(state)**2, axis=-1)/self.n**6
        Z = float(np.sum(self.k2*density))
        E = float(np.sum(density))
        divergence = float(np.max(abs(np.sum(self.K*state, axis=-1)))/self.n**3)
        tail = float(np.sum((self.k2*density)[self.high])/Z) if Z else 0.
        return dict(t=t, P=P, D=D, finer_F=F, pressure_to_viscosity=P/(self.nu*D) if D > 1e-25 else 0.,
                    cost=cost, E=E, Z=Z, high_gradient_fraction=tail, divergence=divergence)

def rhs_total(flow,u):
    return flow.heat[...,None]*u+flow.rhs(u)[0]

def second(flow,u,first):
    v=physical(u)
    w=physical(first)
    adv=sum(v[...,j,None]*physical(1j*flow.K[...,j,None]*first)
            +w[...,j,None]*physical(1j*flow.K[...,j,None]*u) for j in range(3))
    nonlinear=fft(-adv)*flow.mask[...,None]
    nonlinear-=flow.K*flow.inv[...,None]*np.sum(flow.K*nonlinear,axis=-1)[...,None]
    return flow.heat[...,None]*first+nonlinear

def run(n,h,dt,slabs,directory,out):
    pc.arithmetic_check()
    pc.require(n>=16 and n&(n-1)==0,'Power-of-two discovery support')
    pc.require(h>0 and dt>0 and slabs>0,'Positive exact dyadic clock')
    steps=round(h/dt)
    pc.require(Q(steps)*Q(dt)==Q(h),'Every reference seam has the same exact dyadic clock')
    nu=.0002
    _,_,shapes=fp.geometry()
    flow=Scan(n,nu,[3.,1.,1.],shapes)
    verifier=pc.SlabVerifier(n,nu)
    state=flow.initial.copy()
    original=array(fp.ag.cc.initial((3,1,1),sine=False),n)/n**3
    pc.require(np.array_equal(state/n**3,original),'Exact original datum without finer preload')
    destination=Path(directory);destination.mkdir(exist_ok=True)
    journal=Path(out).with_suffix('.jsonl')
    X=Y=0.;previous=None;records=[];digest=hashlib.sha256();started=time.monotonic()
    with journal.open('w') as stream:
        for i in range(slabs):
            old=state.copy()
            f0=rhs_total(flow,old);j0=second(flow,old,f0)
            for _ in range(steps):state,_=flow.step(state,dt)
            f1=rhs_total(flow,state);j1=second(flow,state,f1)
            raw=[np.ascontiguousarray(v/n**3) for v in pc.bernstein(old,state,f0,f1,j0,j1,h)]
            pc.require(previous is None or np.array_equal(previous,raw[0]),'Same exact inherited endpoint before PH')
            previous=raw[-1].copy()
            for a in raw:digest.update(a.tobytes())
            np.savez_compressed(destination/('slab-'+str(i)+'.npz'),raw=np.stack(raw))
            row=verifier.slab(raw,h)
            control=pc.control_step(X,Y,row,h,nu)
            X,Y=control['X'],control['Y']
            row.update(control,index=i,start_exact=str(i*Q(h)),end_exact=str((i+1)*Q(h)),
                       reference_sha256=hashlib.sha256(b''.join(v.tobytes() for v in raw)).hexdigest(),
                       elapsed=time.monotonic()-started)
            records.append(row)
            line=json.dumps(row)
            stream.write(line+'\n');stream.flush()
            print(line,flush=True)
    result=dict(status='Complete finite-prefix full-velocity enclosure; signed cost has a separate consumer.',
                n=n,nu_exact=str(Q(nu)),h_exact=str(Q(h)),dt_exact=str(Q(dt)),
                T_exact=str(slabs*Q(h)),datum='(3cos y+cos z,0,cos x)',
                arithmetic='Explicit binary64 enclosure; physical PDE comparison is analytic, not Lean.',
                initial_error=0.,curve_sha256=digest.hexdigest(),records=records,
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    Path(out).write_text(json.dumps(result,indent=2))
    return result

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--n',type=int,default=64)
    p.add_argument('--h',type=float,default=1/64)
    p.add_argument('--dt',type=float,default=1/1024)
    p.add_argument('--slabs',type=int,default=45)
    p.add_argument('--directory',required=True)
    p.add_argument('--out',required=True)
    a=p.parse_args()
    run(a.n,a.h,a.dt,a.slabs,a.directory,a.out)
