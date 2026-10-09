#!/usr/bin/env python3
"""Complete intrinsic-source field arithmetic on one matched NS reference.

Explicit enclosed transforms retain every generated output. The actual NS
comparison and complete history reserve are separate obligations.
"""
import argparse,gc,hashlib,json,sys,time
from fractions import Fraction as Q
from pathlib import Path
import numpy as np
import bernoulli_window_enclosure as bw
from pressure_operator_enclosure import Ball,linear,product,resize

class State:
    def __init__(self,grid):
        bw.grid=grid
        self.grid=grid;self.ops=bw.Ops()
    def physical(self,h):return self.ops.physical(h)
    def spec(self,w,support):return self.ops.spectral(w,support)
    def scalar(self,w,v):return bw.dot(w,v)
    def mul(self,s,v):return product(s,v,'transport')
    def p(self,w,v,support):
        tensor=self.ops.outer(w,v)
        ans=self.ops.pressure_tensor(tensor,support)
        del tensor;gc.collect()
        return self.physical(ans)
    def adj(self,s,v,support):
        hs=self.spec(s,support);components=[]
        for i in range(3):
            c=np.stack([-self.ops.K[...,i]*self.ops.K[...,j]*self.ops.inv*hs.center[...,0]
                        for j in range(3)],axis=-1)
            radius=bw.pc.add(hs.radius,bw.pc.add(64*bw.pc.U*hs.size,1e-290))
            row=self.physical(Ball(c,radius))
            components.append(self.scalar(row,v))
            del c,row;gc.collect()
        ans=Ball(np.concatenate([q.center for q in components],axis=-1),
                 bw.upper(sum(bw.rq(q.radius) for q in components)),True)
        del hs,components;gc.collect()
        return ans
    def project(self,q,support):return self.ops.project(self.spec(q,support))
    def adv(self,v,h,support):
        pieces=[]
        for j in range(3):
            deriv=self.physical(self.ops.derivative(h,j,support))
            pieces.append(self.mul(Ball(v.center[...,j:j+1],v.radius,True),deriv))
        ans=linear(pieces,[Q(1)]*3)
        del pieces;gc.collect()
        return ans
    def nonlinearity(self,w,wh,band):
        return self.physical(self.project(linear([self.adv(w,wh,band)],[Q(-1)]),2*band))
    def tangent(self,w,wh,wb,v,vh,vb):
        adv=linear([self.adv(w,vh,vb),self.adv(v,wh,wb)],[Q(-1)]*2)
        return self.physical(self.project(adv,wb+vb))
    def adjlin(self,w,wh,wb,a,ab):
        aph=self.project(a,ab);ap=self.physical(aph)
        adv=self.adv(w,aph,ab)
        pieces=[]
        for j in range(3):
            dw=self.physical(self.ops.derivative(wh,j,wb))
            pieces.append(self.scalar(dw,ap))
        transpose=Ball(np.concatenate([q.center for q in pieces],axis=-1),
                       bw.upper(sum(bw.rq(q.radius) for q in pieces)),True)
        ans=linear([adv,transpose],[Q(1),Q(-1)])
        del aph,ap,pieces,transpose;gc.collect()
        return ans
    def grad(self,w,band,s,p):
        ans=linear([self.mul(linear([s,p],[Q(4),Q(6)]),w),
                    self.adj(linear([s,p],[Q(1),Q(2)]),w,2*band)], [Q(1),Q(6)])
        return ans
    def variation(self,w,band,s,p,v,vb):
        ds=linear([self.scalar(w,v)],[Q(2)])
        dp=linear([self.p(w,v,band+vb)],[Q(2)])
        return linear([self.mul(linear([ds,dp],[Q(4),Q(6)]),w),
                       self.mul(linear([s,p],[Q(4),Q(6)]),v),
                       self.adj(linear([ds,dp],[Q(1),Q(2)]),w,band+vb),
                       self.adj(linear([s,p],[Q(1),Q(2)]),v,2*band)],
                      [Q(1),Q(1),Q(6),Q(6)])
    def second(self,w,wb,n,nb):
        ds=linear([self.scalar(w,n)],[Q(2)])
        dp=linear([self.p(w,n,wb+nb)],[Q(2)])
        d2s=linear([self.scalar(n,n)],[Q(2)])
        d2p=linear([self.p(n,n,2*nb)],[Q(2)])
        return linear([self.mul(linear([d2s,d2p],[Q(4),Q(6)]),w),
                       self.mul(linear([ds,dp],[Q(4),Q(6)]),n),
                       self.adj(linear([d2s,d2p],[Q(1),Q(2)]),w,2*nb),
                       self.adj(linear([ds,dp],[Q(1),Q(2)]),n,wb+nb)],
                      [Q(1),Q(2),Q(6),Q(12)])
    def calculate(self,v,band,label):
        start=time.monotonic();ops=self.ops
        w=self.physical(v);s=self.scalar(w,w);p=self.p(w,w,2*band)
        a=self.grad(w,band,s,p)
        N=self.nonlinearity(w,v,band);Nh=self.spec(N,2*band)
        HN=self.variation(w,band,s,p,N,2*band)
        adj0=self.adjlin(w,v,band,a,3*band)
        GN=linear([HN,adj0],[Q(1),Q(1)])
        source=bw.inner(GN,N)
        DN=self.tangent(w,v,band,N,Nh,2*band)
        independent=bw.interval_sum(bw.inner(HN,N),bw.inner(a,DN))
        assert max(source[0],independent[0])<=min(source[1],independent[1])
        second=self.second(w,band,N,2*band)
        other=self.variation(w,band,s,p,DN,3*band)
        gs=linear([second,other],[Q(1),Q(1)])
        del second,other;gc.collect()
        gs=linear([gs,self.adjlin(N,Nh,2*band,a,3*band)],[Q(1),Q(1)])
        gs=linear([gs,self.adjlin(w,v,band,linear([HN,GN],[Q(1),Q(1)]),4*band)],[Q(1),Q(1)])
        out=dict(label=label,source=list(map(str,source)),independent_source=list(map(str,independent)),
                 source_gradient_L2_upper=str(bw.normball(gs)),source_gradient_radius=gs.radius,
                 seconds=time.monotonic()-start)
        for name,field,support in [('N',N,2*band),('a',a,3*band),('HN',HN,4*band),('adj0',adj0,4*band),('DN',DN,3*band)]:
            hh=self.spec(field,support)
            for order in ([0,1] if name in ['N','a'] else [0,1] if name in ['HN','adj0'] else [0]):
                out[name+'_W'+str(order)]=str(ops.wiener(hh,support,order))
            del hh;gc.collect()
        print(json.dumps({k:[float(Q(a)) for a in val] if k in ['source','independent_source'] else
                                float(Q(val)) if k.endswith(('upper','W0','W1')) else val
                          for k,val in out.items()}),flush=True)
        return out,gs

def selftest():
    import bernoulli_intrinsic_transfer as algebra
    w=algebra.r.original(1,2,3);want=algebra.source_gradient(w)
    st=State(16);value=np.zeros((16,16,16,3),complex)
    for j,row in enumerate(w):
        for k,c in row.items():value[tuple(q%16 for q in k)+(j,)]=complex(float(c.x),float(c.y))
    rec,gs=st.calculate(Ball(value,0),1,'exact rational fixture')
    actual=st.spec(gs,5);square=Q(0)
    for index in np.ndindex(actual.center.shape[:3]):
        k=tuple(int(st.ops.K[index][j]) for j in range(3))
        for j in range(3):
            c=want[j].get(k,algebra.f.ZERO);z=actual.center[index+(j,)]
            square+=(Q(str(c.x))-Q(float(z.real)))**2+(Q(str(c.y))-Q(float(z.imag)))**2
    assert square<=Q(actual.radius)**2
    assert Q(rec['source'][0])<=-45<=Q(rec['source'][1])
    print('Complete source-gradient field enclosure contains the exact rational oracle.',flush=True)

def main(args):
    bw.pc.arithmetic_check()
    if args.selftest:selftest();return
    bw.pc.require(args.slab is not None,'The complete matched original slab is supplied explicitly')
    st=State(256);theta,tr=bw.theta_endpoint()
    coeff,digest=bw.make_reference(st.ops,theta,args.slab)
    report=json.loads(Path(__file__).with_name('bernoulli_history_transfer_results.json').read_text())
    assert digest==report['field_enclosure']['reference_sha256']
    v=Ball(resize(coeff[0].center,256),coeff[0].radius)
    row,gs=st.calculate(v,21,'Complete matched original time2 relative reference')
    row.update(reference_sha256=digest,theta=tr,grid=256,input_band=21,
               scope='Complete enclosed endpoint source and source-gradient; time/actual transfer not yet supplied',
               source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    root=Path(__file__).resolve().parent
    row['dependencies_sha256']=dict(sorted((p.name,hashlib.sha256(p.read_bytes()).hexdigest())
        for mod in tuple(sys.modules.values()) if (name:=getattr(mod,'__file__',None))
        and (p:=Path(name).resolve()).parent==root and p!=Path(__file__).resolve()))
    args.out.write_text(json.dumps(row,indent=2)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--selftest',action='store_true')
    p.add_argument('--slab',type=Path)
    p.add_argument('--out',type=Path,default=Path(__file__).with_name('bernoulli_intrinsic_enclosure_results.json'))
    main(p.parse_args())
