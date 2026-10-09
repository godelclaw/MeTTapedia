#!/usr/bin/env python3
"""Complete signed renewal on one carried original NS prefix.

Continuous time polynomials retain all reference outputs. Complete NS
comparison errors and the full triangular-reference error are paid once
along their original clock. The PDE transfer is analytic, not Lean.
"""
import argparse
from fractions import Fraction as Q
from math import comb, factorial
import gc, hashlib, json, sys, time
from pathlib import Path
import numpy as np
import bernoulli_window_enclosure as bw
import bernoulli_history_transfer as bh
import gradient_renewal_window as grw
from pressure_gradient_certificate import shared_velocity
from pressure_operator_enclosure import Ball, linear, resize
from pressure_polynomial_enclosure import polynomial_upper, rational_upper

pc, require = bw.pc, bw.pc.require
NU, STEP, BAND = Q(1, 5000), Q(1, 64), 21
THETA_L2, THETA_H1, THETA_H2 = Q(2, 10**9), Q(5, 10**8), Q(1, 10**6)

def root(x): return bw.root(x)
def interval(a): return tuple(map(Q, a))
def plus(a,b): return a[0]+b[0],a[1]+b[1]
def compact(a): return -Q(rational_upper(-a[0])),Q(rational_upper(a[1]))
def convolve(a,b):
    ans=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): ans[i+j]+=x*y
    return ans
def serial(d): return {k: [str(v) for v in x] if isinstance(x,list) else str(x) for k,x in d.items()}

def exponential(t):
    return float(sum((-NU*t)**j/Q(factorial(j)) for j in range(11)))

def theta_derivatives(t,value,count):
    j=np.arange(-BAND,BAND+1);values=[value]
    def operator(r,v):
        adjacent=np.zeros_like(v);adjacent[1:]+=v[:-1];adjacent[:-1]+=v[1:]
        answer=-1.5j*exponential(t)*float((-NU)**r)*adjacent
        if r==0: answer-=float(NU)*(j*j+1)*v
        return answer
    for n in range(count):
        values.append(sum(comb(n,r)*operator(r,values[n-r]) for r in range(n+1)))
    return values

def known_reference():
    dt=Q(1,4096);steps=2880;value=np.zeros(43,complex);value[BAND]=1
    midpoints={};maximum=Q(0)
    for k in range(steps):
        ds=theta_derivatives(k*dt,value,4)
        value=sum(float(dt**r/Q(factorial(r)))*ds[r] for r in range(5))
        maximum=max(maximum,Q(pc.norm(value)))
        if (k+1)%64==32: midpoints[(k+1)//64]=value.copy()
    bound=[NU*(BAND*BAND+1)+3]+[3*NU**j for j in range(1,7)]
    derivative=[Q(1)]
    for k in range(6):
        derivative.append(sum(comb(k,r)*bound[r]*derivative[k-r] for r in range(k+1)))
    ode_error=steps*(Q(1024,2**53)*2+2*derivative[5]*dt**5/120)
    horizon=Q(45,64);a=3*horizon
    tail=2*Q(23**2)*a**22/Q(factorial(22))*Q(8,7)
    # Weighted Dyson tails use at most m unit-frequency shifts after m
    # interactions. The heat factors and finite ODE propagator contract.
    error=2*ode_error+tail+2*derivative[6]*(STEP/2)**6/720+Q(1,10**12)
    require(maximum<=2 and error<THETA_L2 and 22*error+tail<THETA_H1
            and 442*error+tail<THETA_H2,
            'GOP1: the complete known triangular reference has uniform original error caps')
    return midpoints,serial(dict(steps=steps,step_exact=dt,maximum_norm=maximum,
        fifth_derivative=derivative[5],sixth_derivative=derivative[6],finite_ODE_error=ode_error,
        weighted_Dyson_tail=tail,complete_error=error,L2_cap=THETA_L2,H1_cap=THETA_H1,H2_cap=THETA_H2))

def relative_coefficients(raw,index,theta):
    velocity,_=shared_velocity(raw);midpoint=(Q(index)+Q(1,2))*STEP
    derivatives=theta_derivatives(midpoint,theta,5)
    result=[]
    for r,v in enumerate(velocity):
        U=np.zeros_like(v.center);scale=(STEP/2)**r/Q(factorial(r))
        U[0,1,0,0]=U[0,-1,0,0]=1.5*exponential(midpoint)*float((-NU)**r*scale)
        for j,z in zip(range(-BAND,BAND+1),derivatives[r]*float(scale)):
            U[1,j%64,0,2]+=.5*z;U[-1,(-j)%64,0,2]+=.5*z.conjugate()
        result.append(linear([v,Ball(U,1e-13)],[Q(1),Q(-1)]))
    return result

class CompleteCost:
    def __init__(self,band=21,grid=128):
        bw.grid=grid
        self.band=band;self.grid=grid;self.ops=bw.Ops()
        require(6*band<grid and 3*band<grid//2,
                'GOP2: complete quintic means and cubic squared norms have no aliasing')
    def quadratic(self,fields,k):
        terms=[];squares=[];weights=[]
        for i in range(k+1):
            j=k-i
            terms.append(self.ops.outer(fields[i],fields[j]))
            squares.append(bw.dot(fields[i],fields[j]));weights.append(Q(1))
        tensor=linear(terms,weights);s=linear(squares,weights)
        del terms,squares;gc.collect()
        ts=self.ops.spectral(tensor,2*self.band);del tensor
        K,inv=self.ops.K,self.ops.inv;z=ts.center.reshape(ts.center.shape[:3]+(3,3))
        p=np.zeros(z.shape[:3]+(1,),complex);n=np.zeros(z.shape[:3]+(3,),complex)
        for i in range(3):
            for j in range(3):
                p[...,0]-=K[...,i]*K[...,j]*inv*z[...,i,j]
                n[...,i]-=1j*K[...,j]*z[...,i,j]
        p[0,0,0]=0
        pr=pc.add(ts.radius,pc.add(128*pc.U*ts.size,1e-290));ph=Ball(p,pr)
        n-=1j*K*p
        nr=pc.add(float(bw.upper(2*root(Q(12*self.band**2))*Q(ts.radius))),
                  pc.add(2048*self.band*pc.U*ts.size,1e-290))
        npfield=self.ops.physical(Ball(n,nr));pp=self.ops.physical(ph)
        b=linear([s,pp],[Q(1,2),Q(1)])
        th=self.ops.adjoint(linear([s,pp],[Q(1),Q(2)]),2*self.band)
        t=self.ops.physical(th)
        return s,pp,b,t,npfield,ph,th
    def calculate(self,coeff):
        ops=self.ops;n=len(coeff);wb=self.band
        sizes=[dict(L2=bw.normball(v),W0=ops.wiener(v,wb),W1=ops.wiener(v,wb,1),
                    W2=ops.wiener(v,wb,2),H1=ops.gradnorm(Ball(resize(v.center,self.grid),v.radius),wb),
                    H2=bw.normball(ops.laplace(Ball(resize(v.center,self.grid),v.radius),wb))) for v in coeff]
        w=[ops.physical(v) for v in coeff[:3]]
        quadratic=[self.quadratic(w,k) for k in range(3)]
        s,p,b,t,N,ph,th=map(list,zip(*quadratic));del quadratic
        a=[]
        for k in range(3):
            terms=[];weights=[]
            for i in range(k+1):
                terms.extend([bw.product(linear([s[i],p[i]],[Q(4),Q(6)]),w[k-i],'transport'),
                              ops.times(t[i],w[k-i])]);weights.extend([Q(1),Q(6)])
            a.append(linear(terms,weights));del terms;gc.collect()
        intrinsic=[]
        for k in range(3):
            intrinsic.append(compact(bw.interval_sum(*(bw.inner(a[i],N[k-i]) for i in range(k+1)))))
        # All differentiated pressure legs remain in the complete heat source.
        d=[]
        for k in range(3):
            tensors=[];rhos=[];weights=[]
            for axis in range(3):
                gradients=[ops.physical(ops.derivative(Ball(resize(v.center,self.grid),v.radius),axis,wb))
                           for v in coeff[:k+1]]
                for i in range(k+1):
                    j=k-i
                    if i<=j:
                        tensors.append(ops.outer(gradients[i],gradients[j]));rhos.append(bw.dot(gradients[i],gradients[j]))
                        weights.append(Q(1 if i==j else 2))
                del gradients;gc.collect()
            tr=linear(tensors,weights);rho=linear(rhos,weights);del tensors,rhos
            pr=ops.physical(ops.pressure_tensor(tr,2*wb));del tr
            d.append(linear([rho,pr],[Q(1),Q(2)]));del rho,pr;gc.collect()
        heat=[compact(bw.scale(bw.interval_sum(*(bw.inner(b[i],d[k-i]) for i in range(k+1))),-6*NU))
              for k in range(3)]
        low=[compact(plus(x,y)) for x,y in zip(intrinsic,heat)]
        W,E,G,W1=[list(row[k] for row in sizes) for k in ['W0','L2','H1','W1']]
        aa=[28*x for x in convolve(convolve(W,W),E)]
        nn=convolve(W,G)
        bb=[Q(3,2)*x for x in convolve(W,E)]
        dd=[3*x for x in convolve(W1,G)]
        ag1=convolve(convolve(W1,W),E);ag2=convolve(convolve(W,W),G)
        ga=[28*(2*x+y) for x,y in zip(ag1,ag2)]
        for k in range(3):
            aa[k],nn[k],bb[k],dd[k]=map(bw.normball,[a[k],N[k],b[k],d[k]])
            ah=ops.spectral(a[k],3*wb);ga[k]=ops.gradnorm(ah,3*wb);del ah
        ibound=convolve(aa,nn);hbound=[6*NU*x for x in convolve(bb,dd)]
        tail=[(ibound[k] if k<len(ibound) else 0)+(hbound[k] if k<len(hbound) else 0)
              for k in range(max(len(ibound),len(hbound)))]
        rate=polynomial_upper(low,cells=16)+sum(tail[3:])
        integral_upper=STEP*(low[0][1]+low[2][1]/3+sum(tail[k]/Q(k+1) for k in range(4,len(tail),2)))
        integral_lower=STEP*(low[0][0]+low[2][0]/3-sum(tail[k]/Q(k+1) for k in range(4,len(tail),2)))
        v0=Ball(resize(coeff[0].center,self.grid),coeff[0].radius)
        U=ops.maximum(w[0],v0,wb)+sum(W[1:])
        # Frobenius gradient maximum, with the full second-order grid extension.
        gradients=[ops.physical(ops.derivative(v0,j,wb)) for j in range(3)]
        gp=Ball(np.concatenate([v.center for v in gradients],axis=-1),
                float(bw.upper(sum(Q(v.radius) for v in gradients))),True)
        g0=Q(gp.maximum)+root(Q(self.grid**3))*Q(gp.radius)+Q(3,2)*Q(22,7)**2/self.grid**2*ops.wiener(coeff[0],wb,3)
        Gsup=g0+sum(W1[1:]);del gradients,gp
        change=sum(W[1:]);pchange=2*W[0]*change+change*change
        P=ops.maximum(p[0],ph[0],2*wb)+pchange
        T=ops.maximum(t[0],th[0],2*wb)+3*pchange
        caps=dict(U=U,G=Gsup,W=sum(W),W1=sum(W1),W2=sum(row['W2'] for row in sizes),
                  C=60*U*U+6*P+6*T,A=sum(aa),N=sum(nn),ga=sum(ga),
                  Lap=sum(row['H2'] for row in sizes),H1=sum(G))
        caps['GN']=caps['C']*caps['N']+caps['U']*caps['ga']+caps['G']*caps['A']
        del w,s,p,b,t,N,ph,th,a,d;gc.collect()
        return dict(intrinsic_coefficients=[list(map(str,x)) for x in intrinsic],
                    complete_heat_coefficients=[list(map(str,x)) for x in heat],
                    complete_coefficients=[list(map(str,x)) for x in low],
                    higher_coefficients_upper=list(map(str,tail[3:])),
                    uniform_reference_rate_upper=str(rate),reference_integral_upper=str(integral_upper),
                    reference_integral_lower=str(integral_lower),caps=serial(caps),coefficient_sizes=[serial(v) for v in sizes])

def actual_price(fields,control,original_h2):
    c={k:Q(v) for k,v in fields['caps'].items()};h=STEP
    x,y=Q(control['Xmax'])+THETA_L2,Q(control['Ymax'])+THETA_H1
    ae=(root(original_h2)+root(h)*THETA_H2)**2
    U,G,C,A,N=c['U'],c['G'],c['C'],c['A'],c['N']
    e1,e2,e3=bh.agmon_bills(y,ae,h);mixed=U*y+G*x
    en=c['GN']*x*h+84*c['W']**2*c['W1']*x*x*h+C*x*mixed*h \
       +(84*U*x*N+C*x*y+84*U*x*mixed)*e1 \
       +(28*x*N+28*x*mixed+84*U*x*y)*e2+28*x*y*e3
    laps=2*c['W']*c['Lap']+2*c['W1']*c['H1']
    lapssup=2*c['W']*c['W2']+2*c['W1']**2
    gh=C*c['Lap']+3*(3*BAND)**2*A+4*U*laps
    edz=root(26*Q(22,7)*y)*root(root(h))*root(ae)*root(root(ae))
    eh=NU*(gh*x*h+C*x*root(h*ae)+84*U*x*c['Lap']*e1+84*U*x*edz
           +28*x*c['Lap']*e2+28*x*26*Q(22,7)*y*ae
           +2*lapssup*x*x*h+4*mixed*mixed*h+8*mixed*y*e1+4*y*y*e2)
    ez2=26*Q(22,7)*y*root(h*ae)
    delta2=2*h*mixed*mixed+2*y*y*ez2;delta=root(delta2)
    Dref=2*c['W']*c['H1'];Zref=U*c['H1'];Bref=3*c['W']*c['H1']
    extra=NU*(2*Zref*root(h)*delta+delta2
              +(2*Dref*root(h)*2*delta+4*delta2)/2
              +6*(2*Bref*root(h)*3*delta+9*delta2))
    return serial(dict(intrinsic_error=en,heat_radial_error=eh,complete_gradient_error=extra,
                       total_error=en+eh+extra,X=x,Y=y,integrated_H2_error=ae))

def exact_checks():
    import sympy as sym
    gcost=grw.gcost;f,r,rc,br=gcost.f,gcost.r,gcost.rc,gcost.br
    w0=gcost.add(f.fixture(),r.original(0,2,0))
    w1=gcost.scale(Q(1,20),r.original(1,-1,2))
    w2=gcost.scale(Q(1,1000),f.fixture())
    vectors=[w0,w1,w2]+[[{}, {}, {}]]*3
    arrays=[];grid=32
    for field in vectors:
        z=np.zeros((grid,grid,grid,3),complex)
        for j,row in enumerate(field):
            for k,v in row.items():z[tuple(a%grid for a in k)+(j,)]=complex(float(v.x),float(v.y))
        arrays.append(Ball(z,0))
    result=CompleteCost(3,grid).calculate(arrays)
    a0=bh.gradient(w0);a1=bh.gradient_variation(w0,w1)
    sec=gcost.scale(Q(1,2),gcost.add(gcost.add(bh.gradient(gcost.add(w0,w1)),
        bh.gradient(gcost.add(w0,gcost.scale(-1,w1)))),gcost.scale(-2,a0)))
    a2=gcost.add(bh.gradient_variation(w0,w2),sec)
    nonlinear=[]
    for k in range(3):
        z=[{}, {}, {}]
        for i in range(k+1):z=gcost.add(z,rc.bilinear(vectors[i],vectors[k-i]))
        nonlinear.append(z)
    ireal=[sum(br.rational(br.inner([a0,a1,a2][j],nonlinear[k-j])) for j in range(k+1)) for k in range(3)]
    x=sym.symbols('x');values=[]
    for k in range(9):
        w=gcost.add(w0,gcost.add(gcost.scale(k,w1),gcost.scale(k*k,w2)))
        _,b,N,_,_,_=gcost.pc.rate_state(w)
        heat=[f.scale(NU,f.lap(row)) for row in w]
        _,_,D,Gdir=r.quartic(w)
        hj=gcost.pc.stock_variation(w,heat,b,b,0,N)[0]+NU*((3*D+4*Gdir)/4+6*br.inner(f.grad(b),f.grad(b)))
        values.append((k,sym.Rational(br.rational(hj))))
    heatpoly=sym.Poly(sym.interpolate(values,x),x)
    hreal=[Q(heatpoly.nth(k)) for k in range(3)]
    for key,exact in [('intrinsic_coefficients',ireal),('complete_heat_coefficients',hreal)]:
        require(all(Q(lo)<=value<=Q(hi) for (lo,hi),value in zip(result[key],exact)),
                'GOP2: independent complete rational fields check every retained signed time coefficient')
    bw.grid=128
    return dict(intrinsic_coefficients=list(map(str,ireal)),complete_heat_coefficients=list(map(str,hreal)),
        rational_fixture='Independent changing vector coefficients, full canonical pressure and heat',
        complete_physical_identities=grw.exact_checks())

def run(args):
    started=time.monotonic();pc.arithmetic_check()
    midpoints,theta=known_reference();cost=CompleteCost()
    receipt_path=Path(__file__).with_name('finer_pressure_prefix_results.json')
    original=json.loads(receipt_path.read_text())
    require(original['n']==64 and Q(original['h_exact'])==STEP and len(original['records'])==45,
            'GOP3: the full original same-datum comparison has every required slab')
    X=Y=0.;h2bill=Q(0);previous=None;digest=hashlib.sha256();rows=[]
    lowernu=float(pc.down(.0002));change=abs(NU-Q(.0002));kappa=27*(26*Q(22,7))**2/(32*Q(lowernu)**3)
    reference_upper=error=peak=Q(0)
    for index,nominal in enumerate(original['records'][:args.slabs]):
        raw=np.load(args.directory/('slab-'+str(index)+'.npz'))['raw']
        sha=hashlib.sha256(raw.tobytes()).hexdigest()
        require(sha==nominal['reference_sha256'] and nominal['index']==index
                and Q(nominal['start_exact'])==index*STEP and Q(nominal['end_exact'])==(index+1)*STEP,
                'GOP3: complete original fields, physical clock and ordering match')
        require(previous is None or np.array_equal(previous,raw[0]),'GOP3: full physical seams reconstruct identically')
        if index==0:
            seed=np.zeros_like(raw[0])
            for k,j,v in [((0,1,0),0,Q(3,2)),((0,0,1),0,Q(1,2)),((1,0,0),2,Q(1,2))]:
                seed[k+(j,)]=float(v);seed[tuple(-a%64 for a in k)+(j,)]=float(v)
            require(np.array_equal(raw[0],seed),'GOP3: one exact original three-parent datum')
        previous=raw[-1].copy();digest.update(raw.tobytes())
        row=dict(nominal);row['epsilon0']=pc.add(row['epsilon0'],rational_upper(change*Q(row['D'])))
        row['epsilon1']=pc.add(row['epsilon1'],rational_upper(37*change*Q(row['D'])))
        ctl=pc.control_step(X,Y,row,float(STEP),lowernu);X,Y=ctl['X'],ctl['Y']
        x,y=Q(ctl['Xmax']),Q(ctl['Ymax'])
        h2bill+=STEP*(4*Q(row['S'])*y*y+2*Q(row['D'])*x*y+2*kappa*y**6+2*Q(row['epsilon1'])*y)
        if args.only is not None and index!=args.only:continue
        if args.indices is not None and not args.indices[0]<=index<args.indices[1]:continue
        fields=cost.calculate(relative_coefficients(raw,index,midpoints[index]))
        price=actual_price(fields,ctl,h2bill/NU);error+=Q(price['total_error'])
        visit_peak=reference_upper+STEP*max(Q(0),Q(fields['uniform_reference_rate_upper']))+error
        peak=max(peak,visit_peak);reference_upper+=Q(fields['reference_integral_upper'])
        item=dict(index=index,start_exact=str(index*STEP),end_exact=str((index+1)*STEP),fields=fields,
            error=price,original_control=ctl,reference_sha256=sha,cumulative_reference_upper=str(reference_upper),
            cumulative_actual_upper=str(reference_upper+error),original_prefix_peak_upper=str(peak),
            seconds=time.monotonic()-started)
        rows.append(item)
        args.out.with_suffix('.jsonl').open('a').write(json.dumps(item)+'\n')
        print(json.dumps(dict(slab=index+1,rate=float(Q(fields['uniform_reference_rate_upper'])),
            interval=float(Q(fields['reference_integral_upper'])),cumulative=float(reference_upper+error),
            peak=float(peak),error=float(Q(price['total_error'])),seconds=item['seconds'])),flush=True)
    complete=args.slabs==45 and args.only is None and args.indices is None
    if complete:require(digest.hexdigest()==original['curve_sha256'],'GOP3: the complete original history hash agrees')
    result=dict(status='Complete original prefix price' if complete else 'Partial bounded price; full original prefix not accepted',
        records=rows,theta=theta,datum='(3cos y+cos z,0,cos x)',nu_exact=str(NU),T_exact=str(args.slabs*STEP),
        original_eta='729',original_regularizer='81*(1069/33872256)*(1/10368)*(t/(1+3t))^10',
        complete_original_prefix=complete,original_prefix_allowance='1/500000',
        prefix_peak_upper=str(peak),complete_cost_upper=str(reference_upper+error),
        curve_sha256=digest.hexdigest(),velocity_receipt_sha256=hashlib.sha256(receipt_path.read_bytes()).hexdigest(),
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        scope='Exact enclosed reference arithmetic with analytic actual NS transfer; not Lean or full independent-family closure')
    result['dependencies_sha256']=dependency_pins()
    args.out.write_text(json.dumps(result,indent=2)+'\n')

def dependency_pins():
    root=Path(__file__).resolve().parent
    return dict(sorted((p.name,hashlib.sha256(p.read_bytes()).hexdigest())
        for mod in tuple(sys.modules.values()) if (name:=getattr(mod,'__file__',None))
        and (p:=Path(name).resolve()).parent==root and p!=Path(__file__).resolve()))

def combine(paths,destination):
    source_sha=hashlib.sha256(Path(__file__).read_bytes()).hexdigest();rootdir=Path(__file__).resolve().parent
    original_path=rootdir/'finer_pressure_prefix_results.json';original=json.loads(original_path.read_text())
    inputs=[json.loads(path.read_text()) for path in paths];rows=[]
    for data in inputs:
        require(data['source_sha256']==source_sha and data['velocity_receipt_sha256']==hashlib.sha256(original_path.read_bytes()).hexdigest()
                and data['nu_exact']==str(NU) and data['datum']=='(3cos y+cos z,0,cos x)',
                'GOP3: every complete field calculation uses the same current sources and original NS comparison')
        for name,sha in data['dependencies_sha256'].items():
            require(Path(name).name==name and hashlib.sha256((rootdir/name).read_bytes()).hexdigest()==sha,
                    'GOP3: every inherited mathematical dependency matches')
        rows.extend(data['records'])
    rows.sort(key=lambda x:x['index'])
    require([r['index'] for r in rows]==list(range(45)),'GOP3: exactly one checked copy of every original slab')
    checks=exact_checks();_,theta=known_reference()
    require(all(data['theta']==theta for data in inputs),'GOP1: one original full triangular-reference comparison')
    X=Y=0.;h2bill=Q(0);refupper=error=peak=Q(0);lower=Q(0)
    lowernu=float(pc.down(.0002));change=abs(NU-Q(.0002));kappa=27*(26*Q(22,7))**2/(32*Q(lowernu)**3)
    for index,(item,nominal) in enumerate(zip(rows,original['records'])):
        require(item['reference_sha256']==nominal['reference_sha256']
                and item['start_exact']==str(index*STEP) and item['end_exact']==str((index+1)*STEP),
                'GOP3: all complete field and original velocity clocks agree')
        row=dict(nominal);row['epsilon0']=pc.add(row['epsilon0'],rational_upper(change*Q(row['D'])))
        row['epsilon1']=pc.add(row['epsilon1'],rational_upper(37*change*Q(row['D'])))
        ctl=pc.control_step(X,Y,row,float(STEP),lowernu);X,Y=ctl['X'],ctl['Y']
        require(ctl==item['original_control'],'GOP3: original incoming errors are carried without a seam reset')
        x,y=Q(ctl['Xmax']),Q(ctl['Ymax'])
        h2bill+=STEP*(4*Q(row['S'])*y*y+2*Q(row['D'])*x*y+2*kappa*y**6+2*Q(row['epsilon1'])*y)
        price=actual_price(item['fields'],ctl,h2bill/NU)
        require(price==item['error'],'GOP4: every full actual-flow price replays exactly')
        f=item['fields'];low=list(map(interval,f['complete_coefficients']))
        high=[Q(0)]*3+list(map(Q,f['higher_coefficients_upper']))
        rate=polynomial_upper(low,cells=16)+sum(high[3:])
        iu=STEP*(low[0][1]+low[2][1]/3+sum(high[k]/Q(k+1) for k in range(4,len(high),2)))
        il=STEP*(low[0][0]+low[2][0]/3-sum(high[k]/Q(k+1) for k in range(4,len(high),2)))
        require(str(rate)==f['uniform_reference_rate_upper'] and str(iu)==f['reference_integral_upper']
                and str(il)==f['reference_integral_lower'],'GOP2: continuous signed polynomial prices replay')
        error+=Q(price['total_error']);peak=max(peak,refupper+STEP*max(Q(0),rate)+error)
        refupper+=iu;lower+=il
        item['cumulative_reference_upper']=str(refupper);item['cumulative_actual_upper']=str(refupper+error)
        item['original_prefix_peak_upper']=str(peak)
    allowance=Q(1,500000)
    require(peak<allowance and refupper+error<0,
            'GOP4: one original allowance pays every complete prefix, with a strict final negative balance')
    result=dict(status='Every original prefix paid with complete gradients',records=rows,theta=theta,exact_checks=checks,
        datum='(3cos y+cos z,0,cos x)',nu_exact=str(NU),T_exact='45/64',original_eta='729',
        original_regularizer='81*(1069/33872256)*(1/10368)*(t/(1+3t))^10',original_prefix_allowance=str(allowance),
        complete_original_prefix=True,prefix_peak_upper=str(peak),complete_cost_upper=str(refupper+error),
        complete_reference_interval=list(map(str,[lower,refupper])),complete_actual_error=str(error),
        curve_sha256=original['curve_sha256'],velocity_receipt_sha256=hashlib.sha256(original_path.read_bytes()).hexdigest(),
        source_sha256=source_sha,dependencies_sha256=dependency_pins(),
        stochastic_identification='The complete nonlocal heat source and actual triangular-reference comparison are retained; observer controls supply no fluid force.',
        scaling='lambda>0: amplitudes (3lambda,lambda,lambda), nu=lambda/5000, horizon45/(64lambda), allowance=lambda^4/500000; independent signs by translation.',
        scope='Complete original finite prefix with analytic PDE/error transfer and explicit arithmetic; not new Lean, full independent-family closure, a full original transient or whole-space transfer')
    destination.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status=result['status'],complete_intervals=45,prefix_peak=float(peak),allowance=str(allowance),
        complete_bill_upper=float(refupper+error),actual_error=float(error),source_sha256=source_sha)),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--directory',type=Path)
    p.add_argument('--out',type=Path,default=Path(__file__).with_name('gradient_original_prefix_results.json'));p.add_argument('--slabs',type=int,default=45)
    p.add_argument('--only',type=int);p.add_argument('--indices',type=lambda s:tuple(map(int,s.split(':'))))
    p.add_argument('--selftest',action='store_true');p.add_argument('--receipts',type=Path,nargs='+')
    a=p.parse_args();require(1<=a.slabs<=45,'Bounded original prefix length')
    if a.selftest:
        print(json.dumps(exact_checks(),indent=2),flush=True)
    elif a.directory:run(a)
    else:combine(a.receipts or [a.out],a.out)
