#!/usr/bin/env python3
"""Evolving original geometry reverses a local clipped pressure improvement.

Complete observer operators are reconstructed from one retained original NS
archive. Boundary variation, arithmetic, observation tails, original incoming
NS errors and time variation are paid. The actual PDE transfer is analytic;
no new Lean certificate, forced dynamics or full-family payment is claimed.
"""
import argparse
from fractions import Fraction as Q
import gc
import hashlib
import json
from pathlib import Path
import sys
import time
import numpy as np
import sympy as sym
import gradient_original_prefix as g
import positive_head_reserve as ph
import pressure_prefix_certificate as pc
from pressure_operator_enclosure import Ball,linear,resize
from pressure_polynomial_enclosure import signed_inner,sqrt_upper

ROOT=Path(__file__).resolve().parent
INDEX=31
VELOCITY_PIN='45aa0770d30d7f71673983177e76a6e37e2303e74abef5cf2ff14a8c6def1531'
GRADIENT_PIN='d4a10b6b3b2c1ace7de2769245fd930e263a4e7ed71a85f835d1386538787754'
RAW_PIN='7b90de3392e6b1cd7cc57acebc2d9ad96d0884d39a342b0bd93e502547ee6fd1'
BIRTH_PIN='7594420ddd75e1d861a70a082b60f7e3045784666c4bb594d2f89a9d2ca39263'
require=pc.require

def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()

def inputs():
    require(digest(ROOT/'finer_pressure_prefix_results.json')==VELOCITY_PIN
            and digest(ROOT/'gradient_original_prefix_results.json')==GRADIENT_PIN,
            'EHR1: accepted complete original velocity and gradient receipts match')
    require(digest(ROOT/'original_head_birth_results.json')==BIRTH_PIN,
            'EHR1: the accepted initial joint geometric birth is pinned')
    birth=json.loads((ROOT/'original_head_birth_results.json').read_text())
    require(birth['source_sha256']==digest(ROOT/'original_head_birth.py'),
            'EHR1: the accepted original birth source has not changed')
    original=json.loads((ROOT/'finer_pressure_prefix_results.json').read_text())
    prefix=json.loads((ROOT/'gradient_original_prefix_results.json').read_text())
    require(prefix['complete_original_prefix'] and prefix['nu_exact']=='1/5000'
            and prefix['datum']=='(3cos y+cos z,0,cos x)'
            and original['records'][INDEX]['reference_sha256']==RAW_PIN,
            'EHR1: one original datum, viscosity, clock and literal retained reference')
    for name,sha in prefix['dependencies_sha256'].items():
        require(Path(name).name==name and digest(ROOT/name)==sha,
                'EHR1: accepted mathematical dependencies have not changed')
    return original,prefix

def build_fields(archive,directory,index=INDEX):
    original,_=inputs();theta,_=g.known_reference()
    directory.mkdir(parents=True,exist_ok=True)
    start=time.monotonic()
    with np.load(archive/f'slab-{index}.npz') as data:raw=data['raw']
    digest=hashlib.sha256(raw.tobytes()).hexdigest()
    require(digest==original['records'][index]['reference_sha256'],
            'EHR1: the literal stored original slab matches the actual NS comparison')
    coeff=g.relative_coefficients(raw,index,theta[index])
    cost=g.CompleteCost();ops=cost.ops;bw=g.bw;pc=g.pc
    w=ops.physical(coeff[0])
    s,p,b,t,N,ph,th=cost.quadratic([w],0)
    qh=ops.pressure_tensor(linear([ops.outer(w,N)],[Q(2)]),63)
    bh=ops.spectral(b,42)
    tensors=[];rhos=[]
    v=Ball(resize(coeff[0].center,128),coeff[0].radius)
    for axis in range(3):
        dw=ops.physical(ops.derivative(v,axis,21))
        tensors.append(ops.outer(dw,dw));rhos.append(bw.dot(dw,dw))
    tr=linear(tensors,[Q(1)]*3);rho=linear(rhos,[Q(1)]*3)
    dp=ops.physical(ops.pressure_tensor(tr,42))
    d=linear([rho,dp],[Q(1),Q(2)]);dh=ops.spectral(d,42)
    del tensors,rhos,tr,rho,dp,t,th,ph;gc.collect()
    arrays={'b':bh.center[...,0],'q':qh.center[...,0],'d':dh.center[...,0]}
    fields={}
    for name,a in [('b',bh),('q',qh),('d',dh)]:
        support=63 if name=='q' else 42
        fields[name]=dict(radius=a.radius,L2=float(bw.upper(bw.normball(a))),
            W0=float(bw.upper(ops.wiener(a,support))),directions=[])
        for j in range(3):
            axis=abs(ops.K[...,j])
            fields[name]['directions'].append([float(pc.total_upper(pc.up(axis**r*pc.vector_sizes(a.center))))
                                               for r in (1,2)])
        fields[name]['tails']={str(k):float(pc.total_upper(pc.vector_sizes(a.center)[np.any(abs(ops.K)>k,axis=-1)]))
                              for k in (8,12,16,20,24,32)}
    destination=directory/f'fields-{index}.npz'
    np.savez(destination,**arrays)
    result=dict(index=index,raw_sha256=digest,fields=fields,npz_sha256=hashlib.sha256(destination.read_bytes()).hexdigest(),
                reference_negative_l2_native=float(np.sqrt(np.mean(np.maximum(-b.center[...,0],0)**2))),
                seconds=time.monotonic()-start,scope='Complete enclosed finite observer fields; no clipped quadrature or actual-flow sign certificate yet')
    (directory/f'fields-{index}.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(stage='Complete observer fields',index=index,seconds=result['seconds'])),flush=True)
    return result

def smooth_bounds(directory,index=INDEX):
    fft=pc.EnclosedFFT(128);K=pc.frequency_grid(128);k2=np.sum(K*K,axis=-1)
    extend=float(pc.up(float(Q(3,2)*Q(22,7)**2/128**2)))
    started=time.monotonic()
    arrays=dict(np.load(directory/f'fields-{index}.npz'))
    result={}
    for name in ['b','q']:
        a=arrays[name];mag=pc.vector_sizes(a[...,None]);records=[]
        for axis,r in [(0,0)]+[(j,r) for j in range(3) for r in (1,2)]:
            c=(1j*K[...,axis])**r*a
            derivative_rounding=pc.mul(128*pc.U,pc.norm(c))
            values,error=fft.physical(c,derivative_rounding)
            maximum=float(pc.up(abs(values).max()))
            tail=pc.total_upper(pc.up(mag*abs(K[...,axis])**r*k2))
            bound=pc.sum_upper([maximum,pc.mul(fft.sqrt_volume,error),pc.mul(extend,tail)])
            records.append(dict(axis=axis,order=r,grid_maximum=maximum,error=error,derivative_rounding=derivative_rounding,W2=tail,upper=bound))
            if r==0 and name=='b':
                negative_max=pc.sum_upper([max(0.,float(pc.up(-values.min()))),pc.mul(fft.sqrt_volume,error),pc.mul(extend,tail)])
        result[name]=records
    B=result['b'];Qb=result['q'];q0=Qb[0]['upper'];bounds=[]
    for j in range(3):
        bj,bjj=B[1+2*j]['upper'],B[2+2*j]['upper']
        qj,qjj=Qb[1+2*j]['upper'],Qb[2+2*j]['upper']
        bounds.append(pc.sum_upper([pc.mul(negative_max,qjj),pc.mul(2*bj,qj),pc.mul(2*q0,bjj)]))
    output=dict(index=index,derivative_bounds=result,negative_sup=negative_max,BV_second_derivative=bounds,
                npz_sha256=hashlib.sha256((directory/f'fields-{index}.npz').read_bytes()).hexdigest(),seconds=time.monotonic()-started)
    (directory/f'bounds-{index}.json').write_text(json.dumps(output,indent=2)+'\n')
    print(json.dumps(dict(stage='Smooth derivative bounds',seconds=output['seconds'])),flush=True)
    return output

def roots(n):
    # Certify one unit root exactly, then price every recurrence operation.
    alo,ahi=pc.arctan_interval(5);blo,bhi=pc.arctan_interval(239)
    pi=(16*(alo+ahi)-4*(blo+bhi))/2
    radius=(16*(ahi-alo)+4*(bhi-blo))/n
    angle=2*pi/n;c=cs=Q(1);s=ss=angle
    for j in range(1,33):
        c*=-angle**2/Q((2*j-1)*(2*j));s*=-angle**2/Q((2*j)*(2*j+1))
        cs+=c;ss+=s
    cr=abs(c*angle**2/Q(65*66))+radius
    sr=abs(s*angle**2/Q(66*67))+radius
    unit=complex(float(cs),float(ss))
    require(abs(Q(unit.real)-cs)+cr<Q(1,2**53)
            and abs(Q(unit.imag)-ss)+sr<Q(1,2**53),
            'EHR2: exact rational Taylor bounds enclose the initial unit root')
    row=np.empty(n,complex);row[0]=1
    for j in range(1,n):
        a=row[j-1]
        row[j]=complex(a.real*unit.real-a.imag*unit.imag,
                       a.real*unit.imag+a.imag*unit.real)
    error=20*n*pc.U
    require(error<1e-8,'EHR2: the complete unit-root recurrence error is paid')
    return row,float(pc.up(error))

class PlaneFFT:
    def __init__(self,n):
        self.n=n;bits=n.bit_length()-1
        require(n==2**bits,'EHR2: a radix-two transverse observation grid')
        self.reverse=np.array([int(f'{i:0{bits}b}'[::-1],2) for i in range(n)])
        self.roots,self.root_error=roots(n)
        self.gamma=64*(2*bits)*(pc.U+self.root_error)
        require(self.gamma<1e-6,'EHR2: the transverse butterfly error product is bounded')
    def physical(self,a):
        a=np.array(a,complex,copy=True)
        error=pc.mul(self.gamma,pc.norm(a))
        for axis in range(2):
            a=np.moveaxis(a,axis,0)[self.reverse].copy()
            for width in (2**j for j in range(1,self.n.bit_length())):
                half=width//2
                blocks=a.reshape((self.n//width,width)+a.shape[1:])
                left,right=blocks[:,:half].copy(),blocks[:,half:].copy()
                w=self.roots[::self.n//width][:half].reshape((1,half)+(1,)*(a.ndim-1))
                real=w.real*right.real-w.imag*right.imag
                imag=w.real*right.imag+w.imag*right.real
                blocks[:,:half].real=left.real+real;blocks[:,:half].imag=left.imag+imag
                blocks[:,half:].real=left.real-real;blocks[:,half:].imag=left.imag-imag
            a=np.moveaxis(a,0,axis)
        require(np.isfinite(a).all(),'EHR2: no observation transform overflow')
        return a.real,error

def clipped_quadrature(directory,index=INDEX,n=512,nz=8192,band=16):
    start=time.monotonic();pc.arithmetic_check()
    metadata=json.loads((directory/f'fields-{index}.json').read_text())
    bounds=json.loads((directory/f'bounds-{index}.json').read_text())
    archive=directory/f'fields-{index}.npz'
    require(hashlib.sha256(archive.read_bytes()).hexdigest()==metadata['npz_sha256']==bounds['npz_sha256'],
            'EHR2: completed fields and derivative bounds use the same literal observer archive')
    arrays=dict(np.load(archive));nu=Q(1,5000);K=pc.frequency_grid(128)
    outside=np.any(abs(K)>band,axis=-1)
    rb=Q(pc.total_upper(pc.vector_sizes(arrays['b'][...,None])[outside]))+Q(metadata['fields']['b']['radius'])
    r=arrays['q']-float(nu)*arrays['d']
    rround=Q(8,2**53)*(Q(metadata['fields']['q']['L2'])+nu*Q(metadata['fields']['d']['L2']))
    rr=Q(pc.total_upper(pc.vector_sizes(r[...,None])[outside]))+Q(metadata['fields']['q']['radius'])+nu*Q(metadata['fields']['d']['radius'])+rround
    B=bounds['derivative_bounds']['b'];Qb=bounds['derivative_bounds']['q'];D=metadata['fields']['d']
    btail=Q(pc.total_upper(pc.vector_sizes(arrays['b'][...,None])[outside]))
    bneg=Q(bounds['negative_sup'])+btail
    qtail=Q(pc.total_upper(pc.vector_sizes(arrays['q'][...,None])[outside]))
    # Real rounding in the completed resultant is priced both in its L2
    # comparison and in every cropped-series derivative majorant.
    roundW=Q(sqrt_upper(Q((2*band+1)**3)))
    roundW*=rround
    qsup=Q(Qb[0]['upper'])+qtail+nu*Q(D['W0'])+roundW
    bderiv=[];rderiv=[];M=[];Ms=[]
    for j in range(3):
        bj=[];rj=[]
        for order in (1,2):
            tail=Q(pc.total_upper(pc.up(pc.vector_sizes(arrays['b'][...,None])[outside]*abs(K[...,j][outside])**order)))
            bj.append(Q(B[2*j+order]['upper'])+tail)
            qdtail=Q(pc.total_upper(pc.up(pc.vector_sizes(arrays['q'][...,None])[outside]*abs(K[...,j][outside])**order)))
            rj.append(Q(Qb[2*j+order]['upper'])+qdtail+nu*Q(D['directions'][j][order-1])+band**order*roundW)
        bderiv.append(bj);rderiv.append(rj)
        M.append(bneg*rj[1]+2*bj[0]*rj[0]+2*qsup*bj[1])
        Ms.append(2*bj[0]**2+2*bneg*bj[1])
    # Uniform line variation of (b_-)q. The positive hinge curvature mass
    # equals integral_{b<0} b_jj and is at most 2pi ||b_jj||infinity.
    sizes=[n,n,nz]
    modes=np.arange(-band,band+1);ids=modes%128
    smallb=arrays['b'][np.ix_(ids,ids,ids)]
    smallr=r[np.ix_(ids,ids,ids)]
    del arrays,r,K
    zroots,zradius=roots(nz);fft=PlaneFFT(n);coarse=PlaneFFT(128)
    coarsepos=np.ix_(modes%128,modes%128)
    xy2=modes[:,None]**2+modes[None,:]**2
    positions=np.ix_(modes%n,modes%n)
    selected=[];skipped_margin=Q(1)
    def transverse(a,k):
        weights=zroots[(k*modes)%nz]
        value=np.sum(a*weights[None,None,:],axis=-1)
        W=pc.total_upper(pc.vector_sizes(a[...,None]))
        # Componentwise explicit product/reduction error plus unit-root price.
        error=pc.mul(pc.add(zradius,128*band*pc.U),W)
        return value,error
    for k in range(nz):
        plane,err=transverse(smallb,k)
        zero=plane[band,band].real
        others=plane.copy();others[band,band]=0
        spread=pc.total_upper(pc.vector_sizes(others[...,None]))
        lower=Q(zero)-Q(spread)-Q(err)
        if lower<0:
            a=np.zeros((128,128),complex);a[coarsepos]=plane
            value,radius=coarse.physical(a)
            hessian=Q(pc.total_upper(pc.up(xy2*pc.vector_sizes(plane[...,None]))))+2*band**2*Q(err)
            # At a true transverse minimum its gradient vanishes. Nearest
            # coarse-grid displacement is <=sqrt(2) pi/128.
            lower=Q(float(value.min()))-128*(Q(err)+Q(radius))-Q(22,7)**2*hessian/128**2
        if lower>=0:skipped_margin=min(skipped_margin,lower)
        else:selected.append(k)
    # Apply the Z quadrature first. On every excluded Z node the whole
    # transverse integrand is identically zero. Hence both transverse
    # quadrature errors are charged only on the retained Z fraction.
    fraction=Q(len(selected),nz)
    qerror=Q(22,7)**2*(fraction*(M[0]/n**2+M[1]/n**2)+M[2]/nz**2)/2
    stockerror=Q(22,7)**2*(fraction*(Ms[0]/n**2+Ms[1]/n**2)+Ms[2]/nz**2)/2
    print(json.dumps(dict(index=index,grid=sizes,selected_z=len(selected),BV_cost_error=float(6*qerror),stock_error=float(stockerror),stage='Certified observer quadrature; physical transfer pending')),flush=True)
    integral=[Q(0),Q(0)];stock=[Q(0),Q(0)]
    for visit,k in enumerate(selected):
        bs,bzerror=transverse(smallb,k);rs,rzerror=transverse(smallr,k)
        bc=np.zeros((n,n),complex);rc=np.zeros((n,n),complex)
        bc[positions]=bs;rc[positions]=rs
        b,bfft=fft.physical(bc);r,rfft=fft.physical(rc)
        db=Q(bzerror)+Q(bfft);dr=Q(rzerror)+Q(rfft)
        neg=np.maximum(-b,0)
        l,h=signed_inner(neg,r);l/=n*n;h/=n*n
        # Lipschitz clipping, with normalized finite-grid L2 errors.
        rnorm=Q(pc.norm(r))/n;bnorm=Q(pc.norm(neg))/n
        err=db*rnorm+(bnorm+db)*dr
        integral[0]+=l-err;integral[1]+=h+err
        l,h=signed_inner(neg,neg);l/=n*n;h/=n*n
        err=2*bnorm*db+db*db
        stock[0]+=l-err;stock[1]+=h+err
        if (visit+1)%32==0:
            print(json.dumps(dict(done=visit+1,total=len(selected),elapsed=time.monotonic()-start)),flush=True)
    integral=[v/nz for v in integral];stock=[v/nz for v in stock]
    # Cropping is only of the completed observer, with its full exact tail.
    # Dynamics, pressure and nonlinear generation were never truncated here.
    q2=Q(metadata['fields']['q']['L2'])+nu*Q(D['L2'])
    field_error=rb*q2+(bneg+rb)*rr
    cost=[6*(integral[0]-qerror-field_error),6*(integral[1]+qerror+field_error)]
    sn=[max(Q(0),stock[0]-stockerror),stock[1]+stockerror]
    negnorm=Q(pc.up(float(np.sqrt(float(sn[1])))))+rb
    while (negnorm-rb)**2<sn[1]:negnorm=Q(pc.up(float(negnorm)))
    output=dict(index=index,grid=sizes,band=band,selected_z=len(selected),skipped_min_margin=str(skipped_margin),
        discrete_integral_interval=list(map(str,integral)),discrete_negative_square_interval=list(map(str,stock)),
        integral=list(map(str,cost)),negative_square_interval=list(map(str,sn)),negative_L2_upper=str(negnorm),
        head_negative_sup=str(bneg),resultant_sup=str(qsup),head_derivative_bounds=[[str(v) for v in row] for row in bderiv],
        resultant_derivative_bounds=[[str(v) for v in row] for row in rderiv],resultant_L2_upper=str(q2),
        BV_second=list(map(str,M)),stock_second=list(map(str,Ms)),BV_error=str(6*qerror),
        completed_field_error=str(6*field_error),head_L2_radius=str(rb),resultant_L2_radius=str(rr),
        fields_sha256=metadata['npz_sha256'],source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        seconds=time.monotonic()-start,scope='Certified completed-reference clipped pressure+heat observation; actual NS transfer not yet accepted')
    (directory/f'quadrature-{index}.json').write_text(json.dumps(output,indent=2)+'\n')
    print(json.dumps(dict(index=index,cost=list(map(float,cost)),negative_L2=float(negnorm),seconds=output['seconds'])),flush=True)
    return output

def physical_price(metadata,quad,prefix,index=INDEX):
    row=prefix['records'][index];fields=row['fields'];c={k:Q(v) for k,v in fields['caps'].items()}
    require(row['reference_sha256']==metadata['raw_sha256']
            and quad['fields_sha256']==metadata['npz_sha256'],
            'EHR3: physical transfer and all observations use the same original slab')
    alpha=Q(1,4096);length=g.STEP*alpha;midpoint=(Q(index)+Q(1,2))*g.STEP
    B=Q(quad['negative_L2_upper']);Qr=Q(metadata['fields']['q']['L2'])+g.NU*Q(metadata['fields']['d']['L2'])
    U,G,Ninf=c['U'],c['G'],c['W']*c['W1']
    sizes=[{k:Q(v) for k,v in x.items()} for x in fields['coefficient_sizes']]
    change=lambda k:sum(sizes[j][k]*alpha**j for j in range(1,len(sizes)))
    x,y,z,zg=map(change,['L2','H1','W0','W1'])
    db=3*U*x+Q(3,2)*z*x
    dn=G*x+(U+z)*y
    dq=2*(Ninf*x+(U+z)*dn)
    dd=6*G*y+3*zg*y
    reference_change=6*(db*Qr+(B+db)*(dq+g.NU*dd))

    # Actual whole-velocity errors, original incoming state and full-reference
    # comparison are inherited. The cumulative H2 bill also bounds this subset.
    error={k:Q(v) for k,v in row['error'].items()}
    X,Y,A=error['X'],error['Y'],error['integrated_H2_error']
    a0,a1=3*U*X,Q(3,2)*X
    n0=G*X+U*Y
    r0=2*(Ninf*X+U*n0)+6*g.NU*G*Y
    r1=2*(U*Y+n0);r2=2*Y
    coeff=[a0*Qr+(B+a0)*r0,a1*Qr+(B+a0)*r1+a1*r0,(B+a0)*r2+a1*r1,a1*r2]
    moments=[length]+list(g.bh.agmon_bills(Y,A,length))
    CA=26*Q(22,7)
    zZ=g.root(CA*Y)*g.root(g.root(length))*g.root(A)*g.root(g.root(A))
    z2Z=CA*Y*A
    actual_error=6*(sum(a*b for a,b in zip(coeff,moments))+12*g.NU*((B+a0)*zZ+a1*z2Z))
    lo,hi=map(Q,quad['integral']);reference_lower=lo-reference_change
    physical_lower=length*reference_lower-actual_error
    require(reference_lower>0 and physical_lower>Q(1,10**13),
            'EHR3: original comparison and time prices retain a strict physical sign')
    output=dict(status='Strict actual original later clipping-bill reversal',index=index,datum=prefix['datum'],nu_exact=str(g.NU),
        original_window_exact=[str(midpoint-length/2),str(midpoint+length/2)],length=str(length),
        completed_reference_cost_interval=quad['integral'],reference_time_change_upper=str(reference_change),
        uniform_reference_cost_lower=str(reference_lower),actual_comparison_integral_error=str(actual_error),
        actual_clipping_bill_integral_lower=str(physical_lower),actual_average_lower=str(physical_lower/length),
        reference_changes={k:str(v) for k,v in zip(['X','Y','W0','W1','head','nonlinearity','pressure','heat_source'],[x,y,z,zg,db,dn,dq,dd])},
        inherited_original_error={k:str(v) for k,v in error.items() if k in ['X','Y','integrated_H2_error']},
        actual_error_polynomial=list(map(str,coeff)),Agmon_moments=list(map(str,moments)),zZ_bill=str(zZ),z2Z_bill=str(z2Z),
        raw_sha256=row['reference_sha256'],velocity_receipt_sha256=prefix['velocity_receipt_sha256'],
        gradient_receipt_sha256=hashlib.sha256((ROOT/'gradient_original_prefix_results.json').read_bytes()).hexdigest(),
        scope='Complete intrinsic pressure+heat correction, before diffusion improvement; strictly positive for every theta in[0,1]. Complete parent work remains separate. No forced, blowup or full-family payment claim.')
    return output


def actual_transfer(directory,index=INDEX):
    _,prefix=inputs()
    quad=json.loads((directory/f'quadrature-{index}.json').read_text())
    metadata=json.loads((directory/f'fields-{index}.json').read_text())
    output=physical_price(metadata,quad,prefix,index)
    (directory/f'actual-transfer-{index}.json').write_text(json.dumps(output,indent=2)+'\n')
    return output


def inherited_errors(prefix,original):
    X=Y=0.;h2=Q(0);lowernu=float(pc.down(.0002))
    change=abs(g.NU-Q(.0002));kappa=27*(26*Q(22,7))**2/(32*Q(lowernu)**3)
    for index in range(INDEX+1):
        nominal=original['records'][index];row=dict(nominal)
        row['epsilon0']=pc.add(row['epsilon0'],float(g.bw.upper(change*Q(row['D']))))
        row['epsilon1']=pc.add(row['epsilon1'],float(g.bw.upper(37*change*Q(row['D']))))
        ctl=pc.control_step(X,Y,row,float(g.STEP),lowernu);X,Y=ctl['X'],ctl['Y']
        require(ctl==prefix['records'][index]['original_control'],
                'EHR1: every original incoming comparison error is carried')
        x,y=Q(ctl['Xmax']),Q(ctl['Ymax'])
        h2+=g.STEP*(4*Q(row['S'])*y*y+2*Q(row['D'])*x*y+2*kappa*y**6+2*Q(row['epsilon1'])*y)
    price=g.actual_price(prefix['records'][INDEX]['fields'],ctl,h2/g.NU)
    require(price==prefix['records'][INDEX]['error'],
            'EHR3: the complete original H2 and reference comparison price replays')
    return price


def exact_checks():
    # Independent full Fourier operators, before any clipping observation.
    f=ph.f;w=ph.se.Series.vsum(f.fixture(),ph.old.original(Q(3,2),-1,Q(2,5)))
    physical=ph.evolution_checks(w,ph.old.original(Q(2,3),0,Q(-3,5)),Q(1,7),
                                 'complete_pressure_heat_and_both_parents')
    require(all(Q(v)!=0 for v in physical['both_parent_variations']),
            'EHR5: independent full physical field has both nonzero pressure parent legs')
    values=ph.fields(w);exact=dict(b=values[2],q=values[7],d=values[5])
    n,band=32,3;a=np.zeros((n,n,n,3),complex);conversion=Q(0)
    for j,row in enumerate(w):
        for k,v in row.items():
            xr,yi=Q(str(v.x)),Q(str(v.y));z=complex(float(xr),float(yi))
            a[tuple(t%n for t in k)+(j,)]=z
            conversion+=abs(Q(z.real)-xr)+abs(Q(z.imag)-yi)
    cost=g.CompleteCost(band,n);ops=cost.ops;v=Ball(a,float(g.bw.upper(conversion)))
    wp=ops.physical(v);s,p,b,t,N,ps,ts=cost.quadratic([wp],0)
    q=ops.pressure_tensor(linear([ops.outer(wp,N)],[Q(2)]),3*band)
    tensor=[];rhos=[]
    for axis in range(3):
        derivative=ops.physical(ops.derivative(v,axis,band))
        tensor.append(ops.outer(derivative,derivative));rhos.append(g.bw.dot(derivative,derivative))
    d=linear([linear(rhos,[Q(1)]*3),ops.physical(ops.pressure_tensor(linear(tensor,[Q(1)]*3),2*band))],[Q(1),Q(2)])
    checked={}
    for name,field,support in [('b',ops.spectral(b,2*band),2*band),('q',q,3*band),('d',ops.spectral(d,2*band),2*band)]:
        target=np.zeros_like(field.center);extra=Q(0)
        for k,z in exact[name].items():
            xr,yi=Q(str(z.x)),Q(str(z.y));c=complex(float(xr),float(yi))
            target[tuple(t%n for t in k)+(0,)]=c
            extra+=abs(Q(c.real)-xr)+abs(Q(c.imag)-yi)
        require(Q(pc.norm(field.center-target))<=Q(field.radius)+extra,
                'EHR4: complete observer agrees with independent rational '+name)
        checked[name]=dict(modes=len(exact[name]),radius=field.radius)
    del cost,ops,v,wp,s,p,b,t,N,ps,ts,q,d,tensor,rhos,a
    gc.collect()
    # Closed-form integrals check the nonsmooth quadrature, not just its FFT.
    fixtures=[]
    for n in (16,32,64):
        fft=PlaneFFT(n);a=np.zeros((n,n),complex);a[1,0]=a[-1,0]=.5
        head,err=fft.physical(a);neg=np.maximum(-head,0)
        for sign in (-1,1):
            lo,hi=signed_inner(neg,sign*head);lo/=n*n;hi/=n*n
            error=Q(4*err)+Q(22,7)**2*Q(5,2)/n**2
            target=-Q(sign,4)
            require(lo-error<=target<=hi+error,
                    'EHR4: clipped cosine work has the exact integral -sign/4')
            fixtures.append(dict(n=n,sign=sign,exact=str(target)))
        lo,hi=signed_inner(neg,neg);lo/=n*n;hi/=n*n
        error=Q(4*err)+2*Q(22,7)**2/n**2
        require(lo-error<=Q(1,4)<=hi+error,
                'EHR4: squared negative head has exact integral1/4')
    # Complete bill identities keep BOTH physical parent legs and spent stock.
    kdot,parent,G,nu,theta,rwork=sym.symbols('kdot parent G nu theta rwork')
    require(sym.expand((rwork+6*theta*nu*G)-(-kdot+parent-6*nu*(1-theta)*G))
            ==rwork+kdot-parent+6*nu*G,
            'EHR5: equivalent observer bills retain parent work and viscosity')
    return dict(complete_rational_fields=checked,complete_physical_balance=physical,closed_form_clipped_fixtures=fixtures,
                squared_head_fixtures=3,scope='Exact operators and clipped observation tests; not a new Lean PDE theorem')


def dependency_pins():
    return dict(sorted((p.name,digest(p)) for mod in tuple(sys.modules.values())
        if (name:=getattr(mod,'__file__',None)) and (p:=Path(name).resolve()).parent==ROOT
        and p!=Path(__file__).resolve()))


def assemble(directory,destination):
    original,prefix=inputs();inherited_errors(prefix,original)
    report=dict(status='Actual original later clipping-bill reversal',datum=prefix['datum'],nu_exact=str(g.NU),
        index=INDEX,raw_sha256=RAW_PIN,velocity_receipt_sha256=VELOCITY_PIN,gradient_receipt_sha256=GRADIENT_PIN,
        initial_birth_receipt_sha256=BIRTH_PIN,
        fields=json.loads((directory/f'fields-{INDEX}.json').read_text()),
        smooth_bounds=json.loads((directory/f'bounds-{INDEX}.json').read_text()),
        quadrature=json.loads((directory/f'quadrature-{INDEX}.json').read_text()),
        actual=json.loads((directory/f'actual-transfer-{INDEX}.json').read_text()),
        exact_checks=exact_checks(),source_sha256=digest(Path(__file__)),dependencies_sha256=dependency_pins(),
        scope='Completed reference arithmetic and analytic actual NS/error transfer; no new Lean certificate, full-family reserve, full-transient survival or whole-space transfer')
    destination.write_text(json.dumps(report,indent=2)+'\n')
    return report


def verify(report):
    original,prefix=inputs();inherited_errors(prefix,original)
    require(report['source_sha256']==digest(Path(__file__)), 'EHR1: current checker source is pinned')
    for name,sha in report['dependencies_sha256'].items():
        require(Path(name).name==name and digest(ROOT/name)==sha,'EHR1: every mathematical dependency matches')
    require(report['exact_checks']==exact_checks(),'EHR4: independent operator and clipped fixtures replay')
    q=report['quadrature'];M=list(map(Q,q['BV_second']));Ms=list(map(Q,q['stock_second']))
    B=Q(q['head_negative_sup']);R=Q(q['resultant_sup'])
    for j,(b,r) in enumerate(zip(q['head_derivative_bounds'],q['resultant_derivative_bounds'])):
        bj,bjj=map(Q,b);rj,rjj=map(Q,r)
        require(M[j]==B*rjj+2*bj*rj+2*R*bjj and Ms[j]==2*bj*bj+2*B*bjj,
                'EHR2: complete weak boundary curvature and squared-head bounds replay')
    nx,ny,nz=q['grid'];fraction=Q(q['selected_z'],nz)
    qe=Q(22,7)**2*(fraction*(M[0]/nx**2+M[1]/ny**2)+M[2]/nz**2)/2
    se=Q(22,7)**2*(fraction*(Ms[0]/nx**2+Ms[1]/ny**2)+Ms[2]/nz**2)/2
    require(Q(q['BV_error'])==6*qe,'EHR2: every nonsmooth quadrature direction is paid')
    rb,rr=Q(q['head_L2_radius']),Q(q['resultant_L2_radius'])
    fe=rb*Q(q['resultant_L2_upper'])+(B+rb)*rr
    lo,hi=map(Q,q['discrete_integral_interval'])
    require(q['integral']==list(map(str,[6*(lo-qe-fe),6*(hi+qe+fe)])),
            'EHR2: completed observer errors and every signed grid sum remain')
    lo,hi=map(Q,q['discrete_negative_square_interval'])
    require(q['negative_square_interval']==list(map(str,[max(Q(0),lo-se),hi+se])),
            'EHR2: squared clipping error is retained')
    actual=report['actual']
    require(actual==physical_price(report['fields'],q,prefix),
            'EHR3: full time variation, original physical prices and every Agmon term replay')
    lower=Q(q['integral'][0])-Q(actual['reference_time_change_upper'])
    price=Q(actual['actual_comparison_integral_error']);length=Q(actual['length'])
    require(Q(actual['uniform_reference_cost_lower'])==lower
            and Q(actual['actual_clipping_bill_integral_lower'])==length*lower-price
            and length*lower-price>Q(1,10**13),
            'EHR3: time variation and the same original physical errors preserve a strict actual sign')
    require(Q(actual['actual_average_lower'])>Q(26,10**8),
            'EHR3: the actual average correction exceeds2.6e-7')
    print(json.dumps(dict(status=report['status'],actual_integral_lower=float(length*lower-price),
        actual_average_lower=float((length*lower-price)/length),scope=report['scope'])),flush=True)


def main():
    p=argparse.ArgumentParser();p.add_argument('--archive',type=Path);p.add_argument('--work',type=Path)
    p.add_argument('--out',type=Path,default=Path(__file__).with_name('evolved_head_reversal_results.json'))
    args=p.parse_args()
    if args.archive:
        require(args.work is not None,'A destination for complete observer fields is required')
        build_fields(args.archive,args.work);smooth_bounds(args.work);clipped_quadrature(args.work)
        actual_transfer(args.work);report=assemble(args.work,args.out)
    else:report=json.loads(args.out.read_text())
    verify(report)

if __name__=='__main__':main()
