#!/usr/bin/env python3
"""Finite Gaussian collar test; no nonlinear or uniform tail assertion.

All free axial links, ordered connector supports and Gaussian Schur levels
are retained. The precision is the Maxwell action plus every soft block
penalty, at identity, in the same normalization as averaged_haar_importance.
Condition on the full structural collar, including selected links at zero.
The reported l1 gains are exact finite-matrix norms up to floating error.
"""
import argparse, hashlib, importlib.util, importlib.metadata, itertools, json, platform, time
from pathlib import Path
import numpy as np
from scipy.linalg import cho_factor, cho_solve

SRC = Path(__file__).with_name('averaged_haar_importance.py')
spec = importlib.util.spec_from_file_location('haar', SRC)
haar = importlib.util.module_from_spec(spec)
spec.loader.exec_module(haar)

def key(k, x, mu):
    return (k, *map(int, x), int(mu))

def rootkey(k, x, mu, side):
    x = np.asarray(x, int) % (2*side)
    edge = 4*haar.index[tuple(x % 2)]+mu
    if edge in haar.tree:
        return None
    return key(k, x, mu)

def kernel_support(k, cell, mu, side):
    supp = set()
    endpoint = np.eye(4, dtype=int)[mu]*2
    def add(x, nu):
        q = rootkey(k, 2*np.array(cell)+x, nu, side)
        if q is not None:
            supp.add(q)
    for eps in haar.bits:
        prefix = np.zeros(4, int)
        for nu in range(4):
            if eps[nu]:
                add(prefix, nu)
                add(prefix+endpoint, nu)
                prefix[nu] += 1
        add(eps, mu)
        add(eps+endpoint//2, mu)
    if k > 1:
        q = rootkey(k-1, np.array(cell), mu, side//2)
        if q is not None:
            supp.add(q)
    return supp

def collar(side, depth, selected):
    touching = []
    for k in range(1, min(2, depth)+1):
        L = side*2**(k-1)
        for x in itertools.product(range(L), repeat=4):
            for mu in range(4):
                supp = kernel_support(k, x, mu, L)
                if selected in supp:
                    touching.append(supp)
    if depth == 1:
        for x in itertools.product(range(2*side), repeat=4):
            x = np.array(x)
            for mu in range(4):
                for nu in range(mu+1, 4):
                    supp = {rootkey(1, x, mu, side),
                            rootkey(1, x+np.eye(4,dtype=int)[mu], nu, side),
                            rootkey(1, x+np.eye(4,dtype=int)[nu], mu, side),
                            rootkey(1, x, nu, side)}-{None}
                    if selected in supp:
                        touching.append(supp)
    return sorted(set().union(*touching)), len(touching)

def coord(q):
    k, *x, mu = q
    x = np.array(x)
    edge = 4*haar.index[tuple(x % 2)]+mu
    i = int(np.flatnonzero(haar.free == edge)[0])
    return k, (*map(int, x//2), i)

def adjoint_parent(g, level):
    # R maps a full parent link field to the next free coordinate field.
    v = np.einsum('...ji,...jz->...iz', level['R'].conj(),
                  np.fft.fftn(g, axes=haar.axes, norm='ortho'), optimize=True)
    v = np.fft.ifftn(v, axes=haar.axes, norm='ortho')
    return np.stack([v[tuple(slice(int(t),None,2) for t in haar.bits[e//4])+(e%4,)]
                     for e in haar.free], axis=-2)

def embed_batch(x, L):
    out = np.zeros((2*L,)*4+(4,x.shape[-1]), dtype=x.dtype)
    for i,e in enumerate(haar.free):
        out[tuple(slice(int(t),None,2) for t in haar.bits[e//4])+(e%4,)] = x[...,i,:]
    return out

def cov_apply(model, rhs):
    g = [x.copy() for x in rhs]
    for k in range(model.depth,1,-1):
        g[k-2] += adjoint_parent(g[k-1], model.levels[k])
    out = []
    for k in range(1,model.depth+1):
        level = model.levels[k]
        gf = np.fft.fftn(g[k-1], axes=haar.axes, norm='ortho')
        w = level['W']
        val = np.einsum('...ij,...jk,...klz->...ilz', w, w.conj().swapaxes(-1,-2),
                        gf[...,None,:], optimize=True)[...,0,:]
        if k > 1:
            parent = embed_batch(out[-1], model.levels[k-1]['L'])
            val += np.einsum('...ij,...jz->...iz', level['R'],
                            np.fft.fftn(parent, axes=haar.axes,norm='ortho'), optimize=True)
        out.append(np.fft.ifftn(val, axes=haar.axes,norm='ortho'))
    return out

def unembed_batch(field):
    return np.stack([field[tuple(slice(int(t),None,2) for t in haar.bits[e//4])+(e%4,)]
                     for e in haar.free],axis=-2)

def direct_precision(model, coordinates):
    """Differentiate the original coupled quadratic form, without its Schur factors."""
    out=[np.zeros_like(x) for x in coordinates]
    for k,x in enumerate(coordinates,1):
        level=model.levels[k]
        xf=np.fft.fftn(x,axes=haar.axes,norm='ortho')
        delta=np.einsum('...ij,...jz->...iz',level['Q'],xf,optimize=True)
        if k>1:
            delta-=np.fft.fftn(embed_batch(coordinates[k-2],model.levels[k-1]['L']),
                               axes=haar.axes,norm='ortho')
        value=model.alpha*np.einsum('...ji,...jz->...iz',level['Q'].conj(),delta,optimize=True)
        out[k-1]+=np.fft.ifftn(value,axes=haar.axes,norm='ortho')
        if k>1:
            out[k-2]-=model.alpha*unembed_batch(np.fft.ifftn(delta,axes=haar.axes,norm='ortho'))
    fine=embed_batch(coordinates[-1],model.levels[model.depth]['L'])
    gradient=np.zeros_like(fine)
    for mu in range(4):
        for nu in range(mu+1,4):
            c=fine[...,mu,:]+np.roll(fine[...,nu,:],-1,axis=mu)-np.roll(fine[...,mu,:],-1,axis=nu)-fine[...,nu,:]
            gradient[...,mu,:]+=c-np.roll(c,1,axis=nu)
            gradient[...,nu,:]+=np.roll(c,1,axis=mu)-c
    out[-1]+=unembed_batch(gradient)
    return out

def run(side, depth, alpha):
    t0=time.monotonic()
    selected=key(1,[1,0,0,0],0)
    cols, ntouch=collar(side,depth,selected)
    model=haar.Tangent(side,depth,[0]*4,alpha)
    n=len(cols)
    cross=[np.empty((model.levels[k]['L'],)*4+(49,n),complex)
           for k in range(1,depth+1)]
    precision_residual=0.
    for lo in range(0,n,8):
        cc=cols[lo:lo+8]
        rhs=[np.zeros((model.levels[k]['L'],)*4+(49,len(cc)),complex)
             for k in range(1,depth+1)]
        for a,q in enumerate(cc):
            k,ix=coord(q)
            rhs[k-1][ix+(a,)]=1
        out=cov_apply(model,rhs)
        if lo==0:
            precision_residual=max(float(abs(a-b).max()) for a,b in zip(direct_precision(model,out),rhs))
        for k in range(depth):
            cross[k][...,lo:lo+len(cc)]=out[k]
    cov=np.array([cross[k-1][ix] for k,ix in map(coord,cols)])
    imaginary=max(float(abs(x.imag).max()) for x in cross)
    symmetry=float(abs(cov-cov.T.conj()).max())
    chol=cho_factor(cov.real,lower=True)
    inv=cho_solve(chol,np.eye(n))
    selected_col=cols.index(selected)
    mask=np.ones(n,bool);mask[selected_col]=False
    result=[]
    maxpin=0.
    witness=None
    for k in range(depth):
        flat=cross[k].reshape(-1,n).real
        interp=flat@inv
        gains=np.abs(interp[:,mask]).sum(axis=1)
        idx=int(np.argmax(gains))
        ix=np.unravel_index(idx,cross[k].shape[:-1])
        eps=haar.bits[haar.free[ix[-1]]//4]
        mu=int(haar.free[ix[-1]]%4)
        x=2*np.array(ix[:4])+eps
        target=key(k+1,x,mu)
        row=interp[idx]
        b=np.sign(row);b[selected_col]=0
        mean=float(row@b)
        for a,q in enumerate(cols):
            kk,jx=coord(q)
            if kk==k+1:
                e=np.eye(n)[a]
                maxpin=max(maxpin,float(abs(interp[np.ravel_multi_index(jx,cross[k].shape[:-1])]-e).max()))
        result.append(dict(level=k+1,maximum_scalar_linf_gain=float(gains[idx]),
                           witness_output=target,attained_mean=mean,
                           output_already_pinned=target in cols))
        if witness is None or mean>witness['attained_mean']:
            witness=dict(output=target,attained_mean=mean,collar_values=b.tolist())
    assert imaginary<1e-9 and symmetry<1e-9 and maxpin<1e-8 and precision_residual<1e-9
    return dict(side=side,depth=depth,alpha=alpha,touching_factors=ntouch,
        collar_size=n,selected=selected,per_level=result,witness=witness,collar=cols,
        residuals=dict(imaginary=imaginary,covariance_symmetry=symmetry,
                       conditional_pin=maxpin,direct_precision=precision_residual,
                       direct_precision_columns_checked=min(8,n),**model.diag),elapsed_seconds=time.monotonic()-t0)

def exact_zero_mode():
    """Rational periodic-cell certificate, not a Lean proof or a depth bound."""
    import sympy as sp
    selected=key(1,[1,0,0,0],0)
    pins,_=collar(3,1,selected)
    known=sorted({coord(q)[1][-1] for q in pins})
    selected_type=coord(selected)[1][-1]
    unknown=[i for i in range(49) if i not in known]
    rows=[]
    for eps in haar.bits:
        for mu in range(4):
            for nu in range(mu+1,4):
                c=[0]*64
                em=(eps+np.eye(4,dtype=int)[mu])%2
                en=(eps+np.eye(4,dtype=int)[nu])%2
                for x,axis,sign in [(eps,mu,1),(em,nu,1),(en,mu,-1),(eps,nu,-1)]:
                    c[4*haar.index[tuple(x)]+axis]+=sign
                rows.append([c[e] for e in haar.free])
    curl=sp.Matrix(rows)
    # At zero Bloch momentum the ordered connectors cancel, and each
    # surviving link has block coefficient 1/8. For alpha=4, 16 H is integer.
    h16=16*curl.T*curl+sp.Matrix(49,49,lambda i,j:int(haar.free[i]%4==haar.free[j]%4))
    m,q=haar.cell_operators([0]*4,[0]*4)
    numerical=m[np.ix_(haar.free,haar.free)]+4*q[:,haar.free].conj().T@q[:,haar.free]
    stencil_error=float(abs(16*numerical-np.array(h16).astype(float)).max())
    assert stencil_error<1e-11
    aa=h16.extract(unknown,unknown)
    lower,diagonal=aa.LDLdecomposition(hermitian=False)
    assert lower*diagonal*lower.T==aa
    assert all(lower[i,i]==1 and diagonal[i,i]>0 for i in range(len(unknown)))
    regression=-aa.inv(method='LU')*h16.extract(unknown,known)
    gains=[sum(abs(regression[i,j]) for j,t in enumerate(known) if t!=selected_type)
           for i in range(len(unknown))]
    i=max(range(len(unknown)),key=lambda i:gains[i])
    boundary=sp.Matrix([0 if t==selected_type else sp.sign(regression[i,j]) for j,t in enumerate(known)])
    interior=regression*boundary
    residual=aa*interior+h16.extract(unknown,known)*boundary
    assert residual==sp.zeros(len(unknown),1)
    assert interior[i]==gains[i] and gains[i]>1
    return dict(scope='Exactly solved zero-Bloch-momentum periodic-cell quadratic system; its correspondence with the nonlinear law is not a Lean theorem.',
        alpha=4,precision_times_16=h16.tolist(),known_types=known,unknown_types=unknown,
        selected_type=selected_type,maximum_gain=str(gains[i]),gain_float=float(gains[i]),
        witness_unknown_index=i,witness_root_free_index=unknown[i],
        boundary=[str(x) for x in boundary],interior=[str(x) for x in interior],
        rational_stationarity_residual_zero=True,positive_definite_ldl_verified=True,
        ldl_pivots=[str(x) for x in diagonal.diagonal()],floating_stencil_comparison=stencil_error)

def main():
    p=argparse.ArgumentParser();p.add_argument('--side',type=int,default=3)
    p.add_argument('--depth',type=int,default=1);p.add_argument('--alpha',type=float,default=4.)
    p.add_argument('--suite',action='store_true');p.add_argument('--zero-mode',action='store_true')
    p.add_argument('--out',type=Path,required=True);a=p.parse_args()
    assert a.side>=3 and a.depth>=1 and a.alpha>0
    cases=[(3,1,4.),(4,1,4.),(3,2,4.),(3,3,4.)] if a.suite else [(a.side,a.depth,a.alpha)]
    result=dict(finite_runs=[],script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        reused_source_sha256=hashlib.sha256(SRC.read_bytes()).hexdigest(),
        dependency_sha256={Path(haar.nonlin.__file__).name:hashlib.sha256(Path(haar.nonlin.__file__).read_bytes()).hexdigest()},
        versions=dict(python=platform.python_version(),numpy=np.__version__,
                      scipy=importlib.metadata.version('scipy'),sympy=importlib.metadata.version('sympy')),
        scope='Finite Gaussian conditional-centre diagnostics; no interval enclosure, nonlinear estimate, kernel-checked spectral certificate or volume/depth-uniform bound is asserted.')
    for side,depth,alpha in cases:
        r=run(side,depth,alpha);result['finite_runs'].append(r)
        print(json.dumps({k:v for k,v in r.items() if k not in ['collar','witness']}),flush=True)
    if a.zero_mode or a.suite:
        result['zero_mode']=exact_zero_mode()
    a.out.write_text(json.dumps(result,indent=2,default=int)+'\n')

if __name__=='__main__':main()
