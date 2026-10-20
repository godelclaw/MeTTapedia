#!/usr/bin/env python3
"""Verified Gaussian normalization diagnostic for the averaged SU(2) block.

Every phase is exp(i*pi*r) for an exact rational r. Determinants, Schur solves
and logarithms use verified Arb/Acb enclosures. There are no sampled moments,
rounded matrix inputs or discarded small entries. This certifies a Gaussian
coefficient, not a nonlinear Haar-integral asymptotic theorem.

The retained torus has side three. Its direction-zero link is exp(i*pi/6),
with the other three directions equal to one; all plaquettes are the identity.
The neutral Lie color cancels between this background and the identity.
For the two charged real colors, one complex determinant carries their full
real Gaussian half-log-determinant. SU2WilsonAveragedAlias proves the actual
soft-kernel Haar limit and the complete finite Fourier/Schur dictionary,
including the explicit aliases, phases and all conditional factors. The
soft coarse-density ratio tends to exp(-D) at fixed volume and depth.
The interval inequalities here remain program checked, outside Lean.

Fixing the fifteen coordinate-tree links removes within-cell gauge redundancy;
all forty-nine free group directions per cell remain. No small physical
eigenvalues are deleted. Every earlier determinant factor is retained in the
recursive Schur complement. The hard-constraint mode takes the coefficient
of alpha^4 in det(M+alpha Q*Q), retaining the linear coarea Jacobian.
This hard Gaussian calculation is separate from the proved soft-kernel
Haar limit; no nonlinear hard-constraint coarea theorem is asserted.

Requires python-flint. Example:
  python3 averaged_gaussian_diagnostic.py --mode all --output averaged_gaussian_results.json

The output is a program-checked interval certificate, not a Lean theorem.

"""
from fractions import Fraction as F
from pathlib import Path
import argparse,itertools,json,hashlib,time,platform
import flint
from flint import arb,acb,acb_mat,fmpq,ctx
bits=list(itertools.product([0,1],repeat=4));index={e:i for i,e in enumerate(bits)}
tree=[]
for eps in bits[1:]:
    mu=max(i for i in range(4) if eps[i]);origin=list(eps);origin[mu]-=1
    tree.append(4*index[tuple(origin)]+mu)
free=[i for i in range(64) if i not in tree];fi={e:i for i,e in enumerate(free)}
assert len(set(tree))==15 and len(free)==49


def exact(x):
    x=F(x);return fmpq(x.numerator,x.denominator)


def phase(r):return acb(exact(r)).exp_pi_i()


def adj(a):return a.transpose().conjugate()


def eye(n):
    a=acb_mat(n,n)
    for i in range(n):a[i,i]=1
    return a


def cell_operators(p,angle):
    z=[phase(2*x) for x in angle]
    def shifted(e,mu):
        nxt=list(e);nxt[mu]=1-nxt[mu]
        return tuple(nxt),phase(p[mu]) if e[mu] else acb(1)
    curl=acb_mat(96,49);row=0
    for mu in range(4):
        for nu in range(mu+1,4):
            for e in bits:
                em,pm=shifted(e,mu);en,pn=shifted(e,nu)
                for edge,value in [(4*index[e]+mu,acb(1)),(4*index[em]+nu,z[mu]*pm),
                                   (4*index[en]+mu,-z[nu]*pn),(4*index[e]+nu,acb(-1))]:
                    if edge in fi:curl[row,fi[edge]]=curl[row,fi[edge]]+value
                row+=1
    q=acb_mat(4,49)
    for e in bits:
        w=acb(1)/16
        for nu in range(4):
            if e[nu]:w*=z[nu]
        # All connector derivatives have support in the 15 fixed tree links.
        prefix=[0]*4
        for nu in range(4):
            if e[nu]:
                assert 4*index[tuple(prefix)]+nu in tree
                prefix[nu]+=1
        for mu in range(4):
            nxt,pm=shifted(e,mu)
            for edge,value in [(4*index[e]+mu,w),(4*index[nxt]+mu,w*z[mu]*pm)]:
                if edge in fi:q[mu,fi[edge]]=q[mu,fi[edge]]+value
    return adj(curl)*curl,q


def effective(depth,p,angle,alpha,diag):
    m,q=cell_operators(p,[x/2 for x in angle]);previous=[arb(0) for _ in range(depth-1)]
    if depth>1:
        ks=[]
        for eps in bits:
            k,ld=effective(depth-1,tuple(x/2+e for x,e in zip(p,eps)),tuple(x/2 for x in angle),alpha,diag)
            ks.append(k)
            for j,x in enumerate(ld):previous[j]+=x
        # Restriction of F diag(K_alias) F* to the 49 unfixed cell links.
        m=acb_mat(49,49)
        for i,ei in enumerate(free):
            e,mu=bits[ei//4],ei%4
            for j,ej in enumerate(free):
                ee,nu=bits[ej//4],ej%4
                delta=[x-y for x,y in zip(e,ee)]
                ph=phase(sum(x*y for x,y in zip(p,delta))/2)/16
                v=acb(0)
                for eps,k in zip(bits,ks):
                    sign=-1 if sum(x*y for x,y in zip(eps,delta))%2 else 1
                    v+=sign*k[mu,nu]
                m[i,j]=ph*v
    h=m+alpha*(adj(q)*q)
    det=h.det()
    assert det.real>0 and det.imag.contains(0),str(det)
    ld=det.real.log()
    solved=h.solve(adj(q),algorithm='precond')
    coarse=alpha*eye(4)-alpha**2*(q*solved)
    diag['conditional_matrices']+=1
    return coarse,previous+[ld]


def total(depth,side,theta,alpha):
    values=[arb(0) for _ in range(depth)];diag=dict(conditional_matrices=0)
    for kk in itertools.product(range(side),repeat=4):
        _,ld=effective(depth,tuple(F(2*k,side) for k in kk),tuple(t/side for t in theta),alpha,diag)
        for j,x in enumerate(ld):values[j]+=x
    return values,diag


def coefficient_sum(theta):
    total=arb(0)
    for kk in itertools.product(range(3),repeat=4):
        p=tuple(F(2*k,3) for k in kk);angle=[x/6 for x in theta]
        m,q=cell_operators(p,angle);n=adj(q)*q
        ds=[(m+j*n).det() for j in range(5)]
        coeff=(ds[4]-4*ds[3]+6*ds[2]-4*ds[1]+ds[0])/24
        assert coeff.real>0 and coeff.imag.contains(0),str(coeff)
        total+=coeff.real.log()
    return total


def write_output(path,rows,start):
    path.write_text(json.dumps(dict(scope=__doc__,schema_version=1,
        versions=dict(python=platform.python_version(),python_flint=flint.__version__),
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        rows=rows,elapsed_seconds=time.monotonic()-start),indent=2)+'\n')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mode',choices=['soft','hard','all'],default='all')
    parser.add_argument('--output',type=Path,default=Path(__file__).with_name('averaged_gaussian_results.json'))
    args=parser.parse_args();rows=[];start=time.monotonic()
    if args.mode in ['soft','all']:
        for precision,alpha,bracket in [(192,F(64,3),[F(-11,250),F(-1,25)]),
                                       (256,F(64,3),[F(-11,250),F(-1,25)]),
                                       (192,F(4),[F(2,25),F(9,100)])]:
            ctx.prec=precision;t=time.monotonic();depth=2;side=3
            reference,rd=total(depth,side,[F(0)]*4,exact(alpha))
            value,vd=total(depth,side,[F(1,2),F(0),F(0),F(0)],exact(alpha))
            delta=[v-r for v,r in zip(value,reference)];result=sum(delta,arb(0))
            assert arb(exact(bracket[0]))<result<arb(exact(bracket[1])),str(result)
            row=dict(mode='soft',precision_bits=precision,side=side,depth=depth,alpha=str(alpha),
                toron_angles_in_pi=['1/2','0','0','0'],charged_logdet_difference=result.str(70),
                per_level_differences=[x.str(70) for x in delta],
                gaussian_density_ratio=(-result).exp().str(70),
                certified_rational_bracket=list(map(str,bracket)),reference_diagnostics=rd,
                toron_diagnostics=vd,elapsed_seconds=time.monotonic()-t)
            rows.append(row);print(json.dumps(row),flush=True);write_output(args.output,rows,start)
    if args.mode in ['hard','all']:
        for precision in [160,224]:
            ctx.prec=precision;t=time.monotonic()
            reference=coefficient_sum([F(0)]*4)
            value=coefficient_sum([F(1,2),F(0),F(0),F(0)])
            result=value-reference
            assert -arb(4)/5<result< -arb(3)/5,str(result)
            row=dict(mode='hard',precision_bits=precision,side=3,depth=1,
                toron_angles_in_pi=['1/2','0','0','0'],
                hard_charged_logdet_difference=result.str(70),
                gaussian_coarea_density_ratio=(-result).exp().str(70),
                certified_rational_bracket=['-4/5','-3/5'],elapsed_seconds=time.monotonic()-t)
            rows.append(row);print(json.dumps(row),flush=True);write_output(args.output,rows,start)


if __name__=='__main__':main()
