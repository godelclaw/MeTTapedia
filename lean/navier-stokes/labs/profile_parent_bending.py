"""Complete cyclic-parent acceleration, including all pressure outputs.

Exact fixtures check the identities and actual viscous time jets. The
uniform shared-profile inequality uses a published analytic interpolation
theorem. Neither it nor the local PDE transfer is newly Lean-certified.
"""
import hashlib
import json
from pathlib import Path
import sympy as s
import passive_projection_return as p

f=p.f
Q=p.Q


def need(ok,message):
    if not ok:
        raise ArithmeticError(message)


def scalar(terms):
    # Each tuple is (positive frequency, cosine coefficient, sine coefficient).
    out={}
    for k,a,b in terms:
        out[(k,0,0)]=Q(a,-b)/2
        out[(-k,0,0)]=Q(a,b)/2
    return f.clean(out)


def embed(row,axis):
    return {tuple(k[0] if j==axis else 0 for j in range(3)):a for k,a in row.items()}


def parents(profiles):
    return [embed(row,(i+1)%3) for i,row in enumerate(profiles)]


def dn(u,v):
    return p.scale(-Q(1),p.project(p.vsum(p.adv(u,v),p.adv(v,u))))


def axis_part(v):
    return [{k:a for k,a in row.items() if sum(q!=0 for q in k)<=1} for row in v]


def moments(row):
    square=f.mul(row,row)
    m=p.meanprod(row,row)
    d=p.meanprod(f.diff(row,0),f.diff(row,0))
    k=p.meanprod(f.lap(row),f.lap(row))
    v=p.meanprod(square,square)-m*m
    need(all(not a.y for a in (m,d,k,v)),'all scalar moments are real')
    return m,d,k,v


def fixture(profiles,label,shared=False):
    u=parents(profiles)
    p.physical(u)
    need(not f.tensor_pressure(f.tensor(u,u)),'the complete initial canonical pressure is zero')
    v=p.source(u)
    c=dn(u,v)
    M=[moments(row) for row in profiles]
    A=[];B=[];L=[]
    for i in range(3):
        j=(i+1)%3;h=(i+2)%3
        centered=f.add(f.mul(u[j],u[j]),{(0,0,0):-M[j][0]})
        A.append(f.mul(centered,f.lap(u[i])))
        B.append(f.scale(2,f.mul(u[h],f.mul(f.diff(u[i],j),f.diff(u[j],h)))))
        L.append(f.scale(M[j][0],f.lap(u[i])))
    p.equal(c,p.vsum(L,A,p.project(B)),'all second-return outputs retain the full Leray pressure')
    p.equal(axis_part(c),L,'the entire coordinate-axis return is identified')
    cb=p.vsum(A,p.project(B))
    need(not p.div(A),'the planar acceleration A is solenoidal')
    need(p.inner(A,p.project(B))==f.ZERO,'planar and fully three-dimensional pressure outputs are orthogonal')
    p.equal(p.vsum(c,p.scale(-Q(1),axis_part(c))),cb,'the off-axis acceleration is complete')
    E=p.inner(u,u);V=p.inner(v,v);K=p.inner(cb,cb)
    need(V==sum((M[(i+1)%3][0]*M[i][1] for i in range(3)),f.ZERO),
         'the first-source norm retains every parent')
    aa=sum((M[(i+1)%3][3]*M[i][2] for i in range(3)),f.ZERO)
    bb=p.inner(B,B)
    need(K==aa+p.inner(p.project(B),p.project(B)),
         'the complete bending norm contains a variance-times-curvature term')
    need(p.inner(cb,u)==f.ZERO and p.inner(cb,v)==f.ZERO,
         'the selected acceleration is orthogonal to both original motion and first tangent')
    for nu in (Q(1),Q(2)/7):
        ut=p.vsum(p.scale(nu,p.lap(u)),v)
        utt=p.vsum(p.scale(nu,p.lap(ut)),dn(u,ut))
        need(p.inner(cb,ut)==f.ZERO,'the actual first viscous time jet has zero observation')
        need(p.inner(cb,utt)==K,'viscosity cannot cancel the selected full second-jet observation')
    need(K.x<=aa.x+bb.x,'Leray L2 contraction bounds the complete pressure output')
    if shared:
        m,d,k,var=M[0]
        need(E==3*m and V==3*m*d and aa==3*var*k,
             'the shared-profile reduction retains all three coupled parents')
        need(var.x*k.x>=m.x*d.x*d.x/512,
             'the exact fixtures satisfy the analytic nonsharp interpolation consequence')
        need(E.x*K.x>=V.x*V.x/512,'the shared-profile bending law holds on the exact fixture')
    return {'label':label,'energy':str(E.x),'first_source_norm_squared':str(V.x),
            'bending_norm_squared':str(K.x),'bending_ratio':str((E*K/(V*V)).x),
            'ratio_upper_bound':str((E*(aa+bb)/(V*V)).x),
            'original_modes':len(set().union(*u)),
            'first_source_modes':len(set().union(*v)),
            'complete_acceleration_modes':len(set().union(*c))}


def fejer(M):
    # No irrational normalization is needed: the limit is (pi/4) sign(sin z).
    return scalar([(k,0,Q(M+1-k).x/(Q(M+1)*k).x) for k in range(1,M+1,2)])


def different_scale_bound(M):
    n=M*M
    mg,dg,kg,vg=moments(fejer(M))
    E=1+mg
    V=mg*n*n/2+dg/2+Q(1)/4
    planar=vg*n**4/2+kg/8+Q(1)/16
    three_d=n*n*(dg+mg)+dg
    upper=E*(planar+three_d)/(V*V)
    return {'M':M,'n':n,'g_energy':str(mg.x),'g_square_variance':str(vg.x),
            'ratio_upper_bound':str(upper.x),'ratio_upper_decimal':float(upper.x)}


def main():
    cosine=scalar([(1,1,0)])
    cancel=scalar([(1,1,0),(3,-Q(1).x/2,0)])
    phase=scalar([(1,1,0),(2,0,Q(1).x/3),(3,Q(1).x/5,0)])
    rows=[fixture([h,h,h],label,True) for label,h in
          [('one harmonic',cosine),('selected-shell cancellation',cancel),('shared multiscale phase',phase)]]
    for M in (3,7,15):
        row=fixture([scalar([(M*M,1,0)]),fejer(M),cosine],
                    'different profiles, M='+str(M))
        need(row['ratio_upper_bound']==different_scale_bound(M)['ratio_upper_bound'],
             'the asymptotic scalar bound agrees with the complete projected operator fixture')
        rows.append(row)
    bounds=[different_scale_bound(M) for M in (3,7,15,31,63,127)]
    need(s.Rational(bounds[-1]['ratio_upper_bound'])<s.Rational(1,10),
         'the finite adversarial screen has a small exact all-output bending bound')
    v,k,e=s.symbols('v k e',positive=True)
    critical=s.sqrt(v/(2*k))
    need(s.simplify((v/(2*e*e)+e*e*k).subs(e,s.sqrt(critical))-s.sqrt(2*v*k))==0,
         'the periodic interpolation optimization retains its factor two')
    result={'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'dependencies_sha256':{Path(m.__file__).name:hashlib.sha256(Path(m.__file__).read_bytes()).hexdigest()
                                   for m in (p,f)},
            'fixtures':rows,'different_profile_bounds':bounds,
            'shared_profile_analytic_constant':'1/512, from periodic double-well interpolation with k=1/16',
            'scope':'exact operators and actual local NS jets; uniform functional and asymptotic arguments analytic',
            'limitation':'state-space bending is not energy spent or a bound on dangerous stretching',
            'arbitrary_data_regularity':'OPEN'}
    print(json.dumps(result,indent=2,sort_keys=True),flush=True)


if __name__=='__main__':
    main()
