"""Reached pressure-remainder self-work on actual local NS histories.

The full PDE interval, uniform Taylor and scaling arguments are analytic.
No zero-initial-data fluid or closed Fourier evolution is substituted.
"""
import hashlib
import json
from pathlib import Path
import pressure_history_source as f

Q=f.QQ_I


def need(ok,label):
    if not ok: raise ArithmeticError(label)


def vsum(*vs):
    return [f.add(*(v[j] for v in vs)) for j in range(3)]


def scale(a,v):
    return [f.scale(a,p) for p in v]


def div(v):
    return f.add(*(f.diff(v[j],j) for j in range(3)))


def project(v):
    return vsum(v,f.grad(f.green(div(v))))


def adv(v,w):
    return [f.adv(v,p) for p in w]


def source(v):
    return scale(Q(-1),project(adv(v,v)))


def lap(v):
    return [f.lap(p) for p in v]


def sine(k,v):
    return [{k:Q(0,-a)/2,tuple(-q for q in k):Q(0,a)/2} if a else {} for a in v]


def meanprod(a,b):
    return sum((v*b.get(tuple(-j for j in k),f.ZERO) for k,v in a.items()),f.ZERO)


def inner(v,w):
    return sum((meanprod(a,b) for a,b in zip(v,w)),f.ZERO)


def physical(v):
    need(not div(v),'every complete vector field is solenoidal')
    for p in v:
        for k,a in p.items():
            need(p.get(tuple(-j for j in k),f.ZERO)==Q(a.x,-a.y),'every Fourier coefficient has its real conjugate')


def equal(v,w,label):
    for a,b in zip(v,w): f.equal(a,b,label)


def quartic_diffusion(v):
    speed=f.dot(v,v)
    value=f.ZERO
    for j in range(3):
        dj=[f.diff(p,j) for p in v]
        value+=4*meanprod(speed,f.dot(dj,dj))+8*meanprod(f.dot(v,dj),f.dot(v,dj))
    return value


def full_split_fixture(u,U):
    # H is an operator fixture here, not a claimed reached passive field.
    # The separate actual jets below always start H(0)=u0.
    H=vsum(U,sine((1,0,0),(1,0,0)))
    a=project(H);b=vsum(H,scale(Q(-1),a));Z=vsum(u,scale(Q(-1),a))
    physical(a);physical(Z)
    equal(project(b),[{},{},{}],'the instantaneous passive gradient part is removed exactly')
    B=f.jac(u)
    transpose_b=[f.add(*(f.mul(B[j][i],b[j]) for j in range(3))) for i in range(3)]
    R=scale(Q(-1),project(vsum(adv(a,Z),transpose_b)))
    speed=f.dot(Z,Z);weighted=[f.mul(speed,p) for p in Z]
    pZ=f.tensor_pressure(f.tensor(Z,Z));GZ=-4*inner(weighted,f.grad(pZ))
    for nu in (Q(1),Q(2)/7):
        ut=vsum(source(u),scale(nu,lap(u)))
        Ht=vsum(scale(Q(-1),adv(u,H)),scale(nu,lap(H)))
        Zt=vsum(ut,scale(Q(-1),project(Ht)))
        equal(Zt,vsum(scale(nu,lap(Z)),source(Z),R),
              'the complete passive projection balance retains self-NS and parent source')
        need(4*inner(weighted,Zt)+nu*quartic_diffusion(Z)==GZ+4*inner(weighted,R),
             'complete quartic work retains every parent, self-pressure and diffusion term')
    return 'coefficientwise full operator and quartic balances; H is not asserted reached'


def main():
    U=vsum(sine((0,1,0),(1,0,0)),sine((0,0,1),(0,1,0)),sine((1,0,0),(0,0,1)))
    u=scale(Q(-1),vsum(U,scale(Q(1)/4,source(U))))
    physical(u)
    split_check=full_split_fixture(u,U)
    p=f.tensor_pressure(f.tensor(u,u));g=f.grad(p);B=f.jac(u)
    raw=[f.add(*(f.mul(B[j][i],g[j]) for j in range(3))) for i in range(3)]
    K=project(raw)
    physical(K)
    equal(K,scale(Q(-1),project(adv(u,g))),'transported gradient and transpose-gradient return agree')

    # Full u/H jets, including every generated mode and the actual pressure.
    jet_rows=[]
    for nu in (Q(1),Q(2)/7):
        ut=vsum(source(u),scale(nu,lap(u)))
        Ht=vsum(scale(Q(-1),adv(u,u)),scale(nu,lap(u)))
        utt=vsum(scale(Q(-1),project(vsum(adv(ut,u),adv(u,ut)))),scale(nu,lap(ut)))
        Htt=vsum(scale(Q(-1),vsum(adv(ut,u),adv(u,Ht))),scale(nu,lap(Ht)))
        equal(vsum(ut,scale(Q(-1),project(Ht))),[{},{},{}],'generated solenoidal remainder has zero first derivative')
        equal(vsum(utt,scale(Q(-1),project(Htt))),scale(Q(-1),K),
              'the complete actual second derivative is -K at every tested viscosity')
        equal(vsum(Ht,scale(Q(-1),ut)),g,'the first passive discrepancy is the full pressure gradient')
        jet_rows.append({'viscosity':str(nu.x),'Z_first':'0','Z_second':'-K'})

    pk=f.tensor_pressure(f.tensor(K,K));gk=f.grad(pk);Ak=adv(K,K)
    f.equal(div(Ak),f.add(*(f.diff(f.diff(f.mul(K[i],K[j]),i),j)
                           for i in range(3) for j in range(3))),
            'the full tensor pressure and convection pressure sources agree')
    speed=f.dot(K,K)
    weighted=[f.mul(speed,v) for v in K]
    G=-4*inner(weighted,gk)
    Nk=scale(Q(-1),project(Ak))
    need(not div(Nk),'the entire pure remainder NS source is retained')
    need(inner(weighted,Ak)==f.ZERO,'self-convection has zero integrated quartic work')
    need(G==4*inner(weighted,Nk),'direct pressure and complete projected Euler work agree')
    need(G==4*meanprod(pk,div(weighted)),'pressure work agrees with independent spatial integration by parts')
    need(not G.y,'pressure work is real')
    expected=-Q(492713783765317461675163028796489967)/2491121928791853187055786377661644800000
    need(G==expected,'the reached seed has its exact adverse-phase coefficient')
    need(G.x<0,'Z=-K t^2/2 has strictly positive self-pressure work')

    K4=meanprod(speed,speed)
    D4=quartic_diffusion(K)
    need(not K4.y and K4.x>0,'the generated fourth moment is nontrivial and positive')
    need(not D4.y and D4.x>0,'all quartic diffusion terms are retained and positive')
    need(inner(K,K)==Q(141040771)/2422210560,'the generated field has the screened exact energy')

    dep=Path(f.__file__)
    print(json.dumps({
        'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'dependency_sha256':{dep.name:hashlib.sha256(dep.read_bytes()).hexdigest()},
        'initial_velocity':'-(U+N(U)/4), U=(sin y,sin z,sin x)',
        'physical_remainder':'Z=u-P H, DH=0, H(0)=u0; Z(0)=Z_t(0)=0',
        'K':'P[(grad u0)^T grad p0]',
        'actual_jet':'Z(t)=-t^2 K/2+O(t^3)',
        'G_K':str(G.x),
        'G_Z_t10':str(-G.x/32),
        'Z_L4_t8':str(K4.x/16),
        'D4_Z_t8':str(D4.x/16),
        'K_energy':str(inner(K,K).x),
        'generated_modes':len(set().union(*K)),
        'generated_pressure_modes':len(pk),
        'full_actual_jets':jet_rows,
        'full_split_fixture':split_check,
        'scope':'exact algebra plus analytic actual local unforced periodic NS transfer',
        'limitation':'one reached finite burst; full parent source R can cancel this self-work; no original-data allowance refuted',
        'global_status':'unconditional real unforced R3/T3 regularity remains OPEN'
    },indent=2,sort_keys=True),flush=True)


if __name__ == "__main__":
    main()
