"""Exact shared-plane geometry and the cost of complete NS parent histories.

Each noncollinear Fourier input pair lies in a unique plane. For mean-zero
solenoidal fields this gives N(u)=sum_P N(P_P u), with the full Leray
pressure and EVERY output retained. These planar components share Fourier
coefficients. Their actual evolution includes forcing from the other
planes at shared-line modes; they are not independent NS solutions.

The classical planar structure and the dangers of triad truncation are
explained by H. K. Moffatt, JFM741 R3(2014), doi:10.1017/jfm.2013.637,
https://www.damtp.cam.ac.uk/user/hkm2/PDFs/Moffatt2014a.pdf . Waleffe's
helical-triad work supplies complementary signed-transfer analysis.

A full-rank3D unforced datum below has zero coordinate heat-parent
responses but positive viscous enstrophy growth. A smooth analytic
infinite-plane family also makes the sum of full plane-state energy
reserves infinite, despite finite original data. Both failures concern
specific coverage/accounting shortcuts, not arbitrary-data regularity.

The interaction-level repair integrates the complete double heat kernel
before estimating it. On the period2pi torus, the sum of all planar
first-response gradient costs is at most324 Q_half/nu^2, where
Q_half=sum_j 2^j sum_(k in shell j)|u0_hat(k)|^2. It does not duplicate
shared single-mode energy. The full3D first heat response has the analogous
whole-space bound192||u0||dotH^(1/2)^2/[(2pi)^3 nu^2] with unitary Fourier
normalization. These are analytic heat/Schur estimates, not new Lean
certificates or a payment for actual repeated nonlinear renewal.

Finite exact Fourier and algebra checks support those arguments. No
Galerkin trajectory, external forcing, future norm, or independently
reset parent reserve is used.
"""
import json
import math
from fractions import Fraction as Q
import sympy as s
import pressure_history_source as f
import pressure_memory_diffusion as pm
import closed_parent_forecast as c
import mean_heat_parent_payment as heat
import paired_stretching_history as e


def require(ok,label):
    if not ok:raise ArithmeticError(label)


def zero(expr,label):
    require(s.simplify(s.expand(expr))==0,(label,expr))


def dot(a,b):return sum(x*y for x,y in zip(a,b))


def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])


def plane(a,b):
    v=cross(a,b)
    if not any(v):return None
    divisor=math.gcd(*v);v=tuple(z//divisor for z in v)
    if next(z for z in v if z)<0:v=tuple(-z for z in v)
    return v


def project(u,n):return [{k:z for k,z in row.items() if dot(k,n)==0} for row in u]


def waves(data):
    u=[{}, {}, {}]
    for k,v,cosine in data:
        for i in range(3):u[i]=f.add(u[i],f.scale(v[i],c.harmonic(k,cosine)))
    f.equal(f.trace(f.jac(u)),{},'full actual input is divergence-free')
    for row in u:require(f.ORIGIN not in row,'original mean-zero Galilean frame')
    return u


def energy(u):return heat.rational(c.kinetic(u))


def work(u,N):return heat.rational(pm.mean(f.dot(u,N)))


def enstrophy(u):return energy(f.curl(u))


def stretch(u):return heat.rational(pm.mean(f.dot(f.curl(u),f.matvec(f.jac(u),f.curl(u)))))


def palinstrophy(u):
    w=f.curl(u)
    return sum((energy([f.diff(a,j) for a in w]) for j in range(3)),Q(0))


def full_planes(u):
    modes=set().union(*u)
    return sorted({n for p in modes for q in modes if (n:=plane(p,q)) is not None})


def decompose(u):
    f.equal(f.trace(f.jac(u)),{},'plane identity requires solenoidal input')
    require(all(f.ORIGIN not in row for row in u),'plane identity requires the mean-zero Galilean frame')
    N,P=c.nonlinear(u);sums=[{}, {}, {}];press={};g=Q(0);rows=[]
    for n in full_planes(u):
        v=project(u,n);Nv,pv=c.nonlinear(v)
        require(work(v,Nv)==0,'each COMPLETE planar Euler operator conserves energy')
        require(all(dot(k,n)==0 for k in set().union(*Nv)),'every planar nonlinear output is retained in its plane')
        sums=[f.add(a,b) for a,b in zip(sums,Nv)];press=f.add(press,pv)
        gp=stretch(v);g+=gp
        rows.append((n,gp,energy(v)))
    for i in range(3):f.equal(sums[i],N[i],'unique-pair plane decomposition of complete physical nonlinearity')
    f.equal(press,P,'same decomposition retains complete canonical pressure')
    require(g==stretch(u),'full stretching equals the signed sum over actual planar inputs')
    require(work(u,N)==0,'full nonlinear kinetic work vanishes')
    return N,P,rows


def blind_fixture(phase=1):
    return waves([((1,1,1),(1,-1,0),False),((2,3,4),(3,-2,0),False),
        ((3,4,5),(-5,0,3),False),((7,8,10),(Q(8,100),Q(-7,100),0),True),
        ((-6,-7,-9),(phase*Q(7,100),phase*Q(-6,100),0),True)])


def coordinate_blindness():
    rows=[];n=(1,-2,1);donor=plane((1,1,1),(7,8,10))
    for phase in [1,-1]:
        u=blind_fixture(phase);N,P,blocks=decompose(u)
        require(dot(cross((1,1,1),(2,3,4)),(7,8,10))==1,'frequency support is genuinely rank3')
        for axis in range(3):
            require(not any(k[axis]==0 for row in u for k in row),'all three original coordinate means vanish')
            perm=((axis+1)%3,(axis+2)%3,axis)
            rotated=[{tuple(k[j] for j in perm):z for k,z in u[i].items()} for i in perm]
            response,source,_=heat.generated_parent(rotated,Q(1),3)
            require(not response and not source,'all complete coordinate mean heat responses vanish for every time')
        nu=Q(1,2048);Uprime=[f.add(z,f.scale(nu,f.lap(a))) for z,a in zip(N,u)]
        actual_rate=2*heat.rational(pm.mean(f.dot(f.curl(u),f.curl(Uprime))))
        require(actual_rate==2*stretch(u)-2*nu*palinstrophy(u) and actual_rate>0,
            'ACTUAL positive-viscosity NS enstrophy derivative is positive')
        v=project(u,n);Nv,_=c.nonlinear(v)
        force=[f.add(x,f.scale(-1,y)) for x,y in zip(project(N,n),Nv)]
        require(set().union(*force)=={(1,1,1),(-1,-1,-1)},'other plane acts on the shared line only')
        Nd,_=c.nonlinear(project(u,donor))
        for i in range(3):f.equal(force[i],project(Nd,n)[i],'literal shared-plane forcing, not independent control')
        port=2*work(v,force)
        require(port==phase*Q(7,5000),'hidden phase reverses actual shared-mode energy transfer')
        complement=[f.add(a,f.scale(-1,b)) for a,b in zip(u,v)]
        require(2*work(complement,N)==-port,'actual complementary fluid pays the opposite transfer')
        unseen=[k for k in set().union(*N) if dot(k,n)!=0 and dot(k,donor)!=0]
        require(unseen,'mixed pairs generate modes outside both parent planes')
        rows.append(dict(phase=phase,energy=str(energy(u)),enstrophy=str(enstrophy(u)),
            full_stretch=str(stretch(u)),nu=str(nu),actual_enstrophy_rate=str(actual_rate),
            canonical_pressure_modes=len(P),complete_nonlinear_outputs=len(set().union(*N)),
            plane_operators=len(blocks),shared_plane_energy_work=str(port),
            outputs_outside_two_selected_planes=len(unseen),coordinate_response_price=0))
    return dict(cases=rows,first_actual_NS_time_interval='positive enstrophy growth by smooth local existence',
        no_actual_future_coordinate_mean_vanishing_claimed=True,
        refuted='fixed-coordinate heat-parent prices with zero remaining allowance cover all stretching',
        arbitrary_full_datum_allowance_refuted=False,regularity_refuted=False)


def donor_family(size):
    data=[((1,0,0),(0,1,0),False)]
    for j in range(1,size+1):
        a=j+2;eps=Q(1,2**j*(j+3))
        data+=[((a,1,j),(eps,-a*eps,0),True),((1-a,-1,-j),(eps,(1-a)*eps,0),True)]
    return waves(data)


def repeated_bank():
    j,a,z=s.symbols('j a eps',positive=True)
    Tp=-z*z*(2*a-1)/2;Ts=-z*z*(a-1)**2/2;Tt=z*z*a*a/2
    zero(Tp+Ts+Tt,'general triad exact total kinetic conservation')
    weighted=Tp+(a*a+1+j*j)*Ts+((a-1)**2+1+j*j)*Tt
    zero(weighted/2-z*z*(2*a-1)*j*j/4,'general positive signed stretching of each donor triad')
    zero(2*(j+3)**2-(2+(j+2)**2+(j+1)**2)-(6*j+11),'uniform original donor energy bound')
    zero(s.Rational(1)+2*s.Rational(4,9)+4*s.Rational(1,3)-s.Rational(29,9),'finite original critical moment of analytic infinite family')
    zero(324*2*s.Rational(29,9)-2088,'one finite interaction bank replaces the divergent plane banks')
    rows=[]
    for size in [1,2,4]:
        u=donor_family(size);ep=Q(1,2);total=energy(u);duplicated=Q(0);g=Q(0)
        for k in range(1,size+1):
            n=(0,-k,1);v=project(u,n);duplicated+=energy(v)
            eps=Q(1,2**k*(k+3));expected=eps*eps*(2*k+3)*k*k/4
            require(stretch(v)==expected and expected>0,'each listed plane is actually stretch-active')
            g+=expected
        require(total<=Q(5,6),'one original finite energy bank')
        require(duplicated==total+(size-1)*ep,'each independent plane bank repeats the SAME shared mode')
        require(stretch(u)==g,'all initial signed stretching is covered without a triad trajectory truncation')
        rows.append(dict(planes=size,original_energy=str(total),summed_plane_energy=str(duplicated),
            duplicated_shared_energy=str((size-1)*ep),full_stretch=str(g)))
    return dict(finite_sections=rows,original_energy_bound='E0<=5/6',shared_mode_energy='1/2',
        exact_duplicate='sum_(j=1)^N E(P_j u)=E(u)+(N-1)/2',
        infinite_datum='eps_j=2^-j/(j+3), s_j=(j+2,1,j), t_j=(1,0,0)-s_j',
        analyticity='strip width log(2)/4; Fourier analytic sum<=2^(1/4)+2^(7/4)/(sqrt(2)-1)',
        original_critical_moment_bound='sum_k(1+|k|)|u0_hat(k)|^2<=29/9',
        repaired_first_cohort_bank='2088/nu^2, finite for the SAME infinite analytic datum',
        independent_full_plane_bank='infinite already at the initial analytic datum',
        full_datum_payment_refuted=False)


def full_heat_response(u,nu):
    a=heat.coefficients(u);raw={}
    for p,v in a.items():
        for q,w in a.items():
            k=tuple(x+y for x,y in zip(p,q));k2=dot(k,k)
            if not k2:continue
            rate=nu*(dot(p,p)+dot(q,q))
            vector=raw.setdefault(k,[{}, {}, {}])
            contraction=sum((k[i]*v[i] for i in range(3)),f.ZERO)
            for i in range(3):vector[i]=e.add(vector[i],{(rate,0):-f.II*contraction*w[i]})
    source={};response={}
    for k,v in raw.items():
        k2=dot(k,k);div=e.add(*(heat.pscale(k[i],v[i]) for i in range(3)))
        v=tuple(e.add(v[i],heat.pscale(Q(-k[i],k2),div)) for i in range(3))
        if not any(v):continue
        source[k]=v;response[k]=tuple(e.heat_convolution(poly,nu*k2) for poly in v)
        heat.equal(e.add(*(heat.pscale(k[i],v[i]) for i in range(3))),{},'full3D pressure projection')
        for R,S in zip(response[k],v):
            heat.equal(e.add(e.derivative(R),heat.pscale(nu*k2,R)),S,'complete full3D heat-response equation')
            require(sum((z for (_,j),z in R.items() if j==0),f.ZERO)==f.ZERO,'one zero original response')
    for age in [Q(1,2),Q(3,5)]:
        h=[{k:z*age**dot(k,k) for k,z in row.items()} for row in u]
        N,P=c.nonlinear(h)
        f.equal(P,f.tensor_pressure(f.tensor(h,h)),'full canonical pressure in heat response')
        for i in range(3):
            out={k:sum((z*age**int(rate/nu) for (rate,j),z in vec[i].items()),f.ZERO)
                for k,vec in source.items()}
            f.equal(f.clean(out),N[i],'all physical nonlinear outputs agree at independent heat ages')
    return response


def complete_response_fixture():
    line=waves([((1,2,3),(2,-1,0),False),((2,4,6),(3,0,-1),True),((3,6,9),(1,1,-1),False)])
    NL,PL,planes=decompose(line)
    require(not any(NL) and not PL and not planes,'all collinear solenoidal input pairs have zero nonlinear contribution')
    u=blind_fixture();nu=Q(2,7);full=full_heat_response(u,nu);summed={}
    for n in full_planes(u):
        for k,v in full_heat_response(project(u,n),nu).items():
            old=summed.setdefault(k,[{}, {}, {}])
            for i in range(3):old[i]=e.add(old[i],v[i])
    for k in set(full)|set(summed):
        for i in range(3):heat.equal(full.get(k,({}, {}, {}))[i],summed.get(k,({}, {}, {}))[i],
            'shared-choice reconstruction of all plane responses on the same original heat clock')
    scaled=[{tuple(2*j for j in k):2*z for k,z in row.items()} for row in u]
    doubled=full_heat_response(scaled,nu)
    for k,v in full.items():
        for i,poly in enumerate(v):
            heat.equal(doubled[tuple(2*j for j in k)][i],
                {(4*rate,j):2*4**j*z for (rate,j),z in poly.items()},'full response respects physical NS doubling')
    cyclic=waves([((0,1,0),(1,0,0),False),((0,0,1),(0,1,0),False),((1,0,0),(0,0,1),False)])
    cyc=full_heat_response(cyclic,nu);N,_=c.nonlinear(cyclic)
    for k,v in cyc.items():
        for i,poly in enumerate(v):heat.equal(poly,e.clean({(2*nu,1):N[i].get(k,f.ZERO)}),
            'every component of the complete cyclic first response retains resonance')
    return dict(collinear_contribution_killed=True,full_outputs=len(full),all_planar_responses_reconstruct=True,
        all_new_outputs_retained=True,NS_doubling=True,cyclic_resonance=True,
        actual_full_fluid_identified_with_heat_response=False)


def critical_heat_price():
    require(heat.kernel_and_schur()['schur_norm_bound']==3,'uniform summable dyadic kernel')
    j,l=s.symbols('j l',integer=True,nonnegative=True)
    n=s.symbols('n',positive=True)
    zero(27*n**3-(2*n+1)**3-(n-1)*(19*n*n+7*n+1),'all3D horizontal-free shell count')
    zero(s.Rational(27)*4*2**(s.Rational(3,2)*(j+l)-2*j-(j+l)/2)-108*2**(l-j),
         '3D critical dyadic weighting for j>=l')
    zero(8*4*2**(s.Rational(3,2)*(j+l)-2*j-(j+l)/2)-32*2**(l-j),
         'whole-space3D volume and critical weighting for j>=l')
    alpha=(2*s.pi)**(-s.Rational(3,2))
    zero(alpha*alpha*32*3*2-192/(2*s.pi)**3,
         'unitary forward-product and inverse-gradient Fourier factors both retained')
    return dict(shared_pair_kernel='1/[nu^2(|p|^2+|q|^2)]',
        unique_noncollinear_pair_owner=True,
        torus='sum_planes int A1(first_heat_response_plane)<=324 Q_half/nu^2',
        dyadic_original_resource='Q_half=sum_(j>=0)2^j sum_(k in shell j)|u0_hat(k)|^2',
        torus_Sobolev_bound='<=648 sum_k(1+|k|)|u0_hat(k)|^2/nu^2',
        whole_space='int ||grad first_heat_response||infty<=192||u0||dotH^(1/2)^2/[(2pi)^3 nu^2]',
        whole_space_Fourier='unitary; no sum of measure-zero Fourier plane projections',
        actual_generated_remainder='rprime-nu Delta r=-P div(h tensor b+b tensor h+b tensor b), h=heat(u0), b=u-h',
        same_path_deformation='Kprime=Fq^-1 grad(u-q) Fq K; keep conjugation',
        arbitrary_actual_renewal_paid=False,new_Lean_certificate=False)


def main():
    print(json.dumps(dict(coordinate_blindness=coordinate_blindness(),
        shared_initial_bank=repeated_bank(),complete_response=complete_response_fixture(),
        interaction_price=critical_heat_price(),
        scope='complete actual NS initial tangents and exact operator decomposition; analytic first-response price; arbitrary nonlinear history OPEN'),
        indent=2,sort_keys=True))

if __name__=='__main__':main()
