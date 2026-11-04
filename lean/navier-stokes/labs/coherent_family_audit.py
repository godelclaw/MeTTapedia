"""Exact checks for coherent-family counts and a critical-growth replay.

The basic phase-locking obstruction is already in phase_locked_renewal.py.
This independent compact fixture also tests critical H1/2 growth.
Symmetry preservation, local existence and uniform short-time signs are
analytic arguments. Lattice and scalar BV tests are separately classified;
none constructs a singularity or an arbitrary-data history payment.
"""
import json
import sympy as s
import mixed_parent_action as f


def cross(v,w):
    return s.Matrix(v).cross(s.Matrix(w))


def coefficient(u,k):
    return s.Matrix([v.get(k,0) for v in u])


def helicity_basis(k,sign):
    f.need(k[2]==0 and any(k),'the observed mode lies in the preserved plane')
    radius=s.sqrt(sum(j*j for j in k))
    e2=s.Matrix([k[1]/radius,-k[0]/radius,0])
    h=s.Matrix([0,0,1])+s.I*sign*e2
    for z in s.I*cross(k,h)-sign*radius*h:f.zero(z,'the fixed helical gauge has the stated curl eigenvalue')
    return h


def helical(v,k,sign):
    return s.simplify(s.conjugate(helicity_basis(k,sign)).dot(v)/2)


def lap(u):
    return [{k:-sum(j*j for j in k)*a for k,a in v.items()} for v in u]


def symmetry(u,n):
    R=(-1,-1,1);out=[]
    for v in u:
        part={}
        for k,a in v.items():
            f.need(all(j%n==0 for j in k),'all generated modes retain the original covering lattice')
            ell=(-k[0],-k[1],k[2])
            part[ell]=s.Integer(-1)**(k[2]//n)*a
        out.append(part)
    f.exact(out,[f.scale(R[j],u[j]) for j in range(3)],'proper rotation plus half translation is an actual NS symmetry')


def actual_jet(n):
    M,nu=s.symbols('M nu',positive=True)
    p,q,r=(0,n,0),(n,0,0),(n,n,0)
    u=f.vscale(M,f.vadd(f.harmonic(p,(1,0,0),True),
             f.harmonic((0,0,n),(0,1,0)),
             f.harmonic(q,(0,0,1)),f.harmonic(r,(0,0,-1))))
    f.physical(u);symmetry(u,n)
    N,pressure=f.source(u)
    expected=f.scale(-s.Rational(2,3)*M*M,
                     f.times(f.harmonic((0,0,n),(1,0,0),True)[0],
                             f.harmonic(r,(0,0,1),True)[2]))
    f.need(not f.add(pressure,f.scale(-1,expected)),'the complete canonical pressure equals -(2/3)M²sin(nz)sin(n(x+y))')
    ut=f.vadd(f.vscale(nu,lap(u)),N)
    Nsum,_=f.source(f.vadd(u,ut));Nt,_=f.source(ut)
    derivative=f.vadd(Nsum,f.vscale(-1,N),f.vscale(-1,Nt))
    utt=f.vadd(f.vscale(nu,lap(ut)),derivative)
    symmetry(N,n);symmetry(ut,n);symmetry(utt,n)
    for v in [u,ut,utt]:f.physical(v)
    for k,expected_sign in [(p,-1),(q,1),(r,-1)]:
        for sign in [-1,1]:
            a=helical(coefficient(u,k),k,sign)
            at=helical(coefficient(ut,k),k,sign)
            att=helical(coefficient(utt,k),k,sign)
            expected_a=(-sign if k==p else expected_sign)*M/4
            f.zero(a-expected_a,'all observed helical channels start nonzero and comparable')
            f.zero(s.im(at/a),'the full physical modal phase drift vanishes')
            f.zero(s.im(att/a-(at/a)**2),'the complete generated-parent phase curvature vanishes')
    energy_rate=2*sum(f.times(a,b).get((0,0,0),0) for a,b in zip(u,ut))
    w,wt=f.curl(u),f.curl(ut)
    Zrate=s.simplify(2*sum(f.times(a,b).get((0,0,0),0) for a,b in zip(w,wt)))
    Mrate=s.simplify(2*sum(s.sqrt(sum(j*j for j in k))*s.re(s.conjugate(a)*v.get(k,0))
                               for a0,v in zip(u,ut) for k,a in a0.items()))
    f.zero(f.energy(u)-2*M*M,'the full original kinetic energy is exact')
    f.zero(f.energy(u,1)-s.Rational(5,2)*n*n*M*M,'the original enstrophy retains every parent')
    f.zero(f.energy(u,2)-s.Rational(7,2)*n**4*M*M,'the full viscous cost is retained')
    f.zero(energy_rate+5*nu*n*n*M*M,'actual kinetic energy strictly decreases')
    f.zero(Zrate-(n**3*M**3/2-7*nu*n**4*M*M),'the complete actual NS enstrophy derivative is exact')
    expected_M=n**2*M**3*(s.sqrt(2)-1)/2-nu*n**3*M*M*(3+2*s.sqrt(2))
    f.zero(Mrate-expected_M,'the complete critical H1/2 derivative keeps all generated feedback')
    f.need(14*s.sqrt(2)>19,'M>=32nu n gives a strict critical growth margin')
    channels=[]
    for sp in [-1,1]:
        for sq in [-1,1]:
            hp,hq=helicity_basis(p,sp),helicity_basis(q,sq)
            raw=(sq-sp)*n*cross(hp,hq)
            rr=s.Matrix(r);projected=raw-rr*rr.dot(raw)/(rr.dot(rr))
            for sr in [-1,1]:
                C=helical(projected,r,sr)
                a=helical(coefficient(u,r),r,sr)
                ap=helical(coefficient(u,p),p,sp);aq=helical(coefficient(u,q),q,sq)
                product=s.simplify(s.conjugate(a)*C*ap*aq)
                f.zero(s.im(product),'the entire channel flux has constant real phase in this gauge')
                if sp==sq:f.zero(C,'equal-radius same-sign parents have the exact null interaction')
                else:f.need(C!=0 and product!=0,'the active mixed-helicity channels really transfer energy')
                if product!=0:channels.append({'signs':[sr,sp,sq],'flux_over_nM3':str(s.simplify(product/(n*M**3)))})
    f.need(any(k[2]!=0 and (k[0]!=0 or k[1]!=0) for v in N for k in v),
           'the full three-dimensional flow generates coupled off-plane motion')
    return {'n':n,'energy':'2M²','energy_rate':'-5nu n²M²',
            'enstrophy_rate':'n³M³/2-7nu n⁴M²',
            'critical_rate':'n²M³(sqrt(2)-1)/2-nu n³M²(3+2sqrt(2))',
            'growth_condition':'M>=32nu n',
            'pressure_modes':len(pressure),'complete_source_modes':len(set().union(*N)),
            'complete_second_jet_modes':len(set().union(*utt)),
            'phase_drift_and_curvature':'zero on the actual symmetry-preserved positive-amplitude interval',
            'active_mixed_channels':channels,
            'scope':'actual smooth unforced 3D NS; local physical transfer analytic, not a Galerkin evolution'}


def multiplicity():
    rows=[]
    for n in [8,16,32,64,128]:
        count=(n//8)**2*(n//4)
        f.need(187*n*n<256*n*n,'both parents remain strictly below the same-shell upper radius')
        f.need(137*n*n>64*n*n,'both parents remain above the same-shell lower radius')
        if n<=32:
            pairs=[((a,b,c),(-a,-b,n-c)) for a in range(n,9*n//8)
                   for b in range(n,9*n//8) for c in range(3*n//8,5*n//8)]
            f.need(len(pairs)==count,'the independent lattice enumeration matches the exact cubic count')
            for p,q in pairs:
                f.need(tuple(x+y for x,y in zip(p,q))==(0,0,n),'one fixed output retains every parent pair')
                p2,q2=sum(j*j for j in p),sum(j*j for j in q)
                f.need(n*n<=p2<4*n*n and n*n<=q2<4*n*n,'all three frequencies are in one dyadic shell')
                f.need(cross(p,q).dot(cross(p,q))*s.Integer(187)**2>=s.Integer(8192)*p2*q2,
                       'the counted triads stay uniformly away from collinearity')
        rows.append({'N':n,'distinct_pairs_at_one_output':count})
    return {'lower_bound':'N³/256 for N divisible by8','rows':rows,
            'scope':'geometric full Fourier pair count; no claim that all pairs exceed a fixed shell-energy activity threshold'}


def BV_threshold():
    rows=[]
    for n in [8,64,1024]:
        epsilon=s.Rational(1,n*n);variation=4*n*epsilon
        rows.append({'frequency':n,'threshold':1,'amplitude':str(epsilon),
                     'exact_total_variation':str(variation),'low_band_components_at_least':n})
    return {'function':'Omega_N(t)=1+N^-2 sin(2pi N t), t in[0,1]',
            'rows':rows,'scope':'analytic scalar BV counterexample, not an NS phase history',
            'valid_repair':'completed upcrossings between distinct levels lambda and2lambda consume at least lambda variation each'}


if __name__=='__main__':
    print(json.dumps({'actual_NS':[actual_jet(n) for n in [1,8,128]],
                      'multiplicity':multiplicity(),'threshold_count':BV_threshold(),
                      'global_status':'arbitrary-data R3/T3 regularity and signed renewal payment OPEN'},
                     sort_keys=True,indent=2))
