"""Physical critical renewal, a coarse payment and actual activation tests.

Exact finite checks accompany analytic PDE, Sobolev and stochastic-geometry
arguments. The fine original-history allowance is not proved. No new Lean
certificate or arbitrary-data regularity theorem is asserted.
"""
import hashlib
import json
from pathlib import Path

import sympy as s

import critical_direction_potential as c
import mixed_parent_action as f


def threshold_calculus():
    q,B=s.symbols('q B',positive=True)
    Phi=q**s.Rational(3,2)-s.Rational(3,2)*s.sqrt(B)*q+B**s.Rational(3,2)/2
    fp=s.diff(Phi,q);fpp=s.diff(fp,q)
    f.zero(fp-s.Rational(3,2)*(s.sqrt(q)-s.sqrt(B)), 'the active observer charges only renewed magnitude')
    f.zero(fpp-s.Rational(3,4)/s.sqrt(q), 'the full radial diffusion is positive')
    f.zero(Phi.subs(q,B), 'zero value below and at the original threshold')
    f.zero(fp.subs(q,B), 'continuous first derivative: no threshold-surface delta')
    h=q**s.Rational(3,4)-B**s.Rational(3,4)
    f.zero(fpp/s.diff(h,q)**2-s.Rational(4,3), 'the physical diffusion controls the clipped three-quarter-power gradient')
    y=s.symbols('y',positive=True)
    gap=s.factor(s.Rational(3,2)*Phi.subs(q,B*y**4)-h.subs(q,B*y**4)**2)
    f.zero(gap-B**s.Rational(3,2)*(y-1)**3*(2*y**3+6*y*y+3*y+1)/4,
           'h squared is bounded by three halves of the nonnegative renewal stock for y>=1')
    f.zero(q/(4*s.sqrt(B))-(s.sqrt(q)-s.sqrt(B))-(s.sqrt(q)-2*s.sqrt(B))**2/(4*s.sqrt(B)),
           'the sharp coarse source bound is attained at q=4B')
    lam=s.symbols('lambda',positive=True)
    f.zero(Phi.subs({q:lam**2*q,B:lam**2*B},simultaneous=True)-lam**3*Phi,
           'the density has the critical whole-space concentration degree')
    f.need(s.Rational(3,2)**4<8 and 3**4<5**3,
           'q<=2min(q,B)+5h^(4/3) with h=(q^(3/4)-B^(3/4))_+')
    return {'profile_above_B':str(Phi),'profile_below_B':0,
            'threshold':'B>0, B>=||omega0||infinity, fixed before all same-datum prefixes',
            'full_actual_balance':'A_B_prime+nu D_B=R_coarse+R_fine',
            'diffusion':'D_B=int_(q>B)[3|grad q|^2/(4sqrt(q))+(3/2)(sqrt(q)-sqrt(B))q|grad xi|^2]',
            'stock_gradient':'h=(q^(3/4)-B^(3/4))_+, ||h||2^2<=(3/2)A_B, D_B>=(4/3)||grad h||2^2',
            'prepared_source':'the clipped low observer is bounded by (3/2)sqrt(B); its absolute full stretching pairing costs at most 3sqrt(B)E0/(4nu)',
            'not_claimed':'bounded logarithmic observers or finite-weight threshold mixtures do not supply the missing half-power observer'}


def original_coarse_payment():
    r=s.symbols('r',nonnegative=True)
    f.zero(s.Rational(105,8)*s.integrate(r*r*(1-r*r)**2,(r,0,1))-1,
           'the existing positive compact strain kernel has unit mass')
    f.zero(s.Rational(105,8)*s.integrate(r**4*(1-r*r)**2,(r,0,1))/3-s.Rational(1,9),
           'the one-coordinate second moment fixes the fine-filter activation')
    f.zero(s.Rational(105**2,48)/s.pi*s.integrate(r**4*(1-r*r)**2,(r,0,1))-s.Rational(35,6)/s.pi,
           'the full directional kernel-derivative L2 constant is retained')
    E,E0,nu,B,R0,Z=s.symbols('E E0 nu B R0 Z',positive=True)
    a=s.symbols('a',real=True);CE=s.Rational(35,6)/s.pi
    k=3*s.sqrt(CE)*E0**(5*a/2)/(8*s.sqrt(B)*R0**s.Rational(5,2))
    J=k*E**((3-5*a)/2)/(nu*(3-5*a))
    f.zero(s.diff(J,E)*(-2*nu*Z)+k*E**((1-5*a)/2)*Z,
           'one nonnegative remaining-energy bank pays the entire coarse source')
    f.zero(s.powdenest(J.subs(E,E0),force=True)-3*s.sqrt(CE)*E0**s.Rational(3,2)/(8*nu*s.sqrt(B)*(3-5*a)*R0**s.Rational(5,2)),
           'the coarse allowance depends only on original resources')
    lam=s.symbols('lambda',positive=True)
    J0=3*s.sqrt(CE)*E0**s.Rational(3,2)/(8*nu*s.sqrt(B)*(3-5*a)*R0**s.Rational(5,2))
    f.zero(J0.subs({E0:E0/lam,B:lam**2*B,R0:R0/lam},simultaneous=True)-J0,
           'the whole-space original allowance has the critical concentration scaling')
    return {'actual_filter':'S_R=kappa_R*S, kappa_R=105(R^2-|y|^2)^2/(32pi R^7) on the ball',
            'pointwise_parent':'|xi.S_R xi|<=sqrt(35/(6pi))sqrt(E) R^(-5/2)',
            'coarse_source':'R_c=(3/2)int(sqrt(q)-sqrt(B))_+q xi.S_R xi',
            'sharp_bound':'|R_c|<=3Z sup_x,e|e.S_R e|/(8sqrt(B))',
            'radius':'R=R0(E/E0)^a, 0<=a<3/5; periodic R0<pi, physical-volume norms on both domains',
            'remaining_bank':'J_c=3sqrt(35/(6pi))R0^(-5/2)E0^(5a/2)E^((3-5a)/2)/(8nu sqrt(B)(3-5a))',
            'original_allowance':'J_c(0)=3sqrt(35/(6pi))E0^(3/2)/(8nu sqrt(B)(3-5a)R0^(5/2))',
            'all_prefix_payment':'J_c>=0 and J_c_prime+|R_c|<=0, no resetting',
            'scope':'actual arbitrary smooth unforced histories; no invariant sector, fixed geometry, pressure freeze or future strain bound',
            'moving_radius':'only an instantaneous algebraic source split; no evolution equation for the filtered velocity is substituted',
            'critical_radius':'this does not identify R(E) with sqrt(nu/||omega||infinity) or pay that critical clock'}


def actual_stretching_split():
    U=f.vadd(f.harmonic((0,0,1),(1,0,0),True),f.harmonic((0,0,1),(0,1,0)))
    v1=f.vadd(f.harmonic((1,0,0),(0,-1,0),True),f.harmonic((1,0,1),(1,0,-1)))
    v2=f.vadd(f.harmonic((2,0,0),(0,1,0),True),f.harmonic((2,0,1),(1,0,-2)))
    v=f.vadd(f.vscale(s.sqrt(17),v1),v2)
    V=f.vadd(U,f.vscale(c.eps,v),f.vscale(c.eps**3,f.harmonic((0,1,0),(1,0,0),True)))
    f.physical(V);N,p=f.source(V);nw=f.curl(N)
    f.exact(nw,f.Lie(V,f.curl(V)), 'the new source split retains the entire canonical pressure/curl tangent')
    cover=lambda row:{tuple(2*j for j in k):a for k,a in row.items()}
    covered=f.vscale(2,[cover(row) for row in V]);Nc,pc=f.source(covered)
    f.exact(Nc,f.vscale(8,[cover(row) for row in N]), 'u=2v(2x,4t) retains every nonlinear output')
    f.need(not f.add(pc,f.scale(-4,cover(p))), 'the complete canonical pressure also survives the covering test')
    f.zero(f.energy(covered)-4*f.energy(V), 'fixed-torus covering keeps its true energy normalization')
    W=f.curl(U);Z=f.curl(v);aa=c.dot(W,Z)
    bb=f.scale(s.Rational(1,2),f.add(c.dot(Z,Z),f.scale(-1,f.times(aa,aa))))
    tr1=f.scale(-1,f.add(*(f.times(U[j],f.dx(aa,j)) for j in range(3))))
    tr2=f.scale(-1,f.add(*(f.add(f.times(U[j],f.dx(bb,j)),f.times(v[j],f.dx(aa,j))) for j in range(3))))
    n1=[c.coef(z,1) for z in nw];n2=[c.coef(z,2) for z in nw]
    d1=c.dot(W,n1);d2=f.add(c.dot(W,n2),c.dot(Z,n1),f.scale(-1,f.times(aa,d1)))
    st1=f.add(d1,f.scale(-1,tr1));st2=f.add(d2,f.scale(-1,tr2))
    Ct=s.simplify(2*(c.mean(tr2)+c.mean(f.times(c.kernel(aa),tr1))))
    Cs=s.simplify(2*(c.mean(st2)+c.mean(f.times(c.kernel(aa),st1))))
    Cl=s.simplify(s.Rational(3,2)*(c.mean(st2)+c.mean(f.times(aa,st1))/2))
    f.zero(c.mean(st1),'the complete local critical source has no first-order term')
    f.zero(Ct,'positive critical pair production is not a leading transport artifact in this datum')
    f.zero(Cs-(17*s.sqrt(6)-10)/24,'the entire leading critical pair production comes from stretching')
    f.zero(Cl-s.Rational(9,8),'the actual local critical vorticity moment also has positive production')
    e=s.Rational(1,2**32)
    f.need((s.Rational(3,2)*s.Rational(5,4)*s.Rational(55,16))**2*s.Rational(3,2)<64,
           'the complete complex local-source modulus is less than eight on the inherited epsilon circle')
    f.need(8*(128*e)**3/(1-128*e)<e*e/16,'all higher local-source variations fit the strict margin')
    f.need(81**2<48**2*3,'the full real local critical diffusion is less than six')
    f.need(512-6>0,'the inherited finite amplitude makes the actual local critical moment increase')
    return {'accepted_datum':'the complete rank-three two-triad datum from critical_direction_potential.py',
            'canonical_pressure_modes':len(p),'full_velocity_source_modes':len(set().union(*N)),
            'pair_transport_second_coefficient':str(Ct),'pair_stretching_second_coefficient':str(Cs),
            'local_critical_moment_second_coefficient':str(Cl),
            'covering_test':'u=2v(2x,4t) retains the full source and pressure; the unpaid fine problem is not averaged away',
            'actual_local_growth':'epsilon=2^-32,A>=2^73nu imply (mean|omega|^(3/2))prime>0 on an actual local interval',
            'threshold_distinction':'this is an unthresholded prepared moment; the renewal profile has zero initial rate when B bounds the initial maximum'}


def reached_threshold_activation():
    U=f.vadd(f.harmonic((0,1,0),(1,0,0),True),f.harmonic((0,0,1),(0,1,0),True),f.harmonic((1,0,0),(0,0,1),True))
    f.physical(U);N,p=f.source(U);w=f.curl(U)
    f.exact(f.curl(N),f.Lie(U,w),'the already established actual cyclic activation keeps every nonlinear output')
    f.need(not p,'the complete initial pressure is zero, not an imposed closure')
    tau=s.symbols('tau',real=True)
    _,pt=f.source(f.vadd(U,f.vscale(tau,N)))
    pt=f.clean({k:s.expand(v).coeff(tau,1) for k,v in pt.items()})
    f.need(len(pt)==8,'actual nonlinear evolution immediately generates a retained pressure derivative')
    A,nu=s.symbols('A nu',positive=True)
    w0=s.Matrix([sum(v.values()) for v in w])*A
    lapw=[f.clean({k:-sum(j*j for j in k)*v for k,v in row.items()}) for row in w]
    wt0=s.Matrix([sum(v.values()) for v in f.vadd(f.vscale(nu*A,lapw),f.vscale(A*A,f.curl(N)))])
    B=s.sqrt(3)*A;aa=A/(2*s.sqrt(3));rate=s.sqrt(3)*A*(A-nu);nl=s.sqrt(3)*A*A
    f.zero(w0.dot(wt0)/B-rate,'the full positive-viscosity derivative exceeds the original maximum when A>nu')
    v,a,b,n=s.symbols('v a b n',positive=True)
    stock=16*s.pi*v**s.Rational(7,2)/(35*s.sqrt(b)*a**s.Rational(3,2))
    source=8*s.pi*n*v**s.Rational(5,2)/(5*s.sqrt(b)*a**s.Rational(3,2))
    diffusion=48*s.pi*v**s.Rational(5,2)/(5*s.sqrt(b)*s.sqrt(a))
    f.zero(source.subs(n,v+6*nu*a)-nu*diffusion-s.Rational(7,2)*stock,
           'all four actual growing peaks satisfy the critical renewal balance at leading order')
    f.zero(source/diffusion-n/(6*a),'the reached activation source/diffusion ratio is exact')
    f.zero(nl/(6*nu*aa)-A/nu,'the actual ratio can exceed any fixed diffusion fraction')
    f.need(s.Rational(64*11,216)>3,'radius one and amplitude64nu give a strict fine activation ratio above three')
    return {'reuse':'the previously established actual cyclic birth from hardy_renewal_entropy.py',
            'datum':'u0=A(sin y,sin z,sin x), A=64nu, B=sqrt(3)A is its exact initial vorticity maximum',
            'full_velocity_source_modes':len(set().union(*N)),'initial_pressure_modes':len(p),'pressure_derivative_modes':len(pt),
            'critical_stock_asymptotic':'A_B(t)~16pi v^(7/2)t^(7/2)/(35sqrt(B)a^(3/2)), v=sqrt(3)A(A-nu),a=A/(2sqrt(3))',
            'fine_filter':'R0=1, theta=1-m_1>=11/216, any fixed 0<=a_radius<3/5',
            'fine_ratio':'R_f/(nu D_B) -> theta A/nu >3 as t decreases to zero through positive times',
            'decision':'a separate zero-allowance fine diffusion price fails on an actual first record above B',
            'not_refuted':'a nonzero original fine allowance, sharing unused coarse credit, a larger full-datum B, or arbitrary-data regularity'}


def continuation_contract():
    L,nu=s.symbols('L nu',positive=True)
    f.zero(s.Rational(3,4)*2*L/nu-s.Rational(3,2)*L/nu,
           'half-retained diffusion gives the stated h-gradient account')
    return {'missing_input':'one original K_f>=0 bounds int_0^S[R_f-(nu/2)D_B] before every same-datum prefix S<=H',
            'joint_stock':'A_B+J_c+(nu/2)int D_B<=L=J_c(0)+K_f',
            'physical_bridge':'int||omega||3^2<=8B^(2/3)H^(1/3)(E0/(2nu))^(2/3)+50C_S(3L/2)^(4/3)(1/nu+iota H)',
            'domain_term':'iota=0 on R3 and 1 on fixed T3; physical-volume norms and fixed Sobolev constants',
            'regularity':'actual enstrophy Gronwall gives an original order-one cap for the existing both-domain consumers',
            'whole_space':'the clipped stock is integrable from L2 curl; no full-vorticity L1 or L3/2 hypothesis, constant volume term or new endpoint theorem',
            'fine_gain':'the physical observer has an unbounded half-power magnitude weight; bounded/logarithmic payments do not pay it',
            'caution':'the source identity and coarse payment do not prove K_f finite or the general reserve nonnegative'}


if __name__=='__main__':
    out={'threshold':threshold_calculus(),'coarse_payment':original_coarse_payment(),
         'physical_split':actual_stretching_split(),'actual_record_test':reached_threshold_activation(),
         'continuation':continuation_contract(),'status':'coarse critical renewal paid; arbitrary-data fine history and regularity remain OPEN'}
    out['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print(json.dumps(out,indent=2,sort_keys=True))
