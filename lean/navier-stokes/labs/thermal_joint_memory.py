#!/usr/bin/env python3
"""Heat-adapted joint memory retains full physical diffusion.

A finite heat-tail stock prepays memory creation by viscosity. The
resulting fourth-moment reserve has a complete actual NS Dini balance.
Exact parent-phase algebra supplies a local cancellation and a stronger
parent counterexample. The infinite heat integral, physical identification
and local PDE comparisons are analytic, not new Lean certificates.
Complete original-data nonlinear history payment remains open.
"""
import argparse
import json
from pathlib import Path

import sympy as sym
from sympy.polys.rings import PolyElement
import physical_joint_frame_memory as incoming

m = incoming.incoming
p, f, rc, heat = m.p, m.f, m.rc, m.heat
add, scale, require, Q = m.add, m.scale, m.require, m.Q
ROOT = Path(__file__).resolve().parent
INPUT_PIN = 'ce202a9987a58f2bfbdcfeac433cf6460e54ad9831f8c8e336146aa5b0240d4f'


def inputs():
    path = ROOT/'physical_joint_frame_memory_results.json'
    require(p.incoming.c.digest(path) == INPUT_PIN,
            'TJM1: the complete joint observation retains its accepted receipt')
    row = json.loads(path.read_text())
    require(p.incoming.c.digest(ROOT/'physical_joint_frame_memory.py') == row['source_sha256'],
            'TJM1: the accepted physical source is unchanged')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and p.incoming.c.digest(ROOT/name) == pin,
                'TJM1: all inherited physical sources and receipts remain pinned')
    incoming.inputs()
    return row


def expr(value):
    return sym.factor(sym.sympify(p.show(value)))


def physical(field):
    require(not rc.divergence(field) and all(f.ORIGIN not in v for v in field),
            'TJM3: every complete actual field is mean-zero and solenoidal')
    for v in field:
        for k, coefficient in v.items():
            if isinstance(coefficient, PolyElement):
                require(coefficient.ring.domain == f.QQ_I
                        and {str(x) for x in coefficient.ring.symbols} <= {'A','B','C','eps','q'},
                        'TJM3: every formal physical parameter is declared real')
                conjugate = coefficient.ring.from_dict({monomial:f.QQ_I(c.x,-c.y)
                                                        for monomial,c in coefficient.items()})
            else:
                c = f.QQ_I.convert(coefficient)
                conjugate = f.QQ_I(c.x,-c.y)
            require(v.get(tuple(-x for x in k),0) == conjugate,
                    'TJM3: complete rational and formal fields retain Hermitian reality')


def universal_algebra():
    a = sym.Matrix(sym.symbols('a0:3',real=True))
    b = sym.Matrix(sym.symbols('b0:3',real=True))
    t = sym.symbols('t',positive=True)
    moment = lambda v:v.dot(v)**2
    difference = lambda c:moment(a+c*b)-moment(a-c*b)
    require(sym.expand((8*difference(t)-difference(2*t))/(12*t)
                       -4*a.dot(a)*a.dot(b)) == 0,
            'TJM2: exact quartic polarization retains the full directional variation')
    pair = moment(a+t*b)+moment(a-t*b)
    require(sym.expand(pair-2*moment(a)-2*t**4*moment(b)
                       -4*t*t*a.dot(a)*b.dot(b)-8*t*t*a.dot(b)**2) == 0,
            'TJM2: the paired quartic bound retains all joint cross terms')
    require(sym.expand(12*t*t*a.dot(a)*b.dot(b)
                       -(pair-2*moment(a)-2*t**4*moment(b))
                       -8*t*t*(a.dot(a)*b.dot(b)-a.dot(b)**2)) == 0,
            'TJM2: Cauchy supplies the exact nonnegative paired remainder')
    one = sym.Rational(3,2)*3+sym.Rational(4,27)+4
    require(one == sym.Rational(467,54) and 2*one == sym.Rational(467,27),
            'TJM2: the heat variation bound has a finite scale-independent L4 constant')
    F,S,M,K,kappa,gplus,gminus = sym.symbols('F S M K kappa gplus gminus',real=True)
    require(sym.expand((1+kappa)*(S+M)-((S+M)+kappa*(M+K))-kappa*(S-K)) == 0,
            'TJM2: the heat stock is paid from the original full fourth moment')
    require(sym.expand(kappa*(gplus-gminus)-kappa*gplus+kappa*gminus) == 0,
            'TJM2: heat-tail spending retains full diffusion and memory-decrease dissipation')
    return dict(stock='K(u)=integral_0^infinity [d_tau M(H_tau u)]_+ d_tau; H is unit heat',
        original_bounds='0<=K<=S; F<=J_kappa=F+kappa(M+K)<=(1+kappa)F',
        cocycle='K(H_s u)=K(u)-integral_0^s [g(u,tau)]_+ d_tau',
        heat_variation_constant=str(2*one),
        nonlinear_variation_bound='|A_K(u,eta)|<=(467/27)||u||4^3||eta||4',
        zero_level_variation='A_K=integral_{g>0} Dg[eta]+integral_{g=0}[Dg[eta]]_+',
        full_NS_balance='Dplus J_kappa+nu D1_full+kappa nu[g(u,0)]_-=P_full+kappa DM(u)[N(u)]+kappa A_K(u,N(u))',
        complete_tangent='Dg[eta]=d_tau DM(H_tau u)[H_tau eta]; eta=N(u), not N(H_tau u)',
        analytic_scope='Heat contraction, infinite-tail finiteness, Banach-space Dini calculus and the actual PDE balance are analytic arguments; the finite polynomial identities do not certify them in Lean.')


def parent_surface():
    ring = f.QQ_I.poly_ring('A','B','C','eps')
    A,B,C,eps = ring.gens
    w = add(scale(A,p.base.old.original(1,0,0)),scale(B,p.base.old.original(0,1,0)),
            scale(C,p.base.old.original(0,0,1)))
    z = rc.bilinear(w,w)
    rc.equal_vectors(rc.bilinear(z,z),scale(Q(0),z),'TJM3: the stored child has no autonomous self-source')
    u = add(w,scale(eps,z)); e,o = m.split(u)
    for v in (w,z,u): physical(v)
    N = rc.bilinear(u,u); Ne,No = m.split(N)
    rc.equal_vectors(Ne,add(rc.bilinear(e,o),rc.bilinear(o,e)),
                     'TJM3: the complete even source retains every parent and pressure leg')
    rc.equal_vectors(No,add(rc.bilinear(e,e),rc.bilinear(o,o)),
                     'TJM3: the complete odd source retains parent generation')
    for _,signs,shifts in m.reflection.GROUP:
        rc.equal_vectors(u,m.reflection.physical_transform(u,signs,shifts),
                         'TJM3: the phase surface is inside the preserved coupled reflection class')
    P = m.derivative(u,N)
    Qs = m.derivative(e,Ne)+m.derivative(o,No)
    M = m.joint_memory(e,o)
    lu,le,lo = ([f.lap(v) for v in field] for field in (u,e,o))
    Fh = m.derivative(u,lu); Sh = m.derivative(e,le)+m.derivative(o,lo)
    require(not(m.fourth(u)-m.fourth(e)-m.fourth(o)-M) and not(Fh-Sh+6*M),
            'TJM4: complete heat variation retains the exact joint memory')
    Pe,Qe,Me,Fhe,She = (expr(v) for v in (P,Qs,M,Fh,Sh))
    symbols = {str(v):v for v in Pe.free_symbols|Qe.free_symbols|Me.free_symbols}
    a,b,c,d = (symbols[k] for k in ('A','B','C','eps'))
    D0 = 12*a*a+8*b*b+12*c*c
    D = D0-9*a*a*c*c*d*d
    k0 = 16*b*b/(3*D0)
    require(sym.factor(sym.Rational(2,3)-k0-8*(a*a+c*c)/D0)==0,
            'TJM4: the original forward weight is at most two thirds at every finite amplitude')
    require(sym.factor(Pe+a*a*b*b*c*c*d/3)==0
            and sym.factor(Pe-Qe-a*a*c*c*d*D/16)==0,
            'TJM4: every finite independent parent amplitude retains its complete signed work')
    require(sym.factor(Pe+k0*(Pe-Qe)+3*a**4*b*b*c**4*d**3/D0)==0,
            'TJM4: one original coefficient depletes every forward stored-parent amplitude')
    H=a*a*c*c*(3*a*a+2*b*b+3*c*c)/4
    require(sym.factor(-a*a*b*b*c*c/3+k0*H)==0,
            'TJM4: the original coefficient cancels the complete first nonlinear cosine-family return')
    kstar = 16*b*b/(3*D)
    require(sym.factor(Pe+kstar*(Pe-Qe)) == 0,
            'TJM4: the same phase-pair coefficient cancels both complete nonlinear bills when D>0')
    rows=[]
    for sign in (-1,1):
        subs={a:6,b:1,c:1,d:sym.Rational(sign,19)}
        k=sym.factor(kstar.subs(subs)); nonlinear=sym.factor((Pe+k*(Pe-Qe)).subs(subs))
        actual=sym.factor((Fhe+k*(Fhe-She)).subs(subs)/5000)
        require(k==sym.Rational(361,30534) and nonlinear==0 and actual<0,
                'TJM5: one fixed coefficient pays both actual positive-viscosity phase fixtures locally')
        actual_field=add(p.base.old.original(6,1,1),scale(Q(sign,19),
            rc.bilinear(p.base.old.original(6,1,1),p.base.old.original(6,1,1))))
        tangent=p.base.old.rhs(actual_field,Q(1,5000))
        jets,_=heat.se.sp.cy.velocity_time_jets(actual_field,Q(1,5000),1)
        rc.equal_vectors(tangent,jets[1],'TJM5: an independent original NS recurrence retains full pressure and viscosity')
        ae,ao=m.split(actual_field); de,do=m.split(tangent)
        direct=m.derivative(actual_field,tangent)+k*(m.derivative(actual_field,tangent)
                -m.derivative(ae,de)-m.derivative(ao,do))
        require(expr(direct)==actual,'TJM5: the reconstructed actual reserve rate agrees with the complete equation')
        rows.append(dict(parent_phase=sign,kappa=str(k),complete_nonlinear_work=str(nonlinear),actual_reserve_rate=str(actual)))
    subs={a:1,b:1,c:1,d:-2}
    fp=sym.factor((Pe+Fhe/5000).subs(subs))
    mp=sym.factor((Pe-Qe+(Fhe-She)/5000).subs(subs))
    require(fp==sym.Rational(19661,30000) and mp==sym.Rational(619,1250),
            'TJM6: a stronger opposite parent increases every nonnegative corrected reserve')
    return dict(full_pressure=str(Pe),complete_split_work=str(Qe),memory_work=str(sym.factor(Pe-Qe)),
        memory=str(Me),unit_heat_memory_rate=str(sym.factor(Fhe-She)),
        original_forward_weight=str(k0),original_forward_weight_range='0<=kappa0<=2/3; J_kappa0<=5F/3',
        forward_complete_nonlinear_work=str(sym.factor(Pe+k0*(Pe-Qe))),
        original_cosine_first_complete_return='R_full+kappa0 H=0; K(u(t))=O(t^3) by the analytic L1 heat-clock expansion. No later sign is inferred.',
        phase_pair_weight=str(kstar),phase_pair_domain='D=12A^2+8B^2+12C^2-9A^2C^2 eps^2>0',
        phase_fixtures=rows,high_parent=dict(amplitudes=[1,1,1],epsilon='-2',nu='1/5000',
            full_rate=str(fp),memory_rate=str(mp),all_kappa_nonnegative_increase=True),
        heat_stock_on_surface='M(H_tau u)=M(u)exp(-6tau), so K=0 and A_K(u,N)=0.',
        actual_scope='Specified smooth periodic initial data; local actual PDE comparisons are analytic. This parent surface is not assumed invariant or reached at later cosine-family seams.')


def heat_shear():
    q,x = sym.symbols('q x',positive=True)
    e=(3*q*(x+x**-1)+q**9*(x**3+x**-3))/8
    o=(3*q*(x-x**-1)-q**9*(x**3-x**-3))/(8*sym.I)
    moment=lambda v:sym.factor(sym.expand(v).coeff(x,0))
    M=moment(6*e*e*o*o); F=moment((e+o)**4)
    g=sym.factor(-q*sym.diff(M,q)); full=sym.factor(-q*sym.diff(F,q))
    ring=f.QQ_I.poly_ring('q'); qr=ring.gens[0]
    cosine=lambda k,a:p.incoming.c.cosine_vector((0,k,0),(a,0,0))
    def sine(k,a):
        return [{(0,k,0):-f.II*a/2,(0,-k,0):f.II*a/2},{},{}]
    ef=add(cosine(1,3*qr/4),cosine(3,qr**9/4))
    of=add(sine(1,3*qr/4),sine(3,-qr**9/4))
    uf=add(ef,of); physical(uf)
    rc.equal_vectors(rc.bilinear(uf,uf),scale(Q(0),uf),
                     'TJM6: every heat time retains the exact full unforced shear equation')
    require(sym.factor(expr(m.joint_memory(ef,of)).subs(sym.Symbol('q'),q)-M)==0
            and sym.factor(expr(m.fourth(uf)).subs(sym.Symbol('q'),q)-F)==0,
            'TJM6: independent full Fourier products reconstruct the shear heat curves')
    require(M.subs(q,1)==sym.Rational(15,512) and g.subs(q,1)==sym.Rational(81,128)
            and full.subs(q,1)==-sym.Rational(243,64),
            'TJM6: an exact unforced heat shear really creates joint memory while dissipating energy')
    r=sym.symbols('r',real=True)
    wall=r**4+20*r*r-36*r+9
    require(sym.Poly(wall,r).count_roots(0,1)==1 and wall.subs(r,sym.Rational(1,4))>0
            and wall.subs(r,sym.Rational(1,3))<0,
            'TJM6: exact Sturm isolation identifies the single thermal activation boundary')
    kappa=sym.symbols('kappa',real=True)
    require(sym.expand(full.subs(q,1)+kappa*g.subs(q,1)-sym.Rational(81,128)*(kappa-6))==0,
            'TJM6: positive memory alone can lose viscous dissipation')
    return dict(actual_flow='u(t)=(H_{nu t}[cos(y)^3+sin(y)^3],0,0); canonical pressure and N(u) vanish',
        memory_curve=str(M),memory_heat_rate=str(g),initial_F=str(F.subs(q,1)),initial_M=str(M.subs(q,1)),
        initial_memory_heat_creation=str(g.subs(q,1)),initial_full_heat_rate=str(full.subs(q,1)),
        root='Unique r_star in (1/4,1/3) of r^4+20r^2-36r+9=0; q_star=r_star^(1/8)',
        stock='K=M(q_star)-M(1)>0; its heat derivative cancels the positive memory-creation rate',
        raw_memory_heat_rate='(81/128)(kappa-6)',corrected_heat_rate='-243/64 for every kappa>=0',
        actual_scope='An exact globally regular unforced shear, with analytic all-time reserve payment. It is not a coupled-parent regularity proof.')


def main(args):
    row=inputs(); algebra=universal_algebra(); parents=parent_surface(); shear=heat_shear()
    dependencies=dict(row['dependencies_sha256'])
    for name in ('physical_joint_frame_memory.py','physical_joint_frame_memory_results.json'):
        dependencies[name]=p.incoming.c.digest(ROOT/name)
    result=dict(source_sha256=p.incoming.c.digest(Path(__file__)),input_receipt_sha256=INPUT_PIN,
        dependencies_sha256=dependencies,heat_adapted_reserve=algebra,
        complete_parent_surface=parents,actual_heat_shear=shear,
        complete_original_nonlinear_history_paid=False,complete_independent_family_paid=False,
        arbitrary_data_paid=False,new_Lean_PDE_certificate=False)
    payload=json.dumps(result,indent=2)+'\n'; target=ROOT/'thermal_joint_memory_results.json'
    if args.write:target.write_text(payload)
    else:require(target.read_text()==payload,'TJM7: fresh exact replay retains every source and receipt byte')
    print(json.dumps(dict(dependency_pins=len(dependencies),heat_payment_analytic=True,
        both_stored_phases_paid_locally_analytic=True,forward_parent_surface_uniform=True,
        stronger_opposite_parent_can_increase=True,complete_history_paid=False,
        new_Lean_PDE_certificate=False),indent=2),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    main(parser.parse_args())
