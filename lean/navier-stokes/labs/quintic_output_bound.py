"""Exact complete quintic heat-tree and reserve-bound checks.

Fourier-positive-envelope, Sobolev and PDE estimates are analytic. The
remaining original-data history price is open; no new Lean theorem or
arbitrary-data regularity is claimed by this finite checker.
"""
from collections import defaultdict
from functools import cache
from itertools import product
import json
import sympy as s

from caloric_tangent_projection import normalize
from critical_heat_resolvent import primitives
from current_spectrum_renewal import nonlinear, require, zero
from helicity_renewal import modes
from solenoidal_geometric_cost import add, eqv, f, harmonic, scale
from cyclic_pressure_history import velocity_time_jets


def r2(k):
    return sum(x*x for x in k)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def norm2(a):
    return sum(x.x*x.x+x.y*x.y for x in a)


def plus(p,q):
    return tuple(x+y for x,y in zip(p,q))


@cache
def ordered(p,a,q,b):
    k=plus(p,q); kk=r2(k)
    if not kk:return k,(f.ZERO,f.ZERO,f.ZERO)
    require(dot(p,a)==f.ZERO,'every actual source input is solenoidal')
    require(dot(q,b)==f.ZERO,'every actual receiver input is solenoidal')
    require(dot(q,a)==dot(k,a),'the high-high to low output factor is exact')
    inner=dot(k,b)/kk
    return k,tuple(-f.II*dot(k,a)*(b[j]-k[j]*inner) for j in range(3))


def join(args,j):
    return args[:j]+[ordered(*args[j],*args[j+1])]+args[j+2:]


def term(args,leaf,inner,wrong_age=False):
    """One of the 4*3 exact DC4[N] terms; return coefficient and root square."""
    four=join(args,leaf)
    d4=sum(r2(k) for k,a in four)
    if not d4:return f.ZERO,0
    tri=join(four,inner)
    d3=sum(r2(k) for k,a in tri)
    if not d3:return f.ZERO,0
    (k,a),(p,b),(q,c)=tri
    require(plus(k,plus(p,q))==(0,0,0),'the scalar root retains all five leaf frequencies')
    output,v=ordered(p,b,q,c)
    if wrong_age:d4=sum(r2(k) for k,a in args)
    return 2*dot(a,v)/(d3*d4),r2(k)


def transverse(k,j):
    seeds=[(1,2,3),(2,-1,1),(0,1,2)]
    a=seeds[j%3]
    pol=(k[1]*a[2]-k[2]*a[1],k[2]*a[0]-k[0]*a[2],k[0]*a[1]-k[1]*a[0])
    require(any(pol),'a nonzero transverse probe polarization is required')
    phase=f.QQ_I.convert(s.Rational(3,5)+4*s.I/5) if j%2 else f.QQ_I.one
    return tuple(phase*x for x in pol)


def symbol_audit():
    rows=[];count=0;zero_terms=0
    for n in [4,128,2**40]:
        probes=[[(n,1,0),(-n,0,1),(1,0,0),(0,1,0)],
                [(n,0,0),(0,n,0),(-n,-n,0),(0,0,1)],
                [(n,1,0),(-n,-1,0),(1,0,0),(0,1,1)]]
        for frequencies in probes:
            frequencies=frequencies+[tuple(-sum(k[j] for k in frequencies) for j in range(3))]
            args=[(k,transverse(k,j)) for j,k in enumerate(frequencies)]
            mass=1
            for k,a in args:mass*=norm2(a)
            for leaf in range(4):
                four=join(args,leaf);d4=sum(r2(k) for k,a in four)
                source=plus(args[leaf][0],args[leaf+1][0])
                require(r2(source)<=d4,'the new source output is a CURRENT fourth heat leg')
                for inner in range(3):
                    rr=plus(four[inner][0],four[inner+1][0])
                    require(r2(rr)<=2*d4,'the first source is bounded by the four-leaf heat rate')
                    c,root=term(args,leaf,inner)
                    require(root*(c.x*c.x+c.y*c.y)<=8*mass,
                            'each complete quintic coefficient has squared norm at most eight')
                    count+=1;zero_terms+=int(not c)
            rows.append({'largest_test_frequency':str(n),'parent_vectors':list(map(list,frequencies))})
    return {'terms_checked':count,'zero_intermediate_terms':zero_terms,
            'uniform_full_coefficient':'12*2sqrt(2)=24sqrt(2)',
            'test_families':rows,
            'classification':'finite symbol probes, not NS histories'}


def physical_fixture():
    waves=[((1,0,0),(0,1,1),'sin'),((0,1,0),(1,0,2),'cos'),
           ((1,1,0),(1,-1,3),'cos'),((0,0,1),(1,2,0),'sin')]
    u=[{}, {}, {}]
    for k,a,phase in waves:
        u=add(u,[f.scale(c,harmonic(k,phase)) for c in a])
    return normalize(u)


def direct_quintic(u,wrong_age=False):
    lookup={k:tuple(row.get(k,f.ZERO) for row in u) for k in modes(u)}
    profile=defaultdict(lambda:f.QQ_I.zero); tuples=0
    for first in product(lookup,repeat=4):
        last=tuple(-sum(k[j] for k in first) for j in range(3))
        if last not in lookup:continue
        args=[(k,lookup[k]) for k in first+(last,)];tuples+=1
        for leaf in range(4):
            for inner in range(3):
                c,root=term(args,leaf,inner,wrong_age)
                profile[root]+=c
    result=s.Integer(0)
    for root,c in profile.items():
        require(not c.y,'the complete scalar heat-tree profile is real')
        result+=s.Rational(c.x)*s.sqrt(root)
    return s.simplify(result),tuples


def physical_replay():
    u=physical_fixture();N=nonlinear(u)
    require(s.Matrix(modes(u)).rank()==3,'the physical fixture spans three-space')
    jets,pressures=velocity_time_jets(u,1,1)
    lap=[{k:-r2(k)*a for k,a in row.items()} for row in u]
    eqv(jets[1],add(lap,N),'the entire nonlinear insertion is from actual positive-viscosity NS')
    require(bool(pressures[0]),'canonical physical pressure is retained')
    _,_,C4,_=primitives(u,N);expected=C4[1]
    actual,count=direct_quintic(u)
    zero(actual-expected,'the independent twelve-term five-input formula equals the graded C4 derivative')
    require(actual!=0,'the full quintic replay is nonzero')
    wrong,_=direct_quintic(u,True)
    require(s.simplify(wrong-actual)!=0,'replacing a generated output heat age by both parent ages changes the physical bill')
    return {'Q5':str(actual),'wrong_parent_age_Q5':str(wrong),'ordered_five_leaf_tuples':count,
            'initial_modes':len(modes(u)),'first_velocity_jet_modes':len(modes(jets[1])),
            'canonical_pressure_modes':len(pressures[0]),
            'classification':'actual NS spatial state and tangent; no history payment asserted'}


def reserve_square():
    nu,M,Z,D,cP,cQ,x,J=s.symbols('nu M Z D cP cQ x J',positive=True)
    zero(s.Rational(1,2)*s.Rational(1,5)+s.Rational(4,5)-s.Rational(9,10),
         'the Sobolev interpolation lands exactly at nine tenths of a derivative')
    zero(5*s.Rational(1,5)/2-s.Rational(1,2),'the quintic critical-mass power is one half')
    zero(5*s.Rational(4,5)/2-2,'the quintic enstrophy power is two')
    A=2*D*M*cP*Z/nu**2;B=2*D*M/nu
    residue=D*M*cP**2*Z**2/(2*nu**3)
    zero(residue-(A*x-B*x*x)-B*(x-A/(2*B))**2,
         'the completion production is absorbed with its existing negative ML term')
    threshold=nu**2/(2*cQ)**s.Rational(2,3)
    zero(s.powsimp(cQ*threshold**s.Rational(3,2)/nu**2,force=True)-nu/2,
         'the small critical mass range uses the retained physical viscosity')
    cqstar=s.Rational(4,3)*2**s.Rational(1,3)*cQ**s.Rational(4,3)
    zero(s.powsimp(4*cQ/(3*nu**2*s.sqrt(threshold)),force=True)-cqstar/nu**3,
         'the other range uses only J>=3M/4')
    zero(residue-s.Rational(2,3)*D*cP**2/nu**3*Z**2*(3*M/4),
         'the remaining completion term has the stated reserve coefficient')
    return {'Cq':'24sqrt(2)*S_(9/10)^5','quintic_bound':'|Q5|<=Cq sqrt(M) Z²',
            'Cstar':'(4/3)*2^(1/3)*Cq^(4/3)+(2/3)*Dstar*cP²',
            'full_reserve_bound':'J_NFprime+(3/2)nuL+2Dstar ML/nu <= (Cstar/nu³)Z²J_NF',
            'weighted_bound':'Rprime+(3/2)nu weight L+2Dstar weight ML/nu <= [(Cstar/nu³)Z-kappa]Z R',
            'unpaid_history':'an ORIGINAL bound on integral Z² or an actually smaller signed physical price',
            'not_closed_by_energy':'the kinetic identity pays integral Z, not integral Z²'}


if __name__=='__main__':
    print(json.dumps({'symbol':symbol_audit(),'physical_replay':physical_replay(),
                      'reserve':reserve_square(),
                      'global_status':'unconditional arbitrary-data R3/T3 regularity remains OPEN'},
                     indent=2,sort_keys=True))
