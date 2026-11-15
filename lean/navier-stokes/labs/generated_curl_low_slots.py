"""Original-data payment of low slots in generated critical self work.

The all-prefix energy estimate is analytic, not a new Lean certificate.
Exact checks retain the full NS jets, canonical pressure and the weight
correction required when passing to a purely high curl observation.
The remaining signed three-high history bound is open.
"""
import json
import sympy as s
import mixed_parent_action as f
import freeflight_critical as fc
from generated_curl_critical import datum, derivative_source


def high(v):
    return [{k:a for k,a in row.items() if sum(j*j for j in k)>40} for row in v]


def dot(v,w):
    return f.add(*(f.times(x,y) for x,y in zip(v,w)))


def work(r,g,v):
    terms=[]
    for k in set().union(*(row.keys() for row in g)):
        a=s.Matrix([row.get(k,0) for row in g])
        for ell in set().union(*(row.keys() for row in v)):
            m=tuple(-x-y for x,y in zip(k,ell))
            rr=s.Matrix([row.get(m,0) for row in r])
            if not any(rr):
                continue
            vv=s.Matrix([row.get(ell,0) for row in v])
            terms.append(s.I*rr.dot(a)*s.Matrix(k).dot(vv))
    return s.expand(s.Add(*terms))


def exact_split_and_bank():
    l=s.Matrix(s.symbols('l0:3'));h=s.Matrix(s.symbols('h0:3'))
    Gl=s.Matrix(3,3,s.symbols('L0:9'));Gh=s.Matrix(3,3,s.symbols('H0:9'))
    a,ah=s.symbols('a ah');q=l+h
    total=a*(q.T*(Gl+Gh)*q)[0]
    low=a*(q.T*Gl*q)[0]
    mixed=a*((l.T*Gh*q)[0]+(h.T*Gh*l)[0])
    pure=ah*(h.T*Gh*h)[0]
    correction=(a-ah)*(h.T*Gh*h)[0]
    f.zero(s.expand(total-low-mixed-pure-correction),'the source split keeps every shared-weight term')
    E,nu,M,ad,I=s.symbols('E nu M ad I',positive=True)
    bank=5*ad*M*(2*E/nu-I)
    f.zero(bank.subs(I,0)-10*ad*M*E/nu,'one original bank pays all low-slot terms')
    f.zero(s.diff(bank,I)+5*ad*M,'no seam replenishes spent curl energy')
    lam=s.symbols('lambda',positive=True)
    f.zero(10*(ad/lam)*(M*lam**2)*(E/lam)/nu-10*ad*M*E/nu,
           'the complete low-slot allowance has the NS whole-space scaling')
    return {'pointwise_weight_bound':'|v| |a(v+l)-a(v)| <=2 a_delta |l|',
            'payment_density':'|Rlow|+|Rmix|+|Rweight|<=5 a_delta M_kappa ||eta||2^2',
            'original_curl_energy':'integral ||eta||2^2<=2E0/nu',
            'original_low_allowance':'10 a_delta M_kappa E0/nu',
            'remaining_OPEN':'one original Kh bounds integral[Rhigh_pure-(nu/2)D_full] before every same-datum prefix',
            'scope':'finite algebra and scale checks; norm estimates and all-prefix payment analytic'}


def complete_return():
    U=datum(s.Integer(0));N,_=f.source(U)
    A=[dict(row) for row in U];A[2]=f.scale(-s.Rational(1,2),A[2])
    A=f.vadd(A,f.vscale(s.Rational(1,4),N),
             f.vscale(1/(10*s.sqrt(66)),f.harmonic((5,2,2),(0,1,-1))))
    f.physical(A)
    nu=s.Rational(1,20)
    B,p=f.source(A);u1=f.vadd(B,f.vscale(nu,fc.lap(A)))
    nt,p1=derivative_source(A,u1)
    u2=f.vscale(s.Rational(1,2),f.vadd(nt,f.vscale(nu,fc.lap(u1))))
    nt2,p2=derivative_source(A,u2);n1,p11=f.source(u1)
    u3=f.vscale(s.Rational(1,3),f.vadd(nt2,n1,f.vscale(nu,fc.lap(u2))))
    b2=f.vadd(u2,f.vscale(-nu**2/2,fc.lap(fc.lap(A))))
    b3=f.vadd(u3,f.vscale(-nu**3/6,fc.lap(fc.lap(fc.lap(A)))))
    v=list(map(high,[B,b2,b3]));w=list(map(f.curl,v))
    f.zero(work(w[0],v[0],w[0]),'the first complete high triple has no closing triad')
    c4=work(w[1],v[0],w[0])+work(w[0],v[1],w[0])+work(w[0],v[0],w[1])
    f.zero(c4,'the full next high return cancels with pressure retained')
    c5=s.factor(sum(work(w[i],v[j],w[k]) for i in range(3) for j in range(3)
                    for k in range(3) if i+j+k==2))
    expected=s.Rational(2300679041934208553520015582378431023,
                        600384227912302238700081422703860278886400000)
    f.zero(c5-expected,'the entire actual next high return is strictly positive')
    f.need(c5>0,'raw high self work need not deplete')
    density=dot(w[0],fc.mv(fc.grad(v[0]),w[0]))
    fullw=f.curl(B)
    shared=s.factor(f.times(dot(fullw,fullw),density).get((0,0,0),0))
    isolated=s.factor(f.times(dot(w[0],w[0]),density).get((0,0,0),0))
    f.zero(shared+s.Rational(26925265567,183526049710080000),'the full weight retains its generated low-parent correlation')
    f.zero(isolated,'the high-only weight has a different first correction')
    delta=s.symbols('delta',positive=True)
    shapes=set().union(*(row.keys() for row in b3))
    f.need(all(max(map(abs,k))<s.Rational(64,3) for k in shapes),'the complete third jet fits n64')
    return {'datum':'(sin y,sin z,-sin x/2)+N(sin y,sin z,sin x)/4+cos(5x+2y+2z)(0,1,-1)/(10sqrt66)',
            'viscosity':'1/20','declared_original_gradient_bound':'1+sqrt2/4+1/10<2',
            'original_velocity_squared_frequency_max':33,'original_cutoff_squared':40,
            'pure_high_t5_coefficient_divided_by_a_delta':str(c5),
            'joint_three_high_t5_coefficient_divided_by_a_delta':str(c5-shared/(4*delta**2)),
            'shared_weight_correction_numerator':str(shared),
            'full_third_jet_modes':len(shapes),'full_pressure_mode_counts':[len(p),len(p1),len(p2),len(p11)],
            'scope':'complete exact NS jets; positive local raw high work, not positive full-diffusion excess or an arbitrary-history counterexample; local PDE transfer analytic'}


if __name__=='__main__':
    print(json.dumps({'low_slot_payment':exact_split_and_bank(),
                      'complete_high_return':complete_return()},indent=2,sort_keys=True))
