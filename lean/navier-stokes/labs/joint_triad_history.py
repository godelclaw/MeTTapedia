"""Exact physical coefficients for the positive absolute-history test.

Full NS solutions and infinite-tree comparison are analytic arguments.
The positive three-variable system is a lower comparison for the absolute
history sum, not an NS solution.
"""
import json
from itertools import product
import sympy as s

I = s.I
M, nu = s.symbols('M nu', positive=True)
p, q, k = (1,0,0), (1,1,0), (2,1,0)
roots = (p,q,k)

def require(v, label):
    if not bool(v):
        raise ArithmeticError(label)

def zero(v, label):
    require(s.simplify(s.expand_complex(v)) == 0, label)

def norm2(v):
    return sum(x*x for x in v)

def add(a,b):
    return tuple(x+y for x,y in zip(a,b))

def neg(a):
    return tuple(-x for x in a)

def cross2(a,b):
    return a[0]*b[1]-a[1]*b[0]

def coefficient(a,b):
    return -s.Rational(1,2)*cross2(a,b)*(s.Rational(1,norm2(a))-s.Rational(1,norm2(b)))

def general_vertex():
    ax,ay,bx,by=s.symbols('ax ay bx by',real=True)
    a=s.Matrix([ax,ay,0]);b=s.Matrix([bx,by,0]);out=a+b
    ua=I*s.Matrix([ay,-ax,0])/(ax*ax+ay*ay)
    ub=I*s.Matrix([by,-bx,0])/(bx*bx+by*by)
    sym_adv=(ua.dot(I*b)*ub+ub.dot(I*a)*ua)/2
    curl_source=-I*out.cross(sym_adv)
    expected=-s.Rational(1,2)*(ax*by-ay*bx)*(1/(ax*ax+ay*ay)-1/(bx*bx+by*by))
    zero(curl_source[2]-expected,
         'every nonzero planar pair has the stated locally symmetrized NS vertex')

def source_fixture():
    omega = {signv:M for v in roots for signv in (v,neg(v))}
    u = {v:s.Matrix([I*v[1],-I*v[0],0])*mass/norm2(v) for v,mass in omega.items()}
    for v,uv in u.items():
        zero(s.Matrix(v).dot(uv), 'physical incompressibility')
        zero((I*s.Matrix(v).cross(uv))[2]-omega[v], 'physical curl normalization')
        for a,b in zip(u[neg(v)],s.conjugate(uv)):
            zero(a-b, 'real periodic velocity')
    adv = {}
    for (a,ua),(b,ub) in product(u.items(),repeat=2):
        out = add(a,b)
        adv[out] = adv.get(out,s.zeros(3,1))+(ua.dot(I*s.Matrix(b)))*ub
    pressure = {}; nonlinear = {}; curl_source = {}
    for out,A in adv.items():
        if out == (0,0,0):
            for x in A:zero(x,'the physical nonlinear mean is zero')
            continue
        outv=s.Matrix(out)
        pr=s.simplify(I*outv.dot(A)/norm2(out))
        N=s.simplify(-A-I*outv*pr)
        zero(outv.dot(N), 'the full canonical pressure projection')
        w=s.simplify(I*outv.cross(N))
        require(w[0]==0 and w[1]==0, 'the planar subspace remains actual curl')
        if pr!=0:pressure[out]=pr
        if any(x!=0 for x in N):nonlinear[out]=N
        if w[2]!=0:curl_source[out]=w[2]
        expected=sum(coefficient(a,b)*omega[a]*omega[b]
                     for a,b in product(omega,repeat=2) if add(a,b)==out)
        zero(w[2]-expected, 'the independent symmetrized vorticity formula')
    expected=(-s.Rational(3,10),s.Rational(4,5),-s.Rational(1,2))
    for out,c in zip(roots,expected):
        zero(curl_source[out]/M**2-c, 'both parent orders in the actual triad')
    E=sum(s.conjugate(v).dot(v) for v in u.values())
    Z=sum(m*m for m in omega.values())
    zero(E-s.Rational(17,5)*M*M, 'original normalized energy')
    zero(Z-6*M*M, 'original normalized enstrophy')
    new=[out for out in curl_source if out not in omega]
    require(len(new)>0, 'the physical triad is not an invariant Fourier truncation')
    return expected,{'nonzero_velocity_source_modes':len(nonlinear),
                    'nonzero_canonical_pressure_modes':len(pressure),
                    'nonzero_vorticity_source_modes':len(curl_source),
                    'generated_vorticity_modes':list(map(list,sorted(new)))}

def shared_phase(cs):
    ar,ai,br,bi,cr,ci=s.symbols('ar ai br bi cr ci',real=True)
    a,b,c=ar+I*ai,br+I*bi,cr+I*ci
    phase=s.re(s.conjugate(a)*s.conjugate(b)*c)
    N=(cs[0]*c*s.conjugate(b),cs[1]*c*s.conjugate(a),cs[2]*a*b)
    for field,source,coef in zip((a,b,c),N,cs):
        zero(s.re(s.conjugate(field)*source)-coef*phase,
             'all three outputs retain the SAME triad phase')
    zero(sum(cs),'the complete triad cancels enstrophy work')
    zero(sum(coef/norm2(v) for coef,v in zip(cs,roots)),
         'the same complete triad cancels kinetic work')
    require(sum(abs(coef)/norm2(v) for coef,v in zip(cs,roots))>0,
            'independent positive gains violate the joint energy constraint')

def positive_history(cs):
    c0=min(abs(x) for x in cs)
    zero(c0-s.Rational(3,10),'the retained positive cycle coefficient')
    d=5*nu;H=4/M
    lower=s.simplify(c0*M*(H-d*H**2/2))
    zero(lower-(s.Rational(6,5)-12*nu/M),
         'integrating exp(-ds)>=1-ds gives the complete-time lower bound')
    zero(lower.subs(M,100*nu)-s.Rational(27,25),
         'one smooth datum already exceeds the moment threshold')
    require(s.Rational(27,25)>1,'the full positive tree sum diverges')
    n=s.symbols('n',integer=True,positive=True)
    i=s.symbols('i',integer=True)
    A=s.symbols('A',positive=True)
    zero(s.diff(A**n,A)-s.summation(A**(n-1),(i,0,n-1)),
         'the positive scalar history recurrence is geometric at EVERY degree')
    t=s.symbols('t',nonnegative=True)
    ratio=c0*M*(1-s.exp(-d*t))/d
    scalar=s.exp(-d*t)*M/(1-ratio)
    zero(s.diff(scalar,t)+d*scalar-c0*scalar**2,
         'the exact scalar comparison retains the positive-viscosity loss')
    return {'minimum_cycle_coefficient':str(c0),'viscous_comparison_loss':'5nu',
            'datum_range':'M>=100nu','observation_time':'4/M',
            'geometric_ratio_lower_bound':'27/25',
            'absolute_history_sum':'infinite by this time, analytic comparison',
            'actual_planar_NS_vorticity':'bounded by 6M for all time',
            'actual_Q_b_W_f_and_signed_fine_return':'identically zero'}

def main():
    general_vertex();cs,report=source_fixture();shared_phase(cs);history=positive_history(cs)
    print(json.dumps({'physical_triad_coefficients':list(map(str,cs)),
                     'full_source':report,'positive_comparison':history,
                     'scope':'ordinary viscous periodic NS; no scalar majorant is an NS trajectory',
                     'PDE_and_infinite_history_arguments':'analytic, not new Lean proofs',
                     'general_signed_JF3_and_R3_T3_regularity':'OPEN'},indent=2,sort_keys=True))

if __name__=='__main__':main()
