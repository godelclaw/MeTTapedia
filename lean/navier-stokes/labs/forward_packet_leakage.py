"""Forward-packet source concentration with genuine three-dimensional feedback.

General rational Fourier identities and independent finite fixtures are
checked exactly. Actual short-time NS transfer is analytic, not certified
here. No repeated cascade or original-data continuation payment is claimed.
"""
import json
from fractions import Fraction as Q
import sympy as s
import quartic_pressure_class as q

m,eps=s.symbols('m eps',positive=True)
X,Y,Z=s.symbols('X Y Z',nonzero=True)
phases=(X,Y,Z)
sin=lambda v:(v-1/v)/(2*s.I)
cos=lambda v:(v+1/v)/2


def need(ok,label):
    if not ok:
        raise ArithmeticError(label)


def zero(expr,label):
    need(s.cancel(s.expand(expr))==0,label)


def derivative(expr,j):
    return s.I*(m if j==0 else 1)*phases[j]*s.diff(expr,phases[j])


def laplacian(expr):
    return sum(derivative(derivative(expr,j),j) for j in range(3))


def coefficients(expr):
    """Extract Laurent coefficients without treating a rational phase as a constant."""
    result={}
    for term in s.Add.make_args(s.expand(expr)):
        term=s.factor_terms(term)
        scalar,monomial=term.as_independent(*phases,as_Add=False)
        powers={} if monomial==1 else monomial.as_powers_dict()
        need(set(powers)<=set(phases),'every phase factor is a Laurent monomial')
        key=tuple(powers.get(v,0) for v in phases)
        need(all(s.sympify(j).is_Integer for j in key),'integer Fourier powers')
        result[key]=result.get(key,0)+scalar
    return {k:s.cancel(c) for k,c in result.items() if s.cancel(c)!=0}


def mean(expr):
    return coefficients(expr).get((0,0,0),s.Integer(0))


def spectral_energy(fields,keys):
    return s.cancel(sum(c.get(k,0)*c.get(tuple(-j for j in k),0)
                        for c in fields for k in keys))


def data():
    u=s.Matrix([2*sin(X)*sin(Y)+eps*sin(Y),
                2*m*cos(X)*cos(Y)+eps*sin(Z),
                2*sin(X)*sin(Y)+eps*cos(X)])
    p=(cos(X**2)-m*m*cos(Y**2)+eps*(-2*sin(X)
        -2*m*m/(m*m+4)*sin(X)*cos(Y**2)
        +4/(m*m+2)*sin(X)*cos(Y)*cos(Z)))
    B=s.Matrix(3,3,lambda i,j:derivative(u[i],j))
    zero(s.trace(B),'the complete velocity is incompressible')
    zero(-laplacian(p)-s.trace(B*B),'the entire canonical pressure Poisson equation')
    zero(mean(p),'the pressure has zero mean')
    zero(derivative(p,2)+4*eps/(m*m+2)*sin(X)*cos(Y)*sin(Z),
         'the coupled pressure has an explicit nonzero z derivative')
    N=s.Matrix([s.expand(-sum(u[j]*derivative(u[i],j) for j in range(3))
                         -derivative(p,i)) for i in range(3)])
    return u,p,N


def independent_fixture(M,n,generic):
    f=q.f;e=Q(1,n)
    a=(-1,M,-1);b=(1,M,1)
    base=[f.add(q.mode((M,1,0),Q(a[j]),False),
                q.mode((M,-1,0),Q(b[j]),False)) for j in range(3)]
    V=[q.mode((0,1,0),Q(1),True),q.mode((0,0,1),Q(1),True),
       q.mode((M,0,0),Q(1),False)]
    u=q.vector_add(base,q.vector_scale(e,V));q.physical(u)
    p=q.pressure(u);N=q.source(u,p)
    actual=[u,[p],N]
    for observed,expected in zip(actual,generic):
        for row,want in zip(observed,expected):
            mapped={}
            for k,c in want.items():
                value=s.cancel(c.subs({m:M,eps:s.Rational(1,n)}))
                if value:
                    mapped[(M*k[0],k[1],k[2])]=value
            need(set(row)==set(mapped),'independent engines retain every Fourier output')
            for k,c in row.items():
                zero(s.Rational(str(c.x))+s.I*s.Rational(str(c.y))-mapped[k],
                     'generic and Gaussian-rational pressure/source coefficients agree')
    speed=f.dot(u,u)
    G=4*q.pair(p,f.adv(u,speed))
    g=-sum(q.pair(f.lap(a),b) for a,b in zip(u,N))
    need(g==Q(M,2*n*n),'literal actual enstrophy production')
    need(G==Q(2*M*(M*M+16),n*n*(M*M+4)),'literal actual quartic pressure production')
    A=128*M**5*n*n
    pal=sum(q.pair(f.lap(a),f.lap(a)) for a in u)
    D=-4*q.pair(speed,f.dot(u,[f.lap(a) for a in u]))
    need(A*g>pal and A*G>D,'both complete NS rates are positive at viscosity one')
    target={(2*M,0,0),(-2*M,0,0)}
    energy=lambda row:sum(q.pair(c,c) for c in row)
    retained=[{k:c for k,c in row.items() if k in target} for row in N]
    need(energy(retained)==2*M*M,'the forward packet retains its exact source')
    total=energy(N)
    return {'m':M,'n':n,'frequency_growth_squared':str(Q(4*M*M,M*M+1)),
            'outside_source_fraction':str((total-energy(retained))/total),
            'G4':str(G),'stretching':str(g),
            'amplitude_over_viscosity':str(A),'all_outputs':'PASS'}


def main():
    zero(mean(1)-1,'constant Fourier coefficient')
    zero(mean(X/X)-1,'cancelled Laurent coefficient')
    zero(mean(X**(-2)*Y**3),'nonzero frequency has zero mean')
    u,p,N=data()
    U=[coefficients(a) for a in u];P=[coefficients(p)];NN=[coefficients(a) for a in N]
    support=set().union(*(set(row) for row in NN))
    original=set().union(*(set(row) for row in U))
    target={(2,0,0),(-2,0,0)}
    need(not original&target,'the forward packet is absent initially')
    zero(spectral_energy(NN,target)-2*m*m,'the complete target source is independent of eps')
    for key in target:
        zero(NN[0].get(key,0),'no hidden horizontal target source')
        zero(NN[1].get(key,0),'no hidden transverse target source')
        zero(NN[2].get(key,0)-s.I*m*(1 if key[0]>0 else -1),
             'the complete forward source is minus 2m sin(2mx)e3')
    lapU=[coefficients(laplacian(a)) for a in u]
    g=s.cancel(-sum(a.get(k,0)*b.get(tuple(-j for j in k),0)
                    for a,b in zip(lapU,NN) for k in a))
    speed=sum(a*a for a in u)
    G=s.cancel(4*mean(p*sum(u[j]*derivative(speed,j) for j in range(3))))
    D=s.cancel(-4*mean(speed*sum(u[j]*laplacian(u[j]) for j in range(3))))
    pal=s.cancel(mean(sum(laplacian(a)**2 for a in u)))
    Cg=2*m*(m*m+16)/(m*m+4)
    zero(g-eps**2*m/2,'general exact positive stretching')
    zero(G-eps**2*Cg,'general exact positive quartic pressure')
    zero(mean(speed)-(m*m+2+3*eps**2/2),'complete finite original energy')
    for poly in [D,pal]:
        need(all(c>0 for c in s.Poly(poly,m,eps).coeffs()),
             'diffusion polynomials increase with eps on 0<=eps<=1')
    zero(27*m**6-2*pal.subs(eps,1)-(m*m-1)*(25*m**4+16*m*m+6),
         'uniform palinstrophy bound for m>=1')
    zero(397*m**6-2*D.subs(eps,1)-(m*m-1)*(379*m**4+327*m*m+158),
         'uniform full quartic diffusion bound for m>=1')
    zero(Cg-2*m-24*m/(m*m+4),'strict lower pressure coefficient')
    outside=spectral_energy(NN,support-target)
    born=spectral_energy(NN,support-target-original)
    numerator=(m**8+10*m**6+54*m**4+92*m*m+16
               +eps**2*(m**6+8*m**4+20*m*m+16))
    zero(outside-eps**2*numerator/(4*(m*m+2)*(m*m+4)),
         'complete source leakage has the quoted exact formula')
    zero(spectral_energy(NN,support&original)-eps**2*m*m*(eps**2+4)/4,
         'parent returns are retained rather than silently discarded')
    zero(outside-born-spectral_energy(NN,support&original),'all output roles partition exactly')
    leakage=s.cancel(outside/(2*m*m+outside))
    need(s.limit(leakage.subs(eps,m**(-2)),m,s.oo)==0,
         'source leakage vanishes even as the frequency growth tends to two')
    need(s.limit(4*m*m/(m*m+1),m,s.oo)==4,'near-doubling frequency ratio')
    fixtures=[independent_fixture(M,n,[U,P,NN]) for M,n in [(1,2),(2,3),(4,16),(8,64)]]
    print(json.dumps({'general_symbolic_algebra':'PASS','independent_fixtures':fixtures,
        'G4':str(s.factor(G)),'stretching':str(s.factor(g)),
        'D4':str(s.factor(D)),'palinstrophy':str(s.factor(pal)),
        'target_source_energy':'2*m^2','outside_source_energy':str(s.factor(outside)),
        'newborn_outside_source_energy':str(s.factor(born)),
        'positive_viscosity_choice':'eps=1/n, amplitude=128*nu*m^5*n^2',
        'actual_time_transfer':'analytic local NS, not certified here',
        'repeated_cascade_constructed':False,'high_record_original_Z_reached':False,
        'original_data_payment_refuted':False,'new_Lean':False},indent=2,sort_keys=True))


if __name__=='__main__':
    main()
