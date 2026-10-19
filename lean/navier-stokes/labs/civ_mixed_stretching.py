"""Exact physical-volume mixed-stretching fixtures; not NS histories."""
import json
from functools import lru_cache
import sympy as s

x,y,z,q = s.symbols('x y z q', real=True)
xyz=(x,y,z)
rho=s.Rational(1,2)
radius_sq=x*x+y*y+z*z
transition=(radius_sq-rho*rho)/(1-rho*rho)
chi=s.expand((1-transition)**3*(1+3*transition+6*transition**2))
S=s.diag(1,-1,1)

def zero(v):
    return all(s.expand(t)==0 for t in v) if isinstance(v,s.MatrixBase) else s.expand(v)==0

def curl(v):
    return s.Matrix([s.diff(v[2],y)-s.diff(v[1],z),s.diff(v[0],z)-s.diff(v[2],x),
                     s.diff(v[1],x)-s.diff(v[0],y)])

@lru_cache(None)
def moment(a,b,c,R):
    if a%2 or b%2 or c%2:return s.Integer(0)
    A,B,C=(s.Rational(t,2) for t in (a,b,c))
    return s.simplify(R**(a+b+c+3)*s.gamma(A+s.Rational(1,2))*s.gamma(B+s.Rational(1,2))
                      *s.gamma(C+s.Rational(1,2))/s.gamma(A+B+C+s.Rational(5,2))/s.pi)

def ball_integral(expr,R):
    return s.factor(sum(coef*moment(*powers,R) for powers,coef in s.Poly(s.expand(expr),*xyz).terms()))

def physical_integral(inner,outer):
    return s.factor(ball_integral(inner,rho)+ball_integral(outer,1)-ball_integral(outer,rho))

profiles=[(q*z+z*z/2,1+z+q*z),(q*q*z+z**3/3,1+q+z)]
reports=[]
for i,(psi,c) in enumerate(profiles):
    a=-s.diff(psi,z)
    b=2*psi+2*q*s.diff(psi,q)
    for amp in (s.Integer(1),s.Rational(-3,2)):
        v=amp*s.Matrix([a*x-c*y,a*y+c*x,b]).subs(q,x*x+y*y)
        om=curl(v)
        H=curl(s.Matrix([0,0,v[2]]))
        DzH=H.diff(z)
        m=s.simplify((v+S*v.subs(y,-y))/2)
        swirl=s.simplify(v-m)
        assert zero(H-s.Matrix([s.diff(v[2],y),-s.diff(v[2],x),0]))
        assert zero((m.T*H)[0]) and zero((m.T*DzH)[0])
        assert zero((v.T*H)[0]-(swirl.T*H)[0])
        assert zero((v.T*DzH)[0]-(swirl.T*DzH)[0])
        I=s.expand(om[2]*(v.diff(z).T*H)[0])
        J1=s.expand(om[2]*(v.T*DzH)[0])
        J2=s.expand(s.diff(om[2],z)*(v.T*H)[0])
        B=s.expand(om[2]*(v.T*H)[0])
        assert zero(s.diff(B,z)-I-J1-J2)
        vals={'I':physical_integral(I,chi**2*I),
              'J1':physical_integral(J1,chi**2*J1),
              'J2':physical_integral(J2,chi**2*J2),
              'boundary':physical_integral(0,chi*s.diff(chi,z)*B)}
        assert s.factor(vals['I']+vals['J1']+vals['J2']+2*vals['boundary'])==0
        r=s.symbols('r',real=True)
        assert zero(I.subs({x:r,y:0})-s.diff(v[2],x).subs({x:r,y:0})
                    *om[0].subs({x:r,y:0})*om[2].subs({x:r,y:0}))
        reports.append({'profile':i,'amplitude':str(amp),
                        'exact_integrals_divided_by_pi':{k:str(v) for k,v in vals.items()},
                        'nonzero_mixed_integral':vals['I']!=0,
                        'nonzero_boundary':vals['boundary']!=0,
                        'omitted_boundary_identity_fails':vals['I']+vals['J1']+vals['J2']!=0})
# A physical kinematic mixed term with cancellation across the meridian.
# This refutes replacing integral(abs(I)) by abs(integral(I)).
vc=s.Matrix([-y*(1+z*z),x*(1+z*z),4*(x*x+y*y)])
oc=curl(vc)
Hc=curl(s.Matrix([0,0,vc[2]]))
Ic=s.factor(oc[2]*(vc.diff(z).T*Hc)[0])
assert zero(Ic+32*(x*x+y*y)*z*(1+z*z))
signed=physical_integral(Ic,chi**2*Ic)
assert signed==0
def upper_ball_integral(expr,R):
    total=0
    for powers,coef in s.Poly(s.expand(expr),*xyz).terms():
        a,b,c=powers
        if a%2 or b%2:continue
        A,B,C=(s.Rational(v,2) for v in powers)
        m=R**(a+b+c+3)*s.gamma(A+s.Rational(1,2))*s.gamma(B+s.Rational(1,2))*s.gamma(C+s.Rational(1,2))/(2*s.gamma(A+B+C+s.Rational(5,2))*s.pi)
        total+=coef*m
    return s.factor(total)
absolute=s.factor(-2*(upper_ball_integral(Ic,rho)+upper_ball_integral(chi**2*Ic,1)-upper_ball_integral(chi**2*Ic,rho)))
assert absolute>0
cancellation={'signed_integral_divided_by_pi':str(signed),'absolute_integral_divided_by_pi':str(absolute),'scope':'same smooth divergence-free axisymmetric kinematic field'}
assert any(d['nonzero_mixed_integral'] for d in reports)
assert any(d['omitted_boundary_identity_fails'] for d in reports)
report={'status':'pass','cases':len(reports),'actual_three_dimensional_volume':True,
        'moments_normalized_by':'pi','inner_radius':str(rho),'outer_radius':'1',
        'factor_two_boundary_checked':True,'same_swirl_pairings_checked':True,
        'kinematic_not_NS_histories':True,'cutoff':'radial C2, constant one on inner ball',
        'signed_vs_pointwise_absolute_counterexample':cancellation,'fixtures':reports}
print(json.dumps(report, indent=2))
