"""Actual pressure-driven direction renewal and its separated-source bank.

Finite coefficients and tensor identities are exact. Local NS histories,
uniform family laws and kernel estimates are analytic in README.md.
The arbitrary-data renewal payment remains open.
"""
from fractions import Fraction as Q
import json
import math
import sympy as s

from current_spectrum_renewal import lap,moment,nonlinear,require,zero
from cyclic_pressure_history import seed,velocity_time_jets
from caloric_tangent_projection import normalize
from solenoidal_geometric_cost import add,cross,eqv,f,harmonic,pm,scale
from helicity_renewal import modes,coefficient,coefficient_inner


def strain(u):
    B=f.jac(u)
    return [[f.scale(Q(1,2),f.add(B[i][j],B[j][i])) for j in range(3)] for i in range(3)]


def vm(v):return s.Matrix([s.Rational(f.evaluate(z)) for z in v])
def mm(M):return s.Matrix([[s.Rational(f.evaluate(z)) for z in r] for r in M])


def odd_power(m):
    n=2*m+1
    return f.add(*(f.scale(Q((-1)**(m-j)*math.comb(n,j),2**(2*m)),harmonic((n-2*j,0,0))) for j in range(m+1)))


def full_record(m,phase,nu=Q(1,2)):
    U=normalize(seed(Q(1)));W=[{},odd_power(m),{}]
    u=add(U,scale(phase,W))
    jets,p=velocity_time_jets(u,nu,2)
    B=f.jac(u);S=strain(u);St=strain(jets[1]);w=f.curl(u)
    w0=vm(w);w1=vm(f.curl(jets[1]));w2=vm(f.curl(jets[2]))
    omega=s.sqrt(w0.dot(w0));xi=w0/omega
    P=s.eye(3)-xi*xi.T;S0=mm(S);alpha=(xi.T*S0*xi)[0]
    q=P*S0*xi;xit=P*w1/omega
    qt=-(xit*xi.T+xi*xit.T)*S0*xi+P*mm(St)*xi+P*S0*xit
    xitt=P*w2/omega-2*(xi.dot(w1)/omega)*xit-xi*xit.dot(xit)
    lam=2*sum(s.Rational((-1)**(m-j)*math.comb(2*m+1,j),2**(2*m))*(2*m+1-2*j)/(1+(2*m+1-2*j)**2) for j in range(m+1))
    for z in q:zero(z,'exact initial direction-eigenvector alignment')
    for z in xit:zero(z,'actual initial direction rate is zero')
    zero(alpha-1,'the common initial eigenvalue stretches positively')
    require(s.simplify((xi.dot(w1))-(1-s.Rational(nu))*s.sqrt(3))==0,'actual local vorticity increases at nu<1')
    H=mm(f.hess(p[0]));expected=phase*s.diag(lam,-lam,0)
    for z in H-expected:zero(z,'the full actual pressure Hessian has the uniform phase law')
    target=phase*lam*s.Matrix([1,-1,0])/s.sqrt(3)
    for z in qt-target:zero(z,'pressure creates opposite actual tangential-strain directions')
    for z in xitt-target:zero(z,'full second vorticity jet gives the actual direction turn')
    D=W[1]
    for order in range(2*m+1):
        zero(f.evaluate(D),'the hidden phase leaves every claimed core velocity jet unchanged')
        D=f.diff(D,0)
    zero(2*s.Rational(pm.mean(f.dot(u,jets[1])))+2*s.Rational(nu)*moment(u,2),'full unforced kinetic energy decreases')
    zero(s.Rational(pm.mean(f.dot(w,f.matvec(S,w)))),
         'initial global vortex stretching is zero;the actual turns are not a positive global stretching invoice')
    if m==3 and phase==1:
        Sw=f.matvec(S,w);wt=f.curl(jets[1]);C=cross(w,Sw)
        Ct=add(cross(wt,Sw),cross(w,f.matvec(St,w)),cross(w,f.matvec(S,wt)))
        lhs=add(Ct,[f.adv(u,z) for z in C],scale(-nu,lap(C)))
        terms=[]
        for j in range(3):
            dw=[f.diff(z,j) for z in w]
            dS=[[f.diff(z,j) for z in r] for r in S]
            terms.extend([cross(dw,f.matvec(dS,w)),cross(dw,f.matvec(S,dw)),cross(w,f.matvec(dS,dw))])
        rhs=add(scale(-1,cross(w,f.matvec(f.hess(p[0]),w))),scale(-2*nu,add(*terms)))
        eqv(lhs,rhs,'the complete polynomial direction-torque law retains pressure and every viscous commutator')
    return dict(m=m,phase=phase,lambda_m=str(lam),nu=str(nu),core_alpha=str(alpha),core_q='0',core_xi_rate='0',sqrt3_q_rate=[str(s.simplify(s.sqrt(3)*z)) for z in qt],sqrt3_xi_second=[str(s.simplify(s.sqrt(3)*z)) for z in xitt],pressure_modes=[len(z) for z in p],velocity_time_jet_modes=[len(modes(z)) for z in jets]),u


def physical_covariant_law():
    a,b,c,h,j=s.symbols('a b c h j',real=True)
    S=s.Matrix([[a,c,h],[c,b,j],[h,j,-a-b]])
    xi=s.Matrix([0,0,1]);P=s.eye(3)-xi*xi.T
    alpha=(xi.T*S*xi)[0];q=P*S*xi
    d=s.Matrix([*s.symbols('d1 d2',real=True),0]);v=q+d
    nu,om=s.symbols('nu magnitude',positive=True)
    O=s.Matrix([[0,-om/2,0],[om/2,0,0],[0,0,0]])
    K=s.Matrix(3,3,s.symbols('K0:9',real=True))
    H=s.Matrix(3,3,s.symbols('H0:9',real=True))
    St=-S*S-O*O-H+nu*K
    qt=-(v*xi.T+xi*v.T)*S*xi+P*St*xi+P*S*v
    expected=-2*alpha*q-xi*q.dot(v)+P*(S-alpha*s.eye(3))*d-P*H*xi+nu*P*K*xi
    for z in qt-expected:zero(z,'the complete tangential-strain law retains the moving direction')
    zero(q.dot(qt)+2*alpha*q.dot(q)-q.dot(P*(S-alpha*s.eye(3))*d-P*H*xi+nu*P*K*xi),
         'positive stretching damps the perpendicular component while all physical sources remain')
    T=s.Matrix(3,3,s.symbols('F0:9',real=True))
    forcing=s.Matrix([*s.symbols('fc1 fc2',real=True),0])
    vf=v+forcing
    forced=-(vf*xi.T+xi*vf.T)*S*xi+P*(St+T)*xi+P*S*vf
    residual=P*T*xi+P*(S-alpha*s.eye(3))*forcing
    for z in P*(forced-qt)-residual:zero(z,'an altered momentum equation adds its exact strain and curl residual')
    return {'classical_input':'Galanti-Gibbon-Heritage alignment dynamics;material stretching already certified in LocalMaterialStretching;no novelty claimed for those identities',
            'actual_law':'P D_t q=-2alpha q-P Hess(p)xi+nu P(Delta S)xi+P(S-alpha I)d',
            'definitions':'xi=omega/|omega|,P=I-xi xi^T,alpha=xi.Sxi,q=P Sxi,d=nu P[Delta xi+2(gradlog|omega|.grad)xi];D_t xi=q+d',
            'full_unprojected_law':'D_t q=-2alpha q-xi[q.(q+d)]-P Hess(p)xi+nu P(Delta S)xi+P(S-alpha I)d',
            'positive_mechanism':'with zero pressure/viscous input,positive alpha damps |q| at rate2alpha;this does not assert the physical input is zero',
            'polynomial_law':'(D_t-nu Delta)C=-omega cross Hess(p)omega-2nu sum_j[(partial_jomega)cross((partial_jS)omega)+(partial_jomega)cross(S partial_jomega)+omega cross((partial_jS)partial_jomega)],C=omega cross Somega',
            'forced_residual':'P symgrad(f)xi+P(S-alpha I)P curl(f)/|omega| in the covariant q law;f=tildeN-N for an altered averaged equation',
            'trust':'tensor identities exact;general physical PDE laws analytic;xi requires nonzero vorticity,the polynomial C law does not'}


def phase_family():
    rows=[]
    for m in (3,4,5):
        nu={3:Q(1,2),4:Q(1),5:Q(2)}[m]
        plus,u=full_record(m,1,nu);minus,v=full_record(m,-1,nu)
        require(modes(u)==modes(v),'the phase pair retains the same modes')
        for k in modes(u):
            require(coefficient_inner(coefficient(u,k),coefficient(u,k))==coefficient_inner(coefficient(v,k),coefficient(v,k)),
                    'every full initial modal energy agrees')
        rows.extend([plus,minus])
        if m==3:
            doubled=[{tuple(2*j for j in k):2*c for k,c in row.items()} for row in u]
            expected=[{tuple(2*j for j in k):8*c for k,c in row.items()} for row in nonlinear(u)]
            eqv(nonlinear(doubled),expected,'fixed-torus doubling retains the complete physical nonlinearity')
    lam=s.Integer(1)
    recurrence=[]
    for m in range(9):
        n=2*m+1
        if m:lam*=s.Rational(n*(n-1),n*n+1)
        direct=2*sum(s.Rational((-1)**(m-j)*math.comb(n,j),2**(2*m))*(n-2*j)/(1+(n-2*j)**2) for j in range(m+1))
        zero(lam-direct,'the uniform positive Laplace-transform pressure coefficient')
        require(lam>0,'every checked family member has strictly nonzero pressure torque')
        recurrence.append(str(lam))
    return {'complete_fixtures':rows,'coefficient_checks':recurrence,
            'uniform_actual_data':'u0=A[U+-epsilon W_m],U=(sin y,sin z,sin x),W_m=(0,sin^(2m+1)x,0),m>=3,A>0,epsilon>0,nu>0',
            'uniform_pressure':'Hess(p)(0)=+-A^2 epsilon lambda_m diag(1,-1,0),lambda_0=1,lambda_m=[(2m+1)(2m)/((2m+1)^2+1)]lambda_(m-1)>0',
            'actual_birth':'q(0,0)=0,xi_t(0,0)=0,q_t(0,0)=xi_tt(0,0)=+-A^2 epsilon lambda_m(1,-1,0)/sqrt(3)',
            'what_agrees':'both signs have the same full initial modal energies and the same velocity jets through order2m at the core;their pressure Hessians and later turns differ',
            'amplification':'alpha(0,0)=A and partial_t|omega|(0,0)=sqrt(3)A(A-nu)>0 for A>nu;kinetic energy decreases',
            'doubling_filter':'u_2=2u(2x,4t) keeps full NS;the tangential strain scales4 and its time rate16;the phase family is not a strict reduction of arbitrary histories',
            'scope':'for each datum,local smooth NS existence and the strict nonzero jets give actual forward direction renewal;no common time over all m,A,epsilon is asserted;not an infinite or arbitrary-history payment'}


def whole_space_quadrupole():
    x,y,z=s.symbols('x y z',real=True);coords=(x,y,z)
    r=s.sqrt(x*x+y*y+z*z)
    s0=s.symbols('s',positive=True);F=s.Function('F')
    U=s.Matrix([-z*F(x*x+y*y+z*z),0,x*F(x*x+y*y+z*z)])
    B=U.jacobian(coords)
    zero(s.trace(B),'a radial compact swirl is genuinely incompressible')
    source=-2*F(s0)**2-4*(x*x+z*z)*F(s0)*s.diff(F(s0),s0)
    zero(s.trace(B*B)-source.subs(s0,x*x+y*y+z*z),'the actual pressure source has only spherical orders0and2')
    aa,bb=s.symbols('axial_strain axial_vorticity',positive=True)
    A=s.Matrix([[-aa/2,-bb/2,0],[bb/2,-aa/2,0],[0,0,aa]])
    X=s.Matrix(coords);potential=-X.cross(A*X)/3
    curlpot=s.Matrix([s.diff(potential[2],y)-s.diff(potential[1],z),
                      s.diff(potential[0],z)-s.diff(potential[2],x),
                      s.diff(potential[1],x)-s.diff(potential[0],y)])
    for z0 in curlpot-A*X:zero(z0,'the compact vector-potential construction has the exact affine solenoidal core')
    zero(s.trace(A),'the core strain and solid rotation are incompressible')
    mass=s.symbols('M',positive=True)
    G=1/(4*s.pi*r)
    exterior=-mass*s.diff(G,y,2)
    H=s.hessian(exterior,coords)
    rows=[]
    for sign in (-1,1):
        val=s.simplify(H.subs({x:sign*3,y:0,z:4}))
        zero(val[0,2]-sign*45*mass/(78125*s.pi),'the exact separated-parent pressure rotates the core with the claimed sign')
        zero(val[1,2],'the other tangent component vanishes by symmetry')
        zero(s.trace(val),'the actual exterior parent pressure is harmonic at the core')
        rows.append({'parent_center':[sign*3,0,4],'Hessian_xz_at_core':str(val[0,2]),'tangent_birth_x':str(-val[0,2])})
    return {'compact_parent':'W(y)=phi(|y|)(-y3,0,y1),phi smooth radial,supported in B1;M=integral phi^2 y1^2=E_parent/2>0',
            'reused_exact_exterior_pressure':'p_W(x)=-M partial_22[1/(4pi|x|)] for |x|>1;not merely a leading far-field asymptotic',
            'actual_pair':rows,
            'core':'curl[chi(x)*(-x cross (A x))/3],chi radial,one near0,supported in B1;A has positive axial strain and solid rotation about e3',
            'what_agrees':'the two full R3 data coincide on a whole core neighborhood and have equal integer Sobolev quadratic energies;disjoint initial supports remove cross stresses',
            'scope':'genuine compact smooth solenoidal initial data;local existence and nonzero q_t give actual unforced forward turns;exterior multipole and interval arguments analytic,not new Lean certification'}


def separated_source_bank():
    # Reuse PressureBoundaryResponse.abs_pressureKernel_le and
    # interval_pressure_history_le:the sharp constant is6/pi.
    E0,H,t,delta=s.symbols('E0 H t delta',positive=True)
    cost=(6/s.pi)*E0/delta**5
    bank=cost*(H-t)
    zero(s.diff(bank,t)+cost,'one original nonnegative bank pays every separated pressure input over the whole horizon')
    return {'reused_certified_kernel':'PressureBoundaryResponse.abs_pressureKernel_le and interval_pressure_history_le;physical pressure identification remains analytic','whole_space_bound':'||Hess(p_far)(t,x)||op<=6 E0/(pi delta^5)',
            'stress_partition':'p_far=partial_ij G*(chi_t u_i u_j),0<=chi_t<=1;chi_t is independent of observation x and its stress support stays distance>=delta from x',
            'complete_original_input_payment':'integral_0^S ||P Hess(p_far)xi||dt<=6 E0H/(pi delta^5) for every actual prefix S<=H',
            'nonnegative_bank':'B_far(t)=6 E0(H-t)/(pi delta^5)>=0;its derivative pays the actual input without a future norm or stock reset',
            'periodic_version':'replace6/(pi delta^5) by the finite off-diagonal fourth-derivative norm of the periodic Green kernel;the same original E0H payment applies',
            'response_scope':'the covariant far response obeys D_t^xi q_far+2alpha q_far=-P Hess(p_far)xi;the bank pays its zero-initial response on positive-alpha histories;negative-alpha amplification and every inherited response must be retained',
            'unpaid':'near-pressure torque and the full signed viscous sources;shrinking separation has no uniform logarithmic gain from this estimate'}


def actual_scaling_filter():
    nu,ell,E,Z,T=s.symbols('nu ell E Z T',positive=True)
    energy=nu**2*ell*E;enstrophy=nu**2*Z/ell;duration=ell**2*T/nu
    zero(energy*enstrophy/nu**4-E*Z,'the full original critical resource does not disappear under pulse scaling')
    zero(energy.subs(ell,ell/2)-energy/2,'actual scaled pulse energy tends to zero with its length')
    zero(duration.subs(ell,ell/2)-duration/4,'the corresponding actual viscous time also tends to zero')
    h,Eref,delta0,c=s.symbols('h Eref delta0 c',positive=True)
    input_price=nu**2/ell**4*c*(ell**2*h/nu)
    original_envelope=(nu**2*ell*Eref)*(ell**2*h/nu)/(ell*delta0)**5
    zero(input_price/original_envelope-c*delta0**5/Eref,
         'actual pressure renewal and the original source bank have the same critical scaling')
    gamma,L=s.symbols('gamma L',positive=True)
    require(s.limit(L**(-gamma),L,s.oo)==0,
            'a uniform extra inverse-logarithmic gain is incompatible with the nonzero actual scaled input')
    return {'actual_transformation':'u_(nu,ell)(t,x)=(nu/ell)u_(1,1)(nu t/ell^2,x/ell)',
            'physical_consequence':'one fixed nonzero direction turn occurs on each scaled actual local NS history with energy nu^2 ell E_ref and duration ell^2 T_ref/nu',
            'resource_retained':'initial enstrophy=nu^2 Z_ref/ell,so E0Z0/nu^4 stays fixed and higher initial resources are not free',
            'refuted_uniform_estimate':'no universal replacement of C E0H/delta^5 by C E0H/[delta^5|log(delta)|^gamma],gamma>0,over all actual scaled data/prefixes;the exact separated parent gives a nonzero scale-invariant ratio',
            'counter_scope':'no uniform positive kinetic-energy toll for a fixed angular turn across scales;these are different actual initial data,not a concatenated infinite history or an unforced singularity',
            'averaged_filter':'the q law uses the exact gradient and vorticity evolution;altered quadratic dynamics leave the displayed symgrad/curl residual,even when their kinetic energy work is zero'}


def main():
    output={'physical_alignment_law':physical_covariant_law(),'actual_phase_family':phase_family(),
            'whole_space_parent':whole_space_quadrupole(),'separated_pressure_payment':separated_source_bank(),
            'actual_scaling_and_forcing':actual_scaling_filter(),
            'status':'positive stretching damps tangential strain,but actual unforced parents regenerate it through pressure;fixed-separation input paid;near-parent and full arbitrary-history payment OPEN;RS unproved;global R3/T3 goal OPEN'}
    print(json.dumps(output,indent=2,sort_keys=True))


if __name__=='__main__':main()
