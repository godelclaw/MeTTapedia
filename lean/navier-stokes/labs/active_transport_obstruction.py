"""Exact algebra for the active remainder in a shear-generated NS history.

The large-amplitude, positive-viscosity family and integral limits use
uniform local NS estimates and rescaling, proved analytically separately.
"""
import json
from fractions import Fraction as Q
import sympy as sp
import pressure_history_source as f
import joint_cycle_first_return as rf
from joint_direction_pressure_defect import harmonic
from cyclic_pressure_history import velocity_time_jets
from joint_direction_pressure_defect import trace_pair

def require(ok,label):
    if not bool(ok):raise ArithmeticError(label)

def power(p,n):
    z={f.ORIGIN:f.QQ_I(1)}
    for _ in range(n):z=f.mul(z,p)
    return z

def at(poly,phases):
    require(all(c*c+s*s==1 for c,s in phases),'unit phase data')
    phases=[f.QQ_I(c)+f.II*f.QQ_I(s) for c,s in phases]
    z=sum((a*phases[0]**k[0]*phases[1]**k[1]*phases[2]**k[2] for k,a in poly.items()),f.ZERO)
    require(not z.y,'real exact point value')
    return Q(str(z.x))

def moving_reference_laws():
    B,C,P,G=[sp.Matrix(3,3,lambda i,j:sp.Symbol(prefix+str(i)+str(j),real=True))
             for prefix in ['B','C','P','gradf']]
    w=sp.Matrix(sp.symbols('w0:3',real=True));vv=sp.Matrix(sp.symbols('vn0:3',real=True))
    cf=sp.Matrix(sp.symbols('curlf0:3',real=True));delta=sp.symbols('delta',positive=True)
    m=sp.sqrt(w.dot(w)+delta);n=w/m;a=(n.T*B*n)[0];D=B-C
    same=lambda z,label:require(all(sp.simplify(v)==0 for v in z),label)
    same(n.jacobian(w)*(B*w)-B*n+a*n,'actual current-direction production')
    LD=-B*B-P+C*B
    same(LD+D*B+P,'reuse of the actual covector-gradient order')
    LN=B*n-a*n+vv
    same(LD*n+D*LN+P*n+a*(D*n)-D*vv,'pressure-generated projected law')
    same((-C*B)*n+C*LN+a*(C*n)-C*vv,'passive projected law')
    same((-C*B)*w+C*(B*w),'Ertel product has only the retained mixed diffusion source')
    noise_force=n.jacobian(w)*cf
    same(noise_force-cf/m+n*(w.dot(cf)/(w.dot(w)+delta)),'force curl retains its normalization correction')
    forced_chain=(-B*B-P+G+C*B)*n+D*n.jacobian(w)*(B*w+cf)+D*vv
    forced_expected=-P*n-a*(D*n)+D*vv+G*n+D*(cf/m-n*(w.dot(cf)/(w.dot(w)+delta)))
    same(forced_chain-forced_expected,'full forced chain rule retains gradient and curl residuals')
    return {'reuse':'CovectorParentHistory.passive_gradient_rate and impulse_gradient_rate',
        'passive_field':'L h_p=0,h_p(0)=u0; h_p need not be solenoidal',
        'fields':'C=grad h_p,D_p=B-C,s_p=D_p n,c_p=C n',
        'pressure_generated_law':'L s_p=-Hess(p)n-a s_p+D_p v_n-2nu sum(partial D_p)(partial n)',
        'passive_direction_law':'L c_p=-a c_p+C v_n-2nu sum(partial C)(partial n)',
        'mixed_covariance':'L(C omega)=-2nu sum(partial C)(partial omega)',
        'known_passive_payment':'E_hp_prime=-2nu||C||2^2;integral ||C||2^2<=E0/(2nu)',
        'unknown_conversion':'no original pointwise gradient bound on C is assumed',
        'counter_test':'pressure-free actual flow has h_p=u, hence s_p=0 identically',
        'full_coupled_counter_prefix':'integral ||s_p||2^4=O(A^-7/2); analytic pressure stability, not a full-history bound',
        'remaining_pair_input':'one original L_pair bounds integral (||s_p||2^4+||c_p||2^4) on EVERY prefix',
        'pair_gradient_cap':'Z0 exp{27 C_GN^4 L_pair/(2nu^3)+2sqrt(delta)H}',
        'forcing_filter':'additional grad(f)n+D_p[curl(f)/m-n(omega.curl(f))/m^2] cannot be dropped',
        'new_Lean_proof':False}

def check():
    U=[harmonic((0,1,0)),harmonic((0,0,1)),{}]
    B,w=f.jac(U),f.curl(U);jets,pressures=velocity_time_jets(U,0,4)
    V=jets[1];D=f.jac(V)
    f.equal(trace_pair(B,D),{},'linear relative pressure source vanishes')
    f.equal(trace_pair(D,D),{},'nonlinear relative pressure source vanishes')
    f.same_matrices(f.matmul(D,D),[[{} for _ in range(3)] for _ in range(3)],
                    'first generated gradient retains the nilpotent shear structure')
    n=[{1:z} for z in w];s1=rf.mv(rf.rm(D),n);aD=rf.dot(n,s1);R1=rf.outer(s1,n)
    fD=rf.vs(-1,[rf.mul(aD,z) for z in s1]);ellD=rf.vadd(s1,rf.vs(-1,[rf.mul(aD,z) for z in n]))
    cubic=rf.add(rf.dot(s1,fD),rf.pair(R1,rf.ma(rf.outer(fD,n),rf.outer(s1,ellD))))
    geometry=rf.scale(-2,rf.mul(rf.mul(aD,rf.dot(s1,s1)),rf.dot(n,n)))
    require(not rf.minus(cubic,geometry),'complete active cubic coefficient equals the compression term')
    cy,cz=harmonic((0,1,0),'cos'),harmonic((0,0,1),'cos');g=f.dot(w,w)
    f.equal(g,f.add(power(cy,2),power(cz,2)),'actual triangular vorticity magnitude')
    P=f.scale(2,f.mul(power(cy,6),f.mul(power(cz,4),g)))
    require(set(cubic)=={6},'only the claimed exact denominator power occurs')
    f.equal(cubic[6],P,'complete nonlinear remainder has the positive compression coefficient')
    require(rf.avg(P)==Q(205,512),'exact mean of the nonnegative numerator')
    n=[{1:z} for z in w];s=rf.mv(rf.rm(D),n)
    ds=[rf.dv(s,j,g) for j in range(3)];grad=rf.add(*(rf.dot(z,z) for z in ds))
    phase=[(Q(1),Q(0)),(Q(3,5),Q(4,5)),(Q(1),Q(0))];gp=at(g,phase)
    gradpoint=sum((at(z,phase)/(2+gp)**(k//2) for k,z in grad.items()),Q(0))
    require(gradpoint>0,'retained viscous gradient coefficient is genuinely nonzero')
    require(all(not p for p in pressures),'full canonical actual jets retain zero triangular pressure')
    expectedV=[f.scale(-1,f.mul(cy,harmonic((0,0,1)))),{},{}]
    for actual,expected in zip(V,expectedV):
        f.equal(actual,expected,'actual complete NS first nonlinear tangent')
    w2=f.curl(jets[2]);require(all(f.evaluate(z)==0 for z in w2),'exact zero-limit second curl derivative at the centre')
    w1=f.curl(V)
    gtt=2*sum(f.evaluate(z)**2 for z in w1)+2*sum(f.evaluate(a)*f.evaluate(b) for a,b in zip(w,w2))
    require(gtt==2,'actual centre squared-vorticity second derivative')
    eps,A=sp.symbols('eps A',positive=True);B0=sp.Matrix([[0,1,0],[0,0,1],[eps,0,0]])
    w0=sp.Matrix([-1,-eps,-1]);wt=B0*w0-eps*w0
    require(wt==sp.Matrix([0,eps**2-1,0]),'exact positive-viscosity centre curl tangent')
    gt=sp.expand(2*w0.dot(wt));require(sp.expand(gt-(2*eps-2*eps**3))==0,'initial centre squared-vorticity derivative')
    Mp=sp.sqrt(2*A*A+1);Tb=1/(sp.sqrt(2+eps*eps)+eps)
    require(sp.simplify((A/(Mp+1)).subs(A,1/eps)-Tb)==0,'original clocks match under amplitude/time rescaling')
    delta=(sp.sqrt(2+eps*eps)+eps)**2
    gapprox=2+eps*eps+gt*2*sp.sqrt(eps)+4*eps
    gap=sp.limit((gapprox-delta)/eps,eps,0,dir='+')
    require(sp.simplify(gap-(4-2*sp.sqrt(2)))==0 and gap>0,'the reached vorticity passes the default original regularizer')
    physicalB=sp.Matrix([[0,A,0],[0,0,A],[1,0,0]])
    require(sp.expand(physicalB.det()-A*A)==0,'unit-viscosity initial data are genuinely three dimensional')
    z=sp.symbols('z',nonnegative=True)
    require(sp.expand(3*z**4-4*z**3+1-(z-1)**2*(3*z*z+2*z+1))==0,
            'optimal scalar Young remainder is nonnegative')
    X,Y=sp.symbols('X Y',nonnegative=True)
    require(sp.expand(8*X*X+8*Y*Y-(2*X+2*Y)**2-4*(X-Y)**2)==0,
            'projected critical-cost bound retains the original heat term')
    return {'triangular_datum':'(sin y,sin z,0)',
        'full_nonlinear_cubic_coefficient':'2 cos(y)^6 cos(z)^4 [cos(y)^2+cos(z)^2]/[2+cos(y)^2+cos(z)^2]^3',
        'numerator_mean':'205/512','cubic_mean_lower_bound':'205/32768',
        'gradient_point_value':str(gradpoint),'pressure_removed':False,
        'physical_family':{'initial_data':'(A sin y,A sin z,sin x)','nu':1,'H':1,
                           'M0':'sqrt(2A^2+1)','T0':'1/(sqrt(2A^2+1)+1)',
                           'delta':'(sqrt(2A^2+1)+1)^2','prefix':'2 A^(-3/2)',
                           'new_original_discount':'8sqrt(2A^2+1)+3'},
        'analytic_limits':{'integrated_beta_remainder':'4 C3, C3>=205/32768>0',
                           'retained_integrated_dissipation':'O(A^-1/2), positive and tends to zero',
                           'centre_g_minus_delta':'(4-2sqrt(2))A+O(sqrt(A))>0 for large A'},
        'free_B_R_zero_price_refuted':'at the displayed original discount and default regularizer, every fraction below one fails, including datum-dependent fractions',
        'finite_original_B_R_refuted':False,'known_negative_bank_release_retained':True,
        'different_original_discount_or_regularizer_refuted':False,
        'higher_datum_threshold_refuted':False,'arbitrary_data_regularity':'OPEN','new_Lean_proof':False,
        'conditional_continuation':{
            'observation':'J_s=||D n||_2^2',
            'known_energy_price':'integral J_s<=2E0/nu',
            'remaining_critical_input':'one original L_s bounds integral J_s^2 before EVERY same-datum prefix',
            'enstrophy_rate':'Z_prime+nu Pal<=[27 C_GN^4/(16nu^3) ||Bn||_2^4+2sqrt(delta)] Z',
            'projected_integral_bound':'integral ||Bn||_2^4<=8 L_s+8 H Z0^2',
            'gradient_cap':'Z0 exp{[27 C_GN^4/(16nu^3)](8 L_s+8 H Z0^2)+2sqrt(delta)H}',
            'status':'analytic reduction to existing order-one consumers, not an original-data estimate'}}

if __name__=='__main__':
    result=check();result['moving_reference']=moving_reference_laws()
    print(json.dumps(result,indent=2,sort_keys=True))
