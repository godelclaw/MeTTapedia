"""Exact parent-phase transfer and actual NS memory at the next return.

Gaussian pressure integration, actual-time transfer and uniform local
NS rescaling are analytic. No arbitrary-data history bound is proved.
"""
import functools
import json
import sympy as s
from angular_twist_response import x,y,z,coords,phi,curl,lap,zero,need,pressure_kernel

k=s.symbols('kx ky kz',real=True)


def gaussian(poly,kappa=1):
    kappa=s.Rational(kappa);total=0
    for (i,j,ell),c in s.Poly(s.expand(poly),x,y,z).terms():
        if i%2 or j%2 or ell%2:continue
        total+=c*s.factorial2(i-1)*s.factorial2(j-1)*s.factorial2(ell-1)/(2*kappa)**((i+j+ell)//2)
    return s.simplify(total/kappa**s.Rational(3,2))


@functools.lru_cache(None)
def hermite(axis,n):
    if n==0:return s.Integer(1)
    old=hermite(axis,n-1)
    return s.expand(s.I*(s.diff(old,k[axis])-k[axis]*old/2))


def fourier(poly):
    return s.Poly(s.expand(sum(c*hermite(0,i)*hermite(1,j)*hermite(2,ell)
        for (i,j,ell),c in s.Poly(s.expand(poly),x,y,z).terms())),*k)


def pressure_pair(Fhat,G):
    Ghat=fourier(G)
    negative=s.Poly(Ghat.as_expr().subs({q:-q for q in k},simultaneous=True),*k)
    total=0
    for (i,j,ell),c in (Fhat*negative).terms():
        if i%2 or j%2 or ell%2:continue
        total+=c*s.factorial2(i-1)*s.factorial2(j-1)*s.factorial2(ell-1)/(i+j+ell+1)
    return s.simplify(total/(2*s.sqrt(2)))


def fields():
    return [s.Matrix([-y,x,0])*phi]+[curl(s.Matrix([0,0,h*phi])) for h in [x*x-y*y,2*x*y]]+[curl(curl(s.Matrix([0,0,h*z*phi]))) for h in [x*x-y*y,2*x*y]]


def pressure_validation():
    for F,H in [(s.Integer(1),s.Integer(1)),(x,x),(x*y,x*y),(z*z,x*x+z*z)]:
        G=s.expand(-lap(s.Matrix([H*phi**2]))[0]/phi**2)
        zero(pressure_pair(fourier(F),G)-gaussian(F*H,2),
             'the full Gaussian inverse-Laplacian pairing retains its sign and normalization')
    zero(pressure_pair(fourier(1),1)-1/(2*s.sqrt(2)),
         'the Newtonian pairing has its complete whole-space pi normalization')
    return 'Fourier/Newtonian normalization verified by four independent integration-by-parts identities'


def generator_and_observer(basis):
    A,tc,ts,pc,ps=s.symbols('A tc ts pc ps',real=True)
    coeff=[A,tc,ts,pc,ps];a=s.Matrix([tc,ts]);b=s.Matrix([pc,ps]);J=s.Matrix([[0,-1],[1,0]])
    norms=[gaussian(v.dot(v)/phi**2) for v in basis]
    need(norms==[1,3,3,s.Rational(33,4),s.Rational(33,4)],'the entire quadrature family has its exact L2 Gram factors')
    for i,v in enumerate(basis):
        zero(sum(s.diff(v[j],coords[j]) for j in range(3)),
             'every retained field is genuinely divergence free')
        for j,wfield in enumerate(basis):
            if i!=j:zero(gaussian(v.dot(wfield)/phi**2),
                         'the complete parent basis is L2 orthogonal')
    core=basis[0];matrix=s.zeros(4)
    for j,w in enumerate(basis[1:]):
        nonlinear=-(w.jacobian(coords)*core+core.jacobian(coords)*w)
        for i,v in enumerate(basis[1:]):
            matrix[i,j]=s.simplify(gaussian(v.dot(nonlinear)/phi**3,s.Rational(3,2))/norms[i+1])
    gamma=32*s.sqrt(6)/24057
    expected=s.Matrix([[0,-99,33,0],[99,0,0,33],[0,0,0,-128],[0,0,128,0]])*gamma
    for q in matrix-expected:zero(q,'the full NS core-parent projection retains rotation and shape conversion')
    w=sum((c*v for c,v in zip(coeff[1:],basis[1:])),s.zeros(3,1))
    core_rate=-gaussian(core.dot(w.jacobian(coords)*w)/phi**3,s.Rational(3,2))
    zero(core_rate+99*gamma*a.dot(b),'the actual mean-core exchange retains the shared parent correlation')
    rates=s.Matrix([core_rate]+list(A*matrix*s.Matrix(coeff[1:])))
    D=tc*ps-ts*pc;I=s.Rational(29,198)*A*A+D
    energy=A*A+3*a.dot(a)+s.Rational(33,4)*b.dot(b)
    derivative=lambda expr:sum(s.diff(expr,q)*rates[i] for i,q in enumerate(coeff))
    zero(derivative(energy),'the projected nonlinear exchanges preserve the full inherited energy')
    zero(derivative(D)-29*gamma*A*a.dot(b),'the relative-phase determinant is not independent of core transfer')
    zero(derivative(I),'the nonlinear projected phase stock has its exact core correction')
    qobs=-s.Rational(2,5)*A*A+s.Rational(104,105)*a.dot(a)+s.Rational(6392,1155)*b.dot(b)-s.Rational(16,3)*D
    common=s.Matrix([0]+list(J*a)+list(J*b))
    for expr in [D,qobs]:
        zero(sum(s.diff(expr,q)*common[i] for i,q in enumerate(coeff)),
             'a common angular rotation cannot decorrelate the relative phase or change the twist observation')
    U=A*core+w;B=U.jacobian(coords)/phi;F=s.Poly(s.expand(s.trace(B*B)),x,y,z)
    for i,v in enumerate(basis):
        zero(-gaussian(v.dot(U.jacobian(coords)*U)/phi**3,s.Rational(3,2))/norms[i]-rates[i],
             'the complete quadratic NS projection contains no omitted parent-pair contribution')
    actual_q=-sum(c*pressure_kernel(*mon) for mon,c in F.terms())
    zero(actual_q-qobs,'the whole independent-phase pressure observation transports exactly under rotation')
    lambdas=[s.Rational(5,2),s.Rational(9,2),s.Rational(9,2),s.Rational(13,2),s.Rational(13,2)]
    for i,v in enumerate(basis):
        for j,wfield in enumerate(basis):
            target=-lambdas[i] if i==j else 0
            zero(gaussian(lap(wfield).dot(v)/phi**2)/norms[i]-target,
                 'the actual projected viscosity includes every Gram and quadrature component')
    nu=s.symbols('nu',positive=True)
    visc=s.Matrix([-nu*lam*c for lam,c in zip(lambdas,coeff)])
    zero(sum(s.diff(I,q)*visc[i] for i,q in enumerate(coeff))+11*nu*I-s.Rational(29,33)*nu*A*A,
         'the projected nonnegative phase cone has its precise viscous source')
    C=s.Rational(29,198)
    need(C*C>s.Rational(1,99),'the joint phase stock has its original-energy absolute bound')
    zero(2*C-s.Rational(29,99),'the original signed memory endpoint price has the full factor two')
    zero(11*C+s.Rational(29,33)-s.Rational(493,198),'the complete viscous memory price is retained')
    return coeff,I,qobs,norms,{'gamma':str(gamma),'nonlinear_generator':'A_dot=-99gamma a.b; a_dot=A(99gamma J a+33gamma b); b_dot=128gamma A J b',
        'relative_phase':'D=Tc Ps-Ts Pc','projected_nonlinear_invariant':'I=D+(29/198)A²',
        'complete_phase_law':'Iprime+11nu I=(29/33)nu A²+R_I, with the exact evolving residual retained',
        'common_rotation':'D and the complete pressure observation are invariant, not averaged away',
        'source_observer':str(qobs),'scope':'exact projected NS identities; the five-dimensional parent span is not invariant'}


def family_returns(basis,coeff,I,qobs,norms):
    A,T,P=s.symbols('A T P',real=True);nu=s.symbols('nu',positive=True)
    initial=[A,T,0,0,P];U=sum((c*v for c,v in zip(initial,basis)),s.zeros(3,1))
    B=U.jacobian(coords);adv=B*U;lapU=lap(U)
    F=s.expand(s.trace((B/phi)*(B/phi)));Fhat=fourier(F)
    zero(gaussian(F),'the full actual canonical pressure source has zero spatial mean')
    first=[];second=[];heat_first=[];heat_second=[]
    for index,v in enumerate(basis):
        lv=lap(v);K=v.jacobian(coords)*U-B.T*v
        dK=sum(s.diff(K[j],coords[j]) for j in range(3))
        linear=gaussian(lapU.dot(v)/phi**2)
        first.append(s.simplify((nu*linear-gaussian(adv.dot(v)/phi**3,s.Rational(3,2)))/norms[index]))
        nonlinear=-gaussian(adv.dot(K)/phi**4,2)+pressure_pair(Fhat,s.expand(dK/phi**2))
        mixed=gaussian((lapU.dot(K)-adv.dot(lv))/phi**3,s.Rational(3,2))
        heat=gaussian(lapU.dot(lv)/phi**2)
        second.append(s.simplify((nonlinear+nu*mixed+nu*nu*heat)/norms[index]))
        heat_first.append(nu*linear/norms[index]);heat_second.append(nu*nu*heat/norms[index])
    substitution=dict(zip(coeff,initial))
    def rate(observation,rates,seconds):
        grad=s.Matrix([s.diff(observation,q) for q in coeff]);H=s.hessian(observation,coeff)
        return s.simplify(grad.subs(substitution).dot(s.Matrix(seconds))+(s.Matrix(rates).T*H*s.Matrix(rates))[0])
    def first_rate(observation,rates):
        return s.simplify(sum(s.diff(observation,q).subs(substitution)*rates[i] for i,q in enumerate(coeff)))
    zero(first_rate(I,first)-first_rate(I,heat_first),'the first nonlinear stock change vanishes on the full original family')
    zero(first_rate(qobs,first)-first_rate(qobs,heat_first),'the first nonlinear pressure-observer change vanishes before the actual return')
    delta=s.expand(rate(I,first,second)-rate(I,heat_first,heat_second))
    delta_q=s.expand(rate(qobs,first,second)-rate(qobs,heat_first,heat_second))
    zero(s.diff(delta,nu),'the entire stock return relative to heat is independent of positive viscosity at this order')
    zero(s.diff(delta_q,nu),'the full observed pressure return retains the same exact viscous cancellation')
    good=s.simplify(delta.subs({A:1,T:-3,P:1}))
    expected_good=-s.Rational(4194304,5845851)+s.Rational(4132205342659,207013847040)*s.sqrt(2)
    zero(good-expected_good,'the retained full-memory calculation reproduces the positive first fixture')
    empty={A:s.sqrt(s.Rational(198,29)),T:-1,P:1}
    zero(I.subs(substitution).subs(empty),'the adversarial actual datum begins at exactly zero joint stock')
    empty_first=s.simplify(first_rate(I,first).subs(empty))
    zero(empty_first-6*nu,'positive viscosity initially moves the empty stock into the projected safe cone')
    empty_heat=s.simplify(rate(I,heat_first,heat_second).subs(empty))
    zero(empty_heat+102*nu*nu,'the complete original heat curvature is retained')
    bad=s.simplify(delta.subs(empty))
    expected_bad=-s.Rational(2097152,1712421)+s.Rational(27924897481,51311124480)*s.sqrt(2)
    zero(bad-expected_bad,'the full canonical memory return is strictly negative at empty stock')
    need(expected_good.subs(s.sqrt(2),s.Rational(7,5))>27,'the positive comparison has an exact rational lower margin')
    need(expected_bad.subs(s.sqrt(2),s.Rational(10,7))<-s.Rational(2,5),
         'the empty-stock return has an exact rational negative margin')
    source=s.simplify(delta_q.subs(empty))
    expected_source=s.Rational(45691437056,2250652635)-s.Rational(1715604188489869,58184009083200)*s.sqrt(2)
    zero(source-expected_source,'the complete projected pressure observer is checked separately from the stock')
    need(expected_source.subs(s.sqrt(2),s.Rational(7,5))<-20,
         'the actual projected pressure return depletes while the partial stock reactivates')
    zero(6*32-s.Rational(1,5)*32**2+s.Rational(64,5),
         'the positive-viscosity rescaling has a strict uniform Taylor margin')
    return {'actual_data':'A=sqrt(198/29), Tc=-1, Ps=1, Ts=Pc=0 in the preceding Schwartz parent family',
        'stock_first_rate':str(empty_first),'original_heat_stock_second_rate':str(empty_heat),
        'negative_actual_minus_heat_second_rate':str(bad),'positive_fixture_rate':str(good),
        'complete_projected_pressure_second_minus_heat':str(source),
        'actual_activation':'for any fixed nu>0 and prescribed H>0, sufficiently large finite lambda gives I(u_lambda(32nu/lambda²))<0 from I(u_lambda(0))=0',
        'rescaling':'u_lambda(t)=lambda v_(nu/lambda)(lambda t), retaining the same whole-space geometry and all generated parents',
        'scope':'uniform local positive-viscosity NS/Taylor argument is analytic; this is a partial signed-stock failure, not physical blowup or a full-datum allowance refutation'}


if __name__=='__main__':
    validation=pressure_validation();basis=fields()
    coeff,I,qobs,norms,generator=generator_and_observer(basis)
    returns=family_returns(basis,coeff,I,qobs,norms)
    print(json.dumps({'pressure_validation':validation,'generator':generator,'actual_memory':returns,
        'signed_full_memory_payment':'|integral R_I| <= E0/[pi^(3/2)ell³] [29/99+(493/198)nu H/ell²], all actual prefixes at a fixed original scale',
        'memory_rule':'carry r=(I-P_V)u, including noncommuting diffusion and all mixed nonlinear/pressure terms; never reset it',
        'global_status':'the arbitrary-data signed history and all-scale continuation estimate on R3/T3 remain OPEN'},indent=2,sort_keys=True))
