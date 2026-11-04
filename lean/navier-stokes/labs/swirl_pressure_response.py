"""Exact algebra for material sampling response with full swirl pressure.

The pressure limit, density response and actual NS interval are analytic.
Numerical quadrature is not used to establish the sign below.
"""
import json
import sympy as s


def need(test,message):
    if not test:
        raise ArithmeticError(message)


def zero(value,message):
    need(s.simplify(s.expand(value))==0,message)


def physical_source():
    x,y,z=s.symbols('x y z',real=True)
    beta,gamma,A,nu,a=s.symbols('beta gamma A nu a',positive=True)
    xyz=(x,y,z);r2=x*x+y*y
    g=s.exp(-(beta*r2+gamma*z*z)/2)
    U=A*g*s.Matrix([-y,x,0]);B=U.jacobian(xyz)
    div=lambda v:sum(s.diff(v[j],xyz[j]) for j in range(3))
    curl=lambda v:s.Matrix([s.diff(v[2],y)-s.diff(v[1],z),
                            s.diff(v[0],z)-s.diff(v[2],x),
                            s.diff(v[1],x)-s.diff(v[0],y)])
    E=g*g;q=A*A*E*s.Matrix([x,y,0])
    zero(div(U),'the literal finite-energy Gaussian velocity is incompressible')
    zero(U.dot(s.Matrix(xyz)),'the original material sampler has the exact OU density at every amplitude')
    for value in B*U+q:
        zero(value,'the full nonlinear self-advection generates the stated centrifugal source')
    omega=curl(U)
    zero(omega.dot(B*omega),'scalar vortex stretching is initially zero, not an assumed positive stretching burst')
    expected=A*A*E*((2-beta*r2)**2+gamma*gamma*r2*z*z)
    zero(omega.dot(omega)-expected,'all axial and radial return vorticity is retained')
    potential=-A*A*E/(2*beta)
    for value in q-s.Matrix([s.diff(potential,v) for v in xyz])+A*A*gamma*z*E*s.Matrix([0,0,1])/beta:
        zero(value,'the exact pressure projection leaves a fully retained meridional source')
    rho=s.exp(-a*(r2+z*z)/(2*nu))
    zero(div(rho*U),'the stationary current is rho times the full velocity, not a Gaussian guess after dropping advection')
    return {'datum':'U_A=A(-y,x,0) exp(-(beta(x²+y²)+gamma z²)/2)',
            'actual_nonlinear_parent':'N_A=P[A²(x,y,0) exp(-beta(x²+y²)-gamma z²)]',
            'canonical_pressure':'p_A=Delta^(-1) div q_A; N_A=q_A-grad p_A',
            'density':'rho=(a/(2pi nu))^(3/2) exp(-a|y|²/(2nu)), a=1/2',
            'scope':'Schwartz divergence-free real R3 initial data, exact initial material response and actual local unforced NS; no periodic transfer'}


def pressure_limit():
    r,z,beta,gamma,v=s.symbols('r z beta gamma v',positive=True)
    nr=(1-s.exp(-beta*r*r))/(2*beta*beta*r)
    nz=-z*s.exp(-beta*r*r)/beta
    zero(s.diff(r*nr,r)/r+s.diff(nz,z),
         'the complete slender-limit meridional parent is divergence free')
    primitive=r*s.exp(-beta*r*r*v)/2
    integral=s.integrate(primitive,(v,0,1))/beta
    zero(integral-nr,'the actual Newtonian pressure derivative gives the entire radial return')
    # Heat--Newtonian representation for Delta^-1[(1-2gamma z²) E].
    tau=s.symbols('tau',nonnegative=True)
    db=1+4*beta*tau;dg=1+4*gamma*tau
    kernel=s.exp(-beta*r*r/db-gamma*z*z/dg)/(db*s.sqrt(dg))
    heat_source=kernel*(1-2*gamma*z*z/dg)/dg
    zero(heat_source+s.diff(kernel,z,2)/(2*gamma),
         'the full canonical pressure source retains the axial Gaussian derivative')
    radial_integrand=-s.diff(heat_source,r)
    limit_integrand=2*beta*r*s.exp(-beta*r*r/db)/(db*db)
    zero(s.limit(radial_integrand,gamma,0,dir='+')-limit_integrand,
         'the Newtonian pressure radial derivative has the stated dominated limit')
    return {'N_gamma_over_gamma_limit':{'radial':str(nr),'axial':str(nz)},
            'pressure_convergence':'radial heat kernel dominated by C r(1+z²)(1+4beta tau)^(-2); axial derivative O(gamma log(1/gamma)) with polynomial spatial bounds',
            'proof_status':'dominated weighted pressure limit analytic, not kernel-certified'}


def corrector_and_sign():
    alpha,beta,nu,r=s.symbols('alpha beta nu r',positive=True)
    a=2*nu*alpha;lam=alpha+beta
    F=r*r*s.exp(-beta*r*r)/2
    mean=alpha/(2*lam*lam)
    hr=-(1-(1+lam*r*r)*s.exp(-beta*r*r))/(4*nu*lam*lam*r)
    zero(-nu*(s.diff(hr,r)+hr/r)+a*r*hr-F+mean,
         'the complete radial OU corrector solves the centered kinetic observation equation')
    v=s.symbols('v',positive=True)
    integrand=s.exp(-alpha*v)*(1-s.exp(-beta*v))*(1-(1+lam*v)*s.exp(-beta*v))
    expanded=s.exp(-alpha*v)-2*s.exp(-lam*v)+s.exp(-(alpha+2*beta)*v)-lam*v*s.exp(-lam*v)+lam*v*s.exp(-(alpha+2*beta)*v)
    zero(integrand-expanded,'the pressure-return integral retains both signed radial regions')
    coefficient=alpha/(8*nu*beta*beta*lam*lam)*(s.log(lam*lam/(alpha*(alpha+2*beta)))-beta/(alpha+2*beta))
    fixture=s.simplify(coefficient.subs({alpha:s.Rational(1,4),beta:1,nu:1}))
    zero(fixture-(s.log(s.Rational(25,9))-s.Rational(4,9))/50,
         'the exact slender material response coefficient keeps its logarithmic value')
    x=s.symbols('x',positive=True)
    zero(s.diff(s.log(x)-2*(x-1)/(x+1),x)-(x-1)**2/(x*(x+1)**2),
         'the lower logarithm bound follows from an exact positive derivative and value zero at one')
    lower=s.simplify((2*(s.Rational(25,9)-1)/(s.Rational(25,9)+1)-s.Rational(4,9))/50)
    zero(lower-s.Rational(38,3825),'the strict analytic material-response lower bound is rational')
    need(lower>0,'the leading sign is proved without numerical quadrature')
    return {'h_radial_derivative':str(hr),'limit_W_gamma_over_gamma':str(coefficient),
            'nu1_a_half_beta1_limit':str(fixture),'strict_lower_bound':str(lower),
            'scope':'every sufficiently small fixed positive gamma has W_gamma>0; no explicit gamma threshold certified'}


def amplitude_and_cost():
    alpha,beta,gamma,A,nu=s.symbols('alpha beta gamma A nu',positive=True)
    lam=alpha+beta;mu=alpha+gamma
    J= A*A*alpha**s.Rational(3,2)/(2*lam*lam*s.sqrt(mu))
    Z= A*A*alpha**s.Rational(3,2)/(lam*s.sqrt(mu))*(4-4*beta/lam+2*beta*beta/(lam*lam)+gamma*gamma/(2*lam*mu))
    zero(s.diff(J,A)*A-2*J,'the actual initial nonnegative stock is quadratic in amplitude')
    zero(s.diff(Z,A)*A-2*Z,'the entire viscous vorticity cost is quadratic in amplitude')
    zero(Z.subs({alpha:s.Rational(1,4),beta:1,gamma:0,A:1})-s.Rational(52,125),
         'the slender weighted cost has its finite exact limit')
    return {'J_initial':str(J),'full_weighted_vorticity_cost':str(nu*Z),
            'response_scaling':'W_A=A^4 W_1 exactly, not only in the slender limit',
            'counterexample':'fix any sufficiently small gamma>0 with W_1>0; choose finite A²>nu Z_1/W_1. Then J_s=W_A-nu Z_A>0 on actual material NS',
            'what_fails':'universal W<=theta nu Z without an original allowance, for every fixed theta; universal material monotonicity',
            'what_remains':'a full original-datum signed history allowance, quantitative observation, and arbitrary-data regularity all OPEN'}


if __name__=='__main__':
    print(json.dumps({'actual_source':physical_source(),'pressure':pressure_limit(),
                      'sign':corrector_and_sign(),'amplitude':amplitude_and_cost(),
                      'status':'analytic material-response obstruction with exact algebra; not an unforced singularity or a Lean theorem'},
                     indent=2,sort_keys=True))
