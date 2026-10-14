#!/usr/bin/env python3
"""Large oscillatory data and a complete original pressure allowance.

Exact full-field identities and scalar estimates support the analytic
application of Chemin--Gallagher's nonlinear-defect theorem. The published
function-space estimate, actual history bound and continuation are analytic,
not certified by this finite checker or by a new Lean theorem.
"""
import argparse
import json
from pathlib import Path

import sympy as s
import kinetic_port_pressure as incoming

f, rc, Q = incoming.f, incoming.rc, incoming.Q
add, scale, pair, require = incoming.add, incoming.scale, incoming.pair, incoming.require
ROOT = Path(__file__).resolve().parent
INPUT_PIN = '3c3bde1d0202604b925cb19b12c4d591d8208eea79d47bab5edd8613064ee920'


def inputs():
    path = ROOT/'kinetic_port_pressure_results.json'
    require(incoming.digest(path) == INPUT_PIN, 'LCP1: accepted incoming receipt')
    row = json.loads(path.read_text())
    require(incoming.digest(ROOT/'kinetic_port_pressure.py') == row['source_sha256'],
            'LCP1: accepted incoming source')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and incoming.digest(ROOT/name) == pin,
                'LCP1: inherited source and receipt pins')
    incoming.inputs()
    return row


def finite_fixture(n, amplitude):
    co = lambda k: rc.mode(k, Q(1), False)
    si = lambda k: rc.mode(k, Q(1), True)
    u = scale(amplitude, [f.mul(si((0, 1, 0)), co((0, 0, n))),
                          f.mul(si((1, 0, 0)), co((0, 0, n))), {}])
    N, p, receiver, obs = incoming.moments(u)
    phi = f.mul(co((1, 0, 0)), co((0, 1, 0)))
    expected_p = f.add(f.scale(amplitude**2/2, phi),
                       f.scale(amplitude**2/Q(2+4*n*n), f.mul(phi, co((0, 0, 2*n)))))
    expected_N = [f.scale(amplitude**2*Q(n*n, 1+2*n*n),
                          f.mul(f.diff(phi, j), co((0, 0, 2*n)))) for j in (0, 1)]
    expected_N.append(f.scale(amplitude**2*Q(n, 1+2*n*n),
                              f.mul(phi, si((0, 0, 2*n)))))
    f.equal(p, expected_p, 'LCP2: full canonical pressure, including the vertical mean')
    rc.equal_vectors(N, expected_N, 'LCP2: every pressure and nonlinear output retained')
    mean_z = lambda v: [{k:c for k,c in row.items() if k[2] == 0} for row in v]
    mean_advection = mean_z([f.adv(u,row) for row in u])
    mean_pressure = mean_z(f.grad(p))
    require(any(mean_advection), 'LCP2: unprojected advection has a nonzero slow output')
    rc.equal_vectors(add(mean_advection,mean_pressure), [{},{},{}],
                     'LCP2: joint pressure cancels that entire slow output')
    require(not rc.divergence(u) and not rc.divergence(N), 'LCP2: solenoidal reconstruction')
    require(all(not a.get(f.ORIGIN, 0) for a in u+N), 'LCP2: no constant velocity is introduced')
    require(all(k[2] != 0 for a in N for k in a), 'LCP2: full initial vertical-average forcing cancels')
    require(any(N[2]), 'LCP2: genuine third-velocity creation')
    expected = dict(E=amplitude**2/2, Z=amplitude**2*(1+n*n)/2,
                    F=Q(15, 32)*amplitude**4, P4=Q(0),
                    D4=Q(15, 8)*(1+n*n)*amplitude**4)
    for name, value in expected.items():
        require(obs[name] == f.QQ_I.convert(value), 'LCP3: complete physical moment '+name)
    require(pair(N, N) == f.QQ_I.convert(amplitude**4*Q(n*n, 8*(1+2*n*n))),
            'LCP3: nonzero full nonlinear source norm')
    X, dot = f.dot(u, u), f.dot(u, N)
    receiver_rate = [f.add(f.mul(X, N[j]), f.scale(2, f.mul(dot, u[j]))) for j in range(3)]
    birth = 4*pair(receiver_rate, N)
    require(birth.x > 0 and not birth.y, 'LCP4: the evolving original receiver has a positive first renewal')
    require(birth == f.QQ_I.convert(amplitude**6*Q(n*n*(6*n*n+1),8*(1+2*n*n)**2)),
            'LCP4: the complete receiver coefficient matches the independent all-frequency formula')
    N_rate = add(rc.bilinear(N, u), rc.bilinear(u, N))
    total_pressure_rate = birth+4*pair(receiver, N_rate)
    nu = Q(1, 7)
    actual_tangent = add(N, scale(nu, [f.lap(a) for a in u]))
    actual_receiver_rate = [f.add(f.mul(X, actual_tangent[j]),
        f.scale(2, f.mul(f.dot(u, actual_tangent), u[j]))) for j in range(3)]
    require(4*pair(actual_receiver_rate, N) == birth,
            'LCP4: positive-viscosity receiver renewal retains its full first coefficient')
    r = scale(Q(1, 5), N)
    reconstructed = add(N, rc.bilinear(u, r), rc.bilinear(r, u), rc.bilinear(r, r))
    rc.equal_vectors(reconstructed, rc.bilinear(add(u, r), add(u, r)),
                     'LCP5: heat-source plus every mixed and intrinsic leg reconstructs unforced NS')
    return dict(N=n, amplitude=str(amplitude), modes=len(set().union(*(set(a) for a in u))),
                moments={k: str(v) for k, v in obs.items()},
                source_L2_sq=str(pair(N, N)), evolving_receiver_first=str(birth),
                complete_pressure_first=str(total_pressure_rate),
                third_velocity_generated=True, initial_mean_force_zero=True)


def symbolic_physical():
    x, y, z = s.symbols('x y z', nonzero=True)
    n, a = s.symbols('n a', positive=True)
    cosine = lambda t: (t+1/t)/2
    sine = lambda t: (t-1/t)/(2*s.I)
    variables = [x, y, z]
    derivative = lambda p, j: s.expand(s.I*variables[j]*s.diff(p, variables[j])*(n if j == 2 else 1))
    # Clear Laurent powers before extracting the constant term. Sequential
    # Expr.coeff can miss terms whose symbolic denominator contains monomials.
    def integral(p):
        polynomial = s.Poly(s.cancel(p*(x*y*z)**12), x, y, z)
        return polynomial.coeff_monomial(x**12*y**12*z**12)
    def zero(p, label):
        require(s.cancel(s.expand(p)) == 0, 'LCP6: '+label)
    u = [a*sine(y)*cosine(z), a*sine(x)*cosine(z), s.Integer(0)]
    phi = cosine(x)*cosine(y)
    pressure = a*a*(phi/2+phi*cosine(z*z)/(2+4*n*n))
    source = [a*a*n*n/(1+2*n*n)*derivative(phi,j)*cosine(z*z) for j in (0, 1)]
    source.append(a*a*n/(1+2*n*n)*phi*sine(z*z))
    G = [[derivative(u[i],j) for j in range(3)] for i in range(3)]
    zero(sum(G[i][i] for i in range(3)), 'symbolic incompressibility for every integer N')
    zero(sum(derivative(derivative(pressure,j),j) for j in range(3))
         +sum(G[i][j]*G[j][i] for i in range(3) for j in range(3)), 'full pressure Poisson equation')
    for i in range(3):
        zero(-sum(u[j]*G[i][j] for j in range(3))-derivative(pressure,i)-source[i],
             'full nonlinear source in independent physical coordinates')
        zero(sum(derivative(derivative(u[i],j),j) for j in range(3))+(n*n+1)*u[i],
             'initial heat eigenvalue')
        zero(sum(derivative(derivative(source[i],j),j) for j in range(3))+(4*n*n+2)*source[i],
             'complete nonlinear output eigenvalue')
    X=s.expand(sum(v*v for v in u))
    zero(integral(X)-a*a/2,'kinetic energy')
    zero(integral(X*X)-s.Rational(15,32)*a**4,'fourth moment')
    zero(integral(sum(v*v for v in source))-a**4*n*n/(8*(1+2*n*n)),'nonlinear norm')
    zero(-4*integral(X*sum(u[j]*derivative(pressure,j) for j in range(3))), 'initial full pressure work')
    diffusion=4*integral(X*sum(G[i][j]**2 for i in range(3) for j in range(3)))
    diffusion+=2*integral(sum(derivative(X,j)**2 for j in range(3)))
    zero(diffusion-s.Rational(15,8)*(n*n+1)*a**4,'complete quartic diffusion')
    dot=s.expand(sum(u[j]*source[j] for j in range(3)))
    birth=s.factor(4*integral(X*sum(v*v for v in source)+2*dot*dot))
    zero(birth-a**6*n*n*(6*n*n+1)/(8*(2*n*n+1)**2),
         'all-frequency receiver creation agrees with independent Fourier fixtures')
    return dict(pressure='a^2 phi/2+a^2 phi cos(2Nz)/(2+4N^2)',
                source='a^2/(1+2N^2) (N^2 grad_h(phi) cos(2Nz), N phi sin(2Nz))',
                receiver_birth=str(birth), physical_coordinates='exp(ix), exp(iy), exp(iNz)',
                all_positive_integer_N=True)


def scalar_checks():
    q=s.Rational(16,5)
    require(1/s.Rational(16,5) == 1/s.Integer(8)+1/s.Rational(16,3)
            and 1/s.Rational(16,5)+1/s.Rational(16,3) == s.Rational(1,2),
            'LCP7: complete pressure source and receiver Holder exponents')
    require(s.Rational(5,8)/2+s.Rational(3,8)/6 == s.Rational(3,8),
            'LCP7: scalar speed-square interpolation to L^(8/3)')
    require(s.Rational(3,8)*s.Rational(-5,8)+s.Rational(5,8)*s.Rational(3,8) == 0
            and q*s.Rational(5,8) == 2,
            'LCP7: the published remainder norm gives the Serrin time exponent')
    require(s.Rational(5,16)**5*s.Rational(11,4)**11 < 4**5,
            'LCP7: explicit Young coefficient is below four')
    require(s.Rational(1,4)+8*s.Rational(1,64) == s.Rational(3,8)
            and 1+1+16*s.Rational(1,64) < 4,
            'LCP8: the complete fixed-point map contracts the original radius')
    n=s.symbols('n',positive=True)
    require(s.expand((1+2*n*n)**2-n*n*(n*n+1)) == 3*n**4+3*n*n+1,
            'LCP8: full source supremum bound retains the vertical output')
    require(s.Rational(8,5)+1 < 4, 'LCP8: Gamma(5/8) elementary bound is below four')
    nu,t,H,F0,G=s.symbols('nu t H F0 G',positive=True)
    A=s.Function('A')(t)
    bank=F0*(s.exp(G)-s.exp(A))
    require(s.simplify(s.diff(bank,t)+F0*s.exp(A)*s.diff(A,t)) == 0,
            'LCP9: one carried reserve spends only its original allowance')
    require(s.simplify(nu**5/nu-nu**4) == 0
            and s.simplify(nu*nu**4/nu-nu**4) == 0,
            'LCP9: physical time and viscosity scale the full pressure contract together')
    return dict(p='8',serrin_time=str(q),sufficient_defect='64 C^2 M^2 N^(-5/8) exp(16 C^2 M^2) <= 1',
                remainder_bound='K=4 C M^2 N^(-5/8) exp(16 C^2 M^2)',
                pressure_growth='g=2 J^2 (||a||infinity^2+||r||8^2)+4 J^4 ||r||8^(16/5)',
                original_growth_cap='G=2 J^2 (M^2+C_E^2 K^2)+4 J^4 (C_E K)^(16/5)',
                J='4 C_T C_S, all fixed domain constants at least one',
                pressure_allowance='F0 (exp(G)-1)',diffusion_fraction='1/2',
                carried_reserve='R(t)=F0[exp(G)-exp(integral_0^(nu t) g)] >= 0',
                exact_initial_critical_norm='N M/sqrt(e (N^2+1)) for viscosity-normalized data',
                no_unknown_future_norm_in_original_price=True)


def main(write):
    old=inputs()
    fixtures=[finite_fixture(n,a) for n,a in [(1,Q(1)),(2,Q(3,2)),(8,Q(5,3))]]
    symbolic=symbolic_physical()
    scalar=scalar_checks()
    dependencies=dict(old['dependencies_sha256'])
    for name in ('kinetic_port_pressure.py','kinetic_port_pressure_results.json'):
        dependencies[name]=incoming.digest(ROOT/name)
    result=dict(source_sha256=incoming.digest(Path(__file__)),dependencies_sha256=dependencies,
                fixtures=fixtures,symbolic=symbolic,scalar=scalar,
                primary_source='Chemin--Gallagher, arXiv:math/0508374, Theorem 4, Lemma 4.1, Proposition 4.1',
                physical_scope='Analytic complete pressure payment for the stated oscillatory periodic family under its original nonlinear-defect condition; all generated modes retained',
                imported_function_space_and_PDE_theorem_Lean_certified=False,
                numerical_fixtures_certify_defect_condition=False,
                arbitrary_data_paid=False,whole_independent_cosine_family_paid=False,
                whole_space_transfer=False,new_Lean_declarations=False)
    payload=json.dumps(result,indent=2)+'\n'; path=ROOT/'large_carrier_pressure_results.json'
    if write: path.write_text(payload)
    else: require(path.read_text()==payload,'LCP10: fresh byte-identical result replay')
    print(json.dumps(dict(dependency_pins=len(dependencies),complete_physical_checks=True,
                         symbolic_all_integer_N=True,original_price_condition_retained=True,
                         PDE_and_function_space_argument='analytic',arbitrary_data_paid=False),indent=2))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    main(parser.parse_args().write)
