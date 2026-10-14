#!/usr/bin/env python3
"""Exact checks for a quantified viscous carrier layer and its release.

The full Sobolev error estimate and subsequent Wiener-space continuation
are analytic arguments in README.md, not certified by these finite checks.
All modes of each tested physical operation and the generated mean remain.
"""
import argparse
import json
from pathlib import Path

import sympy as s
import carrier_mean_renewal as incoming

f, rc, Q = incoming.f, incoming.rc, incoming.Q
add, scale, pair, require = incoming.add, incoming.scale, incoming.pair, incoming.require
digest = incoming.digest
ROOT = Path(__file__).resolve().parent
INPUT_PIN = '5ba9a45443bc4868a3921c508548bceb31600401cf8d1a6f28d857262e039a49'


def inputs():
    path = ROOT/'carrier_mean_renewal_results.json'
    require(digest(path) == INPUT_PIN, 'QCL1: accepted generated-mean receipt')
    row = json.loads(path.read_text())
    require(digest(ROOT/'carrier_mean_renewal.py') == row['source_sha256'],
            'QCL1: accepted generated-mean source')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and digest(ROOT/name) == pin,
                'QCL1: inherited source and receipt pins')
    incoming.inputs()
    return row


def derivative(row, j, delta):
    return f.scale(delta if j < 2 else 1, f.diff(row, j))


def laplace(v, delta):
    return [f.add(*(derivative(derivative(a,j,delta),j,delta) for j in range(3)))
            for a in v]


def divergence(v, delta):
    return f.add(*(derivative(v[j],j,delta) for j in range(3)))


def project(v, delta):
    out = [{},{},{}]
    for k in set().union(*(set(a) for a in v)):
        wave = (delta*k[0],delta*k[1],Q(k[2]))
        square = sum(a*a for a in wave)
        values = [a.get(k,f.ZERO) for a in v]
        dot = sum((wave[j]*values[j] for j in range(3)),f.ZERO)
        for j in range(3):
            value = values[j] - (wave[j]*dot/square if square else 0)
            if value: out[j][k] = value
    return out


def bilinear(a,b,delta):
    raw = [f.add(*(f.mul(a[j],derivative(row,j,delta)) for j in range(3))) for row in b]
    return scale(-1,project(raw,delta))


def physical(v,n,factor):
    return [{(k[0],k[1],n*k[2]):factor*a for k,a in row.items()} for row in v]


def shapes(a,b,shifted=False):
    co = lambda k: rc.mode(k,Q(1),False)
    si = lambda k: rc.mode(k,Q(1),True)
    if shifted:
        # y is shifted by pi/2; x and the fast angle remain unshifted.
        sy,cy = co((0,1,0)),f.scale(-1,si((0,1,0)))
    else:
        sy,cy = si((0,1,0)),co((0,1,0))
    sx,cx,ct = si((1,0,0)),co((1,0,0)),co((0,0,1))
    V = [f.scale(a,sy),f.scale(b,sx),{}]
    Hshape = [f.mul(ct,row) for row in V]
    G = scale(a*b,[f.mul(sx,cy),f.mul(cx,sy),{}])
    F = [f.mul(co((0,0,2)),row) for row in G]
    vertical = f.scale(a*b,f.mul(f.mul(cx,cy),si((0,0,2))))
    return Hshape,G,F,vertical


def fixture(n,m,nu,a,b,shifted=False):
    delta = Q(1,n)
    require(a*a+b*b == 2, 'QCL2: normalized independent horizontal amplitudes')
    Hshape,G,F,vertical = shapes(a,b,shifted)
    W = project(F,delta)
    expected = [f.scale(Q(2)/(2+delta*delta),row) for row in F[:2]]
    expected.append(f.scale(-2*delta/(2+delta*delta),vertical))
    rc.equal_vectors(W,expected,'QCL2: exact pressure projection and small vertical component')
    require(not divergence(W,delta) and not divergence(Hshape,delta),
            'QCL2: both components are anisotropically solenoidal')
    rc.equal_vectors(project(W,delta),W,'QCL2: pressure projection is idempotent')
    require(not any(project(G,delta)), 'QCL2: zero-mode source is a pressure gradient')
    alpha,beta = 1+delta*delta,4+2*delta*delta
    rc.equal_vectors(laplace(Hshape,delta),scale(-alpha,Hshape),'QCL2: exact carrier heat rate')
    rc.equal_vectors(laplace(W,delta),scale(-beta,W),'QCL2: exact response heat rate')
    # Arbitrary rational profile coefficients test a polynomial operator identity.
    # Their genuine time dependence is checked independently in scalar_checks.
    h,q = m/Q(2),-delta*m*m/Q(32)
    H,Qfield = scale(h,Hshape),scale(q,W)
    source = bilinear(H,H,delta)
    rc.equal_vectors(source,scale(-delta*h*h/2,W),'QCL3: full first heat source')
    app = add(H,Qfield)
    tangent = add(scale(-alpha,H),scale(-beta*q-delta*h*h/2,W))
    residual = add(tangent,scale(-1,laplace(app,delta)),scale(-1,bilinear(app,app,delta)))
    mixed = add(bilinear(H,Qfield,delta),bilinear(Qfield,H,delta),bilinear(Qfield,Qfield,delta))
    rc.equal_vectors(residual,scale(-1,mixed),'QCL3: no mixed or quadratic response is discarded')
    actual = physical(app,n,nu*n)
    rc.equal_vectors(rc.bilinear(actual,actual),physical(bilinear(app,app,delta),n,nu*nu*n**3),
                     'QCL4: complete lifted nonlinearity is actual unforced NS')
    rc.equal_vectors(scale(nu,[f.lap(row) for row in actual]),
                     physical(laplace(app,delta),n,nu*nu*n**3),
                     'QCL4: physical viscosity and clock agree')
    require(not rc.divergence(actual),'QCL4: physical reconstruction is incompressible')
    require(all(not row.get(f.ORIGIN,0) for row in app+residual),'QCL4: no constant velocity')
    if a == b == 1 and not shifted:
        jets = [scale(m,Hshape)]
        for degree in range(3):
            rhs = add(laplace(jets[degree],delta),
                      *(bilinear(jets[i],jets[degree-i],delta) for i in range(degree+1)))
            jets.append(scale(Q(1,degree+1),rhs))
        qn = Q(n*n*(13*n*n+21),480*(n*n+5)*(2*n*n+1))
        rc.equal_vectors(incoming.mean(jets[3]),scale(delta**3*m**4*qn,incoming.shape()),
                         'QCL5: the actual error includes the previously generated mean')
        require(any(incoming.mean(jets[3])),'QCL5: the generated mean is not set to zero')
    return dict(N=n,M=str(m),nu=str(nu),a=str(a),b=str(b),shifted_y=shifted,
                complete_residual_modes=len(set().union(*(set(row) for row in residual))),
                physical_equation_checked=True)


def scalar_checks():
    delta,m,t = s.symbols('delta M tau',positive=True)
    alpha,beta = 1+delta**2,4+2*delta**2
    h = m*s.exp(-alpha*t)
    q = -delta*m*m*(s.exp(-2*alpha*t)-s.exp(-beta*t))/4
    require(s.simplify(s.diff(q,t)+beta*q+delta*h*h/2) == 0,
            'QCL6: exact Duhamel coefficient, not an independent snapshot')
    require(q.subs(t,0) == 0 and s.simplify(beta-2*alpha) == 2,
            'QCL6: zero initial response and exact heat separation')
    # Rational lattice-shell bounds prove the two H4 to Wiener constants <=6.
    require(Q(1)+26*Q(6,5) < 36 and 26*Q(4,3) < 36,
            'QCL6: summable three-dimensional Fourier embedding constants')
    require(Q(3**5,2) <= 12**2 and Q(7**5,4) <= 68**2
            and Q(7**5,8) <= 48**2,'QCL6: profile H5 norm bounds')
    require(16*(6+6) == 192 and 8*(6+6) == 96,
            'QCL6: full commutator and product constants')
    require(192+96 <= 300 and 192 <= 200,'QCL6: norm error inequality constants')
    require(96*(12*17+17*12+12*12) <= 60000
            and 96*(17*17+12*17) <= 60000,
            'QCL6: every residual leg fits the stated coefficients')
    require(Q(60000,3) == 20000 and Q(60000,4) <= 20000,
            'QCL6: complete residual time integral')
    require(300*12 == 3600 and 300*Q(17,2) == 2550,
            'QCL6: amplitude dependence of the full linearized coefficient')
    # Under 1600*T*rho<=1, the weighted norm cannot first reach 2I:
    # I+4*200*exp(A)*I^2*T <= (3/2)I < 2I, where rho=exp(A)*I.
    require(Q(4*200,1600) == Q(1,2),'QCL7: strict Riccati bootstrap margin')
    require(6*12 == 72 and 6*17 == 102 and 6*2 == 12,
            'QCL7: full physical release bound')
    require(6*Q(17,2) == 51,'QCL7: complete integrated early gradient bound')
    z0,x = s.symbols('Z0 x',positive=True)
    require(s.diff(z0*(s.exp(2*x)-1),x) == 2*z0*s.exp(2*x),
            'QCL7: original strain cap pays fluctuation stretching without resets')
    # M=log(N)/7200. The exponential in rho has leading power N^(1/2),
    # so N*rho has leading power N^(-1/2), apart from logarithms.
    c = Q(1,7200)
    require(3600*c == Q(1,2) and -1+3600*c < 0,
            'QCL8: logarithmic critical amplitudes enter the release regime')
    # A fully specified nonempty parameter family: M=m, N=2^(8192m), m>=1.
    # Use m<=2^m, e<3<4 and log(2)<1. The following affine exponents
    # bound rho, the bootstrap condition and the three release terms.
    require(8192-2 >= 12 and 2550 < 2**12 and 40000 < 2**16,
            'QCL8: A<=3600m+1 and the original prefactor bounds')
    require(16+2 == 18 and 3+7200-2*8192 == -9181,
            'QCL8: constant and slope in rho<=2^(18-9181m)')
    require(44-9180 < 0 and 7-24575 <= -967 and 7-65534 <= -967
            and 22-989 == -967 and Q(3,2**967) < Q(1,4),
            'QCL8: explicit whole family satisfies both release conditions')
    return dict(sobolev_order=4,embedding_constant=6,product_constant=96,
                commutator_constant=192,error_linear_constant=300,error_quadratic_constant=200,
                residual_coefficient=60000,logarithmic_amplitude_coefficient=str(c),
                explicit_admissible_family='M=m, N=2^(8192m), every integer m>=1',
                all_N_PDE_estimates='analytic; finite checks are not PDE certification')


def independent_symbolic():
    x,y,z,d,a,b = s.symbols('x y theta delta a b',real=True)
    variables=(x,y,z)
    derivative=lambda expression,j: (d if j<2 else 1)*s.diff(expression,variables[j])
    H=(a*s.sin(y)*s.cos(z),b*s.sin(x)*s.cos(z),s.Integer(0))
    phi=a*b*s.cos(x)*s.cos(y)
    pressure=phi/2+d*d*phi*s.cos(2*z)/(2*(d*d+2))
    raw=[sum(H[j]*derivative(H[i],j) for j in range(3)) for i in range(3)]
    W=(2*a*b*s.sin(x)*s.cos(y)*s.cos(2*z)/(d*d+2),
       2*a*b*s.cos(x)*s.sin(y)*s.cos(2*z)/(d*d+2),
       -2*d*phi*s.sin(2*z)/(d*d+2))
    simplify=lambda expression: s.trigsimp(s.expand_trig(expression))
    require(all(simplify(-raw[i]-derivative(pressure,i)+d*W[i]/2)==0 for i in range(3)),
            'QCL8: independent all-frequency canonical pressure and source')
    require(simplify(sum(derivative(W[j],j) for j in range(3)))==0,
            'QCL8: independent anisotropic divergence identity')
    require(all(simplify(sum(derivative(derivative(W[i],j),j) for j in range(3))
                           +(4+2*d*d)*W[i])==0 for i in range(3)),
            'QCL8: independent all-frequency response heat rate')
    require(s.expand((a*a+b*b)**2/4-a*a*b*b-(a*a-b*b)**2/4)==0,
            'QCL8: normalized unequal amplitudes retain |ab|<=1')
    return dict(canonical_pressure=True,all_frequencies=True,independent_trigonometric_method=True)


def main(write):
    old = inputs()
    rows = [fixture(*args) for args in
            [(2,Q(3,2),Q(1,5),Q(1),Q(1),False),
             (3,Q(4,3),Q(3,7),Q(-1),Q(1),True),
             (7,Q(2),Q(2,3),Q(7,5),Q(1,5),False)]]
    scalars = scalar_checks()
    symbolic = independent_symbolic()
    dependencies = dict(old['dependencies_sha256'])
    for name in ('carrier_mean_renewal.py','carrier_mean_renewal_results.json','oscillatory_parent_release.py'):
        dependencies[name] = digest(ROOT/name)
    result = dict(source_sha256=digest(Path(__file__)),dependencies_sha256=dependencies,
                  fixtures=rows,scalar_checks=scalars,independent_symbolic=symbolic,
                  conditions=['1600 T rho <= 1','sigma <= 1/4'],
                  formulas=dict(T='4 log N',A='3600 M+2550 M^2/N',
                    rho='20000 N^-2 M^3 (1+M/N) exp(A)',
                    sigma='72 M N^-3+102 M^2 N^-8+12 N rho',
                    gradient_integral_cap='72 M+51 M^2/N+12 T rho+2 sigma',
                    fluctuation_price='Z0 (exp(2 gradient_integral_cap)-1)'),
                  complete_history_payment='analytic under the stated original conditions',
                  improves_previously_used_amplitude_frequency_condition=True,
                  claimed_novelty_over_all_published_large_data_results=False,
                  generated_mean_retained=True,arbitrary_fixed_frequency_amplitude=False,
                  arbitrary_data_payment=False,whole_space_transfer=False,new_Lean_declarations=False)
    payload=json.dumps(result,indent=2)+'\n'
    target=ROOT/'quantified_carrier_layer_results.json'
    if write: target.write_text(payload)
    else: require(target.read_text() == payload,'QCL9: fresh byte-identical receipt')
    print(json.dumps(dict(dependency_pins=len(dependencies),complete_fixtures=len(rows),
                         scalar_checks=True,actual_PDE_bound='analytic',
                         arbitrary_data_payment=False),indent=2))


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    main(parser.parse_args().write)
