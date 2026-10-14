#!/usr/bin/env python3
"""Exact support for horizontal analytic control of a full viscous layer.

The decreasing-radius estimate, infinite Fourier sums and PDE continuation
are analytic arguments in README.md, not certified by finite fixtures.
The complete error keeps pressure, its generated mean and every output mode.
"""
import argparse
import json
from pathlib import Path

import sympy as s
import quantified_carrier_layer as incoming

f, rc, Q = incoming.f, incoming.rc, incoming.Q
add, scale, pair, require = incoming.add, incoming.scale, incoming.pair, incoming.require
digest = incoming.digest
ROOT = Path(__file__).resolve().parent
INPUT_PIN = 'b45264b0ce8e9c5311caeebbcaf03c8a57c00d74fa3d6f140fa761d89c2c7ab6'


def inputs():
    path = ROOT/'quantified_carrier_layer_results.json'
    require(digest(path) == INPUT_PIN, 'ACL1: accepted Sobolev-layer receipt')
    old = json.loads(path.read_text())
    require(digest(ROOT/'quantified_carrier_layer.py') == old['source_sha256'],
            'ACL1: accepted source')
    for name, pin in old['dependencies_sha256'].items():
        require(Path(name).name == name and digest(ROOT/name) == pin,
                'ACL1: inherited source and receipt pins')
    incoming.inputs()
    return old


def reflect(v):
    return [{(k[0],k[1],-k[2]):(-a if j == 2 else a)
             for k,a in row.items()} for j,row in enumerate(v)]


def vertical_identity(v,delta):
    require(not incoming.divergence(v,delta), 'ACL2: actual anisotropic divergence')
    rc.equal_vectors(reflect(v),v,'ACL2: physical vertical reflection')
    waves = set().union(*(set(row) for row in v))
    for k in waves:
        vertical = v[2].get(k,f.ZERO)
        horizontal = k[0]*v[0].get(k,f.ZERO)+k[1]*v[1].get(k,f.ZERO)
        require(k[2]*vertical == -delta*horizontal,
                'ACL2: vertical velocity retains the horizontal derivative')
        if k[2] == 0:
            require(not vertical,'ACL2: only the vertical component has zero vertical mean')


def high_frequency_error(n):
    si = lambda k: rc.mode(k,Q(1),True)
    co = lambda k: rc.mode(k,Q(1),False)
    return [f.add(f.mul(si((n,0,0)),co((0,0,1))),
                  f.mul(si((n,1,0)),co((0,0,2)))), {},
            f.add(f.scale(-1,f.mul(co((n,0,0)),si((0,0,1)))),
                  f.scale(Q(-1,2),f.mul(co((n,1,0)),si((0,0,2)))))]


def linear_energy_fixture(n):
    delta,m = Q(1,n),Q(100)
    H = scale(m,incoming.shapes(Q(1),Q(1))[0])
    E = high_frequency_error(n)
    vertical_identity(E,delta)
    linear = add(incoming.bilinear(H,E,delta),incoming.bilinear(E,H,delta))
    gain = pair(E,linear)
    viscous = pair(E,incoming.laplace(E,delta))
    require(pair(E,E) == f.QQ_I.convert(Q(13,16)), 'ACL3: exact perturbation energy')
    require(gain == f.QQ_I.convert(3*m/32), 'ACL3: full pressure-retaining linear production')
    require(viscous == f.QQ_I.convert(-Q(41,16)-Q(5,16)*delta*delta),
            'ACL3: all positive-viscosity losses retained')
    require((gain+viscous).x > 0,'ACL3: high horizontal frequency removes the naive delta gain')
    return dict(N=n,M=str(m),energy=str(pair(E,E)),linear_production=str(gain),
                viscous_loss=str(-viscous),
                scope='linearized initial derivative; no reached-error or exponential-growth claim')


def error_fixture(n,m,a,b,shifted=False):
    delta=Q(1,n)
    require(a*a+b*b==2,'ACL4: normalized horizontal amplitudes')
    Hshape,G,F,_ = incoming.shapes(a,b,shifted)
    W=incoming.project(F,delta)
    H=scale(m/Q(2),Hshape)
    Qfield=scale(-delta*m*m/Q(32),W)
    A=add(H,Qfield)
    # A nonzero horizontal mean is deliberately included. This is a finite
    # operator fixture, not a claim that these arbitrary coefficients were reached.
    E=add(scale(Q(1,100),high_frequency_error(n)),
          scale(Q(1,200),incoming.incoming.shape()),scale(Q(1,300),W))
    for v in (H,Qfield,E): vertical_identity(v,delta)
    require(any(incoming.incoming.mean(E)), 'ACL4: the horizontal mean is retained')
    alpha,beta=1+delta*delta,4+2*delta*delta
    tangent=add(scale(-alpha,H),scale(-beta, Qfield),incoming.bilinear(H,H,delta))
    residual=add(tangent,scale(-1,incoming.laplace(A,delta)),
                 scale(-1,incoming.bilinear(A,A,delta)))
    actual_error=add(incoming.laplace(add(A,E),delta),
                     incoming.bilinear(add(A,E),add(A,E),delta),scale(-1,tangent))
    expanded=add(incoming.laplace(E,delta),incoming.bilinear(A,E,delta),
                 incoming.bilinear(E,A,delta),incoming.bilinear(E,E,delta),scale(-1,residual))
    rc.equal_vectors(actual_error,expanded,'ACL4: complete nonlinear error equation')
    vertical_identity(actual_error,delta)
    raw=[f.add(*(f.mul(E[j],incoming.derivative(row,j,delta)) for j in range(3))) for row in E]
    rc.equal_vectors(reflect(incoming.project(raw,delta)),
                     incoming.project(reflect(raw),delta),'ACL4: pressure respects physical reflection')
    require(not pair(E,incoming.bilinear(E,E,delta)),
            'ACL4: full nonlinear kinetic cancellation is unchanged')
    return dict(N=n,M=str(m),a=str(a),b=str(b),shifted_y=shifted,
                full_error_outputs=len(set().union(*(set(row) for row in expanded))),
                nonzero_horizontal_mean=True,all_error_legs_retained=True)


def reached_error_jet():
    n,m=5,Q(2)
    delta=Q(1,n)
    Hshape,_,F,_=incoming.shapes(Q(1),Q(1))
    W=incoming.project(F,delta)
    alpha,beta=1+delta*delta,4+2*delta*delta
    jets=[scale(m,Hshape)]
    for degree in range(3):
        jets.append(scale(Q(1,degree+1),add(incoming.laplace(jets[degree],delta),
            *(incoming.bilinear(jets[i],jets[degree-i],delta) for i in range(degree+1)))))
    qcoeff=(0,-delta*m*m/2,delta*m*m*(beta**2-4*alpha**2)/8,
            delta*m*m*(8*alpha**3-beta**3)/24)
    errors=[]
    for degree in range(4):
        approx=add(scale(m*(-alpha)**degree/Q(s.factorial(degree)),Hshape),scale(qcoeff[degree],W))
        err=add(jets[degree],scale(-1,approx))
        vertical_identity(err,delta)
        errors.append(err)
    require(not any(errors[0]) and not any(errors[1]),'ACL5: zero error and first derivative')
    require(any(errors[2]),'ACL5: the actual second-order error is nonzero')
    qn=Q(n*n*(13*n*n+21),480*(n*n+5)*(2*n*n+1))
    rc.equal_vectors(incoming.incoming.mean(errors[3]),
        scale(delta**3*m**4*qn,incoming.incoming.shape()),'ACL5: the actual generated mean stays in the error')
    return dict(actual_error_first_nonzero_order=2,actual_mean_first_nonzero_order=3,
                mean_coefficient=str(delta**3*m**4*qn))


def trigonometric_energy():
    # chi=N*x; averaging over chi is exact for every positive integer N.
    chi,y,z=s.symbols('chi y theta',real=True)
    E=(s.sin(chi)*s.cos(z)+s.sin(chi+y)*s.cos(2*z),s.Integer(0),
       -s.cos(chi)*s.sin(z)-s.cos(chi+y)*s.sin(2*z)/2)
    def average(expression):
        expression=s.expand_trig(expression)
        for variable in (chi,y,z):
            expression=s.integrate(s.expand(expression),(variable,-s.pi,s.pi))/(2*s.pi)
        return s.simplify(expression)
    energy=average(sum(a*a for a in E))
    gain=average(E[0]*E[2]*s.sin(y)*s.sin(z))
    fast_loss=average(sum(s.diff(a,chi)**2+s.diff(a,z)**2 for a in E))
    slow_loss=average(sum(s.diff(a,y)**2 for a in E))
    require((energy,gain,fast_loss,slow_loss)==(s.Rational(13,16),s.Rational(3,32),
                s.Rational(41,16),s.Rational(5,16)),
            'ACL6: independent all-N trigonometric production and positive-viscosity loss')
    return dict(all_integer_frequencies=True,energy=str(energy),production_per_M=str(gain),
                diffusion_constant=str(fast_loss),diffusion_delta_squared=str(slow_loss))


def symbolic_checks():
    k,l,z,d=s.symbols('k l z delta',real=True,nonzero=True)
    wave=s.Matrix([d*k,d*l,z])
    P=s.eye(3)-wave*wave.T/(wave.dot(wave))
    R=s.diag(1,1,-1)
    require(all(s.cancel(v)==0 for v in (P.subs(z,-z)*R-R*P)),
            'ACL6: independent all-frequency pressure reflection')
    require(all(s.cancel(v)==0 for v in (P*P-P)), 'ACL6: orthogonal pressure projection')
    x,y=s.symbols('x y',real=True)
    require(s.expand((k*k+l*l)*(x*x+y*y)-(k*x+l*y)**2-(k*y-l*x)**2)==0,
            'ACL6: horizontal Cauchy inequality, applied to real and imaginary parts')
    root_e,root_x2,root_y2,c=s.symbols('root_e root_x2 root_y2 c',nonnegative=True)
    require(s.expand(root_e**2*(d*d*root_x2**2+root_y2**2)/2
                      -d*root_e**2*root_x2*root_y2
                      -root_e**2*(d*root_x2-root_y2)**2/2)==0,
            'ACL7: nonlinear mixed derivatives paid by complete diffusion')
    require(s.expand(root_y2**2/4+c*c*root_e**2-c*root_e*root_y2
                      -(root_y2/2-c*root_e)**2)==0,
            'ACL7: vertical approximation transport and its full price')
    require(1-Q(1,8)-Q(1,4)>Q(1,2),'ACL7: strict remaining diffusion at e<=1/4')
    require(2*3<=6 and Q(2*9,4)<=5 and Q(9,4)<=3,
            'ACL7: complete analytic profile constants using exp(1)<3')
    require(3*6*5+3*6==108 and 2*5*5+2*3*5==80,
            'ACL7: every mixed and quadratic residual leg')
    require(Q(108,3)==36 and Q(80,4)==20,
            'ACL7: original complete residual integral')
    require(Q(2*5,2)==5 and Q(3*3,4)==Q(9,4),
            'ACL7: full linear exponent including vertical Young price')
    require(2*6==12 and Q(3*5,2)==Q(15,2),
            'ACL7: full original analytic-radius expenditure')
    require(Q(3,2)*6<=9 and Q(3*5,2)<=8,
            'ACL8: early physical gradient integral of both profiles')
    z0,B=s.symbols('Z0 B',positive=True)
    require(s.diff(z0*(s.exp(2*B)-1),B)==2*z0*s.exp(2*B),
            'ACL8: complete original fluctuation price')
    c0=Q(4096)
    amax=6/c0+5/c0**2+Q(9,4)/c0**4
    nrho=2*(36/c0+20/c0**2)
    radius=12/c0+Q(15,2)/c0**2+1/(4*c0)
    sigma=6/c0**3+5/c0**8+Q(1,32)
    require(amax<Q(1,2) and nrho<Q(1,32),
            'ACL9: M=m,N=(16m)^3 gives exp(A)<2 and N*rho<1/32')
    require(radius<Q(1,2) and sigma<Q(1,4) and Q(1,32)/c0<Q(1,8),
            'ACL9: entire integer family satisfies every bootstrap condition')
    require(12*20000/c0>Q(1,4),
            'ACL9: this explicit family is outside the previous displayed Sobolev condition')
    return dict(pressure_and_reflection=True,nonlinear_diffusion_identity=True,
                residual_coefficients=[108,80],linear_exponent_coefficients=['6','5','9/4'],
                explicit_family='M=m,N=(16m)^3,every integer m>=1',
                full_PDE_estimate='analytic, not certified by these finite checks')


def main(write):
    old=inputs()
    energies=[linear_energy_fixture(n) for n in (3,5,9)]
    fixtures=[error_fixture(*args) for args in
              [(3,Q(2),Q(1),Q(1),False),
               (5,Q(3,2),Q(-1),Q(1),True),
               (7,Q(1),Q(7,5),Q(1,5),False)]]
    reached=reached_error_jet()
    trig=trigonometric_energy()
    scalars=symbolic_checks()
    dependencies=dict(old['dependencies_sha256'])
    for name in ('quantified_carrier_layer.py','quantified_carrier_layer_results.json'):
        dependencies[name]=digest(ROOT/name)
    result=dict(source_sha256=digest(Path(__file__)),dependencies_sha256=dependencies,
        linear_energy_fixtures=energies,complete_error_fixtures=fixtures,reached_error_jet=reached,
        independent_trigonometric_energy=trig,symbolic_and_scalar_checks=scalars,
        conditions=['rho<=1/8','radius_cost<=1/2','sigma<=1/4'],
        formulas=dict(T='4 log N',delta='1/N',A='6 delta M+5 delta^2 M^2+(9/4)delta^4 M^4',
            rho='(36 delta^2 M^3+20 delta^3 M^4) exp(A)',
            radius_cost='12 delta M+(15/2)delta^2 M^2+2 delta rho T',
            sigma='6 M N^-3+5 M^2 N^-8+N rho',
            gradient_integral_cap='9 M+8 delta M^2+rho sqrt(2T)+2 sigma',
            fluctuation_price='Z0(exp(2 gradient_integral_cap)-1)'),
        complete_history_payment='analytic under all stated original conditions',
        horizontal_mean_retained=True,vertical_mean_zero_by_physical_reflection=True,
        all_generated_modes_retained=True,power_amplitude_regime=True,
        polynomial_Sobolev_propagator_refuted=False,claimed_novelty_over_all_literature=False,
        arbitrary_fixed_frequency_amplitude=False,arbitrary_data_payment=False,
        whole_space_transfer=False,new_Lean_declarations=False)
    payload=json.dumps(result,indent=2)+'\n'
    target=ROOT/'analytic_carrier_layer_results.json'
    if write: target.write_text(payload)
    else: require(target.read_text()==payload,'ACL10: fresh byte-identical receipt')
    print(json.dumps(dict(dependency_pins=len(dependencies),complete_error_fixtures=len(fixtures),
        high_frequency_energy_fixtures=len(energies),actual_generated_mean_retained=True,
        all_conditions_checked_for_integer_family=True,physical_history_proof='analytic',
        arbitrary_data_payment=False),indent=2))


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    main(parser.parse_args().write)
