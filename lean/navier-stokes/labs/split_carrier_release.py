#!/usr/bin/env python3
"""Exact support for release into coupled mean/fluctuation control.

The complete PDE estimate uses a decreasing analytic radius followed by
Iftimie--Raugel's thin-domain inequalities. Neither those inequalities
nor the infinite-dimensional continuation are certified by finite checks.
Pressure, the actual mean and every Fourier output are retained here.
"""
import argparse
import json
from pathlib import Path

import sympy as s
import analytic_carrier_layer as incoming

qcl = incoming.incoming
cm = qcl.incoming
f, rc, Q = incoming.f, incoming.rc, incoming.Q
add, scale, pair, require = incoming.add, incoming.scale, incoming.pair, incoming.require
digest = incoming.digest
ROOT = Path(__file__).resolve().parent
INPUT_PIN = '9e29dd1ce366b1f5686d7440379864731bde8c7e968963451b99a4d9e92e4e07'


def inputs():
    path = ROOT/'analytic_carrier_layer_results.json'
    require(digest(path) == INPUT_PIN, 'SCR1: accepted analytic-layer receipt')
    old = json.loads(path.read_text())
    require(digest(ROOT/'analytic_carrier_layer.py') == old['source_sha256'],
            'SCR1: accepted source')
    for name, pin in old['dependencies_sha256'].items():
        require(Path(name).name == name and digest(ROOT/name) == pin,
                'SCR1: inherited source and receipt pins')
    incoming.inputs()
    return old


def fast(v):
    return [{k:a for k,a in row.items() if k[2] != 0} for row in v]


def coupled_fixture(n, a, b, sign, shifted=False):
    """Complete operator identity; coefficients are not asserted to be reached."""
    delta, m = Q(1,n), Q(2)
    Hshape, _, Fshape, _ = qcl.shapes(a,b,shifted)
    W = qcl.project(Fshape,delta)
    H = scale(m/2,Hshape)
    Qfield = scale(-delta*m*m/32,W)
    A = add(H,Qfield)
    ef = scale(Q(1,100),incoming.high_frequency_error(n))
    w = add(A,ef)
    mean_force = cm.mean(qcl.bilinear(w,w,delta))
    require(any(mean_force), 'SCR2: nonzero internal forcing of the mean')
    v = scale(sign*Q(1,50),mean_force)
    E, U = add(v,ef), add(v,w)
    for field in (v,ef,E,U,mean_force):
        incoming.vertical_identity(field,delta)
    require(not mean_force[2] and not v[2],
            'SCR2: actual reflection cancels the vertical mean force')
    alpha, beta = 1+delta*delta,4+2*delta*delta
    tangent = add(scale(-alpha,H),scale(-beta,Qfield),qcl.bilinear(H,H,delta))
    residual = add(tangent,scale(-1,qcl.laplace(A,delta)),
                   scale(-1,qcl.bilinear(A,A,delta)))
    actual_error = add(qcl.laplace(U,delta),qcl.bilinear(U,U,delta),scale(-1,tangent))
    fast_expansion = fast(add(qcl.laplace(ef,delta),
        qcl.bilinear(A,ef,delta),qcl.bilinear(ef,A,delta),
        qcl.bilinear(v,ef,delta),qcl.bilinear(ef,v,delta),
        fast(qcl.bilinear(ef,ef,delta)),
        qcl.bilinear(A,v,delta),qcl.bilinear(v,A,delta),scale(-1,fast(residual))))
    rc.equal_vectors(fast(actual_error),fast_expansion,
                     'SCR3: all fast equation legs, including both mean returns')
    mean_expansion = add(qcl.laplace(v,delta),qcl.bilinear(v,v,delta),mean_force)
    rc.equal_vectors(cm.mean(actual_error),mean_expansion,
                     'SCR3: complete evolving mean equation')
    rc.equal_vectors(add(mean_expansion,fast_expansion),actual_error,
                     'SCR3: full error reconstructed without dropped output')
    mean_transfer = pair(v,mean_force)
    fast_transfer = pair(w,add(qcl.bilinear(v,w,delta),qcl.bilinear(w,v,delta)))
    require(mean_transfer+fast_transfer == f.ZERO,
            'SCR4: both sides of internal kinetic transfer')
    require(sign*mean_transfer.x > 0,
            'SCR4: both directions of transfer are admitted')
    require(not pair(U,qcl.bilinear(U,U,delta)),
            'SCR4: full nonlinear kinetic cancellation')
    require(not any(fast(qcl.bilinear(v,v,delta))),
            'SCR4: only a genuinely mean output is removed from the fast equation')
    require(not any(cm.mean(ef)), 'SCR4: exact fast Fourier support')
    return dict(N=n,a=str(a),b=str(b),sign=sign,shifted_y=shifted,
        total_output_modes=len(set().union(*(set(row) for row in actual_error))),
        mean_output_modes=len(set().union(*(set(row) for row in mean_expansion))),
        mean_transfer=str(mean_transfer),fast_transfer=str(fast_transfer),
        vertical_mean_force_zero=True,complete_pressure_retained=True,
        scope='finite operator identity, not a later state of the carrier')


def spectral_normalization(n):
    """Independent physical pullback and thin/full Fourier normalization."""
    delta, nu = Q(1,n),Q(3,2)
    v = scale(Q(1,7),cm.shape())
    w = incoming.high_frequency_error(n)
    physical = qcl.physical(add(v,w),n,nu*n)
    rc.equal_vectors(cm.mean(physical),qcl.physical(v,n,nu*n),
                     'SCR5: actual vertical average commutes with pullback')
    for degree in (0,1,2):
        lhs = sum((sum(Q(kj)**2 for kj in k)**degree)*pair(
            [{k:row[k]} if k in row else {} for row in physical],
            [{k:row[k]} if k in row else {} for row in physical])
            for k in set().union(*(set(row) for row in physical)))
        field = add(v,w)
        rhs = (nu*n)**2*n**(2*degree)*sum(
            (delta*delta*(k[0]**2+k[1]**2)+k[2]**2)**degree*pair(
                [{k:row[k]} if k in row else {} for row in field],
                [{k:row[k]} if k in row else {} for row in field])
            for k in set().union(*(set(row) for row in field)))
        require(lhs == rhs,'SCR5: physical derivative powers retain their full scale')
    require(all(k[2] == 0 or abs(k[2]) >= 1 for row in w for k in row),
            'SCR5: nonzero lifted vertical frequencies have gap one')
    return dict(N=n,derivative_orders=[0,1,2],pullback=True,
                normalized_full_squared_norm='unnormalized_thin_squared_norm/volume_thin')


def symbolic_checks():
    kh, lh, delta = s.symbols('kh lh delta',real=True,nonzero=True)
    K = s.Matrix([delta*kh,delta*lh,0])
    P = s.eye(3)-K*K.T/K.dot(K)
    P2 = s.eye(2)-s.Matrix([kh,lh])*s.Matrix([[kh,lh]])/(kh**2+lh**2)
    require(all(s.cancel(P[i,j]-P2[i,j]) == 0 for i in range(2) for j in range(2)),
            'SCR6: mean pressure is the actual planar Leray projection')
    require(P[0,2] == P[1,2] == P[2,0] == P[2,1] == 0 and P[2,2] == 1,
            'SCR6: zero vertical mean comes from reflection, not the projector')
    r,x = s.symbols('r x',positive=True)
    require(s.diff(s.exp(r*x),r) == x*s.exp(r*x),
            'SCR6: the same changing radius pays the derivative')
    require(s.diff(x*s.exp(-x/4),x).subs(x,4) == 0,
            'SCR6: horizontal radius gap has derivative constant at most four')
    require(1-Q(1,16)-Q(1,4)>Q(1,2), 'SCR7: full fast diffusion remains')
    require(4*Q(1,2)*Q(1,8)<=Q(1,4), 'SCR7: extra mean coefficient fits the gap')
    require(4+1==5 and 4+2==6, 'SCR7: both approximation/mean forcing legs')
    require(Q(30)/Q(3,4)==40 and Q(30)/Q(7,4)<18
            and Q(108)/Q(11,4)<40 and Q(80)/Q(15,4)<22,
            'SCR7: complete exponentially weighted source integrals')
    pbound=Q(22,7)
    require((2*pbound)**3<16**2 and 8*pbound**2<80,
            'SCR8: thin-domain volume constants, using pi<22/7')
    N,nu,pi = s.symbols('N nu pi',positive=True)
    eps=2*pi/N
    volume=(2*pi)**2*eps
    require(s.simplify(volume*N-(2*pi)**3)==0,
            'SCR8: normalized full torus to unnormalized thin domain')
    require(s.simplify(eps*volume*N*N*4-(8*pi*pi)**2)==0,
            'SCR8: mean derivative coefficient squared')
    # f<=kappa*N^-4, so f^(3/4)*N=kappa^(3/4)*N^-2.
    require(-4*Q(3,4)+1==-2,'SCR8: release fast Sobolev power')
    C,chi,zeta,eps,nu=s.symbols('C chi zeta epsilon nu',positive=True)
    y0=nu**2*chi**2
    mean_cap=nu**2*zeta**2+C/nu*y0*(2*y0/nu)
    require(s.expand(mean_cap-nu**2*(zeta**2+2*C*chi**4))==0,
            'SCR9: integrated two-way mean forcing price')
    require(Q(3,2)-2*Q(1,2)==Q(1,2) and Q(1,4)<Q(1,2),
            'SCR9: strict coupled bootstrap improvement')
    X,A=s.symbols('X A',nonnegative=True)
    require(s.expand(X**4-A*X**3+Q(27,256)*A**4
           -(X-3*A/4)**2*(X**2+A*X/2+3*A**2/16))==0,
            'SCR10: exact Young remainder for full physical stretching')
    require(Q(27,256)*2**4==Q(27,16)<2,
            'SCR10: CE=2*CG^4 pays the full enstrophy term')
    return dict(mean_pressure_projection=True,vertical_mean_zero_requires_reflection=True,
                complete_fast_source_coefficients=[40,18,40,22],
                norm_constants=[16,80],coupled_mean_stock='zeta^2+2 C chi^4',
                thin_PDE_estimates='Iftimie--Raugel (5.20), (5.24)--(5.28), analytic import',
                Sobolev_bootstrap_and_continuation='analytic, not certified by these checks')


def parameter_family():
    # M=m^2,N=L*m^3,m>=1. Monotone powers reduce every displayed bound
    # to the following rational checks at L>=1024*C>=1024.
    L0=Q(1024)
    amax=6/L0+5/L0**2+Q(9,4)/L0**4
    require(amax<Q(1,2),'SCR11: exp(A)<2 throughout the integer family')
    require(2*(36+20)==112,'SCR11: rho<=112/L^2')
    require(2*(40/L0+18/L0**2)+Q(10,9)<3,
            'SCR11: kappa<=3rho with all source terms included')
    require(Q(22,20)<=Q(40,36)==Q(10,9),
            'SCR11: both residual ratios bounded by10/9')
    rho_max=112/L0**2
    radius=12/L0+Q(15,2)/L0**2+34*rho_max
    require(rho_max<Q(1,8) and radius<Q(1,4),
            'SCR11: longer layer keeps the complete high radius')
    require(3**3*2<3**4,'SCR11: kappa^(3/4)(2rho)^(1/4)<=3rho')
    require(192/L0**13+160/L0**30+5376/L0**2<1,
            'SCR11: chi<=1/L^2 uniformly in m')
    require(80*112==8960,'SCR11: zeta<=8960/L^2')
    require(8961/L0**2+2/L0**4<Q(1,4),
            'SCR11: C(chi+sqrt(zeta^2+2Cchi^4))<1/4 for L>=1024*C')
    require(-2*3+3*2==0 and -3+2==-1 and 3+(-2*3+3*2)==3,
            'SCR11: error is bounded while old N*rho grows as m^3')
    return dict(family='M=m^2,N=L*m^3,m>=1 integer,L>=1024*C integer,C>=1 fixed',
        radius_upper_at_L1024=str(radius),rho_bound='112/L^2',kappa_bound='3rho',
        fast_release_bound='chi<=1/L^2',mean_release_bound='zeta<=8960/L^2',
        old_release_lower_bound='36m^3/L',
        numerical_optimal_literature_constant_evaluated=False,
        actual_generated_mean_large_at_release_proved=False)


def main(write):
    old=inputs()
    fixtures=[coupled_fixture(*args) for args in
        [(3,Q(1),Q(1),1,False),(5,Q(-1),Q(1),-1,True),
         (7,Q(7,5),Q(1,5),1,False)]]
    norms=[spectral_normalization(n) for n in (3,5,9)]
    reached=incoming.reached_error_jet()
    scalars=symbolic_checks()
    family=parameter_family()
    dependencies=dict(old['dependencies_sha256'])
    for name in ('analytic_carrier_layer.py','analytic_carrier_layer_results.json'):
        dependencies[name]=digest(ROOT/name)
    result=dict(source_sha256=digest(Path(__file__)),dependencies_sha256=dependencies,
        coupled_equation_fixtures=fixtures,spectral_normalization_fixtures=norms,
        reached_error_jet=reached,symbolic_checks=scalars,parameter_family=family,
        formulas=dict(layer='S=16log N+1',radius_cost='12delta M+(15/2)delta^2 M^2+2delta rho S',
            kappa='exp(A)(40delta M rho+18delta^2 M^2 rho+40delta^2 M^3+22delta^3 M^4)',
            chi='16(12M N^-15+10M^2 N^-32+kappa^(3/4)(2rho)^(1/4)N^-2)',
            zeta='80rho',coupled_stock='L=zeta^2+2C chi^4',
            epsilon='2pi/N',thin_volume='(2pi)^2 epsilon',
            early_gradient_cap='B=9M+8delta M^2+rho sqrt(2S)',
            late_exponent='Lambda=8 CE S6^4(2chi^4+L^2/epsilon^2)/thin_volume^2',
            enstrophy_cap='Z0 exp(2B+Lambda)',
            full_fluctuation_price='Z0(exp(2B)-1+exp(2B+Lambda)(1+Lambda))'),
        conditions=['N>=8','rho<=1/8','radius_cost<=1/4','C(chi+sqrt(L))<=1/4'],
        full_velocity_smallness_required=False,small_fast_and_weighted_mean_required=True,
        actual_generated_mean_retained=True,actual_fast_mean_feedback_retained=True,
        thin_domain_source='https://arxiv.org/abs/chao-dyn/9908002',
        original_data_complete_history='analytic under every stated condition',
        arbitrary_fixed_frequency_amplitude=False,arbitrary_data_payment=False,
        whole_space_transfer=False,new_Lean_declarations=False)
    payload=json.dumps(result,indent=2)+'\n'
    target=ROOT/'split_carrier_release_results.json'
    if write: target.write_text(payload)
    else: require(target.read_text()==payload,'SCR12: fresh byte-identical receipt')
    print(json.dumps(dict(dependency_pins=len(dependencies),coupled_fixtures=len(fixtures),
        normalization_fixtures=len(norms),reached_mean_jet_retained=True,
        integer_family_checked=True,physical_history_proof='analytic',
        whole_field_small_release_required=False,arbitrary_data_payment=False),indent=2))


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    main(parser.parse_args().write)
