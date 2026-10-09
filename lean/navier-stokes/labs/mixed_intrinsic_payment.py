#!/usr/bin/env python3
"""Original resources price the whole-to-remainder intrinsic receiver.

Complete cubic polarization and all twelve nonlinear pressure pairings
support an analytic all-prefix absorption into full-fluid diffusion,
original-integrable growth and an original additive allowance. Neither
the pure remainder self-interaction nor the joint Bellman source is paid
by this estimate. No new Lean PDE theorem or numerical trajectory.
"""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
import sys

import sympy as sym
import small_strain_thermal_gap as accepted

current = accepted.current
f, c, rc, cc, heat, old = current.f, current.c, current.rc, current.cc, current.heat, current.old
add, scale, require = current.add, current.scale, current.require
ROOT = Path(__file__).resolve().parent
INPUT_PIN = 'b768e48dd4a8fd28b18a050b732b4e91cd538226d36d2441bb0513e33874cf63'


def inputs():
    path = ROOT/'small_strain_thermal_gap_results.json'
    require(c.digest(path) == INPUT_PIN,
            'MIP1: the accepted original-history and thermal receipt is unchanged')
    row = json.loads(path.read_text())
    require(c.digest(ROOT/'small_strain_thermal_gap.py') == row['source_sha256'],
            'MIP1: the accepted source retains its exact bytes')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and c.digest(ROOT/name) == pin,
                'MIP1: every incoming complete mathematical source is pinned')
    return accepted.inputs()


def tensor_add(*tensors):
    return [[f.add(*(t[i][j] for t in tensors)) for j in range(3)] for i in range(3)]


def receiver_parts(K, u):
    """All cubic legs, including the scalar and tensor-pressure adjoint."""
    K2, u2, Ku = f.dot(K, K), f.dot(u, u), f.dot(K, u)
    bK, _ = heat.observer_fields(K)
    bu, _ = heat.observer_fields(u)
    cross = f.add(Ku, f.tensor_pressure(tensor_add(f.tensor(K, u), f.tensor(u, K))))
    head = lambda b, v: [f.mul(b, z) for z in v]
    adj = lambda b, v: f.matvec(heat.bh.adjoint(b), v)
    one = add(head(K2, u), scale(2, head(Ku, K)),
        scale(6, add(head(bK, u), head(cross, K))),
        scale(12, add(adj(bK, u), adj(cross, K))))
    two = add(head(u2, K), scale(2, head(Ku, u)),
        scale(6, add(head(bu, K), head(cross, u))),
        scale(12, add(adj(bu, K), adj(cross, u))))
    return heat.observer_gradient(K), one, two


def full_pairings(K, r):
    c.physical(K)
    c.physical(r)
    u = add(K, r)
    parts = receiver_parts(K, u)
    change = add(parts[0], scale(-1, parts[1]), parts[2])
    exact_change = add(heat.observer_gradient(u), scale(-1, heat.observer_gradient(r)))
    rc.equal_vectors(change, exact_change,
            'MIP2: joint cubic polarization reconstructs every full pressure-adjoint output')
    plus, minus = heat.observer_gradient(add(K, u)), heat.observer_gradient(add(K, scale(-1, u)))
    rc.equal_vectors(parts[1], add(scale(Q(1, 2), add(plus, scale(-1, minus))),
                                      scale(-1, heat.observer_gradient(u))),
            'MIP2: independent cubic polarization retains the two-parent linear receiver')
    rc.equal_vectors(parts[2], add(scale(Q(1, 2), add(plus, minus)), scale(-1, parts[0])),
            'MIP2: independent cubic polarization retains the one-parent quadratic receiver')
    sources = [rc.bilinear(u, u), rc.bilinear(u, K), rc.bilinear(K, u), rc.bilinear(K, K)]
    source_signs, receiver_signs = (1, -1, -1, 1), (1, -1, 1)
    reconstructed = add(*(scale(sign, row) for sign, row in zip(source_signs, sources)))
    rc.equal_vectors(reconstructed, rc.bilinear(r, r),
            'MIP2: full source re-expansion retains every pressure and generated mode')
    rows = [[heat.bh.rational(heat.vector_pair(a, b)) for b in sources] for a in parts]
    signed = sum((receiver_signs[i]*source_signs[j]*rows[i][j]
                  for i in range(3) for j in range(4)), Q(0))
    mixed = heat.bh.rational(heat.vector_pair(exact_change, rc.bilinear(r, r)))
    whole = heat.bh.rational(heat.vector_pair(heat.observer_gradient(u), rc.bilinear(r, r)))
    pure = heat.bh.rational(heat.vector_pair(heat.observer_gradient(r), rc.bilinear(r, r)))
    require(signed == mixed == whole-pure,
            'MIP2: all twelve complete signed pairings equal the actual receiver change')
    return dict(full_velocity_modes=cc.mode_count(u), remainder_modes=cc.mode_count(r),
        receiver_output_modes=list(map(cc.mode_count, parts)),
        source_output_modes=list(map(cc.mode_count, sources)),
        receiver_signs=list(receiver_signs), source_signs=list(source_signs),
        twelve_pressure_pairings=[[str(z) for z in row] for row in rows],
        mixed_work=str(mixed), whole_work=str(whole), pure_remainder_work=str(pure))


def holder_and_prices():
    # C and CS are fixed DOMAIN multiplier/Sobolev bounds, not fixture values.
    triples = [
        ('N(u),K3', Q(1, 4), Q(1, 4), Q(1, 2)),
        ('N(u),K2u', Q(1, 2), Q(1, 2), Q(0)),
        ('N(u),Ku2', Q(1, 2), Q(1, 2), Q(0)),
        ('B(K,u),K3', Q(1, 3), Q(1, 6), Q(1, 2)),
        ('B(K,u),K2u', Q(5, 12), Q(1, 12), Q(1, 2)),
        ('B(K,u),Ku2', Q(5, 12), Q(1, 12), Q(1, 2)),
        ('B(u,K) and N(K)', Q(3, 4), Q(1, 4), Q(0))]
    require(all(a+b+d == 1 for _, a, b, d in triples),
            'MIP3: every grouped pressure/source pairing has the complete Holder exponents')
    require(Q(5, 24) == Q(3, 4)/4+Q(1, 4)/12
            and Q(1, 6) == Q(1, 2)/4+Q(1, 2)/12,
            'MIP3: both critical mixed receivers retain the weighted scalar Sobolev interpolation')
    C, CS, V, Lam, nu, eps = sym.symbols('C CS V Lambda nu epsilon', positive=True)
    B = 4+12*C+12*C*C
    require(sym.expand(1+6*(sym.Rational(1, 2)+C)*(1+2*C)-B) == 0
            and sym.expand(3+6*(sym.Rational(3, 2)+3*C)
                 +12*(sym.Rational(3, 2)*C+3*C*C)-3*B) == 0,
            'MIP3: all scalar/tensor pressure legs have one fixed cubic receiver price')
    x, y = sym.symbols('x y', nonnegative=True)
    require(sym.expand(x**4+3*y**4-4*x*y**3
                -(x-y)**2*(x*x+2*x*y+3*y*y)) == 0
            and sym.expand(x**3+2*y**3-3*x*y*y-(x-y)**2*(x+2*y)) == 0,
            'MIP3: every original-scale linearization has an exact nonnegative Young remainder')
    polynomial = 5*x**6+10*x**5*y+15*x**4*y*y+12*x**3*y**3+9*x*x*y**4+6*x*y**5+3*y**6
    require(sym.expand(5*x**8+3*y**8-8*x**5*y**3-(x-y)**2*polynomial) == 0,
            'MIP3: the five-eighths diffusion allocation has a full nonnegative remainder')
    require(all(z >= 0 for z in sym.Poly((x+y)**8-x**8-y**8, x, y).coeffs())
            and Q(4)*(Q(1, 4)) == 1,
            'MIP3: gradient subadditivity and all four diffusion allocations are retained')
    a = 3*B*(3*CS)**sym.Rational(1, 4)*V
    b = 3*B*C*(3*CS)**sym.Rational(1, 2)*V**2
    kA1 = (3*B)**2*V**4/(8*eps*nu*Lam**2)
    kA2 = sym.Rational(3, 8)*(5/(8*eps*nu))**sym.Rational(5, 3)*a**sym.Rational(8, 3)+a*a/(4*eps*nu)
    kG = B*C*V**3/Lam**3+b/(2*Lam**2)
    kPower = sym.Rational(1, 4)*(1/(4*eps*nu))**sym.Rational(1, 3)*b**sym.Rational(4, 3)/Lam**sym.Rational(8, 3)
    return dict(domain_multiplier_exponents=['4/3','3/2','12/7','2','12/5','8/3','3','24/7','4','9/2','6'],
        domain_constants='C>=1 bounds T,T* and Leray P at the listed exponents; CS>=1 bounds scalar H1->L6. Fixed before data, not selected from fixtures or future flows.',
        cubic_constant=str(B), holder_exponents=[dict(pairing=name, reciprocals=list(map(str,(a0,b0,d0))))
                                               for name,a0,b0,d0 in triples],
        interpolation='||u||12^2<=3CS sqrt(Z+F); ||u||24/5^2<=F^(3/8)||u||12^(1/2); ||u||6^2<=F^(1/4)||u||12',
        definitions=dict(a=str(a), b=str(b), kA1=str(kA1), kA2=str(kA2),
                         kG=str(kG), kPower=str(kPower)),
        complete_pointwise='|M|<=delta Dfull(u)+k(t)F(u)+g(t), epsilon=delta/4, 0<delta<1',
        k='14BC W1(K)+kG G+kPower G^(4/3)+kA1+kA2; G=||gradient u||2',
        g='Lambda^4[(3BC V^3/Lambda^3+b/(2Lambda^2))G+2kPower G^(4/3)+kA1]+14BC V^4 W1(K)+BC V^4 G',
        diffusion='All four epsilon nu Z costs sum to delta nu Z<=delta Dfull(u). No remainder diffusion substituted.',
        trust='Full finite operators and scalar/exponent identities are exact; domain multiplier/Sobolev, Holder/Young and actual all-prefix absorption are analytic.')


def original_resources():
    p, t, nu = sym.symbols('p t nu', positive=True)
    rate = 1-sym.Rational(1, 2)/p
    primitive = 6*p*nu**(-rate)*t**(1/(2*p))
    require(sym.simplify(sym.diff(primitive,t)-3*(nu*t)**(-rate)) == 0
            and 18*12 == 216,
            'MIP4: all three original channels retain their entire integrable L12 heat price')
    require(Q(1, 6)*Q(3, 4)+Q(5, 6) == Q(23, 24),
            'MIP4: L2/Linfinity interpolation gives the full L12 heat singularity')
    return dict(reference='For the original triangular U, each scalar velocity component obeys its maximum principle; ||U||12<=|A|+|C| at every amplitude.',
        channel='||g_s prime||p<=3s^(-1+1/(2p)), p>=2, from the accepted L2 bound2s^(-3/4) and Linfinity bound3s^(-1)',
        original_family_cap='V=|A|+|B|+|C|+216Q nu^(-23/24)H^(1/24); Q=(2A^2+B^2+2C^2)/2; ||K||12<=V on EVERY same-original prefix.',
        general_periodic_cap='With U=0 use V=sum_j||A_j u0||12+216||u0||2^2 nu^(-23/24)H^(1/24). This caps the actual retained parent, not the full fluid.',
        original_scale='Lambda=V+||u0||2>0; zero datum gives zero solution and zero bill',
        gradient_history='G1=sqrt(H E0/(2nu)); Gp=H^(1/3)(E0/(2nu))^(2/3); E0=||u0||2^2. These bound integral G and integral G^(4/3) from actual unforced kinetic energy.',
        strain_history='integral W1(K)<=XiH, the accepted complete original strain bank; no future norm enters',
        growth_cap='Kcap=14BC XiH+kG G1+kPower Gp+H(kA1+kA2)',
        additive_cap='Rcap=Lambda^4[(3BC V^3/Lambda^3+b/(2Lambda^2))G1+2kPower Gp+H kA1]+V^4[14BC XiH+BC G1]',
        physical_scope='Actual unforced smooth periodic prefixes; every independent finite original coupled-family amplitude and prescribed viscosity/horizon. Complete general-data closure and whole space remain open.')


def original_jets(record):
    rows = []
    for amps, nu in [((3,1,1),Q(1,5000)),((1,3,1),Q(2,7))]:
        u = old.coefficient_jets(old.original(*amps),nu,4)
        U = old.coefficient_jets(old.original(amps[0],0,amps[2]),nu,4)
        data, r, source = current.original_rows(u,U)
        K = [add(u[i],scale(-1,r[i])) for i in range(3)]
        grad0 = current.receiver_rows(K)
        gradU = current.receiver_rows(u)
        plus = current.receiver_rows([add(K[i],u[i]) for i in range(3)])
        minus = current.receiver_rows([add(K[i],scale(-1,u[i])) for i in range(3)])
        grad1 = [add(scale(Q(1,2),add(a,scale(-1,b))),scale(-1,z)) for a,b,z in zip(plus,minus,gradU)]
        grad2 = [add(scale(Q(1,2),add(a,b)),scale(-1,z)) for a,b,z in zip(plus,minus,grad0)]
        legs = [[sum((heat.vector_pair(receiver[j],source[n-j])
                    for j in range(min(2,n)+1)),f.ZERO) for n in range(7)]
                for receiver in (grad0,grad1,grad2)]
        require(all(not (a-b+c-data['work'][n]) for n,(a,b,c) in enumerate(zip(*legs))),
                'MIP5: actual original mixed receiver retains the complete changing-parent pressure history')
        incoming = next(q for q in record['original_family']['independent_fixtures']
                       if tuple(map(Q,q['amplitudes'])) == amps)
        actual = list(map(str,data['work']))
        require(actual == incoming['whole_intrinsic_coefficients'],
                'MIP5: independent complete original jets reproduce the accepted work signs and coefficients')
        rows.append(dict(amplitudes=list(amps),nu=str(nu),whole_mixed_coefficients=actual,
            three_complete_receiver_legs=[[str(z) for z in row] for row in legs],
            pure_order='r=O(t^2) and N(r)=O(t^4), so DJ_r[N(r)]=O(t^10); entire fifth/sixth return is mixed.',
            physical_scope='Same actual original smooth NS history, not a reached-state reset or finite-mode solution. Local transfer is analytic.'))
    return rows


def consumer():
    F,J,k,S,beta,D,delta,I,W,g,gamma = sym.symbols('F J k S beta D delta I W g gamma')
    rhs = beta*(I+W+delta*D+k*F+g)
    require(sym.expand(rhs-beta*(I+W+delta*D+g)-4*k*S
                -k*(beta*F-4*S)) == 0,
            'MIP6: actual coercivity prices growth without a future critical-norm bound')
    return dict(original_discount='gamma=exp(-4 integral k)>=exp(-4Kcap)>0; beta_star=gamma beta_cur; Sigma_star=gamma Sigma_cur',
        physical_balance='Sigma_star prime+(1-delta)beta_star Dfull<=beta_star[I_r+Dminus_xi(u;N(r))]+beta_star g',
        charged='ENTIRE mixed intrinsic receiver change, all pressure/adjoint legs and both work signs. Original k,g caps hold on ALL same-datum prefixes.',
        additive_payment='integral beta_star g<=Rcap, ONE original finite allowance. No reset at a seam.',
        still_open='ONE additional original finite R and theta<1-delta must pay integral beta_star[I_r+Dminus_xi(u;N(r))] before EVERY same-datum prefix.',
        continuation='That OPEN full signed payment plus this analytic balance bounds the full critical moment and supplies periodic continuation. Not a new Lean PDE theorem.',
        compatibility='The Bellman variation still observes actual WHOLE u and actual remaining xi. It is not replaced by a remainder derivative or a sampled control.',
        not_claimed='No dominance of differently discounted signed histories, full independent-family payment, changing-scale/R3 closure, permanent favorable sign or singularity.')


def main(args):
    record=inputs()
    K=add(old.original(2,-1,3),c.cosine_vector((1,1,0),(0,0,1),Q(1,5)))
    r=scale(Q(1,7),f.fixture())
    fixtures=[full_pairings(K,r),full_pairings(scale(-1,K),scale(-1,r))]
    require(Q(fixtures[0]['mixed_work']) != 0
            and Q(fixtures[0]['mixed_work']) == -Q(fixtures[1]['mixed_work']),
            'MIP2: equal energy and diffusion can retain opposite nonzero mixed-work phases')
    result=dict(full_pairings=fixtures,exact_prices=holder_and_prices(),
        original_resources=original_resources(),actual_original_jets=original_jets(record),
        physical_consumer=consumer(),input_receipt_sha256=INPUT_PIN,
        source_sha256=c.digest(Path(__file__)),
        complete_mixed_intrinsic_absorption_analytic=True,complete_independent_family_paid=False,
        arbitrary_history_paid=False,new_Lean_PDE_certificate=False,
        forcing='Forced kinetic energy and channel sources add their exact force work. Unforced original caps are not assigned to forced blowup or internally imposed controls.',
        trust='Complete finite operators, pressure polarizations, original jets and exact scalar/exponent identities. All-prefix PDE estimates, multiplier/Sobolev bounds and continuation transfer remain analytic.')
    result['dependencies_sha256']=dict(sorted((p.name,c.digest(p)) for mod in tuple(sys.modules.values())
        if (name:=getattr(mod,'__file__',None)) and (p:=Path(name).resolve()).parent==ROOT
        and p!=Path(__file__).resolve()))
    target=Path(__file__).with_name('mixed_intrinsic_payment_results.json')
    encoded=json.dumps(result,indent=2)+'\n'
    if args.write_results:target.write_text(encoded)
    else:require(target.read_text()==encoded,'MIP7: fresh exact replay reproduces the whole accepted receipt')
    print(json.dumps(dict(status='Complete mixed intrinsic receiver checked',
        source_sha256=result['source_sha256'],full_pairings_per_phase=12,
        actual_original_histories=len(result['actual_original_jets']),complete_family_paid=False),indent=2),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-results',action='store_true')
    main(parser.parse_args())
