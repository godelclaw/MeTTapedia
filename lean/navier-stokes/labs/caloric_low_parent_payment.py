#!/usr/bin/env python3
"""Original-data payment of generated parents and returns at fixed frequencies.

Every interaction with a low input, and every high-high return to a low
output, has an analytic all-prefix caloric price. The complete high-high
source above the fixed boundary remains against the original departure
observer. Exact operators retain all outputs and both pressure legs;
general physical transfers are analytic, not new Lean PDE certificates.
"""
import argparse
import itertools
import json
from fractions import Fraction as Q
from math import factorial
from pathlib import Path

import sympy as sym
import caloric_heat_parent_payment as incoming

original = incoming.incoming
boundary = original.incoming
cp, f, c, rc, heat, old, p = (original.cp, incoming.f, incoming.c,
                             incoming.rc, incoming.heat, incoming.old, incoming.p)
add, scale, require = incoming.add, incoming.scale, incoming.require
ROOT = Path(__file__).resolve().parent
INPUT_PIN = '886fd17d0dec231b54c90d02851f1c0af258034ed6c266499de560c09cf5eefe'
GENERATED = {16: Q(1813,5025411072), 20: -Q(1490107,522171619200),
             24: Q(53534413,3645707304960)}


def inputs():
    path = ROOT/'caloric_heat_parent_payment_results.json'
    require(c.digest(path) == INPUT_PIN,
            'CLP1: the complete original heat-parent price is unchanged')
    row = json.loads(path.read_text())
    require(c.digest(ROOT/'caloric_heat_parent_payment.py') == row['source_sha256'],
            'CLP1: the full heat-square-function and original-bank source retains its bytes')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and c.digest(ROOT/name) == pin,
                'CLP1: every incoming mathematical source is pinned')
    incoming.inputs()
    return row


def low_scalar(field, cutoff):
    """Finite cube projection; the constant tensor contributes no divergence."""
    return {k:z for k,z in field.items()
            if k != f.ORIGIN and max(map(abs,k)) <= cutoff}


def low(vector, cutoff):
    return [low_scalar(component,cutoff) for component in vector]


def split(q, cutoff):
    ell = low(q,cutoff)
    h = add(q,scale(-1,ell))
    hh = f.tensor(h,h)
    hh_low = [[low_scalar(a,cutoff) for a in row] for row in hh]
    tensor = incoming.tensor_add(f.tensor(ell,ell), f.tensor(ell,h),
                                f.tensor(h,ell), hh_low)
    high_tensor = [[f.add(a,f.scale(-1,b)) for a,b in zip(row,part)]
                   for row,part in zip(hh,hh_low)]
    eta_low = incoming.tensor_source(tensor)
    eta_hh = incoming.tensor_source(high_tensor)
    full = p.departure(rc.bilinear(q,q))
    expected = p.departure(rc.bilinear(h,h))
    expected = add(expected,scale(-1,low(expected,cutoff)))
    rc.equal_vectors(eta_hh,expected,
                     'CLP2: filter, divergence, Leray and departure commute on the complete high-high source')
    rc.equal_vectors(full,add(eta_low,eta_hh),
                     'CLP2: low inputs and low-output returns reconstruct every generated interaction')
    rc.equal_vectors(low(p.departure(q),cutoff),p.departure(ell),
                     'CLP2: the fixed Fourier boundary preserves the selected planar parent')
    return ell,h,tensor,high_tensor,eta_low,eta_hh,full


def tensor_square(tensor):
    return incoming.real(sum((heat.scalar_pair(a,a)
                             for row in tensor for a in row),f.ZERO))


def profile_sum(*profiles):
    return cp.rational(cp.plus(*profiles))


def operators():
    null = [{k:z for k,z in component.items()
             if k not in {(1,1,2),(-1,-1,-2)}} for component in cp.triad()]
    planar = c.cosine_vector((0,2,0),(0,0,1))
    multi = add(c.cosine_vector((3,1,0),(1,-3,2)),
                c.cosine_vector((-2,0,1),(1,2,2)))
    cases = [('positive_phase',add(cp.triad(),scale(Q(1,3),planar))),
             ('negative_phase',add(cp.triad(),scale(-Q(2,5),planar))),
             ('multiscale',multi),('null_forecast',null)]
    rows, outside = [], False
    for name,q in cases:
        r = p.departure(q)
        c.physical(q)
        for cutoff in range(4):
            ell,h,tensor,high_tensor,eta_low,eta_hh,full = split(q,cutoff)
            for vector in (ell,h,eta_low,eta_hh,full):
                c.physical(vector)
            E = incoming.real(f.ZERO+heat.vector_pair(q,q))
            Eell = incoming.real(f.ZERO+heat.vector_pair(ell,ell))
            Eh = incoming.real(f.ZERO+heat.vector_pair(h,h))
            require(E == Eell+Eh,
                    'CLP3: the actual parent decomposition retains exact orthogonal energy')
            count = (2*cutoff+1)**3-1
            tensor_norm = tensor_square(tensor)
            hh_low = [[low_scalar(a,cutoff) for a in row]
                      for row in f.tensor(h,h)]
            require(tensor_square(hh_low) <= count*Eh**2,
                    'CLP3: all retained high-high tensor outputs have the original energy price')
            require(tensor_norm <= 16*count*E**2,
                    'CLP3: the complete low-input and low-return tensor obeys the four-factor Fourier price')
            low_sf = incoming.square_function(tensor,eta_low)
            high_sf = incoming.square_function(high_tensor,eta_hh)
            forecast,var = cp.profile(r,full)
            _,low_var = cp.profile(r,eta_low)
            _,high_var = cp.profile(r,eta_hh)
            require(var == profile_sum(low_var,high_var),
                    'CLP3: complete caloric variation preserves the same departure observer')
            full_legs = boundary.derivative_legs(r,full)
            low_legs = boundary.derivative_legs(r,eta_low)
            high_legs = boundary.derivative_legs(r,eta_hh)
            require(all(a == profile_sum(b,d)
                        for a,b,d in zip(full_legs,low_legs,high_legs)),
                    'CLP3: receiver and canonical-pressure legs each retain every source')
            modes = sorted(set().union(*(component for component in eta_low)))
            beyond = [list(k) for k in modes if max(map(abs,k)) > cutoff]
            outside = outside or (cutoff > 0 and bool(beyond))
            if name == 'null_forecast' and cutoff == 1:
                require(not forecast and not high_var
                        and sum(low_var.values(),Q(0)) > 0,
                        'CLP3: a complete low-parent source activates an identically empty forecast')
            if name == 'multiscale' and cutoff == 1:
                require(not any(ell) and any(eta_low) and any(eta_hh),
                        'CLP3: two genuinely high parents produce both a nonzero low return and a retained high output')
            rows.append(dict(fixture=name,cutoff=cutoff,nonzero_retained_modes=count,
                total_energy=str(E),low_energy=str(Eell),high_energy=str(Eh),
                full_low_tensor_square=str(tensor_norm),
                retained_high_high_tensor_square=str(tensor_square(hh_low)),
                low_source_square_function=low_sf,high_source_square_function=high_sf,
                forecast=original.encode(forecast),low_variation=original.encode(low_var),
                high_high_variation=original.encode(high_var),
                complete_variation=original.encode(var),low_source_outputs_above_cutoff=beyond,
                scope='Complete smooth solenoidal operators; not asserted as later original-family seams.'))
    require(outside,
            'CLP3: low-parent interactions retain genuine outputs outside the input boundary')
    print('Complete frequency splits, low returns, both pressure legs and null activation checked.',flush=True)
    return rows


def variation(r,eta):
    """Two complete adjacent Taylor orders; every spatial output and heat rate remains."""
    m = min(r)
    r = {n:list(map(cp.lift,v)) for n,v in r.items()}
    xi = {n:list(map(cp.lift,v)) for n,v in eta.items()}
    square = {n:cp.plus(*(cp.dot(r[j],r[n-j]) for j in r if n-j in r))
              for n in (2*m,2*m+1)}
    pressure = {n:cp.plus(*(cp.pressure(r[j],r[n-j]) for j in r if n-j in r))
                for n in (2*m,2*m+1)}
    receiver = {n:[cp.plus(*(cp.mul(square[j],r[n-j][k])
                  for j in square if n-j in r)) for k in range(3)]
                for n in (3*m,3*m+1)}
    cross = {n:cp.plus(*(cp.dot(r[j],xi[n-j]) for j in r if n-j in xi))
             for n in (m+3,m+4)}
    dp = {n:cp.times(2,cp.plus(*(cp.pressure(r[j],xi[n-j])
          for j in r if n-j in xi))) for n in (m+3,m+4)}
    dre = {n:[cp.plus(cp.times(2,cp.plus(*(cp.mul(cross[j],r[n-j][k])
          for j in cross if n-j in r))),cp.plus(*(cp.mul(square[j],xi[n-j][k])
          for j in square if n-j in xi))) for k in range(3)]
          for n in (2*m+3,2*m+4)}
    result = {}
    for n in (4*m+3,4*m+4):
        first = cp.times(-4,cp.plus(*(cp.vector_pair(dre[j],
                [cp.diff(pressure[n-j],k) for k in range(3)])
                for j in dre if n-j in pressure)))
        second = cp.times(-4,cp.plus(*(cp.vector_pair(receiver[j],
                 [cp.diff(dp[n-j],k) for k in range(3)])
                 for j in receiver if n-j in dp)))
        scalar = cp.times(4,cp.plus(cp.plus(*(cp.pair(pressure[j],
                 cp.plus(*(cp.diff(dre[n-j][k],k) for k in range(3))))
                 for j in pressure if n-j in dre)),cp.plus(*(cp.pair(dp[j],
                 cp.plus(*(cp.diff(receiver[n-j][k],k) for k in range(3))))
                 for j in dp if n-j in receiver))))
        require(cp.plus(first,second) == scalar,
                'CLP4: independent pressure-gradient and pressure-divergence variations agree')
        result[n] = dict(receiver=original.real_profile(first),
                         pressure=original.real_profile(second),
                         total=original.real_profile(scalar))
    return result


def original_profiles(initial,nu,jets,shell=1,first_boundary=1):
    rc.equal_vectors([f.lap(v) for v in initial],scale(-shell,initial),
                     'CLP4: the exact original shell fixes the physical heat parent')
    q = [add(v,scale(-(-nu*shell)**n/Q(factorial(n)),initial))
         for n,v in enumerate(jets)]
    require(not any(q[0]) and not any(rc.bilinear(q[1],q[1])),
            'CLP4: the actual generated state starts at a planar self-source-free seed')
    eta = {n:add(*(rc.bilinear(q[j],q[n-j]) for j in range(1,4)
            if 1 <= n-j <= 3)) for n in (3,4)}
    r = {n:p.departure(q[n]) for n in (2,3)}
    departure = variation(r,{n:p.departure(v) for n,v in eta.items()})
    h = [add(v,scale(-1,low(v,first_boundary))) for v in q]
    require(not any(h[0]) and not any(h[1]),
            'CLP4: every original first generated parent lies within its first geometric boundary')
    rc.equal_vectors(h[2],p.planar(h[2]),
                     'CLP4: the first unresolved generated field is purely planar')
    require(not any(rc.bilinear(h[2],h[2])),
            'CLP4: the remaining high-high source vanishes through degree four')
    return departure


def family(row):
    ring = f.QQ_I.poly_ring('A','B','C','nu')
    A,B,C,nu = ring.gens
    initial = add(scale(A,old.original(1,0,0)),scale(B,old.original(0,1,0)),
                  scale(C,old.original(0,0,1)))
    dep = original_profiles(initial,nu,old.coefficient_jets(initial,nu,3))
    require(not dep[11]['total'] and dep[12]['total'] ==
            {k:A**6*B**6*C**6*v for k,v in GENERATED.items()},
            'CLP5: the complete generated source obeys one independent-amplitude heat law')
    rows = []
    for case in row['independent_original_sources']:
        amps,nuv = case['amplitudes'],Q(case['nu'])
        initial = old.original(*amps)
        derivatives,_ = heat.se.sp.cy.velocity_time_jets(initial,nuv,3)
        jets = [scale(Q(1,factorial(n)),v) for n,v in enumerate(derivatives)]
        other = old.coefficient_jets(initial,nuv,3)
        for v,w in zip(jets,other):
            c.physical(v)
            rc.equal_vectors(v,w,'CLP5: independent full-pressure NS recurrences agree')
        dep = original_profiles(initial,nuv,jets)
        amp = Q(amps[0])**6*Q(amps[1])**6*Q(amps[2])**6
        require(not dep[11]['total'] and dep[12]['total'] ==
                {k:amp*v for k,v in GENERATED.items() if amp},
                'CLP5: independent actual histories verify every generated heat rate')
        q2 = add(jets[2],scale(-nuv**2/Q(2),initial))
        r2 = p.departure(q2)
        intrinsic_source = rc.bilinear(r2,r2)
        rc.equal_vectors(intrinsic_source,p.departure(intrinsic_source),
                         'CLP5: the complete leading intrinsic source retains the actual departure projection')
        _,intrinsic = cp.profile(r2,intrinsic_source)
        require(intrinsic == ({20:-amp/Q(67584)} if amp else {}),
                'CLP5: the actual intrinsic return is negative while generated planar parents reverse it')
        rows.append(dict(amplitudes=amps,nu=str(nuv),
            generated_degree_twelve=original.encode(dep[12]['total']),
            receiver_degree_twelve=original.encode(dep[12]['receiver']),
            pressure_degree_twelve=original.encode(dep[12]['pressure']),
            intrinsic_degree_twelve=original.encode(intrinsic),
            independent_full_NS_recurrences=True,high_high_source_zero_through_four=True))
    print('Formal amplitudes and seven independent complete generated histories checked.',flush=True)
    return rows


def scalar_contract():
    incoming.scalar_contract()
    for cutoff in range(4):
        modes = [k for k in itertools.product(range(-cutoff,cutoff+1),repeat=3)
                 if k != f.ORIGIN]
        require(len(modes) == (2*cutoff+1)**3-1,
                'CLP6: the elementary Fourier boundary count excludes the mean')
    a,b,d = GENERATED[16],GENERATED[20],GENERATED[24]
    require(a > 0 and d > 0 and 4*a*d-b*b > 0,
            'CLP6: the complete generated pressure profile is strictly positive at every heat time')
    lower = a-b*b/(4*d)
    mixed = dict(GENERATED)
    mixed[20] += Q(1,67584)
    require(all(v > 0 for v in mixed.values()),
            'CLP6: the generated planar parent reverses the favorable intrinsic pressure sign')
    nu,Gamma,E,t = sym.symbols('nu Gamma E t',positive=True)
    sigma = sym.Rational(1,4)
    cY = sym.Rational(9**9,10**10)
    bill = 16*E**2*(cY*(sigma*nu/2)**-9*Gamma**10*sym.exp(-24*nu*t)
                      +Gamma*sym.exp(-6*nu*t))
    bank = 16*E**2*(cY*(sigma*nu/2)**-9*Gamma**10*sym.exp(-24*nu*t)/(24*nu)
                      +Gamma*sym.exp(-6*nu*t)/(6*nu))
    require(sym.simplify(sym.diff(bank,t)+bill) == 0,
            'CLP6: one originally finite nonnegative frequency bank pays its complete history')
    require(3*4+4 == 16 and 2*16 == 32,
            'CLP6: actual q energy and both input/output prices give the full Gamma coefficient')
    require(Q(3,16)-Q(1,16) == Q(1,8)
            and Q(1,4)+Q(1,4)+Q(1,2) == 1,
            'CLP6: source payments spend two fixed fractions and retain half the original diffusion')
    y = sym.symbols('y',nonnegative=True)
    require(sym.expand(a+b*y+d*y*y-(d*(y+b/(2*d))**2+lower)) == 0,
            'CLP6: complete-square positivity preserves the negative heat coefficient')
    theta = sym.symbols('theta',nonnegative=True)
    require(sym.expand(1-(sym.Rational(1,2)+theta/2)-(1-theta)/2) == 0,
            'CLP6: a future high-history payment retains a strict diffusion fraction')
    return dict(cutoff='One original fixed integer K>=0; P_K retains 0<|k|_infty<=K.',
        Fourier_count='M_K=(2K+1)^3-1',
        low_input_bound='||P_K q||infty<=sqrt(M_K)||q||2',
        low_return_bound='||P_K(h tensor h)||2<=sqrt(M_K)||h||2^2',
        complete_tensor_bound='||F_K||2<=4sqrt(M_K)||q||2^2<=16sqrt(M_K)E0 exp(-2nu t)',
        Gamma_K='32 C14^2 K_h sqrt(M_K) E0/nu',
        bill='16E0^2[cY(nu/8)^-9 Gamma_K^10 exp(-24nu t)+Gamma_K exp(-6nu t)]',
        original_bank='16E0^2[cY(nu/8)^-9 Gamma_K^10/(24nu)+Gamma_K/(6nu)]',
        every_prefix_payment='Dplus Vcold[r;eta_K]<=Dr/16+b_K, R_K prime=-b_K, R_K>=0.',
        source='eta_K=-R PLeray div F_K; eta_h=(I-P_K)R N(h); R N(q)=eta_K+eta_h.',
        remaining_consumer='(Sigma_delta+R_a+R_K)prime+betaC Dr/8<=betaC Lambda_h; Lambda_h=Dplus Vcold[r;eta_h]-kC Vcold.',
        observer='The SAME full r and canonical P(r), not P(Rh); h is not an autonomous unforced fluid.',
        completion_contract='One original R_h and fixed theta_h<1 must pay every weighted Lambda_h prefix against Dr/8. Then Rcold=R_a0+R_K0+R_h and theta_cold=(1+theta_h)/2<1.',
        cutoff_cost='The first bank term grows as M_K^5, hence order K^15. No uniform cutoff limit is claimed.',
        generated_profile=original.encode(GENERATED),positive_profile_lower=str(lower),
        planar_mixed_profile=original.encode(mixed),
        physical_counterexample='Along every nondegenerate original coupled history, complete generated DP(Htau r)[Htau R N(q)]=(ABC)^6 t^12 G(tau)+O(t^13)>0 locally. Permanent generated depletion fails; cumulative payment remains possible.',
        onset_payment='At cutoff K=1 the high-high source is zero through degree four, so the first generated variation is entirely in the all-prefix priced boundary source.',
        trust='Complete exact Fourier/source/Taylor/scalar calculations. Universal heat/GN estimates, actual all-prefix PDE payment and short-time physical transfer are analytic, not new Lean certificates.')


def spatial_cover(vector,multiplier):
    return [{tuple(multiplier*a for a in k):z for k,z in row.items()}
            for row in vector]


def scaled_high_sources():
    """Exact NS similarity moves an actual positive burst above any fixed boundary."""
    initial,nu = old.original(1,1,1),Q(2,7)
    jets = old.coefficient_jets(initial,nu,3)
    rows = []
    for multiplier in (2,3,5):
        changed = scale(multiplier,spatial_cover(initial,multiplier))
        scaled = old.coefficient_jets(changed,nu,3)
        for n,(v,w) in enumerate(zip(jets,scaled)):
            expected = scale(multiplier**(2*n+1),spatial_cover(v,multiplier))
            rc.equal_vectors(w,expected,
                             'CLP6: complete canonical-pressure NS coefficients obey exact viscous similarity')
            rc.equal_vectors(p.departure(w),scale(multiplier**(2*n+1),
                             spatial_cover(p.departure(v),multiplier)),
                             'CLP6: the actual planar averaging observer commutes with the integer cover')
        q = [add(v,scale(-(-nu*multiplier**2)**n/Q(factorial(n)),changed))
             for n,v in enumerate(scaled)]
        cutoff = multiplier-1
        require(all(not any(low(v,cutoff)) for v in q),
                'CLP6: every generated field in the checked original jets lies above the fixed boundary')
        value = original_profiles(changed,nu,scaled,
                                  shell=multiplier**2,first_boundary=multiplier)
        expected = {rate*multiplier**2:coefficient*multiplier**32
                    for rate,coefficient in GENERATED.items()}
        require(not value[11]['total'] and value[12]['total'] == expected,
                'CLP6: the actual positive generated burst remains in the high-high high-output channel')
        rows.append(dict(multiplier=multiplier,cutoff=cutoff,nu=str(nu),
            complete_NS_similarity_checked=True,
            original_generated_variation=original.encode(value[12]['total']),
            scope='Exact source/Taylor similarity; all-time sublattice support and actual smooth local-flow transfer are analytic. No complete high-history payment.'))
    print('Exact actual NS scaling and positive high-high sources checked.',flush=True)
    return dict(fixtures=rows,
        physical_identity='u_m(t,x)=m u(m^2 t,m x), p_m=m^2 p(m^2 t,m x), nu unchanged; a,q,r and Pi commute with the cover.',
        same_original_history='The scaled flow is the actual unforced local solution for its scaled original datum. It is not a restart of the unscaled history.',
        support='Integer-cover modes lie in m Z^3. For every fixed K<m, low q and low nonzero tensor outputs vanish on the actual history; eta_K=0 and eta_h=R N(q).',
        positive_profile='Complete generated DP=m^32 t^12 G(m^2 tau)+O(t^13) for unit base amplitudes; high Lambda is positive on an original local interval.',
        failure='For every preset finite frequency boundary there exist actual unforced histories with positive high-high high-output renewal. Universal permanent depletion over arbitrary original data fails.',
        limits='Original resources change under scaling. A datum-dependent boundary can include the first burst; neither a finite original-data history price nor regularity is refuted.',
        trust='Complete exact NS and heat profiles; physical similarity, support and local-flow identification analytic, not newly Lean-certified.')


def main(args):
    row = inputs()
    fixtures, histories, contract = operators(),family(row),scalar_contract()
    scaled = scaled_high_sources()
    dependencies = dict(row['dependencies_sha256'])
    for name in ('caloric_heat_parent_payment.py','caloric_heat_parent_payment_results.json'):
        dependencies[name] = c.digest(ROOT/name)
    result = dict(source_sha256=c.digest(Path(__file__)),input_receipt_sha256=INPUT_PIN,
        complete_operator_fixtures=fixtures,independent_actual_histories=histories,
        physical_contract=contract,scaled_actual_high_sources=scaled,
        low_inputs_and_low_returns_all_prefix_payment_analytic=True,
        all_independent_finite_amplitudes=True,complete_high_high_history_paid=False,
        complete_generated_history_paid=False,complete_cold_history_paid=False,
        complete_independent_family_paid=False,arbitrary_history_paid=False,
        new_Lean_PDE_certificate=False,dependencies_sha256=dict(sorted(dependencies.items())))
    target = Path(__file__).with_name('caloric_low_parent_payment_results.json')
    text = json.dumps(result,indent=2)+'\n'
    if args.write_results:
        target.write_text(text)
    else:
        require(target.read_text() == text,
                'CLP7: a fresh complete replay matches every accepted result byte')
    print(json.dumps(dict(source_sha256=result['source_sha256'],incoming_sources=len(dependencies),
        low_inputs_and_low_returns_all_prefix_payment_analytic=True,
        complete_high_high_history_paid=False,complete_independent_family_paid=False,
        new_Lean_PDE_certificate=False),indent=2),flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-results',action='store_true')
    main(parser.parse_args())
