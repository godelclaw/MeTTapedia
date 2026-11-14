"""Equal heat-source observations with opposite physical parent returns.

Actual local NS intervals and all-age heat identification are analytic.
Full pressure jets and signed source work are retained. Equal observations
here are initial-state observations, not equal actual boundary histories.
No arbitrary-data allowance, high-record recurrence or Galerkin flow.
"""
import hashlib
import json
from pathlib import Path
import sympy as s
from helical_parent_inventory import nonlinear, derivative, lap, interval
from helicity_renewal import f, pm, Q, modes, sobolev_pair, scale, add
from solenoidal_geometric_cost import harmonic, eqv
from cyclic_pressure_history import velocity_time_jets


def need(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(x, label):
    need(s.simplify(x) == 0, label)


def seed():
    c = lambda k: harmonic(k, 'cos')
    a = lambda k: harmonic(k)
    x, y, z, xx = (1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 0, 0)
    v = [f.add(c(y), f.scale(-1, a(y)), f.scale(-1, c(z)), a(z)),
         f.add(f.scale(-1, c(x)), c(xx), c(z), a(z)),
         f.add(f.scale(-1, c(x)), a(x), f.scale(-1, c(xx)), c(y), f.scale(-1, a(y)))]
    return scale(-1, v)


def main():
    u = seed()
    need(s.Matrix(modes(u)).rank() == 3, 'actual mean-zero data span all three directions')
    need(not any(k == f.ORIGIN for k in modes(u)), 'no mean-translation artifact')
    b = nonlinear(u)
    d = derivative(u, b)
    eqv(lap(b), derivative(u, lap(u)), 'the complete heat commutator vanishes')
    pieces = []
    for k in [(1, 0, 0), (2, 0, 0), (0, 1, 0), (0, 0, 1)]:
        pmodes = {k, tuple(-j for j in k)}
        pieces.append([{q: a for q, a in field.items() if q in pmodes} for field in u])
    full = [{}, {}, {}]
    for i, vi in enumerate(pieces):
        eqv(nonlinear(vi), [{}, {}, {}], 'one-coordinate transverse self-source vanishes')
        for j in range(i):
            child = derivative(vi, pieces[j])
            ki, kj = modes(vi)[0], modes(pieces[j])[0]
            rate = sum(q*q for q in ki)+sum(q*q for q in kj)
            if sum(a*b for a, b in zip(ki, kj)):
                eqv(child, [{}, {}, {}], 'same-axis cross-source is only a removed gradient')
            else:
                need(all(sum(q*q for q in k) == rate for k in modes(child)),
                     'all orthogonal-pair outputs have the exact heat exponent')
            full = add(full, child)
    eqv(full, b, 'all initial nonlinear pair outputs retained')
    need(not set(modes(u)) & set(modes(b)), 'heat forecasts have zero critical cubic work')
    K0, K1 = sobolev_pair(b, b, -1), sobolev_pair(b, b, 1)
    Y = s.simplify(2*sobolev_pair(b, d, -1))
    zero(K0-2*s.sqrt(2)-s.Rational(34, 25)*s.sqrt(5), 'the entire source inventory')
    zero(K1-4*s.sqrt(2)-s.Rational(34, 5)*s.sqrt(5), 'the entire source viscous cost')
    zero(Y-(4*s.sqrt(2)-s.sqrt(5))/10, 'positive signed Euler return, with no dropped child')
    need(interval(Y)[0] > 0, 'the two actual parent signs have distinct return rates')
    need(interval(128*Y-2*K1)[0] > 2, 'explicit positive-viscosity growth at amplitude 128 nu')

    pressure0 = None
    rates = []
    for sign in [1, -1]:
        us = scale(sign, u)
        eqv(nonlinear(us), b, 'both velocities have the SAME complete nonlinear source')
        eqv(derivative(us, b), scale(sign, d), 'the parent-source relation retains the sign')
        jets, pressures = velocity_time_jets(us, Q(1), 2)
        if pressure0 is None:
            pressure0 = pressures[0]
        else:
            f.equal(pressure0, pressures[0], 'the complete initial canonical pressures agree')
        eqv(jets[1], add(lap(us), b), 'the actual viscous NS tangent')
        source_rate = derivative(us, jets[1])
        eqv(source_rate, add(lap(b), scale(sign, d)),
            'same heat term but opposite actual nonlinear return')
        zero(2*sobolev_pair(b, source_rate, -1)+2*K1-sign*Y,
             'the exact full inventory derivative keeps viscosity and the hidden sign')
        zero(2*sobolev_pair(us, jets[1])+2*sobolev_pair(u, u, 3),
             'actual critical mass decays initially for both data')
        zero(2*pm.mean(f.dot(us, jets[1]))+2*pm.mean(f.dot(f.curl(u), f.curl(u))),
             'both actual flows retain the unforced energy identity')
        rates.append({'sign':sign, 'source_rate_modes':len(modes(source_rate)),
                      'velocity_jet_modes':[len(modes(q)) for q in jets],
                      'pressure_jet_modes':[len(q) for q in pressures]})

    # A direct positive-viscosity fixture, rather than only a homogeneity assertion.
    us = scale(128, u)
    jets, _ = velocity_time_jets(us, Q(1), 1)
    bs = nonlinear(us)
    actual = 2*sobolev_pair(bs, derivative(us, jets[1]), -1)
    zero(actual-128**4*(128*Y-2*K1), 'the full amplified physical tangent has the claimed rate')
    need(interval(actual)[0] > 2*128**4, 'the exact amplitude 128, viscosity 1 flow has strict growth')
    need(sobolev_pair(u, u) == s.Rational(15, 2)
         and sobolev_pair(u, u, 3) == s.Rational(27, 2), 'the matching critical resources')
    out = {
        'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'data':'u_sigma(0)=sigma A U; U is minus the displayed four-axis-wave datum; sigma=+/-1',
        'observation_scope':'initial observations and their auxiliary heat curves, not equal full actual NS boundary histories',
        'same_observations':'all quadratic velocity observations, full source b, full initial pressure, all heat-source ages, K,K1 and zero heat commutator',
        'K0':str(K0), 'K1':str(K1), 'Y':str(Y),
        'actual_inventory_rates':'K_prime_sigma(0)=-2nu A^4 K1+sigma A^5 Y',
        'explicit_positive_case':'A=128nu gives K_prime_plus>2nu A^4; K_prime_minus<0 on actual short positive-viscosity intervals',
        'physical_scope':'both critical mass and kinetic energy initially decrease; prepared data, not high original records or a singularity',
        'minimal_pair_repair':'retain sigma to reconstruct this first source return; not a closed model of subsequent NS evolution',
        'failed_claim':'Y is not determined by these initial observations; no finite-data-coefficient bound |Y|<=C_data ||heat_commutator||^p holds for p>0 without an additive allowance',
        'retained_possibility':'a worst-case bound allowing both signs, richer actual boundary histories or an original-data allowance is not refuted',
        'full_jet_reports':rates,
        'analytic_not_checked':'local NS interval transfer, all-age heat identity and homogeneity for arbitrary positive viscosity',
        'new_Lean_or_arbitrary_data_payment':False,
    }
    print(json.dumps(out,indent=2,sort_keys=True),flush=True)


if __name__=='__main__':
    main()
