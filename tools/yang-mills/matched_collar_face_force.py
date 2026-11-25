"""Exact force at one good face in the periodic matched Wilson trial.

The stored field uses the actual ordered kernels in a common Cartan circle.
The complete winding curvature factor is evaluated on all sign frequencies.
Rational arithmetic encloses the cost and its angle derivative. The script
only certifies the stated trial field and does not minimize over profiles.
"""
import argparse
from fractions import Fraction as F
from itertools import product
from math import isqrt
from pathlib import Path
import json

import matched_collar_reverse_trial as trial


def times(c, z):
    return (c*z[0], c*z[1])


def inner(a, b):
    return a[0]*b[0]+a[1]*b[1]


def angle_derivative(z, orientation):
    return (-orientation*z[1], orientation*z[0])


def block_mean_derivative(u, side, x, direction, pivot, orientation):
    origin = tuple(2*v for v in x)
    total = trial.ZERO
    for corner in trial.CORNERS:
        start, connector = trial.prefix(u, origin, corner, side)
        assert connector == trial.ONE
        end = trial.step(start, direction, side)
        first, second = (start, direction), (end, direction)
        incidence = int(first == pivot) + int(second == pivot)
        word = trial.mul(u[first], u[second])
        total = trial.add(total, angle_derivative(word, orientation*incidence))
    return times(F(1,16), total)


def norm_interval(z):
    square = trial.normsq(z)*trial.SCALE**2
    lo = isqrt(square.numerator//square.denominator)
    return F(lo,trial.SCALE),F(lo+1,trial.SCALE)


def winding_energy_derivative(u, pivot, orientation):
    derivative = F(0)
    for d,e in trial.PLANES:
        weights = {}
        for x in trial.CORNERS:
            terms = trial.plaquette_slots(x,d,e,2)
            incidence = sum(s for edge,s in terms if edge == pivot)
            value = trial.plaquette(u,x,d,e,2)
            chord = trial.add(value,(-F(1),F(0)))
            weights[x] = chord, angle_derivative(value, orientation*incidence)
        for f in trial.CORNERS:
            z,dz = trial.ZERO,trial.ZERO
            for x,(c,dc) in weights.items():
                s = 1-2*(sum(a*b for a,b in zip(f,x))%2)
                z = trial.add(z,times(s,c))
                dz = trial.add(dz,times(s,dc))
            derivative += trial.coefficient(f,d,e)*inner(z,dz)/16
    return derivative


def certify(data):
    r = data['denominator']
    seed = tuple(data['seed'])
    cell = tuple(data['good_cell'])
    face = tuple(data['face'])
    lam = F(data['lambda_num'], data['lambda_den'])
    assert (seed,cell,face)==((1,0,0,0),(0,0,1,1),(0,2))
    u = trial.field(2, data['current_roots'], r)
    older = trial.field(4, data['older_roots'], r)
    trial.make_cell_flat(u,cell)
    slots = trial.plaquette_slots(cell,*face,2)
    pivot,orientation = next((edge,s) for edge,s in slots[1:3] if not trial.is_tree(*edge))
    assert pivot not in trial.cell_root_support(seed)
    assert all(pivot not in dict(trial.plaquette_slots(cell,d,e,2))
               for d,e in trial.PLANES if (d,e)!=face)
    erased = trial.erase(u,seed)
    assert erased[pivot]==u[pivot]
    witness = max(2-2*trial.plaquette(u,seed,d,e,2)[0] for d,e in trial.PLANES)
    assert witness > F(9,25)
    min_rad = min(trial.normsq(trial.block_mean(older,x,d,4))
                  for x in trial.CORNERS for d in trial.DIR)
    one = (0,0,0,0)
    for d in trial.DIR:
        min_rad = min(min_rad,trial.normsq(trial.block_mean(u,one,d,2)))
    assert min_rad > F(16,25)

    x,d = pivot
    incoming = -4*inner(angle_derivative(u[pivot],orientation),trial.block_mean(older,x,d,4))
    kinetic = lam*(winding_energy_derivative(u,pivot,orientation)
                   -winding_energy_derivative(erased,pivot,orientation))
    outgoing_lo = outgoing_hi = F(0)
    for d in trial.DIR:
        m = trial.block_mean(u,one,d,2)
        dm = block_mean_derivative(u,2,one,d,pivot,orientation)
        a,b = norm_interval(m)
        assert a>0
        radial = sorted((inner(m,dm)/a,inner(m,dm)/b))
        outgoing_lo += 4*(radial[0]-dm[0])
        outgoing_hi += 4*(radial[1]-dm[0])
    lo, hi = incoming+kinetic+outgoing_lo,incoming+kinetic+outgoing_hi
    assert F(19,100)<lo<=hi<F(1,5)

    wilson_lo = wilson_hi = 0
    for x in product(range(4),repeat=4):
        for d,e in trial.PLANES:
            a,b = trial.bound(1-trial.plaquette(older,x,d,e,4)[0])
            wilson_lo += a
            wilson_hi += b
    old_a = trial.soft_cost_bounds(older,u,4)
    old_b = trial.soft_cost_bounds(older,erased,4)
    cur = trial.soft_cost_bounds(u,{(one,d):trial.ONE for d in trial.DIR},2)
    e,e0 = trial.reference_energy(u),trial.reference_energy(erased)
    cost_lo = (wilson_lo+(1-lam)*old_a[0]+lam*old_b[0]+cur[0]+lam*(e[0]-e0[1]))/trial.SCALE
    cost_hi = (wilson_hi+(1-lam)*old_a[1]+lam*old_b[1]+cur[1]+lam*(e[1]-e0[0]))/trial.SCALE
    assert -F(1,500) < cost_lo <= cost_hi < -F(1,1000)
    return {
        'lambda':str(lam), 'face':list(face), 'good_cell':list(cell),
        'pivot':[list(pivot[0]),pivot[1]], 'pivot_orientation':orientation,
        'minimum_mean_squared_lower':'16/25', 'seed_chord_squared_lower':'9/25',
        'derivative_dyadic':[trial.bound(lo)[0],trial.bound(hi)[1]],
        'cost_dyadic':[trial.bound(cost_lo)[0],trial.bound(cost_hi)[1]],
        'dyadic_denominator':trial.SCALE,
        'decimal_derivative':[float(lo),float(hi)],
        'decimal_cost':[float(cost_lo),float(cost_hi)],
        'decimal_incoming_derivative':float(incoming),
        'decimal_kinetic_derivative':float(kinetic),
        'decimal_outgoing_derivative_left':float(outgoing_lo),
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('data',type=Path,nargs='?',default=Path(__file__).with_suffix('.json'))
    info = json.loads(parser.parse_args().data.read_text())
    print(json.dumps(certify(info),indent=2))
