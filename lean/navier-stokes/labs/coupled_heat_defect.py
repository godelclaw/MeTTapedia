#!/usr/bin/env python3
"""The full stretching-defect equation for an original heat subtraction.

Finite Fourier fixtures check every pressure, parent and diffusion term.
General evolution and integration are analytic. Nontrivial state fixtures
are not asserted to be reached from the special three-parent initial datum.
The arbitrary-history payment is still open.
"""

from fractions import Fraction as Q
import hashlib
import json
import math
from pathlib import Path

import coupled_caloric_return as cc
import pressure_memory_diffusion as pm

f, require = cc.f, cc.require


def addv(*values):
    return [f.add(*(a[i] for a in values)) for i in range(3)]


def scale(a, vector):
    return [f.scale(f.QQ_I(a),v) for v in vector]


def quadratic(M, left, right):
    return f.dot(left,f.matvec(M,right))


def mean(field):
    return Q(str(pm.mean(field)))


def rate_fixture(u, heat, nu, name):
    b = addv(u,scale(-1,heat))
    B, H, G = f.jac(b), f.jac(heat), f.jac(u)
    xi, zeta = f.curl(b), f.curl(heat)
    pressure = f.tensor_pressure(f.tensor(u,u))
    P = f.hess(pressure)
    rhs = addv(scale(nu,[f.lap(v) for v in u]),cc.c.nonlinear(u))
    bd = addv(rhs,scale(-nu,[f.lap(v) for v in heat]))
    Bd, xid = f.jac(bd), f.curl(bd)
    RB = pm.matrix_scale(-1,pm.matrix_add(f.matmul(B,H),f.matmul(H,B),
                         f.matmul(H,H),pm.matrix_adv(u,H)))
    Rxi = addv(f.matvec(H,xi),f.matvec(G,zeta),
               scale(-1,[f.adv(u,v) for v in zeta]))
    gradient_rate = pm.matrix_add(pm.matrix_scale(f.QQ_I(nu),
                         [[f.lap(a) for a in row] for row in B]),
                         pm.matrix_scale(-1,f.matmul(B,B)),pm.matrix_scale(-1,P),RB)
    f.same_matrices(pm.matrix_add(Bd,pm.matrix_adv(u,B)),gradient_rate,
                    'Complete actual material gradient law')
    curl_rate = addv(scale(nu,[f.lap(v) for v in xi]),f.matvec(B,xi),Rxi)
    for actual,expected in zip(addv(xid,[f.adv(u,v) for v in xi]),curl_rate):
        f.equal(actual,expected,'Complete actual material curl law')
    literal = mean(f.add(quadratic(B,xid,xi),quadratic(Bd,xi,xi),quadratic(B,xi,xid)))
    self_geometry = mean(quadratic(f.matmul(pm.transpose(B),B),xi,xi))
    pressure_work = -mean(quadratic(P,xi,xi))
    curl_parent = mean(f.add(quadratic(B,Rxi,xi),quadratic(B,xi,Rxi)))
    gradient_parent = mean(quadratic(RB,xi,xi))
    mixed = Q(0)
    for k in range(3):
        dx = [f.diff(v,k) for v in xi]
        dB = pm.matrix_diff(B,k)
        mixed += mean(f.add(quadratic(B,dx,dx),quadratic(dB,dx,xi),quadratic(dB,xi,dx)))
    diffusion = -2*nu*mixed
    require(literal == self_geometry+pressure_work+curl_parent+gradient_parent+diffusion,
            'Independent literal cubic derivative equals every retained material term')
    return dict(name=name, gradient_square_production=str(self_geometry),
                full_pressure_work=str(pressure_work), curl_parent_work=str(curl_parent),
                gradient_parent_work=str(gradient_parent), mixed_diffusion_work=str(diffusion),
                literal_stretching_rate=str(literal),
                complete_velocity_modes=len(set().union(*u)),
                complete_pressure_modes=len(pressure))


def main():
    original = cc.initial(sine=False)
    source = cc.c.nonlinear(original)
    returned = cc.c.linearized(original,source)
    fixtures = []
    for q, a, beta, nu in [(Q(3,4),Q(1,5),Q(1,13),Q(1)),
                          (Q(1,2),Q(-1,7),Q(1,9),Q(2,7))]:
        heat = scale(q,original)
        u = addv(heat,scale(a,source),scale(beta,returned))
        row = rate_fixture(u,heat,nu,'complete coupled state identity; reachability not assumed')
        require(any(u[1]) and row['full_pressure_work'] != '0',
                'Delayed transverse parent and full pressure remain informative')
        fixtures.append(row)
    # Include the next generated modes so the integrated diffusion contraction
    # is nonzero. This polynomial state checks an identity, not reachability
    # of the polynomial at its displayed time.
    nu, age = Q(2,7), Q(1,8)
    jets, _ = cc.c.velocity_time_jets(original, f.QQ_I(nu), 4)
    state = addv(*(scale(age**j/Q(math.factorial(j)),v)
                   for j,v in enumerate(jets)))
    heat = scale(Q(31,32),original)
    row = rate_fixture(state,heat,nu,
                       'complete polynomial state identity; reachability not assumed')
    require(row['mixed_diffusion_work'] != '0',
            'The complete mixed diffusion contraction is independently exercised')
    fixtures.append(row)
    fixtures.append(rate_fixture(original,original,Q(2,7),'actual original time: b=0'))
    triangular = cc.initial((2,0,3),sine=False)
    triangular_source = cc.c.nonlinear(triangular)
    triangle = rate_fixture(addv(scale(Q(1,2),triangular),scale(Q(1,3),triangular_source)),
                            scale(Q(1,2),triangular),Q(1),'invariant triangular structural control')
    require(all(triangle[k] == '0' for k in ('gradient_square_production','full_pressure_work',
                'curl_parent_work','gradient_parent_work','mixed_diffusion_work','literal_stretching_rate')),
            'Complete triangular cancellation retains every physical term')
    fixtures.append(triangle)
    report = dict(
        notation='u=h+b, H=grad h, B=grad b, G=H+B, xi=curl b, zeta=curl h, P=Hess p(u)',
        heat='h_t=nu Delta h, with the same original datum and heat age across every physical seam',
        retained_gradient_source='R_B=-BH-HB-H^2-u.grad H',
        retained_curl_source='R_xi=H xi+G zeta-u.grad zeta',
        material_gradient='D_u B=nu Delta B-B^2-P+R_B',
        material_curl='D_u xi=nu Delta xi+B xi+R_xi',
        full_work_rate='g(b)_prime=integral xi^T(B^T B-P)xi+R_xi^T B xi+xi^T B R_xi+xi^T R_B xi-2nu sum_k[(partial_k xi)^T B partial_k xi+(partial_k xi)^T partial_k B xi+xi^T partial_k B partial_k xi]',
        forecast_defect='eta_prime is this complete rate minus G_lead_prime; no pressure, parent or mixed diffusion sign is discarded',
        fixtures=fixtures,
        scope='general PDE identities analytic on smooth periodic flows or whole-space flows with the required integrability; exact full finite-Fourier checks; no remainder payment or new Lean theorem',
        OPEN='a signed upper estimate for the complete higher return, valid on all available same-datum prefixes',
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    print(json.dumps(report,indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
