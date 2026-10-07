#!/usr/bin/env python3
"""An aligned child's complete cost and the remaining physical history.

Exact Fourier identities retain every output and the full pressure. Scalar
identities check an analytic original-data payment and its continuation
consumer. A justified complete parameter space identifies the residual's
first signed return in actual NS jets. Local PDE interpretation, inequalities
and stochastic identification are analytic, not new Lean-certified results.
The complete residual history allowance and arbitrary-data bound remain open.
"""

from fractions import Fraction as Q
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys

import sympy as sy

import generated_parent_payment as gp
import pressure_memory_diffusion as pm

cc, c, f, require = gp.cc, gp.c, gp.f, gp.require


def shape():
    return [{}, {}, f.mul(cc.initial((0, 0, 1), sine=True)[2],
                          cc.initial((1, 0, 0), sine=False)[0])]


def lap(u):
    return [f.lap(a) for a in u]


def rational(value):
    return Q(str(value))


def complete_identities():
    original = cc.initial((2, 3, 5), sine=False)
    first = c.nonlinear(original)
    returned = c.linearized(original, first)
    next_return = c.addv(c.linearized(original, returned), c.scale(2, c.nonlinear(first)))
    phi = shape()
    cc.equal(c.nonlinear(phi), [{}, {}, {}], 'The aligned shear has no self nonlinearity')
    cc.equal(lap(phi), c.scale(-2, phi), 'The aligned shear has eigenvalue two')
    require(rational(c.pairing(phi, phi)) == Q(1, 4), 'Aligned kinetic norm')
    require(rational(c.pairing(phi, phi, gradient=True)) == Q(1, 2), 'Aligned gradient norm')
    require(rational(c.pairing(lap(phi), lap(phi))) == 1, 'Aligned dissipation norm')
    rows = []
    for alpha, beta, d, nu in ((Q(1, 4), Q(1, 32), Q(2, 3), Q(1)),
                                (Q(-1, 5), Q(1, 19), Q(-3, 7), Q(2, 7))):
        # These are full identity fixtures, not claimed reachable family states.
        u = c.addv(original, c.scale(f.QQ_I(alpha), first),
                   c.scale(f.QQ_I(beta), returned),
                   c.scale(f.QQ_I(alpha*beta), next_return))
        v, w = gp.select(u, True), gp.select(u, False)
        q = c.scale(f.QQ_I(d), phi)
        parent, r = c.addv(v, q), c.addv(w, c.scale(-1, q))
        cc.equal(c.addv(parent, r), u, 'Reconstruction retains the complete state')
        require(all(sum(a*a for a in k) >= 2 for row in r for k in row),
                'The residual retains the complete high-band gap')
        f.equal(f.trace(f.jac(r)), {}, 'The residual is solenoidal')
        N = c.nonlinear(u)
        F, Nv = gp.select(N, True), c.nonlinear(v)
        source = c.addv(F, Nv)
        ud = c.addv(c.scale(f.QQ_I(nu), lap(u)), N)
        pd = c.addv(c.scale(f.QQ_I(nu), lap(parent)), source)
        rd = c.addv(ud, c.scale(-1, pd))
        equation = c.addv(c.scale(f.QQ_I(nu), lap(r)), c.nonlinear(r),
                         c.linearized(parent, r), c.linearized(v, q), c.scale(-1, F))
        cc.equal(rd, equation, 'Complete residual evolution keeps the inherited source and full outputs')

        gw = rational(gp.literal_triple(w, w, w))
        gr = rational(gp.literal_triple(r, r, r))
        mixed = rational(c.pairing(c.scale(-1, lap(r)), c.linearized(q, r)))
        kinetic = rational(2*c.pairing(q, c.nonlinear(r)))
        linear = rational(c.pairing(q, c.linearized(q, r)))
        require(linear == 0, 'Kinetic polarization cancels the entire linear-in-residual term')
        require(gw-gr == mixed+kinetic, 'Complete cubic correction has exactly two retained terms')
        require(gw != gr, 'The cost-transfer fixture is informative')
        require(gr == rational(c.pairing(c.scale(-1, lap(r)), c.nonlinear(r))),
                'Independent residual vorticity and gradient work agree')

        B, V, G = f.jac(r), f.jac(parent), f.jac(u)
        xi, zeta = f.curl(r), f.curl(parent)
        pressure = f.tensor_pressure(f.tensor(u, u))
        P = f.hess(pressure)
        RB = pm.matrix_scale(-1, pm.matrix_add(f.matmul(B, V), f.matmul(V, B),
                   f.matmul(V, V), pm.matrix_adv(u, V), f.jac(source)))
        Rxi = c.addv(f.matvec(V, xi), f.matvec(G, zeta),
                    c.scale(-1, [f.adv(u, a) for a in zeta]),
                    c.scale(-1, f.curl(source)))
        Bd, xid = f.jac(rd), f.curl(rd)
        full_gradient = pm.matrix_add(pm.matrix_scale(f.QQ_I(nu),
                   [[f.lap(a) for a in row] for row in B]),
                   pm.matrix_scale(-1, f.matmul(B, B)), pm.matrix_scale(-1, P), RB)
        f.same_matrices(pm.matrix_add(Bd, pm.matrix_adv(u, B)), full_gradient,
                        'Residual material gradient retains full pressure and moving parents')
        full_curl = c.addv(c.scale(f.QQ_I(nu), lap(xi)), f.matvec(B, xi), Rxi)
        cc.equal(c.addv(xid, [f.adv(u, a) for a in xi]), full_curl,
                 'Residual material vorticity retains the complete inherited curl')
        quad = gp.quadratic
        direct_rate = rational(c.mean(f.add(quad(B, xid, xi), quad(Bd, xi, xi),
                                           quad(B, xi, xid))))
        own = rational(c.mean(quad(f.matmul(pm.transpose(B), B), xi, xi)))
        pressure_work = rational(-c.mean(quad(P, xi, xi)))
        inherited = rational(c.mean(f.add(quad(B, Rxi, xi), quad(B, xi, Rxi),
                                         quad(RB, xi, xi))))
        diffusion = Q(0)
        for k in range(3):
            dx, dB = [f.diff(a, k) for a in xi], pm.matrix_diff(B, k)
            diffusion -= 2*nu*rational(c.mean(f.add(quad(B, dx, dx),
                                  quad(dB, dx, xi), quad(dB, xi, dx))))
        require(direct_rate == own+pressure_work+inherited+diffusion,
                'The full residual stretching rate keeps every mixed diffusion contraction')
        rows.append(dict(nu=str(nu), aligned_amplitude=str(d),
                         complete_cubic_difference=str(gw-gr), mixed_gradient_work=str(mixed),
                         kinetic_work=str(kinetic), cancelled_linear_work=str(linear),
                         complete_residual_rate=str(direct_rate), own_geometry=str(own),
                         full_pressure=str(pressure_work), inherited_work=str(inherited),
                         signed_mixed_diffusion=str(diffusion),
                         scope='Complete identity fixture; no family reachability assertion'))
    return dict(cubic_transfer='g(w)-g(r)=<-Delta r,DN(q)r>+2<q,N(r)>',
                residual_equation='r_t=nu Delta r+N(r)+DN(v+q)r+DN(v)q-F; F=P1N(u)',
                retained_parent_equation='(v+q)_t=nu Delta(v+q)+S, S=F+N(v)',
                material_gradient_source='RB=-BV-VB-V^2-u.grad V-grad S, V=grad(v+q)',
                material_curl_source='Rxi=Vxi+Gzeta-u.grad zeta-curl S, zeta=curl(v+q)',
                fixtures=rows)


def payment_and_consumer():
    x, y = sy.symbols('x y', real=True)
    grad2 = (1-x)*(1-y)+x*y
    hess2 = 2*x*(1-y)+2*(1-x)*y
    require(sy.expand(1-grad2-(x*(1-y)+y*(1-x))) == 0,
            'For sin-squared coordinates in [0,1], the aligned gradient has operator norm at most one')
    require(sy.expand(2-hess2-2*grad2) == 0,
            'The aligned Hessian has Frobenius norm at most sqrt two')
    E0, nu, t, E, Z, chi0 = sy.symbols('E0 nu t E Z chi0', positive=True)
    M = E0/(2*nu)
    tail = sy.exp(-4*nu*t)*(t*t/(4*nu)+t/(8*nu**2)+1/(32*nu**3))
    require(sy.simplify(sy.diff(tail, t)+t*t*sy.exp(-4*nu*t)) == 0,
            'The explicit nonnegative tail pays the complete squared aligned-history envelope')
    Rq = 8*chi0*M*E/nu+8*chi0*M*E0**2*tail
    rate = sy.diff(Rq, t)-2*nu*Z*sy.diff(Rq, E)
    upper = 16*chi0*M*Z+8*chi0*M*E0**2*t*t*sy.exp(-4*nu*t)
    require(sy.simplify(rate+upper) == 0,
            'Actual kinetic dissipation pays the entire aligned geometric interaction bound')
    RD = 5*nu*chi0*E0**2*tail
    require(sy.simplify(sy.diff(RD, t)+5*nu*chi0*E0**2*t*t*sy.exp(-4*nu*t)) == 0,
            'The additional nonnegative tail pays the dissipation transfer')
    require(sy.expand(5*x*x/4+5*y*y-(x-y)**2-(x/2+2*y)**2) == 0,
            'The Hilbert-space dissipation transfer retains strict viscosity slack')
    price = sy.Rational(9, 8)*chi0*E0**2/nu**2+Rq.subs({t:0, E:E0})+RD.subs(t, 0)
    expected = chi0*(sy.Rational(169, 32)*E0**2/nu**2+E0**3/(8*nu**4))
    require(sy.simplify(price-expected) == 0, 'Complete initial price uses only original resources')
    Dw, Dq, gr, chi = sy.symbols('Dw Dq gr chi', real=True)
    combined = 2*chi*gr-sy.Rational(3, 2)*nu*chi*Dw-5*nu*chi*Dq
    remaining = 2*chi*gr-nu*chi*(sy.Rational(5, 4)*Dw+5*Dq)
    require(sy.expand(combined+nu*chi*Dw/4-remaining) == 0,
            'The residual-history contract implies the complete projected-gradient consumer')
    delta = sy.symbols('delta', real=True)
    step = sy.exp(-2*nu*delta)*sy.Symbol('d_start')+sy.Symbol('source_integral')
    require(sy.diff(step, sy.Symbol('d_start')) == sy.exp(-2*nu*delta),
            'An intermediate seam retains its inherited aligned state')
    heat = sy.exp(-2*nu*delta)
    require(sy.diff(heat, delta)+2*nu*heat == 0,
            'The aligned shape has its exact heat-semigroup factor')
    return dict(complete_geometric_bound='|g(w)-g(r)|<=4|d|Yr, Yr=||grad r||_2^2',
                actual_history_bound='|d(t)|<=E0*t*exp(-2nu*t)<=M=E0/(2nu)',
                residual_energy_bound='Yr<=2Ztotal+d^2, Ztotal=||grad u||_2^2',
                tail='I2=exp(-4nu*t)[t^2/(4nu)+t/(8nu^2)+1/(32nu^3)]',
                aligned_reserve='Rq=8chi0*M*E(t)/nu+8chi0*M*E0^2*I2(t)>=0',
                complete_payment='Rqprime+2chi|g(w)-g(r)|<=0 on every available smooth prefix',
                aligned_initial_price='chi0[4E0^2/nu^2+E0^3/(8nu^4)]',
                dissipation_transfer='Dr<=5Dw/4+5Dq, Dq=d^2',
                dissipation_reserve='RD=5nu*chi0*E0^2*I2(t)>=0, RDprime+5nu*chi*Dq<=0',
                residual_contract='OPEN: 2integral chi*g(r)<=nu*integral chi*Dr+Kr(u0,nu,H), before EVERY same-datum prefix',
                consumer='(J+Rq+RD)(t)+(nu/4)integral chi*Dw<=(J+Rq+RD)(0)+Kr',
                full_initial_price='chi0[169E0^2/(32nu^2)+E0^3/(8nu^4)]',
                order_one_bound='||grad u(t)||_2^2<=E0+full_initial_price+Kr',
                compatible_seam='d(t2)=exp[-2nu(t2-t1)]d(t1)+integral_t1^t2 exp[-2nu(t2-s)]a(s)c(s)ds; keep original clock, parents and spent stock',
                stochastic_role='q(t,x)=integral_0^t a(s)c(s) E[phi(x+sqrt(2nu)W_(t-s))]ds; linear identified child only, not the full NS reconstruction',
                scope='Analytic all-prefix physical payment for this aligned interaction; scalar checker is not a PDE or Brownian formalization')


def actual_residual_jets(amplitudes, nu):
    jets, pressure = gp.velocity_time_jets(cc.initial(amplitudes, sine=False), f.QQ_I(nu), 3)
    eA, eC = cc.initial((1, 0, 0), sine=False), cc.initial((0, 0, 1), sine=False)
    aa = [2*rational(c.pairing(v, eA)) for v in jets]
    cz = [2*rational(c.pairing(v, eC)) for v in jets]
    d = [Q(0)]
    for n in range(3):
        d.append(sum(math.comb(n, j)*aa[j]*cz[n-j] for j in range(n+1))-2*nu*d[n])
    phi = shape()
    r = [c.addv(gp.select(u, False), c.scale(-f.QQ_I(d[j]), phi))
         for j, u in enumerate(jets)]
    cc.equal(r[0], [{}, {}, {}], 'Residual initially zero')
    cc.equal(r[1], [{}, {}, {}], 'Actual child absorbs the complete first source')
    values = []
    for n in (6, 7):
        receipts = []
        for triple in (cc.triple, gp.literal_triple):
            total = 0
            for i, j in itertools.product((2, 3), repeat=2):
                k = n-i-j
                if 2 <= k <= 3:
                    total += math.factorial(n)//(math.factorial(i)*math.factorial(j)*math.factorial(k))*triple(r[i], r[j], r[k])
            receipts.append(rational(total))
        require(receipts[0] == receipts[1], 'Independent literal and gradient residual contractions agree')
        values.append(receipts[0])
    return values, dict(amplitudes=amplitudes, nu=str(nu), actual_child_derivatives=list(map(str, d)),
                        residual_stretching_derivatives_6_7=list(map(str, values)),
                        complete_velocity_modes=[len(set().union(*v)) for v in jets],
                        complete_pressure_modes=[len(p) for p in pressure])


def complete_family_onset():
    # The analytic zero-amplitude invariant classes and pi translations
    # justify this ENTIRE homogeneous parameter space, not a sparse fit.
    powers = [(a, b, c0, 10-a-b-c0) for a, b, c0 in itertools.product((2, 4, 6), repeat=3)
              if a+b+c0 <= 10]
    points = [(1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 1), (1, 2, 2),
              (1, 3, 1), (2, 1, 1), (2, 1, 2), (2, 2, 1), (3, 1, 1)]
    matrix = sy.Matrix([[a**i*b**j*c0**k for i, j, k, l in powers] for a, b, c0 in points])
    require(len(powers) == 10 and matrix.det() != 0, 'Complete residual parameter space is unisolvent')
    values, rows = {6:[], 7:[]}, []
    for point in points:
        observed, row = actual_residual_jets(point, Q(1))
        rows.append(row)
        for n, val in zip((6, 7), observed):
            values[n].append(sy.Rational(val.numerator, val.denominator))
        print(json.dumps(dict(completed_point=point, residual_derivative7=str(observed[1]))),
              file=sys.stderr, flush=True)
    coefficients = {}
    for n in (6, 7):
        observed = matrix.inv()*sy.Matrix(values[n])
        expected = sy.Matrix([sy.Rational(-35, 192) if n == 7 and power == (4, 2, 4, 0)
                              else 0 for power in powers])
        require(observed == expected, 'Full amplitude family has the depleting residual onset')
        coefficients[n] = [[*power, str(val)] for power, val in zip(powers, observed) if val]
    independent, row = actual_residual_jets((1, 1, 1), Q(2, 7))
    require(independent == [Q(0), Q(-35, 192)], 'Independent positive viscosity matches the entire residual coefficient')
    require(Q(-35, 192)/math.factorial(7) == Q(-1, 27648), 'Exact Taylor coefficient includes all factorials')
    return dict(complete_parameter_powers=powers, interpolation_determinant=str(matrix.det()),
                full_velocity_jet_order=3, fixtures=rows, independent_viscosity_fixture=row,
                family_derivative_coefficients=coefficients,
                actual_short_time='g(r(t))=-A^4*B^2*C^4*t^7/27648+O_(A,B,C,nu)(t^8)',
                actual_local_sign='Strictly negative on some actual short interval for every fixed ABC!=0 and nu>0',
                original_generated_sign='g(w(t))=13223*A^4*B^2*C^4*t^7/2903040+O(t^8)>0 initially',
                remaining='Later residual self-history and arbitrary scales are OPEN; the short-time sign is not a complete payment')


def main():
    return dict(complete_physical_identities=complete_identities(),
                all_prefix_payment_and_consumer=payment_and_consumer(),
                complete_actual_family_onset=complete_family_onset(),
                certification='Exact full Fourier/scalar identities and justified interpolation; physical inequalities, local intervals and stochastic interpretation analytic; no new Lean declarations',
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())


if __name__ == '__main__':
    print(json.dumps(main(), indent=2, sort_keys=True))
