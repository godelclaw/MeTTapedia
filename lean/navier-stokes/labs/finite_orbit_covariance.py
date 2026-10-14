#!/usr/bin/env python3
"""Finite spatial covariance retains coercivity, diffusion and complete work.

The covariance of eight translated copies controls the actual fourth
moment and has a nonnegative heat dissipation. Its NS balance also has
transport work. Equal complete heat-covariance fields can conceal opposite
physical work. The original-data pressure-free history price is analytic;
complete coupled-family and arbitrary-data history payment remain open.
"""
import argparse
import itertools
import json
from pathlib import Path

import sympy as sym
import reached_parent_renewal as incoming

m, f, rc = incoming.m, incoming.f, incoming.rc
Q, add, scale, require = incoming.Q, incoming.add, incoming.scale, incoming.require
expr = incoming.expr
ROOT = Path(__file__).resolve().parent
INPUT_PIN = '06f00fc5ccc649256e43d1b7ab722f3864dd31b6f96945015681792f626c74e5'


def inputs():
    path = ROOT/'reached_parent_renewal_results.json'
    require(m.p.incoming.c.digest(path) == INPUT_PIN,
            'FOC1: the actual reached-parent checkpoint retains its receipt')
    row = json.loads(path.read_text())
    require(m.p.incoming.c.digest(ROOT/'reached_parent_renewal.py') == row['source_sha256'],
            'FOC1: the complete physical recurrence retains its source')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and m.p.incoming.c.digest(ROOT/name) == pin,
                'FOC1: every inherited source and receipt remains pinned')
    incoming.inputs()
    return row


def average(a):
    """Exact average over G={0,pi}^3; this acts on observations, not NS sources."""
    return {k:v for k,v in a.items() if all(x % 2 == 0 for x in k)}


def covariance(u, v=None):
    if v is None:
        return [[average(f.mul(u[i], u[j])) for j in range(3)] for i in range(3)]
    return [[average(f.add(f.mul(u[i], v[j]), f.mul(v[i], u[j])))
             for j in range(3)] for i in range(3)]


def matrix_pair(C, D):
    return sum(m.pair(C[i][j], D[i][j]) for i in range(3) for j in range(3))


def stock(u):
    C = covariance(u)
    return (m.pair(f.trace(C), f.trace(C))+2*matrix_pair(C, C))/3


def variation(u, v):
    C, D = covariance(u), covariance(u, v)
    return Q(2,3)*m.pair(f.trace(C), f.trace(D))+Q(4,3)*matrix_pair(C, D)


def diffusion(u):
    C = covariance(u)
    E = f.trace(C)
    T = [[average(f.add(*(f.mul(f.diff(u[i], k), f.diff(u[j], k))
                         for k in range(3)))) for j in range(3)] for i in range(3)]
    grad_E = sum(m.pair(f.diff(E,k), f.diff(E,k)) for k in range(3))
    grad_C = sum(m.pair(f.diff(C[i][j],k), f.diff(C[i][j],k))
                 for i,j,k in itertools.product(range(3), repeat=3))
    return (Q(2,3)*grad_E+Q(4,3)*grad_C+Q(4,3)*m.pair(E, f.trace(T))
            +Q(8,3)*matrix_pair(C,T))


def universal_algebra():
    v = sym.Matrix(sym.symbols('v0:3', real=True))
    w = sym.Matrix(sym.symbols('w0:3', real=True))
    vv, ww, vw = v.dot(v), w.dot(w), v.dot(w)
    psi = (vv*ww+2*vw**2)/3
    require(sym.expand((vv**2+ww**2)/2-psi
                       -(vv-ww)**2/2-sym.Rational(2,3)*(vv*ww-vw**2)) == 0,
            'FOC2: the upper orbit bound retains its complete Cauchy remainder')
    require(sym.expand(psi.subs(dict(zip(w,v)))-vv**2) == 0,
            'FOC2: each diagonal orbit pair retains one full fourth moment')
    x = sym.symbols('x0:6', real=True)
    y = sym.symbols('y0:6', real=True)
    C = sym.Matrix([[x[0],x[3],x[4]],[x[3],x[1],x[5]],[x[4],x[5],x[2]]])
    D = sym.Matrix([[y[0],y[3],y[4]],[y[3],y[1],y[5]],[y[4],y[5],y[2]]])
    moment = lambda A:(sym.trace(A)**2+2*sym.trace(A*A))/3
    t = sym.symbols('t', real=True)
    derivative = sym.diff(moment(C+t*D), t).subs(t,0)
    require(sym.expand(derivative-sym.Rational(2,3)*sym.trace(C)*sym.trace(D)
                       -sym.Rational(4,3)*sym.trace(C*D)) == 0,
            'FOC2: the complete covariance receiver has its exact variation')
    thermal = sym.Rational(2,3)*4+sym.Rational(4,3)*4+sym.Rational(4,3)+sym.Rational(8,3)
    require(thermal == 12, 'FOC2: the maximum-controlled diffusion bound retains every term')
    E0,U0,nu = sym.symbols('E0 U0 nu', positive=True)
    require(sym.simplify(4*U0**3*sym.sqrt(E0/(2*nu)*E0/(2*nu))
                         -2*U0**3*E0/nu) == 0,
            'FOC2: the pressure-free absolute transport bank has its exact coefficient')
    return dict(coercivity='F/8<=Q_G<=F',
        heat='Q_G_prime+D_G=0; D_G>=D1_full/24',
        finite_orbit='C_G=average_G(u tensor u), E_G=tr C_G; Q_G=integral(E_G^2+2 tr C_G^2)/3',
        diffusion='D_G=(2/3)||grad E_G||2^2+(4/3)||grad C_G||2^2+(4/3)integral E_G tr T_G+(8/3)integral C_G:T_G; T_G=average_G sum_j grad_j u tensor grad_j u',
        analytic_premises='Translation invariance, positive orbit cross terms, integration by parts and PSD covariance give the uniform norm and heat estimates.')


def physical_balance(u):
    incoming.incoming.physical(u)
    N = rc.bilinear(u,u)
    pressure = f.tensor_pressure(f.tensor(u,u))
    pforce = scale(-1,f.grad(pressure))
    transport = scale(-1,[f.adv(u,a) for a in u])
    rc.equal_vectors(N,add(pforce,transport), 'FOC3: retain the complete canonical physical source')
    C = covariance(u)
    E = f.trace(C)
    actual_C = covariance(u, N)
    flux = [[f.add(*(f.diff(average(f.mul(u[k], f.mul(u[i],u[j]))), k)
                    for k in range(3))) for j in range(3)] for i in range(3)]
    pressure_C = covariance(u,pforce)
    f.same_matrices(actual_C, [[f.add(f.scale(-1,flux[i][j]),pressure_C[i][j])
                              for j in range(3)] for i in range(3)],
                    'FOC3: the covariance equation retains third moments and full pressure')
    lap = [f.lap(a) for a in u]
    require(not(variation(u,lap)+diffusion(u)),
            'FOC3: independent Laplacian variation reconstructs every viscous term')
    transport_work = (Q(2,3)*m.pair(m.dot(u,u),f.adv(u,E))
        +Q(4,3)*sum(m.pair(f.diff(C[i][j],k),f.mul(u[k],f.mul(u[i],u[j])))
                    for i,j,k in itertools.product(range(3),repeat=3)))
    require(not(transport_work-variation(u,transport)),
            'FOC3: spatial covariance variation retains the complete transport work')
    test = add([f.mul(E,a) for a in u],scale(2,f.matvec(C,u)))
    require(not(variation(u,pforce)-Q(4,3)*m.pair(pressure,rc.divergence(test))),
            'FOC3: integrated pressure retains its complete covariance test')
    rows = dict(F=m.fourth(u),Q=stock(u),nonlinear=variation(u,N),
                pressure=variation(u,pforce),transport=transport_work,D=diffusion(u),
                Dfull=-m.derivative(u,lap),energy=m.dot(u,u).get(f.ORIGIN,f.ZERO))
    return {k:str(expr(v)) for k,v in rows.items()}


def phase_fixtures():
    w = m.heat.se.sp.cy.seed(1)
    z = rc.bilinear(w,w)
    minus, plus = add(w,scale(-1,z)),add(w,z)
    rows = [physical_balance(u) for u in (minus,plus)]
    require(rows[0]['nonlinear']=='13/24' and rows[0]['pressure']=='-1/12'
            and rows[0]['transport']=='5/8' and rows[0]['D']=='131/8',
            'FOC4: favorable pressure can coexist with larger positive complete transport')
    require(rows[1]['nonlinear']=='-13/24' and rows[0]['Q']==rows[1]['Q']=='199/64',
            'FOC4: equal covariance resources have opposite complete nonlinear work')
    rc.equal_vectors(minus,scale(-1,m.reflection.translate(plus,(2,2,2))),
                     'FOC4: the two phases share the same retained initial slow parent')
    ring = f.QQ_I.poly_ring('q')
    q = ring.gens[0]
    heated = lambda u:[{k:q**sum(a*a for a in k)*v for k,v in a.items()} for a in u]
    hm,hp = heated(minus),heated(plus)
    f.same_matrices(covariance(hm),covariance(hp),
                    'FOC4: the complete spatial covariance agrees at EVERY heat clock')
    f.same_matrices(covariance(minus,rc.bilinear(minus,minus)),
                    [[f.scale(-1,v) for v in row] for row in covariance(plus,rc.bilinear(plus,plus))],
                    'FOC4: the same covariance has opposite actual noncaloric tangent')
    nu = Q(1,5000)
    for u,row in zip((minus,plus),rows):
        actual = add(scale(nu,[f.lap(v) for v in u]),rc.bilinear(u,u))
        jets,_ = m.heat.se.sp.cy.velocity_time_jets(u,nu,1)
        rc.equal_vectors(actual,jets[1], 'FOC4: independent NS recurrence retains the actual tangent')
        row['actual_Q_rate']=str(expr(variation(u,actual)))
    require(rows[0]['actual_Q_rate']=='64607/120000',
            'FOC4: positive viscosity retains the complete adverse rate')
    return dict(nu='1/5000',parent='w=(sin y,sin z,sin x), z=B(w,w)',phases=rows,
        heat_covariance_equal_for_all_tau=True,
        closure_limit='C_G and its entire heat-covariance forecast do not determine the actual nonlinear tangent. Third moments and joint pressure history remain necessary.')


def pressure_free_payment():
    w = m.p.base.old.original(1,0,1)
    z = rc.bilinear(w,w)
    u = add(w,scale(-1,z))
    row = physical_balance(u)
    require(not f.tensor_pressure(f.tensor(u,u)) and row['transport']=='1/8'
            and row['Q']=='251/192' and row['D']=='151/24',
            'FOC5: a genuine pressure-free triangular flow has positive observation transport')
    actual = add(scale(Q(1,5000),[f.lap(a) for a in u]),rc.bilinear(u,u))
    require(expr(variation(u,actual))==sym.Rational(14849,120000)
            and expr(m.derivative(u,actual))==-sym.Rational(17,8000),
            'FOC5: covariance can grow while the actual full fourth moment dissipates')
    row['actual_Q_rate']='14849/120000'
    row['actual_F_rate']='-17/8000'
    row['U0_squared']='3'
    return dict(fixture=row,actual_flow='u=(f(y,t),0,h(x,y,t)); f_t=nu f_yy, h_t+f h_x=nu Delta h; p=0',
        absolute_original_bank='B_abs=2 U0^3 E0/nu; integral_0^T |T_G|<=B_abs before EVERY original smooth prefix, independently of T',
        signed_original_bank='B_signed=F0-Q_G(u0)+6 U0^2 E0',
        complete_reserve='R=B_abs-integral_0^t |T_G|>=0; (Q_G+R)_prime+nu D_G<=0; F<=8(Q_G(u0)+B_abs)',
        analytic_premises='Mean-zero unforced periodic flow with grad p identically zero: the maximum principle gives ||u(t)||infty<=U0; kinetic energy gives integral E, integral G<=E0/(2nu). The triangular class supplies actual global examples at every finite amplitude.',
        scope='Favorable integrated pressure work alone does not imply grad p=0. This price does not cover the complete independent coupled family.')


def covariance_series(U,V,order):
    return [[[average(f.add(*(f.mul(U[a][i],V[n-a][j]) for a in range(n+1))))
              for j in range(3)] for i in range(3)] for n in range(order+1)]


def work_series(U,V,order):
    C = covariance_series(U,U,order)
    CV,VC = covariance_series(U,V,order),covariance_series(V,U,order)
    D = [[[f.add(CV[n][i][j],VC[n][i][j]) for j in range(3)] for i in range(3)] for n in range(order+1)]
    return [sum(Q(2,3)*m.pair(f.trace(C[a]),f.trace(D[n-a]))
                +Q(4,3)*matrix_pair(C[a],D[n-a]) for a in range(n+1)) for n in range(order+1)]


def reached_family():
    ring = f.QQ_I.poly_ring('A','B','C','nu')
    A,B,C,nu = ring.gens
    w = add(scale(A,m.p.base.old.original(1,0,0)),scale(B,m.p.base.old.original(0,1,0)),scale(C,m.p.base.old.original(0,0,1)))
    U = incoming.coefficients(w,nu,4)
    N = [add(*(rc.bilinear(U[a],U[n-a]) for a in range(n+1))) for n in range(4)]
    L = [[f.lap(v) for v in u] for u in U]
    covariance_t = covariance_series(U,U,4)
    qs = [sum(m.pair(f.trace(covariance_t[a]),f.trace(covariance_t[n-a]))
              +2*matrix_pair(covariance_t[a],covariance_t[n-a]) for a in range(n+1))/3 for n in range(5)]
    ns,ds = work_series(U,N,3),work_series(U,L,3)
    require(all(not((n+1)*qs[n+1]-nu*ds[n]-ns[n]) for n in range(4)),
            'FOC6: every original coefficient retains the full actual covariance balance')
    require(not ns[0] and not(ns[1]+A*A*C**4/2) and not(ns[2]-3*A*A*C**4*nu),
            'FOC6: every nondegenerate independent cosine datum has a depleting first full return')
    require(not(ns[3]+A*A*C*C*(100*A*A*B*B-3240*A*A*C*C+23*B**4-22*B*B*C*C+29160*C*C*nu*nu)/3240),
            'FOC6: later complete geometry and viscosity remain in the original return')
    return dict(original='(A cos y+B cos z,0,C cos x)',Q_coefficients=[str(expr(v)) for v in qs],
        complete_nonlinear_coefficients=[str(expr(v)) for v in ns],unit_heat_coefficients=[str(expr(v)) for v in ds],
        analytic_scope='The complete bill depletes on one original local interval when AC is nonzero. No later sign or prescribed-horizon family payment follows from these derivatives.')


def invariant_subsector():
    w = m.heat.se.sp.cy.seed(1)
    u = add(w,scale(-1,rc.bilinear(w,w)))
    dilated = [{tuple(2*x for x in k):v for k,v in a.items()} for a in u]
    row = physical_balance(dilated)
    require(all(average(a)==a for a in dilated) and row['Q']==row['F']=='399/64'
            and row['pressure']=='2' and row['transport']=='0' and row['D']=='267/2',
            'FOC7: the invariant even-frequency sector retains the original full pressure problem')
    require(expr(variation(dilated,add(scale(Q(1,5000),[f.lap(a) for a in dilated]),rc.bilinear(dilated,dilated))))==sym.Rational(19733,10000),
            'FOC7: positive physical growth survives inside the filter-fixed sector')
    return dict(fixture=row,actual_Q_rate='19733/10000 at nu=1/5000',
        analytic_invariance='Translations commute with actual NS. Uniqueness preserves G-invariant initial data on every smooth prefix; then C_G=u tensor u, Q_G=F, T_G=0 and D_G=D1_full for the entire history.',
        scope='Finite covariance is a coercive observation, not a strict reduction of every arbitrary-data pressure history. A scale-dependent repair must pay all transitions and returned outputs.')


def main(args):
    row = inputs()
    result = dict(universal=universal_algebra(),phase_comparison=phase_fixtures(),
                  pressure_free=pressure_free_payment(),original_family=reached_family(),invariant_sector=invariant_subsector())
    dependencies = dict(row['dependencies_sha256'])
    for name in ('reached_parent_renewal.py','reached_parent_renewal_results.json'):
        dependencies[name]=m.p.incoming.c.digest(ROOT/name)
    receipt=dict(source_sha256=m.p.incoming.c.digest(Path(__file__)),input_receipt_sha256=INPUT_PIN,
        dependencies_sha256=dependencies,**result,complete_pressure_free_payment_analytic=True,
        complete_independent_family_paid=False,complete_original_nonlinear_history_paid=False,
        arbitrary_data_paid=False,new_Lean_PDE_certificate=False)
    payload=json.dumps(receipt,indent=2)+'\n'
    target=ROOT/'finite_orbit_covariance_results.json'
    if args.write:
        target.write_text(payload)
    else:
        require(target.read_text()==payload,'FOC8: fresh exact replay retains every source and receipt byte')
    print(json.dumps(dict(dependency_pins=len(dependencies),complete_viscous_payment_analytic=True,
        complete_pressure_free_transport_payment_analytic=True,heat_covariance_closure_refuted=True,
        full_coupled_and_arbitrary_data_payment=False,new_Lean_PDE_certificate=False),indent=2),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    main(parser.parse_args())
