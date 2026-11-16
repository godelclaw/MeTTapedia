"""Pay fixed-filter sources in the natural critical high-curl balance.

The all-prefix estimates and continuation transfer are analytic, not new
Lean certificates. Exact identities and a spatial differential fixture
retain the actual NS tangent; the fixture is not an evolved history.
The signed three-dimensional high-field renewal allowance remains open.
"""
import json
import numpy as np
import sympy as s
import mixed_parent_action as f
from full_history import cross


def exact_test_and_prices():
    q = s.Matrix(s.symbols('q0:3', real=True))
    G = s.Matrix(3, 3, s.symbols('G0:9', real=True))
    a, delta = s.symbols('a delta', positive=True)
    rho2 = delta**2+q.dot(q)
    B = a*(s.eye(3)-q*q.T/(2*rho2))
    BG = B*G
    curltest = s.Matrix([BG[2, 1]-BG[1, 2], BG[0, 2]-BG[2, 0], BG[1, 0]-BG[0, 1]])
    D = s.trace(G.T*B*G)
    symmetric = (BG+BG.T)/2
    nonnegative = 2*s.trace(symmetric.T*symmetric)
    nonnegative += a*a*(2*delta**2+q.dot(q))/(2*rho2**2)*sum(q.dot(G[:, j])**2 for j in range(3))
    f.zero(2*a*D-curltest.dot(curltest)-nonnegative,
           'the entropy curl test is paid by the SAME natural diffusion')
    H = s.Matrix(3, 3, s.symbols('H0:9', real=True))
    v = s.Matrix([H[2, 1]-H[1, 2], H[0, 2]-H[2, 0], H[1, 0]-H[0, 1]])
    HH = H*H
    convection = s.Matrix([HH[2, 1]-HH[1, 2], HH[0, 2]-HH[2, 0], HH[1, 0]-HH[0, 1]])
    for z in convection+H*v-s.trace(H)*v:
        f.zero(z, 'the high self block uses its OWN curl and zero divergence')
    x, y, nu, ad = s.symbols('x y nu a_delta', positive=True)
    f.zero(nu*x*x/4+2*ad*y*y/nu-s.sqrt(2*ad)*x*y
           -(s.sqrt(nu)*x/2-s.sqrt(2*ad/nu)*y)**2,
           'source absorption spends exactly one quarter of natural diffusion')
    sigma, r = s.symbols('sigma r', positive=True)
    L2 = 4*s.pi/(4*s.pi*sigma)**3*s.integrate(r**4*s.exp(-r*r/(2*sigma)), (r, 0, s.oo))/(4*sigma*sigma)
    f.zero(L2-3/(64*s.sqrt(2)*s.pi**s.Rational(3, 2)*sigma**s.Rational(5, 2)),
           'the whole-space smoothing constant is finite from original sigma')
    E, M, L, H0, cg, spent, time = s.symbols('E M L H c_geo spent time', positive=True)
    Ms = 2*L*s.sqrt(E)
    F = 4*L*E+M*s.sqrt(E)
    C = s.sqrt(2)*ad*(M+Ms)+cg
    bank = C*(2*E/nu-spent)+2*ad*F*F*(H0-time)/nu
    f.zero(s.diff(bank, spent)+C, 'the enstrophy allowance is never recharged')
    f.zero(s.diff(bank, time)+2*ad*F*F/nu, 'the prescribed horizon pays source work once')
    lam = s.symbols('lambda', positive=True)
    original = bank.subs({spent: 0, time: 0})
    scaled = original.subs({E:E/lam, M:lam**2*M, L:lam**s.Rational(5,2)*L,
                            ad:ad/lam, H0:H0/lam**2, cg:lam*cg}, simultaneous=True)
    f.zero(scaled-original, 'all known prices are critical; no arbitrary-data power gain is claimed')
    return {'pointwise_test': '|curl(a(v)v)|^2<=2a(v) d_v, with d_v the actual entropy Hessian density',
        'smoothing_constant_R3_squared': str(s.simplify(L2)),
        'all_prefix_commutator': '||[u.grad,P]b||2<=4 L_sigma E0',
        'all_prefix_force': '||F||2<=F_sigma=4 L_sigma E0+M1 sqrt(E0), F=[u.grad,P]b-P(u.grad h)',
        'actual_source_payment': '|integral F.curl(a(v)v)|<=nu Dv/4+2 a_delta F_sigma^2/nu',
        'parent_payment': '|T_parent|<=sqrt(2)a_delta(M1+M_sigma) Zeta',
        'known_bank': 'C_known(2E0/nu-integral Zeta)+(2a_delta F_sigma^2/nu)(H-t)>=0',
        'remaining_OPEN': 'integral[Rfine3D-(nu/2)Dv]<=K_natural(u0,nu,H) before EVERY actual prefix',
        'receiver': 'Av+Jknown+(nu/4)integral Dv<=Jknown(0)+K_natural; reconstruct Afull,Dfull with original fees',
        'scope': 'exact finite algebra; the PDE norm estimates are analytic, not a solved high-history bound'}


def spatial_balance():
    from kida_pelz_history import KidaPelzFlow
    m = KidaPelzFlow(48, .1, [])
    m.mask = np.ones_like(m.mask)  # No output mode of the NS tangent is removed.
    initial = m.initial
    N0 = m.rhs(initial)[0]+m.viscosity*m.ksq*initial
    state = initial+.1*N0
    time, sigma, delta = .3, .05, 10.
    heat = initial*np.exp(-m.viscosity*time*m.ksq)
    b = state-heat
    P = -np.expm1(-sigma*m.ksq)
    bh = P*b
    decode = lambda hat: m.ifft(hat).real
    derivative = lambda hat, j: decode(1j*m.k[j]*hat)
    gradient = lambda hat: np.array([derivative(hat, j) for j in range(3)]).swapaxes(0, 1)
    adv = lambda vel, grad: np.einsum('j...,ij...->i...', vel, grad)
    curl = lambda hat: decode(1j*cross(m.k, hat))
    integral = lambda value: float((2*np.pi)**3*np.mean(value))
    u = decode(state)
    gh = gradient(bh)
    gu = gradient(state)
    gb = gradient(b)
    gl = gradient((1-P)*b)
    href = gradient(heat)
    vhat = 1j*cross(m.k, bh)
    v = decode(vhat)
    gv = gradient(vhat)
    rho2 = delta*delta+np.sum(v*v, axis=0)
    a = 1.5/rho2**.25
    av = a*v
    product_b = m.fft(adv(u, gb))
    comm = decode((1-P)*product_b)-adv(u, gl)
    F = comm-decode(P*m.fft(adv(u, href)))
    parentgrad = gu-gh
    matrix = np.einsum('kl...,lj...->kj...', gh, parentgrad)
    parentcurl = np.array([matrix[2,1]-matrix[1,2], matrix[0,2]-matrix[2,0], matrix[1,0]-matrix[0,1]])
    densityD = a*(np.sum(gv*gv, axis=(0,1))
                  -np.sum(np.einsum('i...,ij...->j...', v, gv)**2, axis=0)/(2*rho2))
    D = integral(densityD)
    ut = m.rhs(state)[0]
    bt = ut+m.viscosity*m.ksq*heat
    vdot = curl(P*bt)
    lapv = decode(-m.ksq*vhat)
    pure_density = np.sum(av*adv(v, gh), axis=0)
    parent_density = -np.sum(av*parentcurl, axis=0)
    source_density = np.sum(av*curl(m.fft(F)), axis=0)
    point = vdot+adv(u, gv)-m.viscosity*lapv-adv(v, gh)+parentcurl-curl(m.fft(F))
    residual = integral(np.sum(av*vdot, axis=0))+m.viscosity*D
    residual -= integral(pure_density+parent_density+source_density)
    point_error = float(np.max(np.abs(point)))
    if point_error > 1e-9 or abs(residual) > 1e-8:
        raise ArithmeticError('complete actual-tangent high-curl balance fails')
    bg = a*(gv-v[:,None]*np.einsum('i...,ij...->j...',v,gv)[None,:]/(2*rho2))
    test = np.array([bg[2,1]-bg[1,2],bg[0,2]-bg[2,0],bg[1,0]-bg[0,1]])
    inequality_error = float(np.max(np.sum(test*test,axis=0)-2*a*densityD))
    if inequality_error > 1e-11:
        raise ArithmeticError('natural entropy-test square bound fails')
    ad = 1.5/np.sqrt(delta)
    F2 = integral(np.sum(F*F, axis=0))
    source = integral(source_density)
    price = m.viscosity*D/4+2*ad*F2/m.viscosity
    if abs(source)>price+1e-8:
        raise ArithmeticError('source exceeds the required-norm absorption price')
    return {'natural_diffusion':D,'pure_high_work':integral(pure_density),
        'parent_work':integral(parent_density),'source_work':source,
        'source_L2_squared':F2,'source_absorption_price':price,
        'pointwise_evolution_max_error':point_error,'integrated_balance_error':residual,
        'entropy_curl_test_max_positive_error':max(0.,inequality_error),
        'scope':'spatial identity with full NS tangent at a solenoidal two-field fixture; NOT an evolved same-datum history, time payment or PDE enclosure'}


if __name__ == '__main__':
    print(json.dumps({'exact':exact_test_and_prices(),'spatial_balance':spatial_balance()},
                     indent=2,sort_keys=True,allow_nan=False))
