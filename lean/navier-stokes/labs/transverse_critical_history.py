"""Transverse generated-curl histories and the two-component criterion.

The all-prefix source prices and continuation transfer are analytic, not
new Lean proofs. Exact NS jets retain full pressure; a spatial tangent
fixture is not an evolved history or a continuum enclosure. The finite
original-data transverse renewal allowance remains open.
"""
import json
import numpy as np
import sympy as s
import mixed_parent_action as f
import freeflight_critical as fc
from generated_curl_critical import datum, inner
from full_history import cross


def exact_transverse():
    x, y, z = s.symbols('x y z', real=True)
    delta, a = s.symbols('delta a', positive=True)
    r = s.Matrix([x, y, 0])
    Q = s.diag(1, 1, 0)
    rho2 = delta*delta+x*x+y*y
    B = a*(Q-r*r.T/(2*rho2))
    J = s.Matrix(3, 3, s.symbols('J0:9', real=True))
    BJ = B*J
    T = s.Matrix([BJ[2,1]-BJ[1,2], BJ[0,2]-BJ[2,0], BJ[1,0]-BJ[0,1]])
    D = s.trace(J.T*B*J)
    sym = (BJ+BJ.T)/2
    squares = 2*s.trace(sym.T*sym)+a*a*(2*delta*delta+x*x+y*y)/(2*rho2**2)*sum(r.dot(J[:,j])**2 for j in range(3))
    f.zero(2*a*D-T.dot(T)-squares, 'the transverse curl test has the same favorable diffusion bound')
    G = s.Matrix(3, 3, s.symbols('G0:9', real=True))
    v = s.Matrix([x, y, z])
    horizontal = (r.T*G*v)[0]
    block = (r[:2,0].T*G[:2,:2]*r[:2,0])[0]+z*r[:2,0].dot(G[:2,2])
    f.zero(horizontal-block, 'transverse production retains one tilting term and no separate axial compression')
    kx, ky, kz, p, q, n = s.symbols('kx ky kz p q n', real=True)
    k2 = kx*kx+ky*ky+kz*kz
    div = kx*p+ky*q+kz*n
    d1 = (-kz*ky*n+kz*kz*q)/k2
    d2 = (kz*kx*n-kz*kz*p)/k2
    reduced1 = (ky*(kx*p+ky*q)+kz*kz*q)/k2
    reduced2 = (-kx*(kx*p+ky*q)-kz*kz*p)/k2
    f.zero(k2*(d1-reduced1)+ky*div, 'first axial derivative is a multiplier of transverse curl under the ACTUAL divergence constraint')
    f.zero(k2*(d2-reduced2)-kx*div, 'second axial derivative retains the same divergence constraint')
    e3 = -kz*(kx*q-ky*p)/k2
    f.zero(e3-(kz*ky*p-kz*kx*q)/k2, 'axial compression is controlled by transverse vorticity in the full enstrophy estimate')
    return {'transverse_potential': 'Psi(v)=Phi_delta((v1,v2)), nonnegative convex; no pointwise control of v3 is claimed',
        'pure_production': 'integral a(vh)[vh.A vh+v3 vh.d]',
        'fine_production': 'integral a(vh)[vh.(Hcurl(P q)-Hdiv(eH))vh+v3 vh.dH]',
        'source_price': 'nu Dperp/4+2 a_delta F_sigma^2/nu with the SAME original F_sigma',
        'open': 'integral[Rperp_fine-(nu/2)Dperp]<=Kperp(u0,nu,H) before EVERY actual prefix',
        'full_continuation': 'Chae--Choe q=3: bound integral ||omega_h||3^2, then the existing full order-one consumers',
        'literature': 'https://ejde.math.txstate.edu/Volumes/1999/05/chae.pdf, Theorem 1; periodic adaptation is derived analytically'}


def actual_birth():
    u0 = datum(s.Rational(1,4))
    V, pressure = f.source(u0)
    B = f.vadd(V, f.vscale(-1, f.heat(V, s.Rational(1,2))))
    w = f.curl(B)
    gw = fc.mv(fc.grad(B), w)
    raw = s.factor(inner(w[:2], gw[:2]))
    coarse = s.Integer(0)
    H = [[{}, {}], [{}, {}]]
    for k, value in w[2].items():
        kx, ky, _ = k
        kh = kx*kx+ky*ky
        if not kh: continue
        for i,j,c in [(0,0,-kx*ky),(0,1,-ky*ky),(1,0,kx*kx),(1,1,kx*ky)]:
            H[i][j][k] = s.Rational(c,kh)*value
    coarse = s.factor(sum(inner([f.times(w[i],H[i][j])],[w[j]]) for i in range(2) for j in range(2)))
    fine = s.factor(raw-coarse)
    f.zero(raw-s.Rational(2,3)*inner(w,gw), 'cyclic symmetry verifies the transverse recipient selection')
    D = s.factor(f.energy([w[0],w[1],{}],1))
    f.zero(D-s.Rational(2,3)*f.energy(w,1), 'the transverse diffusion retains both complete component gradients')
    f.need(fine>0 and D>0, 'the entire first transverse fine source has positive work and retained early diffusion')
    S, nu, ad, volume = s.symbols('S nu ad volume', positive=True)
    chosen = 3*fine*S/(16*D)
    f.need(chosen/S<1, 'the chosen positive viscosity is in the uniform local interval range for S<=1')
    lower = volume*ad*fine*S**4/8-nu*volume*ad*D*S**3/3
    f.zero(lower.subs(nu,chosen)-volume*ad*fine*S**4/16,
           'the positive complete prefix retains ALL earlier natural transverse diffusion')
    return {'filter_original': 'sigma=log(2), fixed before the history; not a test of sigma=nu/M1',
        'pure_Born_mean':str(raw),'coarse_Born_mean':str(coarse),
        'fine_Born_mean':str(fine),'natural_diffusion_Born_mean':str(D),
        'positive_viscosity':str(chosen),'canonical_pressure_modes':len(pressure),
        'analytic_transfer':'bH=t P N(u0)+O(t^2), then an original small S and the stated positive viscosity give integral[Rperp_fine-nu Dperp/2]>=Vbox a_delta I S^4/16>0',
        'scope':'actual complete local NS prefix by analytic transfer; defeats free transverse price ONLY, not any finite original allowance or regularity'}


def spatial_balance():
    from kida_pelz_history import KidaPelzFlow
    m = KidaPelzFlow(48, .1, [])
    m.mask = np.ones_like(m.mask)
    N0 = m.rhs(m.initial)[0]+m.viscosity*m.ksq*m.initial
    state = m.initial+.1*N0
    heat = m.initial*np.exp(-.3*m.viscosity*m.ksq)
    b = state-heat
    P = -np.expm1(-.05*m.ksq)
    bh = P*b
    decode = lambda hat:m.ifft(hat).real
    grad = lambda hat:np.array([decode(1j*m.k[j]*hat) for j in range(3)]).swapaxes(0,1)
    adv = lambda vel,G:np.einsum('j...,ij...->i...',vel,G)
    curl = lambda hat:decode(1j*cross(m.k,hat))
    integral = lambda v:float((2*np.pi)**3*np.mean(v))
    u, v = decode(state), curl(bh)
    gh, gv = grad(bh), grad(1j*cross(m.k,bh))
    rho2 = 100.+np.sum(v[:2]*v[:2],axis=0)
    a = 1.5/rho2**.25
    test = a*v; test[2] = 0.
    comm = decode((1-P)*m.fft(adv(u,grad(b))))-adv(u,grad((1-P)*b))
    F = comm-decode(P*m.fft(adv(u,grad(heat))))
    C = grad(state)-gh
    M = np.einsum('kl...,lj...->kj...',gh,C)
    parent = np.array([M[2,1]-M[1,2],M[0,2]-M[2,0],M[1,0]-M[0,1]])
    densityD = a*(np.sum(gv[:2]*gv[:2],axis=(0,1))
        -np.sum(np.einsum('i...,ij...->j...',v[:2],gv[:2])**2,axis=0)/(2*rho2))
    D = integral(densityD)
    vdot = curl(P*(m.rhs(state)[0]+m.viscosity*m.ksq*heat))
    pure = np.sum(test*adv(v,gh),axis=0)
    parentwork = -np.sum(test*parent,axis=0)
    forcework = np.sum(test*curl(m.fft(F)),axis=0)
    residual = integral(np.sum(test*vdot,axis=0))+m.viscosity*D-integral(pure+parentwork+forcework)
    block = a*(v[0]*(gh[0,0]*v[0]+gh[0,1]*v[1])
               +v[1]*(gh[1,0]*v[0]+gh[1,1]*v[1])
               +v[2]*(v[0]*gh[0,2]+v[1]*gh[1,2]))
    error = float(np.max(np.abs(block-pure)))
    if abs(residual)>1e-8 or error>1e-10:
        raise ArithmeticError('actual transverse tangent balance or block reconstruction failed')
    source = integral(forcework)
    price = m.viscosity*D/4+3/np.sqrt(10)*integral(np.sum(F*F,axis=0))/m.viscosity
    if abs(source)>price+1e-8:
        raise ArithmeticError('the transverse source exceeded its natural-diffusion price')
    return {'pure_transverse_work':integral(pure),'natural_transverse_diffusion':D,
        'parent_work':integral(parentwork),'source_work':source,'source_absorption_price':price,
        'integrated_balance_error':residual,'pointwise_block_error':error,
        'scope':'spatial two-field fixture with the full NS tangent; NOT an evolved history, continuum enclosure or history payment'}


if __name__ == '__main__':
    print(json.dumps({'exact':exact_transverse(),'actual_birth':actual_birth(),
        'spatial_balance':spatial_balance()},indent=2,sort_keys=True,allow_nan=False))
