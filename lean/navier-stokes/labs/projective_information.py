"""Projective information, a global budget, and an actual shear countertest.

Finite algebra is exact. The stochastic density construction, information
identity, PDE estimates and uniform analytic remainder argument are analytic,
not Lean-certified. No arbitrary-data deformation or regularity cap follows.
"""
import hashlib
import json
from pathlib import Path

import sympy as s


def need(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value, label):
    if isinstance(value, s.MatrixBase):
        for a in value:
            zero(a, label)
    else:
        need(s.simplify(s.expand(value)) == 0, label)


def sphere(poly, n):
    answer = s.Integer(0)
    for powers, coefficient in s.Poly(s.expand(poly), *n).terms():
        if any(k % 2 for k in powers):
            continue
        answer += coefficient*s.prod(s.factorial2(k-1) for k in powers)/s.factorial2(sum(powers)+1)
    return s.simplify(answer)


def information_identity():
    r, g, nu, grad2 = s.symbols('rho g nu grad2', positive=True)
    alpha = s.symbols('alpha', real=True)
    entropy = r*s.log(r)
    source = 3*alpha*r
    entropy_rate = s.diff(entropy,r)*source-3*alpha*entropy-nu*s.diff(entropy,r,2)*grad2
    zero(entropy_rate-(3*alpha*r-nu*grad2/r), 'complete angular entropy source and spatial Fisher sign')
    power = r**s.Rational(4,3)
    defect = 4*alpha*g-(s.diff(power,r)*source-nu*s.diff(power,r,2)*grad2)
    zero(defect-4*alpha*(g-power)-4*nu*grad2/(9*r**s.Rational(2,3)),
         'radial intermittency retains its weighted Fisher source and forward tilt')
    Z, Q = s.symbols('Z Q', nonnegative=True)
    zero(s.sqrt(6)*s.sqrt(Z/2)*s.sqrt(Q)-s.sqrt(3)*s.sqrt(Z)*s.sqrt(Q),
         'Pinsker and angular mass give the exact spatial source coefficient')
    H, E = s.symbols('H E0', positive=True)
    zero(3*s.Rational(3,4)*H*(E/(2*nu))-9*H*E/(8*nu),
         'original kinetic loss pays the global information constant')
    zero(3*s.sqrt(H*E/(4*nu))-s.Rational(3,2)*s.sqrt(H*E/nu),
         'the pathwise logarithmic bound gives the complementary constant')
    return {
        'density':'rho=F_0=E|M^-1 n|^-3, integral_S2 rho=1',
        'log_stretch':'L=E integral_S2 log|M v|',
        'joint_information':'G=3L-integral rho log rho=I(noise; final probe direction)>=0',
        'physical_PDE':'L_u G=nu I_x(rho); inherited G propagates at seams',
        'global_original_T3_budget':'nu*int_0^S mean_x I_x <= min(9*H*E0/(8nu), (3/2)*sqrt(H*E0/nu))',
        'radial_defect':'h=F_1-rho^(4/3)>=0; Dkin h=4alpha h+(4nu/9)rho^(-2/3)|grad_x rho|^2',
        'not_paid':'pointwise or supremum information, rho^(1/3) times Fisher, tilted forward radial moment',
    }


def angular_coefficients():
    n = list(s.symbols('n0:3', real=True))
    k, theta, a, m, v = s.symbols('k theta amplitude mean variance', real=True)
    q = -2*k*n[0]*n[1]+k*k*n[1]**2
    rho = 1-s.Rational(3,2)*q+s.Rational(15,8)*q*q
    r1 = s.expand(rho).coeff(k,1)
    r2 = s.expand(rho).coeff(k,2)
    zero(sphere(r1,n), 'projective mass first order')
    zero(sphere(r2,n), 'projective mass second order')
    zero(sphere(r1*r1/2,n)-s.Rational(3,10), 'orientation entropy coefficient')
    log2 = s.Rational(1,2)*(n[1]**2-2*n[0]**2*n[1]**2)
    zero(sphere(log2,n)-s.Rational(1,10), 'mean logarithmic stretch coefficient')
    length2 = theta*n[1]**2/2+theta*(theta-2)*n[0]**2*n[1]**2/2
    zero(sphere(length2,n)-theta*(theta+3)/30, 'positive angular length moment coefficient')
    zero(s.diff((1+k*k)**(theta/2),k,2).subs(k,0)/2-theta/2,
         'the actual first backward row has the required fine moment')
    J = s.eye(3);J[0,1] = k
    zero(J.det()-1, 'actual shear preserves volume')
    zero((J.inv()*s.Matrix(n)).dot(J.inv()*s.Matrix(n))-(sum(j*j for j in n)+q),
         'forward projective density uses the same inverse-label matrix')
    zero(J.T*s.Matrix([1,0,0])-s.Matrix([1,k,0]), 'backward row is not the first forward column')
    return {'angular_entropy':'H=(3/10)(E K)^2+O(kappa^4)',
            'log_stretch':'L=(1/10)E K^2+O(kappa^4)',
            'hidden_information':'G=(3/10)Var(K)+O(kappa^4)',
            'fine_first_row':'W_f(e1)=1+(theta/2)E K^2+O(theta*kappa^4)',
            'fine_angular_mean':'1+theta(theta+3)E K^2/30+O(kappa^4)'}


def actual_shear_and_moments():
    t, x, y, z = s.symbols('t x y z', real=True)
    A, nu = s.symbols('A nu', positive=True)
    coords = (x,y,z)
    u = s.Matrix([A*s.exp(-nu*t)*s.sin(y),0,0])
    B = u.jacobian(coords)
    lap = u.applyfunc(lambda a:sum(s.diff(a,c,2) for c in coords))
    zero(u.diff(t)+B*u-nu*lap, 'actual all-time unforced NS with full pressure zero')
    omega = s.Matrix([0,0,-A*s.exp(-nu*t)*s.cos(y)])
    zero(B*omega, 'physical vortex stretching is identically zero')
    tau, r = s.symbols('tau r', nonnegative=True)
    v0 = (1-(1+2*tau)*s.exp(-2*tau))/4
    v2 = s.exp(-2*tau)*(2*tau-1+s.exp(-2*tau))/4
    zero(s.integrate((tau-r)*s.exp(-2*(tau-r)),(r,0,tau))-v0,
         'first complete Brownian pair-kernel integral')
    zero(s.exp(-2*tau)*s.integrate((tau-r)*s.exp(-2*r),(r,0,tau))-v2,
         'second complete Brownian pair-kernel integral')
    m = tau*s.exp(-tau)*s.cos(y)
    v = v0+v2*s.cos(2*y)
    zero(s.diff(m,tau)-s.diff(m,y,2)-s.exp(-tau)*s.cos(y),
         'full inherited first shear moment')
    zero(s.diff(v,tau)-s.diff(v,y,2)-2*s.exp(-tau)*s.cos(y)*m,
         'full inherited second shear moment')
    G = s.Rational(3,10)*(v-m*m)
    I = s.Rational(3,5)*tau*tau*s.exp(-2*tau)*s.sin(y)**2
    zero(s.diff(G,tau)-s.diff(G,y,2)-I,
         'the actual shear realizes the hidden-information Fisher production')
    Hy = s.Rational(3,10)*m*m
    theta = s.symbols('theta', positive=True)
    zero(s.diff(Hy,tau).subs({y:s.pi/4,tau:2})+s.Rational(3,5)*s.exp(-4),
         'visible orientation entropy decreases at the same fixed endpoint')
    zero((theta*s.diff(v,tau)/2).subs({y:s.pi/4,tau:2})-theta*s.exp(-4),
         'the fine first-row moment grows there at that positive time')
    return {'actual_fluid':'u=A exp(-nu t)sin(y)e1; p=0; all A,nu>0',
            'noise_law':'K=kappa*int_0^tau exp(-(tau-s))cos(y+sqrt(2)B_s)ds, kappa=A/nu',
            'mean_K_over_kappa':str(m),
            'second_K_over_kappa_squared':str(v),
            'actual_fixed_filter':'S_R=m_R S for all times in this exact single-mode history; theta=1-m_R>0',
            'direct_fine_row':'W_f(t,y,e1)=E(1+K^2)^(theta/2)',
            'all_time_original_cap':'W_f(e1)<= (1+kappa^2)^(theta/2), W_f(e2)=W_f(e3)=1',
            'physical_vorticity':'global maximum A exp(-nu t) decays; no renewed physical record'}


def uniform_remainder_bounds():
    k = s.Rational(1,4096)
    r = s.Rational(1,4)
    need(r+r*r == s.Rational(5,16), 'complex density denominator gap')
    need((s.Rational(16,11))**3 < s.Rational(81,25),
         'complex averaged density lies within four fifths of one')
    need(s.Rational(9,8)*(s.Rational(16,11))**3 < 4,
         'uniform complex time derivative bound of the density')
    # |H_tau|<=8 on |kappa|=1/4; exact parity removes odd powers.
    need(8*4**4/(1-s.Rational(1,4)) < 3000,
         'Cauchy bounds the entropy-rate fourth-order remainder')
    need(3000*k*k < s.Rational(1,2160),
         'explicit finite amplitude preserves the whole negative entropy-rate margin')
    need(2*k*k < s.Rational(1,648),
         'the direct fine-row remainder preserves its positive margin')
    zero(s.Rational(3,10)*s.Rational(3,4)/3**5-s.Rational(1,1080),
         'e<3 gives the uniform leading entropy margin for tau in [3/2,5/2]')
    zero(s.Rational(1,2)*s.Rational(3,2)/3**5-s.Rational(1,324),
         'the same interval has a positive leading fine-row margin')
    return {'actual_finite_regime':'0<A/nu<=2^-12, fixed 0<theta<=1, y=pi/4',
            'positive_time_interval':'3/(2nu)<=t<=5/(2nu)',
            'visible_entropy_rate':'partial_t H <= -nu*kappa^2/2160',
            'fine_row_rate':'partial_t W_f(e1) >= nu*theta*kappa^2/648',
            'certification':'rational constants checked; holomorphic expectation, Cauchy and PDE arguments analytic',
            'classification':'actual regular shear countertest to exchanging visible angular mixing for fine deformation depletion; no full-datum allowance refuted'}


def information_tail_countertest():
    rows = []
    for j in [32,128,512,2048]:
        p = s.Rational(1,j*j)
        L = s.Integer(2)**j
        M = s.diag(L,1/L,1)
        zero(M.det()-1, 'the rare kinematic matrix preserves volume')
        zero(p*j-1/s.Integer(j), 'joint information cap tends to zero')
        zero(p*j*j-1, 'the second logarithmic moment remains capped')
        W = 1-p+p*2**(s.Rational(j,32))
        rows.append({'log2_stretch':j, 'rare_probability':str(p),
                     'H_plus_G_upper':'3*log(2)/'+str(j),
                     'fine_row_theta_1_over_32':str(W)})
    need(rows[-1]['log2_stretch']==2048 and 2**64//2048**2==2**42,
         'a finite rare event gives large fine moment within small Shannon caps')
    return {'classification':'kinematic laws of determinant-one matrices, NOT constructed NS histories',
            'second_log_moment_upper':'log(2)^2, uniformly in j',
            'exact_fine_row':'1-1/j^2+2^(theta*j)/j^2, any fixed theta>0',
            'failed_inference':'fixed caps on H, G and squared log stretch do not bound the positive fine moment',
            'tests':rows}


if __name__ == '__main__':
    out = {'identity_and_budget':information_identity(),
           'angular_coefficients':angular_coefficients(),
           'actual_shear':actual_shear_and_moments(),
           'uniform_interval':uniform_remainder_bounds(),
           'kinematic_tail':information_tail_countertest(),
           'status':'arbitrary-data R3/T3 regularity and the original fine Cauchy allowance remain open'}
    out['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print(json.dumps(out,indent=2,sort_keys=True))
