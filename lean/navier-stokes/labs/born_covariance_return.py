"""Covariance can reinforce the first return of an actual NS history.

Exact Fourier sources and rational integral enclosures are checked here.
The functional calculus, actual viscous interval and stock recharge are
analytic in README.md, not new Lean proofs or an arbitrary-data payment.
"""
import itertools
import json
from fractions import Fraction as Q

import sympy as s
import pressure_history_source as f
from caloric_tangent_projection import normalize
from coercive_vorticity_forecast import add, mean, scaled
from critical_direction_action import cross, heated, sine
from current_spectrum_renewal import nonlinear, tangent
from direction_heat_return import moment, polynomial, polynomial_product
from fine_return_feedback import (bernstein_bounds, by_heat_power, cosine,
    cube_root_bounds, rational, round_outward, wiener)
from pressure_forecast_payment import require, zero
from strain_shape_history import complete_strain_source


def global_maximum():
    d, x, y, z = s.symbols('d x y z', real=True)
    v = s.Matrix([d*(y-z), 2*x-z, -3*x-y])
    bound = 25+4*d*d
    certificate = 13*(1-x*x)+(1+d*d)*(2-y*y-z*z)
    gaps = []
    for signs in itertools.product([-1, 1], repeat=3):
        weight = s.prod(1+sg*t for sg, t in zip(signs, (x, y, z)))/8
        vv = v.subs(dict(zip((x, y, z), signs)))
        gap = s.expand(bound-vv.dot(vv))
        require(gap in (0, 8+4*d*d, 12+4*d*d, 20),
                'every vertex gap is nonnegative for every real d')
        gaps.append(gap)
        certificate += weight*gap
    zero(s.expand(bound-v.dot(v)-certificate),
         'the global curl cap has a full cube certificate, not sampled maxima')
    zero(s.expand(bound-v.dot(v).subs({x:-1, y:-1, z:1})),
         'the cap is attained at the stated physical point')


def complete_jet():
    sx, sy, sz = [sine(k) for k in [(1,0,0), (0,1,0), (0,0,1)]]
    u = normalize([f.add(sy, f.scale(-1, sz)),
        f.add(f.scale(Q(1,8), sz), f.scale(-3, sx)),
        f.add(f.scale(-2, sx), f.scale(Q(1,8), sy))])
    _, actual, pressure, report = complete_strain_source(u)
    v = normalize(nonlinear(u))
    for a, b in zip(v, actual):
        f.equal(a, b, 'the complete pressure and projected NS source agree')
    acc = normalize(tangent(u, v))
    mix = [[f.add(f.mul(u[i],v[j]), f.mul(v[i],u[j])) for j in range(3)] for i in range(3)]
    p1 = f.tensor_pressure(mix)
    manual = [f.add(f.scale(-1,f.adv(u,v[i])), f.scale(-1,f.adv(v,u[i])),
                    f.scale(-1,f.diff(p1,i))) for i in range(3)]
    for a, b in zip(acc, manual):
        f.equal(a, b, 'DN[N] retains the entire generated canonical pressure')
    cx, cy, cz = [cosine(k) for k in [(1,0,0), (0,1,0), (0,0,1)]]
    expected = f.add(f.scale(-3,f.mul(cx,cy)), f.scale(2,f.mul(cx,cz)),
                     f.scale(Q(1,64),f.mul(cy,cz)))
    f.equal(pressure, expected, 'the nonzero original pressure is retained')
    expected_p1=f.add(f.scale(Q(-1,4),f.mul(cx,f.mul(cy,cz))),
        f.scale(Q(-1,12),f.mul(cx,f.mul(sy,sz))),
        f.scale(Q(95,48),f.mul(sx,f.mul(cy,sz))),
        f.scale(Q(125,96),f.mul(sx,f.mul(sy,cz))))
    f.equal(p1, expected_p1,
            'the next actual pressure retains every mixed sine phase')
    for field, shells, parity in [(u,{1},1), (v,{2},0), (acc,{1,3,5},1)]:
        require({sum(j*j for j in k) for a in field for k in a} == shells,
                'all physical source shells are retained')
        require(all(sum(k)%2 == parity for a in field for k in a),
                'the common half-translation gives the weighted zero first variation')
    w, e, h = [heated(f.curl(a)) for a in (u, v, acc)]
    resolved_h = [{tuple(k)+(3,):a for k,a in entry.items()} for entry in f.curl(acc)]
    ca = add(h, scaled(Q(-1), resolved_h))
    C, CE, C2, CA, CC = [], [], [], [], []
    for j in range(3):
        dw, de, dh, dc = [[f.diff(a,j) for a in field] for field in (w,e,h,ca)]
        C.append(cross(w,dw))
        CE.append(add(cross(e,dw),cross(w,de)))
        C2.append(cross(e,de))
        CA.append(add(cross(h,dw),cross(w,dh)))
        CC.append(add(cross(ca,dw),cross(w,dc)))
    c = f.add(*(f.dot(a,a) for a in C))
    k = f.dot(w,e)
    full = [f.add(f.scale(2,f.add(*(f.dot(a,a) for a in CE))),
                  f.scale(4,f.add(*(f.dot(a,b) for a,b in zip(C,C2)))),
                  f.scale(2,f.add(*(f.dot(a,b) for a,b in zip(C,CA))))),
        f.add(f.scale(-8,f.mul(k,f.add(*(f.dot(a,b) for a,b in zip(C,CE))))),
              f.scale(-2,f.mul(f.add(f.dot(e,e),f.dot(w,h)),c))),
        f.scale(8,f.mul(f.mul(k,k),c))]
    covariance = [f.scale(2,f.add(*(f.dot(a,b) for a,b in zip(C,CC)))),
                  f.scale(-2,f.mul(f.dot(w,ca),c)), {}]
    resolved = [f.add(a,f.scale(-1,b)) for a,b in zip(full,covariance)]
    E, F = rational(mean(f.dot(u,u))), rational(mean(f.dot(v,v)))
    wc, ec = f.curl(u), f.curl(v)
    expected_w = [f.scale(Q(1,8),f.add(cy,f.scale(-1,cz))),
                  f.add(f.scale(2,cx),f.scale(-1,cz)),
                  f.add(f.scale(-3,cx),f.scale(-1,cy))]
    for a,b in zip(wc,expected_w):f.equal(a,b,'the exact curl realizes the global maximum certificate')
    def at_peak(a):
        val = sum((v*(-1 if (k[0]+k[1])%2 else 1) for k,v in a.items()), f.ZERO)
        require(not val.y, 'the observation at (pi,pi,0) is real')
        return s.Rational(str(val.x))
    wp, ep = [s.Matrix([at_peak(a) for a in field]) for field in (wc,ec)]
    B = Q(401,16)
    zero(wp.dot(wp)-s.Rational(B),'the original global maximum squared is exact')
    zero(wp.dot(ep)-s.Rational(1,2),'the same maximum has positive nonlinear stretching')
    zero(s.simplify(wp.cross(ep).dot(wp.cross(ep))/wp.dot(wp)**2)
         -s.Rational(27413,643204),'the actual peak direction turns')
    require(E == Q(481,64) and F == Q(847,256), 'the original resources and generated-source energy are exact')
    zero(mean(f.dot(ec,ec))+mean(f.dot(wc,f.curl(acc)))-s.Rational(F),
         'the complete nonlinear enstrophy feedback retains energy cancellation')
    require(E*E < 64, 'Q at the original datum is strictly below four')
    report.update({'original_energy_enstrophy_Pal':str(E), 'source_energy':str(F),
        'original_b_squared':str(B), 'generated_pressure_modes':len(p1),
        'acceleration_velocity_modes':len(set().union(*acc)),
        'peak_direction_rate_squared_over_A_squared':'27413/643204',
        'peak_record_sufficient':'A>401nu/8',
        'recharge_time':'16nu/A^2, for a sufficiently large finite A/nu',
        'Z_value_coefficient':str(256*F-32*E),
        'Z_derivative_coefficient':str(32*F-2*E), 'E_loss_coefficient':str(32*E)})
    return w,c,{'full':full,'resolved':resolved,'covariance':covariance},B,report


def enclose(w,c,sources,B,degree=16,intervals=256):
    wc = [{k[:3]:a for k,a in entry.items()} for entry in w]
    centered = f.add(f.dot(wc,wc), {f.ORIGIN:type(f.ZERO)(-B/2,0)})
    cp = by_heat_power(c)
    require(set(cp)=={0}, 'the complete quartic numerator has heat power z4')
    q4 = rational(mean(cp[0])); require(q4>0, 'the complete cost has a positive heat-tail coefficient')
    x=s.symbols('x');A=s.Rational(B)*(1+x/2)
    base,shift=polynomial(centered)
    powers=[(polynomial({f.ORIGIN:f.QQ_I.one})[0],(0,0,0))]
    for n in range(degree):
        powers.append((polynomial_product(powers[-1][0],base),tuple((n+1)*j for j in shift)))
    alpha_lo,alpha_hi=cube_root_bounds(Q(1,2))
    expected={'full':{'allheat':(Q(3,4),Q(5,4)), 'fine':(Q(3,4),Q(6,5))},
        'resolved':{'allheat':(Q(7,10),Q(6,5)), 'fine':(Q(7,10),Q(11,10))},
        'covariance':{'allheat':(Q(1,25),Q(7,100)), 'fine':(Q(1,25),Q(3,40))}}
    result={}
    for name,nums in sources.items():
        bands=[by_heat_power(a) for a in nums]
        caps=[sum(wiener(a) for a in band.values()) for band in bands]
        numerator=s.Integer(0)
        for n,(power,sh) in enumerate(powers):
            for k,band in enumerate(bands,1):
                mm=sum(s.Rational(moment(a,power,sh))*x**j for j,a in band.items())
                numerator+=(-1)**n*s.binomial(n+k-1,k-1)*x**n*mm*A**(degree+3-n-k)
        coeff=[rational(a) for a in reversed(s.Poly(s.expand(numerator),x).all_coeffs())]
        error=Q(0)
        for k,cap in enumerate(caps,1):
            tail=Q(3,2)**k-sum(Q(s.binomial(n+k-1,k-1))*Q(1,3)**n for n in range(degree+1))
            require(tail>=0, 'the entire binomial tail is retained')
            error+=cap/B**k*tail
        rootlo=cube_root_bounds(B/q4)[0]
        bounds={'allheat':[Q(0),Q(0)],'fine':[Q(0),Q(0)]}
        for j in range(intervals):
            lo,hi=Q(j,intervals),Q(j+1,intervals);xl,xh=lo**6,hi**6
            pl,ph=bernstein_bounds(coeff,xl,xh)
            dl,dh=(B*(1+xl/2))**(degree+3),(B*(1+xh/2))**(degree+3)
            choices=[p/d for p in (pl,ph) for d in (dl,dh)]
            gl,gh=min(choices)-error,max(choices)+error
            roothi=cube_root_bounds(B*(1+xh)/q4)[1]
            choices=[g*r for g in (gl,gh) for r in (rootlo,roothi)]
            gl,gh=round_outward(min(choices)),round_outward(max(choices),True)
            weight=(hi**8-lo**8)/4
            bounds['allheat'][0]+=weight*gl;bounds['allheat'][1]+=weight*gh
            if lo>=alpha_hi:
                bounds['fine'][0]+=weight*gl;bounds['fine'][1]+=weight*gh
            elif hi>alpha_lo:
                require(lo<=alpha_lo<=alpha_hi<=hi, 'the irrational fine endpoint is enclosed inside one rational interval')
                wl,wh=(hi**8-alpha_hi**8)/4,(hi**8-alpha_lo**8)/4
                choices=[g*t for g in (gl,gh) for t in (wl,wh)]
                bounds['fine'][0]+=min(choices);bounds['fine'][1]+=max(choices)
        for interval,(lower,upper) in expected[name].items():
            require(lower<bounds[interval][0]<=bounds[interval][1]<upper,
                    'the outward exact '+name+' '+interval+' coefficient has its strict sign')
        result[name]={key:list(map(str,value)) for key,value in expected[name].items()}
    return result,q4


def main():
    global_maximum()
    w,c,sources,B,physical=complete_jet()
    brackets,q4=enclose(w,c,sources,B)
    require(16*Q(3,4)-4==8 and 128*Q(3,4)-16*4==32,
            'both actual stocks have strict derivative and value recharge margins')
    print(json.dumps({'physical_jet':physical,'first_feedback_brackets':brackets,
        'initial_quartic_mean':str(q4), 'fine_heat_window':'0<=nu s<=log2',
        'reciprocal_degree':16,'Bernstein_intervals':256,'reciprocal_ratio_upper':'1/3',
        'initial_covariance_force':'zero at every heat age; its actual first feedback is positive',
        'positive_covariance_history':'analytic actual positive-viscosity NS, not a closed Fourier evolution',
        'new_Lean_proof':False,'original_signed_history_JF3':'OPEN',
        'unconditional_R3_and_T3':'OPEN'},indent=2,sort_keys=True))


if __name__=='__main__':
    main()
