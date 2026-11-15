"""Joint critical-forecast production and its prepared-parent payment.

The nonlinear-weight enclosure and actual local NS transfer are analytic.
Exact Fourier coefficients, full NS tangent laws and scalar payment
identities are checked here. No arbitrary-data history cap is certified.
"""
import json
import sympy as s
import mixed_parent_action as f
import freeflight_critical as fc


def dot(a,b):
    return f.add(*(f.times(x,y) for x,y in zip(a,b)))


def mean(q):
    return s.simplify(q.get((0,0,0),0))


def wiener(q):
    return s.simplify(sum(s.Abs(a) for a in q.values()))


def fixture():
    U=f.vadd(f.harmonic((0,1,0),(1,0,0),True),
             f.harmonic((0,0,1),(0,1,0),True),
             f.harmonic((1,0,0),(0,0,1),True))
    N,p=f.source(U)
    f.need(not p,'the reused cyclic seed has zero actual initial pressure')
    v=f.vadd(U,f.vscale(-s.Rational(1,4),N))
    f.physical(v)
    B,w=fc.grad(v),f.curl(v)
    sig=fc.mv(B,w)
    N,p=f.source(v)
    P=[[f.dx(f.dx(p,i),j) for j in range(3)] for i in range(3)]
    Pw=fc.mv(P,w)
    C=[f.add(*(f.times(f.dx(B[i][k],j),f.dx(w[k],j))
              for j in range(3) for k in range(3))) for i in range(3)]
    mu=s.symbols('mu',positive=True)
    vt=f.vadd(N,f.vscale(mu,fc.lap(v)))
    wt=f.curl(vt)
    st=f.vadd(fc.mv(fc.grad(vt),w),fc.mv(B,wt))
    f.exact(f.vadd(wt,f.adv(v,w),f.vscale(-mu,fc.lap(w))),sig,
            'complete unforced physical vorticity tangent')
    f.exact(f.vadd(st,f.adv(v,sig),f.vscale(-mu,fc.lap(sig))),
            f.vadd(f.vscale(-1,Pw),f.vscale(-2*mu,C)),
            'complete actual pressure and mixed viscosity tangent')
    stress=[[f.add(f.times(f.dx(p,i),w[k]),f.scale(2*mu,
                  f.add(*(f.times(B[i][j],f.dx(w[k],j)) for j in range(3)))))
             for k in range(3)] for i in range(3)]
    fluxdiv=[f.add(*(f.dx(stress[i][k],k) for k in range(3))) for i in range(3)]
    f.exact(fluxdiv,f.vadd(Pw,f.vscale(2*mu,C)),
            'pressure and viscosity retain one common weak flux before estimates')
    polys=[dot(w,Pw),dot(sig,Pw),dot(w,C),dot(sig,C)]
    I=[mean(q) for q in polys]
    T=[wiener(q) for q in polys]
    expected=[s.Rational(1,4096),-s.Rational(177,1024),0,-s.Rational(141,4096)]
    f.need(I==expected,'reused full pressure and mixing coefficients')
    W=sum(wiener(q) for q in w)
    S=sum(wiener(q) for q in sig)
    Dw=sum(mean(f.times(f.dx(q,j),f.dx(q,j))) for q in w for j in range(3))
    Ds=sum(mean(f.times(f.dx(q,j),f.dx(q,j))) for q in sig for j in range(3))
    E,Z,Q=f.energy(v),f.energy(w),f.energy(sig)
    beta=s.Integer(256)
    eps=(2*W*W+3*S*S)/(4*beta*beta)
    # A>=256(1+mu); a0=3/(2sqrt(b)), b=256A^2, H=1.
    # Every source keeps its full nonlinear weight; eps bounds its deviation.
    error=eps*(T[0]/256+2*T[1]+(2*T[2]+4*T[3])/256)
    lower=-2*I[1]-(s.Abs(I[0])+2*Dw+3*Ds+Z+s.Rational(3,2)*Q)/256-error
    f.need(lower>s.Rational(1,4),'uniform full weighted pressure/mixing/diffusion/discount margin')
    return {'I':I,'source_Wiener_bounds':T,'omega_Wiener':W,'stretching_Wiener':S,
            'gradient_omega_energy':Dw,'gradient_stretching_energy':Ds,
            'energy':E,'enstrophy':Z,'stretching_energy':Q,
            'relative_weight_error_bound':eps,'normalized_full_reserve_rate_lower_bound':lower,
            'pressure_modes':len(p),'NS_source_modes':len(set().union(*(q.keys() for q in N)))}


def coarse_credit(data,viscosity,cutoff):
    K=sum(i*i+j*j+k*k for i in range(-int(s.ceiling(cutoff)),int(s.ceiling(cutoff))+1)
          for j in range(-int(s.ceiling(cutoff)),int(s.ceiling(cutoff))+1)
          for k in range(-int(s.ceiling(cutoff)),int(s.ceiling(cutoff))+1)
          if 0<i*i+j*j+k*k<=cutoff**2)
    E,Z=data['energy'],data['enstrophy']
    floor=max(s.Integer(3),s.ceiling(cutoff+1),s.ceiling(1/s.sqrt(viscosity)),
              s.ceiling((4096*K*K*E**3)**s.Rational(1,4)),
              s.ceiling(s.sqrt(8192*viscosity*K*K*E*E*Z)))
    n=s.Integer(floor+1)
    mu=viscosity*n*n
    A=256*(1+mu)
    loss_discount=K*K*E**3*A/(2*viscosity*n**6)
    loss_energy=K*K*E*E*Z*A/n**4
    f.need(n>cutoff and mu>=1,'fixed cutoff and effective viscosity retained')
    f.need(loss_discount<=s.Rational(1,16) and loss_energy<=s.Rational(1,16),
           'both full unused coarse-credit losses are covered')
    f.need(s.Rational(1,4)-loss_discount-loss_energy>=s.Rational(1,8),
           'the complete discounted reserve increases with its entire coarse bank')
    return {'viscosity':viscosity,'cutoff':cutoff,'lattice_pressure_constant':K,
            'cover_frequency':n,'amplitude_A':A,'effective_viscosity':mu,
            'normalized_coarse_discount_loss':loss_discount,
            'normalized_coarse_energy_loss':loss_energy,
            'physical_datum':'u0=(A/n)v(nx), H=1, b=256A^2',
            'lower_rate':'d_t[e^(-t)(mean Phi+c mean|u|^2)] at 0 >= 3A^4/256 >0',
            'scope':'analytic nonlinear enclosure on an actual local unforced NS interval; no full-data cap refuted'}


def prepared_payment():
    t=s.symbols('t',positive=True)
    f.zero(4*t*(t**3-1)-3*(t**4-1)-(t-1)**2*(t*t+2*t+3),
           'critical radial identity a|z|^2<=2Phi')
    nu,H,M,G,b=s.symbols('nu H M G b',positive=True)
    A,Z,D,E,Q=s.symbols('A Z D E Q',positive=True)
    ell=s.sqrt(6)*H*M/b**s.Rational(1,4)
    rate=1/H+64*nu*H*H*G*G
    c=ell**2*H/(8*nu)
    heat=ell*s.sqrt(A*Z)+8*nu*H*G*s.sqrt(A*D)
    deficit=nu*D/4+rate*A+ell**2*H*Z/4-heat
    squares=(s.sqrt(A/H)-ell*s.sqrt(H*Z)/2)**2
    squares+=nu*(s.sqrt(D)/2-8*H*G*s.sqrt(A))**2
    f.zero(deficit-squares,'complete prepared pressure and mixed term use two explicit Young squares')
    # J'= -2nu cZ and discount'=-rate*discount.
    lhs=heat+Q-nu*D-2*nu*c*Z-rate*(A+c*E)+3*nu*D/4
    f.zero(lhs-(Q-rate*c*E-deficit),
           'one original energy debit and full prepared-history discount')
    return {'observer':'same critical z=(omega+(H-t)zeta,H zeta), no reset',
            'prepared_split':'h0=exp(nu t Delta)u0; P_h=Hess pressure(h0 tensor h0); C_h=sum(partial B_h)(partial omega)',
            'original_coefficients':'M=4W0W2, G=W2, rate=1/H+64nu H^2G^2, c=3H^3 M(0)^2/(4nu sqrt(b))',
            'discount':'beta=exp(-int rate), beta>=exp(-1-64nu H^3G(0)^2)>0',
            'all_prefix_payment':'[beta(A+cE)]prime+(3nu/4)beta D<=beta Qgen-rate beta cE',
            'remaining_OPEN':'one original Kgen bounds int beta[Qgen-(nu/4)D] on EVERY same-datum prefix',
            'initial_counter_is_prepared':True,
            'PDE_integral_and_heat_kernel_arguments':'analytic, not new Lean-certified'}


def stringify(v):
    if isinstance(v,dict):return {k:stringify(x) for k,x in v.items()}
    if isinstance(v,list):return [stringify(x) for x in v]
    return str(v) if isinstance(v,s.Basic) else v


if __name__=='__main__':
    data=fixture()
    report={'joint_fixture':data,'coarse_credit_tests':[
        coarse_credit(data,s.Rational(1),s.Rational(1,2)),
        coarse_credit(data,s.Rational(1),s.Rational(2)),
        coarse_credit(data,s.Rational(3,7),s.Rational(3))],
        'prepared_payment':prepared_payment()}
    print(json.dumps(stringify(report),indent=2,sort_keys=True))
