"""Full-NS mixed-interaction payment for bounded parent observations.

Reuse the complete-energy Bellman reserve, already certified in
MettapediaNS.FullEnergyParentReserve. For a real even Fourier multiplier
0<=m<=1, let v=m(D)u,w=u-v. The physical integrated gradient cubic obeys

 |g(u)-g(w)|<=3 ||grad v||infty,F ||grad u||2^2.

On the normalized torus, ||m||l2<=L gives ||grad v||infty,F<=L sqrt(Z).
On R3 use (2pi)^(-3/2)||m||L2<=L instead. Thus the SAME full-energy
reserve R=3L sqrt((Hbar-t)(E+eps)/(2nu)) pays the growth coefficient of
ALL interactions touching the selected field, not just its strain leg.
It is a multiplicative enstrophy payment, not an additive bound on all
stretching. The modes may change while the original bound L stays fixed.

A further analytic estimate pays an ENTIRE actual spectral-line component
on T3, with infinitely many harmonics and full nonlinear feedback. Its
one-dimensional viscous response has the integrable age exponent3/4;
the full3D energy and dissipation pay its actual stress derivative.
Gamma_p below is finite from original energy,nu,H and the fixed line.
For mean-zero periodic flows, Poincare and the recipient spectral gap
give Gamma_inf independent of the horizon, valid on EVERY available
smooth prefix without assuming global existence.
There is no whole-space spectral-line projection or free changing-axis
claim. The unselected self-production remains unpaid.
No selector derivative is needed in the FULL receiver's instantaneous
balance. Differentiating w's own evolution would require it.

All plane interfaces share the same selected coefficients. The price is
independent of how many planes contain those modes. The exact weighted
balance retains the observer and Bellman slacks. Its remaining source is
the pure g(w), with full viscous loss; that complete history is unpaid.

A pressure-inclusive actual NS tangent below produces positive g(w) from
initial g(w)=0 after the shared parent is removed. The sign persists on
an actual short interval by smooth local existence. No excess over full
diffusion, full-bank failure or singularity follows from that derivative.

These analytic arguments reuse the cubic telescopes and bounded-observer
payments already present in the lane. Exact finite checks are not new
Lean certificates or an arbitrary-data regularity proof. Related low-mode
regularity context: Cheskidov--Shvydkoy, arXiv:1102.1944. No bounded future
resolution or mode count is inferred from that paper or from smoothness.
"""
import json
import math
from fractions import Fraction as Q
import sympy as s
import pressure_history_source as f
import pressure_memory_diffusion as pm
import closed_parent_forecast as c
import shared_plane_history as h


def require(ok,label):
    if not ok:raise ArithmeticError(label)


def zero(expr,label):
    require(s.simplify(s.expand(expr))==0,(label,expr))


def subtract(a,b):return [f.add(x,f.scale(-1,y)) for x,y in zip(a,b)]


def T(A,B,C):
    return -h.heat.rational(pm.mean(f.add(*(f.mul(A[i][k],f.mul(B[j][k],C[i][j]))
        for i in range(3) for j in range(3) for k in range(3)))))


def multiplier(u,m):return [{k:m.get(k,Q(0))*z for k,z in row.items() if m.get(k,Q(0))} for row in u]


def gradient_energy(u):return sum((h.energy([f.diff(a,j) for a in u]) for j in range(3)),Q(0))


def dg(w,dw):
    B=f.jac(w);dB=f.jac(dw);om=f.curl(w);dom=f.curl(dw)
    direct=h.heat.rational(pm.mean(f.add(f.dot(dom,f.matvec(B,om)),f.dot(om,f.matvec(dB,om)),f.dot(om,f.matvec(B,dom)))))
    require(direct==T(dB,B,B)+T(B,dB,B)+T(B,B,dB),'independent curl and gradient birth derivatives')
    return direct


def telescope_fixture():
    u=h.blind_fixture();modes=set().union(*u);p=(1,1,1)
    soft={k:Q(1,2) if k in {p,tuple(-j for j in p)} else Q(1,3) for k in modes}
    masks=[{},dict.fromkeys(modes,Q(1)),dict.fromkeys({p,tuple(-j for j in p)},Q(1)),soft]
    rows=[]
    for m in masks:
        require(all(0<=z<=1 and m[tuple(-j for j in k)]==z for k,z in m.items()),'real even contractive selector')
        v=multiplier(u,m);w=subtract(u,v);A=f.jac(u);B=f.jac(w);V=f.jac(v)
        require(h.stretch(u)==T(A,A,A) and h.stretch(w)==T(B,B,B),'complete physical integrated gradient cubic')
        terms=[T(V,A,A),T(B,V,A),T(B,B,V)]
        require(sum(terms)==h.stretch(u)-h.stretch(w),'all three positions and all seven mixed terms remain')
        Z=gradient_energy(u);Zv=gradient_energy(v);Zw=gradient_energy(w)
        cross=sum((h.heat.rational(pm.mean(f.dot([f.diff(a,j) for a in v],[f.diff(a,j) for a in w]))) for j in range(3)),Q(0))
        require(Zv+Zw+2*cross==Z and cross>=0 and Zw<=Z,'contractivity retains the soft-selector cross energy')
        rows.append(dict(symbol_mass=str(sum((z*z for z in m.values()),Q(0))),
            full_stretch=str(h.stretch(u)),remainder_stretch=str(h.stretch(w)),
            complete_mixed_terms=list(map(str,terms)),gradient_cross_energy=str(cross),
            remainder_gradient_energy=str(Zw),full_gradient_energy=str(Z)))
    require(Q(rows[-1]['gradient_cross_energy'])>0,'soft selectors must not be treated as orthogonal projections')
    return rows


def norm_certificates():
    a=s.symbols('a0:3',real=True);b=s.symbols('b0:3',real=True)
    gap=sum(x*x for x in a)*sum(y*y for y in b)-sum(x*y for x,y in zip(a,b))**2
    zero(gap-sum((a[i]*b[j]-a[j]*b[i])**2 for i in range(3) for j in range(i+1,3)),
         'Cauchy certificate for the tensor-product and observer norms')
    x,y,z,q,Z=s.symbols('x y z q Z',positive=True)
    zero(q*Z+q*Z+q*Z-3*q*Z,'all three telescoping positions use the SAME full gradient energy')
    alpha=(2*s.pi)**(-s.Rational(3,2));ell=s.symbols('ell',positive=True)
    mass=s.Pow(s.pi/(2*ell**2),s.Rational(3,4))
    zero(alpha*mass-(8*s.pi)**(-s.Rational(3,4))*ell**(-s.Rational(3,2)),
         'whole-space heat observer has the existing exact Gaussian price')
    return dict(full_mixed_bound='abs(g(u)-g(w))<=3||grad v||infty,F Z',
        torus_observer='||grad v||infty,F<=sqrt(sum_k m_k^2) sqrt(Z)',
        whole_space_observer='||grad v||infty,F<=(2pi)^(-3/2)||m||L2 sqrt(Z)',
        selector_conditions='real,even,0<=m<=1; one uniform norm bound fixed before prefixes',
        selector_time_derivative_needed_for_full_receiver=False,
        selector_time_derivative_needed_for_remainder_evolution=True)


def bellman_and_consumer():
    nu,dt,E,eps,Z,L=s.symbols('nu dt E eps Z L',positive=True)
    R=3*L*s.sqrt(dt*(E+eps)/(2*nu))
    loss=s.diff(R,dt)+2*nu*Z*s.diff(R,E)
    gap=3*L*(s.sqrt(E+eps)-s.sqrt(2*nu*dt*Z))**2/(2*s.sqrt(2*nu*dt*(E+eps)))
    zero(loss-3*L*s.sqrt(Z)-gap,'the existing full-energy Bellman square pays all touching interactions')
    dR,Gmix,Gw,Pal,beta,q,Z,nu=s.symbols('Rprime Gmix Gw Pal beta q Z nu',real=True)
    actual=-2*nu*Pal+2*Gmix+2*Gw
    sigma=2*beta*((q*Z-Gmix)+(-dR-q)*Z)
    zero(beta*(actual+2*dR*Z)+2*nu*beta*Pal-(2*beta*Gw-sigma),
        'exact weighted full enstrophy keeps BOTH signed nonnegative slacks')
    G=s.symbols('G',real=True)
    zero(2*beta*Gw-sigma.subs(Gmix,G-Gw)-(2*beta*G+2*beta*dR*Z),
         'changing a selector cannot change the exact full bill at a fixed original reserve')
    return dict(original_reserve='R(t)=3L sqrt((H+1-t)(E(t)+eps)/(2nu))>=0',
        original_allowance='R(0)=3L sqrt((H+1)(E0+eps)/(2nu)),eps>0',
        paid_coefficient='int abs(g(u)-g(w))/Z<=R(0)-R(t), quotient zero when Z=0',
        native_reuse='FullEnergyParentReserve.actual_interval_payment(C=3L),actual_initial_allowance,weighted_enstrophy_rate',
        exact_balance='(beta Z)prime+2nu beta Pal=2beta g(w)-sigma, beta=exp(2(R-R0))',
        full_slack='sigma=2beta[(qZ-Gmix)+(-Rprime-q)Z]>=0, q=3||grad v||infty,F',
        remaining='bound int[2beta g(w)-(2-delta)nu beta Pal-sigma] by finite original K on every actual prefix',
        complete_bill_changes_with_selector=False,selector_alone_is_a_payment=False,
        global_continuation_paid=False,growing_selector_norm_free=False)


def actual_unselected_birth():
    rows=[];p=(1,1,1);S={p,tuple(-j for j in p)}
    remove=lambda u:[{k:z for k,z in row.items() if k not in S} for row in u]
    for phase in [1,-1]:
        u=h.blind_fixture(phase);w=remove(u);Nu,P=c.nonlinear(u);Nw,_=c.nonlinear(w)
        require(h.stretch(w)==0,'initial selected parent covers all initial cubic production')
        pure=dg(w,remove(Nw));mixed=dg(w,remove(subtract(Nu,Nw)));visc=dg(w,[f.lap(a) for a in w])
        require(pure>0 and mixed==0 and visc==0,'positive uncovered birth comes from the retained unselected dynamics')
        for nu in [Q(1,2048),Q(2,7),Q(1)]:
            dw=remove([f.add(n,f.scale(nu,f.lap(a))) for n,a in zip(Nu,u)])
            require(dg(w,dw)==pure,'ACTUAL full positive-viscosity NS tangent, no isolated high-mode evolution')
            complete_tangent=[f.add(n,f.scale(nu,f.lap(a))) for n,a in zip(Nu,u)]
            complete_w=subtract(u,project_line(u,p))
            complete_dw=subtract(complete_tangent,project_line(complete_tangent,p))
            require(dg(complete_w,complete_dw)==pure,'the positive birth also survives removal of the ENTIRE spectral line')
        rows.append(dict(phase=phase,initial_unselected_stretch='0',birth_derivative=str(pure),
            selected_source_contribution=str(mixed),viscous_contribution=str(visc),
            complete_unselected_tangent_modes=len(set().union(*remove(Nu))),canonical_full_pressure_modes=len(P)))
    cyclic=h.waves([((0,1,0),(1,0,0),False),((0,0,1),(0,1,0),False),((1,0,0),(0,0,1),False)])
    p=(0,1,0);S={p,tuple(-j for j in p)}
    w=remove(cyclic);N,_=c.nonlinear(cyclic)
    require(h.stretch(w)==0 and dg(w,remove(N))==Q(1,4) and dg(w,[f.lap(a) for a in w])==0,
        'simple complete3D positive-viscosity cyclic history creates g(w)=t/4+O(t^2)')
    require(dg(subtract(cyclic,project_line(cyclic,p)),subtract(N,project_line(N,p)))==Q(1,4),
        'the simple3D birth survives removal of the entire infinite-harmonic line')
    return dict(entire_fixed_line_removal_checked=True,full3D_cases=rows,cyclic_birth='g(w(t))=t/4+O(t^2) on an ACTUAL full3D unforced prefix',
        actual_time_scope='strict positivity for sufficiently small actual positive time, local smooth existence',
        refuted='initial selected-parent coverage remains invariant',
        no_excess_over_complete_diffusion_claimed=True,full_reserve_refuted=False,regularity_refuted=False)


def shared_parent_family():
    rows=[];S={(1,0,0),(-1,0,0)}
    for size in [1,2,4]:
        u=h.donor_family(size);v=multiplier(u,dict.fromkeys(S,Q(1)));w=subtract(u,v)
        require(h.stretch(w)==0 and h.energy(u)<=Q(5,6),'same analytic shared-parent family')
        require(h.stretch(u)-h.stretch(w)>0,'the paid touching interaction is nonzero')
        rows.append(dict(initial_active_planes=size,selected_modes=2,original_energy=str(h.energy(u)),
            full_initial_stretch=str(h.stretch(u)),unselected_initial_stretch=str(h.stretch(w))))
    return dict(finite_sections=rows,infinite_analytic_datum='the SAME2 selected modes, arbitrarily many active planes',
        all_prefix_coefficient_price='3sqrt(2) sqrt((H+1)(5/6+eps)/(2nu))',
        actual_shared_mode_autonomy_assumed=False,all_actual_renewals_touching_selected_parent_paid=True,
        later_unselected_production_paid=False)


def project_line(u,p):
    require(any(p) and math.gcd(*p)==1,'the fixed line direction is nonzero and primitive')
    return [{k:z for k,z in row.items() if not any(h.cross(k,p)) and k!=f.ORIGIN} for row in u]


def line_momentum():
    rows=[]
    cyclic=h.waves([((0,1,0),(1,0,0),False),((0,0,1),(0,1,0),False),((1,0,0),(0,0,1),False)])
    extra=h.waves([((2,2,2),(Q(1,7),Q(-1,7),0),True),
        ((2,1,0),(Q(1,9),Q(-2,9),0),False),((0,1,2),(0,Q(2,9),Q(-1,9)),True)])
    multiple=[f.add(a,b) for a,b in zip(h.blind_fixture(1),extra)]
    for u,p in [(h.blind_fixture(1),(1,1,1)),(h.blind_fixture(-1),(1,1,1)),
                (h.donor_family(4),(1,0,0)),(multiple,(1,1,1)),(cyclic,(1,1,0))]:
        N,P=c.nonlinear(u);v=project_line(u,p);k2=sum(j*j for j in p)
        scalar=f.add(*(f.scale(p[j],u[j]) for j in range(3)))
        stress=project_line([f.mul(scalar,a) for a in u],p)
        raw=[f.scale(Q(-1,k2),f.add(*(f.scale(p[j],f.diff(a,j)) for j in range(3)))) for a in stress]
        along=f.add(*(f.scale(p[j],raw[j]) for j in range(3)))
        force=[f.add(a,f.scale(Q(-p[i],k2),along)) for i,a in enumerate(raw)]
        target=project_line(N,p)
        for i in range(3):f.equal(force[i],target[i],'FULL actual line momentum retains the internal stress and canonical pressure')
        f.equal(f.add(*(f.scale(p[j],v[j]) for j in range(3))),{},'observed nonzero line modes are transverse')
        Nv,_=c.nonlinear(v)
        require(not any(Nv),'a line component has no autonomous nonlinear self-forcing')
        line_energy=h.energy(v);E=h.energy(u)
        require(line_energy<=E,'Haar line projection is an actual energy contraction')
        rows.append(dict(direction=list(p),squared_physical_phase=k2,original_full_energy=str(E),
            original_line_energy=str(line_energy),line_velocity_modes=len(set().union(*v)),line_force_modes=len(set().union(*force)),
            nonzero_internal_force=bool(any(force)),canonical_full_pressure_modes=len(P)))
    require(rows[3]['line_velocity_modes']>=4 and rows[3]['line_force_modes']>=4,
        'all line harmonics and genuinely generated higher harmonics are retained')
    require(rows[-1]['original_line_energy']=='0' and rows[-1]['nonzero_internal_force'],
        'an initially empty line is actually generated and covered by the same energy price')
    return rows


def actual_line_price():
    a,x,b=s.symbols('a x b',positive=True)
    I=s.integrate((x+1)**2*s.exp(-a*x*x),(x,0,s.oo))
    zero(I-(s.sqrt(s.pi)/(4*a**s.Rational(3,2))+1/a+s.sqrt(s.pi)/(2*s.sqrt(a))),
        'complete Gaussian lattice comparison integral')
    zero(5-(1+2*b+2*b*b)-2*(1-b)*(b+2),'small-age lattice bound for0<=b=sqrt(a)<=1')
    zero(1+x*x+x**4/2-x**3-(1+x*x*((x-1)**2+1)/2),
        'exp(a)>=a^(3/2), by its positive Taylor lower bound')
    nu,H,E,k=s.symbols('nu H E kappa',positive=True)
    recipient=8*k**(-s.Rational(1,2))*nu**(-s.Rational(3,4))*H**s.Rational(1,4)
    source=2*E*H**s.Rational(1,2)/(2*nu)**s.Rational(1,2)
    source+=8*k**(-s.Rational(1,2))*E*H**s.Rational(1,4)/(2*nu)**s.Rational(3,4)
    coarse=16*E*k**(-s.Rational(1,2))*nu**(-s.Rational(5,4))*H**s.Rational(3,4)
    coarse+=64*E*k**(-1)*nu**(-s.Rational(3,2))*H**s.Rational(1,2)
    slack=16*(1-2**(-s.Rational(1,2)))*E*k**(-s.Rational(1,2))*nu**(-s.Rational(5,4))*H**s.Rational(3,4)
    slack+=64*(1-2**(-s.Rational(3,4)))*E*k**(-1)*nu**(-s.Rational(3,2))*H**s.Rational(1,2)
    zero(coarse-recipient*source-slack,'complete internally generated line history has an original energy allowance')
    c0=s.symbols('fundamental_phase',positive=True)
    source_all=E/(nu*c0)+4*E/(nu*s.sqrt(k*c0))
    gen_all=16*E/(nu**2*k*c0)+64*E/(nu**2*k**s.Rational(3,2)*s.sqrt(c0))
    zero(16/(nu*k)*source_all-gen_all,'periodic Poincare pays the entire source history with no horizon dependence')
    scale=s.symbols('scale',positive=True)
    zero(gen_all.subs({E:scale**2*E,k:scale*k,c0:scale*c0},simultaneous=True)-gen_all,
        'all-time price retains the fundamental torus phase under unit-torus transport')
    zero(16-(8+2*s.sqrt(8))-(8-4*s.sqrt(2)),
        'complete recipient heat time uses the spectral gap after age1')
    return dict(domain='normalized period2pi T3; fixed primitive integer direction p,kappa=|p|',
        exact_actual_equation='v_lineprime=nu partial_s^2 v_line-P_n partial_s average_fibre[(u.n)u]',
        source_price='||partial_s stress||2<=2sqrt(E)sqrt(Z)+8kappa^(-1/2)E^(1/4)Z^(3/4)',
        one_dimensional_recipient='||partial_s heat(tau)||2_to_infty<=2kappa^(-1/2)(nu tau)^(-3/4)',
        kernel_age_integrable=True,
        original_allowance='Gamma_p=2sqrt(E_line0)/(nu kappa)+16E0 kappa^(-1/2)nu^(-5/4)H^(3/4)+64E0 kappa^(-1)nu^(-3/2)H^(1/2)',
        actual_full_history='int_0^S||grad v_line||infty,F<=Gamma_p for EVERY actual S<=H',
        zero_mean_all_time_allowance='Gamma_inf=2sqrt(E_line0)/(nu kappa)+16E0/(nu^2 kappa)+64E0/(nu^2 kappa^(3/2))',
        all_time_domain='mean-zero periodic flow; EVERY available smooth prefix, no global existence assumed',
        all_time_axes='Gamma_axes_inf<=2sqrt(3E0)/nu+240E0/nu^2',
        fundamental_phase_retained='generated price16E0/(nu^2 kappa kappa0)+64E0/(nu^2 kappa^(3/2)sqrt(kappa0))',
        nonnegative_mixed_reserve='R_line(t)=3[Gamma_p-int_0^t||grad v_line||infty,F]>=0',
        three_axis_allowance='Gamma_axes<=2sqrt(3E0)/nu+48E0nu^(-5/4)H^(3/4)+192E0nu^(-3/2)H^(1/2)',
        initially_empty_parent_allowed=True,finite_mode_count_required=False,
        actual_internal_renewal_along_fixed_line_paid=True,
        energy_only_complete_fluid_budget_claimed=False,
        whole_space_line_projection_claimed=False,
        changing_direction_for_free_claimed=False,
        remaining='unselected self-production and an uncontrolled number of new interface directions')


def main():
    print(json.dumps(dict(complete_telescope=telescope_fixture(),norms=norm_certificates(),
        bellman=bellman_and_consumer(),actual_birth=actual_unselected_birth(),
        shared_parent=shared_parent_family(),line_momentum=line_momentum(),line_history=actual_line_price(),
        scope='analytic actual-history partial payment and exact checks; arbitrary-data global history remains OPEN'),
        indent=2,sort_keys=True))

if __name__=='__main__':main()
