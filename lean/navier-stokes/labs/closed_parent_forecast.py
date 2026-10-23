"""A complete forecast payment with autonomous planar NS parents.

This is a calibration of the current physical reserve in the classical
periodic two-coordinate, three-component class, not new general regularity.
Write u=(v1(x,y,t),v2(x,y,t),f(x,y,t)), div2 v=0. The actual planar
parents v solve autonomous unforced 2D NS; f is advected and diffused by
those same parents. No smallness is assumed for either part.

For B=grad u, omega=curl u, s=Bomega one has s3=0. Pressure depends
only on v. In M1=sum int s.(partial B)(partial omega), all derivatives
of the receiver row of B vanish by contraction. Thus the SAME forecast
V=||omega+tau s||2^2+(tau/H)||omega||2^2, tau=2H-t, obeys

 (delta V)' +(7/4)nu delta D <=0,
 delta=exp[-int(1/H+2H||Hess p(v)||inf+96nu H^2||grad grad v||inf^2)].

The coefficient integral has a finite original-parent bound. Reuse the
certified planar-parent order-eleven estimate, with fixed torus rescaling,
to get E11(v(t))<=Q_H from original v0,nu,H. Fixed Fourier Sobolev sums
give ||Hess p(v)||inf<=C_P Q_H and ||grad grad v||inf^2<=C_D Q_H.
Consequently one may use

 Kparent=1+(2C_P H^2+96nu C_D H^3)Q_H,
 V(t)<=V(0)exp(Kparent), nu int D<=(4/7)V(0)exp(Kparent).

The all-prefix estimate supplies a complete original-data price for
this invariant class, including nonlinear planar parents at any size.
It does not price the mutually coupled three-dimensional case.

For a full 3D fluid, its coordinate mean instead has the literal force
F_i=-partial_a average(w_a w_i), a=1,2, w=u-average(u).
Its curl cannot be dropped or assumed paid by the autonomous theorem.
An exact unforced datum with zero mean generates such a parent force,
including opposite signs at equal energy and unbounded curl at fixed
energy under frequency dilation. The complete canonical pressure and
new vertical velocity derivative are retained below.

Finite tensor, Fourier and scalar identities are exact. PDE integration,
Sobolev estimates and continuation remain analytic, not Lean-certified
by this file. Existing 2D3C theory supplies the parent bounds; no novelty
claim is made. The arbitrary-data R3/T3 history payment remains open.
"""
import json
import sympy as s
import pressure_history_source as f
import pressure_memory_diffusion as pm


def require(ok,label):
    if not ok:raise AssertionError(label)


def zero(x,label):
    require(s.simplify(s.expand(x))==0,(label,x))


def block_identities():
    a,b,c,r1,r2=s.symbols('a b c r1 r2',real=True)
    A=s.Matrix([[a,b],[c,-a]])
    B=s.Matrix([[a,b,0],[c,-a,0],[r1,r2,0]])
    omega=s.Matrix([r2,-r1,c-b])
    stretch=B*omega
    zero(stretch[2],'the full stretch has zero receiver component')
    zero(s.trace(B*B)-s.trace(A*A),'full pressure source has no receiver')
    da,db,dc,dr1,dr2,e1,e2,e3=s.symbols('da db dc dr1 dr2 e1 e2 e3',real=True)
    dB=s.Matrix([[da,db,0],[dc,-da,0],[dr1,dr2,0]])
    e=s.Matrix([e1,e2,e3])
    zero((stretch.T*dB*e)[0]-(stretch[:2,0].T*s.Matrix([[da,db],[dc,-da]])*e[:2,0])[0],
         'all derivatives of the receiver row drop from the same full M1')
    c1,c2,c3=s.symbols('c1 c2 c3',real=True)
    general=s.Matrix([[a,b,c1],[c,-a-c3,c2],[r1,r2,c3]])
    w=s.Matrix([r2-c2,c1-r1,c-b])
    st=general*w
    zero(st[2]-(c1*r2-c2*r1+c3*(c-b)),'exact normal-derivative defect of s3')
    Ap=general[:2,:2]
    zero(s.trace(general*general)-s.trace(Ap*Ap)-2*(r1*c1+r2*c2)-c3*c3,
         'complete pressure source defect in a general full gradient')
    dA=s.Matrix(2,2,s.symbols('dA0:4',real=True))
    dr=s.Matrix(s.symbols('dr0:2',real=True));dv=s.Matrix(s.symbols('dn0:3',real=True))
    C=dA.row_join(dv[:2,0]);C=C.col_join(s.Matrix([[dr[0],dr[1],dv[2]]]))
    split=(st[:2,0].T*dA*e[:2,0])[0]+(st[:2,0].T*dv[:2,0])[0]*e3
    split+=st[2]*((dr.T*e[:2,0])[0]+dv[2]*e3)
    zero((st.T*C*e)[0]-split,'every restored normal feedback term remains')
    return dict(planar_pressure_source='tr(A^2)',full_receiver_stretch='s3=0',
        M1_coefficient='grad A only; receiver derivatives are retained inside grad omega',
        full_normal_defect=str(st[2].expand()),
        arbitrary_3D_parent_autonomy=False)


def payment_algebra():
    nu,H,A,x,y=s.symbols('nu H A x y',positive=True)
    price=nu*x*x/4+96*nu*H*H*A*A*y*y-4*s.sqrt(6)*nu*H*A*x*y
    square=nu*(x/2-4*s.sqrt(6)*H*A*y)**2
    zero(price-square,'one quarter of the same diffusion pays full mixed work')
    V,D,cp,SP,M,kp,km=s.symbols('V D cp SP M kp km',real=True)
    tau=s.symbols('tau',positive=True)
    rate=V/H-cp+SP-4*nu*tau*tau*M-2*nu*D
    # SP<=kp V, -4nu tau^2 M1<=nu D/4+km V.
    bounded=rate.subs(SP,kp*V).subs(4*nu*tau*tau*M,-nu*D/4-km*V)
    zero(bounded-((1/H+kp+km)*V-cp-s.Rational(7,4)*nu*D),
         'full signed rate including the retained parent slack')
    t,a0,M0=s.symbols('t a0 M0',positive=True)
    envelope=M0*s.exp(a0*t)
    zero(s.diff(envelope,t)-a0*envelope,'original parent H3 envelope')
    CP,CD,QH=s.symbols('CP CD QH',positive=True)
    zero(1+2*H*(CP*H*QH)+96*nu*H*H*(CD*H*QH)
         -(1+(2*CP*H*H+96*nu*CD*H**3)*QH),'all coefficient integrals are priced once')
    scale,Z0,E11,Rnu=s.symbols('scale Z0 E11 Rnu',positive=True)
    unit_time=H/scale**2
    unit_enstrophy=scale**4*Z0
    unit_energy=scale**2*E11
    Qunit=2*(unit_energy+Rnu*(unit_enstrophy/s.pi**2)**45*unit_time)
    Qphysical=Qunit/scale**2
    zero(Qphysical-2*(E11+Rnu*scale**176*(Z0/s.pi**2)**45*H),
         'formal unit-torus parent bound transported with every scaling factor')
    beta_floor,V0=s.symbols('beta_floor V0',positive=True)
    zero(V0/beta_floor+s.Rational(4,7)*V0/beta_floor-s.Rational(11,7)*V0/beta_floor,
         'same stock gives an explicit price in the original complete-history consumer')
    return dict(new_clock='delta=exp[-int(1/H+2H||P_v||inf+96nu H^2||grad A||inf^2)]',
        original_bound='Kparent=1+(2CP H^2+96nu CD H^3)Q_H, Q_H from original planar order-eleven bound',
        certified_parent_source='FourierStability.velocityEnergy_eleven_le_of_planar; applied only to (v1,v2,0)',
        formal_rescaling='lambda=2pi, time_unit=H/lambda^2, Z_unit=lambda^4 Z_parent, E11_unit=lambda^2 E11_parent',
        complete_payment='delta V+(7/4)nu int delta D<=V0 on every prefix',
        original_HP5_allowance='B_generated=(11/7)V0 exp(Kparent), sufficient, not claimed optimal',
        passive_receiver_smallness_required=False)


def fixed_fourier_constants():
    n=s.symbols('n',positive=True,integer=True)
    zero((2*n+1)**3-(2*n-1)**3-(24*n*n+2),'exact three-dimensional lattice shell')
    S1=s.Rational(78)*(1+s.Rational(1,17))
    S2=s.Rational(234)*(1+s.Rational(1,15))
    zero(S1-s.Rational(1404,17),'first-derivative inverse-weight sum bound')
    zero(S2-s.Rational(1248,5),'second-derivative inverse-weight sum bound')
    return dict(order_weight='(1+|k|)^11, as in the pinned source',
        shell_bound='24n^2+2<=26n^2 for n>=1',
        inverse_weight_sums=[str(S1),str(S2)],
        analytic_series_test='sum n^-p<=1+1/(p-1), p=18 or16',
        constants='CP=kappa^2*(1404/17), CD=kappa^4*(1248/5)',
        torus_frequency='kappa=1 on period2pi, kappa=2pi on unit torus',
        future_solution_parameter=False)


def harmonic(k,cosine=False):
    q=tuple(-z for z in k)
    return {k:f.QQ_I(s.Rational(1,2)) if cosine else -f.II/2,
            q:f.QQ_I(s.Rational(1,2)) if cosine else f.II/2}


def same(a,b,label):
    f.equal(a,b,label)


def mean_plane(a):
    return {k:v for k,v in a.items() if k[2]==0}


def kinetic(a):
    return pm.mean(f.dot(a,a))


def nonlinear(u):
    B=f.jac(u);p=f.green(f.trace(f.matmul(B,B)))
    N=[f.add(f.scale(-1,f.adv(u,u[i])),f.scale(-1,f.diff(p,i))) for i in range(3)]
    return N,p


def actual_parent_fixture():
    psi=f.add(*(harmonic(k,True) for k in [(1,0,0),(0,2,0),(1,2,0)]))
    v=[f.diff(psi,1),f.scale(-1,f.diff(psi,0)),{}]
    receiver=f.add(f.scale(17,harmonic((1,-1,0))),f.scale(-23,harmonic((2,1,0),True)))
    u=[v[0],v[1],receiver]
    N,p=nonlinear(u);Nv,pv=nonlinear(v)
    same(f.trace(f.jac(u)),{},'actual three-component solenoidality')
    same(p,pv,'full pressure exactly equals autonomous planar pressure')
    for i in range(2):same(N[i],Nv[i],'each nonlinear planar parent is autonomous')
    same(N[2],f.scale(-1,f.adv(v,receiver)),'complete receiver is advected by actual parents')
    require(any(Nv[i] for i in range(2)),'parents must not be an Euler steady surrogate')
    same(pm.divergence(N),{},'all generated nonlinear modes remain solenoidal')
    require(kinetic(u)>0 and pm.mean(f.dot(u,N))==0,'complete physical nonlinear energy cancellation')
    return dict(receiver_amplitudes=[17,-23],nonlinear_parent_outputs=len(set().union(*Nv[:2])),
                complete_pressure_modes=len(p),full_nonlinear_energy_work=str(pm.mean(f.dot(u,N))),
                no_receiver_to_parent_force=True,scope='exact initial fixture for a full invariant PDE class, not a finite-mode closure')


def internally_forced_parent():
    rows=[]
    for phase in [1,-1]:
        w=[f.mul(harmonic((0,1,0)),harmonic((0,0,1))),
           f.scale(phase,f.mul(harmonic((2,0,0)),harmonic((0,0,1)))),{}]
        N,p=nonlinear(w)
        same(f.trace(f.jac(w)),{},'hidden three-dimensional datum is solenoidal')
        for z in w:same(mean_plane(z),{},'visible coordinate mean initially zero')
        F=[f.scale(-1,f.add(*(f.diff(mean_plane(f.mul(w[a],w[i])),a) for a in range(2)))) for i in range(3)]
        curlF=f.curl(F)[2]
        expected=f.scale(s.Rational(3,2)*phase,f.mul(harmonic((2,0,0)),harmonic((0,1,0))))
        same(curlF,expected,'internal Reynolds force has a nonzero full curl')
        same(p, f.add(
            f.scale(s.Rational(2,5)*phase,f.mul(harmonic((2,0,0),True),harmonic((0,1,0),True))),
            f.scale(-s.Rational(2,9)*phase,f.mul(f.mul(harmonic((2,0,0),True),harmonic((0,1,0),True)),harmonic((0,0,2),True)))),
            'complete canonical pressure, including the nonzero axial mode')
        require(pm.mean(f.dot(w,N))==0,'full hidden-fluid nonlinear kinetic work vanishes')
        require(kinetic(f.curl(w))==s.Rational(7,4),'full viscous kinetic dissipation is retained')
        for field in w:same(mean_plane(f.lap(field)),{},'viscosity cannot create the zero initial mean by itself')
        meanN=list(map(mean_plane,N))
        accel=[f.scale(s.Rational(3,10)*phase,f.mul(harmonic((2,0,0)),harmonic((0,1,0),True))),
               f.scale(-s.Rational(3,5)*phase,f.mul(harmonic((2,0,0),True),harmonic((0,1,0)))),{}]
        for i in range(3):same(meanN[i],accel[i],'full canonical NS tangent generates the visible parent')
        vertical=f.scale(-s.Rational(4,9)*phase,f.mul(f.mul(harmonic((2,0,0),True),harmonic((0,1,0),True)),harmonic((0,0,2))))
        same(N[2],vertical,'complete pressure also creates a vertical velocity component')
        require(kinetic(w)==s.Rational(1,2),'opposite hidden phases have identical kinetic energy')
        require(kinetic(meanN)==s.Rational(9,80),'physical parent acceleration norm')
        rows.append(dict(phase=phase,E0=str(kinetic(w)),parent_acceleration_squared=str(kinetic(meanN)),
            parent_energy_second_derivative=str(2*kinetic(meanN)),curl_force_coefficient=str(s.Rational(3,2)*phase)))
    return dict(phases=rows,actual_NS_scope='strict parent creation on a short positive-viscosity interval by local existence',
        frequency_test='w_N=w(Nx,Ny,Nz): kinetic energy unchanged, ||curl F_N||2=N^2||curl F||2',
        hidden_reserve='parent energy gain is paid by the full hidden-fluid energy and internal transfer',
        full_original_data_payment_refuted=False)


def main():
    print(json.dumps(dict(block=block_identities(),payment=payment_algebra(),
        fixed_fourier_constants=fixed_fourier_constants(),
        actual_closed_parent_fixture=actual_parent_fixture(),
        internally_generated_force=internally_forced_parent(),
        scope='exact finite checks and analytic complete-history benchmark; arbitrary 3D history payment OPEN'),
        indent=2,sort_keys=True))

if __name__=='__main__':main()
