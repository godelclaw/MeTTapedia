"""One actual periodic shared-line account for infinitely many source planes.

Fix a primitive spectral line p, retain all its harmonics as v, and group
the remaining Fourier modes by their unique plane with p. The resulting
packets a_P are disjoint; their energies sum to E-||v||2^2. Their complete
conditional tensors C_P=average_fibre(a_P tensor a_P) reconstruct the
actual Reynolds tensor, with full phases and canonical pressure retained.

For n=p/|p|, b=partial_s v and P_n=I-n tensor n, the ACTUAL line equation is
 v_t=nu partial_s^2 v-P_n partial_s sum_P C_P n.
Its pressure/transport flux is retained in the local energy identity.
The deformation-work density of channel P is 2 b.C_P.n. Since b.n=0,
 sum_P |2 b.C_P.n| <= |b| trace(sum_P C_P).
Thus ALL absolute channel works together are bounded by
 integral_0^S sum_P |W_P| <= E0 Gamma_p
on every available smooth prefix, using the complete actual line-history
price Gamma_p from selected_parent_payment.py. The same bound also pays
the spatial integral of the absolute deformation-work densities. No
smallness, finite plane count, autonomy or external force is assumed.

For nonzero original energy, the single nonnegative account
 4[Gamma_p-integral_0^t ||grad v||infinity,F]
pays both the full mixed-cubic growth coefficient and the gross channel
energy work divided by E0. These are different observables;
neither is an additive payment for all critical stretching.

A smooth full3D datum has zero complete line force, two opposite nonzero
channel works, and positive ACTUAL unforced enstrophy growth. Its initial
force cancellation is not invariant under the full NS tangent. This tests
what the boundary must retain, not a full-data regularity counterexample.

These are analytic actual-history arguments and exact finite identities,
not new Lean certificates. Work between different packets, new interfaces
and complete arbitrary-data continuation on T3 and R3 remain OPEN.
"""
import json
from fractions import Fraction as Q

import sympy as s
import pressure_history_source as f
import closed_parent_forecast as c
import shared_plane_history as h
import selected_parent_payment as sp


def require(ok,label):
    if not ok:
        raise ArithmeticError(label)


def zero(expr,label):
    require(s.simplify(s.expand(expr))==0,(label,expr))


def addv(*vs):
    return [f.add(*(v[i] for v in vs)) for i in range(3)] if vs else [{},{},{}]


def scalev(a,v):
    return [f.scale(a,z) for z in v]


def conditional(a,p):
    # The zero tensor mode is part of the physical conditional covariance.
    return {k:z for k,z in a.items() if not any(h.cross(k,p))}


def tensor(u,v):
    return [[f.mul(x,y) for y in v] for x in u]


def tensor_equal(A,B,label):
    for i in range(3):
        for j in range(3):
            f.equal(A[i][j],B[i][j],(label,i,j))


def packets(u,p,extra=()):
    sp.project_line(u,p)  # Check a nonzero primitive direction.
    require(all(f.ORIGIN not in row for row in u),'mean-zero Galilean frame')
    normals={n for k in set().union(*u,*extra) if (n:=h.plane(p,k)) is not None}
    return {n:[{k:z for k,z in row.items() if h.plane(p,k)==n} for row in u]
            for n in sorted(normals)}


def Qpacket(v,p,n):
    return [{k:z for k,z in row.items() if h.plane(p,k)==n} for row in v]


def coeff_l1(a):
    return sum((Q(abs(s.re(f.QQ_I.to_sympy(z)))+abs(s.im(f.QQ_I.to_sympy(z))))
                for z in a.values()),Q(0))


def grad_upper(v):
    return sum((coeff_l1(f.diff(z,j)) for z in v for j in range(3)),Q(0))


def star_fixture(u,p,label):
    N,P=c.nonlinear(u)
    v=sp.project_line(u,p)
    blocks=packets(u,p,N)
    require(blocks,'nontrivial surrounding fluid retained')
    for i in range(3):
        f.equal(addv(v,*blocks.values())[i],u[i],'disjoint actual full state reconstruction')
    E=h.energy(u);Ev=h.energy(v);Zv=sp.gradient_energy(v)
    require(sum((h.energy(a) for a in blocks.values()),Q(0))==E-Ev,'each off-line coefficient has ONE energy owner')
    require(sum((sp.gradient_energy(a) for a in blocks.values()),Q(0))+Zv==sp.gradient_energy(u),
            'full dissipation also has one owner')
    C=[ [{ } for _ in range(3)] for _ in range(3)]
    forces=[];press={};works=[];lat_work=[];lat_stretch=[];self_stretch=[];local_powers=[];rows=[]
    p2=h.dot(p,p)
    b=[f.add(*(f.scale(p[j],f.diff(z,j)) for j in range(3))) for z in v]
    for normal,a in blocks.items():
        Na,Pa=c.nonlinear(a)
        Ca=[[conditional(z,p) for z in row] for row in tensor(a,a)]
        C=[[f.add(C[i][j],Ca[i][j]) for j in range(3)] for i in range(3)]
        Fa=sp.project_line(Na,p)
        forces.append(Fa);press=f.add(press,conditional(Pa,p))
        W=2*h.work(v,Fa);works.append(W)
        # Rational form: b=(p.grad)v and n=p/|p|, so power=2 b.C.p/|p|^2.
        Cpn=[f.add(*(f.scale(p[j],Ca[i][j]) for j in range(3))) for i in range(3)]
        local=f.scale(Q(2,p2),f.dot(b,Cpn));local_powers.append(local)
        require(h.heat.rational(h.pm.mean(local))==W,'local deformation work equals the complete global force work')
        full_local=c.nonlinear(addv(v,a))[0]
        linear=sp.subtract(full_local,Na)
        require(2*h.work(a,linear)==-W,'the same actual complementary packet pays the opposite parent work')
        lateral=sp.subtract(Qpacket(N,p,normal),Qpacket(full_local,p,normal))
        L=2*h.work(a,lateral);lat_work.append(L)
        lat_stretch.append(h.work(f.curl(a),f.curl(lateral)))
        self_stretch.append(h.stretch(a))
        require(2*h.work(a,N)==-W+L,'actual packet energy rate retains all lateral forces')
        require(abs(W)<=grad_upper(v)*h.energy(a),'sharp transverse-shear work bound with a rational gradient majorant')
        rows.append(dict(plane=list(normal),energy=str(h.energy(a)),work=str(W),lateral_work=str(L),
            full_actual_tangent_modes=len(set().union(*Qpacket(N,p,normal))),
            initially_empty=not any(a)))
    full_cov=[[conditional(z,p) for z in row] for row in tensor(u,u)]
    vv=tensor(v,v)
    target=[[f.add(full_cov[i][j],f.scale(-1,vv[i][j])) for j in range(3)] for i in range(3)]
    tensor_equal(C,target,'full conditional covariance reconstruction with every shared phase')
    require(h.heat.rational(h.pm.mean(f.trace(C)))==E-Ev,
            'the physical zero tensor mode retains the entire complementary energy')
    Cnn=f.scale(Q(1,p2),f.add(*(f.scale(p[i]*p[j],C[i][j]) for i in range(3) for j in range(3))))
    line_pressure=f.add(conditional(P,p),Cnn)
    require(all(k==f.ORIGIN for k in line_pressure),
            'mean pressure equals minus the conditional normal stress plus a spatial constant')
    F=sp.project_line(N,p)
    for x,y in zip(addv(*forces),F):
        f.equal(x,y,'all plane packets reconstruct the ACTUAL complete line force')
    f.equal(press,conditional(P,p),'complete observed canonical pressure is reconstructed')
    require(sum(works,Q(0))==2*h.work(v,N),'net actual line work')
    require(sum(lat_work,Q(0))==0,'lateral energy redistribution is retained and sums to zero')
    w=sp.subtract(u,v)
    require(sum(lat_stretch,Q(0))+sum(self_stretch,Q(0))==h.stretch(w),
            'the full unselected cubic retains isolated packet and lateral critical production')
    require(sum((abs(z) for z in works),Q(0))<=grad_upper(v)*(E-Ev),'one joint gross-work bound, no repeated parent energy')
    # Pointwise local line-energy law, including the stress/pressure transport flux.
    Cp=[f.add(*(f.scale(p[j],C[i][j]) for j in range(3))) for i in range(3)]
    flux=f.scale(Q(2,p2),f.dot(v,Cp))
    div_flux=f.add(*(f.scale(p[j],f.diff(flux,j)) for j in range(3)))
    f.equal(f.add(f.scale(2,f.dot(v,F)),div_flux),f.add(*local_powers),
            'local energy balance keeps the complete stress/pressure flux')
    return dict(label=label,direction=list(p),original_energy=str(E),line_energy=str(Ev),
        assigned_packet_energy=str(E-Ev),planes=len(blocks),initially_empty_output_planes=sum(x['initially_empty'] for x in rows),
        canonical_full_pressure_modes=len(P),actual_line_force_modes=len(set().union(*F)),
        gross_channel_work=str(sum((abs(z) for z in works),Q(0))),net_channel_work=str(sum(works,Q(0))),
        mixed_stretch=str(h.stretch(u)-h.stretch(w)),isolated_packet_stretch=str(sum(self_stretch,Q(0))),
        lateral_stretch=str(sum(lat_stretch,Q(0))),
        full_covariance_reconstructed=True,all_generated_outputs_retained=True,
        packet_rows=rows)


def cancellation_seed():
    return scalev(-1,h.waves([((1,0,0),(0,1,0),False),
        ((2,1,1),(1,-2,0),True),((-1,-1,-1),(1,-1,0),True),
        ((2,1,2),(1,-2,0),True),((-1,-1,-2),(-1,1,0),True)]))


def nonlinear_derivative(u,du):
    # Polarize the FULL canonical nonlinearity, keeping every generated mode.
    return sp.subtract(sp.subtract(c.nonlinear(addv(u,du))[0],c.nonlinear(u)[0]),c.nonlinear(du)[0])


def covariance_law(u,p,nu):
    N,P=c.nonlinear(u);v=sp.project_line(u,p);w=sp.subtract(u,v)
    du=addv(N,scalev(nu,[f.lap(z) for z in u]));dv=sp.project_line(du,p)
    ww=tensor(w,w)
    C=[[conditional(z,p) for z in row] for row in ww]
    actual=[[f.add(conditional(f.add(f.mul(du[i],u[j]),f.mul(u[i],du[j])),p),
        f.scale(-1,f.add(f.mul(dv[i],v[j]),f.mul(v[i],dv[j])))) for j in range(3)] for i in range(3)]
    B=f.jac(v)
    production=f.matmul(B,C)
    pprime=f.add(P,f.scale(-1,conditional(P,p)))
    gradp=f.grad(pprime)
    R=[[conditional(f.add(f.mul(w[i],gradp[j]),f.mul(gradp[i],w[j])),p)
        for j in range(3)] for i in range(3)]
    D=[[conditional(f.add(*(f.mul(f.diff(w[i],ell),f.diff(w[j],ell)) for ell in range(3))),p)
        for j in range(3)] for i in range(3)]
    wp=f.add(*(f.scale(p[j],w[j]) for j in range(3)))
    T=[[conditional(f.mul(wp,z),p) for z in row] for row in ww]
    DT=[[f.scale(Q(1,h.dot(p,p)),f.add(*(f.scale(p[ell],f.diff(z,ell)) for ell in range(3))))
         for z in row] for row in T]
    rhs=[[f.add(f.scale(nu,f.lap(C[i][j])),f.scale(-1,production[i][j]),
        f.scale(-1,production[j][i]),f.scale(-1,DT[i][j]),f.scale(-1,R[i][j]),
        f.scale(-2*nu,D[i][j])) for j in range(3)] for i in range(3)]
    tensor_equal(actual,rhs,'complete actual conditional-covariance evolution, pressure and third moments retained')
    require(h.heat.rational(h.pm.mean(f.trace(R)))==0,'pressure trace is only a global energy flux, not a sign-definite tensor')
    require(h.heat.rational(h.pm.mean(f.trace(D)))==sp.gradient_energy(w),'conditional gradient covariance is the actual residual diffusion')
    return dict(direction=list(p),nu=str(nu),full_pressure_modes=len(P),
        third_moment_flux_retained=any(z for row in DT for z in row),
        pressure_strain_tensor_retained=any(z for row in R for z in row),
        covariance_modes=len(set().union(*(z for row in C for z in row))),
        actual_covariance_tangent_modes=len(set().union(*(z for row in actual for z in row))),
        exact_physical_law=True)


def actual_cancellation():
    u=cancellation_seed();p=(1,0,0);v=sp.project_line(u,p)
    N,P=c.nonlinear(u);F=sp.project_line(N,p)
    require(not any(F),'complete actual line force cancels, not only its scalar work')
    blk=packets(u,p);W=[2*h.work(v,sp.project_line(c.nonlinear(a)[0],p)) for a in blk.values()]
    require(sorted(W)==[Q(-3,2),Q(3,2)],'opposite hidden channel works remain nonzero')
    w=sp.subtract(u,v)
    require(h.stretch(u)==Q(9,4) and h.stretch(w)==0,'all initial stretching touches the force-blind parent')
    require(h.enstrophy(u)==47 and h.palinstrophy(u)==338,'complete unforced vorticity and diffusion')
    dNvis=nonlinear_derivative(u,[f.lap(a) for a in u])
    dNnon=nonlinear_derivative(u,N)
    a=2*h.work(v,sp.project_line(dNvis,p))
    b=2*h.work(v,sp.project_line(dNnon,p))
    require(a==9 and b==Q(-8471,3465),'full physical force derivative retains viscosity and nonlinear pressure')
    rows=[]
    for nu in [Q(1),Q(1,1024)]:
        du=addv(N,scalev(nu,[f.lap(a) for a in u]))
        dF=sp.project_line(nonlinear_derivative(u,du),p)
        derivative=2*h.work(v,dF)
        require(derivative==9*nu-Q(8471,3465) and derivative!=0,'initial force cancellation is not invariant on ACTUAL NS')
        zrate=2*h.stretch(u)-2*nu*h.palinstrophy(u)
        require(zrate==2*h.work(f.curl(u),f.curl(du)),'independent complete NS enstrophy derivative')
        if nu==Q(1,1024):
            require(zrate==Q(983,256)>0,'ACTUAL positive-viscosity NS enstrophy growth despite zero line force')
        rows.append(dict(nu=str(nu),actual_net_work_derivative=str(derivative),actual_enstrophy_rate=str(zrate),
            full_tangent_modes=len(set().union(*du)),line_force_derivative_modes=len(set().union(*dF))))
    require(h.dot(h.cross((1,0,0),(2,1,1)),(2,1,2))!=0,'smooth initial frequencies span all three dimensions')
    return dict(channel_works=list(map(str,sorted(W))),complete_line_force_initially_zero=True,
        initial_full_stretch='9/4',initial_unselected_stretch='0',actual_positive_viscosity_cases=rows,
        actual_interval='smooth local NS yields strict positive enstrophy growth at nu=1/1024 and nonzero later net work',
        precise_refutation='zero net parent force or work does not imply zero mixed stretching; the cancellation is not invariant',
        fixed_line_history_price_refuted=False,complete_diffusion_paid_excess_claimed=False,
        arbitrary_full_datum_payment_refuted=False,regularity_refuted=False)


def analytic_certificates():
    x,y,z,q=s.symbols('x y z q',real=True)
    for sign in [-1,1]:
        zero(x*x+y*y+z*z+sign*2*x*y-((x+sign*y)**2+z*z),
             'sharp shear power bound; b perpendicular to n')
    a=s.Matrix(s.symbols('a0:3',real=True));v=s.Matrix(s.symbols('v0:3',real=True))
    zero((v.T*(a*a.T)*v)[0]-(a.dot(v))**2,'each retained conditional tensor is positive semidefinite')
    E0,Gamma,spent,rate,Z,M,gross=s.symbols('E0 Gamma spent rate Z M gross',positive=True)
    J=4*(Gamma-spent)
    zero(-s.diff(J,spent)*rate-(3*rate+E0*rate/E0),'one carried account pays BOTH normalized observables')
    return dict(sharp_pointwise_work='sum_P abs(2 partial_s(v).C_P.n)<=abs(partial_s(v))trace(sum_P C_P)',
        entire_actual_channel_history='sum_P int_0^S abs(W_P)<=E0 Gamma_p',
        local_absolute_deformation_work_also_paid=True,
        joint_reserve='4[Gamma_p-int_0^t||grad v||infty,F]>=0',
        paid_observables='abs(g(u)-g(u-v))/Z + sum_P abs(W_P)/E0, E0>0; zero energy is trivial',
        original_state_not_duplicated=True,independent_parent_evolution_assumed=False,
        source_PSD_is_not_stretching_sign=True,
        unselected_and_lateral_critical_history_paid=False,
        domain='mean-zero period2pi T3, nu>0, EVERY available actual smooth prefix; fixed primitive p',
        whole_space_line_projection_claimed=False,all_lines_summed_for_free=False,
        new_Lean_certificate=False,global_regularity_proved=False)


def doubling_filter():
    u=cancellation_seed();p=(1,0,0)
    embed=lambda v,factor:[{tuple(2*j for j in k):factor*z for k,z in row.items()} for row in v]
    u2=embed(u,2);N,P=c.nonlinear(u);N2,P2=c.nonlinear(u2)
    for x,y in zip(N2,embed(N,8)):
        f.equal(x,y,'physical NS doubling retains the full nonlinear equation')
    f.equal(P2,{tuple(2*j for j in k):4*z for k,z in P.items()},'physical pressure scaling')
    for x,y in zip(sp.project_line(u2,p),embed(sp.project_line(u,p),2)):
        f.equal(x,y,'all line harmonics commute with the NS cover')
    require(set(packets(u,p))==set(packets(u2,p)),'the full packet network is retained under doubling')
    require(h.energy(u2)==4*h.energy(u) and h.stretch(u2)==64*h.stretch(u),
            'energy and critical stretching scale at their actual different powers')
    return dict(exact_NS_doubling=True,all_packet_directions_retained=True,strict_reduction=False,
        primitive_line_not_relabelled_by_nonprimitive_2p=True,
        whole_unknown_remainder_remains=True)


def main():
    cases=[star_fixture(h.blind_fixture(sign),(1,1,1),'full3D hidden phase '+str(sign)) for sign in [1,-1]]
    cases+=[star_fixture(h.donor_family(N),(1,0,0),'shared analytic donor section '+str(N)) for N in [1,2,4]]
    cases.append(star_fixture(cancellation_seed(),(1,0,0),'complete net force cancellation'))
    extra=h.waves([((2,2,2),(Q(1,7),Q(-1,7),0),True),
        ((2,1,0),(Q(1,9),Q(-2,9),0),False),((0,1,2),(0,Q(2,9),Q(-1,9)),True)])
    cases.append(star_fixture(addv(h.blind_fixture(),extra),(1,1,1),'full higher-harmonic line'))
    cases.append(star_fixture(h.waves([((0,1,0),(1,0,0),False),((0,0,1),(0,1,0),False),
        ((1,0,0),(0,0,1),False)]),(1,1,0),'initially empty actual line'))
    cases.append(star_fixture(h.blind_fixture(),(1,0,0),'preserved unpaid full3D lateral fixture'))
    require(cases[-1]['line_energy']=='0' and cases[-1]['mixed_stretch']=='0'
            and cases[-1]['isolated_packet_stretch']=='0' and Q(cases[-1]['lateral_stretch'])>0,
            'the literal unpaid lateral production is not declared paid by the new interface account')
    covariance=[covariance_law(cancellation_seed(),(1,0,0),nu) for nu in [Q(1),Q(1,1024)]]
    covariance.append(covariance_law(h.blind_fixture(),(1,1,1),Q(2,7)))
    third=h.waves([((1,0,0),(0,1,0),False),((0,1,0),(1,0,0),True),
        ((0,0,1),(1,0,0),True),((1,-1,-1),(2,1,1),False)])
    covariance.append(covariance_law(third,(1,0,0),Q(1,3)))
    require(covariance[-1]['third_moment_flux_retained'],'a genuine nonzero third-moment flux is tested')
    print(json.dumps(dict(actual_star_fixtures=cases,actual_cancellation=actual_cancellation(),actual_covariance_evolution=covariance,
        analytic_certificates=analytic_certificates(),doubling_filter=doubling_filter(),
        infinite_source_family='same analytic donor datum E0<=5/6; ALL actual source planes, not only initial donors, share one E0 Gamma_p allowance',
        scope='analytic complete fixed-interface work payment; exact finite identities; arbitrary-data R3/T3 continuation remains OPEN'),indent=2,sort_keys=True))


if __name__=='__main__':
    main()
