"""Zero total force work does not turn steering into unforced dynamics.

Finite momentum, scalar ODE and energy identities are exact. The actual
forced PDE construction and obstruction are analytic, not Lean-certified.
The arbitrary-data unforced R3/T3 regularity problem remains open.
"""
import json
import sympy as s
from critical_pair_flux import datum
from critical_force_admissibility import force_norms
from parent_history_packet import conv, mean
from solenoidal_geometric_cost import add, f, harmonic, projection, scale
from current_spectrum_renewal import lap, require, zero


def momentum_work_rate():
    u = datum(1)
    grad = f.grad(harmonic((1, 1, 1), 'cos'))
    force = add(scale(s.Rational(2, 3), u), scale(-1, conv(u, u)), grad,
                [harmonic((0, 0, 2)), {}, {}])
    ft = add(scale(s.Rational(1, 5), u),
             [harmonic((0, 2, 1)), harmonic((1, 0, 2)), {}])
    pf = projection(force)
    nu = s.Rational(2, 7)
    ut = add(scale(nu, lap(u)), scale(-1, conv(u, u)), pf)
    direct = mean(f.dot(ut, force))+mean(f.dot(u, ft))
    pressure_free_test = (nu*mean(f.dot(u, lap(pf)))+
        mean(f.dot(u, [f.adv(u, row) for row in pf]))+
        mean(f.dot(pf, pf))+mean(f.dot(u, ft)))
    zero(direct-pressure_free_test, 'complete physical work derivative retains actual momentum and Leray pressure')
    zero(mean(f.dot(u, force))-mean(f.dot(u, pf)),
         'only the integrated solenoidal receiver removes a force gradient')
    require(any(force[i] != pf[i] for i in range(3)),
            'the physical force probe is NOT assumed solenoidal')
    terms = dict(viscosity=nu*mean(f.dot(u, lap(pf))),
                 nonlinear=mean(f.dot(u, [f.adv(u, row) for row in pf])),
                 force=mean(f.dot(pf, pf)),time_test=mean(f.dot(u, ft)))
    require(all(value != 0 for value in terms.values()),
            'all four physical work-rate terms must be nonzero in the exact probe')
    return dict(exact_probe_work_rate=str(direct),
        exact_nonzero_terms={k:str(v) for k,v in terms.items()},
        identity="qprime=nu<u,Delta Pf>+<u tensor u,grad Pf>+||Pf||2^2+<u,Pf_t>",
        original_bound="M=int_0^1||f||2;Q0=M sup||f||2;Q1=nu M sup||Delta Pf||2+M^2 sup||grad Pf||F,infty+sup||Pf||2^2+M sup||Pf_t||2",
        physical_scope="actual forced equation and bounded kinetic energy suffice;no unknown solution gradient or second TIME derivative of force",
        probe_scope="complete periodic operator probe only;not a computed singular PDE trajectory")


def positive_reservoir():
    t, T, c, q0, floor = s.symbols('t T c Q0 Rstar', positive=True)
    initial = s.exp(c*T)*(floor+2*T*q0)
    lo = s.exp(-c*t)*(initial-2*T*s.exp(c*T)*q0)
    hi = initial+2*T*s.exp(c*T)*q0
    zero(lo-floor*s.exp(c*(T-t)), 'original reservoir floor on the complete prescribed horizon')
    require(s.diff(hi, floor).is_positive, 'reservoir upper cap is finite and positive')
    R, q = s.Function('R')(t), s.Function('q')(t)
    rp = -c*R-2*q
    rpp = s.diff(rp, t).subs(s.diff(R,t), rp)
    zero(rpp-(-c*rp-2*s.diff(q,t)), 'complete second reservoir derivative retains qprime')
    a = s.sqrt(R)
    zero(s.diff(a,t)-s.diff(R,t)/(2*s.sqrt(R)), 'reservoir amplitude derivative')
    zero(s.diff(a,t,2)-(s.diff(R,t,2)/(2*s.sqrt(R))-s.diff(R,t)**2/(4*R**s.Rational(3,2))),
         'reservoir amplitude second derivative')
    return dict(ode="Rprime+2nu d R=-2q,d=||grad W||2^2,||W||2=1",
        initial="R0=exp(cT)(Rstar+2T Q0),c=2nu d,Rstar>0,T=1 fixed",
        solution="R(t)=exp(-ct)[R0-2int_0^t exp(cs)q(s)ds]",
        floor="R(t)>=Rstar exp(c(T-t))>=Rstar for0<=t<=T",
        upper="Rbar=R0+2T exp(cT)Q0",
        derivatives="R1=cRbar+2Q0,R2=cR1+2Q1;|a'|<=R1/(2sqrt(Rstar)),|a''|<=R2/(2sqrt(Rstar))+R1^2/(4Rstar^(3/2))",
        scope="one finite original reservoir;no replenishment or reset;parameters selected from the fixed known external force")


def exact_energy_and_local_defect():
    q, nu, d, R, Z = s.symbols('q nu d R Z', real=True)
    ep = 2*q-2*nu*Z
    rp = -2*nu*d*R-2*q
    zero(q+rp/2+nu*d*R, 'total physical force work is identically zero')
    zero((ep+rp)/2+nu*(Z+d*R), 'complete total energy follows the unforced dissipation law')
    zero(ep/2+nu*Z-q, 'the original core still has its real local force work')
    x,y,z=s.symbols('x y z')
    psi=s.Function('psi')(x,y,z)
    W=s.Matrix([s.diff(psi,y),-s.diff(psi,x),0])
    zero(sum(s.diff(W[j],w) for j,w in enumerate([x,y,z])),
         'translated compact vector-potential reservoir is divergence free')
    coords=[x,y,z]
    advW=W.jacobian(coords)*W
    zero(s.expand(W.dot(advW)-sum(s.diff(W.dot(W)*W[j]/2,coords[j]) for j in range(3))),
         'complete nonlinear reservoir energy is an exact divergence')
    return dict(velocity="U=u+a(t)W;W compact smooth solenoidal and disjoint from the fixed u,p,f supports",
        physical_force="G=f+g;g=a'W-nu aDeltaW+a^2(W.grad)W;pressure remains original p",
        cancellation="q+<aW,g>=q+Rprime/2+nu dR=0",
        actual_energy="||U(t)||2^2+2nu int_0^t||grad U||2^2=R0;U0=sqrt(R0)W",
        retained="all physical cross products vanish by separated supports;Leray and fractional observations remain nonlocal,not independently additive",
        local_defect="the core cumulative force work is ||u(S)||2^2/2+nu int_0^S||grad u||2^2>0 whenever the core is nontrivial",
        meaning="external steering transfers work between disjoint regions;this is NOT a connected unforced-fluid energy transfer")


def finite_force_history():
    constants=force_norms()['low_frequency_constants']
    require(constants=={'1/2':'1/(4*pi**2)','1':'1/(2*pi**2)'},
            'whole-space low-frequency force costs retained')
    return dict(regularity="G is C_infinity on0<=t<1,spatially compact,and W^(1,infty)_t H^m_x for every fixed spatial integer m",
        critical="int_0^1||Lambda^-1/2 PG||2^2<infty;Var1_H^-1/2(PG)<infty;also weak-H^-1_kappa variation and scalar action variation finite",
        calculation="bounds on a,a',a'' control g,g_t inL1/L2;the exact whole-space low-frequency split and Leray contraction apply",
        extension_limit="no globally C_infinity time extension at t=1 is asserted for G;uniform Lipschitz time control is sufficient for every claimed budget",
        construction_scope="new prescribed FORCED flow,not the literal zero-initial pinned CandidateProperties instance")


def full_critical_obstruction():
    return dict(inherited="||grad U||2^2=||grad u||2^2+dR>=||grad u||2^2;the fixed actual core has no uniform gradient bound",
        conclusion="for every theta<1,sup_(1/2<S<1)[int_(1/2)^S Nc(U)-theta nu int_(1/2)^S Dcrit(U)]=+infinity;also from ORIGINAL0",
        proof="a finite surplus plus finite critical action of PG would bound X_U+eps intDcrit;interpolation and FORCED enstrophy would bound the full gradient,contradicting the preserved core",
        nonlocal_warning="no decomposition of Nc,Dcrit or fractional energy into disjoint physical components is used",
        rejected_claim="exact unforced TOTAL kinetic law plus finite input critical action/vector1-variation is sufficient for arbitrary critical-history payment",
        preserved="unforced B_c0,Rcrit,R2,Bself and global regularity remain OPEN;the actual constrained unforced momentum hypothesis is absent")


def compatible_local_energy():
    return dict(cutoff_identity="d/dt int chi|U|^2/2+nu int chi|grad U|^2=int[(|U|^2/2+p)U.grad chi+(nu/2)|U|^2 Delta chi+chi U.G]",
        separated_core="chi=1 on original core,grad chi in vacuum annulus;the transport,pressure and diffusion boundary bills vanish,while int chi U.G=q",
        exact_unforced_exclusion="an exact unforced copy of this zero-initial compact core separated by a persistent vacuum annulus must remain zero;the local energy identity forbids its nontrivial activation",
        scope="does NOT exclude a connected surrounding fluid with genuine energy/pressure flux,approximate copies,or singularity mechanisms in general",
        interface_obligation="global net work alone loses the necessary joint boundary history;retain actual local momentum and signed energy flux without resetting resources")


def main():
    print(json.dumps(dict(momentum_work_rate=momentum_work_rate(),
        positive_reservoir=positive_reservoir(),energy=exact_energy_and_local_defect(),
        finite_force_history=finite_force_history(),critical_obstruction=full_critical_obstruction(),
        local_energy=compatible_local_energy(),
        status="OPEN:arbitrary-data unforced R3/T3 regularity;new actual R3 forced counterconstruction and local exclusion analytic,not new Lean"),
        indent=2,sort_keys=True))


if __name__=='__main__':
    main()
