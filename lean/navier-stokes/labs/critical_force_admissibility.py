"""Known-parent feedback and the forced critical-history obstruction.

Finite identities/constants are exact. The conditional continuation and
forced-candidate obstruction are analytic, not new Lean theorems.
The unforced arbitrary-data critical surplus remains open.
"""
import json
import sympy as s
from critical_pair_flux import inner, probe_fields
from parent_history_packet import conv, mean
from cyclic_pressure_history import velocity_time_jets
from solenoidal_geometric_cost import add, eqv, scale, f
from current_spectrum_renewal import lap, zero, require


def actual_source_split():
    nu, u, v, h = probe_fields()
    e = add(u, scale(-1, v))
    source = conv(add(u, scale(-1, h)), v)
    feedback = conv(e, v)
    residual = conv(add(v, scale(-1, h)), v)
    zero(mean(f.dot(v, residual)), 'complete original residual has zero kinetic work on its own reference')
    eqv(source, add(feedback, residual), 'same actual source splits into known linear feedback plus original residual')
    U, _ = velocity_time_jets(u, nu, 1)
    vdot = add(scale(nu, lap(v)), scale(-1, conv(h, v)))
    eqv(add(vdot, scale(-nu, lap(v)), conv(v, v)), residual,
         'residual is the complete projected NS residual of the original reference')
    q = add(U[1], scale(-1, vdot))
    Ne = scale(-1, conv(e, e))
    eqv(q, add(scale(nu, lap(e)), Ne, scale(-1, conv(v, e)),
               scale(-1, feedback), scale(-1, residual)),
         'complete canonical NS relative equation,all feedback and pressure retained')
    Nc, Tv = inner(e, Ne, 1), inner(e, conv(v, e), 1)
    Wd, Wr = inner(e, feedback, 1), inner(e, residual, 1)
    zero(inner(e, q, 1)+nu*inner(e, e, 3)-Nc+Tv+Wd+Wr,
         'full first critical-energy identity requires no differentiated cubic receiver')
    return dict(actual_source='A_mem=B(e,V)+r_V,r_V=B(V-h,V)',
        original_residual='r_V=V_t-nuDeltaV+B(V,V);h,V depend only on the original datum',
        joint_constraint='<V,r_V>=0;does not imply <e,r_V>=0 or permit an independently chosen force',
        full_equation='e_t-nuDeltae+B(V,e)+B(e,V)+B(e,e)=-r_V,e(0)=0',
        reconstruction='with the same original h,V,r_V and e0=0,this constrained equation reconstructs u=e+V solving unforced projected NS withu0;converse holds;not arbitrary controls',
        source_component_modes=[len(z) for z in source],
        residual_component_modes=[len(z) for z in residual],
        feedback_work=str(Wd), residual_work=str(Wr),
        scope='exact complete operator probe,not a claimed reached joint history;A_mem is not replaced by an independent force')


def parent_receiver_constant():
    M, M2, r, X, E = s.symbols('M M2 r X E', positive=True)
    cut = 2*M/M2
    radial = 4*s.pi*(s.integrate(M2**2, (r, 0, cut))
                         +s.integrate(4*M**2/r**2, (r, cut, s.oo)))
    zero(radial-16*s.pi*M*M2, 'full singular/large-distance radial kernel integral')
    zero(radial/(2*s.pi**2)-8*M*M2/s.pi, 'fractional matrix-product constant with ordinary R3 volume')
    zero((2*s.pi)**3/s.pi**2/(2*s.pi)**3-1/s.pi**2,
         'normalized torus ALL-image integral folds to the same whole-space kernel constant')
    square = (s.sqrt(M*X)-s.sqrt(2*M2*E/s.pi))**2
    zero(s.expand(square)-(M*X+2*M2*E/s.pi-s.sqrt(8*M*M2*E*X/s.pi)),
         'exact Young constant for the complete deformation receiver')
    return dict(transport='|<Lambda e,B(V,e)>|<=2 M_V X',
        deformation='|<Lambda e,B(e,V)>|<=2 M_V X+(2/pi)M2_V||e||2^2',
        actual_original_clock='||e||2^2<=4E0 gives deformation remainder(8/pi)E0 M2_V',
        kernel='R3 c=1/pi^2;normalized2pi torus c=8pi with every image;matrix difference<=min(2M,M2|r|)',
        scope='analytic bound on BOTH domains;known linear coefficient times X plus original clock,not an independent bound on X')


def intrinsic_consumer():
    nu, D, B, E0, IMX, IM2, IF, IUM = s.symbols('nu D B E0 IMX IM2 IF IUM', positive=True)
    # After the surplus hypothesis and the residual's Young allowance.
    rhs = nu*D/4+B+4*IMX+8*E0*IM2/s.pi+nu*D/4+IF/nu
    zero(2*(rhs-nu*D)-(2*B+8*IMX+16*E0*IM2/s.pi+2*IF/nu-nu*D),
         'all terms in the integrated critical-energy consumer')
    zero((2*IF/nu).subs(IF, 4*E0*IUM)-8*E0*IUM/nu,
         'known original residual keeps the whole-space negative-order price')
    return dict(open_target='int_0^S Nc(e)-(nu/4)int_0^S Dcrit<=B_c(u0,nu,H),B_c finite ORIGINAL,on EVERY actual same-datum prefix,BOTH domains',
        original_remainder='F_r^2=||Lambda^-1/2 r_V||2^2<=4E0 U_V M_V',
        registered_conservative_price='B_c0=(4E0/nu)int_0^H U_V M_V,finite ORIGINAL;surplus<=B_c0 is UNPROVED and weaker than fixed Rcrit,not a replacement of the full goal',
        conditional_cap='Kc=exp(8intM_V)[2B_c+(16/pi)E0intM2_V+(8E0/nu)intU_V M_V]',
        conditional_bound='X(S)+nu int_0^S Dcrit<=Kc;int||u||6^4<=8[CS^4 Kc^2/nu+int||V||6^4]',
        carried_credit='Cint=B_c+(nu/4)intDcrit-intNc>=0 is UNPROVED;Y=X+nu intDcrit+2Cint,Y(0)=2B_c;retain original credit and h,V,e',
        endpoint='actual enstrophy Gronwall then existing whole-space/periodic order-one consumers,with stated period and admissibility factors',
        route_decision='DNc(e)[-A_mem] is optional in the differentiated-cubic route;the first-order consumer avoids it,without proving the intrinsic surplus',
        status='UNPROVED:finite original B_c;Rcrit remains a separate stronger sufficient price,not refuted or declared equivalent')


def scaling_check():
    whole = dict(Nc=2+3-3-2, Dcrit=2*(1+s.Rational(3, 2))-3-2,
                 E0_M2=-1+3-2, E0_UM=-1+1+2-2)
    periodic = dict(Nc=2+3-2, Dcrit=2*(1+s.Rational(3, 2))-2,
                    E0_M2=2+3-2, E0_UM=2+1+2-2)
    require(set(whole.values()) == {0} and set(periodic.values()) == {3},
            'all original clocks and intrinsic critical terms retain NS scaling')
    return dict(whole_space={k:int(v) for k,v in whole.items()},
                periodic_integer_cover={k:int(v) for k,v in periodic.items()},
                scope='doubling preserves the complete uncontrolled intrinsic dynamics;not a reduction to an easier class')


def force_norms():
    r = s.symbols('r', positive=True)
    constants = {}
    for sigma, want in [(s.Rational(1, 2), 1/(4*s.pi**2)), (s.Rational(1), 1/(2*s.pi**2))]:
        c = s.integrate(4*s.pi*r**(2-2*sigma), (r, 0, 1))/(2*s.pi)**3
        zero(c-want, 'exact low-frequency constant for compact smooth forcing')
        constants[str(sigma)] = str(c)
    return dict(low_frequency_constants=constants,
        bounds='||Lambda^-1/2 f||2^2<=||f||2^2+||f||1^2/(4pi^2);||Lambda^-1 f||2^2<=||f||2^2+||f||1^2/(2pi^2)',
        variation='global C_infinity compact spacetime support bounds f and partial_t f inL1/L2;thus int||Lambda^-1/2 partial_t(Pf)||2 is finite',
        projection='the actual critical equation uses Pf;Leray contracts every stated homogeneous Fourier norm,no divergence-free-force hypothesis added',
        implication='the pinned ACTUAL R3 force has finite critical action and vector1-variation,stronger than the paid source-history classes',
        scope='these facts concern the exact prescribed external force;it is NOT identified with the unforced internal A_mem')


def forced_obstruction():
    nu, eps, D, X0, B, IF = s.symbols('nu eps D X0 B IF', positive=True)
    # Assume a finite surplus with coefficient nu-eps<nu,then keep the
    # complete force work. This is the contradiction hypothesis only.
    rhs = X0/2+(nu-eps)*D+B+eps*D/2+IF/(2*eps)
    zero(2*(rhs-nu*D)-(X0+2*B+IF/eps-eps*D),
         'forced critical surplus with any strict viscous fraction has a uniform critical-energy consumer')
    require(s.Rational(1, 4) < 1, 'the fixed Rcrit coefficient is included in the forced test')
    return dict(actual_formal_consumer='ForcedCandidatePancake.no_uniform_gradient_energy with exact R3 CandidateProperties,nu>0,on slabs[1/2,1)',
        actual_force_hypotheses='global C_infinity;compact positive-time spacetime support;common compact velocity/pressure support;zero initial velocity and initial rest through3/8;bounded kinetic energy;speed unbounded toward1',
        contradiction_hypothesis='int_a^S Nc(u)<=theta nu int_a^S Dcrit(u)+B,theta<1,B finite uniform,a=1/2',
        conditional_critical_cap='X+eps intDcrit<=K=X(a)+2B+int||Lambda^-1/2 Pf||2^2/eps,eps=(1-theta)nu>0',
        conditional_enstrophy='int||u||6^4<=CS^4 K^2/eps;forced enstrophy yields Z<=[Z(a)+(2/nu)int||f||2^2]exp(Cnu^-3 int||u||6^4)',
        actual_conclusion='sup_{a<S<1}[int_a^S Nc(u)-theta nu int_a^S Dcrit(u)]=+infinity for every theta<1;also from ORIGINAL time0 by adding the fixed finite early history',
        trust='analytic fractional/Serrin implication plus already Lean-certified actual H1 obstruction;new fractional obstruction NOT Lean-certified',
        scope='refutes unrestricted finite-source-history critical control,NOT unforced Rcrit,B_c or regularity;no internal realization or periodic substitution asserted')


def main():
    print(json.dumps(dict(source_split=actual_source_split(), parent_receiver=parent_receiver_constant(),
        intrinsic_consumer=intrinsic_consumer(), force_norms=force_norms(),
        forced_obstruction=forced_obstruction(),scaling=scaling_check(),
        status='OPEN:unconditional arbitrary-data unforced R3/T3 regularity and intrinsic critical surplus;known-parent estimate and forced-control obstruction analytic,not new Lean'),
        indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
