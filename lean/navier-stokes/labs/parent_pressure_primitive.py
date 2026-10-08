"""Complete parent pressure primitive and its actual hidden-history defect.

Every Fourier convolution output and canonical pressure is retained. The
finite projection is not asserted to be an invariant NS manifold. Exact
coefficients support the analytic original-energy payment in the companion
note; the arbitrary hidden-history payment remains open.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from math import factorial
from pathlib import Path
import sympy as s
import pressure_history_source as f
import strain_cycle_diffusion as sd
import actual_generated_band as ag
import weighted_component_return as w
import convex_joint_receiver as cj


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def zero(expression, label):
    require(s.cancel(expression) == 0, label)


def mean(field, ring):
    result = s.factor(ring.to_sympy(field.get(f.ORIGIN, ring.zero)))
    require(not result.has(s.I), 'The complete physical integral is real')
    return result


def bases():
    units = [ag.cc.initial(tuple(int(i == j) for i in range(3)), sine=False)
             for j in range(3)]
    return units+[[{}, {}, f.mul(sd.SINES[0], sd.COSINES[1])]]


def pressure_work(u, pressure, ring):
    gp = f.grad(pressure)
    P = -mean(f.mul(f.dot(u, u), f.dot(u, gp)), ring)
    mixed = []
    for sign in (-1, 1):
        v = f.add(u[0], f.scale(sign, u[2]))
        g = f.add(gp[0], f.scale(sign, gp[2]))
        mixed.append(-mean(f.mul(f.mul(f.mul(v, v), v), g), ring))
    return s.factor(P), s.factor(sum(mixed)/2)


def complete_core():
    ring = f.QQ_I.poly_ring('a', 'b', 'c', 'd', 'nu')
    a, b, c, d, nu = ring.gens
    units = bases()
    u = [f.add(*(f.scale(value, unit[j]) for value, unit in zip((a,b,c,d), units)))
         for j in range(3)]
    f.equal(f.trace(f.jac(u)), {}, 'Complete parent velocity is solenoidal')
    pressure = f.tensor_pressure(f.tensor(u, u))
    gp = f.grad(pressure)
    N = [f.add(f.scale(-1, f.adv(u, row)), f.scale(-1, gp[j]))
         for j, row in enumerate(u)]
    rates = [f.add(row, f.scale(nu, f.lap(ui))) for row, ui in zip(N, u)]
    norms = [Q(1,2), Q(1,2), Q(1,2), Q(1,4)]
    projected = [s.factor(mean(f.dot(rates, unit), ring)/s.Rational(str(norm)))
                 for unit, norm in zip(units, norms)]
    aa,bb,cc,dd,nn = ring.symbols
    for rate, target in zip(projected, (-nn*aa, -nn*bb,
                            -nn*cc-aa*dd/2, -2*nn*dd+aa*cc)):
        zero(rate-target, 'Exact full PDE projection, retaining pressure and all generated outputs')
    P, Pmix = pressure_work(u, pressure, ring)
    zero(P+aa*bb**2*cc*dd/12, 'Complete canonical parent quartic pressure')
    zero(Pmix+aa*bb**2*cc*dd/4, 'Complete two-orientation shared pressure')
    beta = s.symbols('beta', nonnegative=True)
    alpha = (1+3*beta)/3
    W = alpha*bb**2*cc**2
    Wprime = sum(s.diff(W, v)*rate for v, rate in zip((aa,bb,cc,dd), projected))
    zero(4*(P+beta*Pmix)-Wprime-4*nn*W,
         'The core signed pressure has an exact original-resource primitive')
    E = (aa**2+bb**2+cc**2)/2+dd**2/4
    Eprime = sum(s.diff(E, v)*rate for v, rate in zip((aa,bb,cc,dd), projected))
    zero(Eprime+nn*(aa**2+bb**2+cc**2+dd**2),
         'Parent exchange preserves energy before its viscous dissipation')
    projected_field = [f.add(*(f.scale(ring.from_sympy(rate), unit[j])
                              for rate, unit in zip(projected, units))) for j in range(3)]
    hidden = [f.add(rate, f.scale(-1, expected)) for rate, expected in zip(rates, projected_field)]
    require(any(hidden), 'The parent manifold is not asserted to be invariant')
    for unit in units:
        zero(mean(f.dot(hidden, unit), ring), 'Every hidden output is retained and orthogonal to the observed parents')
    return dict(parent_projected_rates=list(map(str, projected)),
                complete_pressure=str(P), complete_shared_pressure=str(Pmix),
                compensator=str(W), parent_energy=str(E), parent_energy_rate=str(Eprime),
                hidden_output_supports=list(map(len, hidden)),
                hidden_outputs_nonzero=True,
                scope='Complete exact projected NS vector field, not a closed physical four-mode evolution')


def arbitrary_history_identity():
    a,b,c,d,nu,beta,fb,fc,delta = s.symbols('a b c d nu beta f_b f_c DeltaP')
    alpha = (1+3*beta)/3
    W = alpha*b*b*c*c
    Wp = s.diff(W,b)*(-nu*b+fb)+s.diff(W,c)*(-nu*c-a*d/2+fc)
    core = -alpha*a*b*b*c*d
    H = 4*delta-2*alpha*(b*c*c*fb+b*b*c*fc)
    zero(core+4*delta-Wp-4*nu*W-H,
         'Full actual pressure splits into compensated parents and retained hidden feedback')
    E0,z,b2,c2 = s.symbols('E0 Z b2 c2', nonnegative=True)
    # E_parent=(b²+c²)/2 <= E <= E0, Z>=E_parent.
    # Product <= E_parent² <= E0*E_parent <= E0*Z.
    zero(((b2+c2)/2)**2-b2*c2-(b2-c2)**2/4,
         'Exact parent product bound used by original kinetic dissipation')
    E,Z,Rp,D,G,Dm,Ep=s.symbols('E Z Rp D G Dmix Ep')
    J=alpha*E*E-W
    Jp=2*alpha*E*(-2*nu*Z)-Wp
    Lambda=2*D+4*G+3*beta*Dm
    Xi=Lambda+4*alpha*(E*Z-b*b*c*c)
    zero((4*(core/4+delta)-nu*(3*D+4*G+3*beta*Dm))
         +Jp+nu*D-(H-nu*Xi),
         'The complete corrected quartic retains the full viscous slack')
    return dict(alpha=str(alpha),
                retained_defect=str(H), full_pressure_split='4(P+beta Pmix)=Wprime+4nu W+H',
                full_defect='H=4(DeltaP)-2alpha(b c² f_b+b² c f_c)',
                original_core_payment='J_core=alpha E²-W>=0; J_coreprime+c_core=-4nu alpha(EZ-b²c²)<=0',
                original_core_cost='4(P(q)+beta Pmix(q))+2alpha(b c² f_b+b² c f_c)',
                original_core_allowance='alpha E0²-W0',
                full_corrected_stock='R_corrected=R+alpha E²-W>=F',
                full_corrected_identity='R_correctedprime+nu D=H-nu Xi',
                complete_diffusion='Xi=2D+4G+3beta Dmix+4alpha(EZ-b²c²)>=0',
                original_cumulative_bound='C<=alpha E0²-W0+integral(H-nu Xi)',
                scope='Exact scalar identity; physical coefficient evolution and original-energy payment are analytic for actual histories')


def complete_initial_return():
    jets = w.coefficient_jets(4)
    units = bases()
    parents = [[s.factor(w.pair(u, unit)/s.Rational(str(norm))) for u in jets]
               for unit,norm in zip(units, (Q(1,2),Q(1,2),Q(1,2),Q(1,4)))]
    beta = s.symbols('beta', nonnegative=True)
    alpha = (1+3*beta)/3
    square = lambda row: [s.factor(sum(row[i]*row[n-i] for i in range(n+1)))
                          for n in range(5)]
    b2,c2 = square(parents[1]),square(parents[2])
    W = [s.factor(alpha*sum(b2[i]*c2[n-i] for i in range(n+1))) for n in range(5)]
    A,B,C = w.A,w.B,w.C
    full_square = [f.add(*(f.dot(jets[i],jets[n-i]) for i in range(n+1))) for n in range(5)]
    F = [s.factor(sum(w.mean_product(full_square[i],full_square[n-i])
                      for i in range(n+1))) for n in range(5)]
    plus = cj.fourth_coefficients([f.add(u[0],u[2]) for u in jets])
    minus = cj.fourth_coefficients([f.add(u[0],f.scale(-1,u[2])) for u in jets])
    for p,m in zip(plus,minus):
        zero(p-m, 'Both complete shared orientations have the same family integral')
    R = [s.factor(v+beta*p) for v,p in zip(F,plus)]
    zero(R[2]+(1+3*beta)*A*A*B*B*C*C/6,
         'The actual complete second return agrees with the paid parent primitive')
    remainder = [s.factor(R[n]-W[n]) for n in range(1,5)]
    for n in range(3):
        zero(remainder[n], 'The compensated full hidden pressure has no earlier Euler return')
    expected = A*A*B*B*C*C*((70+255*beta)*A*A+(121-222*beta)*B*B
                           +(196-87*beta)*C*C)/12960
    zero(remainder[-1]-expected, 'Complete original-family hidden fourth coefficient')
    zero(remainder[-1].subs({A:1,B:1,C:1,beta:1})-s.Rational(37,1440),
         'The equal-parent hidden history has a strictly positive fourth coefficient')
    return dict(parent_coefficients=[list(map(str, row)) for row in parents],
                full_joint_coefficients=list(map(str,R)),
                compensator_coefficients=list(map(str,W)),
                full_hidden_integral_first_four=list(map(str,remainder)),
                equal_parent_beta_one_fourth=str(remainder[-1].subs({A:1,B:1,C:1,beta:1})),
                scope='Complete Euler coefficients for the original family; a positive coefficient needs analytic local/viscous transfer before claiming an actual history')


def independent_complete_fields():
    """Literal smooth full NS data, including independent hidden phases."""
    units = bases()
    reports = []
    for amplitudes, nu, phase in [((1,1,1,Q(1,5)),Q(1,500),0),
                                  ((1,1,1,Q(-1,5)),Q(1,500),0),
                                  ((1,1,1,Q(1,4)),Q(1,7),1),
                                  ((1,1,1,Q(1,4)),Q(1,7),-1),
                                  ((-2,3,-1,Q(-1,3)),Q(2,7),1)]:
        ring = f.QQ_I
        q = [f.add(*(f.scale(ring.from_sympy(s.Rational(str(value))), unit[j])
                      for value,unit in zip(amplitudes,units))) for j in range(3)]
        pq = f.tensor_pressure(f.tensor(q,q))
        Nq = [f.add(f.scale(-1,f.adv(q,row)),f.scale(-1,f.diff(pq,j)))
              for j,row in enumerate(q)]
        norm = (Q(1,2),Q(1,2),Q(1,2),Q(1,4))
        projected = [mean(f.dot(Nq,unit),ring)/s.Rational(str(n)) for unit,n in zip(units,norm)]
        hidden = [f.add(row,*(f.scale(-ring.from_sympy(value),unit[j])
                              for value,unit in zip(projected,units)))
                  for j,row in enumerate(Nq)]
        r = [f.scale(ring(phase)/7,row) for row in hidden]
        u = [f.add(a,b) for a,b in zip(q,r)]
        for value,unit,n in zip(amplitudes,units,norm):
            zero(mean(f.dot(u,unit),ring)/s.Rational(str(n))-s.Rational(str(value)),
                 'All visible parents remain the declared joint projection')
        p = f.tensor_pressure(f.tensor(u,u))
        f.equal(p,f.green(f.trace(f.matmul(f.jac(u),f.jac(u)))),
                'Independent full canonical pressure retains every hidden source')
        tangent = [f.add(f.scale(ring.from_sympy(s.Rational(str(nu))),f.lap(row)),
                         f.scale(-1,f.adv(u,row)),f.scale(-1,f.diff(p,j)))
                   for j,row in enumerate(u)]
        rates = [mean(f.dot(tangent,unit),ring)/s.Rational(str(n)) for unit,n in zip(units,norm)]
        a,b,c,d = map(lambda q:s.Rational(str(q)),amplitudes)
        fb,fc = rates[1]+nu*b, rates[2]+nu*c+a*d/2
        fullP,fullPm = pressure_work(u,p,ring)
        coreP,corePm = pressure_work(q,pq,ring)
        beta = s.symbols('beta',nonnegative=True)
        alpha = (1+3*beta)/3
        W = alpha*b*b*c*c
        Wp = 2*alpha*(b*c*c*rates[1]+b*b*c*rates[2])
        H = 4*(fullP+beta*fullPm-coreP-beta*corePm)-2*alpha*(b*c*c*fb+b*b*c*fc)
        zero(4*(fullP+beta*fullPm)-Wp-4*nu*W-H,
             'Literal full physical pressure and actual parent feedback satisfy the history split')
        E = mean(f.dot(u,u),ring)
        Z = sum(mean(f.mul(f.diff(row,j),f.diff(row,j)),ring)
                for row in u for j in range(3))
        Ep = 2*mean(f.dot(u,tangent),ring)
        zero(Ep+2*nu*Z,'Full unforced kinetic dissipation pays the original parent stock')
        require(b*b*c*c <= E*E and b*b*c*c <= E*Z,
                'The projected parent product obeys the full physical energy prices')
        if phase:
            require(fb != 0 or fc != 0,
                    'The independent full hidden fixtures retain actual parent feedback')
        squared=f.dot(u,u)
        D=sum(mean(f.mul(f.diff(squared,j),f.diff(squared,j)),ring) for j in range(3))
        G=sum(mean(f.add(f.mul(squared,f.dot([f.diff(row,j) for row in u],
                                            [f.diff(row,j) for row in u])),
                        f.scale(-1,f.mul(f.dot(u,[f.diff(row,j) for row in u]),
                                         f.dot(u,[f.diff(row,j) for row in u])))),ring)
              for j in range(3))
        mixed_D=[]
        mixed_Rp=[]
        for sign in (-1,1):
            v=f.add(u[0],f.scale(sign,u[2]))
            vp=f.add(tangent[0],f.scale(sign,tangent[2]))
            v2=f.mul(v,v)
            mixed_D.append(sum(mean(f.mul(f.diff(v2,j),f.diff(v2,j)),ring) for j in range(3)))
            mixed_Rp.append(4*mean(f.mul(f.mul(v2,v),vp),ring))
        Dm=sum(mixed_D)/2
        Rp=4*mean(f.mul(squared,f.dot(u,tangent)),ring)+beta*sum(mixed_Rp)/2
        Xi=2*D+4*G+3*beta*Dm+4*alpha*(E*Z-b*b*c*c)
        Jp=2*alpha*E*Ep-Wp
        zero(Rp+Jp+nu*D-H+nu*Xi,
             'Full physical derivative, transport, pressure and complete diffusion match the corrected stock')
        require(D>=0 and G>=0 and Dm>=0 and E*Z>=b*b*c*c,
                'The full physical corrected diffusion price is nonnegative')
        reports.append(dict(amplitudes=list(map(str,amplitudes)),viscosity=str(nu),hidden_phase=phase,
                            full_pressure=str(fullP),shared_pressure=str(fullPm),
                            feedback_b=str(fb),feedback_c=str(fc),full_energy=str(E),
                            full_energy_rate=str(Ep),hidden_defect=str(s.factor(H)),
                            complete_corrected_diffusion=str(s.factor(Xi)),
                            scope='Complete physical NS initial tangent of a separately declared smooth datum, not claimed reachability from the original three-parent seed'))
    require(reports[0]['full_energy']==reports[1]['full_energy']
            and s.Rational(reports[0]['full_pressure']) == -s.Rational(reports[1]['full_pressure']),
            'Equal parent energy can carry opposite complete phase-dependent pressure work')
    return reports


def independent_derivatives():
    """Full binomial PDE derivative recurrence, separate from family coefficients."""
    from cyclic_pressure_history import velocity_time_jets
    ring=f.QQ_I
    units=bases()
    reports=[]
    for amps in ((1,1,1),(-1,2,-3),(Q(1,4),2,3)):
        initial=ag.cc.initial(amps,sine=False)
        derivatives,_=velocity_time_jets(initial,0,4)
        jets=[[f.scale(ring.from_sympy(s.Rational(1,factorial(n))),row)
               for row in velocity] for n,velocity in enumerate(derivatives)]
        parents=[[mean(f.dot(velocity,unit),ring)/s.Rational(str(norm)) for velocity in jets]
                 for unit,norm in zip(units,(Q(1,2),Q(1,2),Q(1,2),Q(1,4)))]
        def square(fields):
            return [f.add(*(f.mul(fields[i],fields[n-i]) for i in range(n+1)))
                    for n in range(5)]
        full=[f.add(*(f.dot(jets[i],jets[n-i]) for i in range(n+1))) for n in range(5)]
        fourth=lambda fields:s.factor(sum(mean(f.mul(fields[i],fields[4-i]),ring)
                                          for i in range(5)))
        plus=square([f.add(u[0],u[2]) for u in jets])
        R4=fourth(full)+fourth(plus)
        b2=[sum(parents[1][i]*parents[1][n-i] for i in range(n+1)) for n in range(5)]
        c2=[sum(parents[2][i]*parents[2][n-i] for i in range(n+1)) for n in range(5)]
        W4=s.Rational(4,3)*sum(b2[i]*c2[4-i] for i in range(5))
        a,b,c=map(lambda v:s.Rational(str(v)),amps)
        expected=a*a*b*b*c*c*(325*a*a-101*b*b+109*c*c)/12960
        zero(R4-W4-expected, 'Independent complete derivative recurrence retains the hidden return')
        reports.append(dict(amplitudes=list(map(str,amps)),viscosity='0',
                            hidden_integral_fourth=str(s.factor(R4-W4))))
    return reports


def main(args):
    result = dict(status='Exact complete parent primitive checks passed',
                  core=complete_core(), actual_history=arbitrary_history_identity(),
                  initial_return=complete_initial_return(),
                  independent_fields=independent_complete_fields(),
                  independent_derivatives=independent_derivatives(),
                  source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  scope='Exact full-field identities and analytic actual-history core payment; full hidden-history allowance and family closure remain open')
    result['dependencies_sha256']=cj.dependencies()
    Path(args.out).write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2),flush=True)


if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--out',required=True)
    main(parser.parse_args())
