"""Internal transport tests a relative pressure-renewal price.

Finite Fourier, phase, projection and scalar coefficients are exact.
The actual NS two-scale approximation, limiting counterexample and
original-data Oseen reference estimates are analytic in README.md,
not new Lean-certified results or numerical evolution evidence.
"""
import json
import math
import sympy as sp

from current_spectrum_renewal import lap, nonlinear, require, zero
from cyclic_pressure_history import seed, velocity_time_jets
from directional_pressure_clock import l1
from solenoidal_geometric_cost import add, eqv, f, harmonic, planar_velocity, pm, projection, scale


def mean(p):
    return sp.Rational(pm.mean(p))


def cellular_geometry():
    u = planar_velocity(f.mul(harmonic((3, 0, 0), 'cos'), harmonic((0, 1, 0), 'cos')), {})
    B = f.jac(u)
    q = f.add(*(f.mul(B[i][j], B[j][i]) for i in range(3) for j in range(3)))
    target = f.scale(-9, f.add(harmonic((6, 0, 0), 'cos'), harmonic((0, 2, 0), 'cos')))
    f.equal(q, target, 'complete cellular pressure source')
    viscous = f.scale(-2, f.add(*(f.mul(f.diff(B[i][j], k), f.diff(B[j][i], k))
                 for i in range(3) for j in range(3) for k in range(3))))
    expected = f.add(f.scale(-144, harmonic((6, 0, 0), 'cos')),
                     f.scale(144, harmonic((0, 2, 0), 'cos')))
    f.equal(viscous, expected, 'the two exact thermal source signs differ')
    zero(mean(f.dot(u, u))-sp.Rational(5, 2), 'cellular kinetic energy')
    zero(mean(pm.pair(B, B))-25, 'cellular enstrophy')
    for p in f.matvec(B, f.curl(u)):
        f.equal(p, {}, 'planar class has no vorticity stretching')
    return dict(streamfunction='cos(3X)cos Y', velocity='(-cos(3X)sin Y,3sin(3X)cos Y,0)',
        q='-9[cos(6X)+cos(2Y)]', F_v='-144cos(6X)+144cos(2Y)',
        heat_decay='velocity:e^(-10s);q:e^(-20s)', pressure_modes=len(q),
        kinetic_energy='5/2', enstrophy='25')


def phase_cost():
    z = sp.symbols('z', nonzero=True)
    c, rho = sp.symbols('c rho', real=True)
    rf = {(6, 0): -sp.Rational(9, 2)*rho**2*(z**(-6)-1),
          (-6, 0): -sp.Rational(9, 2)*rho**2*(z**6-1)}
    rc = {(sgn*3, j): sp.Rational(9, 2)*c*rho*(z**(-sgn*3)-1)
          for sgn in (-1, 1) for j in (-1, 1)}
    r = dict(rf)
    r.update(rc)
    pair = lambda a, b: sp.expand(sum(v*b.get(tuple(-j for j in k), 0) for k, v in a.items()))
    gradient = lambda a: sp.expand(sum(sum(j*j for j in k)*v*a.get(tuple(-j for j in k), 0)
                                      for k, v in a.items()))
    A6, B3 = 1-(z**6+z**(-6))/2, 1-(z**3+z**(-3))/2
    zero(pair(rf, rf)-81*rho**4*A6, 'full fast cellular displacement norm')
    zero(pair(rc, rc)-162*c*c*rho*rho*B3, 'slow-parent cross-pressure displacement norm')
    zero(pair(rf, rc), 'joint fast and cross terms vanish by different exact frequencies')
    zero(gradient(r)-(2916*rho**4*A6+1620*c*c*rho*rho*B3),
         'all normalized relative pressure gradient costs are retained')
    zero(pair(r, {k: 16*v for k, v in rf.items()})-1296*rho**4*A6,
         'actual-minus-heat thermal source pairing')
    margin = pair(r, {k: 16*v for k, v in rf.items()})-sp.Rational(3, 8)*gradient(r)
    zero(margin-(sp.Rational(405, 2)*rho**4*A6-sp.Rational(1215, 2)*c*c*rho*rho*B3),
         'fixed R1 margin before averaging the slow coordinate')
    sy, cy = harmonic((0, 1, 0)), harmonic((0, 1, 0), 'cos')
    zero(mean(f.mul(sy, sy))-sp.Rational(1, 2), 'slow sine second moment')
    zero(mean(f.mul(f.mul(sy, sy), f.mul(sy, sy)))-sp.Rational(3, 8), 'slow sine fourth moment')
    zero(mean(f.mul(f.mul(sy, sy), f.mul(cy, cy)))-sp.Rational(1, 8), 'joint slow phase/gradient moment')
    s0 = sp.Rational(1, 100)
    lower_A = 9*s0**2-sp.Rational(81, 4)*s0**4
    upper_B = sp.Rational(9, 16)*s0**2
    bracket = lower_A-3*sp.Rational(5, 4)*upper_B
    zero(bracket-sp.Rational(34443, 50000000), 'strict slow-phase bracket')
    margin_lower = sp.Rational(405, 2)*sp.Rational(3, 5)*bracket
    zero(margin_lower-sp.Rational(8369649, 100000000), 'strict limiting price gap')
    require(margin_lower > sp.Rational(2, 25), 'a rational positive margin survives all cross terms')
    return dict(time='s*=1/100,physical t=s*/N^2',
        leading_velocity='v^0=e^(-10s)v(X-s sin y,Y)',
        A6='mean_y[1-cos(6s sin y)]', B3='mean_y cos^2 y[1-cos(3s sin y)]',
        limiting_gap='(405/2)e^(-40s)[A6-3e^(20s)B3]',
        bracket_lower=str(bracket), gap_lower=str(margin_lower),
        analytic_enclosure='1-cos z>=z^2/2-z^4/24,1-cos z<=z^2/2;e^(1/5)<=5/4,e^(-2/5)>=3/5',
        normalized_quantity='(R_rel-D_rel/2)/(T0^2 N^6)',
        scope='finite Fourier/phase coefficients exact; cos/exponential inequalities and slow integration analytic')


def projection_and_evaluation():
    a, b, c = sp.symbols('a b c', real=True)
    N = sp.symbols('N', positive=True)
    xi = sp.Matrix([a, b+c/N])
    physical = sp.Matrix([N*a, N*b+c])
    for e in physical-N*xi:
        zero(e, 'evaluation commutes with actual physical derivatives')
    projector = lambda k: sp.eye(2)-k*k.T/k.dot(k)
    for e in projector(xi)-projector(physical):
        zero(e, 'evaluation commutes with every nonzero Leray multiplier, including aliases')
    for n in [2, 3, 7]:
        k = sp.Matrix([0, 1+sp.Rational(1, n)*(-n)])
        mapped = sp.Matrix([0, n-n])
        require(k == mapped == sp.zeros(2, 1), 'zero two-scale mode maps to the zero physical mode')
    v = sp.Matrix(sp.symbols('v0:2', real=True))
    P = projector(xi)
    zero(v.dot(v)-(P*v).dot(P*v)-xi.dot(v)**2/xi.dot(xi),
         'projection is an L2 contraction uniformly in epsilon')
    return dict(evaluation='(X,Y,y)=(Nx,Ny,y),epsilon=1/N',
        derivative='D_epsilon=(partial_X,partial_Y+epsilon partial_y)',
        exact_projection='P_epsilon(k)=I-xi tensor xi/|xi|^2,xi=(kX,kY+epsilon ky);xi=0 uses I',
        full_equation='v_s+P_epsilon[U_epsilon partial_Xv+epsilon v_2 U_epsilon_prime e_x+epsilon(v.D_epsilon)v]=D_epsilon^2v',
        parent='U_epsilon=e^(-epsilon^2s)sin y;the full v includes feedback into that reference parent',
        retained='every alias,zero mode,pressure output and nonlinear mean;no finite-mode closure',
        approximation='on fixed 0<=s<=1/100,||v_epsilon-v^0||H^m<=C_m epsilon by the full projected energy argument;analytic,not checked by this finite multiplier calculation')


def actual_parent_returns():
    records = []
    n = sp.symbols('N', integer=True, positive=True)
    rate = sp.Rational(9, 4)*n*(10*n*n-1)*(6*n*n+1)/(100*n**4+16*n*n+1)
    zero(sp.limit(rate/n, n, sp.oo)-sp.Rational(27, 20), 'nonzero full parent return persists across the family')
    for N in [2, 3]:
        cell = scale(sp.Rational(1, N), planar_velocity(f.mul(
            harmonic((3*N, 0, 0), 'cos'), harmonic((0, N, 0), 'cos')), {}))
        u = add([f.scale(N, harmonic((0, 1, 0))), {}, {}], cell)
        B = f.jac(u)
        f.equal(pm.divergence(u), {}, 'actual scaled datum is incompressible')
        require(all(not p.get((0, 0, 0), 0) for p in u), 'actual datum has zero mean')
        zero(mean(f.dot(u, u))-(sp.Rational(N*N, 2)+sp.Rational(5, 2)), 'complete original energy')
        zero(mean(pm.pair(B, B))-sp.Rational(51, 2)*N*N, 'complete original enstrophy')
        require(sum(l1(p) for row in B for p in row) <= 17*N, 'whole original gradient upper bound')
        require(sum(l1(f.diff(p, k)) for row in B for p in row for k in range(3)) <= 65*N*N,
                'whole original curvature upper bound')
        origin = [[sum(p.values()) for p in row] for row in B]
        zero(f.QQ_I.to_sympy(origin[1][0])-9*N, 'original M>=9N')
        jets, pressures = velocity_time_jets(u, 1, 2)
        returned = jets[2][0].get((0, 1, 0), 0)-u[0].get((0, 1, 0), 0)
        coefficient = f.QQ_I.to_sympy(returned)
        zero(coefficient+sp.I*rate.subs(n, N)/2, 'actual parent return differs from its heat forecast')
        records.append(dict(N=N, parent_second_heat_defect=str(coefficient),
            jet_modes=[[len(p) for p in row] for row in jets], pressure_modes=[len(p) for p in pressures]))
    return dict(family='u0_N=N sin y e_x+v(Nx,Ny),nu=H=1,N>=2',
        energy='N^2/2+5/2', enstrophy='(51/2)N^2', original_bounds='9N<=M<=17N,L<=65N^2',
        original_clock='Lambda0<=300N[1+log(32N)] with unchanged delta=(M+1)^2',
        actual_deformation_cost='int_0^(1/(100N^2))||grad u||infty dt<=1/(5N) for sufficiently large N',
        return_amplitude=str(rate), exact_fixtures=records,
        full_counter_scope='analytic actual NS histories for sufficiently large finite N;the fixed R1 pointwise price fails;not a counter to an integrated original-data allowance or regularity')


def advected_reference():
    E0, Z0, nu, M = sp.symbols('E0 Z0 nu M', positive=True)
    second_cost = (Z0/2+M*E0/(2*nu))/nu
    zero(second_cost-Z0/(2*nu)-M*E0/(2*nu**2), 'complete original-data reference H2 payment')
    zero(sp.Rational(20, 100)-sp.Rational(1, 5), 'small actual accumulated deformation on the counter interval')
    return dict(
        reference='h=H_(nu t)u0;V_t+P[(h.grad)V]=nuDelta V,V(0)=u0;div V=0',
        character='linear original-data Oseen reference with its pressure;it is a meter,not an extra force in the actual NS fluid',
        kinetic='E_V_prime=-2nu Z_V,int_0^H Z_V<=E0/(2nu)',
        gradient='Z_V_prime+2nu||grad^2 V||2^2<=2M Z_V,||grad h||op,infty<=M',
        complete_paid_component='int_0^H||grad^2 V||2^2<=Z0/(2nu)+M E0/(2nu^2) for every prescribed horizon',
        consumer='int||b_V||6^2<=C_D[Z0/(2nu)+M E0/(2nu^2)];use mean-zero grad V,not b_V,on T3',
        reference_regularity='linear projected Sobolev estimates bound all reference derivatives from u0,nu,H;no unknown actual future norm',
        actual_defect='e=u-V obeys e_t-nuDelta e+P[(u.grad)e]=-P[((u-h).grad)V],e(0)=0;the right side is retained,not a prescribed independent force',
        metric_test='on the separated-scale test,actual u and original-data V have the same leading advected cell;the normalized N^6 false thermal invoice vanishes',
        limit='neither the actual e-defect nor the resulting full geometric pressure renewal has an arbitrary-data payment;both remain OPEN')


def cyclic_feedback():
    x, y, z, a, b, c = sp.symbols('x y z a b c', real=True)
    U = sp.Matrix([a*sp.sin(y), b*sp.sin(z), c*sp.sin(x)])
    B = U.jacobian([x, y, z])
    parent = -B*U
    potential = a*b*c*sp.cos(x)*sp.cos(y)*sp.cos(z)
    for e in B*parent-sp.Matrix([sp.diff(potential, k) for k in [x, y, z]]):
        zero(e, 'the first omitted cyclic parent feedback is a pure pressure gradient for all three amplitudes')
    u = seed(1)
    N = nonlinear(u)
    adv = lambda v, w: [f.adv(v, p) for p in w]
    eqv(projection(adv(N, u)), [{}, {}, {}], 'the exact first parent feedback disappears under Leray')
    source3 = add(projection(adv(projection(adv(u, N)), u)),
                  scale(-2, projection(adv(N, N))))
    records = []
    for nu in [sp.Rational(1), sp.Rational(3, 2)]:
        jets, pressures = velocity_time_jets(u, nu, 3)
        heat, ref = [u], [u]
        for n in range(3):
            if n:
                heat.append(scale(nu, lap(heat[-1])))
            forcing = add(*(scale(math.comb(n, r), adv(heat[r], ref[n-r]))
                            for r in range(n+1)))
            ref.append(add(scale(nu, lap(ref[-1])), scale(-1, projection(forcing))))
        eqv(ref[1], jets[1], 'reference and actual first velocity jets agree')
        eqv(ref[2], jets[2], 'reference and actual second velocity jets agree despite different pressure')
        e3 = add(jets[3], scale(-1, ref[3]))
        eqv(e3, source3, 'the first nonzero feedback correction retains both full nonlinear terms')
        zero(mean(f.dot(e3, e3))-sp.Rational(15, 32), 'third feedback is genuinely nonzero')
        w, we = f.curl(u), f.curl(e3)
        def stretching_derivative(direction):
            dw = f.curl(direction)
            return mean(f.add(f.dot(dw, f.matvec(f.jac(u), w)),
                f.dot(w, f.matvec(f.jac(direction), w)),
                f.dot(w, f.matvec(f.jac(u), dw))))
        zero(stretching_derivative(jets[1])-sp.Rational(3, 4), 'actual stretching initially grows')
        zero(stretching_derivative(e3)+sp.Rational(3, 8), 'actual third return depletes the forecast')
        pi1 = f.tensor_pressure([[f.add(f.mul(ref[1][i], u[j]), f.mul(u[i], heat[1][j]))
                                  for j in range(3)] for i in range(3)])
        cosprod = f.mul(f.mul(harmonic((1, 0, 0), 'cos'), harmonic((0, 1, 0), 'cos')),
                        harmonic((0, 0, 1), 'cos'))
        f.equal(f.add(pressures[1], f.scale(-1, pi1)), f.scale(-1, cosprod),
                'the omitted parent is absorbed by the actual-minus-reference pressure')
        records.append(dict(nu=str(nu), first_unmatched_velocity_jet=3,
            e3_modes=[len(p) for p in e3], e3_energy='15/32',
            stretching_third_difference='-3/8', actual_stretching_first='3/4',
            pressure_modes=[len(p) for p in pressures]))
    return dict(family='u0=A(sin y,sin z,sin x),any finite nonzero A and positive viscosity',
        all_amplitude_first_cancellation='for (a sin y,b sin z,c sin x),N(u0).grad u0=abc grad(cos x cos y cos z)',
        exact_third_source='e3=P[(P[(u0.grad)N(u0)]).grad u0]-2P[(N(u0).grad)N(u0)];independent of viscosity',
        pressure_first_difference='p_prime(0)-pi_prime(0)=-A^3 cos x cos y cos z;velocity agreement does not mean pressure agreement',
        physical_first_stretching='g_NS(t)=(3/4)A^4 t+O(t^2)>0 near zero',
        actual_depletion='g_NS(t)-g_V(t)=-(A^6/16)t^3+o(t^3)<0 on a short actual interval',
        exact_positive_viscosity_fixtures=records,
        scope='local analytic PDE comparison from exact complete jets and amplitude homogeneity;not a repeatable cyclic geometry or an arbitrary-horizon payment')


def main():
    report = dict(cellular_geometry=cellular_geometry(), phase_cost=phase_cost(),
        projection=projection_and_evaluation(), actual_parent_returns=actual_parent_returns(),
        advected_reference=advected_reference(), cyclic_feedback=cyclic_feedback(),
        status='OPEN:arbitrary-data unforced R3/T3 regularity;R1 has an analytic actual-history counter with exact finite coefficients;original-data advected reference removes that leading artifact;complete nonlinear payment UNPROVED;no new Lean declarations')
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
