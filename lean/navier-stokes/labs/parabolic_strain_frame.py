"""Parabolic eigenframe cancellation, viscous price, and coverage audit.

General PDE, integration, spectral inequalities and stochastic/physical
interpretations remain analytic. Exact algebra and actual canonical NS
jets check the identities and constants; no global history bank is proved.
"""
import hashlib
import json
from pathlib import Path
import sympy as s
from moving_strain_frame import seed, f, Q, velocity_time_jets
from solenoidal_geometric_cost import harmonic
from helicity_renewal import pm, modes


def need(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(expr, label):
    need(s.expand(expr) == 0, label)


def norm2(v):
    return sum(q*q for q in v)


def joint_angle_diffusion():
    """Keep tangent-plane cancellations before pricing either gradient."""
    c, sine = s.symbols('c sine', positive=True)
    a1, a2, b1, b2, ell = s.symbols('a1 a2 b1 b2 ell', real=True)
    # e=(0,0,1), xi=(sine,0,c), a=partial xi=(c*a1,a2,-sine*a1),
    # b=partial e=(b1,b2,0). Their unit/tangent constraints are explicit.
    relation = c*c+sine*sine-1
    raw = (-c*(a1*a1+a2*a2+b1*b1+b2*b2)
           +2*c*a1*b1+2*a2*b2-2*ell*sine*a1+4*ell*sine*b1)
    square = c*((a1-b1+sine*ell/c)**2+(a2-b2/c)**2)
    optimized = sine*sine*(b2*b2+ell*ell)/c+2*ell*sine*b1
    zero(s.expand(c*(raw+square-optimized)+relation*b2*b2),
         'the complete joint tangent-gradient identity retains its exact negative square')
    zero(raw.subs({c:1, sine:0})+(a1-b1)**2+(a2-b2)**2,
         'coincident directions leave only dissipation of their gradient difference')
    xi = s.Matrix([sine, 0, c]); e = s.Matrix([0, 0, 1])
    tangent = s.Matrix([c*a1, a2, -sine*a1]); b = s.Matrix([b1, b2, 0])
    zero(xi.dot(tangent), 'the vorticity-direction gradient is tangent to its own sphere')
    zero(e.dot(b), 'the frame gradient is tangent to the frame sphere')
    d = xi.dot(b)
    coordinate_free = sine*sine*(norm2(b)+ell*ell)/c-d*d/c+2*ell*d
    zero(coordinate_free-optimized, 'the signed cross term and transverse component are retained')
    zero(sine*sine*norm2(b)-d*d-sine*sine*b2*b2,
         'the magnitude-gradient cross term has its angular sine factor')
    # G_v is perpendicular to e, so xi.G_v has the SAME sine factor.
    v1, v2 = s.symbols('v1 v2', real=True)
    gv = s.Matrix([v1, v2, 0])
    zero(sine*sine*norm2(gv)-xi.dot(gv)**2-sine*sine*v2*v2,
         'the viscous frame source is contracted before its absolute value is bounded')
    c0, beta, sine_cap = s.Rational(63, 64), s.Rational(6, 7), s.Rational(3, 17)
    sine_squared = 1-c0*c0
    need(sine_cap*sine_cap > sine_squared,
         'the stated rational sine cap holds throughout the same original alignment cone')
    coefficient = ((sine_cap+sine_squared/(2*c0))/(2*beta*beta)
                   +sine_squared/c0+sine_cap/beta)
    need(coefficient == s.Rational(3634223, 9870336)
         and coefficient < s.Rational(3, 8),
         'the complete joint viscous envelope stays below three eighths on the enlarged sector')
    coverage = s.Rational(3, 4)/(beta*beta)
    need(coverage == s.Rational(49, 48),
         'the earlier enstrophy-mass inequality alone forces no uncovered fraction at this gap')
    need(s.Rational(11, 19) < beta,
         'the existing growing complement fixture still has this enlarged sector empty')

    # The original full moving-frame NS datum has a strictly newly admitted
    # patch. No new fluid or projected dynamics is manufactured.
    u = seed()
    jets, pressures = velocity_time_jets(u, Q(1), 1)
    value = lambda q: s.Rational(f.evaluate(q))
    mat = lambda rows: s.Matrix([[value(q) for q in row] for row in rows])
    B0 = mat(f.jac(u)); S0 = (B0+B0.T)/2
    w = s.Matrix([value(q) for q in f.curl(u)])
    wdot = s.Matrix([value(q) for q in f.curl(jets[1])])
    need(S0 == s.diag(-1, -2, 3) and w == 2*e
         and wdot == s.Matrix([0, -6, 4]),
         'a full actual NS jet has aligned growing vorticity in the newly admitted gap range')
    need(beta*2 < 4 < 3*2 and w.dot(wdot) > 0,
         'the admitted patch is strict and lay outside the old gap>=3|omega| sector')
    need(bool(pressures[0]), 'the actual canonical pressure is retained in the fixture')
    return {'sector':'xi.e>=63/64, gap>=6|omega|/7',
            'joint_viscous_share':str(coefficient),
            'share_margin_below_3_over_8':str(s.Rational(3, 8)-coefficient),
            'retained_square':'c sum |partial_j xi-P_xi(partial_j e+(partial_j log r)e)/c|^2 + sum (xi.partial_j e)^2/c',
            'new_patch':'origin of the original full seed: gap=4, |omega|=2, c=1, d|omega|/dt=4 at nu=1',
            'coverage_bound':str(coverage),
            'remaining_complement':'the actual whole-domain growing PF8 fixture still has even this sector empty',
            'scope':'an analytic joint viscous estimate; signed pressure, normalization, frame compatibility and arbitrary-data history payment remain open'}


def complementary_growth():
    """A whole actual growing interval with the paid sector absent everywhere."""
    h = [harmonic((0, 0, 1)), harmonic((0, 0, 1), 'cos'), {}]
    v = [harmonic((0, 2, 0)), harmonic((1, 0, 1)), harmonic((1, 0, 0), 'cos')]
    velocities = [h, v]
    curls = [f.curl(q) for q in velocities]
    inner = lambda a, b: s.Rational(pm.mean(f.dot(a, b)))
    gradient_inner = lambda a, b: sum(inner([f.diff(q, j) for q in a],
                                           [f.diff(q, j) for q in b]) for j in range(3))
    production = [s.Rational(0) for _ in range(4)]
    for i in range(2):
        for j in range(2):
            for k in range(2):
                production[i+j+k] += inner(curls[i], f.matvec(f.jac(velocities[j]), curls[k]))
    need(production == [0, 0, Q(1)/4, 0], 'the complete cubic has a positive exact epsilon-squared coefficient')
    Z = [inner(curls[0], curls[0]), 2*inner(curls[0], curls[1]), inner(curls[1], curls[1])]
    D = [gradient_inner(curls[0], curls[0]), 2*gradient_inner(curls[0], curls[1]),
         gradient_inner(curls[1], curls[1])]
    need(Z == [1, 0, Q(7)/2] and D == [1, 0, Q(21)/2],
         'all prepared vorticity and dissipation resources are retained')
    eps = Q(1)/100
    u = [f.add(a, f.scale(eps, b)) for a, b in zip(h, v)]
    w = f.curl(u)
    B = f.jac(u)
    S = [[f.scale(Q(1)/2, f.add(B[i][j], B[j][i])) for j in range(3)] for i in range(3)]
    cubic = s.Rational(pm.mean(f.trace(f.matmul(f.matmul(S, S), S))))
    need(inner(w, f.matvec(B, w))+Q(4)/3*cubic == 0,
         'the actual Betchov identity puts the same global production into strain geometry')
    need(s.Matrix(modes(u)).rank() == 3, 'the data have genuine third-coordinate parents')
    jets, pressures = velocity_time_jets(u, Q(1), 1)
    expected_pressure = f.add(
        f.scale(Q(2)/3*eps*eps, f.mul(harmonic((0, 2, 0), 'cos'), harmonic((1, 0, 1), 'cos'))),
        f.scale(-eps, f.mul(harmonic((1, 0, 0)), harmonic((0, 0, 1), 'cos'))))
    f.equal(pressures[0], expected_pressure, 'canonical internally generated pressure, not a prescribed force')
    amplitude = Q(8)/(eps*eps)
    actual = [f.scale(amplitude, q) for q in u]
    actual_jets, _ = velocity_time_jets(actual, Q(1), 1)
    actual_w = f.curl(actual)
    rate = 2*inner(actual_w, f.curl(actual_jets[1]))
    need(rate == amplitude**2*(2-21*eps*eps) and rate > amplitude**2,
         'the complete actual positive-viscosity evolution grows global enstrophy')
    need(2*inner(actual, actual_jets[1])+2*inner(actual_w, actual_w) == 0,
         'the same actual flow dissipates kinetic energy')
    spectral = s.symbols('spectral', real=True)
    coordinate = s.symbols('coordinate', real=True)
    base_strain = s.Matrix([[0,0,s.cos(coordinate)/2], [0,0,-s.sin(coordinate)/2],
                            [s.cos(coordinate)/2,-s.sin(coordinate)/2,0]])
    zero(s.trigsimp((spectral*s.eye(3)-base_strain).det())
         -spectral*(spectral**2-s.Rational(1,4)), 'the base strain has uniform simple eigenvalues')
    curl_bound = 0
    for wavevector, polarization in [(s.Matrix([0,2,0]),s.Matrix([1,0,0])),
                                     (s.Matrix([1,0,1]),s.Matrix([0,1,0])),
                                     (s.Matrix([1,0,0]),s.Matrix([0,0,1]))]:
        need(wavevector.dot(polarization) == 0, 'each perturbing wave is exactly solenoidal')
        strain = (polarization*wavevector.T+wavevector*polarization.T)/2
        squared = norm2(wavevector)*norm2(polarization)
        zero((spectral*s.eye(3)-strain).det()-spectral*(spectral**2-squared/4),
             'each transverse wave has the stated exact operator norm')
        curl_bound += s.sqrt(squared)
    zero(curl_bound-3-s.sqrt(2), 'the entire perturbation has curl bound 3+sqrt(2) and strain bound half as large')
    need((5-curl_bound).is_positive and s.Rational(11,19)<3,
         'triangle and Weyl bounds keep both gaps positive and the paid sector empty')
    return {'datum':'A(sin z+eps sin 2y,cos z+eps sin(x+z),eps cos x)',
            'production_coefficients':list(map(str, production)),
            'Z_coefficients':list(map(str,Z)), 'D_coefficients':list(map(str,D)),
            'uniform_initial_bounds':'|omega|>=19A/20; both strain gaps>=9A/20; top gap/|omega|<=11/19<3',
            'explicit_viscosity_one_amplitude':str(amplitude), 'actual_global_enstrophy_rate':str(rate),
            'uniform_bound_scope':'analytic triangle and Weyl inequalities using the exact single-wave spectra; no spatial sampling',
            'positive_interval':'analytic smooth local NS and compact-domain continuity preserve empty paid sector and global growth',
            'scope':'prepared finite burst, not recurrence above an arbitrary original-data threshold or a failed full-datum allowance'}


def main():
    # A block symmetric perturbation T=[[B,v],[v^T,a]].
    a, b, d, z1, z2, v1, v2, aa = s.symbols('a b d z1 z2 v1 v2 aa', real=True)
    B = s.Matrix([[a, b], [b, d]])
    z, v = s.Matrix([z1, z2]), s.Matrix([v1, v2])
    residual = norm2(B)*norm2(z)-norm2(B*z)
    zero(residual-((a*z2-b*z1)**2+(b*z2-d*z1)**2),
         'the tangential block operator estimate is an exact Cauchy square')
    zero(2*(norm2(B)+aa*aa)*norm2(z)-norm2((B-aa*s.eye(2))*z)
         -(norm2((B+aa*s.eye(2))*z)+2*residual),
         'the shifted block bound retains its complete nonnegative remainder')
    E = norm2(B)+aa*aa+2*norm2(v)
    zero(E*E/4-2*(norm2(B)+aa*aa)*norm2(v)
         -(norm2(B)+aa*aa-2*norm2(v))**2/4,
         'the full symmetric perturbation gives the sharp enough curvature constant')
    # These identities give |grad e|^2<=|grad S|^2/(2gap^2) and
    # |Gcurv|<=nu|grad S|^2/gap^2 by the transverse spectral resolvent.
    c, x, y, ell, ang = s.symbols('c x y ell ang', positive=True)
    raw = -c*(x*x+y*y)+2*x*y+2*ell*ang*x+4*ell*ang*y
    bound = -c*x*x/4+(2/c+1-c)*y*y+(4/c+4)*ell*ell*ang*ang
    squares = ((s.sqrt(c/2)*x-s.sqrt(2/c)*y)**2
               +(s.sqrt(c)*x/2-2*ell*ang/s.sqrt(c))**2
               +(y-2*ell*ang)**2)
    need(s.simplify(bound-raw-squares) == 0,
         'the normalized-angle diffusion bound keeps all three Young remainders')
    c0, beta = s.Rational(63, 64), s.Integer(3)
    coefficient = s.simplify(((2/c0+1-c0)/4+s.Rational(1, 2))/beta**2
                            +(4/c0+4)*(1-c0*c0))
    need(0 < coefficient < s.Rational(3, 8),
         'all viscous frame charges use strictly less than three eighths of nuD/Z on this sector')

    # The exact incompressible Fourier identity, not independent S and omega.
    k = s.Matrix(s.symbols('k0:3', real=True))
    h = s.Matrix(s.symbols('h0:3', real=True))
    S = (h*k.T+k*h.T)/2
    zero(norm2(k)*norm2(S)-norm2(k)*norm2(k.cross(h))/2
         -norm2(k)*(k.dot(h))**2,
         'divergence-free modes give integral |grad S|^2=D/2')
    l1, l2, l3 = s.symbols('l1 l2 l3', real=True)
    zero(2*(l1*l1+l2*l2+l3*l3)-(l1-l2)**2
         -((l1+l2)**2+2*l3*l3),
         'gap^2<=2|S|^2: large-gap coverage has a finite enstrophy mass')
    ordered_gap, lower_gap = s.symbols('ordered_gap lower_gap', positive=True)
    ordered = [(2*ordered_gap+lower_gap)/3, (lower_gap-ordered_gap)/3,
               -(ordered_gap+2*lower_gap)/3]
    zero(s.Rational(3, 2)*sum(q*q for q in ordered)-ordered_gap**2
         -lower_gap*(ordered_gap+lower_gap), 'trace-free ordering sharpens top-gap coverage')
    coverage = s.Rational(3, 4)/beta**2
    need(coverage == s.Rational(1, 12), 'at least eleven twelfths lies outside this paid sector')

    # Reuse the preceding complete actual NS datum; no new manufactured flow.
    u = seed()
    # Reduce only the original solid rotation: the nonempty paid patch now
    # has gap 4 and vorticity 1, retaining all generated sources.
    u[0] = f.add(u[0], f.scale(Q(1)/2, harmonic((0, 1, 0))))
    u[1] = f.add(u[1], f.scale(-Q(1)/2, harmonic((1, 0, 0))))
    jets, pressures = velocity_time_jets(u, Q(1), 1)
    value = lambda q: s.Rational(f.evaluate(q))
    mat = lambda rows: s.Matrix([[value(q) for q in row] for row in rows])
    B0 = mat(f.jac(u)); S0=(B0+B0.T)/2; O=(B0-B0.T)/2
    B1=mat(f.jac(jets[1])); S1=(B1+B1.T)/2
    LB=mat(f.jac([f.lap(q) for q in u])); LS=(LB+LB.T)/2
    P=mat(f.hess(pressures[0])); e=s.Matrix([0, 0, 1]); Pi=s.eye(3)-e*e.T
    for j in range(3):
        T=mat([[f.diff(q, j) for q in row] for row in f.jac(u)])
        need((T+T.T)/2 == s.zeros(3), 'the full initial spatial strain gradient vanishes at the receiver')
    w=s.Matrix([value(q) for q in f.curl(u)])
    wdot=s.Matrix([value(q) for q in f.curl(jets[1])])
    need(S0 == s.diag(-1,-2,3) and w == e and wdot == s.Matrix([0,-6,2]),
         'a nonempty strongly aligned large-gap patch has actual positive-viscosity amplification')
    resolvent=s.diag(s.Rational(1, 4),s.Rational(1, 5),0)
    edot=resolvent*Pi*S1*e
    deltae=resolvent*Pi*LS*e
    parabolic=resolvent*Pi*(-O*O-P)*e
    need(edot == s.Matrix([-s.Rational(21, 20),0,0])
         and deltae == s.Matrix([-s.Rational(3, 4),0,0])
         and parabolic == s.Matrix([-s.Rational(3, 10),0,0]),
         'actual pressure and viscosity separate in the parabolic frame equation')
    need(edot-deltae == parabolic,
         'the apparent viscous rotation cancels in Dt e-nuDelta e on the actual NS datum')

    print(json.dumps({
        'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'actual_complement_growth':complementary_growth(),
        'joint_angle_diffusion':joint_angle_diffusion(),
        'parabolic_frame':'Pperp L0 e=(lambda Id-S)^(-1)_perp[-Pperp(O^2+Hessp)e-2nu sum_j Pperp(partial_jS-partial_jlambda Id)partial_je]',
        'gradient_bounds':'|grad e|^2<=|grad S|^2/(2gap^2); |Gcurv|<=nu|grad S|^2/gap^2',
        'actual_material_e_rate':str(edot), 'actual_frame_Laplacian':str(deltae),
        'actual_parabolic_e_rate':str(parabolic),
        'sector':'xi.e>=63/64, gap>=3|omega|, on the chosen eigenbranch',
        'viscous_share':str(coefficient), 'viscous_share_cap':'3/8 of nuD/Z',
        'coverage_cap':str(coverage), 'complement_enstrophy_mass':'at least11/12',
        'normalization':'the full normalized-angle identity retains 2Cov_mu(alpha-nu|gradomega|^2/|omega|^2,theta)',
        'unpaid':'signed canonical-pressure/vorticity source, normalization covariance, complement, eigenbranch/patch compatibility and spatial coherence gain',
        'scope':'a relative viscous charge bound, not a finite original-data bank or control of the full record bill; the high-gap sector cannot cover the fluid',
        'analytic_not_checked':'general spectral/PDE argument, integration and zero-vorticity regularization, coverage, local eigenbranch and original threshold quantifiers',
        'new_Lean_or_arbitrary_data_payment':False,
    },indent=2,sort_keys=True),flush=True)


if __name__ == '__main__':
    main()
