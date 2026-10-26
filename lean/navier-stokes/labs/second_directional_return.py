"""An actual unforced pressure return changes a stochastic depletion sign.

The full Fourier NS jets and two independent inherited-moment calculations
are exact. Classical uniform local existence and joint continuity give
an actual short-time sign reversal for every sufficiently small initial
parameter. Those PDE/stochastic arguments remain analytic, not Lean
certificates or numerical trajectory enclosures. No later reset of the
Cauchy law, infinite renewal or global regularity is asserted.
"""
import itertools,json
from fractions import Fraction as Q
import sympy as s
from directional_pressure_feedback import base,profile,pressure_coefficient,matrix,vector
from current_spectrum_renewal import zero,require
from cyclic_pressure_history import velocity_time_jets
from solenoidal_geometric_cost import f,add,scale,harmonic
from caloric_tangent_projection import normalize

coords=s.symbols('x y z',real=True)
nu=s.Integer(1);eps=s.Integer(1)
def trunc(expr,order=4):
 p=s.Poly(s.expand(expr),*coords)
 return s.Add(*(c*s.prod(v**a for v,a in zip(coords,k)) for k,c in p.terms() if sum(k)<=order))
def each(m,order=4):return m.applyfunc(lambda v:trunc(v,order))
at=lambda z:s.simplify(z.subs(dict.fromkeys(coords,0)))
def mat_at(m):return m.applyfunc(at)
grad=lambda z:s.Matrix([s.diff(z,x) for x in coords])
lap=lambda z:sum(s.diff(z,x,2) for x in coords)
def series_power(r,p,order=4):
 r0=at(r);d=trunc(r-r0,order);out=s.Integer(1);power=s.Integer(1)
 for j in range(1,order+1):
  power=trunc(power*d,order);out+=s.binomial(p,j)*power/r0**j
 return trunc(r0**p*out,order)

# The hidden W starts at order6; these complete needed local jets are
# therefore the same in both pressure phases.
x,y,z=coords
sn=lambda t:t-t**3/6+t**5/120
cs=lambda t:1-t**2/2+t**4/24
u=s.Matrix([sn(z)-sn(y)+cs(y),sn(x)-sn(z),sn(y)-sn(x)])
B=u.jacobian(coords);S=(B+B.T)/2
w=s.Matrix([s.diff(u[2],y)-s.diff(u[1],z),s.diff(u[0],z)-s.diff(u[2],x),s.diff(u[1],x)-s.diff(u[0],y)])
w=each(w);r=trunc(eps**2+w.dot(w));ir=series_power(r,-1)
q=each(w*w.T*ir);F=series_power(r,s.Rational(1,2))/eps
R=each(F*q)
gb=each(grad(r)*ir/2,3);a=trunc(s.trace(S*q));D1=each(2*nu*sum((gb[j]*q.diff(coords[j]) for j in range(3)),s.zeros(3)),2)
Q1=each(nu*q.applyfunc(lap)-sum((u[j]*q.diff(coords[j]) for j in range(3)),s.zeros(3))+B*q+q*B.T-2*a*q,1)
Rbar1=each(Q1+D1,1)
ht=trunc(nu*(lap(r)*ir/2-grad(r).dot(grad(r))*ir**2/4)-u.dot(gb)+a,1)
D2=mat_at(nu*D1.applyfunc(lap)-sum((u[j]*D1.diff(coords[j]) for j in range(3)),s.zeros(3))+B*D1+D1*B.T
    +2*nu*sum((s.diff(ht,coords[j])*q.diff(coords[j])+gb[j]*Rbar1.diff(coords[j]) for j in range(3)),s.zeros(3)))
d1=mat_at(D1)

def direct_moments(first_velocity):
 u1=vector(first_velocity);b1=matrix(f.jac(first_velocity));b0=mat_at(B);w0=mat_at(w);q0=mat_at(q);f0=at(F)
 a1=(w0.T*b1*w0)[0]/at(r)
 require(b0+b0.T==s.zeros(3) and b0*w0==s.zeros(3,1),'the physical null-strain skew core')
 require(vector(f.curl(first_velocity))==-nu*w0,'the full actual initial vorticity drift')
 require(mat_at(w.diff(x))==mat_at(w.diff(z))==s.zeros(3,1),'the only initial gradient noise is the retained y derivative')
 sources={'F':trunc(a*F),'Q':each(B*q+q*B.T-2*a*q),'R':each(B*R+R*B.T-a*R)}
 values={'F':s.Matrix([[F]]),'Q':q,'R':R}
 first={}
 for name,v in values.items():
  source=s.Matrix([[sources[name]]]) if name=='F' else sources[name]
  first[name]=each(nu*v.applyfunc(lap)-sum((u[j]*v.diff(coords[j]) for j in range(3)),s.zeros(*v.shape))+source,2)
 second={};h=s.symbols('h',real=True);wy=mat_at(w.diff(y));zw=w0+h*wy;rz=eps**2+zw.dot(zw)
 stateq=zw*zw.T/rz;statef=s.sqrt(rz)/eps
 statephi={'F':s.Matrix([[statef]]),'Q':stateq,'R':statef*stateq}
 for name,v in values.items():
  ph=statephi[name].applyfunc(lambda zz:s.diff(zz,h,2).subs(h,0))
  if name=='F':extra=s.Matrix([[f0*a1]])
  else:
   v0=mat_at(v);extra=b1*v0+v0*b1.T-(2 if name=='Q' else 1)*a1*v0+nu*(b0*ph+ph*b0.T)
  second[name]=mat_at(nu*first[name].applyfunc(lap)-sum((u[j]*first[name].diff(coords[j]) for j in range(3)),s.zeros(*v.shape))
    -sum((u1[j]*v.diff(coords[j]) for j in range(3)),s.zeros(*v.shape)))+extra
 m1=at(first['F'][0]);m2=second['F'][0];rr0=mat_at(R)
 direct1=mat_at(first['R'])/f0-rr0*m1/f0**2-mat_at(first['Q'])
 direct2=second['R']/f0-rr0*m2/f0**2-2*mat_at(first['R'])*m1/f0**2+2*rr0*m1**2/f0**3-second['Q']
 for v in direct1-d1:zero(v,'independent inherited direction first derivative')
 for v in direct2-D2:zero(v,'independent inherited direction second derivative')
 return True


def second_parent():
    out = {}
    for j in range(4):
        coefficient = Q((-1)**j*int(s.binomial(7, 3-j)), 64)
        out = f.add(out, f.scale(coefficient, harmonic((0, 0, 2*(2*j+1)))))
    return [out, {}, {}]


def physical_family():
    first, _ = profile(3, 2)
    second = second_parent()
    amplitude = Q(2208567, 13312)
    original = normalize(add(base(), scale(amplitude, first)))
    # The initial quadratic pressure of a univariate shear is exactly zero.
    lone, lone_pressure = velocity_time_jets(second, Q(1), 1)
    f.equal(lone_pressure[0], {}, 'the second parent has no quadratic self pressure')
    for i in range(3):
        f.equal(f.adv(second, second[i]), {}, 'the second parent has no quadratic self acceleration')
    mixed = [f.add(f.adv(first, second[i]), f.adv(second, first[i])) for i in range(3)]
    require(any(mixed), 'the two hidden parents generate a genuine new internal mode family')
    f.equal(f.add(*(f.diff(mixed[i], i) for i in range(3))), {},
            'the retained mixed parent source is initially solenoidal')
    def field(n):
        return normalize(add(original, scale(Q(n), second)))
    initial = []
    for n in [0, 1]:
        jets, pressure = velocity_time_jets(field(n), Q(1), 1)
        b1 = matrix(f.jac(jets[1])); s1 = (b1+b1.T)/2
        initial.append((2*s.trace(s1*d1), s.trace(s1*mat_at(q))))
    slope = s.factor(initial[1][0]-initial[0][0])
    critical = s.factor(-initial[0][0]/slope)
    zero(slope-s.Rational(8257536, 124415941), 'uniform linear correlation response to the second initial parent')
    zero(critical-s.Rational(168587281, 21805056), 'exact neutral first-return coefficient')
    zero(initial[1][1]-initial[0][1], 'the second hidden parent preserves the longitudinal stretching rate')
    actual = field(critical)
    jets, pressure = velocity_time_jets(actual, Q(1), 2)
    direct_moments(jets[1])
    require(vector(f.curl(jets[0])) == s.Matrix([2, 2, 2]), 'same initial physical vorticity at the core')
    require(s.Matrix(list(set().union(*(row.keys() for row in actual)))).rank() == 3,
            'the actual finite datum retains all three spatial directions')
    # All required polynomial jets are exact at the core. Each input wave
    # depends on one coordinate, so every mixed input derivative vanishes.
    for row in actual:
        require(all(sum(int(v != 0) for v in k) == 1 for k in row), 'univariate input support for the exact local jet check')
    for i in range(3):
        for j in range(3):
            scalar = dict(actual[i])
            for order in range(6):
                zero(s.Rational(f.evaluate(scalar))-at(s.diff(u[i], coords[j], order)),
                     'the complete actual input agrees with every needed local polynomial jet')
                scalar = f.diff(scalar, j)
    b0 = matrix(f.jac(jets[0])); b1 = matrix(f.jac(jets[1])); b2 = matrix(f.jac(jets[2]))
    s1 = (b1+b1.T)/2; s2 = (b2+b2.T)/2
    zero(2*s.trace(s1*d1), 'the first correlation return is exactly neutral at the base parameter')
    alpha_rate = s.factor(s.trace(s1*mat_at(q)))
    zero(alpha_rate-s.Rational(120, 169), 'the actual longitudinal pressure turn stays strictly positive')
    omega0 = vector(f.curl(jets[0]))
    zero((omega0.T*s1*omega0)[0]-s.Rational(120, 13),
         'the actual physical vortex-stretching production has the same strict positive initial rate')
    parent = s.factor(3*s.trace(s2*d1))
    inherited = s.factor(3*s.trace(s1*D2))
    cubic = s.factor(parent+inherited)
    require(49 < cubic < 50 and 51 < parent < 52 and -3 < inherited < -2,
            'the complete new-parent return reverses the sign of the inherited-direction prediction')
    sym = lambda b: [[f.scale(Q(1, 2), f.add(b[i][j], b[j][i])) for j in range(3)] for i in range(3)]
    S0 = sym(f.jac(jets[0])); S1 = sym(f.jac(jets[1]))
    viscous = matrix([[f.lap(v) for v in row] for row in S1])
    adv_new = -sum((vector(jets[1])[j]*matrix([[f.diff(v, j) for v in row] for row in S0]) for j in range(3)), s.zeros(3))
    adv_old = -sum((vector(jets[0])[j]*matrix([[f.diff(v, j) for v in row] for row in S1]) for j in range(3)), s.zeros(3))
    product = b1*b0+b0*b1
    rotation = -(product+product.T)/2
    pressure_return = -matrix(f.hess(pressure[1]))
    require(s2 == viscous+adv_new+adv_old+rotation+pressure_return,
            'the full second NS jet agrees with the independently differentiated material strain equation')
    pressure_leg = s.factor(3*s.trace(pressure_return*d1))
    require(pressure_leg > 51, 'the retained actual pressure time derivative supplies the dominant return')
    for j, velocity in enumerate(jets):
        f.equal(f.trace(f.jac(velocity)), {}, ('all generated NS jets remain solenoidal', j))
    from helicity_renewal import sobolev_pair
    zero(sobolev_pair(jets[0], jets[1], 0)+sobolev_pair(jets[0], jets[0], 2),
         'actual unforced kinetic energy decreases while the signed correlation changes')
    return dict(first_parent_amplitude=str(amplitude), critical_second_parent=str(critical),
                correlation_parameter_slope=str(slope), longitudinal_rate=str(alpha_rate),
                C_ttt=str(cubic), new_parent_leg=str(parent), inherited_direction_leg=str(inherited),
                pressure_time_leg=str(pressure_leg), pressure_modes=[len(v) for v in pressure],
                velocity_jet_modes=[len(set().union(*(row.keys() for row in v))) for v in jets],
                inherited_moment_second_derivative=str(D2), independent_moment_check=True,
                full_generated_parents_retained=True, C3_between_49_and_50=True)


def actual_unfolding():
    delta, c = s.symbols('delta c', positive=True)
    first, second = delta/c, 6*delta/c
    upper = -delta*first**2/2+s.Rational(5, 4)*c*first**3/6
    lower = -delta*second**2/2+s.Rational(3, 4)*c*second**3/6
    zero(upper+s.Rational(7, 24)*delta**3/c**2, 'strict negative bound at the first actual time')
    zero(lower-9*delta**3/c**2, 'strict positive bound at the later actual time')
    return dict(original_datum='u0(delta)=V+M W1+[Nstar-delta/beta]W2, fixed once',
                initial_C_tt='-delta', critical_C_ttt='c>0',
                uniform_short_time_bound='3c/4<=C_ttt(delta,t)<=5c/4, from joint continuity',
                first_time='delta/c', first_bound='C<=-7delta^3/(24c^2)<0',
                second_time='6delta/c', second_bound='C>=9delta^3/c^2>0',
                actual_NS_histories='every sufficiently small positive rational delta; analytic local PDE/stochastic argument',
                same_inherited_Cauchy_history=True, physical_vortex_stretching_positive_at_both_times=True,
                explicit_numerical_delta_range_certified=False, global_regular_NS_solution_or_blowup_asserted=False,
                uniform_favorable_tilt_sign='REFUTED', original_data_finite_allowance='NOT REFUTED',
                infinitely_repeated_renewal_asserted=False)


def main():
    print(json.dumps(dict(full_second_return=physical_family(), actual_sign_reversal=actual_unfolding(),
        new_Lean_declarations=0, new_axioms=0, numerical_NS_trajectories=0,
        arbitrary_data_global_NS_regularity='OPEN', arbitrary_data_history_payment='OPEN'), indent=2))


if __name__ == '__main__':
    main()
