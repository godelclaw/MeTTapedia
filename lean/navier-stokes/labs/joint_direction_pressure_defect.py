"""Exact checks for a pressure defect observed in the current curl direction.

The full field identities, original-data bank and continuation connection
are analytic arguments. This checker checks finite algebra and actual
initial NS jets, not the remaining signed history payment or regularity.
"""
import json
import sympy as sp
import pressure_history_source as f
from cyclic_pressure_history import velocity_time_jets


def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value, label):
    values = list(value) if isinstance(value, sp.MatrixBase) else [value]
    for entry in values:
        require(sp.simplify(entry) == 0, (label, entry))


def mat(prefix):
    return sp.Matrix(3, 3, [sp.Symbol(prefix+'_'+str(i), real=True) for i in range(9)])


def vec(prefix):
    return sp.Matrix(sp.symbols(prefix+'0:3', real=True))


def pair(a, b):
    return sum(x*y for x, y in zip(a, b))


def directional_defect():
    delta, nu, t = sp.symbols('delta nu t', positive=True)
    B, A, Hp, Hh, advA, D1 = [mat(v) for v in ('B','A','Hp','Hh','advA','D1')]
    w, dw = vec('w'), vec('dw')
    n = w/sp.sqrt(w.dot(w)+delta)
    D = B-A
    s = D*n
    a = (n.T*B*n)[0]
    actual_ln = n.jacobian(w)*(B*w)
    zero(actual_ln-B*n+a*n, 'same actual normalized curl production')
    material_s = (-B*B-Hp-advA)*n+D*actual_ln
    expected = -(Hp-Hh)*n-A*(B*n)-Hh*n-advA*n-a*s
    zero(material_s-expected, 'the matrix-square cancellation has order minus A B')
    nt = (w+t*dw)/sp.sqrt((w+t*dw).dot(w+t*dw)+delta)
    n1, n2 = nt.diff(t).subs(t,0), nt.diff(t,2).subs(t,0)
    shifted = (D+t*D1)*nt
    zero(shifted.diff(t,2).subs(t,0)-D*n2-2*D1*n1,
         'all same-direction mixed viscosity products')
    return dict(state='s=(B-A)n with n from CURRENT actual curl',
                nonlinear_matrix_cancellation='D B-B^2=-A B',
                full_viscous_defect='-nu D sum D2n-2nu sum(partial D)(partial n)',
                independently_subtracted_reference_direction=False)


def tensor_product_rules():
    t, x, nu, velocity = sp.symbols('t x nu velocity', real=True)
    n = sp.Matrix([sp.Function('n'+str(i))(t,x) for i in range(3)])
    svec = sp.Matrix([sp.Function('s'+str(i))(t,x) for i in range(3)])
    Q = sp.Matrix(3,3,lambda i,j:sp.Function('Q'+str(i)+str(j))(t,x))
    op = lambda a: a.diff(t)+velocity*a.diff(x)-nu*a.diff(x,2)
    N, R = n*n.T, svec*n.T
    zero(sp.expand(op(N)-op(n)*n.T-n*op(n).T+2*nu*n.diff(x)*n.diff(x).T),
         'direction tensor retains its mixed diffusion')
    zero(sp.expand(op(R)-op(svec)*n.T-svec*op(n).T+2*nu*svec.diff(x)*n.diff(x).T),
         'relative tensor retains the same evolving direction')
    zero(sp.expand(op(Q*N)-op(Q)*N-Q*op(N)+2*nu*Q.diff(x)*N.diff(x)),
         'the pressure tensor retains pressure-direction covariance')
    return dict(pressure_tensor='Pi=(Hess p-Hess p_h)(n tensor n)',
                required_terms='pressure material commutator, Q L N, -2nu sum(partial Q)(partial N)',
                shared_current_direction=True)


def pressure_coercivity():
    D, Q, R0, P = [mat(p) for p in ('D','Q','R','P')]
    n = vec('n')
    N = n*n.T
    svec, R = D*n, D*N
    zero(svec.dot(Q*n)-pair(D,Q*N), 'pressure work needs no inverse of n')
    zero(pair(R,R)-svec.dot(svec)*n.dot(n), 'rank-one tensor norm')
    wedges = sum((D[i,j]*n[k]-D[i,k]*n[j])**2
                 for i in range(3) for j in range(3) for k in range(j+1,3))
    zero(pair(D,D)*n.dot(n)-svec.dot(svec)-wedges,
         'physical contraction controls R at all curl zeros')
    T = sp.symbols('T0', positive=True)
    lhs = -pair(D,P)-pair(R0,P)-T*pair(P,P)
    rhs = -T*pair(P,P)/2+(pair(D,D)+pair(R0,R0))/T
    squares = pair(D+T*P/2,D+T*P/2)+pair(R0+T*P/2,R0+T*P/2)
    zero(T*(rhs-lhs)-squares, 'both Young squares retain half the pressure tensor dissipation')
    return dict(pressure_coupling='s.Qn=D:Pi',
                retained_square='(T0/2)||Pi||2^2',
                paid_lower_cost='4 E0/(nu T0)', vorticity_zero_inverse=False)


def pressure_source_split():
    B,A,D1,A1=[mat(p) for p in ('B','A','D1','A1')]
    Q0,H0=mat('Q'),mat('H')
    Q,Hh=(Q0+Q0.T)/2,(H0+H0.T)/2
    Hp=Hh+Q;D=B-A
    adv_h,adv_u=sp.symbols('adv_h_qh adv_u_qh',real=True)
    nu=sp.symbols('nu',positive=True)
    Fq=-2*sp.trace(B**3)-2*sp.trace(B*Hp)-2*nu*sp.trace((A1+D1)**2)
    Fh=-2*nu*sp.trace(A1**2)
    kh=-2*sp.trace(A**3)-2*sp.trace(A*Hh)-adv_h
    explicit=-2*sp.trace(B**3-A**3)-2*sp.trace(A*Q)-2*sp.trace(D*Hh)
    explicit-=2*sp.trace(D*Q)+4*nu*sp.trace(A1*D1)+2*nu*sp.trace(D1**2)
    explicit-=adv_u-adv_h
    zero(Fq-Fh-adv_u-kh-explicit,'every nonlinear and viscous pressure defect is retained')
    advA=mat('advA')
    grad_nonlinear=-A*A-Hh-advA
    zero(2*sp.trace(A*grad_nonlinear)+2*sp.trace(A**3)+2*sp.trace(A*Hh)
         +2*sp.trace(A*advA),'the original heat source is the actual projected NS tangent')
    return dict(pressure_source='Lq=-2tr(B^3)-2 sym(B):Hess(p)-2nu sum tr((partial B)^2)',
                derivative_square_is_signed=True,
                original_forcing='k_h=2tr[A grad N_NS(h)]',
                residual='all cubic, mixed pressure, gradient and actual transport defects',
                independent_force_substituted=False)


def original_bank():
    e,z,u,m,l,nu,H,T = sp.symbols('E0 Z0 U0 M0 L0 nu H T0', positive=True)
    int_Zh, int_gradA = e/(2*nu), z/(2*nu)
    forcing = H*(8*m*m*int_Zh+2*l*l*e*H)
    forcing += H*T*T*(32*m**4*int_Zh+8*u*u*m*m*int_gradA)/2
    known = 4*e/(nu*T)+4*H*m*m*e/nu+2*H*H*l*l*e
    known += 8*H*T*T*m**4*e/nu+2*H*T*T*u*u*m*m*z/nu
    zero(forcing+4*e/(nu*T)-known, 'complete original reference forcing budget')
    time = sp.symbols('time', real=True)
    E, Eh, F, Bh = [sp.Function(a)(time) for a in ('E','Eh','F','Bh')]
    lam = 3*m+2/H
    beta = sp.exp(-lam*time)
    bank = 2*(E+Eh)/(nu*T)+Bh
    zero(sp.diff(beta*(F+bank),time)-beta*(sp.diff(F,time)+sp.diff(bank,time)-lam*(F+bank)),
         'discount and remaining energy carry through without resetting')
    scale = sp.symbols('lambda', positive=True)
    for label, volume in [('R3',scale**-3),('fixed_torus',sp.Integer(1))]:
        substitutions={e:scale**2*volume*e,z:scale**4*volume*z,u:scale*u,
                       m:scale**2*m,l:scale**3*l,H:H/scale**2,T:T/scale**2}
        zero(known.subs(substitutions, simultaneous=True)-scale**4*volume*known,
             label+' original bank has the complete NS scaling')
    return dict(known_bound=str(known), discount='lambda=3M0+2/H',
                bank='exp(-lambda t)[F+2(E+E_h)/(nu T0)+int_t^H c_h]',
                prefix_quantifier='beta(S)F(S)+(1-theta)int_0^S beta Diss<=B_known+B_active',
                independent_suprema_added_with_same_constant=False,
                new_critical_power_gain=0, remaining_payment='OPEN: int beta rho')


def harmonic(k, kind='sin'):
    neg=tuple(-v for v in k)
    if kind=='cos': return {k:f.QQ_I(1)/2,neg:f.QQ_I(1)/2}
    return {k:-f.II/2,neg:f.II/2}


def trace_pair(A,B):
    return f.add(*(f.mul(A[i][j],B[j][i]) for i in range(3) for j in range(3)))


def actual_cyclic_birth():
    u=[harmonic((0,1,0)),harmonic((0,0,1)),harmonic((1,0,0))]
    B,w=f.jac(u),f.curl(u)
    f.equal(f.trace(B),{},'actual initial incompressibility')
    p0=f.tensor_pressure(f.tensor(u,u))
    f.equal(p0,{},'initial canonical cyclic pressure')
    q1_expected=f.scale(-6,f.mul(f.mul(harmonic((1,0,0),'cos'),harmonic((0,1,0),'cos')),
                                  harmonic((0,0,1),'cos')))
    mode_counts=[]
    commutator=f.hess(f.green(f.adv(u,q1_expected)))
    pressure_parent=f.hess(f.green(q1_expected))
    commutator=[[f.add(f.adv(u,pressure_parent[i][j]),f.scale(-1,commutator[i][j]))
                 for j in range(3)] for i in range(3)]
    for visc in [1,sp.Rational(3,2)]:
        jets,pressures=velocity_time_jets(u,visc,2)
        ht=[f.scale(f.QQ_I(visc),f.lap(v)) for v in u]
        N=[f.add(jets[1][i],f.scale(-1,ht[i])) for i in range(3)]
        for actual,component in zip(N,u):
            f.equal(actual,f.scale(-1,f.adv(u,component)),
                    'the complete generated velocity is independent of viscosity at birth')
        q1=f.scale(2,trace_pair(B,f.jac(N)))
        f.equal(q1,q1_expected,'actual relative pressure source independent of viscosity at birth')
        cross=lambda v: [[f.add(f.mul(v[i],u[j]),f.mul(u[i],v[j])) for j in range(3)] for i in range(3)]
        p1=f.add(f.tensor_pressure(cross(jets[1])),f.scale(-1,f.tensor_pressure(cross(ht))))
        f.equal(p1,f.green(q1),'complete canonical pressure derivative agrees with Poisson source')
        f.equal(p1,pressures[1],'independent full NS second jet has the same pressure derivative')
        H1=f.hess(p1)
        for i in range(3):
            for j in range(3):
                zero(sp.Rational(str(f.evaluate(H1[i][j])))-(2 if i==j else 0),
                     'actual relative pressure Hessian jet at the origin')
        B0=sp.Matrix([[sp.Rational(str(f.evaluate(v))) for v in row] for row in B])
        Ngrad=sp.Matrix([[sp.Rational(str(f.evaluate(v))) for v in row] for row in f.jac(N)])
        zero(Ngrad+B0*B0,'complete gradient-defect derivative')
        D1=f.jac(N)
        Fdelta1=f.add(f.scale(-6,trace_pair(f.matmul(B,B),D1)),
                     f.scale(-2,trace_pair(B,H1)),
                     f.scale(-4*f.QQ_I(visc),f.add(*(
                         trace_pair([[f.diff(v,j) for v in row] for row in B],
                                    [[f.diff(v,j) for v in row] for row in D1])
                         for j in range(3)))))
        Kdelta1=f.hess(f.green(Fdelta1))
        tensor2=[[f.add(f.mul(jets[2][i],u[j]),
                        f.scale(2,f.mul(jets[1][i],jets[1][j])),f.mul(u[i],jets[2][j]))
                  for j in range(3)] for i in range(3)]
        p2=f.tensor_pressure(tensor2);H2=f.hess(p2)
        for i in range(3):
            for j in range(3):
                independent=f.add(H2[i][j],f.adv(u,H1[i][j]),
                                  f.scale(-f.QQ_I(visc),f.lap(H1[i][j])),
                                  f.scale(3*f.QQ_I(visc),H1[i][j]))
                f.equal(f.add(Kdelta1[i][j],commutator[i][j]),independent,
                        'complete pressure source agrees with the independent actual NS second jet')
                val=f.evaluate(f.add(Kdelta1[i][j],commutator[i][j]))
                zero(sp.Rational(str(val))-(0 if i==j else -sp.Rational(4,3)),
                     'complete active pressure source at the first cyclic return')
        for v in f.jac(w):
            for entry in v: zero(sp.Rational(str(f.evaluate(entry))),
                                 'all initial direction gradients vanish at this center')
        mode_counts.append(dict(nu=str(visc),nonlinear=[len(v) for v in N],
                               pressure_derivative=len(p1),second_pressure_derivative=len(p2)))
    A,delta,T=sp.symbols('A delta T0',positive=True)
    n=-A*sp.ones(3,1)/sp.sqrt(3*A*A+delta);Nt=n*n.T
    st=-A*A*B0*B0*n
    Wt=st*n.T+T*(2*A**3*sp.eye(3))*Nt
    zero(st+A*A*n,'actual cyclic same-direction strain birth for every amplitude')
    zero(Wt-A*A*(2*T*A-1)*Nt,'joint tensor birth retains the same direction')
    density=st.dot(st)+pair(Wt,Wt)
    expected=3*A**6/(3*A*A+delta)+9*A**8*(2*T*A-1)**2/(3*A*A+delta)**2
    zero(density-expected,'positive local second stock density')
    k=n.dot(n);a=A*k
    Ln=A*(1-k)*n
    f1=-a*st
    active_pressure1=sp.Matrix(3,3,lambda i,j:0 if i==j else -sp.Rational(4,3)*A**4)
    Qrest1=active_pressure1*Nt+(2*A**3)*2*A*(1-k)*Nt
    rho2=st.dot(f1)+pair(Wt,f1*n.T+st*Ln.T+T*Qrest1)
    z=sp.symbols('z',positive=True)
    rho_shape=-2*k*(2*z-1)**2-sp.Rational(2,3)*z*(5-4*z)
    zero(rho2-A**5*k*k*rho_shape.subs(z,T*A),
         'complete first active return is depleting at the cyclic center')
    norm2=f.add(*(f.mul(v,v) for row in commutator for v in row)).get(f.ORIGIN,f.ZERO)
    require(norm2.y==0 and norm2.x>0,'the pressure transport commutator is not silently zero')
    zero(sp.Rational(str(norm2.x))-sp.Rational(15,4),'exact commutator squared norm')
    return dict(full_mode_counts=mode_counts,relative_second_density=str(expected),
                pressure_commutator_squared=str(norm2.x),
                signed_rho_density='-A^5 k^2[2k(2z-1)^2+(2/3)z(5-4z)]t^2+o(t^2)',
                parameters='k=3A^2/(3A^2+delta),z=T0 A<1/sqrt(3)',
                sign='strictly negative at the center, hence on a spatial neighborhood initially',
                whole_domain_rho_sign_proved=False,
                actual_history_transfer='analytic local smooth NS and time Taylor expansion',
                zero_initial_stock_is_free_payment=False)


def harmless_calibrations():
    psi=f.add(harmonic((0,1,0),'cos'),f.mul(harmonic((1,0,0)),harmonic((0,2,0),'cos')))
    planar=[f.diff(psi,1),f.scale(-1,f.diff(psi,0)),{}]
    jets,pressures=velocity_time_jets(planar,1,1)
    require(pressures[0] and any(jets[1]),'planar test has a genuine canonical pressure')
    for v in jets:
        require(not v[2] and all(k[2]==0 for field in v for k in field),'actual planar geometry')
        for row in f.jac(v): f.equal(row[2],{},'planar gradient annihilates its current direction')
    for p in pressures:
        for row in f.hess(p):f.equal(row[2],{},'planar pressure also annihilates that direction')
    abc=[f.add(harmonic((0,0,1)),harmonic((0,1,0),'cos')),
         f.add(harmonic((1,0,0)),harmonic((0,0,1),'cos')),
         f.add(harmonic((0,1,0)),harmonic((1,0,0),'cos'))]
    for a,b in zip(f.curl(abc),abc):f.equal(a,b,'ABC actual curl eigenfield')
    ja,pa=velocity_time_jets(abc,1,1)
    for actual,heat in zip(ja[1],[f.lap(v) for v in abc]):f.equal(actual,heat,'actual ABC is its full heat evolution')
    require(pa[0], 'ABC calibration retains a nonconstant canonical pressure')
    return dict(planar_stock='zero for the entire preserved planar class',
                actual_heat_stock='zero for every actual u=h, including all Beltrami amplitudes',
                future_planarity_or_heat_assumed_for_general_data=False)


def main():
    print(json.dumps(dict(direction=directional_defect(),tensor_products=tensor_product_rules(),
        coercivity=pressure_coercivity(),pressure_source=pressure_source_split(),
        original_bank=original_bank(),
        actual_birth=actual_cyclic_birth(),calibrations=harmless_calibrations(),
        new_Lean_proof=False,arbitrary_data_payment='OPEN'),indent=2,sort_keys=True))


if __name__=='__main__':main()
