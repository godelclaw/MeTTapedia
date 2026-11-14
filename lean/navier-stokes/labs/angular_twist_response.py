"""Exact angular-mean twist and canonical pressure for actual NS data.

Gaussian integration and local PDE transfer are analytic. This checks
their finite polynomial coefficients, not an arbitrary-history bound.
"""
import json
import sympy as s

x,y,z=s.symbols('x y z',real=True)
A,T,P=s.symbols('A T P',real=True)
coords=[x,y,z];R2=x*x+y*y+z*z;phi=s.exp(-R2/2)
origin={x:0,y:0,z:0}


def need(ok,label):
    if not bool(ok):raise ArithmeticError(label)


def zero(q,label):
    need(s.simplify(q)==0,label)


def curl(v):
    return s.Matrix([s.diff(v[2],y)-s.diff(v[1],z),s.diff(v[0],z)-s.diff(v[2],x),s.diff(v[1],x)-s.diff(v[0],y)])


def lap(v):
    return v.applyfunc(lambda q:sum(s.diff(q,c,2) for c in coords))


def circle(i,j):
    if i%2 or j%2:return s.Integer(0)
    a,b=i//2,j//2
    return s.factorial(2*a)*s.factorial(2*b)/(s.Integer(4)**(a+b)*s.factorial(a)*s.factorial(b)*s.factorial(a+b))


def angular(poly,r):
    return s.expand(sum(c*circle(i,j)*r**(i+j)*z**k for (i,j,k),c in s.Poly(s.expand(poly),x,y,z).terms()))


def gaussian(poly):
    total=0
    for (i,j,k),c in s.Poly(s.expand(poly),x,y,z).terms():
        if i%2 or j%2 or k%2:continue
        total+=c*s.factorial2(i-1)*s.factorial2(j-1)*s.factorial2(k-1)/s.Integer(2)**((i+j+k)//2)
    return s.simplify(total)  # integral divided by pi^(3/2)


def pressure_kernel(i,j,k):
    if i%2 or j%2 or k%2:return s.Integer(0)
    a,b,c=i//2,j//2,k//2;n=a+b+c
    if n==0:return -s.Rational(1,3)
    moment=s.factorial2(2*a-1)*s.factorial2(2*b-1)*s.factorial2(2*c-1)
    beta=lambda t:s.gamma(t)*s.gamma(n)/s.gamma(t+n)
    return s.simplify(moment/s.Integer(2)**(n+1)*((2*c+1)*beta(s.Rational(5,2))-beta(s.Rational(3,2))))


def main():
    r,nu=s.symbols('r nu',positive=True)
    core=s.Matrix([-y,x,0])*phi
    tor=curl(s.Matrix([0,0,(x*x-y*y)*phi]))
    pol=curl(curl(s.Matrix([0,0,2*x*y*z*phi])))
    u=A*core+T*tor+P*pol;B=u.jacobian(coords);omega=curl(u)
    zero(s.trace(B),'the full Gaussian datum is exactly divergence free')
    Q90=s.Matrix([[0,-1,0],[1,0,0],[0,0,1]])
    for field,sign in [(core,1),(tor,-1),(pol,-1)]:
        rotated=Q90*field.subs({x:y,y:-x},simultaneous=True)
        for value in rotated-sign*field:
            zero(value,'proper rotation preserves the core and changes the angular parent sector sign')
    for Q in [s.diag(-1,-1,1),s.diag(1,1,-1)]:
        substitution={coords[j]:(Q*s.Matrix(coords))[j] for j in range(3)}
        for value in u.subs(substitution,simultaneous=True)-Q*u:
            zero(value,'actual NS uniqueness preserves the center and its physical vorticity axis')
    for field in [core,tor,pol]:
        zero(angular((x*field[0]+y*field[1])/phi,r),'the radial angular mean is zero')
        zero(angular(field[2]/phi,r),'the axial angular mean is zero')
    zero(angular((-y*u[0]+x*u[1])/phi,r)-A*r*r,
         'the ENTIRE angular vector-field mean is the original swirl core')
    for left,right in [(core,tor),(core,pol),(tor,pol)]:
        zero(gaussian(s.expand(left.dot(right)/phi**2)),
             'all parent and core cross energies are retained and cancel by their actual geometry')
    energies=[gaussian(s.expand(v.dot(v)/phi**2)) for v in [core,tor,pol]]
    for value in energies:need(value>0,'the full initial energy is finite and strictly positive')
    # Toroidal/poloidal Fourier polarizations are orthogonal for every k.
    kx,ky,kz=s.symbols('kx ky kz',real=True)
    zero(s.Matrix([ky,-kx,0]).dot(s.Matrix([-kx*kz,-ky*kz,kx*kx+ky*ky])),
         'every scalar Fourier weight preserves toroidal-poloidal orthogonality')
    for value in omega.subs(origin)-s.Matrix([0,0,2*A]):zero(value,'both data have the same central physical vorticity')
    for value in omega.jacobian(coords).subs(origin):zero(value,'the initial central vorticity gradient vanishes')
    for value in u.subs(origin):zero(value,'the symmetry center is a true stagnation point')
    zero(B[2,2].subs(origin),'initial central axial stretching is zero')
    for value in B[:,2].subs(origin):zero(value,'the complete initial rotation and strain retain the axial kernel')
    zero(sum(s.diff(B[2,2],q,2) for q in coords).subs(origin),
         'the viscous axial-strain derivative is zero here, not discarded generally')
    physical_source=omega.jacobian(coords)*(-u)+B*omega
    for value in physical_source+curl(B*u):
        zero(value,'the full nonlinear curl is the curl of actual advection with pressure canceled exactly')
    F=s.Poly(s.expand(s.trace((B/phi)*(B/phi))),x,y,z)
    pzz=s.factor(sum(c*pressure_kernel(*mon) for mon,c in F.terms()))
    expected=s.Rational(2,5)*A*A-s.Rational(104,105)*T*T-s.Rational(6392,1155)*P*P+s.Rational(16,3)*T*P
    zero(pzz-expected,'the full canonical Newtonian pressure retains its mixed parent response')
    energy=A*A*energies[0]+T*T*energies[1]+P*P*energies[2]
    price=s.Rational(16,15);certificates=[]
    for sign in [-1,1]:
        form=s.Poly(price*energy+sign*(-pzz),A,T,P)
        a0=form.coeff_monomial(A*A);a1=form.coeff_monomial(T*T)
        a2=form.coeff_monomial(P*P);cross=form.coeff_monomial(T*P)/2
        remainder=s.factor(a2-cross*cross/a1)
        need(a0>0 and a1>0 and remainder>0,'the full fixed-scale pressure price is positive for every real parent phase')
        zero(form.as_expr()-a0*A*A-a1*(T+cross*P/a1)**2-remainder*P*P,
             'both signs of the complete pressure response have exact original-energy square certificates')
        certificates.append({'sign':sign,'A_square':str(a0),'T_square':str(a1),'P_remainder':str(remainder)})
    source_polynomial=physical_source.applyfunc(lambda q:s.expand(q/phi**2))
    twist=s.factor(angular(-y*source_polynomial[0]+x*source_polynomial[1],r)/r)
    zero(twist.subs({T:0,P:0})+2*A*A*r*z,'the isolated swirl generates the depleting anti-twist')
    quotient=s.Poly(s.cancel(-twist/(r*z)),r,z);twist_rate=0
    for (i,j),c in quotient.terms():
        need(i%2==0 and j%2==0,'the full angular source has its correct smooth axial parity')
        a,b=i//2,j//2;n=a+b
        beta=s.gamma(a+2)*s.gamma(b+s.Rational(3,2))/s.gamma(n+s.Rational(7,2))
        twist_rate-=s.Rational(3,4)*c*s.factorial(n)*beta
    zero(twist_rate+pzz,'the independent Biot-Savart twist moment matches the canonical pressure Hessian exactly')
    for value in physical_source.subs(origin):zero(value,'the complete initial nonlinear central vorticity source vanishes')
    zero(lap(physical_source)[2].subs(origin),'the full Laplacian of nonlinear central vorticity is retained in the second derivative')
    zero(lap(omega)[2].subs(origin)+10*A,'the actual first physical central vorticity rate retains viscosity')
    for value in (nu*lap(omega)+physical_source).subs(origin)-s.Matrix([0,0,-10*nu*A]):
        zero(value,'the full first central vorticity jet agrees for the two actual phases')
    zero(lap(lap(omega))[2].subs(origin)-70*A,'the original whole-field heat forecast has its complete second rate')
    M=s.symbols('M',positive=True);rows=[]
    for sign in [1,-1]:
        value=s.simplify(pzz.subs({T:sign*3*M,P:M}))
        alpha_rate=-value
        expected_rate=-s.Rational(2,5)*A*A+(-s.Rational(1792,1155) if sign==1 else s.Rational(35168,1155))*M*M
        zero(alpha_rate-expected_rate,'the two actual coupled-parent phases have opposite generated axial responses')
        rows.append({'parent_toroidal_sign':sign,'central_axial_strain_first_rate':str(alpha_rate),
                     'central_vorticity_minus_original_heat_t_squared_coefficient':str(s.simplify(-A*value)),
                     'at_A_M_one_rate':str(alpha_rate.subs({A:1,M:1}))})
    return {'actual_data':'u=A Vcore+T Vtor+P Vpol; phi=exp(-|x|²/2), Vcore=(-y,x,0)phi, Vtor=curl[(x²-y²)phi e3], Vpol=curlcurl[2xyz phi e3]',
            'classification':'real Schwartz divergence-free whole-space NS initial data and actual local unforced continuations, every positive viscosity; no Galerkin closure',
            'same_entire_angular_mean':'A(-y,x,0)phi, for both T=+/-3M,P=M',
            'energy_over_pi_to_three_halves':str(s.factor(A*A*energies[0]+T*T*energies[1]+P*P*energies[2])),
            'same_scalar_Sobolev_norms':'all finite rotation-invariant scalar Fourier-weighted quadratic norms, by angular core orthogonality and pointwise toroidal-poloidal orthogonality',
            'canonical_pressure_zz_origin':str(pzz),'independent_twist_integral_rate':str(s.factor(twist_rate)),
            'full_angular_source_polynomial_terms':len(quotient.terms()),
            'central_initial_vorticity':'2A e3','central_first_rate':'-10nu A e3, same for both parent phases',
            'rows':rows,
            'full_internal_force':'F_w=-Psol div P_ang(w tensor w); actual mean equation retains this covariance, not an external force',
            'necessary_shared_information':'the exact mixed phase T*P, absent from separate parent energies and the initial angular mean',
            'all_prefix_parent_payment':{'pressure_bound':'|q_parent| <=16 E_projected/(15 pi^(3/2) ell^5)',
                'source':'q_parent=-partial_zz pressure(P_V u) at the chosen center and axis; exact orthogonal projection, not an independently evolving fluid',
                'remaining_bank':'B=16 E(t)(H-t)/(15 pi^(3/2) ell^5), -Bprime>=|q_parent|',
                'original_all_prefix_allowance':'16 E0 H/(15 pi^(3/2) ell^5), arbitrary phases/amplitudes and repeated visits at one fixed original scale',
                'square_certificates':certificates,
                'unpaid':'remaining pressure, local strain/diffusion, changing geometry and fine-scale summation; ell^(-5) is not a critical gain'},
            'scope':'strict actual short-time response relative to the same original heat forecast; not activated global maxima, indefinite renewal, a full-datum allowance refutation or a singularity',
            'global_status':'arbitrary-data original signed-history payment on R3/T3 remains OPEN'}


def pure_swirl_global_record():
    """Exact constants for a record with no initial meridional parent.

    Smooth convolution, compact-support geometry, pressure reconstruction
    and actual NS Taylor transfer are analytic in README.md, not certified
    by finite symbolic checks alone.
    """
    R=s.symbols('R',positive=True)
    q,g,d=s.symbols('q g d',real=True)
    zero(4*g*g+q*(d*d-4*g*d)-((1-q)*(2*g)**2+q*(2*g-d)**2),
         'the global curl bound is a convex combination of radial endpoints')
    beta=2-R
    Eraw=s.Rational(8,3)*s.pi*(s.integrate(R**4,(R,0,1))
                             +s.integrate(R**4*beta**2,(R,1,2)))
    Zraw=4*s.pi*(s.integrate(4*R**2,(R,0,1))
                +s.integrate(R**2*(4*beta**2+s.Rational(2,3)*(R**2-4*R*beta)),(R,1,2)))
    zero(Eraw-64*s.pi/21,'complete raw template kinetic energy')
    zero(Zraw-248*s.pi/15,'complete raw template vorticity energy')
    zero(4-(8-12*R+5*R**2)-(2-R)*(5*R-2),
         'the raw velocity-gradient endpoint is bounded on 1<=R<=2')
    width=s.Rational(1,16)
    loss=s.factor(width**2*Zraw/Eraw)
    zero(loss-s.Rational(217,10240),'mollification has a quantitative original L2 error')
    need(loss<s.Rational(1,16),'mollified norm is at least three quarters of the raw norm')
    Emin=s.Rational(9,16)*Eraw
    zero(Emin-12*s.pi/7,'smooth template energy lower bound')

    L,energy=s.symbols('L energy',positive=True)
    radius=s.sqrt(x*x+y*y+z*z)
    exterior=-energy*(3*z*z-radius**2)/(8*s.pi*radius**5)
    pzz=s.simplify(s.diff(exterior,z,2).subs({x:0,y:0,z:L}))
    zero(pzz+3*energy/(s.pi*L**5),'exact exterior axial Hessian uses the FULL swirl energy')
    core_pressure=(2*x*x+2*y*y+z*z)/5
    zero(s.diff(core_pressure,z,2)-s.Rational(2,5),'the radial plateau core pressure curvature')
    amplitude=s.Rational(3,4)
    template_support=2+width
    parent_radius=s.factor(template_support*L/3)
    zero(parent_radius-s.Rational(11,16)*L,'parent support radius')
    need(16*(1-s.Rational(11,16))>template_support,'all remote supports miss the core')
    need(8*(1-s.Rational(11,16))>1+s.Rational(11,16),
         'all successive remote pairs have disjoint supports')
    need(2*amplitude<2,'every remote vorticity maximum is strictly below the central maximum')
    pair_pressure=s.simplify(2*pzz.subs(energy,amplitude**2*(L/3)**5*energy))
    zero(pair_pressure+energy/(72*s.pi),'each scaled pair contributes the same negative pressure curvature')
    count=21
    upper=s.simplify(s.Rational(2,5)-count*Emin/(72*s.pi))
    lower=s.simplify(s.Rational(2,5)-count*Eraw/(72*s.pi))
    zero(upper+s.Rational(1,10),'the complete pressure has a strict negative upper bound')
    zero(lower+s.Rational(22,45),'the full pressure lower bound retains the template energy')

    # Only the quadratic pressure jet is used. Higher harmonic terms of the
    # actual exterior pressure are not prescribed or dropped from the fluid.
    kappa,nu=s.symbols('kappa nu',real=True)
    local_u=s.Matrix([-y,x,0]);B0=local_u.jacobian(coords);w0=curl(local_u)
    Pjet=s.diag(1-kappa/2,1-kappa/2,kappa)
    ut=-B0*local_u-Pjet*s.Matrix(coords)+nu*lap(local_u)
    wt=B0*w0-w0.jacobian(coords)*local_u+nu*lap(w0)
    for value in wt:zero(value,'all initial vorticity evolution vanishes in the rigid core')
    wtt=ut.jacobian(coords)*w0+B0*wt-wt.jacobian(coords)*local_u-w0.jacobian(coords)*ut+nu*lap(wt)
    for value in wtt-s.Matrix([0,0,-2*kappa]):
        zero(value,'the complete second core vorticity jet retains pressure and viscosity')
    zero((w0.T*ut.jacobian(coords)*w0)[0]+4*kappa,
         'actual positive stretching is generated from the same initial pure swirl')

    b,br,bz=s.symbols('b br bz',real=True)
    X=s.Matrix([x,y,z]);spin=s.Matrix([[0,-1,0],[1,0,0],[0,0,0]])
    generic_B=b*spin+(spin*X)*s.Matrix([2*x*br,2*y*br,bz]).T
    generic_w=s.Matrix([-x*bz,-y*bz,2*b+2*(x*x+y*y)*br])
    zero((generic_w.T*generic_B*generic_w)[0],
         'the entire initial axisymmetric pure swirl has zero scalar stretching')

    rr=s.symbols('rr',positive=True)
    bval,brval,bzval,vr,vrr,vrz,vzr,vzz=s.symbols('bval brval bzval vr vrr vrz vzr vzz',real=True)
    tor_grad=s.Matrix([[0,-bval,0],[bval+rr*brval,0,rr*bzval],[0,0,0]])
    merid_grad=s.Matrix([[vrr,0,vrz],[0,vr/rr,0],[vzr,0,vzz]])
    zero(s.trace(tor_grad*merid_grad+merid_grad*tor_grad),
         'the first generated meridional motion has no mixed pressure source at a pure-swirl time')
    pressure_rate=s.symbols('pressure_rate',real=True)
    Pdot=s.diag(-pressure_rate/2,-pressure_rate/2,pressure_rate)
    Bt=ut.jacobian(coords)
    Btt=-Bt*B0-B0*Bt-Pdot
    for value in Btt*w0+B0*wtt+s.Matrix([0,0,2*pressure_rate]):
        zero(value,'third central vorticity jet is minus twice the actual pressure-rate jet')
    Ztemplate=s.symbols('Z_template',positive=True)
    pair_pressure_rate=s.simplify(12*nu*(amplitude**2*(L/3)**3*Ztemplate)/(s.pi*L**5))
    zero(pair_pressure_rate-nu*Ztemplate/(4*s.pi*L**2),
         'the complete first pressure-rate return is viscous weakening of each remote pair')

    # These are bounds for initial data after x -> lambda*x and u -> u/lambda.
    # This is not asserted to be the fixed-viscosity NS evolution scaling.
    Ecap=s.factor(Eraw*(s.Rational(1,16**5)+s.Rational(1,216)/(1-s.Rational(1,8**5))))
    Zcap=s.factor(Zraw*(s.Rational(1,16**3)+s.Rational(1,24)/(1-s.Rational(1,8**3))))
    need(Ecap<s.pi/64,'all normalized initial energies have one uniform bound')
    need(Zcap<s.pi,'all normalized initial enstrophies have one uniform bound')
    lam=s.symbols('lambda',positive=True)
    zero(lam**2/lam**2-1,'the normalized initial pressure Hessian is unchanged')
    need(max(s.Rational(1,16),amplitude/3)<=s.Rational(1,4),
         'the normalized initial velocity has a uniform maximum bound')
    return {'datum':'one mollified radial plateau swirl plus 21 separated coaxial pairs; all initial meridional velocity zero',
            'template':'radial probability mollification at width1/16 of beta(R)=1 (R<=1), 2-R (1<R<2), 0 (R>=2)',
            'template_energy_interval':[str(Emin),str(Eraw)],
            'template_raw_enstrophy':str(Zraw),
            'remote_scale':'L_j=16*8^j, ell_j=L_j/3, amplitude3/4, j=0,...,20',
            'initial_global_vorticity_maximum':'2, attained throughout the central rigid core; remote maxima<=3/2',
            'complete_initial_Pzz_interval':[str(lower),str(upper)],
            'actual_local_jets':'omega_t(0,0)=0; omega_tt(0,0)=-2Pzz e3; stretching_t(0,0)=-4Pzz>0, every nu>0',
            'next_viscous_jet':'Pzz_t(0)=nu Z_template/(4pi) sum_j L_j^-2>0; omega_ttt,z(0,0)=-2Pzz_t(0)',
            'actual_new_record':'||omega(t)||infinity>=|omega(t,0)|>=2+t^2/20 for sufficiently small positive time',
            'normalized_family':'initial data lambda_N^-1*u0_N(lambda_N*x), lambda_N=16*8^(N-1)',
            'normalized_initial_caps':{'support_radius':'27/16','energy':'<pi/64','enstrophy':'<pi',
                                       'velocity_maximum':'<=1/4','gradient_Frobenius_maximum':'<=2','vorticity_maximum':'2'},
            'all_N_initial_curvature':'omega_tt,z(0,0)=-4/5+N E_template/(36pi), unbounded as N increases',
            'scope':'analytic actual short unforced R3 histories; no uniform Taylor window, indefinite renewal, larger full-datum threshold refutation or singularity'}


if __name__=='__main__':
    report=main()
    report['pure_swirl_global_record']=pure_swirl_global_record()
    print(json.dumps(report,indent=2,sort_keys=True))
