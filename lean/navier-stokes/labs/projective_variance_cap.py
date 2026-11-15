"""Exact checks for a projective variance cap and its physical sector test.

PDE, convexity-class and Brownian expectation arguments are analytic.
Finite fixtures do not prove an arbitrary-data continuation payment.
"""
import json
import sympy as s
import projective_deformation as pd

f=pd.f


def density_and_diffusion():
    x,y,c,nu=s.symbols('f g c nu',positive=True)
    a,b,alpha=s.symbols('df dg alpha',real=True)
    candidate=(1-c)*x**s.Rational(3,2)+c*y/s.sqrt(x)
    H=s.hessian(candidate,(x,y))
    f.zero(2*x*s.diff(candidate,x)+4*y*s.diff(candidate,y)-3*candidate,
           'the candidate cancels the complete angular compression')
    f.zero(s.det(H)+c*c/(4*x**3),
           'every positive constant variance coefficient gives an indefinite Hessian')
    h,U,V,W=s.symbols('h U V W',real=True)
    psi=x**s.Rational(3,2)+c*h/s.sqrt(x)
    Lf=2*alpha*x
    Lh=4*alpha*h+2*nu*U
    defect=(s.diff(psi,x)*Lf+s.diff(psi,h)*Lh-3*alpha*psi
            -nu*(s.diff(psi,x,2)*U+2*s.diff(psi,x,h)*W+s.diff(psi,h,2)*V))
    expected=nu*(2*c-s.Rational(3,4))*U/s.sqrt(x)-3*c*nu*h*U/(4*x**s.Rational(5,2))+c*nu*W/x**s.Rational(3,2)
    f.zero(defect-expected,'all mixed diffusion and variance production remain in the cap')
    f.zero(expected.subs(c,s.Rational(3,8))
           -s.Rational(3,8)*nu*(W/x**s.Rational(3,2)-3*h*U/(4*x**s.Rational(5,2))),
           'sharp Fisher matching leaves a mixed term without a sign')
    q=y/x**2
    phi=(15*x**s.Rational(3,2)+y*y/x**s.Rational(5,2))/16
    HH=s.hessian(phi,(x,y))
    square=(b-5*y*a/(2*x))**2/(8*x**s.Rational(5,2))
    square+=15*(3-q*q)*a*a/(64*s.sqrt(x))
    f.zero((s.Matrix([a,b]).T*HH*s.Matrix([a,b]))[0]-square,
           'the repaired density has the stated exact sector square')
    f.zero(s.det(HH)-15*(3-q*q)/(512*x**3),'sector determinant is exact')
    f.zero(15*(3-s.Rational(3,2)**2)/64-s.Rational(45,256),
           'the sector carries a strictly positive inverse-Fisher payment')
    f.zero(candidate.subs(y,x*x)-x**s.Rational(3,2),
           'a deterministic deformation has no variance correction in the cap')
    f.zero(phi.subs(y,x*x)-x**s.Rational(3,2),
           'the sector repair has the same missing algebraic forward coercivity')
    return {
      'candidate':'Psi_c=f^(3/2)+c h/sqrt(f)=(1-c)f^(3/2)+c g/sqrt(f)',
      'Hessian_determinant':'-c^2/(4f^3)',
      'complete_mean_rate':'nu(2c-3/4)I-(3cnu/4)J+cnu K',
      'definitions':'I=int_e f^(-1/2)|grad f|^2,J=int_e h f^(-5/2)|grad f|^2,K=int_e f^(-3/2)grad f.grad h',
      'sharp_coefficient':'c=3/8 cancels I but leaves K-3J/4',
      'local_repair':'Phi=(15f^(3/2)+g^2/f^(5/2))/16; diffusion favorable for 1<=q=g/f^2<=sqrt3',
      'restricted_payment':'q<=3/2 implies L_u int_e Phi<=-(45nu/256)I; same inherited fields at seams',
      'coercivity_limit':'g=f^2 gives both caps int_e f^(3/2)=1, while determinant-one diag(L,L^-1,1) has int_e g>=L/2; this is a kinematic test, not a finite-energy NS history',
      'scope':'sector condition and forward coercivity are separate, unproved implications',
    }


def convex_class_and_ratio():
    x,y,t=s.symbols('f g t',positive=True)
    phi=s.Function('phi')
    F=x**s.Rational(3,2)*phi(y/x**2)
    f.zero(2*x*s.diff(F,x)+4*y*s.diff(F,y)-3*F,
           'weighted homogeneity is exactly the angular reaction balance')
    f.zero(F.subs({x:t*x,y:t*t*y},simultaneous=True)-t**s.Rational(3,2)*F,
           'the common anisotropic ray stays in the physical moment cone')
    need_term=s.symbols('Fg',real=True)
    tangent=s.symbols('F0',real=True)+(t-1)*s.symbols('fFf',real=True)+(t*t-1)*y*need_term
    f.zero(s.limit(tangent/t**2,t,s.oo)-y*need_term,
           'convex support along a weighted ray forces F_g<=0')
    u,v,w,nu,alpha=s.symbols('u v w nu alpha',real=True)
    ratio=y/x**2
    Lratio=s.diff(ratio,x)*2*alpha*x+s.diff(ratio,y)*4*alpha*y
    Lratio-=nu*(s.diff(ratio,x,2)*u+2*s.diff(ratio,x,y)*w+s.diff(ratio,y,2)*v)
    Q=s.symbols('q',positive=True)
    score_dot=s.symbols('gradf_dot_gradq',real=True)
    after=Lratio.subs({y:Q*x*x,w:x*x*score_dot+2*x*Q*u})
    f.zero(after-(4*nu*score_dot/x+2*nu*Q*u/x**2),
           'the variance ratio retains a tilted drift and a positive score potential')
    return {
      'class':'finite C1 jointly convex F on f>0,g>=f^2 with 2fF_f+4gF_g=3F',
      'class_obstruction':'F_g<=0: divide its convex tangent inequality along (tf,t^2g) by t^2 and let t->infinity',
      'consequence':'no such convex reaction-balanced density can increasingly charge g or h at fixed f',
      'ratio_equation':'(Dkin-4nu grad log f.grad_x)q=2nu q|grad log f|^2,q(0)=1',
      'remaining_bill':'paid inverse Fisher has angular weight f^(3/2), not this tilted score occupation',
      'scope':'a convex density-class obstruction, not a statement excluding all nonconvex NS-specific reserves',
    }


def actual_sharp_cap_jet():
    A,nu=s.symbols('A nu',positive=True)
    unit=f.vadd(f.harmonic((0,1,0),(-1,0,0),True),
                f.harmonic((0,0,1),(0,-1,0)),
                f.harmonic((1,0,0),(0,0,-1)),
                f.harmonic((1,1,0),(0,0,1)))
    u=f.vscale(A,unit)
    f.physical(u)
    N,p=f.source(u)
    sinz=f.harmonic((0,0,1),(1,0,0),True)[0]
    sinxy=f.harmonic((1,1,0),(1,-1,0),True)[0]
    expected_pressure=f.scale(-2*A*A/3,f.times(sinz,sinxy))
    f.need(not f.add(p,f.scale(-1,expected_pressure)),
           'the full canonical physical pressure is retained')
    lap=[{k:-sum(v*v for v in k)*a for k,a in component.items()} for component in u]
    ut=f.vadd(f.vscale(nu,lap),N)
    omega=f.curl(u)
    omega_rate=f.vadd(f.vscale(nu,[{k:-sum(v*v for v in k)*a for k,a in component.items()}
                                  for component in omega]),f.Lie(u,omega))
    f.exact(f.curl(ut),omega_rate,'the complete actual vorticity tangent retains generated parents')
    e=list(s.symbols('e0:3',real=True))
    alpha={}
    for i in range(3):
        for j in range(3):
            alpha=f.add(alpha,f.scale(e[i]*e[j],f.dx(u[i],j)))
    grad2=f.add(*(f.times(f.dx(alpha,j),f.dx(alpha,j)) for j in range(3)))
    cubic=f.add(*(f.times(f.dx(alpha,j),f.dx(grad2,j)) for j in range(3)))
    I2=pd.sphere_mean(grad2.get((0,0,0),0),e)
    I3=pd.sphere_mean(cubic.get((0,0,0),0),e)
    f.zero(I2-7*A*A/30,'the physical angular inverse-Fisher coefficient is exact')
    f.zero(I3-A**3/105,'the actual triad produces the positive mixed diffusion sign')
    rate4=s.Rational(3,8)*nu*(16*nu/3)*I3
    f.zero(rate4-2*nu*nu*A**3/105,'the first uncanceled cap rate is fourth order')
    energy=sum(f.times(a,a).get((0,0,0),0) for a in u)
    energy_rate=2*sum(f.times(a,b).get((0,0,0),0) for a,b in zip(u,ut))
    f.zero(energy-2*A*A,'the original data have finite actual kinetic energy')
    f.zero(energy_rate+5*nu*A*A,'physical energy is decreasing while the cap increases')
    return {
      'actual_datum':'u0=-A(sin y,cos z,cos x-cos(x+y)), all finite A,nu>0',
      'canonical_pressure':'-(2A^2/3)sin z sin(x+y)',
      'full_generated_velocity_modes':len(set().union(*N)),
      'pressure_modes':len(p),
      'energy':'2A^2',
      'energy_rate':'-5nu A^2',
      'I2':str(I2),'I3':str(I3),
      'same_noise_startup':'f=1+2alpha0 t+O(t^2), h=(8nu/3)|grad alpha0|^2 t^3+O(t^4)',
      'sharp_cap':'mean_(x,e) Psi_(3/8)=1+(2nu^2 A^3/525)t^5+O(t^6)',
      'scope':'actual local unforced NS transfer is analytic; no full-datum allowance or all c<3/8 refutation',
    }


def actual_shear_sector_exit():
    sigma=s.Integer(8)
    nu,T=s.symbols('nu T',positive=True)
    x,y,z,t=s.symbols('x y z t',real=True)
    amp=s.symbols('A',positive=True)
    coords=(x,y,z)
    u=amp*s.exp(-nu*t)*s.Matrix([s.sin(y)+s.sin(z),0,0])
    lap=u.applyfunc(lambda a:sum(s.diff(a,c,2) for c in coords))
    for value in u.diff(t)+u.jacobian(coords)*u-nu*lap:
        f.zero(value,'the strengthened sector test is an actual global unforced NS flow')
    omega=amp*s.exp(-nu*t)*s.Matrix([0,s.cos(z),-s.cos(y)])
    for value in u.jacobian(coords)*omega:
        f.zero(value,'physical vortex stretching vanishes throughout this history')
    K,L=s.symbols('K L',real=True)
    J=s.eye(3)+s.Matrix([[0,K,L],[0,0,0],[0,0,0]])
    inv_vector=J.inv()*s.Matrix([0,1,0])
    f.zero(inv_vector.dot(inv_vector)-1-K*K,
           'the inverse-label observation retains both shear channels and the actual nonzero vorticity direction')
    seed=s.Matrix(s.symbols('w0:3',real=True))
    output_direction=s.Matrix([0,1,0])
    f.zero(output_direction.dot(J*seed)-(J.T*output_direction).dot(seed),
           'the genuine projected Cauchy witness retains its dual row and same seed')
    for value in J.T*output_direction-output_direction:
        f.zero(value,'the dual row has no amplification in the sector-exit example')
    amplitude=sigma*s.sqrt(3/(2*nu))/T**s.Rational(3,2)
    f.zero(amplitude*T*s.sqrt(2*nu*T)-sigma*s.sqrt(3),
           'the actual original amplitude gives the prescribed Gaussian comparison')
    r=s.symbols('r',nonnegative=True)
    integral1=s.integrate(r*s.sqrt(1-r),(r,0,1))
    integral3=s.integrate((1-r)**s.Rational(3,2),(r,0,1))
    coefficient=s.simplify(sigma*s.sqrt(6/s.pi)*(integral1+s.Rational(2,3)*integral3))
    f.zero(coefficient-8*sigma*s.sqrt(6/s.pi)/15,
           'every drift and sine remainder is included in the Brownian L1 error')
    f.need((64*s.sqrt(2)/15)**2<49,'pi>3 makes the error coefficient less than seven')
    x=s.symbols('x',nonnegative=True)
    for poly in ((1+x)**4-4*x,(1+x)**6-4*x):
        f.need(all(c>=0 for c in s.Poly(s.expand(poly),x).all_coeffs()),
               'global Lipschitz constants1 and2 for the two bounded moment observations')
    F,G=s.symbols('F G',positive=True)
    k=s.symbols('k',real=True)
    obs=1/(1+sigma**2*k*k)
    stein=s.diff(k*obs,k)-k*k*obs
    f.zero(stein-(2*obs**2-obs-(1-obs)/sigma**2),
           'Gaussian integration by parts gives the exact moment relation')
    relation=(63*F+1)/128
    f.zero(relation-2*F*F-(F*(63-256*F)+1)/128,
           'Gaussian gap exceeds1/128 whenever F<=1/5')
    f.need(s.sqrt(2)/8<s.Rational(1,5),'pi<4 gives Gaussian F<1/5')
    delta=s.Rational(1,1024)
    final_margin=s.Rational(1,128)-s.Rational(14,5)*delta-2*delta**2
    f.need(final_margin>s.Rational(1,256),'actual bounded moment comparison crosses q=2 with a strict margin')
    f.zero(7*s.Rational(1,7168)-delta,'the prescribed original physical time meets the error budget')
    return {
      'actual_unforced_shear':'u=A exp(-nu t)(sin y+sin z)e1,p=0; inverse-label J=I+K e1 tensor e2+L e1 tensor e3',
      'endpoint':'y=pi/2,z=0,e=e2: actual omega=A exp(-nu T)e2 is nonzero; |J^-1e2|^2=1+K^2',
      'exact_inverse_label_history':'K=A int_0^T exp(-nu s)cos(pi/2+sqrt(2nu)(W_s-W_T))ds',
      'original_choice':'sigma=8,0<T<=1/(7168nu),A=sigma sqrt(3/(2nu))T^(-3/2); take T<H if needed',
      'Gaussian_comparison':'K_G=-sigma sqrt3 int_0^1 B_s ds, variance sigma^2',
      'L1_error_bound':str(coefficient)+' nu T <7nu T<=1/1024',
      'moments':'f=E(1+K^2)^(-1),g=E(1+K^2)^(-2); F=Gaussian counterpart,G=(63F+1)/128,F<1/5',
      'actual_margin_g_minus_2f2':str(final_margin),
      'exit':'q(T)>2>sqrt3; q(0)=1, so the locally convex sector is not invariant',
      'seeded_observation_repair':'e2.J omega0(A)=e2.omega0(A), since J^T e2=e2; bounded by A before expectation, despite the inverse-column variance exit',
      'physical_scope':'the fluid is globally regular, vortex stretching is zero, and vorticity decays below original sqrt2 A. Sector fails even at the current nonzero vorticity direction; this is not joint seeded reconstruction or above-original dangerous renewal',
    }


if __name__=='__main__':
    print(json.dumps({'density_and_diffusion':density_and_diffusion(),
                      'convex_class_and_ratio':convex_class_and_ratio(),
                      'actual_sharp_cap_jet':actual_sharp_cap_jet(),
                      'actual_shear_sector_exit':actual_shear_sector_exit(),
                      'scope':'analytic source and probability arguments, finite symbolic checks; arbitrary-data R3/T3 regularity and forward payment remain OPEN'},
                     indent=2,sort_keys=True))
