"""Critical source-clock payment in the invariant 2D3C class.

The maximum principle, Hodge bounds, all-prefix payment and local NS
transfer are analytic. Exact checks retain the signed 3D feedback and
the actual canonical pressure. No arbitrary-data estimate is proved.
"""
import json
import sympy as s
import mixed_parent_action as f


def block_identity():
    A11,A12,A21,A22,c1,c2,d1,d2,e=s.symbols('A11 A12 A21 A22 c1 c2 d1 d2 e',real=True)
    zeta=A21-A12
    G=s.Matrix([[A11,A12,d1],[A21,A22,d2],[c1,c2,e]])
    eta=s.Matrix([c2-d2,d1-c1,zeta]);horizontal=eta[:2,0]
    A=G[:2,:2];d=s.Matrix([d1,d2]);c=s.Matrix([c1,c2])
    f.zero(c.dot(horizontal)-d.dot(horizontal),'curl compatibility relates vertical and horizontal feedback')
    expected=(horizontal.T*A*horizontal)[0]+2*zeta*horizontal.dot(d)+zeta*zeta*e
    f.zero(eta.dot(G*eta)-expected,'the complete self-stretching block identity')
    f.zero((eta.dot(G*eta)-(horizontal.T*A*horizontal)[0]).subs({d1:0,d2:0,e:0}),
           'large vertical-component gradients do not feed their own stretching in the invariant class')
    q,kx,ky,v1,v2=s.symbols('q kx ky v1 v2',real=True)
    k2=kx*kx+ky*ky
    curl_symbol=s.I*(kx*v2-ky*v1);div_symbol=s.I*(kx*v1+ky*v2)
    Hcurl=s.Matrix([[-kx*ky,-ky*ky],[kx*kx,kx*ky]])/k2
    Hdiv=s.Matrix([[kx*kx,kx*ky],[kx*ky,ky*ky]])/k2
    grad=s.I*s.Matrix([v1,v2])*s.Matrix([[kx,ky]])
    f.need(s.simplify(Hcurl*curl_symbol+Hdiv*div_symbol-grad)==s.zeros(2),
           'horizontal Hodge reconstructs the same full gradient at every nonzero horizontal frequency')
    h,z=s.symbols('h z',real=True)
    f.zero(h*h+z*z-2*h*z-(h-z)**2,'the vertical feedback coefficient retains its sharp elementary bound')
    return {'actual_generated_field':'b=u-exp(nu t Delta)u0, eta=curl b, one fixed coordinate splitting',
        'blocks':'b=(v,theta), A=grad_h v, d=partial_3 v, e=partial_3 theta, zeta=eta_3',
        'exact_identity':'eta.grad b eta=eta_h.A eta_h+2zeta eta_h.d+zeta^2 e',
        'Hodge':'A=Hcurl(zeta)-Hdiv(e), including the annihilated horizontal zero mode',
        'original_split':'zeta_low=clip(zeta,[-2M0,2M0]), M0=||curl(u0)_3||infinity; zeta_hi=zeta-zeta_low',
        'signed_feedback':'Rdef=integral a[eta_h.(Hcurl(zeta_hi)-Hdiv(e))eta_h+2zeta eta_h.d+zeta^2 e]',
        'scope':'exact observation decomposition, not independent component fluids; frame fixed and no pressure term discarded'}


def prices():
    t=s.symbols('t',nonnegative=True)
    f.zero(t**4+3-4*t-(t-1)**2*(t*t+2*t+3),'quarter/three-quarter Young inequality')
    f.zero(s.Rational(3,2)*2*s.Rational(3,4)-s.Rational(9,4),
           'all-amplitude invariant source-clock coefficient')
    f.zero(s.Rational(9,4)*2-s.Rational(9,2),'one original invariant history allowance')
    f.zero(s.Rational(3,2)*2-3,'general coarse geometric source price')
    f.zero(s.Rational(1,4)+s.Rational(3,4)-1,'the two enstrophy factors give a paid linear clock')
    lam=s.symbols('lam',positive=True)
    f.zero(lam**s.Rational(5,4)*lam**s.Rational(3,4)/lam**2-1,
           'the unpaid feedback envelope has critical spacetime scaling')
    f.zero(s.sqrt(lam**2)*lam/lam**2-1,'the original-strain source clock has the same scaling')
    f.zero(lam**5/lam**2-lam**3,'periodic covering gives the full critical history factor')
    f.zero(s.sqrt(lam**2)*lam**4/lam**2-lam**3,'the periodic original-strain clock has the same covering law')
    return {'C4':'one fixed finite L4 horizontal Hodge operator bound, chosen from the domain before the fluid history',
        'invariant_hypothesis':'actual periodic u=(v1(x,y,t),v2(x,y,t),theta(x,y,t)), with arbitrary finite amplitudes',
        'invariant_payment':'|Rself| <= (9/4)C4 sqrt(M1) Zb; integral|Rself| <= (9/2)C4 sqrt(M1)E0/nu',
        'resources':'M1=||grad u0||operator,infinity, M0<=2M1, Zb=||grad b||2^2, E0=||u0||2^2',
        'invariant_mechanism':'||zeta||infinity<=2M0 by the actual scalar maximum principle and the same original heat, while all vertical scalar gradients remain coupled',
        'general_coarse_payment':'|Rcoarse| <=3C4 sqrt(M1)Zb on both domains, using clipping and horizontal Hodge',
        'remaining_signed_price':'integral[Rdef-(nu/2)Deta], not an independently prescribed force or unsigned source',
        'sufficient_envelope':'|Rdef| <= (3/2)[C4||zeta_hi||4+(C4+1)||e||4+||d||4] Zb^(3/4)',
        'domain_scope':'nonzero z-independent finite-energy data are a periodic class, not admissible finite-energy R3 data; the general decomposition holds on both domains',
        'open':'the three-dimensional feedback history is unpaid; the invariant-class theorem does not pass the arbitrary-data gate'}


def coupled_periodic_test():
    lam,nu=s.symbols('lam nu',positive=True)
    u=f.vadd(f.harmonic((0,1,0),(-s.Rational(1,2),0,0),True),
             f.harmonic((1,0,0),(0,s.Rational(1,2),0),True))
    for k,v in [((1,0,1),(-s.Rational(1,2),0,s.Rational(1,2))),
                ((1,0,-1),(-s.Rational(1,2),0,-s.Rational(1,2))),
                ((0,1,1),(0,-s.Rational(1,2),s.Rational(1,2))),
                ((0,1,-1),(0,-s.Rational(1,2),-s.Rational(1,2)))]:
        u=f.vadd(u,f.vscale(lam,f.harmonic(k,v,True)))
    f.physical(u)
    N,p=f.source(u);omega=f.curl(u)
    cosine=lambda k:{k:s.Rational(1,2),tuple(-j for j in k):s.Rational(1,2)}
    xy=f.times(cosine((1,0,0)),cosine((0,1,0)))
    explicit_p=f.add(f.scale(lam**2/4,cosine((2,0,0))),
                     f.scale(lam**2/4,cosine((0,2,0))),
                     f.scale(lam**2/2,cosine((0,0,2))),
                     f.scale(lam**2/2-s.Rational(1,4),xy),
                     f.scale(lam**2/6,f.times(cosine((0,0,2)),xy)))
    f.need(not f.add(p,f.scale(-1,explicit_p)),'independent explicit canonical pressure formula')
    expected_normal=f.add(f.harmonic((1,0,0),(0,0,s.Rational(1,2)))[2],
                          f.harmonic((0,1,0),(0,0,s.Rational(1,2)))[2])
    f.exact([{}, {}, omega[2]],[{}, {}, expected_normal],
            'normal vorticity is (cos x+cos y)/2 at every amplitude')
    f.need(bool(p),'the example retains nonzero full canonical pressure')
    lap=lambda a:{k:-sum(x*x for x in k)*v for k,v in a.items()}
    pressure_source=f.div(f.adv(u,u))
    f.need(not f.add(lap(p),pressure_source),'full pressure Poisson identity')
    at_zero=lambda a:s.simplify(sum(a.values()))
    f.zero(at_zero(omega[2])-1,'the global absolute normal-vorticity maximum is attained')
    f.zero(at_zero(lap(omega[2]))+1,'positive-viscosity decay is included')
    force_normal=f.add(*(f.times(omega[j],f.dx(u[2],j)) for j in range(3)))
    feedback=f.add(f.times(omega[0],f.dx(u[0],2)),f.times(omega[1],f.dx(u[1],2)),
                   f.times(omega[2],f.dx(u[2],2)))
    f.need(not f.add(force_normal,f.scale(-1,feedback)),
           'actual curl compatibility leaves only axis-dependent feedback in the normal equation')
    f.zero(at_zero(force_normal)-2*lam,'internally coupled parents amplify normal vorticity')
    normal_t=f.add(f.curl(N)[2],f.scale(nu,lap(omega[2])))
    f.zero(at_zero(normal_t)-(2*lam-nu),'actual full NS tangent grows at the global initial normal maximum')
    d=[f.dx(a,2) for a in u]
    derivative=f.vadd([f.dx(a,2) for a in N],f.adv(d,u),f.adv(u,d),[f.dx(f.dx(p,2),j) for j in range(3)])
    f.exact(derivative,[{}, {}, {}],'the axis derivative equation retains its full pressure derivative')
    return {'actual_datum':'u0=(-sin y/2,sin x/2,0)+lambda(-sin x cos z,-sin y cos z,(cos x+cos y)sin z)',
        'initial_normal_vorticity':'omega_3=(cos x+cos y)/2, global ||omega_3||infinity=1',
        'actual_initial_growth':'partial_t omega_3(0,0)=2lambda-nu>0 if 2lambda>nu',
        'normal_source':'omega_h.partial_3 u_h+omega_3 partial_3 u_3, retained exactly',
        'derivative_equation':'(partial_t+u.grad-nu Delta)partial_3 u=-(partial_3 u).grad u-grad partial_3 p',
        'symbolic_pressure_modes':len(p),
        'scope':'smooth mean-zero periodic unforced NS local history; refutes extending the scalar normal maximum principle, not a full-datum allowance or regularity'}


def nonlinear_invariant_fixture():
    import freeflight_critical as fc
    from generated_curl_critical import inner
    u=f.vadd(f.harmonic((0,1,0),(1,0,0),True),
             f.harmonic((2,0,0),(0,1,0),True),
             f.harmonic((1,1,0),(0,0,1),True))
    f.physical(u);N,p=f.source(u);eta=f.curl(N)
    parent_energy=f.energy([N[0],N[1],{}])
    work=s.factor(inner(eta,fc.mv(fc.grad(N),eta)))
    f.need(parent_energy>0 and bool(p),'the invariant example retains a nonlinear pressure-coupled horizontal parent')
    f.zero(work+s.Rational(9,20),'nonzero complete Born self work in the invariant class')
    return {'datum':'u0=(sin y,sin2x,sin(x+y)) on the period-2pi torus',
        'horizontal_generated_energy_mean':str(parent_energy),
        'complete_Born_cubic_work_mean':str(work),'pressure_modes':len(p),
        'scope':'actual first-generated source, not a closed finite-mode evolution; the all-prefix proof does not assume stretching vanishes'}


if __name__=='__main__':
    print(json.dumps({'block_identity':block_identity(),'prices':prices(),
                      'actual_coupled_test':coupled_periodic_test(),
                      'nonlinear_invariant_fixture':nonlinear_invariant_fixture(),
                      'status':'analytic all-amplitude invariant payment and paid coarse part; arbitrary-data signed feedback OPEN'},
                     indent=2,sort_keys=True))
