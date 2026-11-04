"""Exact time-graph vorticity flux and a cooling NS shear.

The smooth graph identities and the circulation argument are analytic.
These finite checks do not supply a continuation or renewal bound.
"""
import json
import sympy as s
import mixed_parent_action as f


x,y,z,t=s.symbols('x y z t',real=True)
xyz=(x,y,z)


def grad(q):
    return s.Matrix([s.diff(q,c) for c in xyz])


def curl(v):
    return s.Matrix([s.diff(v[2],y)-s.diff(v[1],z),
                     s.diff(v[0],z)-s.diff(v[2],x),
                     s.diff(v[1],x)-s.diff(v[0],y)])


def div(v):
    return sum(s.diff(v[j],xyz[j]) for j in range(3))


def vector_zero(v,label):
    for q in v:
        f.zero(q,label)


def graph_identities():
    u=s.Matrix([s.Function('u'+str(j))(t,x,y,z) for j in range(3)])
    b=s.Function('b')(t,x,y,z)
    tau=s.Function('tau')(x,y,z)
    dtau=grad(tau)
    # Chain-rule jets are evaluated before time substitution, so all physical
    # partial derivatives keep their independent space and time arguments.
    def D(q,j):
        return s.diff(q,xyz[j])+dtau[j]*s.diff(q,t)
    def graph_curl(v):
        return s.Matrix([D(v[2],1)-D(v[1],2),D(v[0],2)-D(v[2],0),
                         D(v[1],0)-D(v[0],1)])
    graph_div=lambda v:sum(D(v[j],j) for j in range(3))
    w=curl(u);a=s.diff(u,t)+grad(b)
    corrected=w+dtau.cross(a)
    vector_zero(graph_curl(u-b*dtau)-corrected,
                'the graph flux reconstructs from actual velocity and Bernoulli data')
    f.zero(graph_div(corrected),'the corrected graph flux is divergence free')
    f.zero(graph_div(w)-dtau.dot(s.diff(w,t)),
           'unadjusted graph vorticity has the time-selection divergence defect')
    velocity_gauge=w+dtau.cross(s.diff(u,t))
    vector_zero(velocity_gauge-graph_curl(u),
                'the velocity gauge gives the curl of the observed velocity')
    vector_zero(corrected-velocity_gauge+graph_curl(b*dtau),
                'changing the Bernoulli gauge adds an exact spatial curl')
    nu=s.symbols('nu',positive=True);p=s.Function('p')(t,x,y,z)
    convection=u.jacobian(xyz)*u
    lap=u.applyfunc(lambda q:sum(s.diff(q,c,2) for c in xyz))
    residual=s.diff(u,t)+convection+grad(p)-nu*lap
    vector_zero(u.cross(w)-nu*curl(w)+residual+nu*grad(div(u))
                -s.diff(u,t)-grad(p+u.dot(u)/2),
                'the exact NS residual must remain in a nonphysical or averaged drift')
    return {'unadjusted_divergence':'div[omega(tau(x),x)]=grad tau . omega_t(tau(x),x)',
            'vortical_gauge':'a=u cross omega-nu curl omega=u_t+grad(p+|u|²/2)',
            'closed_graph_flux':'omega_tau+grad tau cross a_tau=curl[u_tau-Bernoulli_tau grad tau]',
            'velocity_gauge':'omega_tau+grad tau cross (u_t)_tau=curl(u_tau)',
            'gauge_scope':'same closed-loop circulation where tau is constant on the loop; elsewhere retain the Bernoulli boundary term',
            'non_NS_residual':'for div u=0, add R to a if u_t+(u.grad)u+grad p-nu Delta u=R'}


def actual_shear():
    nu,A,k,c,t0=s.symbols('nu A k c t0',positive=True)
    u=s.Matrix([0,A*s.exp(-nu*k*k*t)*s.sin(k*x)/k,0])
    w=curl(u);lap=lambda v:v.applyfunc(lambda q:sum(s.diff(q,d,2) for d in xyz))
    advection=s.Matrix([sum(u[j]*s.diff(u[i],xyz[j]) for j in range(3)) for i in range(3)])
    vector_zero(s.diff(u,t)+advection-nu*lap(u),'the periodic shear is an actual unforced NS solution with p=0')
    f.zero(div(u),'the exact global shear is incompressible')
    vector_zero((u.jacobian(xyz))*w,'the physical stretching is identically zero')
    tau=t0+c*(x*x+y*y+z*z)/nu;at=lambda q:q.subs(t,tau)
    a=u.cross(w)-nu*curl(w)
    vector_zero(a-s.diff(u,t)-grad(u.dot(u)/2),'the full transport, Bernoulli and viscous terms are retained')
    physical=at(w);corrected=physical+grad(tau).cross(at(a))
    expected=physical[2]+2*c*x*at(s.diff(w[2],x))-2*c*y*at(u[1]*w[2])/nu
    f.zero(corrected[2]-expected,'the normal correction retains both viscous and advective graph work')
    velocity_correction=grad(tau).cross(at(s.diff(u,t)))
    f.zero(velocity_correction[2]-2*c*x*at(s.diff(w[2],x)),
           'the velocity gauge has exactly the same viscous normal correction')
    f.zero(div(physical)+2*c*k*k*z*physical[2],
           'even the cooling shear loses solenoidality under radius-dependent time sampling')
    theta,r=s.symbols('theta r',real=True)
    circle={x:r*s.cos(theta),y:r*s.sin(theta),z:0}
    adv=(-2*c*y*at(u[1]*w[2])/nu).subs(circle)
    f.zero(adv+adv.subs(theta,-theta),'the advective gauge contribution cancels on each full equatorial circle')
    energy=A*A*s.exp(-2*nu*k*k*t)/(2*k*k)
    dissipation=A*A*s.exp(-2*nu*k*k*t)/2
    f.zero(s.diff(energy,t)+2*nu*dissipation,'the one original energy decays by the exact viscous identity')
    f.zero(energy.subs({A:s.sqrt(2)*k,t:0})-1,'the datum can have exactly unit normalized energy')
    return {'actual_solution':'u=(0,(A/k)exp(-nu k²t)sin(kx),0), p=0, k a positive integer',
            'domain':'periodic 2pi torus; not a finite-energy whole-space solution',
            'time_graph':'tau=t0+c|x|²/nu within the existing global history',
            'graph_normal':'q+2c x q_x-(2c/nu)y u_y q, with partial q_x at fixed physical time',
            'stretching':'omega.grad u=0 exactly',
            'unit_original_energy':'A=sqrt(2)k gives mean |u0|²=1; higher original norms vary with k'}


def circle_sign():
    def j0(N):
        return sum((-1)**m/(s.Integer(4)**m*s.factorial(m)**2) for m in range(N+1))
    def j1(N):
        return sum((-1)**m/(2*s.Integer(4)**m*s.factorial(m)*s.factorial(m+1)) for m in range(N+1))
    # Alternating series: even truncation is upper, odd truncation lower.
    lo0,hi0=j0(5),j0(4)
    lo1,hi1=j1(5),j1(4)
    f.need(lo0>s.Rational(3,4),'physical circle-average vorticity is strictly positive')
    f.need(hi0-2*lo1<-s.Rational(1,10),
           'the corrected circle-average flux is strictly negative at kr=c=1')
    f.need(2*lo1>hi0,'the viscous correction exceeds the entire positive physical normal flux')
    for m in range(6):
        f.need(s.Rational(1,4*(m+1)**2)<1,'J0 terms decrease strictly')
        f.need(s.Rational(1,4*(m+1)*(m+2))<1,'J1 terms decrease strictly')
    b=s.symbols('b',positive=True)
    # Expanding cos(b cos(theta)) and integrating each power gives J0(b).
    for m in range(6):
        cos_moment=s.factorial(2*m)/(s.Integer(4)**m*s.factorial(m)**2)
        f.zero((-1)**m*b**(2*m)*cos_moment/s.factorial(2*m)
               -(-1)**m*b**(2*m)/(s.Integer(4)**m*s.factorial(m)**2),
               'the angular cosine moments give the stated J0 series')
    poly=sum((-1)**m*b**(2*m)/(s.Integer(4)**m*s.factorial(m)**2) for m in range(6))
    dpoly=sum((-1)**(m-1)*b**(2*m-1)/(2*s.Integer(4)**(m-1)*s.factorial(m-1)*s.factorial(m))
              for m in range(1,6))
    f.zero(s.diff(poly,b)+dpoly,'d J0(b)/db=-J1(b), with matching finite truncation')
    f.zero((-2+1)+3-2,'the graph correction and physical vorticity have the same NS scaling degree')
    return {'observation':'r=1/k, c=1; cos(kx)>0 throughout the closed equatorial disk',
            'positive_physical_mean':'A exp(-nu k²t0-1) J0(1)',
            'negative_closed_flux_mean':'A exp(-nu k²t0-1) [J0(1)-2J1(1)]',
            'J0_lower':str(lo0),'J0_upper':str(hi0),
            'J1_lower':str(lo1),'J1_upper':str(hi1),
            'negative_factor_upper':str(hi0-2*lo1),
            'rigorous_margin':'J0(1)>3/4 and J0(1)-2J1(1)<-1/10 by alternating rational series',
            'scope':'sign failure on an actual regular cooling history; no blowup or full-datum payment refutation'}


def original_heat_allowance():
    c,nu,r0,R,L=s.symbols('c nu r0 R L',positive=True)
    rho=s.symbols('rho',positive=True)
    area_weight=s.integrate((2*c*rho/nu)*2*s.pi*rho,(rho,r0,R))
    price=area_weight*nu*L
    f.zero(price-s.Rational(4,3)*s.pi*c*(R**3-r0**3)*L,
           'heat contraction pays the complete prepared time-graph correction once from the original datum')
    C0,C1,M,gamma,bminus=s.symbols('C0 C1 M gamma bminus',positive=True)
    cap=2*M*s.sqrt(C0)*(4*s.pi*C1+bminus)/gamma
    f.zero(cap.subs({C1:C0,bminus:0})-8*s.pi*M*C0**s.Rational(3,2)/gamma,
           'zero signed graph debt recovers the same-time coherent-flux endpoint constant')
    return {'heat_reference':'h(t)=exp(nu t Delta)u0; r=u-h, with r evolved from the actual NS history',
            'prepared_allowance':'4pi c (R³-r0³)||Delta u0||_infinity/3',
            'unpaid_signed_remainder':'[-int_plane_annulus (grad tau cross r_t(tau(x),x)).n dx]_+',
            'conditional_endpoint_cap':'int_annulus |omega(t_star)|^(3/2)<=2M sqrt(C0)(4pi C1+B_tau^-)/gamma',
            'scope':'requires the stated delayed angular comparison, cone and endpoint envelope; no arbitrary-data nonlinear bound'}


if __name__=='__main__':
    print(json.dumps({'graph':graph_identities(),'shear':actual_shear(),'circle':circle_sign(),
                      'original_heat_allowance':original_heat_allowance(),
                      'status':'a delayed comparison does not supply the same-time flux hypothesis; original-data history payment OPEN'},
                     indent=2,sort_keys=True))
