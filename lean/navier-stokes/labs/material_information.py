"""Exact joint material-information and physical-connection checks.

The matrix calculus, all-prefix PDE argument and continuation bridge are
analytic. These checks introduce no Lean theorem or arbitrary-data bound.
"""
import json
import sympy as s

import mixed_parent_action as f


def zero(value, label):
    f.zero(s.factor(value), label)


def matrix_zero(value, label):
    for entry in value:
        zero(entry, label)


def perspective():
    w=s.Matrix([2,-1,3]);a=s.Matrix([1,2,-2]);b=s.Matrix([-2,1,4])
    H=s.Matrix([[2,1,-1],[1,-3,2],[-1,2,1]])
    K=s.Matrix([[1,-2,0],[-2,3,1],[0,1,-1]])
    t=s.symbols('t',real=True)
    rows=[]
    for n in [1,2,5]:
        F=s.Matrix([[1,n,1],[0,1,-n],[0,0,1]])
        C=F*F.T+s.eye(3);W=C.inv();r=W*w
        wt=w+t*a+t*t*b/2;Ct=C+t*H+t*t*K/2
        value=(wt.T*Ct.inv()*wt)[0]
        eta=a-H*r
        claim=2*(eta.T*W*eta)[0]+2*r.dot(b)-(r.T*K*r)[0]
        zero(s.diff(value,t,2).subs(t,0)-claim,
             'complete noncommuting second derivative of the matrix perspective')
        rows.append({'frame':n,'hessian':str(2*(eta.T*W*eta)[0])})
    C=s.Matrix([[s.Symbol('C'+str(min(i,j))+str(max(i,j)),real=True)
                 for j in range(3)] for i in range(3)])
    B=s.Matrix(3,3,s.symbols('B0:9',real=True))
    r=s.Matrix(s.symbols('r0:3',real=True));g=s.Matrix(s.symbols('g0:3',real=True))
    w=C*r
    zero(2*r.dot(B*w)-(r.T*(B*C+C*B.T)*r)[0],
         'the same actual strain cancels from the joint information observation')
    q=w.dot(r)
    zero(2*r.dot(g)-(r.T*(g*w.T+w*g.T)*r)[0]-2*(1-q)*r.dot(g),
         'a genuine curl-force contributes its full compensated production')
    return {'noncommuting_hessian_fixtures':rows,
            'unforced_balance':'Rprime+2nu delta int sum eta^T C^-1 eta=0',
            'force_production':'2delta(1-q)(C^-1 omega).curl f',
            'reuse':'the existing inverse-frame matrix-perspective law'}


def actual_ns_jet():
    # Every Fourier output and canonical pressure is retained before sampling.
    u=f.vadd(f.harmonic((0,1,0),(1,0,0),True),
             f.harmonic((0,0,1),(0,2,0),True),
             f.harmonic((1,0,0),(0,0,3),True),
             f.harmonic((1,1,0),(1,-1,1),True),
             f.harmonic((1,0,1),(1,1,-1)))
    f.physical(u)
    f.need(4+3+3<16,'the original curl maximum is below b=16 by polarization bounds')
    nu=s.Rational(2,3);delta=s.Integer(256)
    N,p=f.source(u);w=f.curl(u)
    lap=lambda a:f.clean({k:-sum(j*j for j in k)*v for k,v in a.items()})
    adv=lambda a:f.add(*(f.times(u[j],f.dx(a,j)) for j in range(3)))
    B=[[f.dx(u[i],j) for j in range(3)] for i in range(3)]
    wt=f.vadd(N,[f.scale(nu,lap(a)) for a in u]);wt=f.curl(wt)
    induction=[f.add(f.scale(nu,lap(w[i])),f.scale(-1,adv(w[i])),
                    *(f.times(B[i][j],w[j]) for j in range(3))) for i in range(3)]
    f.exact(wt,induction,'the field tangent is actual viscous NS, with every pressure mode')
    C=[[f.add(f.times(w[i],w[j]),{(0,0,0):delta} if i==j else {})
        for j in range(3)] for i in range(3)]
    Ct=[[f.add(f.scale(nu,lap(C[i][j])),f.scale(-1,adv(C[i][j])),
              *(f.times(B[i][k],C[k][j]) for k in range(3)),
              *(f.times(C[i][k],B[j][k]) for k in range(3))) for j in range(3)] for i in range(3)]
    ev=lambda a:s.simplify(sum(a.values()))
    wm=s.Matrix(list(map(ev,w)));Cm=s.Matrix(3,3,lambda i,j:ev(C[i][j]));r=Cm.inv()*wm
    wtm=s.Matrix(list(map(ev,wt)));Ctm=s.Matrix(3,3,lambda i,j:ev(Ct[i][j]))
    time=2*r.dot(wtm)-(r.T*Ctm*r)[0]
    transport=0;diffusion=0;cost=0
    for j in range(3):
        dw=s.Matrix([ev(f.dx(a,j)) for a in w])
        dC=s.Matrix(3,3,lambda i,k:ev(f.dx(C[i][k],j)))
        ddw=s.Matrix([ev(f.dx(f.dx(a,j),j)) for a in w])
        ddC=s.Matrix(3,3,lambda i,k:ev(f.dx(f.dx(C[i][k],j),j)))
        eta=dw-dC*r
        transport+=ev(u[j])*(2*r.dot(dw)-(r.T*dC*r)[0])
        h=2*(eta.T*Cm.inv()*eta)[0]
        diffusion+=2*r.dot(ddw)-(r.T*ddC*r)[0]+h
        cost+=h/2
    zero(time+transport-nu*diffusion+2*nu*cost,
         'the complete actual NS jet has precisely the claimed information balance')
    f.need(cost>0,'the coupled actual datum has nonzero metric diffusion')
    return {'viscosity':str(nu),'original_b':16,'delta':256,
            'canonical_pressure_modes':len(p),'nonlinear_source_modes':len(set().union(*N)),
            'sample_information_rate':str(time),'sample_metric_cost':str(delta*cost),
            'physical_NS_and_nine_tensor_entries_checked':True}


def connection_trap():
    # A curl-consistent INCOMING state, not a claimed original-seeded history.
    F,delta,k,z=s.symbols('F delta k z',positive=True)
    w=F*s.Matrix([s.cos(k*z),s.sin(k*z),0])
    C=2*w*w.T+delta*s.eye(3)
    r=w/(2*F*F+delta)
    matrix_zero(C*r-w,'the kinematic information inverse is exact')
    eta=s.simplify(w.diff(z)-C.diff(z)*r)
    matrix_zero(eta-delta*w.diff(z)/(2*F*F+delta),
                'moving metric absorbs physical turning into its connection')
    d=delta*(r.diff(z).T*C*r.diff(z))[0]
    physical=F*F*k*k
    zero(s.trigsimp(d)-delta**2*physical/(2*F*F+delta)**2,
         'the exact physical/metric angular ratio can diverge')
    zero(C.det()-delta**2*(2*F*F+delta),'determinant lower control is retained')
    zero((w.T*r)[0]-F*F/(2*F*F+delta),'even q<1/2 does not remove the connection')
    return {'classification':'kinematic incoming curl-consistent state; not a reached seeded NS covariance',
            'physical_to_metric_ratio':'(1+2F²/delta)²',
            'matrix_constraints_retained':'C>=2omega omega^T, det C>=delta³, q<1/2',
            'invalid_inference_refuted':'dropping the connection using these matrix inequalities alone',
            'actual_above_original_threshold_counterexample':False}


def complete_viscous_history():
    t,z=s.symbols('t z',real=True)
    a,nu,k,delta=s.symbols('a nu k delta',positive=True)
    lam=nu*k*k;r=s.exp(-lam*t);F=a*k
    h=s.Matrix([s.sin(k*z),s.cos(k*z),0])
    v=s.Matrix([s.cos(k*z),-s.sin(k*z),0]);e=s.Matrix([0,0,1])
    u=a*r*h;w=F*r*h;B=a*k*r*v*e.T
    h0=a*a/(4*nu**2*k*k)*(1-(1+2*lam*t)*r*r)
    h2=a*a/(4*nu**2*k*k)*((2*lam*t-1)*r*r+r**4)
    ch=delta*(1+h0-h2)+F*F*(1+r**4)/2
    cv=delta*(1+h0+h2)+F*F*(1-r**4)/2
    cross=delta*a*k*t*r
    C=ch*h*h.T+cv*v*v.T+cross*(v*e.T+e*v.T)+delta*e*e.T
    simplify=lambda x:s.factor(s.trigsimp(s.expand(x)))
    actual_curl=s.Matrix([-s.diff(u[1],z),s.diff(u[0],z),0])
    matrix_zero((w-actual_curl).applyfunc(simplify),'the calibration uses the true curl of the actual NS velocity')
    matrix_zero((B-u.diff(z)*e.T).applyfunc(simplify),'the entire gradient is the derivative of the actual velocity')
    matrix_zero((u.diff(t)-nu*u.diff(z,2)).applyfunc(simplify),'actual positive-viscosity heat decay')
    matrix_zero((B*u).applyfunc(simplify),'complete self-advection is zero, pressure constant')
    defect=C.diff(t)-nu*C.diff(z,2)-B*C-C*B.T
    matrix_zero(defect.applyfunc(simplify),'all nine covariance entries retain diffusion and deformation')
    matrix_zero((C.subs(t,0)-F*F*h*h.T-delta*s.eye(3)).applyfunc(simplify),
                'the tensor is seeded once at the original time')
    dual=w/ch
    matrix_zero((C*dual-w).applyfunc(simplify),'the physical vorticity selects the correct joint inverse')
    q=F*F*r*r/ch
    cost=delta*k*k*F*F*r*r*cv/ch**2
    zero(simplify(delta*s.diff(q,t)+2*nu*cost),
         'one finite original information reserve pays the complete viscous history')
    ratio_inf=s.factor(s.limit(ch**2/(delta*cv),t,s.oo))
    zero(ratio_inf-(1+a*a/(4*nu**2*k*k)+F*F/(2*delta)),
         'the physical conversion loss grows despite bounded information')
    zero((delta*q).subs(t,0).subs(delta,F*F)-F*F/2,
         'the datum-fixed information reserve has its claimed original capital')
    zero(s.limit(q,t,s.oo),'the complete viscous calibration spends its information reserve')
    return {'actual_NS':'u=a exp(-nu k²t)(sin kz,cos kz,0), p constant',
            'delta_rule':'b²=a²k², fixed once from original maximum',
            'R_initial':'a²k²/2',
            'integrated_paid_metric_cost_all_time':'a²k²/(4nu)',
            'active_physical_Q':'identically zero',
            'physical_to_metric_unthresholded_ratio_limit':'3/2+a²/(4nu²k²)',
            'scope':'complete actual regular history; no large-record coercivity counterexample'}


def original_coercivity():
    x,delta=s.symbols('x delta',positive=True)
    q=x/(x+delta)
    zero(delta*q-x+ x*x/(x+delta),'R_initial is at most original enstrophy')
    # For x<=delta, delta*q>=x/2; both margins are explicit positive fractions.
    zero(delta*q-x/2-x*(delta-x)/(2*(x+delta)),
         'the fixed original isotropic seed prevents initial entropy collapse')
    return {'original_reserve':'Z0/2<=R0<=Z0 for delta=b²>=|omega0|²',
            'stronger_matrix_comparison':'C>=2omega omega^T, q<=1/2',
            'complete_physical_bridge':'Dact<=2(cmax/delta)d+2Dconnection',
            'unpaid_terms':'metric conversion and the full spatial connection',
            'circular_scalar_cap':'cmax/delta>=2Omega²/b²; bounding its square-time integral already implies BKM',
            'arbitrary_data_original_payment':'OPEN'}


def amplified_joint_connection():
    T,x,y=s.symbols('T x y',real=True)
    label=x-T*s.sin(y)
    J=s.Matrix([[1,T*s.cos(y),0],[0,1,0],[T*s.cos(label),0,1]])
    w0=s.Matrix([0,-s.cos(label),-s.cos(y)])
    w=J*w0;C=w*w.T+2*J*J.T
    U=s.Matrix([s.sin(y),0,s.sin(label)])
    B=U.jacobian([x,y,s.Symbol('z',real=True)])
    material=lambda value:value.diff(T)+s.sin(y)*value.diff(x)
    simplify=lambda value:s.factor(s.trigsimp(s.expand(value)))
    actual_curl=s.Matrix([s.diff(U[2],y),-s.diff(U[2],x),-s.diff(U[0],y)])
    matrix_zero((w-actual_curl).applyfunc(simplify),'amplified vorticity is the true curl of the reference')
    matrix_zero(material(U).applyfunc(simplify),'the reference solves the complete unforced Euler equation')
    matrix_zero((material(J)-B*J).applyfunc(simplify),'the complete joint frame is an actual material deformation')
    matrix_zero(material(w0).applyfunc(simplify),'the original material vorticity label is transported')
    zero(J.det()-1,'the amplified material map preserves volume')
    dual=J.T.inv()*w0/(w0.dot(w0)+2)
    matrix_zero((C*dual-w).applyfunc(simplify),'the inverse is the same evolved joint tensor, not a reset')
    point={x:s.pi/4,y:0};wp=w.subs(point);Cp=C.subs(point);rp=dual.subs(point)
    memory=0;left=0;right=0;cross=0;physical=0
    for coordinate in [x,y]:
        dw=w.diff(coordinate).subs(point);dC=C.diff(coordinate).subs(point)
        eta=s.simplify(dw-dC*rp);a=wp.cross(eta);b=wp.cross(dC*rp)
        memory+=(eta.T*Cp.inv()*eta)[0]
        left+=a.dot(a)/wp.dot(wp);right+=b.dot(b)/wp.dot(wp)
        cross+=a.dot(b)/wp.dot(wp)
        physical+=wp.cross(dw).dot(wp.cross(dw))/wp.dot(wp)
    common=(T*T+1)/(49*(T*T+3))
    claims=[4*common*(T**6+T**4+6*T*T+4),
            common*(4*T**6-24*T**4+45*T*T+9),
            -2*common*(T*T-2)*(2*T**4-T*T+3)]
    for expression,claim in zip([left,right,cross],claims):
        zero(expression-claim,'complete amplified-history angular components are retained')
    zero(left+right+2*cross-physical,'the signed joint geometry cancels the leading powers')
    zero(cross.subs(T,0)-s.Rational(4,49),
         'the initially positive angular cross term is not discarded')
    f.need(cross.subs(T,4)<0,'the same evolved geometry has a negative angular cross term after amplification')
    zero(physical-(T*T+1)**2/(T*T+3),'the actual physical direction cost is only quadratic')
    zero(2*memory-2*(T*T+1)*(28*T*T+19)/343,'the original-seeded metric cost is exact')
    f.need((wp.dot(wp)).subs(T,4)>8,'the original threshold is surpassed with a strict margin')
    values={name:str(s.factor(expr.subs(T,4))) for name,expr in
            [('Dmetric_angular',left),('Dconnection',right),('cross',cross),
             ('Dphysical',physical),('paid_metric_cost',2*memory)]}
    zero(s.limit((left+right)/physical/T**4,T,s.oo)-s.Rational(8,49),
         'separate squared prices lose four powers of the amplification parameter')
    return {'Euler_reference':'U=(sin y,0,sin(x-T sin y))',
            'original_b_squared':2,'original_delta':2,'observation':'x=pi/4,y=0,T>=4',
            'at_T4':values,'leading_angular_squared_powers':[6,6,6],
            'physical_squared_power_after_signed_sum':2,
            'actual_NS_transfer':'finite-prefix inviscid and tensor stability; analytic, not checked by this script',
            'arbitrary_history_payment':'OPEN'}


def main():
    print(json.dumps({'perspective':perspective(),'actual_NS_jet':actual_ns_jet(),
                      'connection_trap':connection_trap(),
                      'complete_viscous_history':complete_viscous_history(),
                      'original_coercivity':original_coercivity(),
                      'amplified_joint_connection':amplified_joint_connection(),
                      'new_Lean_certification':False,'arbitrary_data_R3_T3_regularity':'OPEN'},
                     indent=2,sort_keys=True))


if __name__=='__main__':main()
