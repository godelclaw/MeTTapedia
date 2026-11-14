"""Spatial pressure compatibility and the cost of an adaptive receiver.

The deterministic identities and actual local NS transfers are analytic.
These exact checks establish no original-data continuation allowance.
"""
import hashlib
import json
from pathlib import Path
import sympy as s
import mixed_parent_action as f
from stretching_intermittency import field,meanprod,inner,dot


def pair(A,B):
    return s.expand(sum(A[i,j]*B[i,j] for i in range(3) for j in range(3)))


def curlmat(B):
    return s.Matrix([B[2,1]-B[1,2],B[0,2]-B[2,0],B[1,0]-B[0,1]])


def algebra():
    b=s.symbols('b0:8',real=True);B=s.Matrix([[b[0],b[1],b[2]],
        [b[3],b[4],b[5]],[b[6],b[7],-b[0]-b[4]]])
    S=(B+B.T)/2;W=(B-B.T)/2;omega=curlmat(B)
    A=S*S-s.trace(S*S)*s.eye(3)/2
    for q in B.cofactor_matrix()-(A-S*W-W*S+omega*omega.T/4):
        f.zero(q,'the genuine gradient cofactor contains its full antisymmetric spin part')
    alpha,r=s.symbols('alpha r',real=True)
    aligned=s.Matrix([[-alpha/2,-r/2,0],[r/2,-alpha/2,0],[0,0,alpha]])
    w=s.Matrix([0,0,r]);z=aligned*w;T=(z*w.T+w*z.T)/2
    C=aligned.cofactor_matrix();Cs=(C+C.T)/2
    for q in T-4*alpha*Cs-s.diag(2*alpha**3,2*alpha**3,-alpha**3):
        f.zero(q,'an aligned point loses its explicit longitudinal vorticity-square receiver')


def mm(A,B):
    return [[f.add(*(f.times(A[i][k],B[k][j]) for k in range(3))) for j in range(3)] for i in range(3)]


def mv(A,v):
    return [f.add(*(f.times(A[i][j],v[j]) for j in range(3))) for i in range(3)]


def mean_pair(A,B):
    return s.expand(sum(meanprod(A[i][j],B[i][j]) for i in range(3) for j in range(3)))


def cofactor(A):
    C=[]
    for i in range(3):
        rows=[k for k in range(3) if k!=i];row=[]
        for j in range(3):
            cols=[k for k in range(3) if k!=j]
            row.append(f.scale((-1)**(i+j),f.add(
                f.times(A[rows[0]][cols[0]],A[rows[1]][cols[1]]),
                f.scale(-1,f.times(A[rows[0]][cols[1]],A[rows[1]][cols[0]])))))
        C.append(row)
    return C


def complete_gradient_creation():
    """Use full pressure compatibility before charging gradient creation."""
    X = s.Matrix(3, 3, s.symbols('x0:9', real=True))
    Y = s.Matrix(3, 3, s.symbols('y0:9', real=True))
    norm2 = lambda M: pair(M, M)
    gap = lambda M, N: norm2(M)*norm2(N)-norm2(M*N)
    squares = sum((X[i,a]*Y[b,j]-X[i,b]*Y[a,j])**2
                  for i in range(3) for j in range(3)
                  for a in range(3) for b in range(a+1,3))
    f.zero(gap(X,Y)-squares, 'the Frobenius product bound is an exact sum of Cauchy squares')
    coeff = s.symbols('b0:8', real=True)
    B = s.Matrix([[coeff[0],coeff[1],coeff[2]],
                  [coeff[3],coeff[4],coeff[5]],
                  [coeff[6],coeff[7],-coeff[0]-coeff[4]]])
    N = s.Matrix([[0,coeff[1],coeff[2]],[0,0,0],[0,0,0]])
    R = B-N
    f.need(N*N == s.zeros(3), 'the extracted trace-free rank-one shear squares to zero')
    f.zero(pair(N,R), 'the same orthogonal shear split as the memory deficit is retained')
    for entry in B*B-B*R-R*N:
        f.zero(entry, 'the full quadratic gradient source keeps both shear/remainder products')
    certificate = 2*gap(B,R)+2*gap(R,N)+2*norm2(R)**2+norm2(B*R-R*N)
    f.zero(4*norm2(B)*norm2(R)-norm2(B*B)-certificate,
           'the complete matrix-square source has a nonnegative exact remainder')
    f.zero(4*12-48, 'the existing memory transverse bound gives the stated source constant')

    U = field(1);NU,_ = f.source(U)
    fixtures = [(str(a),f.vadd(U,f.vscale(a,NU)))
                for a in [-s.Rational(1,4),s.Rational(1,4),s.Rational(4,3)]]
    fixtures.append(('shear',f.harmonic((0,1,0),(1,0,0),True)))
    rows = []
    for label,u in fixtures:
        f.physical(u);source,p = f.source(u)
        B = [[f.dx(u[i],j) for j in range(3)] for i in range(3)]
        B2 = mm(B,B)
        P = [[f.dx(f.dx(p,i),j) for j in range(3)] for i in range(3)]
        creation = [[f.scale(-1,f.add(B2[i][j],P[i][j]))
                     for j in range(3)] for i in range(3)]
        pnorm,bnorm,fnorm = mean_pair(P,P),mean_pair(B2,B2),mean_pair(creation,creation)
        f.zero(mean_pair(P,B2)+pnorm/2,
               'the full canonical pressure retains the generalized Betchov contraction')
        f.zero(fnorm-bnorm, 'pressure cancels globally in the COMPLETE gradient-creation norm')
        f.need(not f.add(*(creation[i][i] for i in range(3))),
               'the actual gradient-creation source remains trace free pointwise')
        for nu in [s.Integer(1),s.Rational(2,7)]:
            ut = f.vadd(source,f.vscale(nu,
                       [{k:-sum(j*j for j in k)*v for k,v in q.items()} for q in u]))
            for i in range(3):
                for j in range(3):
                    lapB = {k:-sum(a*a for a in k)*v for k,v in B[i][j].items()}
                    actual = f.add(f.dx(ut[i],j),
                        *(f.times(u[a],f.dx(B[i][j],a)) for a in range(3)),
                        f.scale(-nu,lapB))
                    f.need(not f.add(actual,f.scale(-1,creation[i][j])),
                           'every mode of the actual unforced parabolic gradient source is retained')
        rows.append({'phase':label,'quadratic_gradient_energy':str(bnorm),
                     'pressure_Hessian_energy':str(pnorm),'complete_source_energy':str(fnorm)})
    return {'matrix_bound':'|B^2|_F^2<=48|B|_F^2 h; trace B=0, h=(Id-A):BB^T, A PSD and |A|_F<=1',
            'global_actual_identity':'||(Dt-nuDelta)grad u||_2^2=||B^2+Hess p||_2^2=||B^2||_2^2',
            'whole_source_bound':'||F||_2^2<=48 integral |B|^2 h',
            'full_NS_fixtures':rows,
            'conditional_cap':'if integral_0^S integral |B|^2 h<=P0 uniformly before all original-data prefixes S<=H, then sqrt(Z(S))<=sqrt(Z0)+sqrt(48H P0)',
            'creation_window':'L_delta(t)<=16delta integral_(t-delta)^t integral |B|^2 h; integral L_delta^2<=256delta^3 P0^2',
            'unpaid':'the original memory bank pays integral h, not the extra |B|^2 weight; no uniform original P0 is established',
            'scope':'the pressure norm identity is spatially integrated for actual gradients and canonical pressure, not a pointwise cancellation, independent tensor law, new critical gain or Lean theorem'}


def gradient_pressure_reflection():
    """Retain joint column observations of the complete physical source.

    All Fourier outputs are retained. Variable and constant matrix probes
    are observers of actual NS data, not asserted reached memory states.
    The general continuum reflection and commutator arguments are analytic.
    """
    wave=s.Matrix(s.symbols('k0:3',real=True))
    symbol=s.eye(3)-2*wave*wave.T/(wave.dot(wave))
    for entry in symbol.T*symbol-s.eye(3):
        f.zero(entry,'the nonzero-frequency Helmholtz reflector is an isometry')
    for entry in symbol*wave+wave:
        f.zero(entry,'the potential direction changes sign')
    strength,angle_c,angle_s=s.symbols('strength angle_c angle_s',real=True)
    direction=s.Matrix([angle_c,angle_s,0])
    reflector=s.diag(-1,1,1)
    output_metric=s.eye(3)-strength*direction*direction.T
    angular=2*strength*angle_c*angle_s*s.Matrix([[0,1,0],[-1,0,0],[0,0,0]])
    for entry in reflector*output_metric-output_metric*reflector-angular:
        f.zero(entry,'constant output anisotropy retains its exact angle factor')
    for entry in angular.T*angular-4*strength**2*angle_c**2*angle_s**2*s.diag(1,1,0):
        f.zero(entry,'the angular factor is the exact operator norm, not a norm-only price')

    def reflect_vector(vector):
        modes=set().union(*(q.keys() for q in vector))
        result=[{} for _ in range(3)]
        for mode in modes:
            longitudinal=sum(mode[j]*vector[j].get(mode,0) for j in range(3))
            for i in range(3):
                value=vector[i].get(mode,0)
                if any(mode):
                    value-=2*mode[i]*longitudinal/sum(a*a for a in mode)
                result[i][mode]=value
        return [f.clean(q) for q in result]

    def reflect(matrix):
        columns=[reflect_vector([matrix[i][j] for i in range(3)]) for j in range(3)]
        return [[columns[j][i] for j in range(3)] for i in range(3)]

    def difference(a,b):
        return [[f.add(a[i][j],f.scale(-1,b[i][j])) for j in range(3)] for i in range(3)]

    def equal(a,b,label):
        f.need(not any(q for row in difference(a,b) for q in row),label)

    def constant(matrix):
        return [[{(0,0,0):matrix[i,j]} if matrix[i,j] else {}
                 for j in range(3)] for i in range(3)]

    def right_gram(matrix):
        return s.Matrix(3,3,lambda j,k:sum(meanprod(matrix[i][j],matrix[i][k]) for i in range(3)))

    def left_gram(matrix):
        return s.Matrix(3,3,lambda i,j:sum(meanprod(matrix[i][k],matrix[j][k]) for k in range(3)))

    base=f.vadd(f.harmonic((0,1,0),(1,0,0),True),
                f.harmonic((0,0,1),(0,2,0),True),
                f.harmonic((1,0,0),(0,0,3),True))
    nonlinear,_=f.source(base)
    anisotropic=f.vadd(base,f.vscale(s.Rational(1,4),nonlinear))
    triad=f.vadd(f.harmonic((1,0,0),(0,1,1),True),
                 f.harmonic((0,1,0),(1,0,2),True),
                 f.harmonic((-1,-1,0),(1,-1,1),True),
                 f.harmonic((0,0,1),(1,1,0),True))
    rows=[]
    for name,u in [('anisotropic_cyclic',anisotropic),('three_dimensional_triad_plus_mode',triad)]:
        f.physical(u);nonlinear,p=f.source(u)
        B=[[f.dx(u[i],j) for j in range(3)] for i in range(3)]
        X=mm(B,B)
        P=[[f.dx(f.dx(p,i),j) for j in range(3)] for i in range(3)]
        source=[[f.scale(-1,f.add(X[i][j],P[i][j])) for j in range(3)] for i in range(3)]
        trace=f.add(*(X[i][i] for i in range(3)))
        for j in range(3):
            f.need(not f.add(*(f.dx(X[i][j],i) for i in range(3)),
                            f.scale(-s.Rational(1,2),f.dx(trace,j))),
                   'actual quadratic columns have half the pressure-source gradient as divergence')
        reflected=reflect(X)
        equal(source,[[f.scale(-1,q) for q in row] for row in reflected],
              'full canonical gradient creation is minus the columnwise reflection')
        equal(reflect(reflected),X,'the full operator is involutive including mean modes')
        equal(reflect(B),B,'the actual gradient columns are solenoidal')
        advected=[[f.add(*(f.times(u[a],f.dx(B[i][j],a)) for a in range(3)))
                    for j in range(3)] for i in range(3)]
        equal(difference(reflect(advected),advected),P,
              'the exact material-transport/reflection commutator is the canonical pressure Hessian')
        modes=set().union(*(q.keys() for row in X for q in row),
                          *(q.keys() for row in source for q in row))
        for mode in modes:
            xhat=s.Matrix(3,3,lambda i,j:X[i][j].get(mode,0))
            fhat=s.Matrix(3,3,lambda i,j:source[i][j].get(mode,0))
            for entry in fhat.conjugate().T*fhat-xhat.conjugate().T*xhat:
                f.zero(entry,'every input-direction Gram entry is preserved at every full output frequency')
        f.need(right_gram(source)==right_gram(X),'integrated source Gram equality retains cross terms')
        nu=s.symbols('nu',positive=True)
        lap=lambda q:{mode:-sum(a*a for a in mode)*value for mode,value in q.items()}
        tangent=f.vadd(nonlinear,f.vscale(nu,[lap(q) for q in u]))
        actual=[[f.add(f.dx(tangent[i],j),advected[i][j],f.scale(-nu,lap(B[i][j])))
                 for j in range(3)] for i in range(3)]
        equal(actual,source,'the full unforced NS tangent matches at arbitrary positive viscosity')
        row={'datum':name,'full_source_frequency_count':len(modes),
             'right_source_Gram':[[str(q) for q in line] for line in right_gram(source).tolist()],
             'left_Gram_difference':[[str(q) for q in line] for line in (left_gram(source)-left_gram(X)).tolist()]}
        if name=='three_dimensional_triad_plus_mode':
            Q0=constant(s.diag(s.Rational(1,2),1,1))
            f.zero(mean_pair(mm(B,Q0),P),'constant input-direction pressure work cancels')
            left_work=mean_pair(mm(Q0,B),P)
            f.zero(left_work+s.Rational(1,4),'constant output anisotropy has a nonzero pressure contribution')
            cosine={(1,0,0):s.Rational(1,8),(-1,0,0):s.Rational(1,8)}
            Q=[[f.add({(0,0,0):s.Integer(i==j)},cosine if (i,j) in [(0,1),(1,0)] else {})
                for j in range(3)] for i in range(3)]
            BQ=mm(B,Q)
            f.need(any(q.get((0,0,0),0)!=0 for line in BQ for q in line),
                   'the changing observer creates mean modes which must be retained')
            commutator=difference(reflect(BQ),mm(reflect(B),Q))
            right_work=mean_pair(BQ,P)
            f.zero(right_work-mean_pair(commutator,X),'the changing input observer retains its exact pressure commutator')
            f.zero(right_work+s.Rational(3,80),'nonzero moving-observer pressure work')
            source_defect=mean_pair(source,mm(source,Q))-mean_pair(X,mm(X,Q))
            source_comm=difference(reflect(mm(reflected,Q)),mm(reflect(reflected),Q))
            f.zero(source_defect-mean_pair(X,source_comm),'weighted source covariance retains the same commutator')
            f.zero(source_defect-s.Rational(1,8),'the variable-observer source norm is not an isometry')
            row.update({'constant_left_pressure_work':str(left_work),
                        'constant_right_pressure_work':'0','variable_right_pressure_work':str(right_work),
                        'variable_right_source_norm_defect':str(source_defect)})
        rows.append(row)
    return {'operator':'F=-R(B^2); R=2Pi_sol-Id acts on each column',
            'joint_identity':'F_hat(k)^* F_hat(k)=(B^2)_hat(k)^* (B^2)_hat(k), at every frequency',
            'transport_compatibility':'[R,u.grad]B=Hess p; R commutes with heat, not variable transport',
            'constant_output_angle_factor':'||[R(n),Id-a vv^T]||op=2a*|v.n|*sqrt(1-(v.n)^2), for unit n,v and a>=0',
            'fixtures':rows,
            'scope':'complete actual NS sources and observer identities; prescribed probes are not asserted actual memory states; no new critical gain or original-history payment'}


def reached_memory_receiver():
    """Check the preparation profiles and the complete prepared-state bill.

    Actual NS reachability uses the analytic initial-layer and ordered
    local-stability proof in README.md, not these finite coefficient tests.
    No original-data integrated allowance is refuted.
    """
    tau,nu,a,eps=s.symbols('tau nu a eps',positive=True)
    theta=s.symbols('theta',real=True)
    q=s.exp(-nu*tau)
    v3=s.symbols('V3',real=True)
    e1=s.Matrix([1,0,0]);e3=s.Matrix([0,0,1])
    grad=s.Matrix(3,3,s.symbols('d0:9',real=True))
    pump=a*q*s.sin(theta)*e1
    velocity_first=-a*tau*q*v3*s.cos(theta)*e1
    heat=lambda expr:expr.diff(tau)-nu*expr.diff(theta,2)
    for value in heat(velocity_first)+v3*pump.diff(theta):
        f.zero(value,'the first correction retains advection of the fast parent')
    c0=a*a*(1-q*q)*(1+q*q*s.cos(2*theta))/2
    C0=c0*e1*e1.T
    C1=(2*nu*a*tau*q*s.cos(theta)*(e1*grad[:,2].T+grad[:,2]*e1.T)
        +a*a*tau*(q*q-q**4)*v3*s.sin(2*theta)*e1*e1.T)
    A0=a*q*s.cos(theta)*e1*e3.T
    A1=grad+a*tau*q*v3*s.sin(theta)*e1*e3.T
    for value in heat(C0)-2*nu*A0*A0.T:
        f.zero(s.trigsimp(s.expand(value)),
               'the exact pump memory retains its full fast diffusion')
    for value in heat(C1)-2*nu*(A0*A1.T+A1*A0.T)+v3*C0.diff(theta):
        f.zero(s.trigsimp(s.expand(value)),
               'the first memory correction retains transport and both source legs')
    for profile in [velocity_first,C0,C1]:
        f.need(profile.subs(tau,0)==s.zeros(*profile.shape),
               'all correction and memory profiles start at zero')
    k=s.sqrt(3)*a*a/2
    prepared=a*a*e1*e1.T/2
    radius=s.sqrt(k*k+pair(prepared,prepared))
    metric=s.simplify(s.eye(3)-prepared/radius)
    f.need(metric==s.diag(s.Rational(1,2),1,1),
           'the original positive scale gives the specified output metric')
    increment=s.Matrix(3,3,s.symbols('g0:9',real=True))
    step=s.symbols('step',real=True)
    primitive=s.sqrt(k*k+pair(prepared+step*increment,prepared+step*increment))-k
    f.zero(s.diff(primitive,step,2).subs(step,0)
           -(pair(increment,increment)-increment[0,0]**2/4)/a**2,
           'the source-square uses the actual primitive Hessian at prepared memory')

    v=f.vadd(f.harmonic((1,0,0),(0,1,1),True),
             f.harmonic((0,1,0),(1,0,2),True),
             f.harmonic((-1,-1,0),(1,-1,1),True),
             f.harmonic((0,0,1),(1,1,0),True))
    f.physical(v)
    B=[[f.dx(v[i],j) for j in range(3)] for i in range(3)]
    _,p=f.source(v)
    P=[[f.dx(f.dx(p,i),j) for j in range(3)] for i in range(3)]
    X=mm(B,B)
    G=[[f.add(*(f.times(B[i][l],B[j][l]) for l in range(3)))
        for j in range(3)] for i in range(3)]
    M=[[{(0,0,0):metric[i,j]} if metric[i,j] else {} for j in range(3)] for i in range(3)]
    MB=mm(M,B)
    pressure=mean_pair(MB,P)
    cubic=mean_pair(MB,X)
    weighted_diffusion=s.S.Zero
    for d in range(3):
        Bj=[[f.dx(B[i][j],d) for j in range(3)] for i in range(3)]
        weighted_diffusion+=mean_pair(mm(M,Bj),Bj)
    coefficients=(pressure,cubic,weighted_diffusion,mean_pair(G,G),meanprod(G[0][0],G[0][0]))
    f.need(coefficients==(-s.Rational(1,4),-s.Rational(5,8),s.Integer(9),s.Rational(423,8),s.Rational(23,4)),
           'the complete prepared-state pressure, strain and diffusion coefficients')
    source_square=eps**4*(coefficients[3]-coefficients[4]/4)/a**2
    production=-2*eps**3*(pressure+cubic)
    rate=production-2*nu*eps**2*weighted_diffusion-2*nu*source_square
    normalized=s.factor(rate.subs(a,eps))
    f.zero(normalized-eps**2*(7*eps/4-s.Rational(967,8)*nu),
           'the full memory/gradient rate keeps pressure and both diffusion costs')
    f.zero(normalized.subs(eps,80*nu)-122400*nu**3,
           'a strict positive-viscosity margin survives ordered physical transfer')
    paired=production-2*nu*eps**2*weighted_diffusion-nu*source_square
    f.zero(paired.subs(a,eps)-eps**2*(7*eps/4-s.Rational(1111,16)*nu),
           'the original paired bill retains its remaining source-square share')
    f.zero(sum(meanprod(u,u) for u in v)-6,'the fixed slow energy')
    f.zero(mean_pair(M,G)-s.Rational(13,2),'the prepared deficit is finite')
    for N in [3,7]:
        original=f.vadd(v,f.harmonic((0,0,N),(2,0,0),True))
        f.physical(original)
        f.zero(sum(meanprod(u,u) for u in original)-8,
               'the complete original pump and slow field share one finite energy')
        original_B=[[f.dx(original[i],j) for j in range(3)] for i in range(3)]
        cosine=f.harmonic((0,0,N),(1,0,0))[0]
        viscosity=s.Rational(2,7)
        for i in range(3):
            for j in range(3):
                actual=f.scale(2*viscosity/N**2,
                               f.add(*(f.times(original_B[i][l],original_B[j][l]) for l in range(3))))
                leading=f.scale(8*viscosity if i==j==0 else 0,f.times(cosine,cosine))
                cross=f.scale(4*viscosity/N,f.times(cosine,f.add(
                    f.dx(v[j],2) if i==0 else {},f.dx(v[i],2) if j==0 else {})))
                remainder=f.add(actual,f.scale(-1,leading),f.scale(-1,cross),
                                f.scale(-2*viscosity/N**2,G[i][j]))
                f.need(not remainder,
                       'every mode of the actual zero-start memory tangent matches the full layer expansion')
    return {'original_data':'a*sin(Nz)*e1+eps*v; memory starts at zero; fixed k=sqrt(3)*a^2/2',
            'actual_layer_limit':'at t_N=8log(N)/(nu*N^2): u_N->eps*v and C_N->(a^2/2)e1e1^T in C1',
            'actual_pressure_limit':'-2 integral (M_N B_N):P_N -> eps^3/2 >0',
            'failed_price':'an N-uniform LEFT pressure price by ||grad M||2*sqrt(Z)*D2 at fixed a,eps,nu,k and energy; higher original derivatives grow with N',
            'complete_prepared_rate':str(normalized),
            'positive_rate_example':'a=eps=80nu; Hprime -> 122400nu^3 >0 after ordered local smoothing, not claimed at raw t_N',
            'scope':'profile and Fourier algebra exact; actual initial-layer reachability and ordered full-rate transfer analytic; finite full-original history allowance remains OPEN'}


def global_pressure(u,sign):
    f.physical(u);_,p=f.source(u)
    B=[[f.dx(u[i],j) for j in range(3)] for i in range(3)];B2=mm(B,B);C=cofactor(B)
    P=[[f.dx(f.dx(p,i),j) for j in range(3)] for i in range(3)]
    for i in range(3):
        f.need(not f.add(*(f.dx(C[i][j],j) for j in range(3))),
               'the full spatial cofactor has zero row divergence')
    F=f.add(*(B2[i][i] for i in range(3)));p2=mean_pair(P,P)
    f.zero(mean_pair(P,C),'the constant-coefficient global Piola pressure work is zero')
    f.zero(mean_pair(P,B),'the full pressure Hessian annihilates the integrated gradient receiver')
    f.zero(mean_pair(P,B2)+p2/2,'the generalized Betchov pressure identity has its exact negative square')
    f.zero(p2-meanprod(F,F),'the canonical pressure Hessian and Laplacian have identical L2 norm')
    w=f.curl(u);z=mv(B,w);g=dot(w,z);gradp=[f.dx(p,j) for j in range(3)]
    gradg=[f.dx(g,j) for j in range(3)]
    scalar=f.add(*(f.times(P[i][j],C[i][j]) for i in range(3) for j in range(3)))
    weighted=meanprod(g,scalar);gradient_flux=inner(mv(C,gradg),gradp)
    f.zero(weighted+gradient_flux,'adaptive receiver work retains its full pressure-gradient flux')
    Cs=[[f.scale(s.Rational(1,2),f.add(C[i][j],C[j][i])) for j in range(3)] for i in range(3)]
    divCs=[f.add(*(f.dx(Cs[i][j],j) for j in range(3))) for i in range(3)]
    symflux=inner(mv(Cs,gradg),gradp);correction=meanprod(g,dot(divCs,gradp))
    f.zero(weighted+symflux+correction,'symmetrizing the cofactor retains an additional derivative correction')
    f.zero(correction+sign*s.Rational(39,131072),'the lost antisymmetric compatibility cost is nonzero on actual NS data')
    f.zero(weighted-sign*s.Rational(199,32768),'the two actual prepared phases have opposite nonzero weighted pressure work')
    f.zero(p2-s.Rational(579,2048),'the matching phases retain identical full pressure-Hessian energy')
    ell1=lambda poly:s.simplify(sum(s.sqrt(s.expand(c*s.conjugate(c))) for c in poly.values()))
    bound=ell1(dot(w,w))*ell1(g)*ell1(scalar);delta=2**14
    f.zero(bound-s.Rational(18028575,524288),'the regularized continuum error has an exact original Fourier bound')
    f.need(bound/delta<abs(weighted)/2,
           'at a fixed finite regularizer the continuum adaptive work has a strict nonzero sign')
    return {'phase':sign,'pressure_hessian_energy':str(p2),
        'P_B_squared':str(mean_pair(P,B2)),'weighted_g_cofactor_work':str(weighted),
        'gradient_flux':str(gradient_flux),'original_delta':delta,
        'symmetrized_gradient_flux':str(symflux),'symmetrization_correction':str(correction),
        'error_in_delta_times_regularized_work':str(bound/delta),
        'regularized_work_sign':sign}


def evaluate(poly,phase):
    return s.expand(sum(a*s.prod(phase[j]**k[j] for j in range(3)) for k,a in poly.items()))


def local_geometry(u,phase,delta):
    f.physical(u);_,p=f.source(u)
    B=s.Matrix(3,3,lambda i,j:evaluate(f.dx(u[i],j),phase));S=(B+B.T)/2;W=(B-B.T)/2
    dB=[s.Matrix(3,3,lambda i,j:evaluate(f.dx(f.dx(u[i],j),ell),phase)) for ell in range(3)]
    omega=curlmat(B);dw=s.Matrix.hstack(*(curlmat(q) for q in dB));zeta=B*omega
    gradp=s.Matrix([evaluate(f.dx(p,j),phase) for j in range(3)])
    P=s.Matrix(3,3,lambda i,j:evaluate(f.dx(f.dx(p,i),j),phase))
    C=B.cofactor_matrix();A=S*S-s.trace(S*S)*s.eye(3)/2;C0=A-S*W-W*S
    dC=[q.T*B.T+B.T*q.T-s.trace(B*q)*s.eye(3) for q in dB]
    divC=s.Matrix([sum(dC[j][i,j] for j in range(3)) for i in range(3)])
    for q in divC:f.zero(q,'the local jets satisfy spatial Piola compatibility')
    d=s.expand(omega.dot(omega)+delta);h=s.Matrix([omega.dot(dw[:,j]) for j in range(3)])
    g=s.expand(omega.dot(zeta));a=s.cancel(g/d)
    dz=[q*omega+B*dw[:,j] for j,q in enumerate(dB)]
    dg=s.Matrix([dw[:,j].dot(zeta)+omega.dot(dz[j]) for j in range(3)])
    da=(dg/d-2*g*h/d**2).applyfunc(s.cancel);v=zeta-a*omega;K=dw-omega*h.T/d
    dv=[dz[j]-da[j]*omega-a*dw[:,j] for j in range(3)];divv=sum(dv[j][j] for j in range(3))
    terms=[-4*a*pair(A,P),-4*(C0*da).dot(gradp),
        (a*s.trace(K)-pair(S,K)+omega.dot(curlmat(K))/2)*omega.dot(gradp),
        -2*v.dot(h)*omega.dot(gradp)/d,-(K*v).dot(gradp)]
    direct=zeta.dot(P*omega)
    fluxdiv=4*((C*da).dot(gradp)+a*pair(C,P)+a*divC.dot(gradp))
    fluxdiv+=divv*omega.dot(gradp)+(dw*v).dot(gradp)+v.dot(P*omega)
    f.zero(direct-sum(terms)-fluxdiv,'regularized direction reduction preserves the complete local interface divergence')
    return {'vorticity_squared':str(s.cancel(omega.dot(omega))),
        'direct_pressure_contraction':str(s.cancel(direct)),
        'geometry_without_flux':str(s.cancel(sum(terms))),
        'flux_divergence':str(s.cancel(fluxdiv))}


if __name__=='__main__':
    algebra();U=field(1);N,_=f.source(U)
    flows={sign:f.vadd(U,f.vscale(s.Rational(sign,4),N)) for sign in [-1,1]}
    phase=(s.Integer(1),(3+4*s.I)/5,s.I)
    local=local_geometry(f.vscale(-1,flows[-1]),phase,s.Rational(1,16))
    f.need(s.Rational(local['direct_pressure_contraction'])<0<s.Rational(local['geometry_without_flux']),
           'omitting interface divergence predicts the opposite pressure sign on actual data')
    cell=f.vadd(f.harmonic((0,1,0),(1,0,0),True),f.harmonic((1,0,0),(0,1,0),True))
    cell_source,_=f.source(cell)
    f.need(not any(cell_source),'the nodal fixture is an actual exact heat-decaying cell at every positive viscosity')
    node=local_geometry(cell,((3+4*s.I)/5,(3+4*s.I)/5,s.Integer(1)),s.Rational(1,16))
    f.zero(s.Rational(node['vorticity_squared']),'the regularized identity includes an actual vorticity node')
    print(json.dumps({'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'complete_gradient_creation':complete_gradient_creation(),
        'gradient_pressure_reflection':gradient_pressure_reflection(),
        'reached_memory_receiver':reached_memory_receiver(),
        'global_pressure':[global_pressure(flows[sign],sign) for sign in [-1,1]],
        'local_sign_reversal_if_flux_omitted':local,'actual_vorticity_node':node,
        'identity':'zeta.Hess(p)omega = geometric_work + div[4a cof(B)^T grad p + (zeta-a omega)(omega.grad p)]',
        'regularization':'a=(omega.Somega)/(|omega|²+delta), delta>0 fixed originally',
        'scope':'exact spatial constraints and analytic actual local unforced NS transfer at every positive viscosity',
        'unpaid':'the signed geometric flux and mixed diffusion over arbitrary compatible histories; moving a derivative gives no net critical gain',
        'global_status':'arbitrary-data original-history continuation bound on R3/T3 remains OPEN'},indent=2,sort_keys=True))
