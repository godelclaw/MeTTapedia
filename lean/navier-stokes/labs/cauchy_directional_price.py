"""Exact directional Cauchy-gap algebra and actual unforced NS seam jets.

The stochastic PDE comparison and short-time transfer are analytic.
No original-data arbitrary-history payment or new Lean theorem is proved.
"""
import json
import sympy as s
import mixed_parent_action as f
from cauchy_reaveraging import at, jac_at


def directional_algebra():
    c,r,p,l,m,n,n2,a,b,d,tx,ty,beta=s.symbols('c r p l m n n2 a b d tx ty beta',real=True)
    alpha=-a-b
    S=s.Matrix([[a,d,tx],[d,b,ty],[tx,ty,alpha]])
    T=s.Matrix([[l,m,n],[m,c-p-l,n2],[n,n2,p]])
    m2=T[1,2]
    reaction=s.trace(S*T)-alpha*r
    defect=(beta-a)*l-2*d*m+(beta-b)*(c-p-l)
    exact=beta*(c-r)+(alpha-beta)*(p-r)+2*(tx*n+ty*m2)-defect
    f.zero(reaction-exact,'the complete joint directional reaction retains transverse covariance and turning')
    q,x=s.symbols('q x',real=True)
    f.zero((1-q*q)**2/4-(x-q*q)*(1-x)-(x-(1+q*q)/2)**2,
           'weighted covariance gives the sharper turning price (1+q)|Pi S xi| times gap')
    f.zero((p-r)+(r-r*r/c)-(p-r*r/c),
           'positive transverse-minus-aligned strain uses the full covariance lower bound')
    # For a negative unit-vector projection v, v^2-v <= -2v.
    v=s.symbols('v',real=True)
    f.zero((-2*v)-(v*v-v)+v*(1+v),
           'the opposite-projection loss has its full factor two')
    return {'joint_exact_reaction':'R=beta g+(alpha-beta)(p-r)+2 tau.m-[(beta Pi-Pi S Pi):L]',
            'definitions':'r=|omega|, c=E|z|, g=c-r, q=r/c, xi=omega/r, alpha=xi.Sxi, beta=max eig(Pi S Pi on xi-perp), tau=Pi Sxi',
            'positive_tail':'Aminus=E(-xi.z)_+, 0<=2 Aminus<=g',
            'universal_bound':'R <= [beta+q(beta-alpha)_+ +(1+q)|tau|]g+2(alpha-beta)_+ Aminus',
            'aligned_largest_eigenvector':'R <= lambda2 g+2(lambda1-lambda2) Aminus',
            'no_opposite_histories':'if Aminus=0 and xi is a top strain eigenvector, R<=lambda2 g',
            'scope':'pointwise nonperturbative algebra for every integrable joint vector law with nonzero mean; not an invariant-sector or original-data history bound'}


def complete_seam_hessian():
    x,y,z=s.symbols('x y z',real=True);r,nu=s.symbols('r nu',positive=True)
    v=s.Matrix([x,y,z]);mag=s.sqrt(v.dot(v));F=v*v.T/mag
    G=s.Matrix(3,3,s.symbols('g0:9',real=True));Q=G*G.T
    atseed={x:0,y:0,z:r};xi=s.Matrix([0,0,1]);Pi=s.eye(3)-xi*xi.T
    full=s.Matrix(3,3,lambda i,j:sum(s.diff(F[i,j],v[k],v[ell]).subs(atseed)*Q[k,ell]
                                  for k in range(3) for ell in range(3)))
    expected=(2*Pi*Q*Pi-s.trace(Pi*Q)*xi*xi.T)/r
    for value in full-expected:f.zero(value,'the entire vector-norm tensor Hessian retains its aligned subtraction')
    hnorm=s.hessian(mag,list(v)).subs(atseed)
    f.zero(s.trace(hnorm*Q)-s.trace(Pi*Q)/r,'the seam gap starts with the full transverse Kato cost')
    a,b,d,tx,ty=s.symbols('a b d tx ty',real=True)
    S=s.Matrix([[a,d,tx],[d,b,ty],[tx,ty,-a-b]])
    rate=nu*s.trace(S*full)
    target=nu/r*(2*s.trace(S*Pi*Q*Pi)-(-a-b)*s.trace(Pi*Q))
    f.zero(rate-target,'the complete first reaction rate uses the same transverse covariance as the actual cancellation source')
    eps=s.symbols('eps',positive=True)
    Feps=v*v.T/s.sqrt(v.dot(v)+eps*eps)
    transverse=s.Matrix(3,3,lambda i,j:s.diff(Feps[i,j],x,2).subs(atseed))
    f.zero(s.trace(s.diag(a,-a,0)*transverse)-2*a/s.sqrt(r*r+eps*eps),
           'the actual transverse reaction remains strictly positive with every full nodal regularizer')
    f.zero(s.trace(s.diag(-a,-a,2*a)*transverse)+2*a*(1/s.sqrt(r*r+eps*eps)+r*r/(r*r+eps*eps)**s.Rational(3,2)),
           'the axial sign is also retained by the complete regularized Hessian')
    return {'gap_first_rate':'nu tr(Pi grad omega0 grad omega0^T)/|omega0|',
            'reaction_first_rate':'nu/|omega0| [2 S0:Pi Q Pi-alpha0 tr(Pi Q)]',
            'Q':'grad omega0 grad omega0^T, retaining every physical derivative',
            'scope':'actual common-noise Cauchy seam, locally where omega0!=0; pressure and geometry remain evolving'}


def necessary_terms():
    a=s.symbols('a',positive=True);xi=s.Matrix([0,0,1])
    e3=xi;e1=s.Matrix([1,0,0]);half=s.Rational(1,2)
    def moments(S,law):
        c=sum(weight*s.sqrt(v.dot(v)) for weight,v in law)
        mean=sum((weight*v for weight,v in law),s.zeros(3,1))
        for value in mean-mean[2]*xi:f.zero(value,'the same physical direction is used for all joint moments')
        T=sum((weight*v*v.T/s.sqrt(v.dot(v)) for weight,v in law),s.zeros(3))
        return s.simplify(s.trace(S*T)-S[2,2]*mean[2]),s.simplify(c-mean[2])
    R,gap=moments(s.diag(-a,-a,2*a),[(half,e3),(half/2,e1),(half/2,-e1)])
    f.zero(R+a*gap,'the middle-eigenvalue coefficient is attained without opposite projections')
    R,gap=moments(s.diag(-a/2,-a/2,a),[(s.Rational(3,4),e3),(s.Rational(1,4),-e3)])
    f.zero(R+a*gap/2-2*(a+a/2)/4,'the opposite-projection term has its exact sharp factor two')
    f.need(R>0,'removing opposite histories would give a false free contraction')
    R,gap=moments(s.diag(a,-a,0),[(half,s.Matrix([s.Rational(3,5),0,s.Rational(4,5)])),
                                              (half,s.Matrix([-s.Rational(3,5),0,s.Rational(4,5)]))])
    f.zero(R-s.Rational(9,25)*a,'transverse expansion can saturate its full coefficient')
    f.zero(R-a*(1+s.Rational(4,5))*gap,'the q-dependent transverse coefficient cannot be discarded')
    S=s.Matrix([[0,0,a],[0,0,0],[a,0,0]])
    R,gap=moments(S,[(s.Rational(4,7),s.Matrix([s.Rational(3,5),0,s.Rational(4,5)])),
                    (s.Rational(3,7),s.Matrix([-s.Rational(4,5),0,s.Rational(3,5)]))])
    f.zero(R-s.Rational(24,175)*a,'the same joint law retains a positive direction-turning contribution')
    positive,negative=s.symbols('positive negative',positive=True)
    f.zero((positive+negative)-(positive-negative)-2*negative,
           'collinear opposite vectors have maximal relative cancellation even when the negative tail is tiny')
    return {'classification':'finite probability algebra fixtures, not asserted NS realizations',
            'necessary_terms':['transverse expansion','shared direction turning','opposite-projection covariance'],
            'actual_shear_calibration':'the exact decaying shear has g=2 Aminus wherever physical vorticity is nonzero, even at exponentially small startup tails',
            'warning':'opposite stochastic contributions can supply physical viscous cancellation; a positive auxiliary price is not a physical blowup mechanism'}


def actual_parent_pair():
    a,r,g,nu=s.symbols('a r g nu',positive=True)
    rows=[];mode_energies=[]
    for name,d1,d2 in [('axial_stretch',-a,-a),('transverse_stretch',a,-a)]:
        u=f.vadd(f.vscale(d1/2,f.harmonic((1,0,1),(1,0,-1),True)),
                 f.vscale(d1/2,f.harmonic((1,0,-1),(1,0,1),True)),
                 f.vscale(d2/2,f.harmonic((0,1,1),(0,1,-1),True)),
                 f.vscale(d2/2,f.harmonic((0,1,-1),(0,1,1),True)),
                 f.vscale(-r/2,f.harmonic((0,1,0),(1,0,0),True)),
                 f.vscale(r/2,f.harmonic((1,0,0),(0,1,0),True)),
                 f.vscale(-g,f.harmonic((0,1,0),(0,0,1))))
        f.physical(u);N,pressure=f.source(u);f.physical(N)
        f.need(any(N) and bool(pressure),'the complete coupled NS source and its canonical pressure are nonzero')
        B=jac_at(u);S=(B+B.T)/2;omega=f.curl(u);w=at(omega);G=jac_at(omega)
        expectedB=s.Matrix([[d1,-r/2,0],[r/2,d2,0],[0,0,-d1-d2]])
        for value in B-expectedB:f.zero(value,'the physical strain and local rotation are independently retained')
        for value in w-s.Matrix([0,0,r]):f.zero(value,'both actual flows have the same initial local vorticity')
        GG=s.zeros(3);GG[0,1]=g
        for value in G-GG:f.zero(value,'both actual flows have the same local vorticity gradient')
        lap=[{k:-sum(q*q for q in k)*v for k,v in field.items()} for field in u]
        ut=f.vadd(f.vscale(nu,lap),N);wt=at(f.curl(ut))
        f.zero(wt[2]-(-d1-d2-nu)*r,'the full physical vorticity rate includes viscosity and nonlinear evolution')
        Q=G*G.T;Pi=s.diag(1,1,0);alpha=-d1-d2
        gap=nu*g*g/r
        reaction=s.simplify(nu/r*(2*s.trace(S*Pi*Q*Pi)-alpha*s.trace(Pi*Q)))
        f.zero(reaction-(3*d1+d2)*gap,'the complete actual gap-reaction coefficient retains its sign')
        f.zero(f.energy(u)-(a*a+r*r/4+g*g/2),'the two fully 3D data have exactly equal kinetic energy')
        f.zero(f.energy(u,1)-(2*a*a+r*r/4+g*g/2),'the two fully 3D data have exactly equal enstrophy')
        inputs=set().union(*u);outputs=set().union(*N)
        mode_energies.append({k:s.simplify(sum(field.get(k,0)*s.conjugate(field.get(k,0)) for field in u)) for k in inputs})
        f.need(bool(outputs-inputs),'new modes are generated and are not discarded')
        f.need(s.Matrix(list(inputs)).rank()==3,'the datum has no fixed direction of spatial translation invariance')
        rows.append({'case':name,'strain_diagonal_at_origin':list(map(str,[d1,d2,alpha])),
                     'physical_magnitude_first_rate':str(s.simplify(wt[2])),
                     'gap_first_rate':str(gap),'reaction_first_rate':str(reaction),
                     'gap_minus_scalar_Kato_payment_second_coefficient':str(s.simplify(reaction/2)),
                     'canonical_pressure_modes':len(pressure),'full_source_modes':len(outputs),
                     'new_generated_modes':len(outputs-inputs)})
    f.need(mode_energies[0].keys()==mode_energies[1].keys(),'both actual data have the same full Fourier support')
    for k in mode_energies[0]:
        f.zero(mode_energies[0][k]-mode_energies[1][k],
               'every scalar quadratic Fourier weight agrees while the joint physical reaction changes sign')
    return {'datum':'(d1 sinx cosz-r siny/2, d2 siny cosz+r sinx/2, -(d1 cosx+d2 cosy)sinz-gcosy)',
            'same_initial_energy':'a²+r²/4+g²/2','same_initial_enstrophy':'2a²+r²/4+g²/2',
            'same_scalar_spectral_data':'each Fourier-mode vector energy, hence every scalar quadratic Fourier-weighted norm',
            'rows':rows,
            'actual_scope':'fully 3D real mean-zero unforced smooth periodic local NS at every finite a,r,g,nu>0; all modes and canonical pressure retained',
            'comparison':'for a>nu/2 axial flow initially amplifies physical vorticity but depletes the gap reaction; transverse flow initially damps physical vorticity but amplifies that reaction',
            'failure':'free scalar advection-diffusion propagation of the paid local Kato source fails; full original-data allowances remain possible',
            'not_claimed':'a sign-invariant geometry, arbitrary-horizon family payment, or an NS blowup'}


if __name__=='__main__':
    print(json.dumps({'directional_price':directional_algebra(),'seam':complete_seam_hessian(),
                      'necessary_terms':necessary_terms(),'actual_NS':actual_parent_pair(),
                      'status':'exact joint directional estimate; original-data signed-history payment OPEN'},indent=2,sort_keys=True))
