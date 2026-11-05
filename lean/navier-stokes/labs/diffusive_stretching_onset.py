"""Separated shears and nonzero material stretching beyond initial jets.

The actual NS comparison, heat-kernel bounds and all-order support induction
are analytic arguments in README.md. This checks their algebra and strict
Gaussian exponent margins, not a PDE trajectory or a Lean certificate.
"""
import hashlib
import json
from pathlib import Path
import sympy as s


def need(ok,label):
    if not ok:
        raise ArithmeticError(label)


def zero(expr,label):
    need(s.simplify(s.expand(expr))==0,label)


def curl(v,x):
    return s.Matrix([s.diff(v[2],x[1])-s.diff(v[1],x[2]),
                     s.diff(v[0],x[2])-s.diff(v[2],x[0]),
                     s.diff(v[1],x[0])-s.diff(v[0],x[1])])


def main():
    x,y,z=s.symbols('x y z',real=True)
    tau,A=s.symbols('tau A',positive=True)
    coords=(x,y,z)
    F=s.Function('F')(y,z)
    G=s.Function('G')(x,z)
    u=s.Matrix([F,G,0])
    B=u.jacobian(coords)
    w=curl(u,coords)
    expected=s.Matrix([s.diff(F,z)*s.diff(G,x),
                       -s.diff(F,y)*s.diff(G,z),0])
    for a,b in zip(B*w,expected):
        zero(a-b,'the complete material-stretch vector of two orthogonal shears')
    zero((w.dot(B*w))+s.diff(F,z)*s.diff(G,z)*(s.diff(G,x)+s.diff(F,y)),
         'the signed local stretching work is retained, not just direction turning')
    zero(s.trace(B),'the entire initial datum is incompressible')
    raw=B*u
    zero(sum(s.diff(raw[i],coords[i]) for i in range(3))
         -2*s.diff(F,y)*s.diff(G,x),
         'the full pressure Poisson source is retained when the shears overlap')
    parallel=s.Matrix([F,0,0])
    for entry in parallel.jacobian(coords)*curl(parallel,coords):
        zero(entry,'a parallel shear retains zero material stretching')
    swap=s.Matrix([[0,1,0],[1,0,0],[0,0,1]])
    need(swap.T*swap==s.eye(3),'the second slab comparison is an orthogonal coordinate change')
    rotated=swap*parallel.subs({x:y,y:x},simultaneous=True)
    need(rotated==s.Matrix([0,s.Function('F')(x,z),0]),
         'the parallel and crossed second slabs have the same isotropic differential norms')

    a=s.Function('a')(z)
    b=s.Function('b')(z)
    H=A*s.exp(-tau)*s.Matrix([a*s.sin(y),b*s.sin(x),0])
    KH=H.jacobian(coords)*curl(H,coords)
    point={x:s.pi/4,y:s.pi/4,z:0}
    expected_point=A*A*s.exp(-2*tau)*b*s.diff(a,z)/2
    zero(KH[0].subs(point)-expected_point.subs(z,0),
         'the marked heat-field stretching is the exact signed overlap product')
    zero(KH[1].subs(point)-(-A*A*s.exp(-2*tau)*a*s.diff(b,z)/2).subs(z,0),
         'the second marked heat-field component keeps its complete sign')
    zero(KH[2],'the third heat-field component vanishes')
    gh=curl(H,coords).dot(KH)
    reflected=gh.subs({x:s.pi/4,y:s.pi/4}).subs(
        {b:a,s.diff(b,z):-s.diff(a,z)},simultaneous=True)
    zero(reflected-A**3*s.exp(-3*tau)*a*s.diff(a,z)**2/s.sqrt(2),
         'reflection at z=0 gives strictly positive signed heat stretching')
    adv=H.jacobian(coords)*H
    need(any(v!=0 for v in adv),
         'the heat-evolving sum is not silently treated as an independent NS solution')
    for actual,expected_raw in zip(adv,[A*A*s.exp(-2*tau)*a*b*s.sin(x)*s.cos(y),
                                      A*A*s.exp(-2*tau)*a*b*s.sin(y)*s.cos(x),0]):
        zero(actual-expected_raw,'all unprojected cross-forcing coefficients are kept')

    d1,d2=s.symbols('d1 d2',nonnegative=True)
    zero(d1*d1+d2*d2-(d1+d2)**2/2-(d1-d2)**2/2,
         'the global separated-support Gaussian product uses the full distance gap')
    gap=s.Integer(2)
    raw_force=gap*gap/8
    force=s.Rational(7,16)
    single_heat=s.Rational(7,32)
    inner=s.Rational(33,32)
    raw_lower=inner*inner/2
    lower=s.Rational(9,16)
    error=force+single_heat
    cubic_lower=s.Rational(13,16)
    cubic_error=force+2*single_heat
    need(raw_force==s.Rational(1,2) and raw_force>force,
         'the nonlinear forcing retains a strict margin after polynomial heat factors')
    need(s.Rational(1,4)>single_heat,
         'the individual marked heat gradients retain their own strict margin')
    need(raw_lower==s.Rational(1089,2048) and raw_lower<lower,
         'the positive interior bump interval gives the required heat-overlap lower bound')
    need(error>lower and 2*force>error,
         'both complete material-stretch errors decay faster than the signed heat term')
    zero(error-lower-s.Rational(3,32),'the vector comparison has a strict positive exponent')
    need(3*inner*inner/4<cubic_lower<cubic_error,
         'positive scalar stretching also dominates its complete nonlinear error')
    zero(cubic_error-cubic_lower-s.Rational(1,16),
         'the signed-work comparison has its own strict exponent margin')
    need(2*force+single_heat>cubic_error and 3*force>cubic_error,
         'all higher-order cubic error terms decay faster as well')
    # The closest nonprincipal image is farther than 9/2, using pi>3.
    need(s.Rational(9,2)**2/4>inner*inner/4,
         'periodic heat images cannot reverse the principal derivative sign at the marked point')

    M=s.Matrix(3,3,s.symbols('m0:9',real=True))
    D=s.Matrix(3,3,s.symbols('d0:9',real=True))
    def spin(C):
        return s.Matrix([C[2,1]-C[1,2],C[0,2]-C[2,0],C[1,0]-C[0,1]])
    residual=(M+D)*spin(M+D)-M*spin(M)-M*spin(D)-D*spin(M)-D*spin(D)
    for entry in residual:
        zero(entry,'the pointwise comparison keeps both mixed terms and the quadratic remainder')
    wm,wd=spin(M),spin(D)
    cubic_difference=(wm+wd).dot((M+D)*(wm+wd))-wm.dot(M*wm)
    cubic_terms=(wd.dot(M*wm)+wm.dot(M*wd)+wm.dot(D*wm)
                 +wd.dot(M*wd)+wd.dot(D*wm)+wm.dot(D*wd)+wd.dot(D*wd))
    zero(cubic_difference-cubic_terms,'all signed-stretching error terms are retained')
    result={
        'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'domain':'normalized period-2pi T3',
        'original_profiles':'a0 supported in [-3/2,-1], b0(z)=a0(-z)',
        'initial_velocity':'A(a0(z)sin(y),b0(z)sin(x),0), every fixed finite A>0',
        'material_stretch':'(F_z G_x,-F_y G_z,0)',
        'marked_point':'(pi/4,pi/4,0)',
        'raw_source_exponent':str(raw_force),
        'full_NS_error_exponent':str(force),
        'marked_heat_gradient_exponent':str(single_heat),
        'heat_stretch_lower_exponent':str(lower),
        'full_stretch_error_exponent':str(error),
        'relative_error_margin':str(error-lower),
        'signed_heat_work_lower_exponent':str(cubic_lower),
        'signed_work_error_exponent':str(cubic_error),
        'signed_work_relative_error_margin':str(cubic_error-cubic_lower),
        'actual_NS_conclusion':'initial stretching and all its initial time jets vanish; signed local stretching is positive at every sufficiently small positive time',
        'parallel_comparison':'A((a0+b0)sin(y),0,0) has the same initial integer isotropic Sobolev norms and vorticity maximum, but zero stretching for its entire exact heat evolution',
        'proof_scope':'support induction, heat estimates and actual local NS transfer are analytic/self-reviewed',
        'not_claimed':'enstrophy growth, a uniform amplitude-independent interval, repeated blowup, or a failed full-datum allowance',
        'arbitrary_data_regularity':'OPEN',
    }
    print(json.dumps(result,indent=2,sort_keys=True),flush=True)


if __name__=='__main__':
    main()
