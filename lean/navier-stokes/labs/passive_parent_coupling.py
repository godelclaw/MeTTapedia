"""Original-data coefficients absorb the complete passive-parent coupling.

The all-prefix norm estimates and PDE integration are analytic, not Lean
proofs. The generated component's self-pressure history remains unpaid.
"""
import hashlib
import json
from pathlib import Path
import sympy as s
import passive_projection_return as p

f,Q=p.f,p.Q


def need(ok,label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value,label):
    need(s.simplify(s.expand(value))==0,label)


def tensor_fixture(sign):
    U=p.vsum(p.sine((0,1,0),(1,0,0)),p.sine((0,0,1),(0,1,0)),p.sine((1,0,0),(0,0,1)))
    u=p.scale(Q(sign),p.vsum(U,p.scale(Q(1)/4,p.source(U))))
    H=p.vsum(U,p.sine((1,0,0),(1,0,0)))
    a=p.project(H);b=p.vsum(H,p.scale(Q(-1),a));Z=p.vsum(u,p.scale(Q(-1),a))
    p.physical(u);p.physical(a);p.physical(Z)
    T=[[f.add(f.mul(b[i],u[j]),f.scale(Q(-1),f.mul(Z[i],a[j]))) for j in range(3)] for i in range(3)]
    divT=[f.add(*(f.diff(T[i][j],j) for j in range(3))) for i in range(3)]
    B=f.jac(u)
    Bt_b=[f.add(*(f.mul(B[j][i],b[j]) for j in range(3))) for i in range(3)]
    R=p.scale(Q(-1),p.project(p.vsum(p.adv(a,Z),Bt_b)))
    p.equal(R,p.project(divT),'the entire parent source is the divergence of its joint tensor')
    p.equal(p.project(b),[{},{},{}],'the passive complement is a genuine gradient')
    speed=f.dot(Z,Z);w=[f.mul(speed,z) for z in Z];Pw=p.project(w)
    work=4*p.inner(w,R)
    flux=-4*sum((p.meanprod(f.diff(Pw[i],j),T[i][j]) for i in range(3) for j in range(3)),f.ZERO)
    unprojected=-4*sum((p.meanprod(f.diff(w[i],j),T[i][j]) for i in range(3) for j in range(3)),f.ZERO)
    need(work==flux,'the full parent work retains the projected nonlinear receiver')
    need(not work.y and not unprojected.y,'all fixture work is real')
    return {'phase':sign,'parent_work':str(work.x),'projected_flux':str(flux.x),
            'omitted_projection_error':str((unprojected-work).x),
            'scope':'operator fixture; auxiliary H is not asserted reached'}


def scalar_checks():
    r=s.symbols('r',nonnegative=True)
    polynomial=11*r**16-16*r**11+5
    quotient,remainder=s.div(polynomial,(r-1)**2)
    zero(remainder,'weighted Young polynomial has its exact double zero')
    need(all(c>=0 for c in s.Poly(quotient,r).all_coeffs()),
         'weighted Young has a nonnegative polynomial remainder')
    zero(polynomial-(r-1)**2*quotient,'the complete weighted Young certificate')
    need(s.Rational(1,8)==s.Rational(1,4)/4+s.Rational(3,4)/12,
         'speed interpolation uses one quarter L4 and three quarters L12')
    need(s.Rational(3,4)==s.Rational(1,4)+s.Rational(1,2),
         'the differentiated receiver has Holder exponents 4 and 2')
    need(s.Rational(1,4)==s.Rational(1,8)+s.Rational(1,8),
         'the complete parent tensor has L8 by L8 control')
    need(s.Rational(11,16)*2==s.Rational(11,8)
         and s.Rational(5,16)*s.Rational(16,5)==1,
         'weighted Young retains the complete diffusion and production powers')
    nu,T,X,Y,z,C,L=s.symbols('nu T X Y z C L',positive=True)
    a2=C*L*z*z;a3=C*L*L*z
    for a in (a2,a3):
        zero(nu*X*X/2+a*a/(2*nu)-a*X-(nu*X-a)**2/(2*nu),
             'each remaining parent term has a full diffusion square')
    zero(nu*(4*X*X+8*Y*Y)/2-s.Rational(43,32)*nu*X*X
         -nu*(s.Rational(21,32)*X*X+4*Y*Y),
         'all three absorptions fit inside half the complete quartic diffusion')
    A=C*C*L**4/(2*nu)
    zero(z**4/(2*T)+T*A*A/2-A*z*z-(z*z-T*A)**2/(2*T),
         'the source allowance uses the prescribed original horizon')
    zero(T*A*A/2-T*C**4*L**8/(8*nu*nu),'the initial source allowance is explicit')

    t=s.symbols('t',real=True);lam,source,horizon=s.symbols('lam source horizon',positive=True)
    F=s.Function('F')(t);D=s.Function('D')(t);G=s.Function('G')(t);W=s.Function('W')(t)
    bank=source*(s.exp(-lam*t)-s.exp(-lam*horizon))/lam
    stock=s.exp(-lam*t)*F+bank
    expr=(s.diff(stock,t)+nu*s.exp(-lam*t)*D/2-s.exp(-lam*t)*G)
    expr=expr.subs(s.diff(F,t),G+W-nu*D)
    zero(expr-s.exp(-lam*t)*(W-nu*D/2-lam*F-source),
         'the physical balance and fixed discount preserve the complete self-pressure')
    start,join,end=s.symbols('start join end',real=True)
    B=lambda time:bank.subs(t,time)
    zero((B(start)-B(join))+(B(join)-B(end))-(B(start)-B(end)),
         'compatible segments spend the same original remaining source allowance')
    return {'weighted_Young_quotient':str(quotient),
            'diffusion_share':'1/2',
            'growth_rate':'(5/16)(2/nu)^(11/5)(C L)^(16/5)+C^2 L^2/(2nu)+1/(2T)',
            'source_allowance_rate':'T C^4 L^8/(8nu^2)',
            'carried_bank':'source/lam [exp(-lam t)-exp(-lam T)]',
            'remaining_input':'an original weighted signed bound for G(Z), with diffusion fraction below 1/2',
            'critical_power_gain':'none; the generated self-NS term is retained'}


def main():
    fixtures=[tensor_fixture(sign) for sign in (-1,1)]
    need(any(s.Rational(row['omitted_projection_error'])!=0 for row in fixtures),
         'the exact test detects loss of the nonlinear receiver projection')
    dependencies={Path(module.__file__).name:hashlib.sha256(Path(module.__file__).read_bytes()).hexdigest()
                  for module in (p,f)}
    print(json.dumps({'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'dependencies_sha256':dependencies,'fixtures':fixtures,'scalar_checks':scalar_checks(),
        'physical_scope':'analytic all-prefix passive-parent coupling estimate for actual unforced R3/T3 NS',
        'hypotheses':'positive viscosity and prescribed horizon; original u0 in L8; valid domain Leray and scalar Sobolev constants',
        'unpaid':'the complete generated self-pressure history G(Z)',
        'new_Lean_theorem':False,'arbitrary_data_continuation_bound':False},indent=2,sort_keys=True),flush=True)


if __name__=='__main__':
    main()
