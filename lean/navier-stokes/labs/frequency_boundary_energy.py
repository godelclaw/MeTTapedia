"""Exact inputs to an initial-tail energy-flux audit on actual NS data.

Finite identities do not certify continuum histories, the cited PDE
constructions or the still unpaid quartic pressure estimate.
"""
import json
from fractions import Fraction as Q
import sympy as s
import pressure_gram_growth as pg

q=pg.q
f=q.f


def need(ok,message):
    if not ok:
        raise ArithmeticError(message)


def cut(v,radius2,high=False):
    return [{k:a for k,a in row.items()
             if (sum(j*j for j in k)>radius2)==high} for row in v]


def pairing(u,v):
    return sum(q.pair(a,b) for a,b in zip(u,v))


def main():
    u=pg.datum();q.physical(u)
    p=q.pressure(u);N=q.source(u,p);H=[f.lap(a) for a in u]
    e=f.dot(u,u)
    G=4*q.pair(p,f.adv(u,e))
    D=-4*q.pair(e,f.dot(u,H))
    need(G==40 and D==Q(3081,2),'full signed pressure and diffusion')
    need(4*q.pair(e,f.dot(u,N))==G,'actual full momentum gives the same quartic rate')
    need(pairing(u,N)==0,'all nonlinear kinetic work cancels')
    need(pairing(u,H)==-Q(45,2),'actual nonzero field loses kinetic energy')
    cuts=[]
    for radius2 in [Q(1,2),Q(1),Q(2),Q(4),Q(9)]:
        lo,hi=cut(u,radius2),cut(u,radius2,True)
        need(pairing(lo,hi)==0,'the frequency boundary is an orthogonal projection')
        need(pairing(lo,lo)+pairing(hi,hi)==Q(27,2),'the complete original energy is retained')
        inverse=pairing(lo,N)
        need(inverse==-pairing(hi,N),'both sides observe the same signed transfer')
        need(pairing(lo,f.grad(p))==0,'the actual pressure cancels in this L2 observation')
        cuts.append({'N_squared':str(radius2),'low_E0':str(pairing(lo,lo)),
                     'high_E0':str(pairing(hi,hi)),'inverse_flux_at_zero':str(inverse)})
    need(all(not a for a in cut(u,Q(4),True)),'the original tail above N=2 is empty')
    high_source=cut(N,Q(4),True)
    born=pairing(high_source,high_source)
    need(born==Q(97,4),'the full nonlinear equation creates the quoted high-frequency source')
    need(pairing(high_source,cut(H,Q(4),True))==0,
         'viscosity does not add an initially unsupported Fourier frequency')
    # At this EMPTY original tail, E_high''(0)=2*born, so inverse_flux'(0)=-born.
    # The analytic time transfer keeps the full infinite-mode NS evolution.
    amplitude,nu=Q(128),Q(1)
    excess=amplitude**4*(amplitude*G-nu*D)
    need(excess==960864714752,'the quoted positive quartic excess needs no original high-frequency tail')

    t,rate,visc=s.symbols('t rate visc',nonnegative=True)
    EL=s.Function('EL')(t);EH=s.Function('EH')(t)
    DL=s.Function('DL')(t);DH=s.Function('DH')(t)
    flux=s.Function('inverse_flux')(t);source=s.Function('source')(t)
    phi=s.exp(-rate*t)
    low=s.diff(phi*EL/2,t)+visc*phi*DL+rate*phi*EL/2-phi*flux
    high=s.diff(phi*EH/2,t)+visc*phi*DH+rate*phi*EH/2+phi*flux
    need(s.simplify(low.subs(s.diff(EL,t),2*flux-2*visc*DL))==0,
         'the low discounted bank retains all aging and viscosity terms')
    need(s.simplify(high.subs(s.diff(EH,t),-2*flux-2*visc*DH))==0,
         'the high discounted bank has the opposite transfer sign')
    forced=high.subs(s.diff(EH,t),-2*flux-2*visc*DH+2*source)
    need(s.simplify(forced-phi*source)==0,
         'a generated remainder retains its actual internally generated source')
    # Reassign the SAME full actual datum at a changing cut, in both directions.
    jumps=[]
    for before,after in [(Q(1),Q(4)),(Q(4),Q(1))]:
        lb,hb=cut(u,before),cut(u,before,True)
        la,ha=cut(u,after),cut(u,after,True)
        jump_high=pairing(ha,ha)-pairing(hb,hb)
        jump_low=pairing(la,la)-pairing(lb,lb)
        need(jump_high==-jump_low and jump_high!=0,
             'a real cut seam has opposite nonzero energy reassignment')
        jumps.append(str(jump_high))
    need(jumps==['-9','9'],'both seam directions keep their actual original energy')

    # Two-channel model checks are only algebra of the explicitly modified equation.
    y,z,eta,mu=s.symbols('y z eta mu',real=True)
    dy=-mu*z*z-eta*mu*y*z
    dz=mu*y*z+eta*mu*y*y
    need(s.expand(y*dy+z*dz)==0,'the model two-shell interaction conserves energy')
    need(dz.subs(z,0)==eta*mu*y*y,'a second channel creates a child from zero')
    # No model blowup theorem is inferred from these finite identities.
    print(json.dumps({'NS_datum':'PGM, full real three-dimensional periodic field',
       'original_E_Z_G4_D4':['27/2','45/2',str(G),str(D)],
       'cuts':cuts,'born_high_source_norm2':str(born),
       'at_amplitude_128_nu1_G4_minus_nu_D4':str(excess),
       'inverse_flux_derivative_at_empty_tail':'-amplitude^4*'+str(born),
       'discounted_net_inverse_bound':'-E_low(0)/2 <= int phi*inverse_flux <= E_high(0)/2',
       'positive_flux_variation_paid_by_this_argument':False,
       'actual_cut_high_energy_jumps':jumps,
       'Z_source_may_be_dropped':False,'quartic_history_paid':False,
       'incoming_infinite_energy_exclusion':'analytic from original prefix energy, not certified here',
       'new_Lean':False,'model_blowup_certified_here':False},indent=2,sort_keys=True))


if __name__=='__main__':
    main()
