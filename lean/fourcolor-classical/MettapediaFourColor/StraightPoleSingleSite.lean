import MettapediaFourColor.StraightPoleOneBare

/-!
# Two adjacent single positions at a large vertex would share a pentagon neighbour
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

def SingleSite (G : SimpleGraph W) [G.LocallyFinite] (a z : W) :=
  ∃ p, BareFive G p ∧ G.Adj z p ∧
    ∀ y, G.Adj z y → G.Adj y a → ¬G.Adj y p

include geo in
theorem no_next_single (cov : Covered G) (free : NoTriangle G)
    {a z t : W} (high : 7 ≤ G.degree a) (az : G.Adj a z) (at' : G.Adj a t)
    (zt : G.Adj z t) (u : SingleSite G a z) (s : SingleSite G a t) : False := by
  obtain ⟨p,hp,zp,l⟩ := u
  obtain ⟨q,hq,tq,r⟩ := s
  have ap : a ≠ p := by intro e; have := hp.1; rw [e] at high; omega
  have aq : a ≠ q := by intro e; have := hq.1; rw [e] at high; omega
  have dz := bare_hex geo cov hp.1 hp.2 zp.symm
  have dt := bare_hex geo cov hq.1 hq.2 tq.symm
  obtain ⟨_,⟨y,zy,ty,off⟩,f⟩ := diameter_site geo dz.le az ap zp
    (fun e => hp.2 ⟨_,e.symm,high⟩) (fun u au zu => l _ zu au.symm) at' zt
  have yq := (diameter_site geo dt.le at' aq tq
    (fun e => hq.2 ⟨_,e.symm,high⟩) (fun u au tu => r _ tu au.symm) az zt.symm).2.2 y ty zy off
  have eq := one_bare geo cov free hp hq (f y zy ty off) yq
  exact l _ zt at'.symm (eq.symm ▸ tq)

end
end FourColor.Augment.Local.Straight.Surround
