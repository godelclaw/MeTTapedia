import MettapediaFourColor.StraightPoleSharedSides

/-!
# Every shared site has an empty neighbour and excludes adjacent singles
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

variable {a z t : W} (cov : Covered G) (free : NoTriangle G)
    (ha : 7 ≤ G.degree a) (az : G.Adj a z)
include geo cov free ha az

omit free in
theorem single_not_across (s : SingleSite G a z) (u : AcrossSite G a z) : False := by
  obtain ⟨p,hp,zp,h⟩ := s
  obtain ⟨b,hb,zb,ne,gap⟩ := u
  obtain ⟨d,zd,ad,dp,_⟩ := (shared_sides geo cov hp zp az.symm zb ha hb ne gap).1
  exact h d zd ad.symm dp

theorem shared_not_single (s : SharedSite G a z)
    (at' : G.Adj a t) (zt : G.Adj z t) (h : SingleSite G a t) : False := by
  obtain ⟨⟨b,hb,zb,ne,gap⟩,p,hp,zp⟩ := s
  rcases (shared_sides geo cov hp zp az.symm zb ha hb ne gap).2 t zt at' with tp|tb
  · obtain ⟨q,hq,tq,k⟩ := h
    have e := one_bare geo cov free hp hq tp tq
    exact k _ zt.symm az.symm (e ▸ zp)
  exact single_not_across geo cov ha at' h ⟨_,hb,tb,ne,gap⟩

theorem shared_empty (s : SharedSite G a z) :
    ∃ t, G.Adj a t ∧ G.Adj z t ∧ tokenAt G a t = 0 := by
  obtain ⟨⟨b,hb,zb,ne,gap⟩,p,hp,zp⟩ := s
  obtain ⟨d,zd,ad,_,bd⟩ := (shared_sides geo cov hp zp az.symm zb ha hb ne gap).1
  refine ⟨d,ad,zd,?_⟩
  by_contra no
  rcases token_pos (Nat.pos_of_ne_zero no) with sing|both
  · exact shared_not_single geo cov free ha az ⟨⟨_,hb,zb,ne,gap⟩,_,hp,zp⟩ ad zd sing
  obtain ⟨c,hc,dc,diff,_⟩ := both.1
  have eq := free a ha b c
    ⟨ne.symm,hb,.cons az (.cons zb .nil),by simp⟩
    ⟨diff.symm,hc,.cons ad (.cons dc .nil),by simp⟩
    ⟨.cons zb.symm (.cons zd (.cons dc .nil)),by simp⟩
  exact bd (eq.symm ▸ dc)

end
end FourColor.Augment.Local.Straight.Surround
