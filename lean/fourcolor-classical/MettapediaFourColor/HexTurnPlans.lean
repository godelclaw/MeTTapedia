import MettapediaFourColor.HexTurnChanged

/-!
# Each half supplies its own comparison at every moving pair
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel.Parallel
open FourColor.Augment.Local.Port.Vertex.Exchange.Star.Double
open FourColor.Augment.Local.Port.Height.Flood
open FourColor.Augment.Local.Straight.Surround.Toll Fin.NatCast
variable {V : Type} {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  {p q : V} {z : Fin 8 → V}

variable {I : Type} {d : I → Fin 8 → V} {l r : V → F2}

variable [Finite V] (geo : WheelGeometricDomain.Data R)
  (h : ArrayOfPairs R d) (v : AlternatingChange d l r)
include geo h v

theorem AlternatingChange.left (good : HalfField G l 0) :
    LeftPlan G (removed d) l (firstRow ∘ d) (fun _ => .twins) := by
  obtain ⟨p,hp⟩ := good.2
  refine ⟨p,fun _ _ _ _ e => hp e,?_⟩
  intro i
  have t := h.twin geo i
  have ha : l (d i 2) = 0 := (v.band i 0).1
  have hb : l (d i 4) = 0 := (v.band i 1).1
  have hc : l (d i 6) = 0 := (v.band i 2).1
  change p (d i 2) = p (d i 4) ∨ p (d i 6) = p (d i 2)
  rcases one_of_two (v.split i).1 0 with ex|ey
  · exact .inl (common_bit (hp ((t.one _).mpr (by simp)) ex.symm ha)
      (hp ((t.one _).mpr (by simp)) ex.symm hb))
  exact .inr (common_bit (hp ((t.two _).mpr (by simp)) ey.symm hc)
    (hp ((t.two _).mpr (by simp)) ey.symm ha))

theorem AlternatingChange.right (good : HalfField G r 1) :
    RightPlan G (removed d) l (secondRow ∘ d) (fun _ => .twins) := by
  obtain ⟨p,hp⟩ := good.2
  refine ⟨p,?_,?_⟩
  · intro x y dx dy e c b
    exact hp e ((v.fixed _ dx).symm.trans c) ((v.fixed _ dy).symm.trans b)
  intro i
  have t := h.twin geo i
  obtain ⟨_,_,_,da,db,dc⟩ := t.outside
  have ha : r (d i 5) = 1 := (v.fixed _ da).symm.trans (v.band i 0).2
  have hb : r (d i 7) = 1 := (v.fixed _ db).symm.trans (v.band i 1).2
  have hc : r (d i 3) = 1 := (v.fixed _ dc).symm.trans (v.band i 2).2
  change p (d i 5) = p (d i 7) ∨ p (d i 3) = p (d i 5)
  rcases one_of_two (v.split i).2 1 with ex|ey
  · exact .inr (common_bit (hp ((t.one _).mpr (by simp)) ex.symm hc)
      (hp ((t.one _).mpr (by simp)) ex.symm ha))
  exact .inl (common_bit (hp ((t.two _).mpr (by simp)) ey.symm ha)
    (hp ((t.two _).mpr (by simp)) ey.symm hb))

end
end FourColor.HexTurn
