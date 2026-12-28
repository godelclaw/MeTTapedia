import MettapediaFourColor.StraightPoleSharedTip
import MettapediaFourColor.StraightPoleShareSlot

/-!
# Spotting a further pentagon two steps along a seven
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open GeometricWheelIndependentHats (seam petal_seam_iff)
open Fin.NatCast

/-- At the centre of degree seven, the link contains p,y,t with
both ends pentagonal and p seeing only this large centre. -/
def SoleTurn (G : SimpleGraph W) [G.LocallyFinite] : Prop :=
  ∃ p a y t, G.Adj p a ∧ G.Adj p y ∧ G.Adj a y ∧ G.Adj a t ∧ G.Adj y t ∧
    p ≠ t ∧ G.degree p = 5 ∧ G.degree a = 7 ∧ G.degree t = 5 ∧ ¬JointAt G p

include geo in
theorem present_five (ab : G.Adj a b) (da : G.degree a = 5) :
    ∃ d : G.Dart, d.fst = a ∧ places R d (1 : Index 0) = b := by
  let e : G.Dart := ⟨(a,b),ab⟩
  let d := R.vertexRotation e
  have eq : d.fst = a := R.vertexRotation_fst e
  refine ⟨d,eq,?_⟩
  change ((R.vertexRotation ^ (4 : ℕ)) (R.vertexRotation e)).snd = b
  rw [← Equiv.Perm.mul_apply,← pow_succ]
  exact congrArg (·.snd) (show (R.vertexRotation ^ (4+1 : ℕ)) e = e by
    rw [show 4+1 = G.degree e.fst from da.symm,FacialStarCompletion.pow_degree R geo.cyclic e])


theorem outside_five (d : G.Dart) (hub : G.degree d.fst = 0+5)
    (i : Index 0)
    (left : G.Adj (places R d (i-1)) t) (right : G.Adj (places R d i) t)
    (diff : d.fst ≠ t) (five : G.degree t = 5) : G.degree (seam R geo d hub (-i)) = 5 := by
  have outside : seam R geo d hub (-i) ≠ d.fst :=
    WheelHatReading.hat_ne_hub R d geo.cyclic hub geo.triangular
      (fun j => geo.minimum_degree (petal R d j)) _
  have edge : G.Adj (places R d (i-1)) (places R d i) := by
    simpa only [sub_add_cancel] using places_adj geo d hub (i-1)
  have other : seam R geo d hub (-i) = t :=
    second_side geo edge (petal_adjacent R d _).symm (petal_adjacent R d _).symm
      ((petal_seam_iff R geo d hub _ _).mpr (.inr (by abel)))
      ((petal_seam_iff R geo d hub _ _).mpr (.inl rfl)) left right outside.symm
      diff
  exact other ▸ five

end
end FourColor.Augment.Local.Straight.Surround
