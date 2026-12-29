import MettapediaFourColor.StraightBranchReadAcross
import MettapediaFourColor.StraightBranchReadBroad
import MettapediaFourColor.StraightBranchWideEuler

/-!
# Sharing the load between neighbouring octagons
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

namespace Relief
open Wide Port.Height.Flood

def pattern (b : Fin 8 → Bool) : Prop :=
  b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = true ∧ b 4 = false ∧
  b 5 = true ∧ b 6 = true ∧ b 7 = false

instance (b : Fin 8 → Bool) : Decidable (pattern b) := by
  unfold pattern
  infer_instance

def Passage (R : Data G) (h g : W) : Prop :=
  G.degree h = 8 ∧ ∃ r : Fin 8 → W, RimAt R h r ∧
    pattern (fun i => decide (G.degree (r i) = 5)) ∧ (r 4 = g ∨ r 7 = g)

include geo in
theorem surround (send : Passage R h g) :
    G.degree h = 8 ∧ G.degree g ≠ 5 ∧ Double G g h := by
  obtain ⟨dh, r, row, ring, rfl|rfl⟩ := send
  all_goals
    simp only [pattern, decide_eq_true_eq, decide_eq_false_iff_not] at ring
    obtain ⟨a, b, c, d, e, f, u, v⟩ := ring
  · exact ⟨dh, e, r 3, r 5, (row.edge geo.triangular 3).symm, row.spoke 3,
      row.edge geo.triangular 4, row.spoke 5, row.dist.ne (by decide), d, f⟩
  exact ⟨dh, v, r 6, r 0, (row.edge geo.triangular 6).symm, row.spoke 6,
    row.edge geo.triangular 7, row.spoke 0, row.dist.ne (by decide), u, a⟩

variable [Finite W]

include geo

/-- Seen from the receiving side, neither of the flanking fives can
start a string of three fives away from the contact. -/
theorem beyond (no : ¬Supplies R) (send : Passage R h g) (dg : G.degree g = 8)
    {t : Fin 8 → W} (s : RimAt R g t) (start : t 0 = h) :
    ¬(G.degree (t 2) = 5 ∧ G.degree (t 3) = 5) ∧
    ¬(G.degree (t 6) = 5 ∧ G.degree (t 5) = 5) := by
  obtain ⟨dh, r, row, ring, rfl|rfl⟩ := send
  all_goals
    simp only [pattern, decide_eq_true_eq, decide_eq_false_iff_not] at ring
    obtain ⟨a, b, c, d, e, f, u, v⟩ := ring
  · exact ⟨fun ⟨x,y⟩ => blockAcrossFour geo dh row (sides no).1 a b c d f u dg s start x y,
      fun ⟨x,y⟩ => blockAcrossTwo geo dh row (sides no).1 a b c d f u dg s start x y⟩
  exact ⟨fun ⟨x,y⟩ => blockAcrossTwo (reflect_geo geo) dh (backRow row 3) (sides no).2
    d c b a u f dg (backRow s 0) start x y,
    fun ⟨x,y⟩ => blockAcrossFour (reflect_geo geo) dh (backRow row 3) (sides no).2
    d c b a u f dg (backRow s 0) start x y⟩

end Relief

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
