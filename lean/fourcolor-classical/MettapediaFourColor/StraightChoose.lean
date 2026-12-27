import MettapediaFourColor.StraightRun

/-!
# Choosing the two flanks and the extra end neighbour
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

namespace Run
variable [Finite V] [G.LocallyFinite] {v : ℕ → V} (u : Run G n v)
  {R : Data G} (geo : WheelGeometricDomain.Data R)

include u geo in
theorem pairs : ∃ l r : ℕ → V, ∀ i ≤ n, Pair G (v i) (v (i + 1)) (l i) (r i) := by
  let _ : Nonempty V := ⟨v 0⟩
  have two (i : ℕ) (h : i ≤ n) : ∃ l r, Pair G (v i) (v (i + 1)) l r := by
    have room := u.room
    cases i with
    | zero => exact twins geo (.inl u.five) (u.step 0 (by omega)).left
    | succ i => exact twins geo (.inr (u.six i h)) (u.step i h).right
  choose! l r d using two
  exact ⟨l,r,d⟩

omit [Finite V] in
include u in
theorem extra_off {z} (extra : Flank G (v 0) (v (n + 1)) z) (i : ℕ) (m : i ≤ n) :
    v i ≠ z := by
  have room := u.room
  rintro rfl
  by_cases h : i = 0
  · exact extra.1.ne (congrArg v h.symm)
  by_cases h' : i = 1
  · exact u.induced i (n + 1) (by omega) le_rfl (by omega) extra.2.symm
  exact u.induced 0 i (by omega) (by omega) (by omega) extra.1

include u geo in
theorem last_side {z l r} (extra : Flank G (v 0) (v (n + 1)) z)
    (pair : Pair G (v n) (v (n + 1)) l r) :
    n % 2 = 0 ∨ G.Adj l z ∨ G.Adj r z := by
  rcases u.endpt with even|⟨size,line⟩
  · exact .inl even
  obtain ⟨a,b,t⟩ := twins geo (.inl u.five) u.close
  have pick : ∃ w, Pair G (v 0) (v (n + 1)) z w := by
    rcases t.all z extra with rfl|rfl
    · exact ⟨_,t⟩
    exact ⟨_,t.swap⟩
  obtain ⟨w,h⟩ := pick
  exact .inr ((across geo size line h pair.flip).1.imp Adj.symm Adj.symm)

end Run

end
end FourColor.Augment.Local.Straight
