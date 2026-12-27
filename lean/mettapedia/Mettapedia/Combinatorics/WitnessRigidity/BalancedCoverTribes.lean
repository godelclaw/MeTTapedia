import Mettapedia.Combinatorics.WitnessRigidity.BalancedCoverFormula

/-!
# Exact accepting partitions for an OR of disjoint AND blocks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalancedCover
open Finset IntervalBoxes CubePrice
open scoped Classical

variable {U V I : Type*} [Fintype U] [DecidableEq U] [Fintype V] [Fintype I]

open BlockLift CommonItem

/-- Each position is a separate one-bit input. Arbitrary local predicates
therefore give exactly the usual subcubes, allowing empty boxes. -/
def tribes (x : Input (U × V) Unit) := any (blocks x)

theorem exact_count [LinearOrder V] (size : 2 ≤ Fintype.card V) :
    IsLeast {q | Count (tribes (U := U) (V := V)) True q}
      (optimum (Fintype.card V) (Fintype.card U)) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let d := optimum (Fintype.card V) (Fintype.card U)
  have e (q : ℕ) : (∃ n ≤ q, Count (tribes (U := U) (V := V)) True n) ↔ d ≤ q :=
    (exact_iff (V := V) any q).trans (iff_price _ _ size)
  have lower : ∀ q, Count (tribes (U := U) (V := V)) True q → d ≤ q :=
    fun q h => (e q).mp ⟨q,le_rfl,h⟩
  obtain ⟨n,a,h⟩ := (e d).mpr le_rfl
  have b := le_antisymm a (lower n h)
  rw [b] at h
  exact ⟨h,fun q => lower q⟩

theorem upper_shared [LinearOrder I] (size : 2 ≤ Fintype.card I) :
    ∃ n ≤ optimum (Fintype.card I) (Fintype.card U), Count (hit (I := I) (U := U)) True n := by
  obtain ⟨q,C,c,p⟩ := (formula (U := U) _ size).1
  exact ⟨_,p,IntervalBoxes.upper c⟩

theorem lower_shared [Nonempty U] {s n : ℕ} (size : 2 ≤ s)
    (room : Fintype.card U * s ≤ Fintype.card I)
    (h : Count (hit (I := I) (U := U)) True n) :
    optimum s (Fintype.card U) ≤ n :=
  (iff_price _ _ size).mp (common_lower (by omega) room h)

end Mettapedia.Combinatorics.WitnessRigidity.BalancedCover
