import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveTies

/-!
# Threshold families attain both deficit bounds
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}


def tailFamily (S : Finset I) (k : ℕ) := upper S (initial S (k+1))

theorem mem_tail :
    D ∈ tailFamily S k ↔ D = ∅ ∨ D ⊆ S ∧ k < D.card := by
  rw [tailFamily,upper,mem_insert,mem_sdiff,mem_powerset,mem_initial]
  have ha : ¬ D.card < k+1 ↔ k < D.card := by omega
  tauto

theorem down_ball (hk : k < S.card) : Down S (initial S (k+1)) where
  sub := filter_subset _ _
  zero := mem_initial.mpr ⟨empty_subset _,by simp⟩
  top := fun h => by have := (mem_initial.mp h).2; omega
  mono := fun h hu => mem_initial.mpr
    ⟨hu.trans (mem_initial.mp h).1,lt_of_le_of_lt (card_le_card hu) (mem_initial.mp h).2⟩

theorem tail_in (S : Finset I) (k : ℕ) : tailFamily S k ⊆ S.powerset := upper_in _ _

theorem tail_size (hk : k < S.card) :
    (tailFamily S k).card + binomialSum S.card (k+1) = 2^S.card + 1 := by
  rw [← initial_size]
  exact upper_size (down_ball hk)

theorem tail_defect (hk : k < S.card) :
    defect S (tailFamily S k) + 1 = S.card.choose k :=
  (down_ball hk).loss.trans (boundary_ball hk)

theorem tail_excess (hk : k < S.card) :
    excess S (tailFamily S k) + 1 = S.card.choose k :=
  (down_ball hk).excess_boundary.trans (boundary_ball hk)

theorem tail_nearest (hk : k < S.card) :
    alternative S (tailFamily S k) + 1 = min (tailFamily S k).card
      (binomialSum S.card (k+1)) := by
  rw [← initial_size]
  exact (down_ball hk).exact_distance

theorem tail_lower (hk : k < S.card) (hr : R ⊆ S) :
    min (tailFamily S k).card (binomialSum S.card (k+1)) ≤
      distance (tailFamily S k) R.powerset + 1 :=
  (tail_nearest hk).symm.trans_le (Nat.succ_le_succ ((down_ball hk).closest hr))

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
