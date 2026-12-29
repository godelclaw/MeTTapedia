import Mettapedia.Combinatorics.WitnessRigidity.ServiceActive

/-!
# Exact balance for a cut means closure along supported allocation edges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {r : X → ℚ} {w : Z → ℚ}
variable {P : X → Z → ℚ}

theorem Allocation.saturation (h : Allocation d s w P) (u : Finset X) (v : Finset Z)
    (hu : ∀ x ∈ u, ∀ z, 0 < P x z → z ∈ v) :
    (u.card : ℚ) = ∑ z ∈ v, w z ↔ ∀ z ∈ v, ∀ x, 0 < P x z → x ∈ u := by
  let f (z : Z) := ∑ x ∈ u, P x z
  have he : (u.card : ℚ) = ∑ z ∈ v, f z := by
    unfold f
    rw [sum_comm]
    have hr (x) (hx : x ∈ u) : ∑ z ∈ v, P x z = 1 := by
      rw [← h.row]
      apply sum_subset (subset_univ _)
      intro z _ hz
      exact le_antisymm (not_lt.mp fun ht => hz (hu x hx z ht)) (h.nonneg _ _)
    rw [sum_congr rfl hr,sum_const,nsmul_eq_mul,mul_one]
  have hl (z) (_ : z ∈ v) : f z ≤ w z := by
    rw [← h.column]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => h.nonneg _ _
  rw [he,sum_eq_sum_iff_of_le hl]
  constructor
  · intro ht z hz x hx
    by_contra hn
    have hg : f z < ∑ i, P i z :=
      sum_lt_sum_of_subset (subset_univ _) (mem_univ _) hn hx fun _ _ _ => h.nonneg _ _
    rw [h.column,ht z hz] at hg
    exact lt_irrefl _ hg
  intro ht z hz
  rw [← h.column]
  apply sum_subset (subset_univ _)
  intro x _ hx
  exact le_antisymm (not_lt.mp fun hh => hx (ht z hz x hh)) (h.nonneg _ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
