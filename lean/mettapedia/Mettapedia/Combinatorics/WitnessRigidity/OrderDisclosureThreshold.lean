import Mettapedia.Combinatorics.WitnessRigidity.ObserverDensityMinimum

/-!
# A violated subset budget gives a violated strict sublevel set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
open Finset DecisionObserver ObserverDensity
open scoped Classical

variable {I : Type*} [Fintype I]

noncomputable section

def below (ε : I → ℝ) (u : ℝ) := univ.filter (fun i => ε i < u)

def Allowed (ε : I → ℝ) :=
  Transfers (fine ends unitWeight) (coarse (fine ends unitWeight) (observe Prod.fst)) ε

def Passes (ε : I → ℝ) (p : I → ℝ) :=
  value (fine ends unitWeight) univ p ≤
    value (coarse (fine ends unitWeight) (observe Prod.fst)) univ p + cost univ p ε

variable {ε : I → ℝ} {F : Finset (I → ℝ)} {s t : Finset I}
  {R : (I → ℝ) → Prop}

theorem saves (ε : I → ℝ) (u : ℝ) (s : Finset I) :
    ∑ i ∈ s, (u - ε i) ≤ ∑ i ∈ below ε u, (u - ε i) := by
  trans ∑ i ∈ s, max (u - ε i) 0
  · exact sum_le_sum fun _ _ => le_max_left _ _
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => le_max_right _ _))
  rw [below,sum_filter]
  apply sum_le_sum
  intro i _
  split
  next h => exact max_le le_rfl (sub_nonneg.mpr h.le)
  next h => exact max_le (sub_nonpos.mpr (not_lt.mp h)) le_rfl

theorem violation (h : ∑ i ∈ s, ε i < inside ends unitWeight s) :
    ∃ u, ∑ i ∈ below ε u, ε i < inside ends unitWeight (below ε u) := by
  let u := 2 * (s.card : ℝ) - 1
  refine ⟨u,?_⟩
  have hh := saves ε u s
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at hh
  rw [pairs_count] at h ⊢
  have hsq := sq_nonneg ((s.card : ℝ) - (below ε u).card)
  dsimp only [u] at *
  nlinarith

theorem thresholds (hε : ∀ i, 0 ≤ ε i) : Allowed ε ↔
    ∀ u, 1 < (below ε u).card → inside ends unitWeight (below ε u) ≤
      ∑ i ∈ below ε u, ε i := by
  rw [Allowed,transfer pairs_avoid pairs_nn]
  refine ⟨fun h u _ => h _,fun h s => ?_⟩
  by_contra! hn
  obtain ⟨u,hu⟩ := violation hn
  by_cases hh : 1 < (below ε u).card
  · exact hu.not_ge (h u hh)
  rw [pairs_count] at hu
  have hle : ((below ε u).card : ℝ) ≤ 1 := by exact_mod_cast not_lt.mp hh
  exact hu.not_ge (le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr hle)) (sum_nonneg (fun _ _ => hε _)))

end

end Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
