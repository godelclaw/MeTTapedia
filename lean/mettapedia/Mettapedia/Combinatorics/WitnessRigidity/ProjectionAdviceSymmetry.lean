import Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdviceScores

/-!
# A majority response is simultaneously optimal for every requested coordinate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdvice
open Finset
open scoped Classical

variable {I A : Type*} [DecidableEq I] [Fintype I]

noncomputable section

variable {s t : Finset I} {i j : I} {δ : ℝ} {p : Response I}

def rename (e : Equiv.Perm I) : Equiv.Perm (Cube I) :=
  e.arrowCongr (Equiv.refl Bool)

omit [Fintype I] [DecidableEq I] in
theorem tally_map (e : Equiv.Perm I) (s : Finset I) (x : Cube I) :
    tally (s.map e.toEmbedding) (rename e x) = tally s x := by
  simp [tally,sum_map,rename,Equiv.arrowCongr_apply]

theorem maj_score (e : Equiv.Perm I) (s : Finset I) (i : I) :
    score (maj (s.map e.toEmbedding)) (e i) = score (maj s) i := by
  rw [score,← Equiv.sum_comp (rename e)]
  apply sum_congr rfl
  intro x _
  simp only [maj,tally_map]
  simp [rename,Equiv.arrowCongr_apply]

theorem equal (hi : i ∈ s) (hj : j ∈ s) : score (maj s) i = score (maj s) j := by
  have he : s.map (Equiv.swap i j).toEmbedding = s := by
    refine map_perm ?_
    intro x hx
    by_cases h : x = i
    · exact h.symm ▸ hi
    by_cases h' : x = j
    · exact h'.symm ▸ hj
    exact (hx (Equiv.swap_apply_of_ne_of_ne h h')).elim
  have hh := maj_score (Equiv.swap i j) s i
  rw [he,Equiv.swap_apply_left] at hh
  exact hh.symm

theorem sharp (hi : i ∈ s) : s.card * score (maj s) i = mass s := by
  rw [← attains,sum_eq_card_nsmul (fun j hj => equal hj hi), nsmul_eq_mul]

theorem serves_iff : Serves δ s (maj s) ↔ s.card * threshold I δ ≤ mass s := by
  constructor
  · intro h
    have hh := sum_le_sum (s := s) h
    rwa [attains,sum_const,nsmul_eq_mul] at hh
  intro h i hi
  rw [← sharp hi] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩))

theorem Serves.maj (h : Serves δ s p) : Serves δ s (ProjectionAdvice.maj s) := by
  apply serves_iff.mpr
  have hh := sum_le_sum (s := s) h
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh.trans (maximum _ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdvice
