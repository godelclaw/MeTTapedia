import Mettapedia.Combinatorics.WitnessRigidity.SubsetABPRows

/-!
# Adding row labels preserves all cut ranks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
open Finset EdgeWidth CutChain PermutationCuts
open scoped Classical

variable {K : Type*} [Field K] {n : ℕ}

noncomputable section

open Matrix

def valid (s : Finset (Fin n)) (x : Fin n → Letter n) : Prop := ∀ i ∈ s, (x i).1 = i

def keep (K : Type*) [Field K] (s : Finset (Fin n)) (x : Fin n → Letter n) : K :=
  if valid s x then 1 else 0

def project (x : Fin n → Letter n) : Fin n → Fin n := fun i => (x i).2

theorem join_valid (s : Finset (Fin n)) (x y : Fin n → Letter n) :
    (∀ i, (joinAt s x y i).1 = i) ↔ valid s x ∧ valid sᶜ y := by
  constructor
  · intro h
    exact ⟨fun i e => by simpa [joinAt,e] using h i,
      fun i e => by simpa [joinAt,mem_compl.mp e] using h i⟩
  rintro ⟨a,b⟩ i
  by_cases e : i ∈ s
  · simpa [joinAt,e] using a i e
  simpa [joinAt,e] using b i (mem_compl.mpr e)

theorem padded (F : (Fin n → Fin n) → K) (s : Finset (Fin n)) :
    flatten (rowSeries F) s = diagonal (keep K s) *
      (flatten F s).submatrix project project * diagonal (keep K sᶜ) := by
  ext x y
  have e : (fun i => (joinAt s x y i).2) = joinAt s (project x) (project y) := by
    funext i
    by_cases v : i ∈ s <;> simp [joinAt,v,project]
  rw [mul_diagonal,diagonal_mul,submatrix_apply,flatten,flatten,of_apply,of_apply,rowSeries,e]
  by_cases a : valid s x <;> by_cases b : valid sᶜ y <;> simp [join_valid,keep,a,b]

theorem row_rank (F : (Fin n → Fin n) → K) (s : Finset (Fin n)) :
    CutChain.width (rowSeries F) s = CutChain.width F s := by
  apply le_antisymm
  · rw [CutChain.width,padded]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (rank_submatrix_le _ _ _))
  have g : flatten F s = (flatten (rowSeries F) s).submatrix tag tag := by
    ext x y
    have e : joinAt s (tag x) (tag y) = tag (joinAt s x y) := by
      funext i
      by_cases v : i ∈ s <;> simp [joinAt,v,tag]
    rw [submatrix_apply,flatten,flatten,of_apply,of_apply,e,correct]
  rw [CutChain.width,g]
  exact rank_submatrix_le _ _ _

end

end Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
