import Mettapedia.Combinatorics.WitnessRigidity.ArrayDesignPair

/-!
# A variance bound for dilates and translates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
open Finset
open scoped Classical

noncomputable section

variable {F I J : Type} [Field F] [Fintype F]
variable {A C T U : Finset F} {x y a b u t : F}
variable {p q r n m d e k l v : ℕ} {S : Finset I}


theorem diagonal (A : Finset F) (x : F) :
    ∑ u : F × F, (bias A (evaluate u x))^2 ≤
      (Fintype.card F:ℝ)^3 * A.card := by
  let f := fun u : F × F => (u.1,evaluate u x)
  have he : Function.Bijective f := by
    refine Finite.injective_iff_bijective.mp ?_
    rintro ⟨a,b⟩ ⟨c,d⟩ hh
    simp only [f,evaluate,Prod.mk.injEq] at hh
    rcases hh with ⟨rfl,h⟩
    exact Prod.ext rfl (add_left_cancel h)
  calc
    _ = ∑ u : F × F, (bias A u.2)^2 :=
      Fintype.sum_bijective f he _ _ (by intros; rfl)
    _ = (Fintype.card F:ℝ) * (∑ y, (bias A y)^2) := by
      simp [Fintype.sum_prod_type]
    _ ≤ _ := by
      rw [pow_succ, mul_comm _ (Fintype.card F:ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (bias_sq A) (by positivity)

def error (C A : Finset F) (u : F × F) := ∑ x ∈ C, bias A (evaluate u x)

theorem moment (C A : Finset F) :
    ∑ u, (error C A u)^2 ≤ C.card * (Fintype.card F:ℝ)^3 * A.card := by
  let f := fun u x => bias A (evaluate u x)
  have hh (x : F) (hx : x ∈ C) :
      ∑ u, f u x * error C A u ≤ (Fintype.card F:ℝ)^3 * A.card := by
    simp only [error, mul_sum]
    rw [sum_comm, sum_eq_single_of_mem x hx]
    · simpa only [f,← sq] using diagonal A x
    · intro y _ h
      exact off_diag A h.symm
  simp only [sq,error,sum_mul]
  rw [sum_comm]
  exact (sum_le_sum hh).trans (by simp [mul_assoc])

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
