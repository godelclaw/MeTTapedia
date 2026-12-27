import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Field

/-!
# Residual matrices and diagonal tests for their minimum nonzero rank
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeWidth
open Matrix Finset Module
open scoped Classical

variable {K D X Y U V : Type*} [Field K] [Fintype D] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {b : ℕ}

noncomputable section

def mix (F : D → X → Y → K) (l : D → K) : Matrix X Y K :=
  Matrix.of fun x y => ∑ d, l d * F d x y

/-- All nonzero combinations of the selected histories have rank at least b. -/
def Distance (F : D → X → Y → K) (b : ℕ) :=
  ∀ l : D → K, l ≠ 0 → b ≤ (mix F l).rank

def Tests (F : D → X → Y → K) (b : ℕ) : Prop :=
  ∀ d : D, ∃ (x : Fin b → X) (y : Fin b → Y), ∀ e i j,
    F e (x i) (y j) ≠ 0 ↔ e = d ∧ i = j

omit [Fintype X] in
theorem Tests.distance {F : D → X → Y → K} (h : Tests F b) : Distance F b := by
  intro l ne
  obtain ⟨d,a⟩ := Function.ne_iff.mp ne
  change l d ≠ 0 at a
  obtain ⟨x,y,u⟩ := h d
  let c (i : Fin b) := l d * F d (x i) (y i)
  have g : (mix F l).submatrix x y = Matrix.diagonal c := by
    ext i j
    rw [submatrix_apply,diagonal_apply,mix,of_apply,sum_eq_single d]
    · by_cases s : i = j
      · subst j
        simp [c]
      have z : F d (x i) (y j) = 0 := by
        by_contra v
        exact s ((u _ _ _).mp v).2
      rw [z,mul_zero,ite_eq_right s]
    · intro e _ w
      exact mul_eq_zero_of_right _ (by by_contra v; exact w ((u _ _ _).mp v).1)
    exact fun m => False.elim (m (mem_univ _))
  have p := rank_submatrix_le (mix F l) x y
  have v (i : Fin b) : c i ≠ 0 := mul_ne_zero a ((u d i i).mpr ⟨rfl,rfl⟩)
  rw [g,rank_diagonal] at p
  simpa [v] using p

omit [Fintype U] in
theorem eliminate (P : D → U → K) (s : Finset U) (small : s.card < Fintype.card D) :
    ∃ l : D → K, l ≠ 0 ∧ ∀ u ∈ s, ∑ d, l d * P d u = 0 := by
  let M : Matrix s D K := Matrix.of fun u d => P d u.val
  have e : finrank K (s → K) < finrank K (D → K) := by
    rwa [finrank_pi,finrank_pi,Fintype.card_coe]
  obtain ⟨l,p,v⟩ := (LinearMap.ker M.mulVecLin).ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M.mulVecLin) e)
  refine ⟨l,v,fun u hu => ?_⟩
  have d : M.mulVec l ⟨u,hu⟩ = 0 := congrFun (LinearMap.mem_ker.mp p) ⟨u,hu⟩
  exact (sum_congr rfl fun _ _ => mul_comm _ _).trans d

end

end Mettapedia.Combinatorics.WitnessRigidity.EdgeWidth
