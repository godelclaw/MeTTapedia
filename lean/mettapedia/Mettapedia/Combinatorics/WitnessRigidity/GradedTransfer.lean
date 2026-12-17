import Mettapedia.Combinatorics.WitnessRigidity.GradedUnit
import Mettapedia.Combinatorics.WitnessRigidity.BitRestriction

/-!
# Transferring a local calculation to a graded cover

Local data may be analyzed on a larger space, independently of the
other views. Each dimension that can be represented strictly more
cheaply on the actual inputs can be subtracted once. The result is a
direct product bound with a rational fractional cover.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Graded

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [Module.Finite K M]
  [AddCommGroup N] [Module K N] [Module.Finite K N]

theorem quotient_rank (U W : Submodule K N) :
    finrank K (U.map W.mkQ) = finrank K ↥(U ⊔ W) - finrank K W := by
  have a := Filtration.rank_nullity U W.mkQ
  rw [Submodule.ker_mkQ] at a
  have := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega

theorem transfer {U W : Submodule K N} {P Q : Submodule K M}
    (f : M →ₗ[K] N) (gen : U ≤ P.map f) (save : Q.map f ≤ W) :
    finrank K ↥(U ⊔ W) - finrank K W ≤ finrank K P - finrank K ↥(P ⊓ Q) := by
  rw [← quotient_rank]
  have sub : Q ≤ (W.mkQ.comp f).ker := by
    intro x h
    rw [LinearMap.mem_ker,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact save (Submodule.mem_map.mpr ⟨x,h,rfl⟩)
  have cut := Filtration.rank_nullity P (W.mkQ.comp f)
  rw [Submodule.map_comp] at cut
  have le := Submodule.finrank_mono (inf_le_inf_left P sub)
  have l := Submodule.finrank_mono (Submodule.map_mono (f := W.mkQ) gen)
  omega

variable {X I B : Type*} [Fintype X] [Fintype I] [Fintype B] {r d : ℕ}
  {v : I → X → K} {c : (I →₀ ℕ) →+ ℕ} {A : B → Finset I}

noncomputable def retained (P Q : ℕ → Submodule K M) (d : ℕ) :=
  ∑ n ∈ range (d+1), (finrank K (P n) - finrank K ↥(P n ⊓ Q n))

theorem local_bound {P Q : ℕ → Submodule K M} {S : Finset I}
    (f : M →ₗ[K] (X → K))
    (gen : ∀ n ≤ d, space v c S n ≤ (P n).map f)
    (save : ∀ n ≤ d, (Q n).map f ≤ cheaper v c n) :
    profile v c S d ≤ retained P Q d := by
  refine sum_le_sum fun n hn => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hn)
  exact transfer f (gen _ h) (save _ h)

theorem direct {E : B → Type*} [∀ b, AddCommGroup (E b)]
    [∀ b, Module K (E b)] [∀ b, Module.Finite K (E b)]
    {P Q : ∀ b, ℕ → Submodule K (E b)}
    (f : ∀ b, E b →ₗ[K] (X → K))
    (pos : 0 < r) (many : ∀ i, ∃ T : Finset B, #T = r ∧ ∀ b ∈ T, i ∈ A b)
    (gen : ∀ b n, n ≤ d → space v c (A b) n ≤ (P b n).map (f b))
    (save : ∀ b n, n ≤ d → (Q b n).map (f b) ≤ cheaper v c n) :
    finrank K (space v c univ d) ^ r ≤ ∏ b, retained (P b) (Q b) d :=
  (cover v c d pos many).trans (prod_le_prod' fun b _ => local_bound _ (gen b) (save b))

end Mettapedia.Combinatorics.WitnessRigidity.Graded
