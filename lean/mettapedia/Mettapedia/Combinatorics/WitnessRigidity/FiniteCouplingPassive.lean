import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingBlocks

/-!
# The cost of unassigned sites outside one group
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset Real Concentration ReadProduct
open scoped Classical BigOperators

noncomputable section

variable {I X J : Type*} {U : J → Finset I} {S T : Finset I} {i : I} {j : J}

variable [Fintype I] {N : Finset I}

omit [Fintype I] in
theorem count_project (P : X → Prop) (S : Finset I) (x : I → X) :
    count P univ (project S x) = count P S x := by
  apply Nat.cast_injective (R := ℝ)
  rw [count_real,count_real]
  exact sum_attach S (fun i => hit (P (x i)))

omit [Fintype I] in
theorem clear_split {x : I → X} {P : X → Prop} (hs : S ⊆ N) :
    count P N x = 0 ↔ count P (N \ S) x = 0 ∧ count P S x = 0 := by
  simp only [count_zero]
  refine ⟨fun h => ⟨fun i hi => h i (sdiff_subset hi),fun i hi => h i (hs hi)⟩,?_⟩
  intro h i hi
  by_cases hh : i ∈ S
  · exact h.2 i hh
  exact h.1 i (mem_sdiff.mpr ⟨hi,hh⟩)

theorem inactive_mean (hd : Disjoint T S) (f : Word ↥S → ℝ) :
    (𝔼 x : Word I, hit (count active T x = 0) * f (project S x)) =
      off^T.card * 𝔼 y, f y := by
  induction T using Finset.induction_on with
  | empty => simp [count,project_expect]
  | @insert i T hi ih =>
    rw [disjoint_insert_left] at hd
    have hu (x : Word I) (v : Symbol) :
        project S (Function.update x i v) = project S x := by
      funext j
      exact Function.update_of_ne (by rintro h; exact hd.1 (h ▸ j.property)) _ _
    have he (x : Word I) (v : Symbol) :
        hit (count active (insert i T) (Function.update x i v) = 0) *
          f (project S (Function.update x i v)) =
        hit (¬ active v) * (hit (count active T x = 0) * f (project S x)) := by
      rw [hu,count_step hi]
      by_cases h : active v <;> simp [h]
    have hq : (𝔼 v, hit (¬ active v)) = off := by
      rw [← prob,complement,rate_eq];rfl
    rw [← ReadProduct.refresh (fun x => hit (count active (insert i T) x = 0) *
      f (project S x)) i]
    simp_rw [he,← expect_mul,hq]
    rw [← mul_expect,ih hd.2,card_insert_of_notMem hi,pow_succ',mul_assoc]

theorem group_mean (hs : S ⊆ N) (σ : Equiv.Perm (Word I))
    (e : Equiv.Perm (Word ↥S)) (he : ∀ x, project S (σ x) = e (project S x)) :
    (𝔼 x, hit (count active N x = 0) * (count active S (σ x) : ℝ)) =
      off^(N.card - S.card) * selected (fun x => count active univ x = 0)
        (fun x => count active univ x) e := by
  have hh (x : Word I) : hit (count active N x = 0) * (count active S (σ x) : ℝ) =
      hit (count active (N \ S) x = 0) *
        (hit (count active univ (project S x) = 0) *
          (count active univ (e (project S x)) : ℝ)) := by
    rw [← he,count_project,count_project,← mul_assoc,clear_split hs]
    by_cases h : count active (N \ S) x = 0 <;> simp [h]
  simp_rw [hh]
  rw [← card_sdiff_of_subset hs]
  exact inactive_mean sdiff_disjoint (fun x => hit (count active univ x = 0) *
    (count active univ (e x) : ℝ))

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
