import Mettapedia.Combinatorics.WitnessRigidity.HybridDependence

/-!
# Two-point marginals of an arbitrary family of independent components
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ConflictHybrid
open Finset CrossRead Real Concentration ReadProduct SkipLaw SkipTrace SkipSparse
open scoped Classical BigOperators

noncomputable section

variable {I X J : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {i j : I} {S : Finset I} {F : Finset (I × I)} {s n r l : ℕ}

variable {E : Finset (Stream I)}

variable {owner : I → J}

def assemble (owner : I → J) (x : J → Bits I) : Bits I :=
  fun i => x (owner i) i

def Separated (owner : I → J) (F : Finset (I × I)) :=
  ∀ p ∈ F, owner p.1 ≠ owner p.2

variable [Fintype J] [Fintype X] [Nonempty X]

omit [Fintype I] in
theorem two_draws (f : X → X → ℝ) {a b : J} (h : a ≠ b) :
    (𝔼 x : J → X, f (x a) (x b)) = 𝔼 u, 𝔼 v, f u v := by
  have he (u : X) : (𝔼 x : J → X, f u (x b)) = 𝔼 v, f u v := by
    rw [← ReadProduct.refresh (fun x : J → X => f u (x b)) b]
    simp_rw [Function.update_self]
    exact Fintype.expect_const _
  rw [← ReadProduct.refresh (fun x : J → X => f (x a) (x b)) a]
  simp_rw [Function.update_self,Function.update_of_ne (Ne.symm h)]
  rw [expect_comm]
  exact expect_congr rfl fun u _ => he u

omit [Fintype I] in
theorem Separated.mean (h : Separated owner F) (x : X → Bits I) :
    (𝔼 u, conflicts F (assemble owner (x ∘ u)) (assemble owner (x ∘ u))) =
      𝔼 v, 𝔼 w, conflicts F (x v) (x w) := by
  unfold conflicts
  rw [expect_sum_comm]
  simp_rw [expect_sum_comm]
  refine sum_congr rfl (fun p _ => ?_)
  exact two_draws (fun v w => hit (clash p.val (x v) (x w))) (h p.val p.property)

theorem Separated.paired_le (h : Separated owner F) (he : E.Nonempty)
    {g : ℝ} (hh : ∀ u : J → ↥E,
      let a := assemble owner (fun j => sample G side (u j).val)
      conflicts F a a ≤ g) : paired G side F E ≤ g := by
  have : Nonempty ↥E := nonempty_coe_sort.mpr he
  unfold paired
  rw [← h.mean (fun u : ↥E => sample G side u.val)]
  exact (expect_le_expect (fun u _ => hh u)).trans_eq (Fintype.expect_const _)

end

end Mettapedia.Combinatorics.WitnessRigidity.ConflictHybrid
