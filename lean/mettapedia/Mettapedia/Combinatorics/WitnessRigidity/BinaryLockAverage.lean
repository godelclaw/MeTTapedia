import Mettapedia.Combinatorics.WitnessRigidity.BinaryLockMoment

/-!
# Conditioning on the bits on one side of a bipartite graph
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
open Finset CrossRead Real ReadProduct FiniteCoupling SkipLaw SkipTrace SkipLoad
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I C : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {s n k : ℕ} {S T : Finset I} {i j : I} {paint : I × I → C}
variable {x : Bits I}

omit [Fintype I] in
theorem ones_eq {y : Bits I} (h : ∀ i ∈ S, x i = y i) : ones S x = ones S y := by
  unfold ones FiniteCoupling.count
  apply congrArg Finset.card
  ext i
  simp only [mem_filter]
  exact and_congr_right (fun hi => by rw [h i hi])

def term (G : I → I → Prop) (i : I) (x : Bits I) : ℝ :=
  if x i then (7/8:ℝ)^ones (nb G i) x else 1

theorem untouched (ha : Across G side) (hi : i ∈ right side) (hj : j ∈ right side)
    (x : Bits I) (u : Bool) :
    ones (nb G j) (Function.update x i u) = ones (nb G j) x := by
  apply ones_eq
  intro r hr
  apply Function.update_of_ne
  rintro rfl
  have := across_left ha (mem_right.mp hj) (mem_nb.mp hr)
  simp [mem_right.mp hi] at this

theorem average (ha : Across G side) (ht : T ⊆ right side)
    (f : Bits I → ℝ)
    (hf : ∀ i ∈ T, ∀ x u, f (Function.update x i u) = f x) :
    (𝔼 x, (∏ i ∈ T, term G i x) * f x) =
      𝔼 x, (∏ i ∈ T, star (nb G i) x) * f x := by
  induction T using Finset.induction_on generalizing f with
  | empty => rfl
  | @insert i T hi ih =>
    obtain ⟨hl,hr⟩ := insert_subset_iff.mp ht
    let g (x : Bits I) := star (nb G i) x * f x
    have hg (j) (hj : j ∈ T) (x) (u) : g (Function.update x j u) = g x := by
      unfold g star
      rw [hf j (mem_insert_of_mem hj),untouched ha (hr hj) hl]
    have he (x : Bits I) (b : Bool) :
        (∏ j ∈ T, term G j (Function.update x i b)) = ∏ j ∈ T, term G j x := by
      apply prod_congr rfl
      intro j hj
      unfold term
      rw [untouched ha hl (hr hj),Function.update_of_ne (show j ≠ i by rintro rfl;contradiction)]
    rw [← ReadProduct.refresh (fun x => (∏ j ∈ insert i T, term G j x) * f x) i]
    apply Eq.trans _ ((ih hr g hg).trans ?_)
    · refine expect_congr rfl fun x _ => ?_
      rw [bit_mean,prod_insert hi,prod_insert hi,he,he,hf i (mem_insert_self ..),hf i (mem_insert_self ..)]
      simp only [term,Function.update_self,untouched ha hl hl,g,star]
      norm_num
      ring
    · refine expect_congr rfl fun x _ => ?_
      rw [prod_insert hi]
      unfold g
      ring

end

end Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
