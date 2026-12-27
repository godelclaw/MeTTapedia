import Mettapedia.Combinatorics.WitnessRigidity.SchurPairSupport

/-!
# Orthogonality after contraction and on supported observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g w v : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

omit [Fintype I] in
theorem Orth.contract (h : Orth w t (C*A) B) (hf : f ∈ C)
    (st : s ⊆ t) (z : ∀ i ∈ t, i ∉ s → f i = 0) : Orth (w*f) s A B := by
  intro x hx y hy
  rw [← tally_mul,← tally_on w st (by
    intro i hi out
    rw [Pi.mul_apply,z i hi out,zero_mul]),← mul_assoc]
  exact h _ (mul_mem_mul hf hx) y hy

theorem Orth.support (h : Orth w univ A B) (s : Finset I) : Orth w s (localCode A s) B := by
  intro x hx y hy
  obtain ⟨a,z⟩ := mem_local.mp hx
  rw [← tally_on w (subset_univ s) (by intro i _ n; rw [Pi.mul_apply,z i n,zero_mul])]
  exact h x a y hy

theorem Orth.complement (h : Orth w univ A B) (ne : ∀ i, w i ≠ 0) (s : Finset I) :
    delta A s + dim B s ≤ s.card := by
  rw [← local_dim]
  exact (h.support s).bound (fun i _ => ne i)

/-- The deficit on the complementary set determines all four local ranks. -/
theorem Orth.rigid (h : Orth w univ A B) (ne : ∀ i, w i ≠ 0)
    (a : Connected A) (b : Connected B) (yes : s.Nonempty) (no : sᶜ.Nonempty)
    (tight : Rank A + Rank B = Fintype.card I - 2)
    (gap : dim A sᶜ + dim B sᶜ < sᶜ.card) :
    delta A s + 1 = dim A s ∧ delta B s + 1 = dim B s ∧
    dim A s + dim B s = s.card + 1 := by
  have ea := delta_split A s
  have eb := delta_split B s
  have ca := h.complement ne s
  have cb := h.flip.complement ne s
  have da := a.strict yes no
  have db := b.strict yes no
  have n := card_add_card_compl s
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
