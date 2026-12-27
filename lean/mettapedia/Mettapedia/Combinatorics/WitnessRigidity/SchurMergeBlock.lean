import Mettapedia.Combinatorics.WitnessRigidity.SchurMergeFactors

/-!
# Conditions for one valid merge
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

structure Block (w : I → ℚ) (s : Finset I) (A B : Code I) : Prop where
  yes : s.Nonempty
  weights : ∀ i ∈ s, w i ≠ 0
  ker : (collapse w s).ker ≤ A*B
  live : ¬Orth w s A B
  pure : ∃ l r, Factors w l r s A B

omit [Fintype I] in
theorem live_pair (h : ¬Orth w s A B) : ∃ x ∈ A, ∃ y ∈ B, tally w s (x*y) ≠ 0 := by
  unfold Orth at h
  push Not at h
  exact h

theorem Orth.block (h : Orth w univ A B) (yes : s.Nonempty) (weights : ∀ i ∈ s, w i ≠ 0)
    (ker : (collapse w s).ker ≤ A*B) (live : ¬Orth w s A B)
    (small : dim A s ≤ delta A s + 1) : Block w s A B := by
  obtain ⟨x,hx,y,hy,ne⟩ := live_pair live
  exact ⟨yes,weights,ker,live,factors_of_minor ne (fun _ hf _ hg => h.minor small hx hy ne hf hg)⟩

omit [Fintype I] in
theorem Block.full (m : Block w s A B) (p : Factors w l r s A B)
    (a : Full A) (b : Full B) : Full (shrink l s A) ∧ Full (shrink r s B) := by
  obtain ⟨x,hx,y,hy,ne⟩ := live_pair m.live
  rw [p x hx y hy] at ne
  exact ⟨collapse_nonzero a hx (left_ne_zero_of_mul ne),
    collapse_nonzero b hy (right_ne_zero_of_mul ne)⟩

omit [Fintype I] in
theorem Block.connected (m : Block w s A B) (p : Factors w l r s A B)
    (a : Full A) (b : Full B) (h : Connected (A*B)) :
    Connected (shrink l s A * shrink r s B) := by
  obtain ⟨a',b'⟩ := m.full p a b
  rw [p.shrink_mul]
  exact h.shrink (p.shrink_mul ▸ a'.mul b') m.ker

theorem Block.drop (m : Block w s A B) (p : Factors w l r s A B) :
    Rank (shrink l s A * shrink r s B) + s.card = Rank (A*B) + 1 := by
  rw [p.shrink_mul]
  exact shrink_rank m.yes m.weights m.ker

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
