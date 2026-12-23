import Mettapedia.Combinatorics.WitnessRigidity.RandomChoiceCells

/-!
# An explicit failure bound for any two group sizes
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
open Finset
open scoped Classical
open HierarchicalChoice
variable {A B W : Type*}
variable [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]


theorem fine_error :
    prob (fun z : Table A B W => ¬ Fine z) ≤
      Fintype.card A * ((3/4 : ℚ)^Fintype.card W)^Fintype.card B := by
  let P (i : A) (z : Table A B W) := ∀ j, ¬ Good (z j i)
  apply le_trans (b := prob (fun z => ∃ i, P i z))
  · apply mono
    intro z h
    simpa [Fine,P] using h
  exact (union P).trans (by simp [P,pair_miss])

theorem wide_error (j : B) :
    prob (fun z : Table A B W => ¬ Wide z j) ≤
      Fintype.card A * (2 * (1/2 : ℚ)^Fintype.card W) := by
  let P (i : A) (b : Bool) (z : Table A B W) := ∀ w, z j i w b ≠ true
  apply le_trans (b := prob (fun z => ∃ i b, P i b z))
  · apply mono
    intro z h
    unfold Wide at h
    push Not at h
    exact h
  apply (union (fun i z => ∃ b, P i b z)).trans
  apply le_trans (b := ∑ _i : A, 2 * (1/2 : ℚ)^Fintype.card W)
  · apply sum_le_sum
    intro i _
    exact (union (P i)).trans (by simp only [P,uncovered,sum_const,card_univ,nsmul_eq_mul];norm_num)
  simp

theorem joint_chance [Nonempty A] :
    prob (Joint (A := A) (B := B) (W := W)) ≤
      Fintype.card B * (1 - (3/4 : ℚ)^Fintype.card W)^Fintype.card A := by
  simp only [show Joint (A := A) (B := B) (W := W) = Common from
    funext (fun _ => propext together)]
  exact (union (fun j (z : Table A B W) => ∀ i, Good (z j i))).trans
    (by simp [one_group])

def error (p q r : ℕ) : ℚ :=
  (p * ((3/4 : ℚ)^r)^q + p * (2 * (1/2 : ℚ)^r)) + q * (1 - (3/4 : ℚ)^r)^p

theorem general [Nonempty A] [Nonempty B] :
    1 - error (Fintype.card A) (Fintype.card B) (Fintype.card W) ≤
      prob (Gap (A := A) (B := B) (W := W)) := by
  obtain ⟨j⟩ := ‹Nonempty B›
  let P (z : Table A B W) := ¬ Fine z
  let Q (z : Table A B W) := ¬ Wide z j
  have hh : prob (fun z : Table A B W => ¬ Gap z) ≤
      prob (fun z => (P z ∨ Q z) ∨ Joint z) := by
    apply mono
    intro z h
    by_contra! hbad
    exact h ⟨separate (not_not.mp hbad.1.1) (not_not.mp hbad.1.2),hbad.2⟩
  have hu : prob (fun z : Table A B W => ¬ Gap z) ≤
      error (Fintype.card A) (Fintype.card B) (Fintype.card W) := by
    apply (hh.trans (combine _ _)).trans
    exact add_le_add ((combine P Q).trans (add_le_add fine_error (wide_error j))) joint_chance
  rw [compl] at hu
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
