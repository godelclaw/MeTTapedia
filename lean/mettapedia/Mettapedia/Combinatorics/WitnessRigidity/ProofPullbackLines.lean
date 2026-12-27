import Mettapedia.Combinatorics.WitnessRigidity.ComparisonReuse

/-!
# Cutting Planes lines with integer scores and binary inference
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open Finset Mettapedia.Combinatorics.WitnessRigidity.Comparison
open scoped Classical

variable {X Y I : Type*}

noncomputable section

structure Line (I : Type*) where
  score : Score I
  integral : affine score
  bound : ℤ

def Line.holds (L : Line I) (z : Cube I) : Prop := L.bound ≤ L.score z

def ceiling (c d : ℤ) := -((-c) / d)

theorem round {c d u : ℤ} (pos : 0 < d) :
    ceiling c d ≤ u ↔ c ≤ u * d := by
  have e := Int.le_ediv_iff_mul_le (a := -u) (b := -c) pos
  rw [Int.neg_mul] at e
  unfold ceiling
  omega

/-- Two parents may be the same line. Division requires an integral
quotient score and a strictly positive divisor. -/
inductive Rule (L R T : Line I) : Prop
  | combine (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (score : ∀ z, T.score z = a * L.score z + b * R.score z)
      (price : T.bound ≤ a * L.bound + b * R.bound)
  | divide (d : ℤ) (pos : 0 < d)
      (score : ∀ z, L.score z = T.score z * d)
      (price : T.bound = ceiling L.bound d)

def entails (L R T : Line I) :=
  ∀ z, L.holds z → R.holds z → T.holds z

theorem division {L T : Line I} {d : ℤ} (pos : 0 < d)
    (score : ∀ z, L.score z = T.score z * d)
    (price : T.bound = ceiling L.bound d) (z : Cube I) :
    T.holds z ↔ L.holds z := by
  unfold Line.holds
  rw [price,round pos,score]

theorem Rule.sound {L R T : Line I} (r : Rule L R T) : entails L R T := by
  intro z l a
  cases r with
  | combine m n hm hn score price =>
    unfold Line.holds
    rw [score]
    exact price.trans (Int.add_le_add (Int.mul_le_mul_of_nonneg_left l hm)
      (Int.mul_le_mul_of_nonneg_left a hn))
  | divide d pos score price => exact (division pos score price z).mpr l

abbrev Conditions (I : Type*) := (Cube I → Prop) → Prop

/-- Length counts all lines, including any repeated assumptions. -/
structure Refutes (A : Conditions I) (n : ℕ) (D : ℕ → Line I) : Prop where
  positive : 0 < n
  steps : ∀ i, i < n → A (D i).holds ∨
    ∃ j k, j < i ∧ k < i ∧ entails (D j) (D k) (D i)
  last : ∀ z, ¬(D (n-1)).holds z

theorem syntactic {A : Conditions I} {n : ℕ} {D : ℕ → Line I}
    (positive : 0 < n)
    (steps : ∀ i, i < n → A (D i).holds ∨
      ∃ j k, j < i ∧ k < i ∧ Rule (D j) (D k) (D i))
    (last : ∀ z, ¬(D (n-1)).holds z) : Refutes A n D := by
  refine ⟨positive,fun i hi => ?_,last⟩
  rcases steps i hi with a|⟨j,k,l,r,h⟩
  · exact Or.inl a
  exact Or.inr ⟨j,k,l,r,h.sound⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
