import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderSigns

/-!
# Additive prices with complementary internal skew and large crossing costs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable {H I : Type*}

structure Frame (X H : Type*) where
  group : X → H
  good : X → X → Prop
  refl : ∀ i, good i i
  sym : ∀ i j, good i j → good j i
  skew : X → X → ℤ
  flip : ∀ i j, skew j i = -skew i j
  index : X → X → ℕ
  unit : ∀ x y, group x = group y → x ≠ y → |skew x y| = 2^index x y
  separate : ∀ x y z w, group x = group y → group z = group w →
    group x = group z → index x y = index z w → x = z ∧ y = w ∨ x = w ∧ y = z

namespace Frame

variable (F : Frame X H) {A d : ℝ}

def base (d : ℝ) (x y : X) :=
  if x = y then (0 : ℝ) else if F.good x y then 2 else -d

theorem base_abs (ha : 2 ≤ A) (hd : 0 < d) (hu : d ≤ A) (x y : X) :
    |F.base d x y| ≤ A := by
  unfold base
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem base_sym (d : ℝ) (x y : X) : F.base d x y = F.base d y x := by
  simp only [base,show x = y ↔ y = x from eq_comm,show F.good x y ↔ F.good y x from
    ⟨F.sym x y,F.sym y x⟩]

theorem diagonal (x : X) : F.skew x x = 0 := by
  have := F.flip x x
  omega

variable [Fintype X]

def scale (X : Type*) [Fintype X] (A : ℝ) := Fintype.card X * A + 1

def ceiling (A : ℝ) := 2 + scale X A * ∑ i : X, ∑ j : X, |(F.skew i j : ℝ)|

def outside (A : ℝ) := Fintype.card X * F.ceiling A + A

def price (A d : ℝ) (x y : X) :=
  if F.group x = F.group y then F.base d x y + scale X A * (F.skew x y : ℝ) else -F.outside A

theorem norm (A d : ℝ) : Normal (F.price A d) := by
  intro i
  simp [price,base,F.diagonal]

theorem scale_pos (ha : 2 ≤ A) : 0 < scale X A := by
  have : 0 < A := by linarith
  unfold scale
  positivity

theorem ceiling_pos (ha : 2 ≤ A) : 0 < F.ceiling A := by
  exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (scale_pos ha).le
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _))

theorem outside_ge (ha : 2 ≤ A) : A ≤ F.outside A := by
  have := F.ceiling_pos ha
  exact le_add_of_nonneg_left (by positivity)

theorem upper (ha : 2 ≤ A) (hd : 0 < d) (x y : X) : F.price A d x y ≤ F.ceiling A := by
  rw [price]
  split
  · have hh : F.base d x y ≤ 2 := by
      unfold base
      split_ifs <;> linarith
    have hu : (F.skew x y : ℝ) ≤ ∑ i : X, ∑ j : X, |(F.skew i j : ℝ)| := by
      apply (le_abs_self _).trans
      apply le_trans (b := ∑ j : X, |(F.skew x j : ℝ)|)
      · exact single_le_sum (f := fun j => |(F.skew x j : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ y)
      exact single_le_sum (f := fun i => ∑ j : X, |(F.skew i j : ℝ)|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ x)
    exact add_le_add hh (mul_le_mul_of_nonneg_left hu (scale_pos ha).le)
  linarith [F.outside_ge ha,F.ceiling_pos ha]

end Frame
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
