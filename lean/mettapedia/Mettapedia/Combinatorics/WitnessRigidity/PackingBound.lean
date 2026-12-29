import Mettapedia.Combinatorics.WitnessRigidity.SpliceTensor

/-!
# Weighted orthogonal certificates for packing product boxes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PackingBound
open Finset
open scoped Classical BigOperators

noncomputable section

variable {F G T Y J : Type*} [Fintype F] [Fintype G] [Fintype Y] [Fintype J]
variable {w : F → ℚ} {h : F → ℚ} {v : T → F → ℚ}
variable {R : T → T → Prop} {u : T → ℚ}

def dot (w a b : F → ℚ) := ∑ i, w i * (a i * b i)

theorem dot_nonneg (hw : ∀ i, 0 ≤ w i) (a : F → ℚ) : 0 ≤ dot w a a :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (mul_self_nonneg _)

theorem dot_comm (a b : F → ℚ) : dot w a b = dot w b a :=
  sum_congr rfl fun _ _ => by rw [mul_comm (a _) (b _)]

theorem dot_sum (a : F → ℚ) (b : Y → F → ℚ) :
    dot w a (fun i => ∑ y, b y i) = ∑ y, dot w a (b y) := by
  simp only [dot,mul_sum]
  rw [sum_comm]

theorem dot_square (a b : F → ℚ) :
    dot w (a-b) (a-b) = dot w a a - 2*dot w a b + dot w b b := by
  simp only [dot,Pi.sub_apply,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem packing (hw : ∀ i, 0 ≤ w i) (h : F → ℚ) (v : Y → F → ℚ)
    (hd : ∀ y, dot w (v y) (v y) ≤ dot w h (v y))
    (ho : ∀ x y, x ≠ y → dot w (v x) (v y) = 0) :
    ∑ y, dot w h (v y) ≤ dot w h h := by
  let a := fun i => ∑ y, v y i
  have he : dot w a a ≤ dot w h a := by
    rw [show dot w a a = ∑ y, dot w a (v y) from dot_sum a v,
      show dot w h a = ∑ y, dot w h (v y) from dot_sum h v]
    apply sum_le_sum
    intro y _
    rw [dot_comm,show dot w (v y) a = ∑ x, dot w (v y) (v x) from dot_sum (v y) v,
      sum_eq_single y]
    · exact hd _
    · exact fun x _ hx => ho _ _ (Ne.symm hx)
    simp
  have hh := dot_nonneg hw (h-a)
  rw [dot_square] at hh
  rw [← dot_sum h v]
  change dot w h a ≤ _
  linarith only [hh,he]

def power (J : Type*) [Fintype J] (a : F → ℚ) (x : J → F) := ∏ j, a (x j)

def productVector (v : T → F → ℚ) (t : J → T) (x : J → F) := ∏ j, v (t j) (x j)

theorem dot_power (v₁ v₂ : T → F → ℚ) (s t : J → T) :
    dot (power J w) (productVector v₁ s) (productVector v₂ t) =
      ∏ j, dot w (v₁ (s j)) (v₂ (t j)) := by
  unfold dot
  rw [Fintype.prod_sum]
  simp only [power,productVector,prod_mul_distrib]

end

end Mettapedia.Combinatorics.WitnessRigidity.PackingBound
