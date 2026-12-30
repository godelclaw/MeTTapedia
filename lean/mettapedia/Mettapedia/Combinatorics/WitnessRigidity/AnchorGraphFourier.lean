import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphWalsh

/-!
# Certifying all repetitions by one signed sum per frequency
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I A : Type*} [Fintype I] {y z : Bits I}

variable {T : Type*} [Fintype T] {p : T → Bits I} {w : T → ℤ}
variable {R : Bits I → Bits I → Prop}

def spectrum (p : T → Bits I) (w : T → ℤ) (m : Bits I) :=
  ∑ t, w t * walsh m (p t)

def value (p : T → Bits I) (w : T → ℤ) (v : Bits I) :=
  ∑ t, if p t = v then w t else 0

@[simp] theorem spectrum_zero :
    spectrum p w (origin I) = ∑ t, w t := by simp [spectrum]

theorem expand_form (p : T → Bits I) (w : T → ℤ) (y z : Bits I) :
    form (spectrum p w) walsh y z = value p w (add y z) * Fintype.card (Bits I) := by
  unfold form spectrum value
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  have he (m) : w t * walsh m (p t) * walsh m y * walsh m z =
      w t * (walsh m (p t) * walsh m (add y z)) := by rw [walsh_add];ring
  simp_rw [he,← mul_sum,orthogonal]
  split <;> simp

theorem certificate (h : ∀ m, 0 ≤ spectrum p w m)
    (hs : ∀ y z t, p t = add y z → R y z) :
    Certificate R (spectrum p w) walsh (origin I)
      (value p w (origin I) * Fintype.card (Bits I)) := by
  refine ⟨h,trivial_character,?_,?_⟩
  · intro y
    rw [expand_form,add_self]
  intro y z hn
  rw [expand_form]
  have hh (t) : p t ≠ add y z := fun ht => hn (hs y z t ht)
  simp [value,hh]

theorem fourier_bound [Fintype A] {K : Type*} [Fintype K]
    (h : ∀ m, 0 ≤ spectrum p w m) (hs : ∀ y z t, p t = add y z → R y z)
    {f : (A → Bits I) → K} (hf : Proper (Power A R) f) :
    (∑ t, w t) ^ Fintype.card A ≤
      (Fintype.card K : ℤ) * value p w (origin I) ^ Fintype.card A := by
  have he := (certificate h hs).powers hf
  rw [spectrum_zero,mul_pow,mul_pow,← mul_assoc] at he
  have hn : (0 : ℤ) < Fintype.card (Bits I) := by exact_mod_cast Fintype.card_pos
  exact le_of_mul_le_mul_right he (pow_pos hn _)

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
