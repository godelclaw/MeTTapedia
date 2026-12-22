import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-!
# Paying for zeros with their multiplicities

Reading one trit may identify any two inputs. If an input of
multiplicity a receives weight 3⁻ᵃ, the sum of maximal weights in
the fibres is at least the number of readings times (2/3) to the
total multiplicity. We phrase the result for any upper bounds on
the respective fibre maxima.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Jet
open Finset
open scoped Classical
abbrev F := ZMod 3
abbrev Point (n : ℕ) := Fin n → F
abbrev Test (n : ℕ) := MvPolynomial (Fin n) F

def pay (a : ℕ) : ℚ := (1/3 : ℚ)^a
def rate (a : ℕ) : ℚ := (2/3 : ℚ)^a

theorem pay_pos (a : ℕ) : 0 < pay a := by unfold pay; positivity
theorem rate_pos (a : ℕ) : 0 < rate a := by unfold rate; positivity

theorem rate_anti {a b : ℕ} (h : a ≤ b) : rate b ≤ rate a :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem pay_add (a b : ℕ) : pay (a+b) = pay a * pay b := pow_add _ _ _
theorem rate_add (a b : ℕ) : rate (a+b) = rate a * rate b := pow_add _ _ _

theorem size : Fintype.card F = 3 := ZMod.card _

variable {Y : Type*}

theorem loss (f : F → Y) (w : Y → ℚ) (a : F → ℕ)
    (h : ∀ i, pay (a i) ≤ w (f i)) :
    (#(univ.image f) : ℚ) - 2/3 * ∑ i, (a i : ℚ) ≤ ∑ y ∈ univ.image f, w y := by
  let l := fun y => max (1 - w y) 0
  have b : ∑ y ∈ univ.image f, l y ≤ ∑ i, l (f i) :=
    sum_image_le_of_nonneg fun _ _ => le_max_right _ _
  have c : ∑ i, l (f i) ≤ 2/3 * ∑ i, (a i : ℚ) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => max_le ?_ (by positivity)
    have t := h i
    have e := (pay_pos _).trans_le t
    by_cases v : 2 ≤ a i
    · have v' : (2 : ℚ) ≤ a i := by exact_mod_cast v
      linarith
    have v' : a i = 0 ∨ a i = 1 := by omega
    rcases v' with r|r <;> rw [r] at t ⊢ <;> norm_num [pay] at * <;> linarith
  have d : ∑ y ∈ univ.image f, (1 - w y) ≤ ∑ y ∈ univ.image f, l y :=
    sum_le_sum fun _ _ => le_max_left _ _
  rw [sum_sub_distrib] at d
  simp only [sum_const,nsmul_eq_mul,mul_one] at d
  linarith

theorem scalar (f : F → Y) (w : Y → ℚ) (a : F → ℕ)
    (h : ∀ i, pay (a i) ≤ w (f i)) :
    (#(univ.image f) : ℚ) * rate (∑ i, a i) ≤ ∑ y ∈ univ.image f, w y := by
  induction hn : ∑ i, a i using Nat.strong_induction_on generalizing w a
  next n ih =>
    by_cases z : ∃ i, a i = 0
    · obtain ⟨i, e⟩ := z
      have u : 1 ≤ ∑ y ∈ univ.image f, w y := by
        have t := h i
        rw [e, show pay 0 = 1 by norm_num [pay]] at t
        refine t.trans (single_le_sum ?_ (mem_image_of_mem f (mem_univ i)))
        intro y j
        obtain ⟨x,_,rfl⟩ := mem_image.mp j
        exact (pay_pos _).le.trans (h x)
      have k := loss f w a h
      rw [← Nat.cast_sum,hn] at k
      have v : #(univ.image f) ≤ 3 := card_image_le.trans (by rw [card_univ,size])
      have v' : (#(univ.image f) : ℚ) ≤ 3 := by exact_mod_cast v
      by_cases big : 3 ≤ n
      · have d := mul_le_mul_of_nonneg_left (rate_anti big)
          (Nat.cast_nonneg (α := ℚ) #(univ.image f))
        rw [show rate 3 = 8/27 by norm_num [rate]] at d
        linarith
      have cases : #(univ.image f) = 0 ∨ #(univ.image f) = 1 ∨
          #(univ.image f) = 2 ∨ #(univ.image f) = 3 := by omega
      have t : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases t with rfl|rfl|rfl <;> rcases cases with r|r|r|r <;>
        rw [r] at k ⊢ <;> norm_num [rate] at k ⊢ <;> linarith
    · push Not at z
      let b := fun i => a i - 1
      have e : ∀ i, a i = b i + 1 := by intro i; unfold b; specialize z i; omega
      have q : (∑ i, b i) + 3 = n := by
        conv_rhs => rw [← hn]
        simp_rw [e, sum_add_distrib, sum_const,card_univ,size]
        simp
      have c : ∀ i, pay (b i) ≤ 3 * w (f i) := by
        intro i
        have j := h i
        rw [e,pay_add,show pay 1 = 1/3 by norm_num [pay]] at j
        linarith
      have k := ih (∑ i, b i) (by omega) (fun y => 3 * w y) b c rfl
      rw [← mul_sum] at k
      rw [← q,rate_add,show rate 3 = 8/27 by norm_num [rate]]
      have t := mul_nonneg (Nat.cast_nonneg (α := ℚ) #(univ.image f))
        (rate_pos (∑ i, b i)).le
      linarith

end Mettapedia.Combinatorics.WitnessRigidity.Jet
