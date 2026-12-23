import Mettapedia.Combinatorics.WitnessRigidity.JointTestMarginals

/-!
# Event probabilities and binary observation costs
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Finset

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}
open scoped Classical

def bit (s : X → Prop) (x : X) : ℝ := if s x then 1 else 0

def mismatch (s : X → Prop) (t : Y → Prop) (z : X × Y) : ℝ :=
  if s z.1 ↔ t z.2 then 0 else 1

theorem mean_mono {f g : X → ℝ} (hn : ∀ x, 0 ≤ p x) (h : ∀ x, f x ≤ g x) :
    mean p f ≤ mean p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hn x)

theorem mean_sub (p f g : X → ℝ) : mean p (f - g) = mean p f - mean p g := by
  simp [mean,mul_sub,sum_sub_distrib]

theorem event_zero (hn : ∀ x, 0 ≤ p x) (s : X → Prop) :
    mean p (bit s) ≤ 0 ↔ ∀ x, 0 < p x → ¬ s x := by
  have hh (x : X) : 0 ≤ p x * bit s x := by
    unfold bit
    split
    · simpa using hn x
    simp
  constructor
  · intro h x hx hs
    have hc : p x * bit s x ≤ mean p (bit s) :=
      single_le_sum (f := fun z => p z * bit s z) (fun z _ => hh z) (mem_univ x)
    exact hx.not_ge (by simpa [bit,hs] using hc.trans h)
  · intro h
    apply sum_nonpos
    intro x _
    rcases (hn x).eq_or_lt with he | hp
    · simp [← he]
    simp [bit,h x hp]

omit [Fintype X] [Fintype Y] in
theorem mismatch_not (s : X → Prop) (t : Y → Prop) :
    mismatch s (fun y => ¬ t y) = (fun _ => 1) - mismatch s t := by
  ext ⟨x,y⟩
  by_cases hs : s x <;> by_cases ht : t y <;> simp [mismatch,hs,ht]

omit [Fintype X] [Fintype Y] in
theorem mismatch_eq (s : X → Prop) (t : Y → Prop) :
    mismatch s t = (fun z => bit s z.1) + (fun z => bit t z.2) -
      (2:ℝ) • bit (fun z => s z.1 ∧ t z.2) := by
  ext ⟨x,y⟩
  by_cases hs : s x <;> by_cases ht : t y <;> norm_num [mismatch,hs,ht,bit]

theorem Joint.mismatch_mean (h : Joint p q π) (s : X → Prop) (t : Y → Prop) :
    mean π (mismatch s t) = mean p (bit s) + mean q (bit t) -
      2 * mean π (bit (fun z => s z.1 ∧ t z.2)) := by
  rw [mismatch_eq, mean_sub, mean_add, mean_scale,h.left,h.right]

theorem Joint.singleton_cost (h : Joint p q π) (x : X) (y : Y) :
    mean π (mismatch (· = x) (· = y)) = p x + q y - 2*π (x,y) := by
  rw [h.mismatch_mean]
  simp [mean,bit,mul_ite]
  rw [sum_eq_single (x,y)]
  · simp
  · intro z _ hz
    simp [show ¬(z.1 = x ∧ z.2 = y) from fun he => hz (Prod.ext he.1 he.2)]
  simp

end Mettapedia.Combinatorics.WitnessRigidity.JointTest
