import Mettapedia.Combinatorics.WitnessRigidity.JointTestEvent

/-!
# Conditional requirements, including null conditions

Use direction +1 for an upper bound and −1 for a lower bound. Keeping
the test as a linear loss also handles conditions of probability zero.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Finset

open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

theorem bit_nonneg (hn : ∀ x, 0 ≤ p x) (A : X → Prop) : 0 ≤ mean p (bit A) := by
  refine sum_nonneg fun x _ => mul_nonneg (hn x) ?_
  unfold bit
  split <;> norm_num

theorem bit_mono (hn : ∀ x, 0 ≤ p x) {A B : X → Prop} (h : ∀ x, A x → B x) :
    mean p (bit A) ≤ mean p (bit B) := by
  apply mean_mono hn
  intro x
  by_cases hx : A x
  · simp [bit,hx,h x hx]
  simp [bit,hx]
  split <;> norm_num

structure Demand (Z : Type*) where
  event : Z → Prop
  given : Z → Prop
  limit : ℝ
  sign : ℝ

namespace Demand

def loss (D : Demand X) := D.sign •
  (bit (fun x => D.event x ∧ D.given x) - D.limit • bit D.given)

def Holds (D : Demand X) (p : X → ℝ) :=
  0 < mean p (bit D.given) →
    D.sign * (mean p (bit (fun x => D.event x ∧ D.given x)) / mean p (bit D.given) - D.limit) ≤ 0

theorem loss_iff (D : Demand X) (hn : ∀ x, 0 ≤ p x) :
    mean p D.loss ≤ 0 ↔ D.Holds p := by
  rw [loss,mean_scale,mean_sub,mean_scale]
  unfold Holds
  let c := mean p (bit D.given)
  let a := mean p (bit (fun x => D.event x ∧ D.given x))
  change D.sign * (a - D.limit * c) ≤ 0 ↔ (0 < c → D.sign * (a / c - D.limit) ≤ 0)
  rcases (bit_nonneg hn D.given).eq_or_lt with hc | hc
  · have ha : a = 0 := le_antisymm
      ((bit_mono hn (A := fun x => D.event x ∧ D.given x) (fun _ hx => hx.2)).trans_eq hc.symm)
      (bit_nonneg hn _)
    change 0 = c at hc
    simp [ha,← hc]
  change 0 < c at hc
  have he : D.sign * (a/c - D.limit) = D.sign * (a - D.limit*c) / c := by
    field_simp
  rw [imp_iff_right hc,he,div_le_iff₀ hc,zero_mul]

end Demand

end Mettapedia.Combinatorics.WitnessRigidity.JointTest
