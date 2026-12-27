import Mettapedia.Combinatorics.WitnessRigidity.RectangleLawCentered

/-!
# Bounds from a single price
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open Finset JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

noncomputable section

variable {C : Type*} {u : X → C} {v : Y → C} {e : X × Y → Prop}
variable {r s l k m : ℝ} {a : X → ℝ} {b : Y → ℝ}

theorem negate (p : X → ℝ) (a : X → ℝ) : mean p (-a) = -mean p a := by
  simp [mean,mul_neg,sum_neg_distrib]

theorem Cuts.compare {bad : X × Y → Prop} (h : Cuts p q bad r)
    (hp : Law p) (hq : Law q) (hl : 0 ≤ l)
    (he : ∀ x y, a x - b y ≤ l * bit bad (x,y)) :
    mean p a - mean q b ≤ l * r := by
  have hh := h.potential h.nonneg hp hq hl (a := a) (b := -b)
    (by simpa only [Pi.neg_apply,sub_eq_add_neg] using he)
  rwa [negate,← sub_eq_add_neg] at hh

omit [Fintype X] [Fintype Y] in
theorem indicator_bound {bad : X × Y → Prop}
    (hd : ∀ x y, a x - b y ≤ l) (he : ∀ x y, ¬bad (x,y) → a x ≤ b y)
    (x : X) (y : Y) : a x - b y ≤ l * bit bad (x,y) := by
  by_cases hh : bad (x,y)
  · simpa [bit,hh] using hd x y
  · simpa [bit,hh] using he x y hh

theorem Tests.full (h : Tests p q u v e r s) (hp : Law p) (hq : Law q) (hl : 0 ≤ l)
    (hd : ∀ x y, a x - b y ≤ l)
    (he : ∀ x y, u x = v y → ¬e (x,y) → a x ≤ b y) :
    mean p a - mean q b ≤ l * (r+s) := by
  apply h.both.compare hp hq hl
  apply indicator_bound hd
  intro x y hh
  simp [either] at hh
  exact he x y hh.1 hh.2

end

end Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
