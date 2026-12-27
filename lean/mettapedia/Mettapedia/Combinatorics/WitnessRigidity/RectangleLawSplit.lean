import Mettapedia.Combinatorics.WitnessRigidity.RectangleLawBand

/-!
# The price paid by a gap straddling a single class
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open Finset JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

noncomputable section

variable {C : Type*} {u : X → C} {v : Y → C} {e : X × Y → Prop}
variable {r s l k m : ℝ} {a : X → ℝ} {b : Y → ℝ}
variable {d w : ℝ}

theorem middle_add (hw : 0 ≤ w) (a : X → ℝ) (p : X → ℝ) (d : ℝ) :
    mean p (middle d w ∘ a) + mean p (ends d w ∘ a) = mean p a := by
  rw [← mean_add]
  congr 1
  funext x
  exact bands hw

theorem Tests.split (h : Tests p q u v e r s) (hp : Law p) (hq : Law q)
    (c : C) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 2*d+w) (hb : ∀ y, 0 ≤ b y ∧ b y ≤ 2*d+w)
    (ho : ∀ x, u x ≠ c → a x ≤ d+w) (ht : ∀ y, v y ≠ c → d ≤ b y)
    (he : ∀ x y, u x = v y → ¬e (x,y) → a x ≤ b y) :
    mean p a - mean q b ≤ d*(r+2*s) +
      (mean p (middle d w ∘ a) - mean q (middle d w ∘ b)) := by
  have hn := h.centered hp hq c hd (a := ends d w ∘ a) (b := ends d w ∘ b)
    (fun x => ends_range hd (ha x)) (fun y => ends_range hd (hb y))
    (fun x hx => ends_lo (ho x hx)) (fun y hy => ends_hi (ht y hy))
    (fun x y hv hn => ends_mono _ _ (he x y hv hn))
  linarith [middle_add hw a p d, middle_add hw b q d]

omit [Fintype X] [Fintype Y] in
theorem middle_gap (hw : 0 ≤ w) (d : ℝ) (a : X → ℝ) (b : Y → ℝ) (x : X) (y : Y) :
    (middle d w ∘ a) x - (middle d w ∘ b) y ≤ w :=
  (sub_le_self _ (middle_range hw d (b y)).1).trans (middle_range hw d (a x)).2

theorem Tests.inner_band (h : Tests p q u v e r s) (hp : Law p) (hq : Law q)
    (c : C) (hw : 0 ≤ w)
    (ho : ∀ x, u x ≠ c → a x ≤ d) (ht : ∀ y, v y ≠ c → d+w ≤ b y)
    (he : ∀ x y, u x = v y → ¬e (x,y) → a x ≤ b y) :
    mean p (middle d w ∘ a) - mean q (middle d w ∘ b) ≤ w*s := by
  apply h.inner.compare hp hq hw
  apply indicator_bound (middle_gap hw d a b)
  intro x y hn
  simp only [inside,not_and] at hn
  simp only [Function.comp_apply]
  by_cases hx : u x = c
  · by_cases hy : v y = c
    · have hxy := hx.trans hy.symm
      exact middle_mono _ _ (he x y hxy (hn hxy))
    · rw [middle_hi (ht y hy)]
      exact (middle_range hw d (a x)).2
  · rw [middle_lo hw (ho x hx)]
    exact (middle_range hw d (b y)).1

end

end Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
