import Mettapedia.Combinatorics.WitnessRigidity.RectangleLawSector

/-!
# Bounding a price concentrated in one public class
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open Finset JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

noncomputable section

variable {C : Type*} {u : X → C} {v : Y → C} {e : X × Y → Prop}
variable {r s l k m : ℝ} {a : X → ℝ} {b : Y → ℝ}

theorem Cuts.nonneg {bad : X × Y → Prop} (h : Cuts p q bad r) : 0 ≤ r := by
  have he := h (fun _ => False) (fun _ => False) (fun _ _ h => h.elim)
  simpa [mean,bit] using he

theorem Tests.centered (h : Tests p q u v e r s) (hp : Law p) (hq : Law q)
    (c : C) (hl : 0 ≤ l)
    (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 2*l) (hb : ∀ y, 0 ≤ b y ∧ b y ≤ 2*l)
    (ho : ∀ x, u x ≠ c → a x ≤ l) (ht : ∀ y, v y ≠ c → l ≤ b y)
    (he : ∀ x y, u x = v y → ¬ e (x,y) → a x ≤ b y) :
    mean p a - mean q b ≤ l * (r + 2*s) := by
  have h₀ (x) : 0 ≤ fill u c a 0 x ∧ fill u c a 0 x ≤ 2*l := by
    unfold fill
    split
    · exact ha x
    · constructor <;> linarith
  have h₁ (y) : 0 ≤ fill v c b (2*l) y ∧ fill v c b (2*l) y ≤ 2*l := by
    unfold fill
    split
    · exact hb y
    · constructor <;> linarith
  have h₂ (x y) (hs : fill v c b (2*l) y < fill u c a 0 x) : e (x,y) := by
    by_cases hx : u x = c
    · by_cases hy : v y = c
      · simp only [fill,hx,hy,ite_true] at hs
        exact not_not.mp fun hn => hs.not_ge (he x y (hx.trans hy.symm) hn)
      · rw [fill,ite_eq_right hy] at hs
        exact (hs.not_ge (h₀ x).2).elim
    · rw [show fill u c a 0 x = 0 by simp [fill,hx]] at hs
      exact (hs.not_ge (h₁ y).1).elim
  have hm := (h.sector c).threshold (h.sector c).nonneg (by linarith : 0 ≤ 2*l) h₀ h₁ h₂
  rw [part_fill,part_fill] at hm
  have hn : mean p a ≤ mean p (fill u c a l) := by
    apply mean_mono hp.nn
    intro x
    unfold fill
    split
    · exact le_rfl
    · next hh => exact ho x hh
  have hu : mean q (fill v c b l) ≤ mean q b := by
    apply mean_mono hq.nn
    intro y
    unfold fill
    split
    · exact le_rfl
    · next hh => exact ht y hh
  rw [mean_fill hp] at hn
  rw [mean_fill hq] at hu
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
