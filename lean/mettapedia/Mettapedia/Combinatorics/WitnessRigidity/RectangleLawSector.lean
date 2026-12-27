import Mettapedia.Combinatorics.WitnessRigidity.RectangleLawTwo

/-!
# Two budgets give a local inequality with coefficient two
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open Finset JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

noncomputable section

variable {C : Type*} {u : X → C} {v : Y → C} {e : X × Y → Prop}
variable {r s l k m : ℝ} {a : X → ℝ} {b : Y → ℝ}

def fill (u : X → C) (c : C) (a : X → ℝ) (d : ℝ) (x : X) :=
  if u x = c then a x else d

theorem mean_fill (hp : Law p) (u : X → C) (c : C) (a : X → ℝ) (d : ℝ) :
    mean p (fill u c a d) = mean (part p u c) a + (1 - size p u c) * d := by
  rw [size,← complement hp]
  simp only [mean,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by by_cases h : u x = c <;> simp [fill,part,h,bit]

theorem part_fill (p : X → ℝ) (u : X → C) (c : C) (a : X → ℝ) (d : ℝ) :
    mean (part p u c) (fill u c a d) = mean (part p u c) a := by
  exact sum_congr rfl fun x _ => by by_cases h : u x = c <;> simp [fill,part,h]

omit [Fintype X] [Fintype Y] in
theorem sector_price {A : X → Prop} {B : Y → Prop}
    (h : ∀ x y, A x → ¬ B y → e (x,y)) (c : C) :
    Dual u v e 1 2 (fill u c ((2:ℝ) • bit A) 1) (fill v c ((2:ℝ) • bit B) 1) := by
  intro x y
  by_cases hu : u x = c
  · by_cases hv : v y = c
    · have he := h x y
      simp only [fill,hu,hv,ite_true,Pi.smul_apply,smul_eq_mul,bit,inside,outside]
      split_ifs <;> norm_num <;> tauto
    · simp [fill,hu,hv,bit,inside,outside,Ne.symm hv]
      split <;> norm_num
  · by_cases hv : v y = c
    · simp [fill,hu,hv,bit,inside,outside]
      split <;> norm_num
    · simp only [fill,ite_eq_right hu,ite_eq_right hv,bit]
      split_ifs <;> norm_num

theorem Fits.tests (h : Fits p q u v e r s) (hp : Law p) (hq : Law q) :
    Tests p q u v e r s := by
  obtain ⟨π,hπ,hr,hs⟩ := h
  refine ⟨cuts_of_joint hπ hr,cuts_of_joint hπ hs,cuts_of_joint hπ ?_,?_⟩
  · have hh : bit (either u v e) = bit (outside u v) + bit (inside u v e) := by
      funext z
      by_cases he : u z.1 = v z.2 <;> simp [bit,either,inside,outside,he]
    rw [hh,mean_add]
    exact add_le_add hr hs
  · intro c A B he
    have hh := (sector_price (u := u) (v := v) he c).weak hπ
    rw [mean_fill hp,mean_fill hq,mean_scale,mean_scale] at hh
    linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
