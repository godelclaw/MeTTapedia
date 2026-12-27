import Mettapedia.Combinatorics.WitnessRigidity.RectangleLawFrontier

/-!
# Total variation and the local absolute differences
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open Finset JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

noncomputable section

variable {C S : Type*} {u : X → C} {v : Y → C} {f : X → S} {g : Y → S}
variable {r s : ℝ}

def discrepancy (p : X → ℝ) (q : Y → ℝ) (u : X → C) (v : Y → C)
    (f : X → S) (g : Y → S) (c : C) :=
  ∑ i ∈ symbols f g, |count p u f c i - count q v g c i|

theorem count_sum (u : X → C) (f : X → S) (c : C) {t : Finset S}
    (ht : ∀ x, f x ∈ t) :
    ∑ i ∈ t, count p u f c i = size p u c := by
  simpa [size] using (split (u := u) p c (fun _ => True) ht).symm

theorem discrepancy_eq (c : C) :
    discrepancy p q u v f g c = 2 * pressure p q u v f g c - size p u c - size q v c := by
  have hl (x) : f x ∈ symbols f g := mem_union_left _ (mem_image_of_mem f (mem_univ x))
  have hr (y) : g y ∈ symbols f g := mem_union_right _ (mem_image_of_mem g (mem_univ y))
  rw [← count_sum u f c hl,← count_sum v g c hr,pressure,mul_sum,← sum_sub_distrib,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases le_total (count p u f c i) (count q v g c i) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right h]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left h]
    ring

theorem variation_eq (hp : Law p) (hq : Law q) (f : X → S) (g : Y → S) :
    2 * variation p q f g = ∑ i ∈ symbols f g, |size p f i - size q g i| := by
  let a := fun _ : X => ()
  let b := fun _ : Y => ()
  have h₀ : size p a () = 1 := by simp [size,mean,a,bit,hp.total]
  have h₁ : size q b () = 1 := by simp [size,mean,b,bit,hq.total]
  have ht : discrepancy p q a b f g () = ∑ i ∈ symbols f g, |size p f i - size q g i| := by
    simp [discrepancy,count,a,b,size]
  rw [← ht,discrepancy_eq,h₀,h₁,variation]
  unfold a b
  ring

theorem variation_le (hp : Law p) (hq : Law q)
    (h : ∀ x y, f x = g y → u x = v y) :
    variation p q u v ≤ variation p q f g := by
  apply (variation_iff hp hq).mp
  have he : Cuts p q (outside f g) (variation p q f g) := (variation_iff hp hq).mpr le_rfl
  intro A B hh
  exact he A B fun x y hx hy he => hh x y hx hy (h x y he)

end

end Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
