import Mettapedia.Combinatorics.WitnessRigidity.RectangleLawLayers

/-!
# Forbidden rectangles control every bounded separating potential
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open Finset JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

noncomputable section

variable {bad : X × Y → Prop} {r c : ℝ}

def Cuts (p : X → ℝ) (q : Y → ℝ) (bad : X × Y → Prop) (r : ℝ) :=
  ∀ (A : X → Prop) (B : Y → Prop), (∀ x y, A x → ¬ B y → bad (x,y)) →
    mean p (bit A) - mean q (bit B) ≤ r

theorem cuts_of_joint (hj : Joint p q π) (hc : mean π (bit bad) ≤ r) :
    Cuts p q bad r := by
  intro A B h
  rw [← hj.left,← hj.right,← mean_sub]
  apply le_trans _ hc
  apply mean_mono hj.nn
  rintro ⟨x,y⟩
  have := h x y
  simp only [Pi.sub_apply,bit]
  split_ifs <;> norm_num
  tauto

theorem Cuts.threshold (h : Cuts p q bad r) (hr : 0 ≤ r)
    {f : X → ℝ} {g : Y → ℝ} (hc : 0 ≤ c)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ c) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ c)
    (hb : ∀ x y, g y < f x → bad (x,y)) :
    mean p f - mean q g ≤ c * r := by
  let s := univ.image f ∪ univ.image g
  have hs : ∀ a ∈ s, 0 ≤ a ∧ a ≤ c := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact hf x
    · obtain ⟨y,_,rfl⟩ := mem_image.mp h
      exact hg y
  obtain ⟨w,hw,he,hu⟩ := layers s (fun a ha => (hs a ha).1)
  have hl (x) : f x ∈ s := mem_union_left _ (mem_image_of_mem f (mem_univ x))
  have hm (y) : g y ∈ s := mem_union_right _ (mem_image_of_mem g (mem_univ y))
  rw [mean_layers he hl,mean_layers he hm,← sum_sub_distrib]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hu c hc (fun a ha => (hs a ha).2)) hr)
  rw [sum_mul]
  apply sum_le_sum
  intro t ht
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hw t ht)
  exact h _ _ (fun x y hx hy => hb x y ((lt_of_not_ge hy).trans_le hx))

end

end Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
