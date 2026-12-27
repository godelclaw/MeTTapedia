import Mettapedia.Combinatorics.WitnessRigidity.JointTestConditional
import Mettapedia.Combinatorics.WitnessRigidity.JointTestDuality

/-!
# A finite threshold decomposition of bounded prices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open Finset JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

noncomputable section

theorem layers (s : Finset ℝ) (hn : ∀ t ∈ s, 0 ≤ t) :
    ∃ w : ℝ → ℝ, (∀ t ∈ s, 0 ≤ w t) ∧
      (∀ t ∈ s, ∑ u ∈ s, (if u ≤ t then w u else 0) = t) ∧
      ∀ a, 0 ≤ a → (∀ t ∈ s, t ≤ a) → ∑ t ∈ s, w t ≤ a := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨0,by simp,by simp,by simp⟩
  | insert x s hx ih =>
    have hnx := hn x (mem_insert_self _ _)
    have hne : x ∉ s := fun h => (hx x h).false
    obtain ⟨w,hw,he,hu⟩ := ih (fun _ h => hn _ (mem_insert_of_mem h))
    let v := Function.update w x (x - ∑ t ∈ s, w t)
    have eq (t : ℝ) (ht : t ∈ s) : v t = w t := Function.update_of_ne (hx t ht).ne _ _
    have vx : v x = x - ∑ t ∈ s, w t := Function.update_self _ _ _
    have tot : ∑ t ∈ insert x s, v t = x := by
      rw [sum_insert hne,vx,sum_congr rfl eq,sub_add_cancel]
    refine ⟨v,?_,?_,fun a _ h => tot.trans_le (h x (mem_insert_self _ _))⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl|hs
      · rw [vx]
        exact sub_nonneg.mpr (hu _ hnx (fun _ h => (hx _ h).le))
      · rw [eq t hs]
        exact hw t hs
    · intro t ht
      rcases mem_insert.mp ht with rfl|hs
      · refine Eq.trans (sum_congr rfl ?_) tot
        intro u hu
        exact ite_eq_left ((mem_insert.mp hu).elim Eq.le fun h => (hx _ h).le)
      · rw [sum_insert hne,ite_eq_right (not_le.mpr (hx _ hs)),zero_add]
        exact Eq.trans (sum_congr rfl (fun u hu => by rw [eq u hu])) (he t hs)

theorem mean_layers {s : Finset ℝ} {w : ℝ → ℝ}
    (he : ∀ t ∈ s, ∑ u ∈ s, (if u ≤ t then w u else 0) = t)
    {f : X → ℝ} (hf : ∀ x, f x ∈ s) (p : X → ℝ) :
    mean p f = ∑ u ∈ s, w u * mean p (bit fun x => u ≤ f x) := by
  simp only [mean,mul_sum]
  rw [sum_comm (s := s)]
  apply sum_congr rfl
  intro x _
  calc
    _ = p x * (∑ u ∈ s, if u ≤ f x then w u else 0) := by rw [he _ (hf x)]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro u _
      by_cases h : u ≤ f x <;> simp [bit,h,mul_comm]

end

end Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
