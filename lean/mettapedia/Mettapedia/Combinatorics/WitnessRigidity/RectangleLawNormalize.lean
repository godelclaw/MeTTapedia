import Mettapedia.Combinatorics.WitnessRigidity.RectangleLawHigh

/-!
# An arbitrary nonnegative price combination
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open Finset JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

noncomputable section

variable {C : Type*} {u : X → C} {v : Y → C} {e : X × Y → Prop}
variable {r s l k m : ℝ} {a : X → ℝ} {b : Y → ℝ}

omit [Fintype X] [Fintype Y] in
theorem Dual.normalize (hd : Dual u v e l k a b) (hl : 0 ≤ l) (hk : 0 ≤ k)
    {i : X} {j : Y} (hi : ∀ x, a x ≤ a i) (hj : ∀ y, b j ≤ b y)
    (hm : 0 ≤ m) (he : a i - b j = m) :
    Dual u v e l k (fun x => max 0 (a x - b j)) (fun y => min m (b y - b j)) := by
  intro x y
  have nn (P : X × Y → Prop) : 0 ≤ bit P (x,y) := by unfold bit; split <;> norm_num
  have hz := add_nonneg (mul_nonneg hl (nn (outside u v)))
    (mul_nonneg hk (nn (inside u v e)))
  simp only [min_def,max_def]
  split_ifs <;> linarith [hi x,hj y,hd x y]

theorem Tests.bound (h : Tests p q u v e r s) (hp : Law p) (hq : Law q)
    (hl : 0 ≤ l) (hk : 0 ≤ k) (hd : Dual u v e l k a b) :
    mean p a - mean q b ≤ l*r + k*s := by
  let _ := inhabited hp
  let _ := inhabited hq
  obtain ⟨i,_,hi⟩ := exists_max_image univ a univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_min_image univ b univ_nonempty
  let m := a i - b j
  by_cases hm : 0 ≤ m
  · let f (x) := max 0 (a x - b j)
    let g (y) := min m (b y - b j)
    have hf (x) : 0 ≤ f x ∧ f x ≤ m :=
      ⟨le_max_left ..,max_le hm (sub_le_sub (hi x (mem_univ _)) le_rfl)⟩
    have hg (y) : 0 ≤ g y ∧ g y ≤ m :=
      ⟨le_min hm (sub_nonneg.mpr (hj y (mem_univ _))),min_le_left ..⟩
    have hn : Dual u v e l k f g := hd.normalize (i := i) (j := j) hl hk
      (fun x => hi x (mem_univ _)) (fun y => hj y (mem_univ _)) hm rfl
    have hh : mean p f - mean q g ≤ l*r + k*s := by
      rcases le_or_gt m l with ht|ht
      · exact h.low hp hq hn hk hm ht (fun x => (hf x).2) (fun y => (hg y).1)
      · exact h.high hp hq hn hl hk ht hf hg (i := i) (j := j)
          (max_eq_right hm) (by simp [g,hm])
    have h₀ : mean p (a - fun _ => b j) ≤ mean p f := mean_mono hp.nn fun _ => le_max_right ..
    have h₁ : mean q g ≤ mean q (b - fun _ => b j) := mean_mono hq.nn fun _ => min_le_right ..
    rw [mean_sub,mean_const hp] at h₀
    rw [mean_sub,mean_const hq] at h₁
    linarith
  · have h₀ : mean p a ≤ mean p (fun _ => a i) := mean_mono hp.nn fun x => hi x (mem_univ _)
    have h₁ : mean q (fun _ => b j) ≤ mean q b := mean_mono hq.nn fun y => hj y (mem_univ _)
    rw [mean_const hp] at h₀
    rw [mean_const hq] at h₁
    unfold m at hm
    linarith [mul_nonneg hl h.outer.nonneg,mul_nonneg hk h.inner.nonneg]

end

end Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
