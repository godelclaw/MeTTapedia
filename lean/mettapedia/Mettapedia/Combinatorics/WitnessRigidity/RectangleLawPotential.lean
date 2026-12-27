import Mettapedia.Combinatorics.WitnessRigidity.RectangleLawCuts

/-!
# Clipping prices to the range of an indicator
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open Finset JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

noncomputable section

variable {bad : X × Y → Prop} {r c : ℝ}

theorem inhabited (hp : Law p) : Nonempty X := by
  obtain ⟨x,_⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ x, p x ≠ 0 from hp.total ▸ one_ne_zero)
  exact ⟨x⟩

theorem Cuts.potential (h : Cuts p q bad r) (hr : 0 ≤ r)
    (hp : Law p) (hq : Law q) (hc : 0 ≤ c)
    {a : X → ℝ} {b : Y → ℝ} (hb : ∀ x y, a x + b y ≤ c * bit bad (x,y)) :
    mean p a + mean q b ≤ c * r := by
  let _ := inhabited hp
  obtain ⟨u,_,hu⟩ := exists_max_image univ a univ_nonempty
  let K := c - a u
  let f := fun x => max 0 (a x + K)
  let g := fun y => min c (K - b y)
  have ha (x) : 0 ≤ f x ∧ f x ≤ c :=
    ⟨le_max_left _ _,max_le hc (by unfold K; linarith [hu x (mem_univ _)])⟩
  have he (y) : 0 ≤ g y ∧ g y ≤ c := by
    refine ⟨le_min hc ?_,min_le_left _ _⟩
    have hh := hb u y
    have ht : bit bad (u,y) ≤ 1 := by unfold bit; split <;> norm_num
    unfold K
    linarith [mul_le_mul_of_nonneg_left ht hc]
  have hv (x y) (hs : g y < f x) : bad (x,y) := by
    by_contra hn
    have hh : a x + b y ≤ 0 := by simpa [bit,hn] using hb x y
    apply hs.not_ge
    refine le_min (ha x).2 (max_le ?_ ?_)
    · exact (he y).1.trans (min_le_right _ _)
    · linarith
  have hf : mean p (a + fun _ => K) ≤ mean p f := mean_mono hp.nn fun _ => le_max_right _ _
  have hg : mean q g ≤ mean q ((fun _ => K) - b) := mean_mono hq.nn fun _ => min_le_right _ _
  rw [mean_add,mean_const hp] at hf
  rw [mean_sub,mean_const hq] at hg
  linarith [h.threshold hr hc ha he hv]

end

end Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
