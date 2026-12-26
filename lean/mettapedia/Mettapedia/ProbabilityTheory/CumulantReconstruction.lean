import Mettapedia.ProbabilityTheory.CumulantResampling

/-!
# Weighted reconstruction from connected coefficients

For a normalized moment array the squarefree series at a distinguished
index is obtained by multiplying its connected row by the remaining
moment series. A weighted absolute row bound controls the recovered
value on any required set of labels. The same recursion bounds errors
from changing all connected rows without dividing by the reconstructed
value.
-/

set_option autoImplicit false
noncomputable section

open Finset

namespace Mettapedia.ProbabilityTheory.CumulantReconstruction

open CumulantResampling

variable {ι : Type*} [DecidableEq ι]

def row (m : Finset ι → ℂ) (i : ι) := coeff m (fun s => m (insert i s))

def size (w : ι → ℝ) (i : ι) (f : Finset ι → ℂ) (s : Finset ι) : ℝ :=
  ∑ t ∈ s.powerset, ‖f t‖ * (w i * ∏ j ∈ t, w j)

theorem restore {m : Finset ι → ℂ} (hm : m ∅ = 1) (i : ι) (s : Finset ι) :
    m (insert i s) = ∑ t ∈ s.powerset, row m i t * m (s \ t) :=
  (reconstruct hm (fun s => m (insert i s)) s).symm

variable {w : ι → ℝ} {S : Finset ι}

omit [DecidableEq ι] in
theorem size_mono (hw : ∀ i, 0 ≤ w i) (i : ι) (f : Finset ι → ℂ)
    {s t : Finset ι} (h : s ⊆ t) : size w i f s ≤ size w i f t :=
  sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr h) fun _ _ _ =>
    mul_nonneg (norm_nonneg _) (mul_nonneg (hw _) (prod_nonneg fun j _ => hw j))

private theorem contract (hw : ∀ i, 0 ≤ w i) (i : ι) (f g : Finset ι → ℂ)
    {s : Finset ι} {b : ℝ}
    (hg : ∀ t ⊆ s, ‖g t‖ * ∏ j ∈ t, w j ≤ b) :
    ‖∑ t ∈ s.powerset, f t * g (s \ t)‖ * (w i * ∏ j ∈ s, w j) ≤
      size w i f s * b := by
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _)
    (mul_nonneg (hw i) (prod_nonneg fun j _ => hw j))).trans ?_
  unfold size
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun t ht => ?_
  rw [norm_mul, ← prod_sdiff (f := w) (mem_powerset.mp ht)]
  calc
    _ = ‖f t‖ * (w i * ∏ j ∈ t, w j) * (‖g (s \ t)‖ * ∏ j ∈ s \ t, w j) := by ring
    _ ≤ _ :=
       mul_le_mul_of_nonneg_left (hg _ sdiff_subset)
        (mul_nonneg (norm_nonneg _) (mul_nonneg (hw i) (prod_nonneg fun j _ => hw j)))

theorem moment_le {m : Finset ι → ℂ} (hm : m ∅ = 1) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i ∈ S, size w i (row m i) (S.erase i) ≤ 1) :
    ‖m S‖ * ∏ j ∈ S, w j ≤ 1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0 | ⟨i,hi⟩
    · simp [h0,hm]
    have hb (t) (ht : t ⊆ S.erase i) : ‖m t‖ * ∏ j ∈ t, w j ≤ 1 := by
      exact ih t (Finset.ssubset_of_subset_of_ssubset ht (erase_ssubset hi))
        fun j hj => (size_mono hw j _ (erase_subset_erase j (ht.trans (erase_subset i S)))).trans
          (h j (ht.trans (erase_subset i S) hj))
    have hr := contract hw i (row m i) m hb
    rw [← restore hm,insert_erase hi,mul_prod_erase _ w hi,
      mul_one] at hr
    exact hr.trans (h i hi)


/-- The weighted error for arbitrary required labels is at most the sum
of their connected-row errors. Zero recovered moments are allowed. -/
theorem difference_le {m n : Finset ι → ℂ}
    (hm : m ∅ = 1) (hn : n ∅ = 1) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i ∈ S, size w i (row m i) (S.erase i) ≤ 1)
    (k : ∀ i ∈ S, size w i (row n i) (S.erase i) ≤ 1)
    (e : ι → ℝ) (he : ∀ i, 0 ≤ e i)
    (herr : ∀ i ∈ S, size w i (row m i - row n i) (S.erase i) ≤ e i) :
    ‖m S - n S‖ * ∏ j ∈ S, w j ≤ ∑ j ∈ S, e j := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0 | ⟨i,hi⟩
    · simp [h0,hm,hn]
    let s := S.erase i
    have hs : s ⊆ S := erase_subset i S
    have ht (t : Finset ι) (h' : t ⊆ s) (j) (hj : j ∈ t) :
        t.erase j ⊆ S.erase j ∧ j ∈ S :=
      ⟨erase_subset_erase j (h'.trans hs),h'.trans hs hj⟩
    have ha (t) (h' : t ⊆ s) : ‖m t‖ * ∏ j ∈ t, w j ≤ 1 :=
      moment_le hm hw fun j hj => (size_mono hw j _ (ht t h' j hj).1).trans
        (h j (ht t h' j hj).2)
    have hb (t) (h' : t ⊆ s) : ‖(m - n) t‖ * ∏ j ∈ t, w j ≤ ∑ j ∈ s, e j := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h' fun j _ _ => he j)
      refine ih t (Finset.ssubset_of_subset_of_ssubset h' (erase_ssubset hi)) ?_ ?_ ?_
      · exact fun j hj => (size_mono hw j _ (ht t h' j hj).1).trans
          (h j (ht t h' j hj).2)
      · exact fun j hj => (size_mono hw j _ (ht t h' j hj).1).trans
          (k j (ht t h' j hj).2)
      · exact fun j hj => (size_mono hw j _ (ht t h' j hj).1).trans
          (herr j (ht t h' j hj).2)
    have a := contract hw i (row m i - row n i) m ha
    have b := contract hw i (row n i) (m - n) hb
    have hd : m S - n S =
        (∑ t ∈ s.powerset, (row m i - row n i) t * m (s \ t)) +
        ∑ t ∈ s.powerset, row n i t * (m - n) (s \ t) := by
      conv_lhs => rw [← insert_erase hi,restore hm,restore hn,← sum_sub_distrib]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      simp only [Pi.sub_apply,s]
      ring
    rw [hd,← mul_prod_erase _ w hi,← add_sum_erase _ e hi]
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _)
      (mul_nonneg (hw _) (prod_nonneg fun j _ => hw j))).trans ?_
    rw [add_mul]
    refine add_le_add (a.trans ?_) (b.trans ?_)
    · rw [mul_one]
      exact herr i hi
    · exact mul_le_of_le_one_left (sum_nonneg fun j _ => he j) (k i hi)

end Mettapedia.ProbabilityTheory.CumulantReconstruction
