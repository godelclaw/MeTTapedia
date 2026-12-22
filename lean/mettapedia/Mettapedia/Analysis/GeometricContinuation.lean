import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Holomorphic extension by geometric approximation

For spectral coefficients extracted from heat sums, one can have geometric
accuracy on a diameter while losing an exponential factor off the real axis.
A quadratic barrier on each half disk leaves geometric accuracy on a
smaller complex neighborhood. The constants are independent of the index
of the approximation.
-/

open Complex Set Metric Filter Topology

noncomputable section

namespace Mettapedia.Analysis.GeometricContinuation

private def barrier (s : ℝ) (z : ℂ) : ℂ := z ^ 2 - 2 * s * I * z

private lemma barrier_re {s : ℝ} (hs : s ^ 2 = 1) (z : ℂ) :
    (barrier s z).re = ‖z‖ ^ 2 + 2 * (s * z.im) * (1 - s * z.im) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [barrier, sq, sub_re, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
    re_ofNat, im_ofNat]
  linear_combination 2 * z.im ^ 2 * hs

private lemma half_bound {f : ℂ → ℂ} {s C a d : ℝ} (hs : s ^ 2 = 1)
    (hC : 0 ≤ C) (ha : 0 ≤ a + d) (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (hB : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ C * Real.exp a)
    (hR : ∀ z ∈ closedBall (0 : ℂ) 1, z.im = 0 → ‖f z‖ ≤ C * Real.exp (-d))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (hsz : 0 ≤ s * z.im) :
    ‖f z‖ * Real.exp (-(a + d) * (barrier s z).re) ≤ C * Real.exp (-d) := by
  let U := closedBall (0 : ℂ) 1 ∩ {w | 0 ≤ s * w.im}
  have hU : IsClosed U :=
    isClosed_closedBall.inter (isClosed_le continuous_const (continuous_const.mul continuous_im))
  let G (w : ℂ) := f w * Complex.exp (↑(-(a + d)) * barrier s w)
  have he (w : ℂ) : ‖G w‖ = ‖f w‖ * Real.exp (-(a+d) * (barrier s w).re) := by
    simp only [G, norm_mul, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  have hg : DiffContOnCl ℂ G U := by
    apply DifferentiableOn.diffContOnCl
    rw [hU.closure_eq]
    refine (hf.mono inter_subset_left).mul (DifferentiableOn.cexp ?_)
    unfold barrier
    fun_prop
  rw [← he]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall.subset (show U ⊆ closedBall (0 : ℂ) 1 from inter_subset_left))
    hg ?_ (subset_closure ⟨hz, hsz⟩)
  intro w hw
  obtain ⟨hb, hy⟩ := hU.frontier_subset hw
  change 0 ≤ s * w.im at hy
  have hn := mem_closedBall_zero_iff.mp hb
  have h1 : s * w.im ≤ 1 := by
    have hu := abs_im_le_norm w
    have ht : (s * w.im) ^ 2 = w.im ^ 2 := by rw [mul_pow, hs, one_mul]
    nlinarith [sq_abs w.im, hu.trans hn, abs_nonneg w.im]
  rw [he, barrier_re hs]
  rcases eq_or_lt_of_le hy with h | h
  · have hi : w.im = 0 := (mul_eq_zero.mp h.symm).resolve_left (by rintro rfl; norm_num at hs)
    have h2 : Real.exp (-(a + d) * (‖w‖ ^ 2 + 2 * (s * w.im) * (1 - s * w.im))) ≤ 1 := by
      rw [← h, Real.exp_le_one_iff]
      simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg ‖w‖)
    exact (mul_le_of_le_one_right (norm_nonneg _) h2).trans (hR _ hb hi)
  have hw1 : ‖w‖ = 1 := hn.eq_or_lt.resolve_right fun hl => by
    have hd := (isOpen_ball.inter (isOpen_lt continuous_const
      (continuous_const.mul continuous_im))).mem_nhds
        (show w ∈ ball (0 : ℂ) 1 ∩ {w | 0 < s * w.im} from ⟨mem_ball_zero_iff.mpr hl, h⟩)
    exact hw.2 (mem_interior_iff_mem_nhds.mpr
      (mem_of_superset hd fun x hy => ⟨ball_subset_closedBall hy.1,
        (show 0 < s * x.im from hy.2).le⟩))
  have h2 : 1 ≤ ‖w‖ ^ 2 + 2 * (s * w.im) * (1 - s * w.im) := by rw [hw1]; nlinarith
  refine (mul_le_mul_of_nonneg_right (hB _ hb) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC

/-- Smallness on the real diameter propagates to a common disk. The radius
depends only on the two exponential rates. -/
theorem smaller_disk {f : ℂ → ℂ} {C A δ n : ℝ} (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hδ : 0 < δ) (hn : 0 ≤ n)
    (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (hB : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ C * Real.exp (A * n))
    (hR : ∀ z ∈ closedBall (0 : ℂ) 1, z.im = 0 → ‖f z‖ ≤ C * Real.exp (-(δ * n)))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (δ / (6 * (A + δ)))) :
    ‖f z‖ ≤ C * Real.exp (-(δ / 2) * n) := by
  obtain ⟨s, hs, hsz⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ s * z.im = |z.im| := by
    rcases le_total 0 z.im with h | h
    · exact ⟨1, by norm_num, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, by norm_num, by rw [neg_one_mul, abs_of_nonpos h]⟩
  have hn1 := (le_div_iff₀ (by positivity : 0 < 6 * (A + δ))).mp
    (mem_closedBall_zero_iff.mp hz)
  have hnorm : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z]
  have hba : (barrier s z).re ≤ 3 * ‖z‖ := by
    rw [barrier_re hs, hsz]
    nlinarith [abs_im_le_norm z, sq_nonneg |z.im|, norm_nonneg z]
  have hi : (A + δ) * (barrier s z).re ≤ δ/2 :=
    (mul_le_mul_of_nonneg_left hba (by positivity : 0 ≤ A + δ)).trans (by linarith)
  have hb := half_bound hs hC (by positivity) hf hB hR
    (mem_closedBall_zero_iff.mpr hnorm) (by rw [hsz]; exact abs_nonneg _)
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-(A * n + δ * n) * (barrier s z).re))
  refine hb.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
  linarith [mul_le_mul_of_nonneg_right hi hn]


/-- Exponential growth on a disk and geometric convergence along its
diameter give a holomorphic limit near the center. Only the successive
differences need the two bounds. -/
theorem analytic_limit {F : ℕ → ℂ → ℂ} {C A δ : ℝ} (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hδ : 0 < δ)
    (hf : ∀ n, DifferentiableOn ℂ (F n) (closedBall 0 1))
    (hB : ∀ n : ℕ, ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖F (n+1) z - F n z‖ ≤ C * Real.exp (A * n))
    (hR : ∀ n : ℕ, ∀ z ∈ closedBall (0 : ℂ) 1, z.im = 0 →
      ‖F (n+1) z - F n z‖ ≤ C * Real.exp (-(δ * n))) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 (δ / (6 * (A + δ)))) ∧
      ∀ z ∈ ball (0 : ℂ) (δ / (6 * (A + δ))),
        Tendsto (fun n => F n z) atTop (𝓝 (G z)) := by
  let r := δ / (6 * (A + δ))
  let D (n : ℕ) (z : ℂ) := F (n+1) z - F n z
  let v (n : ℕ) := C * Real.exp (-(δ / 2) * n)
  have hr : r ≤ 1 := (div_le_iff₀ (by positivity : 0 < 6 * (A + δ))).mpr (by linarith)
  have hsub : ball (0 : ℂ) r ⊆ closedBall 0 1 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hr)
  have hd (n : ℕ) : DifferentiableOn ℂ (D n) (closedBall 0 1) := (hf _).sub (hf _)
  have hle (n : ℕ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : ‖D n z‖ ≤ v n :=
    smaller_disk hC hA hδ (Nat.cast_nonneg n) (hd n) (hB n) (hR n) (ball_subset_closedBall hz)
  have hv : Summable v := by
    have H := summable_geometric_of_lt_one (Real.exp_pos (-(δ / 2))).le
      (Real.exp_lt_one_iff.mpr (by linarith))
    refine (H.mul_left C).congr fun n => ?_
    dsimp [v]
    rw [mul_comm (-(δ / 2)), Real.exp_nat_mul]
  let S (z : ℂ) := ∑' n, D n z
  have hs : DifferentiableOn ℂ S (ball 0 r) :=
    Complex.differentiableOn_tsum_of_summable_norm hv (fun n => (hd n).mono hsub)
      isOpen_ball hle
  refine ⟨fun z => S z + F 0 z, fun z hz =>
    (hs.add ((hf 0).mono hsub)).analyticAt (isOpen_ball.mem_nhds hz), ?_⟩
  intro z hz
  have hsum : Summable (fun n => D n z) := hv.of_norm_bounded fun n => hle n z hz
  have ht := hsum.hasSum.tendsto_sum_nat.add_const (F 0 z)
  have he (n : ℕ) : (∑ i ∈ Finset.range n, D i z) + F 0 z = F n z := by
    rw [show (∑ i ∈ Finset.range n, D i z) = F n z - F 0 z from
      Finset.sum_range_sub (fun i => F i z) n, sub_add_cancel]
  simpa only [he] using ht

end Mettapedia.Analysis.GeometricContinuation
