import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Linarith

/-!
# Continuation from small values on a real interval

An explicit barrier on each half disk transfers a bound on the real
diameter into the interior. Only the original function needs to be
holomorphic. The estimate can establish that a log branch exists.
-/

noncomputable section

open Complex Metric Set
set_option autoImplicit false

namespace Mettapedia.Analysis.DiameterContinuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {R ε A : ℝ}

/-- A diameter bound and a growth allowance on the circle. The conclusion
keeps the height above the real axis as well as the distance to the center. -/
theorem inside (hε : 0 ≤ ε) (hA : 0 ≤ A) (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hreal : ∀ z : ℂ, ‖z‖ ≤ R → z.im = 0 → ‖f z‖ ≤ ε)
    (hcircle : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ ε * Real.exp (A * R ^ 2))
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖f z‖ ≤ ε * Real.exp (A * (‖z‖ ^ 2 + 2 * |z.im| * (R - |z.im|))) := by
  obtain ⟨s, hs, hsz⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * z.im = |z.im| := by
    rcases le_total 0 z.im with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, abs_of_nonpos h]⟩
  let U := closedBall (0 : ℂ) R ∩ {w : ℂ | 0 ≤ s * w.im}
  have cl : IsClosed U :=
    isClosed_closedBall.inter (isClosed_le continuous_const (continuous_const.mul continuous_im))
  let p (w : ℂ) := (A : ℂ) * (w * w - 2 * (R : ℂ) * (s : ℂ) * I * w)
  have hp (w : ℂ) : (p w).re = A * (‖w‖ ^ 2 + 2 * (s * w.im) * (R - s * w.im)) := by
    rw [Complex.sq_norm, normSq_apply]
    simp [p, -mul_eq_mul_left_iff]
    rcases hs with rfl | rfl <;> ring
  have hd : DiffContOnCl ℂ (fun w ↦ cexp (-p w) • f w) U := by
    apply DifferentiableOn.diffContOnCl
    rw [cl.closure_eq]
    have h : Differentiable ℂ (fun w ↦ -p w) := by unfold p; fun_prop
    exact h.differentiableOn.cexp.smul (hf.mono inter_subset_left)
  have eq (w : ℂ) : ‖cexp (-p w) • f w‖ ≤ ε ↔ ‖f w‖ ≤ ε * Real.exp (p w).re := by
    rw [norm_smul, norm_exp, neg_re, Real.exp_neg, inv_mul_eq_div,
      div_le_iff₀ (Real.exp_pos _)]
  have bd (w : ℂ) (hw : w ∈ frontier U) : ‖cexp (-p w) • f w‖ ≤ ε := by
    have hu := frontier_subset_closure hw
    rw [cl.closure_eq] at hu
    have hwR : ‖w‖ ≤ R := by simpa [mem_closedBall] using hu.1
    have hw0 : 0 ≤ s * w.im := hu.2
    rw [eq, hp]
    rcases hw0.eq_or_lt with h | h
    · have hwi : w.im = 0 :=
        (mul_eq_zero.mp h.symm).resolve_left (by rcases hs with rfl | rfl <;> norm_num)
      rw [← h, mul_zero, zero_mul, add_zero]
      exact (hreal w hwR hwi).trans (le_mul_of_one_le_right hε
        (Real.one_le_exp_iff.mpr (mul_nonneg hA (sq_nonneg _))))
    rcases hwR.eq_or_lt with he | he
    · have hl : s * w.im ≤ R := by
        apply le_trans _ ((abs_im_le_norm w).trans hwR)
        rcases hs with rfl | rfl
        · simpa using le_abs_self w.im
        · simpa using neg_le_abs w.im
      refine (hcircle w he).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hε)
      gcongr
      rw [he]
      exact le_add_of_nonneg_right (by have := sub_nonneg.mpr hl; positivity)
    · apply (hw.2 _).elim
      have ho : IsOpen (ball (0 : ℂ) R ∩ {v : ℂ | 0 < s * v.im}) :=
        isOpen_ball.inter (isOpen_lt continuous_const (continuous_const.mul continuous_im))
      refine interior_maximal ?_ ho ⟨by simpa [mem_ball] using he, h⟩
      intro v hv
      exact ⟨ball_subset_closedBall hv.1, le_of_lt (show 0 < s * v.im from hv.2)⟩
  have hu : z ∈ closure U := subset_closure
    ⟨by simpa [mem_closedBall] using hz, hsz.ge.trans' (abs_nonneg _)⟩
  have hh := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall.subset (inter_subset_left (t := {w : ℂ | 0 ≤ s * w.im}))) hd bd hu
  rw [eq, hp, hsz] at hh
  exact hh

/-- A uniform interior estimate. A radius below one thousandth of the
original radius uses less than one hundredth of the growth allowance. -/
theorem smaller {r : ℝ} (hR : r ≤ R) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hreal : ∀ z : ℂ, ‖z‖ ≤ R → z.im = 0 → ‖f z‖ ≤ ε)
    (hcircle : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ ε * Real.exp (A * R ^ 2))
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ ε * Real.exp (A * (r ^ 2 + 2 * r * R)) := by
  refine (inside hε hA hf hreal hcircle (hz.trans hR)).trans ?_
  have hi := (abs_im_le_norm z).trans hz
  have hr := (norm_nonneg _).trans hz
  have h := sub_nonneg.mpr (hi.trans hR)
  have := sub_le_self R (abs_nonneg z.im)
  gcongr

/-- All orders, using the same two input estimates. -/
theorem derivatives [CompleteSpace E] {r : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (hε : 0 ≤ ε) (hA : 0 ≤ A) (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hreal : ∀ z : ℂ, ‖z‖ ≤ R → z.im = 0 → ‖f z‖ ≤ ε)
    (hcircle : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ ε * Real.exp (A * R ^ 2))
    (n : ℕ) :
    ‖iteratedDeriv n f 0‖ ≤ n.factorial * (ε * Real.exp (A * (r ^ 2 + 2 * r * R))) / r ^ n := by
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr ?_ ?_
  · apply DifferentiableOn.diffContOnCl
    exact hf.mono (closure_ball_subset_closedBall.trans (closedBall_subset_closedBall hR))
  · intro z hz
    exact smaller hR hε hA hf hreal hcircle (by simpa using
      (show dist z 0 ≤ r from le_of_eq (mem_sphere.mp hz)))

/-- Continue the numerator difference first, then take the logarithm.
For a mixed response the two functions can be the two diagonal products
of a two-by-two matrix of partition functions. Neither a logarithm nor
a nonvanishing hypothesis is needed on the large disk. -/
theorem log_ratio {r m δ : ℝ} {F G : ℂ → ℂ}
    (hr : 0 < r) (hR : r ≤ R) (hm : 0 < m) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hF : DifferentiableOn ℂ F (closedBall 0 R))
    (hG : DifferentiableOn ℂ G (closedBall 0 R))
    (hreal : ∀ z : ℂ, ‖z‖ ≤ R → z.im = 0 → ‖F z - G z‖ ≤ ε)
    (hcircle : ∀ z : ℂ, ‖z‖ = R → ‖F z - G z‖ ≤ ε * Real.exp (A * R ^ 2))
    (hmin : ∀ z : ℂ, ‖z‖ ≤ r → m ≤ ‖G z‖)
    (hδ : ε * Real.exp (A * (r ^ 2 + 2 * r * R)) ≤ δ * m)
    (hhalf : δ ≤ 1 / 2) :
    (∀ z : ℂ, ‖z‖ ≤ r → F z / G z ∈ slitPlane) ∧
    DifferentiableOn ℂ (fun z ↦ log (F z / G z)) (closedBall 0 r) ∧
    (∀ n : ℕ, ‖iteratedDeriv n (fun z ↦ log (F z / G z)) 0‖ ≤
      n.factorial * (3 / 2 * δ) / r ^ n) := by
  have hd : 0 ≤ δ := nonneg_of_mul_nonneg_left (le_trans (by positivity) hδ) hm
  have hg (z : ℂ) (hz : ‖z‖ ≤ r) : G z ≠ 0 := norm_pos_iff.mp (hm.trans_le (hmin z hz))
  have hs (z : ℂ) (hz : ‖z‖ ≤ r) : ‖F z / G z - 1‖ ≤ δ := by
    rw [div_sub_one (hg z hz), norm_div, div_le_iff₀ (hm.trans_le (hmin z hz))]
    refine (smaller hR hε hA (hF.sub hG) hreal hcircle hz).trans ?_
    exact hδ.trans (mul_le_mul_of_nonneg_left (hmin z hz) hd)
  have cut (z : ℂ) (hz : ‖z‖ ≤ r) : F z / G z ∈ slitPlane := by
    have := mem_slitPlane_of_norm_lt_one ((hs z hz).trans_lt (hhalf.trans_lt (by norm_num)))
    simpa using this
  have hlog : DifferentiableOn ℂ (fun z ↦ log (F z / G z)) (closedBall 0 r) := by
    have h := closedBall_subset_closedBall (x := (0 : ℂ)) hR
    apply DifferentiableOn.clog
    · exact (hF.mono h).div (hG.mono h) (fun z hz ↦ hg z (by simpa [mem_closedBall] using hz))
    · exact fun z hz ↦ cut z (by simpa [mem_closedBall] using hz)
  refine ⟨cut, hlog, fun n ↦ Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr ?_ ?_⟩
  · exact DifferentiableOn.diffContOnCl (hlog.mono closure_ball_subset_closedBall)
  · intro z hz
    have h := hs z (by simpa using (show dist z 0 ≤ r from le_of_eq (mem_sphere.mp hz)))
    have hh := (norm_log_one_add_half_le_self (h.trans hhalf)).trans
      (mul_le_mul_of_nonneg_left h (by norm_num))
    simpa using hh

end Mettapedia.Analysis.DiameterContinuation
