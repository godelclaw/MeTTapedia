import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Ring

/-!
# Recovery of holomorphic functions from noisy samples

A bounded holomorphic function on a disk is small on the inner disk if it
is small at many separated points there. The estimate separates the loss
on noisy values from the decay with the number of samples. It works for
functions taking values in a complex Banach space.

One application compares two heat traces on an irregular grid. Positivity
controls them in a complex neighborhood even when only their values on a
real mesh have been compared.
-/

noncomputable section
set_option autoImplicit false

open Metric Finset

namespace Mettapedia.Analysis.HolomorphicSampling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {c a z : ℂ} {f : ℂ → E} {r R M δ ε : ℝ}

omit [CompleteSpace E] in
private lemma slope_bound (ha : ‖f a‖ ≤ ε) (hz : ‖f z‖ ≤ ε) (hd : 0 < δ)
    (h : δ ≤ dist z a) :
    ‖dslope f a z‖ ≤ 2 * ε / δ := by
  rw [le_div_iff₀ hd, mul_comm]
  rw [dist_eq_norm] at h
  calc
    _ ≤ ‖z - a‖ * ‖dslope f a z‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = ‖f z - f a‖ := by rw [← norm_smul, sub_smul_dslope]
    _ ≤ _ := by rw [two_mul]; exact norm_sub_le_of_le hz ha

private lemma slope_disk (hr : r < R) (ha : a ∈ closedBall c r)
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hM : ∀ w ∈ closedBall c R, ‖f w‖ ≤ M) :
    DifferentiableOn ℂ (dslope f a) (closedBall c R) ∧
      ∀ w ∈ closedBall c R, ‖dslope f a w‖ ≤ 2 * M / (R-r) := by
  have ha' : a ∈ ball c R := mem_ball.mpr ((mem_closedBall.mp ha).trans_lt hr)
  have hR : 0 < R := dist_nonneg.trans_lt (mem_ball.mp ha')
  have hd := (Complex.differentiableOn_dslope
    (Metric.closedBall_mem_nhds_of_mem ha')).mpr hf
  refine ⟨hd, fun w hw => Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hd.diffContOnCl_ball subset_rfl) (fun u hu => ?_) (by rwa [closure_ball c hR.ne'])⟩
  have hs := frontier_ball_subset_sphere hu
  refine slope_bound (hM a (ball_subset_closedBall ha')) (hM u (sphere_subset_closedBall hs))
    (sub_pos.mpr hr) ?_
  rw [sub_le_iff_le_add, ← mem_sphere.mp hs]
  exact (dist_triangle u a c).trans (add_le_add_right (mem_closedBall.mp ha) _)

/-- The factor on the error at the nodes is a geometric sum. The second
term decreases geometrically with the number of nodes when 5r < R. -/
theorem recover (hr : r < R) (hd : 0 < δ)
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hM : ∀ w ∈ closedBall c R, ‖f w‖ ≤ M)
    (x : ℕ → ℂ) (n : ℕ)
    (hx : ∀ i < n, x i ∈ closedBall c r)
    (hsep : ∀ i < n, ∀ j < i, δ ≤ dist (x i) (x j))
    (hε : ∀ i < n, ‖f (x i)‖ ≤ ε)
    (hz : z ∈ closedBall c r) :
    ‖f z‖ ≤ (∑ i ∈ range n, (4*r/δ)^i) * ε + (4*r/(R-r))^n * M := by
  induction n generalizing f M ε x with
  | zero => simpa using hM z (closedBall_subset_closedBall hr.le hz)
  | succ n ih =>
    have ha := hx 0 (Nat.zero_lt_succ n)
    have hfa := hε 0 (Nat.zero_lt_succ n)
    obtain ⟨hg, hN⟩ := slope_disk hr ha hf hM
    have h := ih hg hN (fun i => x (i+1))
      (fun i hi => hx _ (Nat.succ_lt_succ hi))
      (fun i hi j hj => hsep _ (Nat.succ_lt_succ hi) _ (Nat.succ_lt_succ hj))
      (fun i hi => slope_bound hfa (hε _ (Nat.succ_lt_succ hi)) hd
        (hsep _ (Nat.succ_lt_succ hi) 0 (Nat.zero_lt_succ i)))
    have hdia : ‖z - x 0‖ ≤ 2*r := by
      rw [← dist_eq_norm, two_mul]
      exact (dist_triangle z c (x 0)).trans
        (add_le_add (mem_closedBall.mp hz) (by rwa [dist_comm, ← mem_closedBall]))
    calc
      ‖f z‖ = ‖(z - x 0) • dslope f (x 0) z + f (x 0)‖ := by
        rw [sub_smul_dslope, sub_add_cancel]
      _ ≤ _ := norm_add_le ..
      _ ≤ 2*r * ((∑ i ∈ range n, (4*r/δ)^i) * (2*ε/δ) +
          (4*r/(R-r))^n * (2*M/(R-r))) + ε := by
        rw [norm_smul]
        exact add_le_add (mul_le_mul hdia h (norm_nonneg _) ((norm_nonneg _).trans hdia)) hfa
      _ = _ := by
        rw [sum_range_succ']
        simp only [pow_succ, ← sum_mul, pow_zero]
        ring

end Mettapedia.Analysis.HolomorphicSampling
