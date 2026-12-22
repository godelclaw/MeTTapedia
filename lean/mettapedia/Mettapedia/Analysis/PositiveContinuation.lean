import Mathlib.Analysis.Complex.Positivity
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuation of positive series along a real segment

For a holomorphic germ with nonnegative derivatives at zero, analytic
continuation along the segment preserves all these inequalities. Apply
this to the difference from each finite subsum. This allows one to prove
summability at the far end using only a local normal bound at the start.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Complex
open scoped ComplexOrder Topology

namespace Mettapedia.Analysis.PositiveContinuation

variable {f : ℂ → ℂ} {b : ℝ}

/-- Nonnegative Taylor coefficients propagate along the positive real axis
as long as the function is holomorphic near each point of the segment. -/
theorem derivative_nonneg (hb : 0 ≤ b) (ha : ∀ x ∈ Icc 0 b, AnalyticAt ℂ f x)
    (h : ∀ n : ℕ, 0 ≤ iteratedDeriv n f 0) (n : ℕ) : 0 ≤ iteratedDeriv n f b := by
  let S := {x : ℝ | ∀ m : ℕ, 0 ≤ iteratedDeriv m f x}
  have hc : IsClosed (S ∩ Icc 0 b) := by
    have e : S ∩ Icc 0 b = ⋂ m : ℕ, {x : ℝ | x ∈ Icc 0 b ∧ 0 ≤ iteratedDeriv m f x} := by
      ext x
      simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h m => ⟨h.2, h.1 m⟩, fun h => ⟨fun i => (h i).2, (h 0).1⟩⟩
    rw [e]
    refine isClosed_iInter fun m =>
      isClosed_Icc.isClosed_le continuousOn_const (f := fun _ => (0 : ℂ))
        (g := fun x : ℝ => iteratedDeriv m f x) ?_
    intro x hx
    rw [iteratedDeriv_eq_iterate]
    exact (((ha x hx).iterated_deriv m).continuousAt.comp
      continuous_ofReal.continuousAt).continuousWithinAt
  have h0 : 0 ∈ S := by simpa [S] using h
  have hS : Icc 0 b ⊆ S := by
    refine hc.Icc_subset_of_forall_mem_nhdsWithin h0 ?_
    rintro x ⟨hx,hx'⟩
    have hax := ha x (Ico_subset_Icc_self hx')
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp hax.eventually_analyticAt
    have hball : ∀ᶠ y : ℝ in 𝓝[>] x, (y : ℂ) ∈ Metric.ball (x : ℂ) r :=
      (continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Metric.ball_mem_nhds _ hr)
    show ∀ᶠ y : ℝ in 𝓝[>] x, y ∈ S
    filter_upwards [hball, self_mem_nhdsWithin] with y hy hxy
    intro m
    have hd : DifferentiableOn ℂ (iteratedDeriv m f) (Metric.ball (x : ℂ) r) := by
      rw [iteratedDeriv_eq_iterate]
      exact fun z hz => ((hr' hz).iterated_deriv m).differentiableAt.differentiableWithinAt
    refine hd.nonneg_of_iteratedDeriv_nonneg ?_ (by exact_mod_cast (show x ≤ y from le_of_lt hxy)) hy
    intro k
    have hkm := hx (k + m)
    simpa only [iteratedDeriv_eq_iterate, Function.iterate_add_apply] using hkm
  exact hS ⟨hb, le_rfl⟩ n

variable {ι : Type*} {g : ι → ℂ → ℂ} {U : Set ℂ}

private lemma jets (ho : IsOpen U) (hd : ∀ i, AnalyticOnNhd ℂ (g i) U)
    (ht : TendstoLocallyUniformlyOn (fun s : Finset ι => ∑ i ∈ s, g i) f atTop U) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun s : Finset ι => iteratedDeriv k (∑ i ∈ s, g i)) (iteratedDeriv k f) atTop U := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero]
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    apply ih.deriv _ ho
    refine Eventually.of_forall fun s z hz => ?_
    have ha := s.analyticAt_sum (f := g) fun i _ => hd i z hz
    rw [iteratedDeriv_eq_iterate]
    exact (ha.iterated_deriv k).differentiableAt.differentiableWithinAt

/-- Each finite subsum at the far endpoint is dominated by the continuation of
the sum. Normal convergence is required only on an open set about zero. -/
theorem sum_le (hb : 0 ≤ b) (ha : ∀ x ∈ Icc 0 b, AnalyticAt ℂ f x)
    (hg : ∀ i, ∀ x ∈ Icc 0 b, AnalyticAt ℂ (g i) x) (hp : ∀ i k, 0 ≤ iteratedDeriv k (g i) 0)
    (ho : IsOpen U) (h0 : 0 ∈ U) (hd : ∀ i, AnalyticOnNhd ℂ (g i) U)
    (ht : TendstoLocallyUniformlyOn (fun s : Finset ι => ∑ i ∈ s, g i) f atTop U)
    (s : Finset ι) : ∑ i ∈ s, g i b ≤ f b := by
  have ha0 : AnalyticAt ℂ f 0 := by simpa using ha 0 ⟨le_rfl, hb⟩
  have hs : ∀ x ∈ Icc 0 b, AnalyticAt ℂ (f - ∑ i ∈ s, g i) x :=
    fun x hx => (ha x hx).sub (s.analyticAt_sum fun i _ => hg i x hx)
  have he (k : ℕ) : 0 ≤ iteratedDeriv k (f - ∑ i ∈ s, g i) 0 := by
    have hg0 : AnalyticAt ℂ (∑ i ∈ s, g i) 0 := s.analyticAt_sum fun i _ => hd i 0 h0
    rw [iteratedDeriv_sub ha0.contDiffAt hg0.contDiffAt, sub_nonneg]
    refine ge_of_tendsto ((jets ho hd ht k).tendsto_at h0) ?_
    filter_upwards [eventually_ge_atTop s] with t hst
    simp only [iteratedDeriv_sum (f := g) (n := k) (x := (0 : ℂ))
      (fun i _ => (hd i 0 h0).contDiffAt)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hst fun i _ _ => hp i k
  simpa only [iteratedDeriv_zero, Pi.sub_apply, Finset.sum_apply, sub_nonneg] using
    derivative_nonneg hb hs he 0

/-- A positive family cannot start diverging inside an analytic continuation
interval. The majorant and the agreement with the sum are both local. -/
theorem summable_norm (hb : 0 ≤ b) (ha : ∀ x ∈ Icc 0 b, AnalyticAt ℂ f x)
    (hg : ∀ i, ∀ x ∈ Icc 0 b, AnalyticAt ℂ (g i) x) (hp : ∀ i k, 0 ≤ iteratedDeriv k (g i) 0)
    (ho : IsOpen U) (h0 : 0 ∈ U) (hd : ∀ i, AnalyticOnNhd ℂ (g i) U)
    {w : ι → ℝ} (hw : Summable w) (hm : ∀ i, ∀ z ∈ U, ‖g i z‖ ≤ w i)
    (hs : ∀ z ∈ U, HasSum (fun i => g i z) (f z)) : Summable (fun i => ‖g i b‖) := by
  have ht : TendstoLocallyUniformlyOn (fun s : Finset ι => ∑ i ∈ s, g i) f atTop U := by
    have h := (tendstoUniformlyOn_tsum hw hm).congr_right (g := f)
      (fun z hz => (hs z hz).tsum_eq)
    refine h.tendstoLocallyUniformlyOn.congr ?_
    exact fun s z _ => (Finset.sum_apply z s g).symm
  apply summable_of_sum_le (c := (f b).re) (fun i => norm_nonneg _)
  intro s
  have hpos (i : ι) : 0 ≤ g i b := by
    simpa using derivative_nonneg hb (hg i) (hp i) 0
  have hnorm (i : ι) : ‖g i b‖ = (g i b).re := by
    have hh := Complex.nonneg_iff.mp (hpos i)
    exact (congrArg norm (Complex.eq_re_of_ofReal_le (by simpa using hpos i :
      ((0 : ℝ) : ℂ) ≤ g i b))).trans (Complex.norm_of_nonneg hh.1)
  simp_rw [hnorm]
  rw [← Complex.re_sum]
  exact (Complex.le_def.mp (sum_le hb ha hg hp ho h0 hd ht s)).1

end Mettapedia.Analysis.PositiveContinuation
