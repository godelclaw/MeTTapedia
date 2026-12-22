import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Mixed moments from interaction logarithms

A separate source is attached to each random variable. Assume a holomorphic
bound on the logarithm left after subtracting the individual logarithms.
Only the lines obtained by setting a subset of the sources equal are used.
Inclusion-exclusion extracts the moment with each variable appearing once,
without the factorial from a bound on a high derivative in one variable.
The sizes of the individual logarithms do not enter the estimate.
-/

open Set Metric Filter Topology MeasureTheory Asymptotics

namespace Mettapedia.ProbabilityTheory.SeparatedMoments

variable {ι Ω : Type*} [DecidableEq ι] [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Integration of the centered product in terms of normalized joint moments. -/
theorem centered_identity (s : Finset ι) (f : ι → Ω → ℂ) (hf : ∀ i, Continuous (f i))
    (m : ι → ℂ) (g : Finset ι → ℂ)
    (hg : ∀ a ⊆ s, (∫ x, ∏ i ∈ a, f i x ∂μ) = g a * ∏ i ∈ a, m i) :
    (∫ x, ∏ i ∈ s, (f i x - m i) ∂μ) =
      (∑ a ∈ s.powerset, (-1 : ℂ) ^ a.card * g (s \ a)) * ∏ i ∈ s, m i := by
  simp_rw [Finset.prod_sub (fun i => f i _) m s]
  rw [integral_finsetSum, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun a ha => ?_
    have h := Finset.mem_powerset.mp ha
    rw [integral_mul_const, integral_const_mul, hg _ Finset.sdiff_subset,
      ← Finset.prod_sdiff h (f := m)]
    ring
  · intro a _
    exact Continuous.integrable_of_hasCompactSupport
      ((continuous_const.mul (continuous_finsetProd _ fun i _ => hf i)).mul continuous_const)
      (HasCompactSupport.of_compactSpace _)

private theorem shrink {R r B : ℝ} {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g (ball 0 R))
    (h0 : g 0 = 0) (h1 : HasDerivAt g 0 0)
    (hb : ∀ z ∈ ball (0 : ℂ) R, ‖g z‖ ≤ B) (hr : r < R)
    {z : ℂ} (hz : ‖z‖ = r) : ‖g z‖ ≤ B * (r / R) ^ 2 := by
  have hm : MapsTo g (ball 0 R) (closedBall (g 0) B) := by
    intro w hw
    simpa [mem_closedBall, h0] using hb w hw
  have ho : (fun x => g x - g 0) =o[𝓝 0] fun w => ‖w - (0 : ℂ)‖ ^ 1 := by
    simpa using h1.isLittleO.norm_right
  have hz' : z ∈ ball (0 : ℂ) R := by simpa [mem_ball, hz]
  simpa [h0, hz] using
    Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hd hm ho hz'

/-- A common parameter for every subfamily suffices. The input bound on the
interaction logarithm is extensive in the number of sources. -/
theorem norm_le_of_alternating_sum (s : Finset ι) {R r B : ℝ} (hr : 0 < r) (hrR : r < R)
    (g : Finset ι → ℂ → ℂ)
    (hd : ∀ a ⊆ s, DifferentiableOn ℂ (g a) (ball 0 R))
    (h0 : ∀ a ⊆ s, g a 0 = 0) (h1 : ∀ a ⊆ s, HasDerivAt (g a) 0 0)
    (hb : ∀ a ⊆ s, ∀ z ∈ ball (0 : ℂ) R, ‖g a z‖ ≤ s.card * B)
    (L : ℂ → ℂ) (hc : ContinuousAt L 0)
    (he : ∀ z ∈ ball (0 : ℂ) R, z ^ s.card * L z =
      ∑ a ∈ s.powerset, (-1 : ℂ) ^ a.card * Complex.exp (g (s \ a) z)) :
    ‖L 0‖ ≤ (2 * Real.exp (B * (r / R) ^ 2) / r) ^ s.card := by
  let H := fun z => ∑ a ∈ s.powerset, (-1 : ℂ) ^ a.card * Complex.exp (g (s \ a) z)
  have hH : DifferentiableOn ℂ H (ball 0 R) :=
    DifferentiableOn.fun_sum fun a _ =>
      (differentiableOn_const _).mul (hd (s \ a) Finset.sdiff_subset).cexp
  have hL : DifferentiableOn ℂ L (ball 0 R) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (ball_mem_nhds _ (hr.trans hrR))).mp ⟨?_, hc⟩
    refine ((hH.mono Set.sdiff_subset).div (differentiableOn_id.pow s.card)
      (fun z hz => pow_ne_zero _ (show z ≠ 0 from hz.2))).congr ?_
    intro z hz
    exact (eq_div_iff (pow_ne_zero _ (show z ≠ 0 from hz.2))).2
      ((mul_comm _ _).trans (he z hz.1))
  have sub : closure (ball (0 : ℂ) r) ⊆ ball 0 R :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball hrR)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hL.mono sub).diffContOnCl ?_ (subset_closure (mem_ball_self hr))
  rw [frontier_ball _ hr.ne']
  intro z hz
  have hzr : ‖z‖ = r := by simpa [mem_sphere] using hz
  have hzR : z ∈ ball (0 : ℂ) R := by simpa [mem_ball, hzr]
  rw [div_pow, le_div_iff₀ (pow_pos hr _), mul_comm, ← hzr, ← norm_pow,
    ← norm_mul, he z hzR, hzr]
  let c := Real.exp (B * (r / R) ^ 2)
  calc
    _ ≤ ∑ _ ∈ s.powerset, c ^ s.card := by
      refine norm_sum_le_of_le _ fun a _ => ?_
      have hs := shrink (hd (s \ a) Finset.sdiff_subset) (h0 _ Finset.sdiff_subset)
        (h1 _ Finset.sdiff_subset) (hb _ Finset.sdiff_subset) hrR hzr
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, c,
        ← Real.exp_nat_mul]
      exact (Complex.norm_exp_le_exp_norm _).trans
        (Real.exp_le_exp.mpr (by rw [← mul_assoc]; exact hs))
    _ = _ := by simp [Finset.card_powerset, c, mul_pow]

private theorem parametric {f : ℂ → Ω → ℂ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun z => ∫ x, f z x ∂μ := by
  simpa using continuous_parametric_integral_of_continuous (μ := μ) hf isCompact_univ

/-- Interaction logarithms bound the centered mixed moment. No bound on a
pure local moment or on an individual partition function enters the result. -/
theorem norm_integral_prod_le (s : Finset ι) {R r B : ℝ} (hr : 0 < r) (hrR : r < R)
    (X : ι → Ω → ℂ) (hx : ∀ i, Continuous (X i))
    (hmean : ∀ i, ∫ x, X i x ∂μ = 0)
    (hnz : ∀ i ∈ s, ∀ z ∈ ball (0 : ℂ) R, (∫ x, Complex.exp (z * X i x) ∂μ) ≠ 0)
    (g : Finset ι → ℂ → ℂ)
    (hd : ∀ a ⊆ s, DifferentiableOn ℂ (g a) (ball 0 R))
    (h0 : ∀ a ⊆ s, g a 0 = 0) (h1 : ∀ a ⊆ s, HasDerivAt (g a) 0 0)
    (hb : ∀ a ⊆ s, ∀ z ∈ ball (0 : ℂ) R, ‖g a z‖ ≤ s.card * B)
    (he : ∀ a ⊆ s, ∀ z ∈ ball (0 : ℂ) R, (∫ x, ∏ i ∈ a, Complex.exp (z * X i x) ∂μ) =
      Complex.exp (g a z) * ∏ i ∈ a, ∫ x, Complex.exp (z * X i x) ∂μ) :
    ‖∫ x, ∏ i ∈ s, X i x ∂μ‖ ≤ (2 * Real.exp (B * (r / R) ^ 2) / r) ^ s.card := by
  let v := fun i z x => X i x * dslope Complex.exp 0 (z * X i x)
  let m := fun i z => ∫ x, Complex.exp (z * X i x) ∂μ
  let u := fun i z x => v i z x - ∫ y, v i z y ∂μ
  let L := fun z => (∫ x, ∏ i ∈ s, u i z x ∂μ) / ∏ i ∈ s, m i z
  have hc : Continuous (dslope Complex.exp 0) :=
    continuousOn_univ.mp ((continuousOn_dslope univ_mem).mpr
      ⟨Complex.continuous_exp.continuousOn, Complex.differentiable_exp.differentiableAt⟩)
  have hv (i) : Continuous (Function.uncurry (v i)) :=
    ((hx i).comp continuous_snd).mul
      (hc.comp (continuous_fst.mul ((hx i).comp continuous_snd)))
  have hu (i) : Continuous (Function.uncurry (u i)) :=
    (hv i).sub ((parametric (μ := μ) (hv i)).comp continuous_fst)
  have hm (i) : Continuous (m i) := parametric (μ := μ)
    (Complex.continuous_exp.comp (continuous_fst.mul ((hx i).comp continuous_snd)))
  have hm0 (i) : m i 0 = 1 := by simp [m]
  have hL : ContinuousAt L 0 := by
    refine ContinuousAt.div ?_ (continuous_finsetProd s (fun i _ => hm i)).continuousAt ?_
    · exact (parametric (μ := μ) (f := fun z x => ∏ i ∈ s, u i z x)
        (continuous_finsetProd _ fun i _ => hu i)).continuousAt
    · simp [hm0]
  have hv0 (i) : v i 0 = X i := by
    ext x
    simp [v, dslope_same, Complex.deriv_exp]
  have hu0 (i) : u i 0 = X i := by funext x; simp [u, hv0, hmean]
  have hL0 : L 0 = ∫ x, ∏ i ∈ s, X i x ∂μ := by simp [L, hu0, hm0]
  rw [← hL0]
  refine norm_le_of_alternating_sum s hr hrR g hd h0 h1 hb L hL ?_
  intro z hz
  have hvz (i x) : z * v i z x = Complex.exp (z * X i x) - 1 := by
    simpa [v, ← mul_assoc] using sub_smul_dslope Complex.exp 0 (z * X i x)
  have hmz (i) : z * (∫ x, v i z x ∂μ) = m i z - 1 := by
    rw [← integral_const_mul]
    simp_rw [hvz]
    rw [integral_sub]
    · simp [m]
    · exact (Complex.continuous_exp.comp (continuous_const.mul (hx i))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact integrable_const _
  have huz (i x) : z * u i z x = Complex.exp (z * X i x) - m i z := by
    dsimp [u]
    rw [mul_sub, hvz, hmz]
    ring
  dsimp only [L]
  rw [← mul_div_assoc, div_eq_iff (Finset.prod_ne_zero_iff.mpr (fun i hi => hnz i hi z hz)),
    ← integral_const_mul]
  have hp (x) : z ^ s.card * ∏ i ∈ s, u i z x =
      ∏ i ∈ s, (Complex.exp (z * X i x) - m i z) := by
    simp_rw [← huz, Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [hp]
  exact centered_identity s (fun i x => Complex.exp (z * X i x))
    (fun i => Complex.continuous_exp.comp (continuous_const.mul (hx i))) (fun i => m i z)
    (fun a => Complex.exp (g a z)) (fun a ha => he a ha z hz)

/-- It suffices to estimate the incremental cost of each insertion
relative to its isolated logarithm, uniformly in the previously marked set. -/
theorem norm_integral_prod_le_of_increments (s : Finset ι) {R r B : ℝ} (hr : 0 < r)
    (hrR : r < R) (hB : 0 ≤ B)
    (X : ι → Ω → ℂ) (hx : ∀ i, Continuous (X i))
    (hmean : ∀ i, ∫ x, X i x ∂μ = 0)
    (F : Finset ι → ℂ → ℂ)
    (hd : ∀ a ⊆ s, DifferentiableOn ℂ (F a) (ball 0 R))
    (h0 : ∀ a ⊆ s, F a 0 = 0) (h1 : ∀ a ⊆ s, HasDerivAt (F a) 0 0)
    (he : ∀ a ⊆ s, ∀ z ∈ ball (0 : ℂ) R, (∫ x, ∏ i ∈ a, Complex.exp (z * X i x) ∂μ) =
      Complex.exp (F a z))
    (hE : ∀ z ∈ ball (0 : ℂ) R, F ∅ z = 0)
    (hi : ∀ i ∈ s, ∀ a ⊆ s, i ∉ a → ∀ z ∈ ball (0 : ℂ) R,
      ‖F (insert i a) z - F a z - F {i} z‖ ≤ B) :
    ‖∫ x, ∏ i ∈ s, X i x ∂μ‖ ≤ (2 * Real.exp (B * (r / R) ^ 2) / r) ^ s.card := by
  let g := fun a z => F a z - ∑ i ∈ a, F {i} z
  have hs (i) (his : i ∈ s) : ({i} : Finset ι) ⊆ s := Finset.singleton_subset_iff.mpr his
  have hm (i) (his : i ∈ s) (z) (hz : z ∈ ball (0 : ℂ) R) :
      (∫ x, Complex.exp (z * X i x) ∂μ) = Complex.exp (F {i} z) := by
    simpa using he _ (hs i his) z hz
  refine norm_integral_prod_le s hr hrR X hx hmean ?_ g ?_ ?_ ?_ ?_ ?_
  · intro i his z hz
    rw [hm i his z hz]
    exact Complex.exp_ne_zero _
  · intro a ha
    exact (hd a ha).sub (DifferentiableOn.fun_sum (fun i hii => hd _ (hs i (ha hii))))
  · intro a ha
    simp [g, h0 a ha, Finset.sum_eq_zero (s := a) (fun i hii => h0 _ (hs i (ha hii)))]
  · intro a ha
    have H := (h1 a ha).fun_sub
      (HasDerivAt.fun_sum (u := a) (fun i hii => h1 _ (hs i (ha hii))))
    simpa [g] using H
  · intro a ha z hz
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card ha)) hB)
    induction a using Finset.induction_on with
    | empty => simp [g, hE z hz]
    | @insert i a hia ih =>
      have his := ha (Finset.mem_insert_self i a)
      have has := (Finset.subset_insert i a).trans ha
      rw [Finset.card_insert_of_notMem hia, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have hp : g (insert i a) z = g a z + (F (insert i a) z - F a z - F {i} z) := by
        simp only [g, Finset.sum_insert hia]
        ring
      rw [hp]
      exact (norm_add_le _ _).trans (add_le_add (ih has) (hi i his a has hia z hz))
  · intro a ha z hz
    rw [he a ha z hz, Finset.prod_congr (s₂ := a)
      (g := fun i => Complex.exp (F {i} z)) rfl (fun i hii => hm i (ha hii) z hz),
      ← Complex.exp_sum, ← Complex.exp_add]
    simp [g]

end Mettapedia.ProbabilityTheory.SeparatedMoments
