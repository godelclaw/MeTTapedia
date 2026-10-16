import MettapediaNS.CIVMollifiedEnergy
import MettapediaNS.CIVCubicTime

/-!
# Space-time energy for the actual CIV comparison

The exact time identity is integrated on the fixed cylinder used by the
spatial estimate. Fubini is applied to an integrable rate, without asserting a
common derivative exceptional set for all spatial points. The scalar
bound is the one supplied by the bounded weak-solution hypotheses of
Constantin--Ignatova--Vicol, arXiv:2609.20803v2, Lemma 3.3.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVSpaceTimeEnergy

open Set Filter Function MeasureTheory ContinuousLinearMap Metric
open CIVPartialDiffusion CIVTransportCommutator CIVMollifier CIVGrowingBarrier
open CIVWeakTimeEquation CIVCubicTime CIVComparisonTrace
open scoped Topology ContDiff Convolution NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The complete mollified right-hand side is measurable jointly in time
and space, including the weak drift-divergence correction. -/
theorem stronglyMeasurable_rhs {n : ℕ} (V : Fin n → E)
    {B : ℝ → E → E} {d q : ℝ → E → ℝ} {η : E → ℝ}
    (hB : Measurable (uncurry B)) (hd : Measurable (uncurry d))
    (hq : Measurable (uncurry q)) (hqloc : ∀ t, LocallyIntegrable (q t) μ)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    StronglyMeasurable (fun p : ℝ × E =>
      partialLaplacian V (q p.1 ⋆[lsmul ℝ ℝ, μ] η) p.2 -
        smoothedTransport (μ := μ) (B p.1) (d p.1) η (q p.1) p.2) := by
  have heval : Continuous (fun p : E × E => fderiv ℝ η p.1 p.2) :=
    ((hη.fderiv_right (m := ∞) (by simp)).continuous.comp continuous_fst).clm_apply
      continuous_snd
  have hBy : Measurable (fun p : (ℝ × E) × E => B p.1.1 p.2) :=
    hB.comp (measurable_fst.fst.prodMk measurable_snd)
  have hdy : Measurable (fun p : (ℝ × E) × E => d p.1.1 p.2) :=
    hd.comp (measurable_fst.fst.prodMk measurable_snd)
  have hqy : Measurable (fun p : (ℝ × E) × E => q p.1.1 p.2) :=
    hq.comp (measurable_fst.fst.prodMk measurable_snd)
  have hxy : Measurable (fun p : (ℝ × E) × E => p.1.2 - p.2) :=
    measurable_fst.snd.sub measurable_snd
  have hm := hqy.mul ((heval.measurable.comp (hxy.prodMk hBy)).sub
    ((hη.continuous.measurable.comp hxy).mul hdy))
  have hT : StronglyMeasurable (fun p : ℝ × E =>
      smoothedTransport (μ := μ) (B p.1) (d p.1) η (q p.1) p.2) := by
    simpa only [smoothedTransport, Pi.mul_apply, Pi.sub_apply, Function.comp_def] using!
      hm.stronglyMeasurable.integral_prod_right' (ν := μ)
  have hL := CIVSpaceTimeSmoothing.stronglyMeasurable_convolution (μ := μ) hq
    (partialLaplacian_smooth hη V).continuous
  simp_rw [partialLaplacian_convolution V (hqloc _) hη hc]
  exact hL.sub hT

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_space_slice {a b : ℝ} {F : ℝ → E → ℝ} {C : ℝ≥0}
    (hF : LipschitzOnWith C (uncurry F) (Icc a b ×ˢ univ)) {t : ℝ}
    (ht : t ∈ Icc a b) : Continuous (F t) := by
  exact hF.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    (fun x => ⟨ht, mem_univ x⟩)

omit [BorelSpace E] in
/-- On a fixed spatial region, an integrable pointwise cubic rate can be
integrated in either order. No simultaneous pointwise time derivative is
required. -/
theorem integrate_cubic_increment {v g : ℝ → E → ℝ} {S : Set E} {s t : ℝ}
    (hs : IntegrableOn (fun x => (v s x) ^ 3) S μ)
    (ht : IntegrableOn (fun x => (v t x) ^ 3) S μ)
    (hr : Integrable (fun p : ℝ × E => 3 * (v p.1 p.2) ^ 2 * g p.1 p.2)
      ((volume.restrict (uIoc s t)).prod (μ.restrict S)))
    (hinc : ∀ x, (v t x) ^ 3 - (v s x) ^ 3 =
      ∫ u in s..t, 3 * (v u x) ^ 2 * g u x) :
    (∫ x in S, (v t x) ^ 3 ∂μ) - (∫ x in S, (v s x) ^ 3 ∂μ) =
      ∫ u in s..t, ∫ x in S, 3 * (v u x) ^ 2 * g u x ∂μ := by
  rw [← integral_sub ht hs]
  simp_rw [hinc]
  exact (intervalIntegral_integral_swap hr).symm

private theorem rate_integrable_on_cylinder
    {a b s t : ℝ} {v g : ℝ → E → ℝ} {S : Set E} {U G : ℝ}
    (hv : ContinuousOn (uncurry v) (Icc a b ×ˢ univ))
    (hg : StronglyMeasurable (uncurry g)) (hS : IsCompact S)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hvb : ∀ u ∈ Icc a b, ∀ x, 0 ≤ v u x ∧ v u x ≤ U)
    (hgb : ∀ u x, |g u x| ≤ G) :
    Integrable (fun p : ℝ × E => 3 * (v p.1 p.2) ^ 2 * g p.1 p.2)
      ((volume.restrict (uIoc s t)).prod (μ.restrict S)) := by
  rw [Measure.prod_restrict]
  have hsub : uIoc s t ×ˢ S ⊆ Icc a b ×ˢ univ :=
    Set.prod_mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)) (subset_univ _)
  have hvm := (hv.mono hsub).aestronglyMeasurable (μ := volume.prod μ)
    (measurableSet_uIoc.prod hS.measurableSet)
  have hfinite : (volume.prod μ) (uIoc s t ×ˢ S) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top
      (lt_of_le_of_lt (measure_mono uIoc_subset_uIcc) isCompact_uIcc.measure_lt_top)
      hS.measure_lt_top
  apply IntegrableOn.of_bound hfinite ((aestronglyMeasurable_const.mul (hvm.pow 2)).mul
    hg.aestronglyMeasurable.restrict) (3 * U ^ 2 * G)
  filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod hS.measurableSet)] with p hp
  have hpI := uIcc_subset_Icc hs ht (uIoc_subset_uIcc hp.1)
  have hvp := hvb p.1 hpI p.2
  have hvp2 : (v p.1 p.2) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hvp.1 hvp.2 2
  change ‖3 * (v p.1 p.2) ^ 2 * g p.1 p.2‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * (v p.1 p.2)^2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hvp2 (by norm_num)) (hgb p.1 p.2)
    (abs_nonneg _) (by positivity)

/-- The actual weak equation yields the integrated cubic identity on
every forward subinterval. Both integrability and the identity are
derived; no energy or time-differentiation assumption is added. -/
theorem weak_solution_has_integrated_cubic_identity
    {n : ℕ} {V : Fin n → E} {a b δ ε : ℝ} (hab : a < b) (hδ : 0 < δ) (hε : 0 < ε)
    {B : ℝ → E → E} {d q : ℝ → E → ℝ} {U P D : ℝ}
    (hweak : WeakSolutionOn (Ioo (a - δ) (b + δ)) V B d q μ)
    (hBm : Measurable (uncurry B)) (hdm : Measurable (uncurry d))
    (hqm : Measurable (uncurry q)) (hBc : ∀ u, Continuous (B u))
    (hqloc : ∀ u, LocallyIntegrable (q u) μ)
    (hqd : ∀ u, LocallyIntegrable (fun y => q u y * d u y) μ)
    (hBb : ∀ u y, ‖B u y‖ ≤ P) (hdb : ∀ u y, |d u y| ≤ D)
    (hqb : ∀ u y, |q u y| ≤ U) (hU : 0 ≤ U) :
    ∃ C A : ℝ≥0, ∃ F : ℝ → E → ℝ,
      (∀ x, LipschitzWith C (fun u => F u x)) ∧
      LipschitzOnWith (C + A) (uncurry F) (Icc a b ×ˢ univ) ∧
      (∀ᵐ u ∂volume.restrict (Icc a b), ∀ x,
        (q u ⋆[lsmul ℝ ℝ, μ] kernel μ ε hε) x = F u x) ∧
      ∀ M σ K s t : ℝ, 0 ≤ M → 0 < σ → 0 ≤ K →
        s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
        let v := fun u x => max (F u x - (M + σ * (height x + K * (u - s)))) 0
        let g := fun u x => partialLaplacian V (q u ⋆[lsmul ℝ ℝ, μ] kernel μ ε hε) x -
          smoothedTransport (μ := μ) (B u) (d u) (kernel μ ε hε) (q u) x - σ * K
        IntervalIntegrable (fun u => ∫ x, 3 * (v u x) ^ 2 * g u x ∂μ) volume s t ∧
        (∫ x, (v t x) ^ 3 ∂μ) - (∫ x, (v s x) ^ 3 ∂μ) =
          ∫ u in s..t, ∫ x, 3 * (v u x) ^ 2 * g u x ∂μ := by
  let η := kernel μ ε hε
  have hη : ContDiff ℝ ∞ η := (bump ε hε).contDiff_normed
  have hcη : HasCompactSupport η := (bump ε hε).hasCompactSupport_normed
  obtain ⟨C, A, F, hFt, hFjoint, he, hinc⟩ :=
    weak_solution_has_cubic_time_identity hab hδ hweak hBm hdm hqm hBc
      hqloc hqd hBb hdb hqb hη hcη
  have hFb : ∀ u ∈ Icc a b, ∀ x, |F u x| ≤ U :=
    representative_uniform_bound ε hε hab (fun x => (hFt x).continuous.continuousOn)
      (Eventually.of_forall fun u => Eventually.of_forall (hqb u)) he
  refine ⟨C, A, F, hFt, hFjoint, he, ?_⟩
  intro M σ K s t hM hσ hK hs ht hst
  let ψ : ℝ → E → ℝ := fun u x => M + σ * (height x + K * (u - s))
  let v := fun u x => max (F u x - ψ u x) 0
  let g := fun u x => partialLaplacian V (q u ⋆[lsmul ℝ ℝ, μ] η) x -
    smoothedTransport (μ := μ) (B u) (d u) η (q u) x - σ * K
  let S := closedBall (0 : E) (U / σ)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hJ : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hψc : Continuous (uncurry ψ) := continuous_const.add
    (continuous_const.mul ((height_smooth.continuous.comp continuous_snd).add
      (continuous_const.mul (continuous_fst.sub continuous_const))))
  have hv : ContinuousOn (uncurry v) (Icc a b ×ˢ univ) :=
    (hFjoint.continuousOn.sub hψc.continuousOn).sup continuousOn_const
  have hvc (u : ℝ) (hu : u ∈ Icc a b) : Continuous (v u) := by
    exact ((continuous_space_slice hFjoint hu).sub
      (hψc.comp (continuous_const.prodMk continuous_id))).max continuous_const
  have hvb : ∀ u ∈ Icc s t, ∀ x, 0 ≤ v u x ∧ v u x ≤ U := by
    intro u hu x
    refine ⟨le_max_right _ _, max_le ?_ hU⟩
    have hψ0 : 0 ≤ ψ u x := add_nonneg hM (mul_nonneg hσ.le
      (add_nonneg (height_pos x).le (mul_nonneg hK (sub_nonneg.mpr hu.1))))
    exact (sub_le_self (F u x) hψ0).trans ((le_abs_self _).trans (hFb u (hJ hu) x))
  have hsupp (u : ℝ) (hu : u ∈ Icc s t) : support (v u) ⊆ S :=
    excess_support_subset hM hσ hK hu.1
      (fun x => (le_abs_self _).trans (hFb u (hJ hu) x)) norm_le_height
  have hzero (u : ℝ) (hu : u ∈ Icc s t) (x : E) (hx : x ∉ S) : v u x = 0 := by
    by_contra hn
    exact hx (hsupp u hu hn)
  have hgm : StronglyMeasurable (uncurry g) :=
    (stronglyMeasurable_rhs V hBm hdm hqm hqloc hη hcη).sub stronglyMeasurable_const
  let G := U * ((∫ z, |partialLaplacian V η z| ∂μ) +
    P * (∫ z, ‖fderiv ℝ η z‖ ∂μ) + D * (∫ z, |η z| ∂μ)) + |σ * K|
  have hgb : ∀ u x, |g u x| ≤ G := by
    intro u x
    exact (abs_sub _ _).trans (add_le_add
      (CIVSmoothedTimeBound.smoothed_rhs_abs_le V (hBb u) (hdb u) (hqb u)
        (hqloc u) hη hcη x) (le_refl _))
  have hr := rate_integrable_on_cylinder (μ := μ)
    (hv.mono (Set.prod_mono hJ (subset_refl _))) hgm hS
    (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hvb hgb
  have hvi (u : ℝ) (hu : u ∈ Icc a b) : IntegrableOn (fun x => (v u x) ^ 3) S μ :=
    ContinuousOn.integrableOn_compact hS ((hvc u hu).pow 3).continuousOn
  have hpoint (x : E) : (v t x) ^ 3 - (v s x) ^ 3 =
      ∫ u in s..t, 3 * (v u x) ^ 2 * g u x := by
    have hbar (u : ℝ) : ψ u x = (σ * K) * u +
        (M + σ * height x - σ * K * s) := by dsimp [ψ]; ring
    dsimp only [v, g]
    simp_rw [hbar]
    exact hinc x (σ * K) (M + σ * height x - σ * K * s) s hs t ht
  have hid := integrate_cubic_increment (hvi s hs) (hvi t ht) hr hpoint
  have hE (u : ℝ) (hu : u ∈ Icc s t) :
      (∫ x in S, (v u x) ^ 3 ∂μ) = ∫ x, (v u x) ^ 3 ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hzero u hu x hx]; norm_num
  have hR (u : ℝ) (hu : u ∈ Icc s t) :
      (∫ x in S, 3 * (v u x) ^ 2 * g u x ∂μ) = ∫ x, 3 * (v u x) ^ 2 * g u x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hzero u hu x hx]; ring
  have hri : IntervalIntegrable (fun u => ∫ x in S, 3 * (v u x) ^ 2 * g u x ∂μ)
      volume s t := intervalIntegrable_iff.mpr hr.integral_prod_left
  change IntervalIntegrable (fun u => ∫ x, 3 * (v u x) ^ 2 * g u x ∂μ) volume s t ∧ _
  constructor
  · apply hri.congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    exact hR u (by simpa only [uIcc_of_le hst] using uIoc_subset_uIcc hu)
  · rw [hE s (left_mem_Icc.mpr hst), hE t (right_mem_Icc.mpr hst)] at hid
    rw [hid]
    apply intervalIntegral.integral_congr
    intro u hu
    exact hR u (by simpa only [uIcc_of_le hst] using hu)

end Mettapedia.FluidDynamics.NavierStokes.CIVSpaceTimeEnergy
