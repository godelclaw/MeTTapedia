import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Averaging a finite jet on an open set

A single integrable envelope on the parameter set suffices to differentiate
the integral up to the last available continuous derivative. The norm
estimate at a point can use a sharper envelope specific to that point.
-/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Topology

namespace Mettapedia.Analysis

variable {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Ω]

/-- The order zero case includes the value of the integrand. -/
structure DominatedJets (μ : Measure Ω) (h : Ω → E → F) (s : Set E)
    (n : ℕ) (B : Ω → ℝ) : Prop where
  regular : ∀ᵐ w ∂μ, ∀ x ∈ s, ContDiffAt ℝ n (h w) x
  meas : ∀ k : ℕ, k ≤ n → ∀ x ∈ s,
    AEStronglyMeasurable (fun w => iteratedFDeriv ℝ k (h w) x) μ
  bound : ∀ᵐ w ∂μ, ∀ x ∈ s, ∀ k : ℕ, k ≤ n → ‖iteratedFDeriv ℝ k (h w) x‖ ≤ B w
  integrable : Integrable B μ

namespace DominatedJets

variable {μ : Measure Ω} {h : Ω → E → F} {s : Set E} {B : Ω → ℝ} {k n : ℕ} {x : E}

theorem integrable_jet (H : DominatedJets μ h s n B) (hk : k ≤ n) (hx : x ∈ s) :
    Integrable (fun w => iteratedFDeriv ℝ k (h w) x) μ :=
  H.integrable.mono' (H.meas k hk x hx) (H.bound.mono fun _ hw => hw x hx k hk)

theorem hasFDerivAt (H : DominatedJets μ h s n B) (hs : s ∈ 𝓝 x) (hk : k < n) :
    HasFDerivAt (fun y => ∫ w, iteratedFDeriv ℝ k (h w) y ∂μ)
      (∫ w, fderiv ℝ (iteratedFDeriv ℝ k (h w)) x ∂μ) x := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y w => iteratedFDeriv ℝ k (h w) y)
    (F' := fun y w => fderiv ℝ (iteratedFDeriv ℝ k (h w)) y)
    hs (mem_of_superset hs fun y hy => H.meas k hk.le y hy)
    (H.integrable_jet hk.le (mem_of_mem_nhds hs)) ?_ ?_ H.integrable ?_
  · simp_rw [fderiv_iteratedFDeriv]
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) F
    exact e.continuous.comp_aestronglyMeasurable (H.meas (k+1) hk _ (mem_of_mem_nhds hs))
  · filter_upwards [H.bound] with w hw
    intro y hy
    simpa only [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
      using hw y hy (k+1) hk
  · filter_upwards [H.regular] with w hw
    intro y hy
    exact ((hw y hy).differentiableAt_iteratedFDeriv (m := k) (by exact_mod_cast hk)).hasFDerivAt

/-- Equality of jets, with no derivative of order n+1 required. -/
theorem integral (H : DominatedJets μ h s n B) (hs : s ∈ 𝓝 x) (hk : k ≤ n) :
    iteratedFDeriv ℝ k (fun y => ∫ w, h w y ∂μ) x =
      ∫ w, iteratedFDeriv ℝ k (h w) x ∂μ := by
  induction k generalizing x with
  | zero =>
    simp_rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.integral_comp_comm
      (μ := μ) (fun w => h w x)).symm
  | succ k ih =>
    have he : iteratedFDeriv ℝ k (fun y => ∫ w, h w y ∂μ) =ᶠ[𝓝 x]
        fun y => ∫ w, iteratedFDeriv ℝ k (h w) y ∂μ :=
      (eventually_eventually_nhds.mpr hs).mono fun _ hy => ih hy (Nat.le_of_succ_le hk)
    simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      he.fderiv_eq, (H.hasFDerivAt hs hk).fderiv]
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) F
    exact (ContinuousLinearEquiv.integral_comp_comm (μ := μ) (𝕜 := ℝ)
      (E := E →L[ℝ] E [×k]→L[ℝ] F) (F := E [×(k+1)]→L[ℝ] F) e.symm.toContinuousLinearEquiv
        (fun w => fderiv ℝ (iteratedFDeriv ℝ k (h w)) x)).symm

theorem contDiffOn (H : DominatedJets μ h s n B) (hs : IsOpen s) :
    ContDiffOn ℝ n (fun y => ∫ w, h w y ∂μ) s := by
  have he (m : ℕ) (hm : m ≤ n) : Set.EqOn
      (iteratedFDerivWithin ℝ m (fun y => ∫ w, h w y ∂μ) s)
      (fun x => ∫ w, iteratedFDeriv ℝ m (h w) x ∂μ) s :=
    (iteratedFDerivWithin_of_isOpen m hs).trans fun _ hx => H.integral (hs.mem_nhds hx) hm
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn hs.uniqueDiffOn]
  constructor
  · intro m hm
    refine ContinuousOn.congr ?_ (he m hm)
    exact continuousOn_of_dominated (F := fun x w => iteratedFDeriv ℝ m (h w) x)
      (H.meas m hm) (fun _ hx => H.bound.mono fun _ hw => hw _ hx _ hm)
      H.integrable (H.regular.mono fun _ hw x hx =>
        ((hw x hx).continuousAt_iteratedFDeriv (k := m) (by exact_mod_cast hm)).continuousWithinAt)
  · intro m hm
    exact DifferentiableOn.congr
      (fun _ hx => (H.hasFDerivAt (hs.mem_nhds hx) hm).differentiableAt.differentiableWithinAt)
      (he m hm.le)

theorem norm_le (H : DominatedJets μ h s n B) (hs : s ∈ 𝓝 x) (hk : k ≤ n)
    {v : Ω → ℝ} (hv : Integrable v μ)
    (hle : ∀ᵐ w ∂μ, ‖iteratedFDeriv ℝ k (h w) x‖ ≤ v w) :
    ‖iteratedFDeriv ℝ k (fun y => ∫ w, h w y ∂μ) x‖ ≤ ∫ w, v w ∂μ := by
  rw [H.integral hs hk]
  exact norm_integral_le_of_norm_le hv hle

private theorem stronglyMeasurable_derivative [FiniteDimensional ℝ E]
    (hs : IsOpen s) (hx : x ∈ s) (hm : ∀ y ∈ s, StronglyMeasurable fun w => h w y)
    (hd : ∀ w, DifferentiableAt ℝ (h w) x) :
    StronglyMeasurable (fun w => fderiv ℝ (h w) x) := by
  classical
  have he (v : E) : StronglyMeasurable (fun w => fderiv ℝ (h w) x v) := by
    let y (j : ℕ) := x + (j:ℝ)⁻¹ • v
    have hu : Tendsto y atTop (𝓝 x) := by
      simpa [y] using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.smul_const v
        |>.const_add x
    let g (j : ℕ) := if y j ∈ s then fun w => (j:ℝ) • (h w (y j) - h w x) else fun _ => 0
    refine stronglyMeasurable_of_tendsto atTop (f := g) (fun j => ?_)
      (tendsto_pi_nhds.mpr fun w => ?_)
    · unfold g
      split_ifs with hj
      · exact stronglyMeasurable_const.smul ((hm _ hj).sub (hm _ hx))
      · exact stronglyMeasurable_const
    · have ht : Tendsto (fun j : ℕ => ‖(j:ℝ)‖) atTop atTop := by
        simpa using (tendsto_natCast_atTop_atTop (R := ℝ))
      refine ((hd w).hasFDerivAt.lim v ht).congr' ?_
      filter_upwards [hu.eventually (hs.eventually_mem hx)] with j hj
      simp only [g, hj, ite_true, y]
  let b := Module.finBasis ℝ E
  let c (i) := (b.coord i).toContinuousLinearMap
  let L (i) := ContinuousLinearMap.smulRightL ℝ E F (c i)
  have heq : (fun w => fderiv ℝ (h w) x) =
      fun w => ∑ i, L i (fderiv ℝ (h w) x (b i)) := by
    funext w
    ext v
    conv_lhs => rw [← b.sum_equivFun v, map_sum]
    rw [sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    rfl
  rw [heq]
  convert (Finset.stronglyMeasurable_sum Finset.univ fun i _ =>
    (L i).continuous.comp_stronglyMeasurable (he (b i))) using 1
  funext w
  rw [Finset.sum_apply]

/-- For finite-dimensional parameters, measurability at fixed arguments
suffices. The construction uses a basis only to prove measurability. -/
theorem stronglyMeasurable_jet [FiniteDimensional ℝ E] (hs : IsOpen s)
    (hm : ∀ y ∈ s, StronglyMeasurable fun w => h w y)
    (hd : ∀ w, ∀ y ∈ s, ContDiffAt ℝ n (h w) y)
    (hk : k ≤ n) (hx : x ∈ s) :
    StronglyMeasurable (fun w => iteratedFDeriv ℝ k (h w) x) := by
  induction k generalizing x with
  | zero =>
    simp_rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp_stronglyMeasurable (hm x hx)
  | succ k ih =>
    simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) F
    exact e.symm.continuous.comp_stronglyMeasurable
      (stronglyMeasurable_derivative (h := fun w => iteratedFDeriv ℝ k (h w)) hs hx
        (fun _ hy => ih (Nat.le_of_succ_le hk) hy)
        (fun w => (hd w x hx).differentiableAt_iteratedFDeriv (by exact_mod_cast hk)))

variable [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [SecondCountableTopology Ω]
    [CompactSpace Ω]

/-- Joint continuity, as for a compactly truncated noise integral, gives
the required local domination. The auxiliary constant may depend on the
size of the parameter space. It does not enter the pointwise estimate. -/
theorem of_compact (ht : IsCompact s) (hreg : ∀ w, ContDiff ℝ n (h w))
    (hcont : ∀ k : ℕ, k ≤ n →
      Continuous (fun p : E × Ω => iteratedFDeriv ℝ k (h p.2) p.1)) (μ : Measure Ω)
    [IsFiniteMeasure μ] :
    ∃ B, DominatedJets μ h s n (fun _ => B) := by
  classical
  have hb (k : ℕ) : ∃ c : ℝ, k ≤ n → ∀ w, ∀ x ∈ s, ‖iteratedFDeriv ℝ k (h w) x‖ ≤ c := by
    by_cases hk : k ≤ n
    · obtain ⟨c, hc⟩ := (ht.prod (isCompact_univ (X := Ω))).exists_bound_of_continuousOn
        (hcont k hk).continuousOn
      exact ⟨c, fun _ w x hx => hc (x, w) ⟨hx, Set.mem_univ _⟩⟩
    exact ⟨0, fun h => (hk h).elim⟩
  choose c hc using hb
  refine ⟨(Finset.range (n+1)).sup' (by simp) c, ae_of_all _ (fun w _ _ => (hreg w).contDiffAt), ?_, ?_, integrable_const _⟩
  · intro k hk x _
    exact ((hcont k hk).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ fun w x hx k hk => (hc k hk w x hx).trans
      (Finset.le_sup' c (Finset.mem_range.mpr (by omega)))

end DominatedJets

end Mettapedia.Analysis
