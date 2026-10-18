import MettapediaNS.CIVDriftReconstruction
import MettapediaNS.CIVSobolevDivergence
import MettapediaNS.CIVComparisonOn
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Hilbert coordinates for the actual lifted drift

The cylindrical lift uses the product-max norm. The comparison theorem
uses an inner product space. The continuous linear equivalence below
transports the same field and weak derivative, and pushes forward the
original Haar measure. It does not give the product-max norm an inner
product or replace the physical divergence by zero.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVHilbertCoordinates

open Set Filter Function MeasureTheory
open CIVPotentialLift CIVPartialDiffusion CIVSobolevRepresentative
open scoped Topology ContDiff NNReal

/-- The Hilbert product of the four radial coordinates and the axial one. -/
abbrev HilbertLift := WithLp 2 LiftSpace

instance hilbertMeasurableSpace : MeasurableSpace HilbertLift := borel HilbertLift

instance hilbertBorelSpace : BorelSpace HilbertLift := ⟨rfl⟩

/-- This is a continuous linear change of norm, not a claimed isometry. -/
def coordinates : LiftSpace ≃L[ℝ] HilbertLift :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 4)) ℝ).symm

/-- The actual source measure is transported with the spatial coordinates. -/
def spatialMeasure (μ : Measure LiftSpace) : Measure HilbertLift := μ.map coordinates

instance spatialMeasure_isAddHaar (μ : Measure LiftSpace) [μ.IsAddHaarMeasure] :
    (spatialMeasure μ).IsAddHaarMeasure := coordinates.isAddHaarMeasure_map μ

/-- Change the coordinates of a vector field, at the same spatial point. -/
def pushVector (f : LiftSpace → LiftSpace) (y : HilbertLift) : HilbertLift :=
  coordinates (f (coordinates.symm y))

/-- A spatial derivative transforms by conjugation. -/
def pushDerivative (g : LiftSpace → LiftSpace →L[ℝ] LiftSpace)
    (y : HilbertLift) : HilbertLift →L[ℝ] HilbertLift :=
  coordinates.conjContinuousAlgEquiv (g (coordinates.symm y))

theorem measurable_pushVector {f : LiftSpace → LiftSpace} (hf : Measurable f) :
    Measurable (pushVector f) :=
  coordinates.continuous.measurable.comp (hf.comp coordinates.symm.continuous.measurable)

theorem measurable_pushDerivative {g : LiftSpace → LiftSpace →L[ℝ] LiftSpace}
    (hg : Measurable g) : Measurable (pushDerivative g) :=
  coordinates.conjContinuousAlgEquiv.continuous.measurable.comp
    (hg.comp coordinates.symm.continuous.measurable)

theorem pushDerivative_apply (g : LiftSpace → LiftSpace →L[ℝ] LiftSpace)
    (y z : HilbertLift) :
    pushDerivative g y z = coordinates (g (coordinates.symm y) (coordinates.symm z)) := by
  simp [pushDerivative]

/-- The finite equivalence constants are retained in the velocity bound. -/
theorem norm_pushVector_le (f : LiftSpace → LiftSpace) (y : HilbertLift) :
    ‖pushVector f y‖ ≤ ‖coordinates.toContinuousLinearMap‖ * ‖f (coordinates.symm y)‖ :=
  coordinates.toContinuousLinearMap.le_opNorm _

/-- Both coordinate constants enter the derivative bound. -/
theorem norm_pushDerivative_le (g : LiftSpace → LiftSpace →L[ℝ] LiftSpace)
    (y : HilbertLift) :
    ‖pushDerivative g y‖ ≤ ‖coordinates.toContinuousLinearMap‖ *
      ‖g (coordinates.symm y)‖ * ‖coordinates.symm.toContinuousLinearMap‖ := by
  let e : LiftSpace →L[ℝ] HilbertLift := coordinates.toContinuousLinearMap
  let e' : HilbertLift →L[ℝ] LiftSpace := coordinates.symm.toContinuousLinearMap
  change ‖e.comp ((g (coordinates.symm y)).comp e')‖ ≤
    ‖e‖ * ‖g (coordinates.symm y)‖ * ‖e'‖
  calc
    _ ≤ ‖e‖ * ‖(g (coordinates.symm y)).comp e'‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖e‖ * (‖g (coordinates.symm y)‖ * ‖e'‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

/-- The actual matrix trace is invariant under the change of norm. -/
theorem trace_pushDerivative (g : LiftSpace → LiftSpace →L[ℝ] LiftSpace)
    (y : HilbertLift) :
    LinearMap.trace ℝ HilbertLift (pushDerivative g y).toLinearMap =
      LinearMap.trace ℝ LiftSpace (g (coordinates.symm y)).toLinearMap := by
  exact LinearMap.trace_conj' _ coordinates.toLinearEquiv

theorem locallyIntegrable_pushVector {μ : Measure LiftSpace}
    {f : LiftSpace → LiftSpace} (hf : LocallyIntegrable f μ) :
    LocallyIntegrable (pushVector f) (spatialMeasure μ) := by
  change LocallyIntegrable (pushVector f) (μ.map coordinates.toHomeomorph)
  apply (locallyIntegrable_map_homeomorph coordinates.toHomeomorph (f := pushVector f)).2
  rw [← locallyIntegrableOn_univ] at hf ⊢
  simpa [pushVector, Function.comp_def] using
    coordinates.toContinuousLinearMap.locallyIntegrableOn_comp hf

theorem locallyIntegrable_pushDerivative {μ : Measure LiftSpace}
    {g : LiftSpace → LiftSpace →L[ℝ] LiftSpace} (hg : LocallyIntegrable g μ) :
    LocallyIntegrable (pushDerivative g) (spatialMeasure μ) := by
  change LocallyIntegrable (pushDerivative g) (μ.map coordinates.toHomeomorph)
  apply (locallyIntegrable_map_homeomorph coordinates.toHomeomorph (f := pushDerivative g)).2
  rw [← locallyIntegrableOn_univ] at hg ⊢
  simpa [pushDerivative, Function.comp_def] using
    coordinates.conjContinuousAlgEquiv.toContinuousLinearEquiv.toContinuousLinearMap.locallyIntegrableOn_comp hg

private theorem pulled_directional {φ : HilbertLift → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x v : LiftSpace) :
    fderiv ℝ (fun y => φ (coordinates y)) x v =
      fderiv ℝ φ (coordinates x) (coordinates v) := by
  have h := ((hφ.differentiable (by simp) (coordinates x)).hasFDerivAt).comp x
    coordinates.hasFDerivAt
  exact congrArg (fun A : LiftSpace →L[ℝ] ℝ => A v) h.fderiv

/-- Change of coordinates preserves the genuine weak derivative against
all compact smooth tests. Local integrability justifies pushing the vector
integral through the same continuous linear equivalence. -/
theorem hasWeakFDeriv_push {μ : Measure LiftSpace} [μ.IsAddHaarMeasure]
    {f : LiftSpace → LiftSpace} {g : LiftSpace → LiftSpace →L[ℝ] LiftSpace}
    (hw : HasWeakFDeriv f g μ) (hf : LocallyIntegrable f μ)
    (hg : LocallyIntegrable g μ) :
    HasWeakFDeriv (pushVector f) (pushDerivative g) (spatialMeasure μ) := by
  intro v φ hφ hc
  let ψ : LiftSpace → ℝ := fun x => φ (coordinates x)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp coordinates.contDiff
  have hcψ : HasCompactSupport ψ := hc.comp_homeomorph coordinates.toHomeomorph
  have hgv : LocallyIntegrable (fun x => g x (coordinates.symm v)) μ := by
    rw [← locallyIntegrableOn_univ] at hg ⊢
    exact (ContinuousLinearMap.apply ℝ LiftSpace (coordinates.symm v)).locallyIntegrableOn_comp hg
  have hi : Integrable (fun x => fderiv ℝ ψ x (coordinates.symm v) • f x +
      ψ x • g x (coordinates.symm v)) μ :=
    (hf.integrable_smul_left_of_hasCompactSupport
      ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hcψ.fderiv_apply ℝ _)).add
      (hgv.integrable_smul_left_of_hasCompactSupport hψ.continuous hcψ)
  have he := coordinates.toContinuousLinearMap.integral_comp_comm hi
  rw [hw (coordinates.symm v) ψ hψ hcψ, map_zero] at he
  change (∫ y, fderiv ℝ φ y v • pushVector f y + φ y • pushDerivative g y v
    ∂μ.map coordinates.toHomeomorph.toMeasurableEquiv) = 0
  rw [integral_map_equiv]
  convert he using 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  simp [pushVector, pushDerivative_apply, ψ, pulled_directional hφ, map_add, map_smul]

/-- Only the selected diffusion directions are transported. No diffusion
in a missing axial direction is introduced by the change of norm. -/
theorem partialLaplacian_pull {n : ℕ} (V : Fin n → LiftSpace)
    {φ : HilbertLift → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : LiftSpace) :
    partialLaplacian V (fun y => φ (coordinates y)) x =
      partialLaplacian (fun i => coordinates (V i)) φ (coordinates x) := by
  apply Finset.sum_congr rfl
  intro i _
  have he : directional (V i) (fun y => φ (coordinates y)) =
      fun y => directional (coordinates (V i)) φ (coordinates y) := by
    funext y
    exact pulled_directional hφ y (V i)
  change directional (V i) (directional (V i) (fun y => φ (coordinates y))) x = _
  rw [he]
  exact pulled_directional (directional_smooth hφ _) x (V i)

/-- The adjoint scalar operator retains its transport, divergence and
partial diffusion under the actual coordinate map. -/
theorem testOperator_pull {n : ℕ} (V : Fin n → LiftSpace)
    (B : ℝ → LiftSpace → LiftSpace) (d : ℝ → LiftSpace → ℝ)
    (φ : ℝ → HilbertLift → ℝ) (hφ : ∀ t, ContDiff ℝ ∞ (φ t))
    (t : ℝ) (x : LiftSpace) :
    CIVWeakTimeEquation.testOperator V B d (fun t x => φ t (coordinates x)) t x =
      CIVWeakTimeEquation.testOperator (fun i => coordinates (V i))
        (fun t => pushVector (B t)) (fun t y => d t (coordinates.symm y)) φ t (coordinates x) := by
  simp only [CIVWeakTimeEquation.testOperator, pulled_directional (hφ t),
    partialLaplacian_pull V (hφ t), pushVector, ContinuousLinearEquiv.symm_apply_apply]

/-- The distributional scalar equation transfers with the same spatial
Haar measure, compact tests and selected diffusion directions. The source
equation is a premise; this does not infer it from compactness alone. -/
theorem weak_equation_push {μ : Measure LiftSpace} {n : ℕ} {I : Set ℝ}
    (V : Fin n → LiftSpace) (B : ℝ → LiftSpace → LiftSpace)
    (d q : ℝ → LiftSpace → ℝ)
    (heq : ∀ ψ : ℝ → LiftSpace → ℝ, ContDiff ℝ ∞ (uncurry ψ) →
      HasCompactSupport (uncurry ψ) → tsupport (uncurry ψ) ⊆ I ×ˢ univ →
      (∫ t, ∫ x, q t x * CIVWeakTimeEquation.testOperator V B d ψ t x ∂μ) = 0) :
    ∀ φ : ℝ → HilbertLift → ℝ, ContDiff ℝ ∞ (uncurry φ) →
      HasCompactSupport (uncurry φ) → tsupport (uncurry φ) ⊆ I ×ˢ univ →
      (∫ t, ∫ y, q t (coordinates.symm y) *
        CIVWeakTimeEquation.testOperator (fun i => coordinates (V i))
          (fun t => pushVector (B t)) (fun t y => d t (coordinates.symm y)) φ t y
        ∂spatialMeasure μ) = 0 := by
  intro φ hφ hc hφI
  let ψ : ℝ → LiftSpace → ℝ := fun t x => φ t (coordinates x)
  let H : (ℝ × LiftSpace) ≃ₜ (ℝ × HilbertLift) :=
    (Homeomorph.refl ℝ).prodCongr coordinates.toHomeomorph
  have hψ : ContDiff ℝ ∞ (uncurry ψ) :=
    hφ.comp (contDiff_fst.prodMk (coordinates.contDiff.comp contDiff_snd))
  have hcψ : HasCompactSupport (uncurry ψ) := hc.comp_homeomorph H
  have hψI : tsupport (uncurry ψ) ⊆ I ×ˢ univ := by
    intro p hp
    have hpx : (p.1, coordinates p.2) ∈ tsupport (uncurry φ) :=
      tsupport_comp_subset_preimage (uncurry φ)
        (continuous_fst.prodMk (coordinates.continuous.comp continuous_snd)) hp
    exact ⟨(hφI hpx).1, mem_univ _⟩
  have hφt (t : ℝ) : ContDiff ℝ ∞ (φ t) :=
    hφ.comp (contDiff_const.prodMk contDiff_id)
  have he := heq ψ hψ hcψ hψI
  rw [← he]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  change (∫ y, q t (coordinates.symm y) *
    CIVWeakTimeEquation.testOperator (fun i => coordinates (V i))
      (fun t => pushVector (B t)) (fun t y => d t (coordinates.symm y)) φ t y
    ∂μ.map coordinates.toHomeomorph.toMeasurableEquiv) = _
  rw [integral_map_equiv]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change q t (coordinates.symm (coordinates x)) *
    CIVWeakTimeEquation.testOperator (fun i => coordinates (V i))
      (fun t => pushVector (B t)) (fun t y => d t (coordinates.symm y)) φ t (coordinates x) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, ← testOperator_pull V B d φ hφt]

/-- The scalar divergence observation is the same matrix trace after
coordinate transport. It is not a free zero-divergence hypothesis. -/
theorem trace_push_reconstructed
    (a : CIVDriftCompactness.Coordinate → CIVDriftCompactness.Coordinate → LiftSpace → ℝ)
    (y : HilbertLift) :
    LinearMap.trace ℝ HilbertLift
      (pushDerivative (fun x => CIVDriftReconstruction.derivative (fun i j => a i j x)) y).toLinearMap =
      ∑ i, a i i (coordinates.symm y) := by
  rw [trace_pushDerivative]
  exact CIVDriftReconstruction.trace_derivative _

/-- The existing C1 divergence consumer applies to these same transported
fields. Every norm and the original nonzero trace are retained. -/
theorem hasWeakDivergence_push {μ : Measure LiftSpace} [μ.IsAddHaarMeasure]
    {f : LiftSpace → LiftSpace} {g : LiftSpace → LiftSpace →L[ℝ] LiftSpace}
    {C : ℝ≥0} {M : ℝ}
    (hw : HasWeakFDeriv f g μ) (hf : LocallyIntegrable f μ)
    (hg : LocallyIntegrable g μ) (hfb : ∀ᵐ x ∂μ, ‖f x‖ ≤ M)
    (hgb : ∀ᵐ x ∂μ, ‖g x‖ ≤ C) :
    CIVTransportCommutator.HasWeakDivergence (pushVector f)
      (fun y => LinearMap.trace ℝ LiftSpace (g (coordinates.symm y)).toLinearMap)
      (spatialMeasure μ) := by
  let L : ℝ≥0 := ‖coordinates.toContinuousLinearMap‖₊ * C *
    ‖coordinates.symm.toContinuousLinearMap‖₊
  have hfp : ∀ᵐ y ∂spatialMeasure μ,
      ‖pushVector f y‖ ≤ ‖coordinates.toContinuousLinearMap‖ * M := by
    change ∀ᵐ y ∂μ.map coordinates.toHomeomorph.toMeasurableEquiv,
      ‖pushVector f y‖ ≤ ‖coordinates.toContinuousLinearMap‖ * M
    rw [coordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding.ae_map_iff]
    filter_upwards [hfb] with x hx
    exact (norm_pushVector_le f (coordinates x)).trans
      (mul_le_mul_of_nonneg_left (by simpa using hx) (norm_nonneg _))
  have hgp : ∀ᵐ y ∂spatialMeasure μ, ‖pushDerivative g y‖ ≤ L := by
    change ∀ᵐ y ∂μ.map coordinates.toHomeomorph.toMeasurableEquiv,
      ‖pushDerivative g y‖ ≤ L
    rw [coordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding.ae_map_iff]
    filter_upwards [hgb] with x hx
    apply (norm_pushDerivative_le g (coordinates x)).trans
    dsimp only [L]
    simp only [NNReal.coe_mul, coe_nnnorm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by simpa using hx) (norm_nonneg _)) (norm_nonneg _)
  simpa only [trace_pushDerivative] using
    CIVSobolevDivergence.hasWeakDivergence_trace (hasWeakFDeriv_push hw hf hg)
      (locallyIntegrable_pushVector hf) (locallyIntegrable_pushDerivative hg) hfp hgp

/-- The comparison theorem's selected divergence equals the original
matrix trace on every valid spatial slice, almost everywhere in space. -/
theorem selectedDivergence_push_ae_eq {μ : Measure LiftSpace} [μ.IsAddHaarMeasure]
    (B : ℝ → LiftSpace → LiftSpace) (t : ℝ)
    {g : LiftSpace → LiftSpace →L[ℝ] LiftSpace}
    (hw : HasWeakFDeriv (B t) g μ) (hf : LocallyIntegrable (B t) μ)
    (hg : LocallyIntegrable g μ) :
    CIVComparisonOn.selectedDivergence (fun s => pushVector (B s)) (spatialMeasure μ) t =ᵐ[spatialMeasure μ]
      fun y => LinearMap.trace ℝ LiftSpace (g (coordinates.symm y)).toLinearMap := by
  have he := CIVWeakDerivativeSelection.selectedDerivative_ae_eq
    (f := fun s => pushVector (B s)) t (hasWeakFDeriv_push hw hf hg)
    (locallyIntegrable_pushVector hf) (locallyIntegrable_pushDerivative hg)
  filter_upwards [he] with y hy
  change LinearMap.trace ℝ HilbertLift _ = _
  rw [hy, trace_pushDerivative]

/-- The transported equation can use the comparison theorem's actual
selected divergence. Exceptional times are harmless because the tests
are supported in the time domain, rather than because a new derivative
is postulated there. -/
theorem weak_equation_push_selected {μ : Measure LiftSpace} [μ.IsAddHaarMeasure]
    {n : ℕ} {I : Set ℝ} (V : Fin n → LiftSpace)
    (B : ℝ → LiftSpace → LiftSpace)
    (g : ℝ → LiftSpace → LiftSpace →L[ℝ] LiftSpace) (q : ℝ → LiftSpace → ℝ)
    (hgood : ∀ᵐ t ∂volume.restrict I, HasWeakFDeriv (B t) (g t) μ ∧
      LocallyIntegrable (B t) μ ∧ LocallyIntegrable (g t) μ)
    (heq : ∀ ψ : ℝ → LiftSpace → ℝ, ContDiff ℝ ∞ (uncurry ψ) →
      HasCompactSupport (uncurry ψ) → tsupport (uncurry ψ) ⊆ I ×ˢ univ →
      (∫ t, ∫ x, q t x * CIVWeakTimeEquation.testOperator V B
        (fun t x => LinearMap.trace ℝ LiftSpace (g t x).toLinearMap) ψ t x ∂μ) = 0) :
    ∀ φ : ℝ → HilbertLift → ℝ, ContDiff ℝ ∞ (uncurry φ) →
      HasCompactSupport (uncurry φ) → tsupport (uncurry φ) ⊆ I ×ˢ univ →
      (∫ t, ∫ y, q t (coordinates.symm y) *
        CIVWeakTimeEquation.testOperator (fun i => coordinates (V i))
          (fun t => pushVector (B t))
          (CIVComparisonOn.selectedDivergence (fun t => pushVector (B t)) (spatialMeasure μ))
          φ t y ∂spatialMeasure μ) = 0 := by
  intro φ hφ hc hφI
  have he := weak_equation_push V B
    (fun t x => LinearMap.trace ℝ LiftSpace (g t x).toLinearMap) q heq φ hφ hc hφI
  rw [← he]
  apply integral_congr_ae
  filter_upwards [ae_imp_of_ae_restrict hgood] with t ht
  by_cases htI : t ∈ I
  · obtain ⟨hw, hf, hg⟩ := ht htI
    apply integral_congr_ae
    filter_upwards [selectedDivergence_push_ae_eq B t hw hf hg] with y hy
    simp only [CIVWeakTimeEquation.testOperator, hy]
  · apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    have houtside : (t, y) ∉ tsupport (uncurry φ) := fun h => htI (hφI h).1
    have hφz : φ t y = 0 :=
      image_eq_zero_of_notMem_tsupport (f := uncurry φ) houtside
    simp only [CIVWeakTimeEquation.testOperator, hφz, mul_zero]

end Mettapedia.FluidDynamics.NavierStokes.CIVHilbertCoordinates
