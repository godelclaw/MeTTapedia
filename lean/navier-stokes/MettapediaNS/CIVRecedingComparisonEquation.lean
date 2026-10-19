import MettapediaNS.CIVRecedingComparisonInputs

/-!
# The actual scalar equation in comparison coordinates

Compact scalar and transport pairings are combined with their actual
integrability before Fubini is applied. The single radial diffusion
direction, vector drift and selected zero divergence are transported
together. The equation remains that of the original joint limit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingComparisonEquation

open Set Filter Function MeasureTheory
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVRecedingGeometry
open CIVRecedingDriftCompactness CIVRecedingDriftReconstruction CIVRecedingScalarEquation
open CIVRecedingComparisonInputs CIVRecedingHilbertCoordinates
open scoped Topology ContDiff NNReal

def radialDirection (_i : Fin 1) : Plane := basisVector 0

def limitPairing (q : Profile) (v : Observation → Profile) (Φ : Profile) : Profile := fun p =>
  q p * linearTest Φ p + q p * v (0, none) p * directional (spaceDirection 0) Φ p +
    q p * v (1, none) p * directional (spaceDirection 1) Φ p

theorem pairing_zero_off_support (q : Profile) (v : Observation → Profile)
    {Φ : Profile} {p : ProfilePoint} (hp : p ∉ tsupport Φ) : limitPairing q v Φ p = 0 := by
  have hn : p ∉ tsupport (directional (spaceDirection 0) Φ) :=
    fun hh => hp ((tsupport_fderiv_apply_subset ℝ (spaceDirection 0)) hh)
  simp only [limitPairing, linearTest, directional, fderiv_of_notMem_tsupport ℝ hp,
    fderiv_of_notMem_tsupport ℝ hn, _root_.zero_apply, add_zero, mul_zero]

private theorem weight_bound {K : Set ProfilePoint} (hK : IsCompact K)
    {ψ : Profile} (hψ : Continuous ψ) :
    ∃ L : ℝ, ∀ᵐ p ∂volume.restrict K, ‖ψ p‖ ≤ L := by
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn hψ.continuousOn
  exact ⟨L, (ae_restrict_mem hK.measurableSet).mono (fun p hp => hL p hp)⟩

/-- The exact compact pairing is integrable before its three terms are
combined. This prevents a formal integral of a nonintegrable product
from being mistaken for the distributional scalar equation. -/
theorem integrable_pairing {q : Profile} {v : Observation → Profile}
    (hq : Measurable q) (hv : ∀ i, Measurable (v i)) {K : Set ProfilePoint} (hK : IsCompact K)
    (M C : ℝ≥0) (hqb : ∀ᵐ p ∂volume.restrict K, |q p| ≤ M)
    (hvb : ∀ i, ∀ᵐ p ∂volume.restrict K, |v i p| ≤ C)
    {Φ : Profile} (hΦ : ContDiff ℝ ∞ Φ) (hs : tsupport Φ ⊆ K) :
    Integrable (limitPairing q v Φ) ∧
      (∫ p, limitPairing q v Φ p) = scalarPairing q (v (0, none)) (v (1, none)) Φ K := by
  let ν := (volume : Measure ProfilePoint).restrict K
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hq2 : MemLp q 2 ν := MemLp.of_bound hq.aestronglyMeasurable (M : ℝ)
    (by simpa only [Real.norm_eq_abs] using hqb)
  have hv2 (i : Observation) : MemLp (v i) 2 ν :=
    MemLp.of_bound (hv i).aestronglyMeasurable (C : ℝ)
      (by simpa only [Real.norm_eq_abs] using hvb i)
  obtain ⟨L0, hL0⟩ := weight_bound hK (linearTest_smooth hΦ).continuous
  obtain ⟨L1, hL1⟩ := weight_bound hK (directional_smooth hΦ (spaceDirection 0)).continuous
  obtain ⟨L2, hL2⟩ := weight_bound hK (directional_smooth hΦ (spaceDirection 1)).continuous
  have hi0 : Integrable (fun p => q p * linearTest Φ p) ν :=
    (hq2.integrable (by norm_num)).mul_bdd (linearTest_smooth hΦ).continuous.aestronglyMeasurable hL0
  have hi1 : Integrable (fun p => q p * v (0, none) p * directional (spaceDirection 0) Φ p) ν :=
    (hq2.integrable_mul (hv2 (0, none))).mul_bdd
      (directional_smooth hΦ _).continuous.aestronglyMeasurable hL1
  have hi2 : Integrable (fun p => q p * v (1, none) p * directional (spaceDirection 1) Φ p) ν :=
    (hq2.integrable_mul (hv2 (1, none))).mul_bdd
      (directional_smooth hΦ _).continuous.aestronglyMeasurable hL2
  have hi : IntegrableOn (limitPairing q v Φ) K := (hi0.add hi1).add hi2
  have he : K.indicator (limitPairing q v Φ) = limitPairing q v Φ := by
    funext p
    by_cases hp : p ∈ K
    · simp [hp]
    · simp only [indicator_of_notMem hp, pairing_zero_off_support q v (fun hh => hp (hs hh))]
  have hig : Integrable (limitPairing q v Φ) := by
    rw [← he]
    exact hi.integrable_indicator hK.measurableSet
  refine ⟨hig, ?_⟩
  have hr : (∫ p in K, limitPairing q v Φ p) = ∫ p, limitPairing q v Φ p := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact fun p hp => pairing_zero_off_support q v (fun hh => hp (hs hh))
  rw [← hr]
  change (∫ p in K, q p * linearTest Φ p +
      q p * v (0, none) p * directional (spaceDirection 0) Φ p +
      q p * v (1, none) p * directional (spaceDirection 1) Φ p) = _
  have ha := integral_add (hi0.add hi1) hi2
  have hb := integral_add hi0 hi1
  simp only [ν, Pi.add_apply] at ha hb
  rw [ha, hb]
  rfl

theorem pairing_testOperator (q : Profile) (v : Observation → Profile)
    {Φ : Profile} (hΦ : ContDiff ℝ ∞ Φ) (t : ℝ) (x : Plane) :
    limitPairing q v Φ (t, x) = q (t, x) * CIVWeakTimeEquation.testOperator radialDirection
      (fun s y => limitDrift v (s, y)) (fun _ _ => 0) (curry Φ) t x := by
  have ht := CIVLiftedWeakEquation.time_derivative (hΦ.of_le (by simp)) t x
  change fderiv ℝ Φ (t, x) (1, (0, 0)) = deriv (fun s => Φ (s, x)) t at ht
  have hr := CIVLiftedWeakEquation.space_derivative (hΦ.of_le (by simp)) t x (basisVector 0)
  have hz := CIVLiftedWeakEquation.space_derivative (hΦ.of_le (by simp)) t x (basisVector 1)
  have hrr := CIVLiftedWeakEquation.space_second_derivative hΦ t x (basisVector 0)
  have hb : directional (limitDrift v (t, x)) (curry Φ t) x =
      v (0, none) (t, x) * directional (basisVector 0) (curry Φ t) x +
        v (1, none) (t, x) * directional (basisVector 1) (curry Φ t) x := by
    rw [directional_decomposition]
    simp only [limitDrift, coordinate_vector, Fin.sum_univ_two]
  unfold CIVWeakTimeEquation.testOperator partialLaplacian
  simp only [Fin.sum_univ_one, radialDirection, zero_mul, add_zero]
  change _ = q (t, x) * (deriv (fun s => Φ (s, x)) t +
    directional (limitDrift v (t, x)) (curry Φ t) x +
      directional (basisVector 0) (directional (basisVector 0) (curry Φ t)) x)
  rw [hb, ← ht]
  rw [show directional (basisVector 0) (curry Φ t) x = directional (spaceDirection 0) Φ (t, x) from
    by
      change fderiv ℝ (fun y => Φ (t, y)) x (basisVector 0) =
        fderiv ℝ Φ (t, x) (spaceDirection 0)
      simpa only [spaceDirection_eq_basisVector] using hr.symm]
  rw [show directional (basisVector 1) (curry Φ t) x = directional (spaceDirection 1) Φ (t, x) from
    by
      change fderiv ℝ (fun y => Φ (t, y)) x (basisVector 1) =
        fderiv ℝ Φ (t, x) (spaceDirection 1)
      simpa only [spaceDirection_eq_basisVector] using hz.symm]
  rw [show directional (basisVector 0) (directional (basisVector 0) (curry Φ t)) x =
      directional (spaceDirection 0) (directional (spaceDirection 0) Φ) (t, x) from
    by
      change directional (basisVector 0) (directional (basisVector 0) (fun y => Φ (t, y))) x = _
      simpa only [spaceDirection_eq_basisVector] using hrr.symm]
  change q (t, x) * _ + _ + _ = _
  unfold linearTest directional
  ring

/-- The original compact scalar equation gives the zero-divergence
adjoint equation in the actual meridional measure. -/
theorem weak_equation_zero {T : ℝ} {q : Profile} {v : Observation → Profile}
    (hq : Measurable q) (hv : ∀ i, Measurable (v i)) (M C : ℝ≥0)
    (hqb : ∀ k, ∀ᵐ p ∂volume.restrict (cylinder T k), |q p| ≤ M)
    (hvb : ∀ k i, ∀ᵐ p ∂volume.restrict (cylinder T k), |v i p| ≤ C)
    (heq : ∀ k (Φ : Profile), ContDiff ℝ ∞ Φ → HasCompactSupport Φ → tsupport Φ ⊆ cylinder T k →
      scalarPairing q (v (0, none)) (v (1, none)) Φ (cylinder T k) = 0) :
    ∀ ψ : ℝ → Plane → ℝ, ContDiff ℝ ∞ (uncurry ψ) → HasCompactSupport (uncurry ψ) →
      tsupport (uncurry ψ) ⊆ Iio T ×ˢ univ →
      (∫ t, ∫ x, q (t, x) * CIVWeakTimeEquation.testOperator radialDirection
        (fun s y => limitDrift v (s, y)) (fun _ _ => 0) ψ t x) = 0 := by
  let : (volume : Measure Plane).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  intro ψ hψ hc hs
  obtain ⟨k, hk⟩ := compact_subset_cylinder hc.isCompact (fun p hp => (hs hp).1.le)
  obtain ⟨hi, he⟩ := integrable_pairing hq hv (cylinder_compact T k) M C (hqb k) (hvb k) hψ hk
  calc
    _ = ∫ p, limitPairing q v (uncurry ψ) p := by
      symm
      rw [Measure.volume_eq_prod, integral_prod _ (by simpa only [Measure.volume_eq_prod] using hi)]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => pairing_testOperator q v hψ t x
    _ = 0 := he.trans (heq k (uncurry ψ) hψ hc hk)

/-- The SAME selected divergence, proved zero from the actual rows,
puts the original scalar equation into the Hilbert comparison contract. -/
theorem weak_equation_selected {T : ℝ} {q : Profile} {v : Observation → Profile}
    (hq : Measurable q) (hv : ∀ i, Measurable (v i)) (M C : ℝ≥0)
    (hqb : ∀ k, ∀ᵐ p ∂volume.restrict (cylinder T k), |q p| ≤ M)
    (hvb : ∀ k i, ∀ᵐ p ∂volume.restrict (cylinder T k), |v i p| ≤ C)
    (hsel : ∀ᵐ t ∂volume.restrict (Iio T),
      CIVComparisonOn.selectedDivergence (fun s => pushVector (fun x => limitDrift v (s, x)))
        (spatialMeasure volume) t =ᵐ[spatialMeasure volume] 0)
    (heq : ∀ k (Φ : Profile), ContDiff ℝ ∞ Φ → HasCompactSupport Φ → tsupport Φ ⊆ cylinder T k →
      scalarPairing q (v (0, none)) (v (1, none)) Φ (cylinder T k) = 0) :
    ∀ φ : ℝ → HilbertPlane → ℝ, ContDiff ℝ ∞ (uncurry φ) → HasCompactSupport (uncurry φ) →
      tsupport (uncurry φ) ⊆ Iio T ×ˢ univ →
      (∫ t, ∫ y, q (t, coordinates.symm y) *
        CIVWeakTimeEquation.testOperator (fun i => coordinates (radialDirection i))
          (fun s => pushVector (fun x => limitDrift v (s, x)))
          (CIVComparisonOn.selectedDivergence (fun s => pushVector (fun x => limitDrift v (s, x)))
            (spatialMeasure volume)) φ t y ∂spatialMeasure volume) = 0 := by
  intro φ hφ hc hs
  have he := weak_equation_push radialDirection (fun s x => limitDrift v (s, x))
    (fun _ _ => 0) (fun t x => q (t, x)) (weak_equation_zero hq hv M C hqb hvb heq) φ hφ hc hs
  calc
    _ = ∫ t, ∫ y, q (t, coordinates.symm y) *
        CIVWeakTimeEquation.testOperator (fun i => coordinates (radialDirection i))
          (fun s => pushVector (fun x => limitDrift v (s, x)))
          (fun _ _ => 0) φ t y ∂spatialMeasure volume := by
      apply integral_congr_ae
      filter_upwards [ae_imp_of_ae_restrict hsel] with t ht
      by_cases htI : t ∈ Iio T
      · apply integral_congr_ae
        filter_upwards [ht htI] with y hy
        simp only [CIVWeakTimeEquation.testOperator, hy, Pi.zero_apply, zero_mul]
      · apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          have hout : (t, y) ∉ tsupport (uncurry φ) := fun hh => htI (hs hh).1
          have hz : φ t y = 0 := image_eq_zero_of_notMem_tsupport (f := uncurry φ) hout
          simp only [CIVWeakTimeEquation.testOperator, hz, mul_zero]
    _ = 0 := he

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingComparisonEquation
