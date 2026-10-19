import MettapediaNS.CIVActualDriftCompactness
import MettapediaNS.CIVRawComparisonInputs
import MettapediaNS.CIVActualScalarDecay

/-!
# Actual original-fluid comparison and scalar vanishing

The smooth exhausting representatives, observation cylinders, joint
limits, Sobolev time slices and scalar equation are all constructed from
the stated original local unforced fluid and CIV geometry. The resulting
comparison concerns its actual normalized potential scalar. The original
uniform time decay then forces that same scalar to vanish off axis,
including its retained upper-time trace. The nonzero lifted trace is
preserved throughout the comparison argument. This does not assert an
ancient Navier--Stokes momentum equation or local regularity of the fluid.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVActualComparison

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVCirculation CIVCirculationComparison CIVComponentRescaling CIVPartialDiffusion
open CIVRawCirculationRescaling CIVRawPotentialVorticity CIVRawScalarSources
open CIVPotentialLift CIVActualLiftBounds CIVAngularEquation CIVAngularSmooth CIVActualMeanWeakEquation
open CIVPrelimitExtensions CIVScalarCompactness CIVHilbertCoordinates
open CIVDriftCompactness (Coordinate)
open CIVDriftReconstruction (derivative)
open CIVScalarAxisLimit (zeroExtension)
open CIVRawDriftWeakLimit (limitDrift)
open scoped Topology ContDiff NNReal

/-- Actual original-fluid hypotheses produce common limit fields,
sharp comparison and vanishing of their potential scalar. No separate
representative family, cylinder cover, scalar equation, derivative bound
or remote-past decay hypothesis is assumed. -/
theorem actual_scalar_abs_comparison
    {u : VelocityField} {p : PressureField} {ℓ c : ℕ → ℝ} {r M C h ε : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hp : ∀ s ∈ Ioo (-(r ^ 2)) 0,
      ContDiffOn ℝ 1 (fun y : Space => p (s, y)) (ball (0 : Space) r))
    (heq : ∀ s ∈ Ioo (-(r ^ 2)) 0, ∀ y ∈ ball (0 : Space) r,
      navierStokesResidual u p s y = 0)
    (hdiv : ∀ z ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r, spatialDivergence u z.1 z.2 = 0)
    (hE : ∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r), weightedDefect u z ≤ ε)
    (hε : 0 ≤ ε)
    (hbound : ∀ z : ProfilePoint,
      (z.1, pack z.2.1 0 z.2.2) ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r →
      0 ≤ z.2.1 → ∀ i : Fin 3,
      |component (meanVelocity u) i z| ≤ C * (-z.1) ^ (-componentWeight h i) ∧
      (∀ j : Fin 2, |directional (spaceDirection j) (component (meanVelocity u) i) z| ≤
        C * (-z.1) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
      (∀ j k : Fin 2, |directional (spaceDirection j)
        (directional (spaceDirection k) (component (meanVelocity u) i)) z| ≤
        C * (-z.1) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2))))
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hh : 0 < h) (hhhalf : h < 1 / 2) (hmargin : M < r)
    (hc : ∀ᶠ n in atTop, |c n| ≤ M) (hC : 0 ≤ C) (T : ℝ) (hT : T < 0) :
    ∃ G : ℕ → VelocityField,
    let δ : ℕ → ℝ := fun n => (ℓ n) ^ (2 * h)
    let B : ℕ → Profile := fun n => normalizedRadial (meanVelocity (G n)) (ℓ n) (δ n) (c n)
    let W : ℕ → Profile := fun n => normalizedAxial (meanVelocity (G n)) (ℓ n) (δ n) (c n)
    let Q : ℕ → Profile := fun n => normalizedPotential (meanVelocity (G n)) (ℓ n) (δ n) (c n)
    ∃ q : C(AncientDomain T, ℝ), ∃ a : Option Coordinate → (ℝ × LiftSpace) → ℝ,
      ∃ g : Coordinate → Coordinate → (ℝ × LiftSpace) → ℝ, ∃ σ : ℕ → ℕ,
      StrictMono σ ∧ (∀ n, ContDiff ℝ ∞ (G n)) ∧
      (∀ S L b : ℝ, 0 < b → ∀ᶠ n in atTop, ∀ t ∈ Icc (-S) (-b), ∀ x ∈ box L,
        meanVelocity u =ᶠ[𝓝 ((ℓ n) ^ 2 * t, physicalSample (ℓ n) (δ n) (c n) x)]
          meanVelocity (G n)) ∧
      (∀ S, IsCompact S → TendstoUniformlyOn
        (fun n z => rawLift (Q (σ n)) z.1) q atTop S) ∧
      (∀ i, Measurable (a i)) ∧ (∀ i j, Measurable (g i j)) ∧
      (∀ k i w, MemLp w 2 (volume.restrict (CIVAncientCylinders.cylinder T k)) →
        Tendsto (fun n => ∫ z in CIVAncientCylinders.cylinder T k,
          CIVRawDriftCompactness.observation (B (σ n)) (W (σ n)) i z * w z)
            atTop (𝓝 (∫ z in CIVAncientCylinders.cylinder T k, a i z * w z))) ∧
      (∀ k i j w, MemLp w 2 (volume.restrict (CIVAncientCylinders.cylinder T k)) →
        Tendsto (fun n => ∫ z in CIVAncientCylinders.cylinder T k,
          CIVRawDerivativeObservations.observation (B (σ n)) (W (σ n)) i j z * w z)
            atTop (𝓝 (∫ z in CIVAncientCylinders.cylinder T k, g i j z * w z))) ∧
      (∀ (k : ℕ) (i : Fin 4), ∀ᵐ z ∂volume.restrict (CIVAncientCylinders.cylinder T k),
        a (some (.inl i)) z = (a none z / 2) * z.2.1 i) ∧
      (∀ k, ∀ᵐ z ∂volume.restrict (CIVAncientCylinders.cylinder T k),
        (∑ i : Coordinate, g i i z) = a none z) ∧
      (∀ (k : ℕ) (i : Fin 4), ∀ᵐ z ∂volume.restrict (CIVAncientCylinders.cylinder T k),
        g (.inr ()) (.inl i) z = -z.2.1 i * zeroExtension q z) ∧
      CIVComparisonOn.HasLocalSobolevBounds (Iio T)
        (fun t => pushVector (fun x => limitDrift a (t, x)))
        (fun t y => zeroExtension q (t, coordinates.symm y)) (spatialMeasure volume) ∧
      (∀ᵐ t ∂volume.restrict (Iio T),
        CIVSobolevRepresentative.HasWeakFDeriv (fun x => limitDrift a (t, x))
          (fun x => derivative (fun i j => g i j (t, x))) volume ∧
        LocallyIntegrable (fun x => limitDrift a (t, x)) volume ∧
        LocallyIntegrable (fun x => derivative (fun i j => g i j (t, x))) volume ∧
        CIVComparisonOn.selectedDivergence (fun s => pushVector (fun x => limitDrift a (s, x)))
          (spatialMeasure volume) t =ᵐ[spatialMeasure volume]
            (fun y => a none (t, coordinates.symm y))) ∧
      (∀ φ : ℝ → HilbertLift → ℝ, ContDiff ℝ ∞ (uncurry φ) → HasCompactSupport (uncurry φ) →
        tsupport (uncurry φ) ⊆ Iio T ×ˢ univ →
        (∫ t, ∫ y, zeroExtension q (t, coordinates.symm y) *
          CIVWeakTimeEquation.testOperator (fun i => coordinates (radialDirection i))
            (fun s => pushVector (fun x => limitDrift a (s, x)))
            (CIVComparisonOn.selectedDivergence (fun s => pushVector (fun x => limitDrift a (s, x)))
              (spatialMeasure volume)) φ t y ∂spatialMeasure volume) = 0) ∧
      (∀ᵐ s ∂volume.restrict (Iio T), ∀ N : ℝ, 0 ≤ N →
        (∀ᵐ y ∂spatialMeasure volume, |zeroExtension q (s, coordinates.symm y)| ≤ N) →
        ∀ᵐ t ∂volume.restrict (Iio T ∩ Ioi s), ∀ᵐ y ∂spatialMeasure volume,
          |zeroExtension q (t, coordinates.symm y)| ≤ N) ∧
      (∀ z : AncientDomain T, |q z| ≤ coefficientBound C h (-z.1.1)) ∧
      (∀ᵐ t ∂volume.restrict (Iio T), ∀ᵐ y ∂spatialMeasure volume,
        zeroExtension q (t, coordinates.symm y) = 0) ∧
      ∀ z : AncientDomain T, q z = 0 := by
  let δ : ℕ → ℝ := fun n => (ℓ n) ^ (2 * h)
  have hscale := CIVOriginalRescaling.anisotropic_scales_tendsto_zero hℓ hℓ0 hh hhhalf
  obtain ⟨G, Ω, hdata, hcover⟩ := exists_exhausting_extensions hu hℓ hℓ0 hscale.2 hmargin hc
  refine ⟨G, ?_⟩
  dsimp only
  obtain ⟨q, a, σ, hσ, hlim, hstrong, ham, ha, hab, haw, hprod, hdivlim, heqlim,
      g, hgm, hg, hgb, hgw, hrow, hradial, htrace, hcurl, hqb⟩ :=
    CIVActualDriftCompactness.actual_joint_compactness_of_extensions
      hu hp heq hdiv hE hε hbound hdata hcover hℓ hℓ0 hh hhhalf hmargin hc hC T hT
      (CIVAncientCylinders.cylinder T) (CIVAncientCylinders.cylinder_compact T)
      (CIVAncientCylinders.cylinder_time_le T)
  let A := (coefficientBound C h (-T)).toNNReal
  let D := (4 * CIVActualScalarLipschitz.jetConstant C (-T)).toNNReal
  have hinputs := CIVRawComparisonInputs.comparison_data ham hgm A D A (zeroExtension q)
    (fun k i => hab k (some i)) hgb hqb
    (fun k i j Φ hΦ hc hs => (hrow k i j Φ hΦ hc hs).2.2) htrace
  have hgood : ∀ᵐ t ∂volume.restrict (Iio T),
      CIVSobolevRepresentative.HasWeakFDeriv (fun x => limitDrift a (t, x))
        (fun x => derivative (fun i j => g i j (t, x))) volume ∧
      LocallyIntegrable (fun x => limitDrift a (t, x)) volume ∧
      LocallyIntegrable (fun x => derivative (fun i j => g i j (t, x))) volume :=
    hinputs.2.mono fun t ht => ⟨ht.1, ht.2.1, ht.2.2.1⟩
  have hscalar := CIVRawComparisonInputs.weak_equation_selected q a g hgood htrace heqlim
  have hrawm : Measurable (limitDrift a) :=
    CIVDriftReconstruction.measurable_vector (fun i => ham (some i))
  have hmap : Measurable (fun z : ℝ × HilbertLift => (z.1, coordinates.symm z.2)) :=
    measurable_fst.prodMk (coordinates.symm.continuous.measurable.comp measurable_snd)
  have hBm : Measurable (uncurry (fun t => pushVector (fun x => limitDrift a (t, x)))) :=
    coordinates.continuous.measurable.comp (hrawm.comp hmap)
  have hqm : Measurable (uncurry (fun t y => zeroExtension q (t, coordinates.symm y))) :=
    (CIVScalarAxisLimit.measurable_zeroExtension q).comp hmap
  let : (volume : Measure LiftSpace).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin 4))).prod (volume : Measure ℝ))
    infer_instance
  have hcomparison := CIVComparisonOn.weak_solution_abs_comparison_on
    (V := fun i => coordinates (radialDirection i)) isOpen_Iio ordConnected_Iio hBm hqm hinputs.1 hscalar
  have hmeanmatch : ∀ S L b : ℝ, 0 < b → ∀ᶠ n in atTop, ∀ t ∈ Icc (-S) (-b), ∀ x ∈ box L,
      meanVelocity u =ᶠ[𝓝 ((ℓ n) ^ 2 * t, physicalSample (ℓ n) (δ n) (c n) x)]
        meanVelocity (G n) := by
    intro S L b hb
    filter_upwards [hcover S L b hb] with n hn t ht x hx
    exact (mean_force_germs_of_extension (hdata n).2.1 (hdata n).2.2.2.1
      (hdata n).2.2.2.2.1 (hn t ht x hx)).2.1
  have hgeom := bounds_of_actual_mean_germs hu (fun n => (hdata n).1) hbound hℓ hℓ0
    hh hhhalf hmargin hc hC hmeanmatch
  have hdecay : ∀ z : AncientDomain T, |q z| ≤ coefficientBound C h (-z.1.1) :=
    CIVActualScalarDecay.bound_of_compact_limit hT hσ hlim
      (fun S L b hb => (hgeom S L b hb).mono fun n hn z ht hx => (hn z ht hx).1)
  have hpast := CIVActualScalarDecay.uniform_past_smallness hT hC hh hhhalf hdecay
  have hz := CIVComparisonOn.weak_ancient_solution_eq_zero_of_sobolev_data
    hBm hqm hinputs.1 hscalar hpast
  have hqzero := CIVActualScalarDecay.eq_zero_of_ae_time hz
  exact ⟨q, a, g, σ, hσ, (fun n => (hdata n).1), hmeanmatch, hlim, ham, hgm, haw, hgw,
    hradial, htrace, hcurl, hinputs.1, hinputs.2, hscalar, hcomparison, hdecay, hz, hqzero⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVActualComparison
