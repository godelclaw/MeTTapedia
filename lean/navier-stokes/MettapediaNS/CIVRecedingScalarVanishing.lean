import MettapediaNS.CIVRecedingComparisonEquation
import MettapediaNS.CIVRecedingScalarDecay

/-!
# Vanishing of the same actual receding scalar

The joint drift observations determine Sobolev comparison data and the
selected divergence in the transported scalar equation. Uniform decay
in the remote past then forces vanishing. Continuity recovers every
point of the translated spatial plane and its retained upper-time trace.
The original-fluid constructor is a separate consumer of this theorem.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingScalarVanishing

open Set Filter Function MeasureTheory
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVRecedingDriftCompactness
open CIVRecedingScalarCompactness CIVRecedingScalarProducts CIVRecedingScalarEquation
open CIVRecedingDriftReconstruction CIVRecedingComparisonInputs CIVRecedingComparisonEquation
open CIVRecedingHilbertCoordinates
open scoped Topology ContDiff NNReal

/-- No independent comparison inequality is supplied: it is derived
from the same row identities, trace and partially diffusive equation. -/
theorem zero_of_joint_comparison_data {T : ℝ} (q : C(AncientDomain T, ℝ))
    (v : Observation → Profile) (hv : ∀ i, Measurable (v i)) (M C : ℝ≥0)
    (hqb : ∀ k, ∀ᵐ p ∂volume.restrict (cylinder T k), |timeExtension q p| ≤ M)
    (hvb : ∀ k i, ∀ᵐ p ∂volume.restrict (cylinder T k), |v i p| ≤ C)
    (hrow : ∀ k i j (Φ : Profile), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ cylinder T k →
      (∫ p in cylinder T k, v (i, none) p * directional (spaceDirection j) Φ p) =
        -(∫ p in cylinder T k, v (i, some j) p * Φ p))
    (htrace : ∀ k, ∀ᵐ p ∂volume.restrict (cylinder T k), v (0, some 0) p + v (1, some 1) p = 0)
    (heq : ∀ k (Φ : Profile), ContDiff ℝ ∞ Φ → HasCompactSupport Φ → tsupport Φ ⊆ cylinder T k →
      scalarPairing (timeExtension q) (v (0, none)) (v (1, none)) Φ (cylinder T k) = 0)
    (hpast : ∀ e > 0, ∃ S : ℝ, S < T ∧ ∀ z : AncientDomain T, z.1.1 ≤ S → |q z| ≤ e) :
    ∀ z : AncientDomain T, q z = 0 := by
  let : (volume : Measure Plane).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  let : (volume : Measure ProfilePoint).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure Plane))
    infer_instance
  have hqm := measurable_timeExtension q
  obtain ⟨hlocal, hgood⟩ := comparison_data hv C M (timeExtension q) hvb hqb hrow htrace
  have hsel := hgood.mono (fun _ ht => ht.2.2.2)
  have he := weak_equation_selected hqm hv M C hqb hvb hsel heq
  have hbm : Measurable (limitDrift v) := measurable_vector (fun i => hv (i, none))
  have hmap : Measurable (fun p : ℝ × HilbertPlane => (p.1, coordinates.symm p.2)) :=
    measurable_fst.prodMk (coordinates.symm.continuous.measurable.comp measurable_snd)
  have hB : Measurable (uncurry (fun t => pushVector (fun x => limitDrift v (t, x)))) :=
    coordinates.continuous.measurable.comp (hbm.comp hmap)
  have hQ : Measurable (uncurry (fun t y => timeExtension q (t, coordinates.symm y))) := hqm.comp hmap
  have hp : ∀ e : ℝ, 0 < e → ∃ S : ℝ,
      ∀ᵐ t ∂volume.restrict (Iio S), ∀ᵐ y ∂spatialMeasure (volume : Measure Plane),
        |timeExtension q (t, coordinates.symm y)| ≤ e := by
    intro e he
    obtain ⟨S, hST, hS⟩ := hpast e he
    refine ⟨S, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    have htT : t ≤ T := ht.le.trans hST.le
    exact Eventually.of_forall fun y => by
      simpa only [timeExtension, dite_eq_left htT] using
        hS ⟨(t, coordinates.symm y), htT⟩ ht.le
  have hz := CIVComparisonOn.weak_ancient_solution_eq_zero_of_sobolev_data
    (V := fun i => coordinates (radialDirection i)) hB hQ hlocal he hp
  have hzraw : ∀ᵐ t ∂volume.restrict (Iio T), ∀ᵐ x : Plane, timeExtension q (t, x) = 0 := by
    filter_upwards [hz] with t ht
    change ∀ᵐ y ∂(volume : Measure Plane).map coordinates.toHomeomorph.toMeasurableEquiv,
      timeExtension q (t, coordinates.symm y) = 0 at ht
    rw [coordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding.ae_map_iff] at ht
    change ∀ᵐ x : Plane, timeExtension q (t, coordinates.symm (coordinates x)) = 0 at ht
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using ht
  have hzprod : timeExtension q =ᵐ[(volume.restrict (Iio T)).prod (volume : Measure Plane)]
      (fun _ => 0) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hqm measurable_const)).mpr hzraw
  rw [Measure.restrict_prod_eq_prod_univ] at hzprod
  let O : Set ProfilePoint := {p | p.1 < T}
  have hO : IsOpen O := isOpen_lt continuous_fst continuous_const
  have hF : ContinuousOn (timeExtension q) O := by
    let f : O → AncientDomain T := fun p => ⟨p.1, p.2.le⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk (fun p => p.2.le)
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun p : O => timeExtension q p.1)
    have hext : (fun p : O => timeExtension q p.1) = fun p => q (f p) := by
      funext p
      simp only [timeExtension, dite_eq_left (show p.1.1 ≤ T from p.2.le), f]
    rw [hext]
    exact q.continuous.comp hf
  have hsub : O ⊆ Iio T ×ˢ univ := fun p hp => ⟨hp, mem_univ _⟩
  have hzero := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset hsub hzprod) hO hF continuousOn_const
  have hi (p : AncientDomain T) (ht : p.1.1 < T) : q p = 0 := by
    have hh : timeExtension q p.1 = 0 := hzero ht
    simpa only [timeExtension, dite_eq_left p.2] using hh
  intro p
  let s : ℕ → AncientDomain T := fun n =>
    ⟨(p.1.1 - 1 / ((n : ℝ) + 1), p.1.2),
      (sub_le_self _ (by positivity)).trans p.2⟩
  have hs (n : ℕ) : (s n).1.1 < T :=
    (sub_lt_self _ (by positivity)).trans_le p.2
  have hsz (n : ℕ) : q (s n) = 0 := hi (s n) (hs n)
  have hst : Tendsto s atTop (𝓝 p) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun n : ℕ => (p.1.1 - 1 / ((n : ℝ) + 1), p.1.2)) atTop (𝓝 (p.1.1, p.1.2))
    have ht : Tendsto (fun n : ℕ => p.1.1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 p.1.1) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := p.1.1)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact ht.prodMk_nhds tendsto_const_nhds
  have ht := q.continuous.continuousAt.tendsto.comp hst
  change Tendsto (fun n => q (s n)) atTop (𝓝 (q p)) at ht
  rw [show (fun n => q (s n)) = (fun _ => 0) from funext hsz] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingScalarVanishing
