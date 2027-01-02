import MettapediaNS.CIVRawScalarProductLimit
import MettapediaNS.CIVDriftReconstruction
import MettapediaNS.CIVActualLiftBounds

/-!
# Compatible limits of the actual raw drift and trace

The five drift coordinates and the actual nonzero divergence correction
are extracted together on a refinement of the scalar subsequence. The
observations remain in raw radius coordinates, including near the axis.
No globally smooth radial-energy representation is assumed. Continuity
controls a finite early prefix; limits retain the sharp eventual bounds.
Compatible local limits are glued before forming scalar products. Spatial
weak derivatives needed by comparison are a separate obligation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawDriftCompactness

open Set Filter Function MeasureTheory
open _root_.NavierStokes.AxisymmetricFields (Profile)
open CIVPotentialLift CIVRawScalarSources CIVRawLiftEquation CIVActualLiftBounds
open CIVDriftCompactness (Coordinate coordinate)
open CIVDriftReconstruction (coordinate_abs_le)
open CIVWeakFieldLimit CIVScalarCompactness
open CIVScalarAxisLimit (zeroExtension)
open scoped Topology ContDiff NNReal

/-- All six observations belong to the same raw velocity. `none` is
the true trace -2B; `some i` observes drift coordinate i. -/
def observation (B W : Profile) : Option Coordinate → (ℝ × LiftSpace) → ℝ
  | none => fun p => -2 * rawLift B p
  | some i => fun p => coordinate i (rawDrift B W p)

theorem observation_continuous {B W : Profile} (hB : Continuous B)
    (hW : Continuous W) (i : Option Coordinate) : Continuous (observation B W i) := by
  cases i with
  | none => exact continuous_const.mul (rawLift_continuous hB)
  | some i => exact (coordinate i).continuous.comp (rawDrift_continuous hB hW)

/-- Actual drift norm and actual trace bounds pay all six observations,
including their axis values, without derivative bounds. -/
theorem observation_abs_le {B W : Profile} {p : ℝ × LiftSpace} {M : ℝ}
    (hb : ‖rawDrift B W p‖ ≤ M) (hd : |-2 * rawLift B p| ≤ M)
    (i : Option Coordinate) : |observation B W i p| ≤ M := by
  cases i with
  | none => exact hd
  | some i => exact (coordinate_abs_le i _).trans hb

/-- One refinement extracts all actual raw observations on every
prescribed compact set. The glued fields retain the original eventual
bounds, rather than the larger finite-prefix extraction constants. -/
theorem exists_subsequence_eventual {B W : ℕ → Profile}
    (hB : ∀ n, Continuous (B n)) (hW : ∀ n, Continuous (W n))
    (K : ℕ → Set (ℝ × LiftSpace)) (hK : ∀ k, IsCompact (K k))
    (C : ℕ → Option Coordinate → ℝ≥0)
    (hb : ∀ k i, ∀ᶠ n in atTop, ∀ p ∈ K k, |observation (B n) (W n) i p| ≤ C k i)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    ∃ v : Option Coordinate → (ℝ × LiftSpace) → ℝ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ i, Measurable (v i)) ∧
      (∀ k i, MemLp (v i) 2 (volume.restrict (K k))) ∧
      (∀ k i, ∀ᵐ p ∂volume.restrict (K k), |v i p| ≤ C k i) ∧
      ∀ k i w, MemLp w 2 (volume.restrict (K k)) →
        Tendsto (fun n => ∫ p in K k, observation (B (τ (σ n))) (W (τ (σ n))) i p * w p)
          atTop (𝓝 (∫ p in K k, v i p * w p)) := by
  choose D hD using fun k i => exists_uniform_bound_of_eventual (hK k)
    (fun n => (observation_continuous (hB n) (hW n) i).continuousOn) (C k i) (hb k i)
  let μ (i : ℕ × Option Coordinate) : Measure (ℝ × LiftSpace) := volume.restrict (K i.1)
  let : ∀ i : ℕ × Option Coordinate, IsFiniteMeasure (μ i) :=
    fun i => isFiniteMeasure_restrict.mpr (hK i.1).measure_lt_top.ne
  let (i : ℕ × Option Coordinate) : IsSeparable (μ i) := inferInstance
  have hm (i : ℕ × Option Coordinate) (n : ℕ) :
      AEStronglyMeasurable (observation (B (τ n)) (W (τ n)) i.2) (μ i) :=
    (observation_continuous (hB (τ n)) (hW (τ n)) i.2).aestronglyMeasurable
  have hbound (i : ℕ × Option Coordinate) (n : ℕ) :
      ∀ᵐ p ∂μ i, |observation (B (τ n)) (W (τ n)) i.2 p| ≤ D i.1 i.2 := by
    filter_upwards [ae_restrict_mem (hK i.1).measurableSet] with p hp
    exact hD i.1 i.2 (τ n) p hp
  obtain ⟨u, σ, hσ, hu, _, hw⟩ := exists_common_bounded_subsequence μ
    (fun i n => observation (B (τ n)) (W (τ n)) i.2) (fun i => D i.1 i.2) hm hbound
  have hub (k : ℕ) (i : Option Coordinate) :
      ∀ᵐ p ∂volume.restrict (K k), |u (k, i) p| ≤ C k i := by
    let : IsFiniteMeasure (volume.restrict (K k)) :=
      isFiniteMeasure_restrict.mpr (hK k).measure_lt_top.ne
    apply ae_abs_le_of_eventual_weak_L2 (C k i)
      (fun n => MemLp.of_bound (hm (k, i) (σ n)) (D k i)
        (by simpa only [Real.norm_eq_abs] using hbound (k, i) (σ n))) (hu (k, i)) ?_ (hw (k, i))
    filter_upwards [(hτ.comp hσ).tendsto_atTop.eventually (hb k i)] with n hn
    filter_upwards [ae_restrict_mem (hK k).measurableSet] with p hp
    exact hn p hp
  have hcompat (i : Option Coordinate) (k l : ℕ) :
      u (k, i) =ᵐ[volume.restrict (K k ∩ K l)] u (l, i) := by
    let : IsFiniteMeasure (volume.restrict (K k)) :=
      isFiniteMeasure_restrict.mpr (hK k).measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (K l)) :=
      isFiniteMeasure_restrict.mpr (hK l).measure_lt_top.ne
    exact ae_eq_on_overlap (hK k).measurableSet (hK l).measurableSet
      (hu (k, i)) (hu (l, i)) (hw (k, i)) (hw (l, i))
  choose v hvm hve using fun i => exists_measurable_gluing K
    (fun k => (hK k).measurableSet) (fun k => u (k, i)) (fun k => (hu (k, i)).aestronglyMeasurable) (hcompat i)
  refine ⟨v, σ, hσ, hvm, ?_, ?_, ?_⟩
  · exact fun k i => (memLp_congr_ae (hve i k)).mpr (hu (k, i))
  · intro k i
    filter_upwards [hve i k, hub k i] with p hp hp'
    rwa [hp]
  · intro k i w hwm
    have he : (∫ p in K k, v i p * w p) = ∫ p in K k, u (k, i) p * w p := by
      apply integral_congr_ae
      filter_upwards [hve i k] with p hp
      rw [hp]
    rw [he]
    exact hw (k, i) w hwm

theorem scalar_limit_on_refinement {T : ℝ} {Q : ℕ → Profile}
    {q : C(AncientDomain T, ℝ)} {τ σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hq : ∀ K, IsCompact K →
      TendstoUniformlyOn (fun n p => rawLift (Q (τ n)) p.1) q atTop K) :
    ∀ K, IsCompact K →
      TendstoUniformlyOn (fun n p => rawLift (Q (τ (σ n))) p.1) q atTop K := by
  intro K hK
  exact (hq K hK).seq_tendstoUniformlyOn σ hσ.tendsto_atTop

/-- The extracted raw velocity/trace fields have joint products with
the SAME scalar, including bounded measurable weights. The construction
does not assert a spatial weak derivative of the limiting velocity. -/
theorem exists_scalar_drift_products {B W Q : ℕ → Profile}
    (hB : ∀ n, Continuous (B n)) (hW : ∀ n, Continuous (W n))
    (hQ : ∀ n, ContDiff ℝ ∞ (Q n)) {T : ℝ} {q : C(AncientDomain T, ℝ)}
    (K : ℕ → Set (ℝ × LiftSpace)) (hK : ∀ k, IsCompact (K k))
    (hKT : ∀ k p, p ∈ K k → p.1 ≤ T)
    (C : ℕ → Option Coordinate → ℝ≥0) (M : ℕ → ℝ≥0)
    (hb : ∀ k i, ∀ᶠ n in atTop, ∀ p ∈ K k, |observation (B n) (W n) i p| ≤ C k i)
    (hq : ∀ k, ∀ᶠ n in atTop, ∀ p ∈ K k, |rawLift (Q n) p| ≤ M k)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hlim : ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n p => rawLift (Q (τ n)) p.1) q atTop S) :
    ∃ v : Option Coordinate → (ℝ × LiftSpace) → ℝ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ i, Measurable (v i)) ∧
      (∀ k i, MemLp (v i) 2 (volume.restrict (K k))) ∧
      (∀ k i, ∀ᵐ p ∂volume.restrict (K k), |v i p| ≤ C k i) ∧
      (∀ k i w, MemLp w 2 (volume.restrict (K k)) →
        Tendsto (fun n => ∫ p in K k, observation (B (τ (σ n))) (W (τ (σ n))) i p * w p)
          atTop (𝓝 (∫ p in K k, v i p * w p))) ∧
      (∀ S, IsCompact S →
        TendstoUniformlyOn (fun n p => rawLift (Q (τ (σ n))) p.1) q atTop S) ∧
      ∀ k i (φ : (ℝ × LiftSpace) → ℝ) (L : ℝ≥0),
        AEStronglyMeasurable φ (volume.restrict (K k)) →
        (∀ᵐ p ∂volume.restrict (K k), |φ p| ≤ L) →
        Tendsto (fun n => ∫ p in K k, rawLift (Q (τ (σ n))) p *
          observation (B (τ (σ n))) (W (τ (σ n))) i p * φ p) atTop
          (𝓝 (∫ p in K k, zeroExtension q p * v i p * φ p)) := by
  obtain ⟨v, σ, hσ, hvm, hv, hvb, hw⟩ := exists_subsequence_eventual hB hW K hK C hb τ hτ
  have hlim' := scalar_limit_on_refinement hσ hlim
  choose D hD using fun k i => exists_uniform_bound_of_eventual (hK k)
    (fun n => (observation_continuous (hB n) (hW n) i).continuousOn) (C k i) (hb k i)
  refine ⟨v, σ, hσ, hvm, hv, hvb, hw, hlim', ?_⟩
  intro k i φ L hφ hφb
  have hab (n : ℕ) : ∀ᵐ p ∂volume.restrict (K k),
      |observation (B n) (W n) i p| ≤ (C k i + D k i : ℝ≥0) := by
    filter_upwards [ae_restrict_mem (hK k).measurableSet] with p hp
    refine (hD k i n p hp).trans ?_
    rw [NNReal.coe_add]
    exact le_add_of_nonneg_left (C k i).coe_nonneg
  have hvb' : ∀ᵐ p ∂volume.restrict (K k), |v i p| ≤ (C k i + D k i : ℝ≥0) := by
    filter_upwards [hvb k i] with p hp
    refine hp.trans ?_
    rw [NNReal.coe_add]
    exact le_add_of_nonneg_right (D k i).coe_nonneg
  exact CIVRawScalarProductLimit.tendsto_weighted_observation_product_L2
    (a := fun n => observation (B n) (W n) i) (b := v i) (φ := φ)
    hQ (hτ.comp hσ) hlim'
    (hK k) (hKT k) (M k) (C k i + D k i) L (hq k)
    (fun n => (observation_continuous (hB n) (hW n) i).aestronglyMeasurable)
    hab (hvm i).aestronglyMeasurable hvb' hφ hφb
    (fun w hwm => by simpa only [Function.comp_apply, mul_comm] using hw k i w hwm)

end Mettapedia.FluidDynamics.NavierStokes.CIVRawDriftCompactness
