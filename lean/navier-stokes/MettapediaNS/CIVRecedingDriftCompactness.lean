import MettapediaNS.CIVActualRecedingCompactness
import MettapediaNS.CIVWeakFieldLimit

/-!
# Compatible receding drift and derivative observations

Two actual translated velocity components and their four first spatial
derivatives are extracted on one refinement of a supplied subsequence.
All six observations retain the original eventual bounds. Their local
limits agree on overlaps before they are glued. Actual integration by
parts identifies the derivative rows; no independent matrix is supplied.
The measure is ordinary time times meridional area.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingDriftCompactness

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVRecedingGeometry
open CIVRecedingActual CIVRecedingPrices CIVWeakFieldLimit
open CIVActualScalarLipschitz
open scoped Topology ContDiff NNReal

abbrev Observation := Fin 2 × Option (Fin 2)

def physicalComponent (i : Fin 2) : Fin 3 := if i = 0 then 0 else 2

/-- Value and spatial derivative observations of the same component. -/
def observation (g : VelocityField) (ℓ δ a c : ℝ) (i : Observation) : Profile :=
  match i.2 with
  | none => translatedComponent g ℓ δ a c (physicalComponent i.1)
  | some j => directional (spaceDirection j)
      (translatedComponent g ℓ δ a c (physicalComponent i.1))

theorem observation_smooth {g : VelocityField} (hg : ContDiff ℝ ∞ g)
    (ℓ δ a c : ℝ) (i : Observation) : ContDiff ℝ ∞ (observation g ℓ δ a c i) := by
  cases hj : i.2 with
  | none => simpa [observation, hj] using
      translatedComponent_smooth hg ℓ δ a c (physicalComponent i.1)
  | some j => simpa [observation, hj] using (directional_smooth
      (translatedComponent_smooth hg ℓ δ a c (physicalComponent i.1)) (spaceDirection j))

theorem observation_abs_le_of_source
    {u g : VelocityField} {ℓ a c r C h b ε t : ℝ} {x : Plane} (hℓ : 0 < ℓ)
    (D : SampleData u g ℓ (ℓ ^ (2 * h)) a c r C h b ε t x) (i : Observation) :
    |observation g ℓ (ℓ ^ (2 * h)) a c i (t, x)| ≤ jetConstant C b := by
  have hj := component_jet_of_source hℓ D (physicalComponent i.1)
  cases he : i.2 with
  | none => simpa [observation, he] using hj.1
  | some j => simpa [observation, he] using hj.2.1 j

def cylinder (T : ℝ) (k : ℕ) : Set ProfilePoint :=
  Icc (T - ((k : ℝ) + 1)) T ×ˢ window ((k : ℝ) + 1)

theorem cylinder_compact (T : ℝ) (k : ℕ) : IsCompact (cylinder T k) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem cylinder_time_le (T : ℝ) (k : ℕ) {p : ProfilePoint}
    (hp : p ∈ cylinder T k) : p.1 ≤ T := hp.1.2

/-- Every compact support below the chosen terminal time lies in one
observation cylinder. There is no removed spatial axis. -/
theorem compact_subset_cylinder {T : ℝ} {S : Set ProfilePoint}
    (hS : IsCompact S) (hST : ∀ p ∈ S, p.1 ≤ T) :
    ∃ k, S ⊆ cylinder T k := by
  obtain ⟨A, hA⟩ := hS.exists_bound_of_continuousOn
    (continuous_id : Continuous (fun p : ProfilePoint => p)).continuousOn
  obtain ⟨k, hk⟩ := exists_nat_gt (max (T + A) A)
  have hkt : T + A < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hkA : A < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  refine ⟨k, ?_⟩
  intro p hp
  have ht0 : |p.1| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le p
  have ht : |p.1| ≤ A := ht0.trans (hA p hp)
  have hx : ‖p.2‖ ≤ A := (norm_snd_le p).trans (hA p hp)
  have hx10 : |p.2.1| ≤ ‖p.2‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le p.2
  have hx20 : |p.2.2| ≤ ‖p.2‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le p.2
  have hx1 := hx10.trans hx
  have hx2 := hx20.trans hx
  refine ⟨⟨?_, hST p hp⟩, ?_, ?_⟩
  · change T - ((k : ℝ) + 1) ≤ p.1
    linarith [(abs_le.mp ht).1]
  · exact abs_le.mp (hx1.trans (by linarith))
  · exact abs_le.mp (hx2.trans (by linarith))

/-- The arbitrary finite prefix requires only continuity. Original-field
jets price every retained observation on every fixed ancient cylinder. -/
theorem exists_drift_refinement_of_actual_source
    {u : VelocityField} {G : ℕ → VelocityField} {ℓ a c : ℕ → ℝ} {r C h ε T : ℝ}
    (hG : ∀ n, ContDiff ℝ ∞ (G n)) (hℓ : ∀ n, 0 < ℓ n)
    (hC : 0 ≤ C) (hT : T < 0)
    (hsource : ∀ A L b : ℝ, 0 < b → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (-A) (-b), ∀ x ∈ window L,
        SampleData u (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) r C h b ε t x)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    ∃ v : Observation → Profile, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ i, Measurable (v i)) ∧
      (∀ k i, MemLp (v i) 2 (volume.restrict (cylinder T k))) ∧
      (∀ k i, ∀ᵐ p ∂volume.restrict (cylinder T k), |v i p| ≤ jetConstant C (-T)) ∧
      ∀ k i w, MemLp w 2 (volume.restrict (cylinder T k)) →
        Tendsto (fun n => ∫ p in cylinder T k,
          observation (G (τ (σ n))) (ℓ (τ (σ n))) ((ℓ (τ (σ n))) ^ (2 * h))
            (a (τ (σ n))) (c (τ (σ n))) i p * w p) atTop
          (𝓝 (∫ p in cylinder T k, v i p * w p)) := by
  have hb : 0 < -T := neg_pos.mpr hT
  let K : ℝ≥0 := ⟨jetConstant C (-T), jetConstant_nonneg hC hb⟩
  let (k : ℕ) : IsSeparable (volume.restrict (cylinder T k)) := inferInstance
  apply exists_common_eventual_subsequence (μ := volume) (cylinder T) (cylinder_compact T)
    (fun i n => observation (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) i)
    (fun i n => (observation_smooth (hG n) _ _ _ _ i).continuous) (fun _ _ => K) ?_ τ hτ
  intro k i
  filter_upwards [hsource (((k : ℝ) + 1) - T) ((k : ℝ) + 1) (-T) hb] with n hn p hp
  apply observation_abs_le_of_source (hℓ n)
  apply hn p.1 ?_ p.2 hp.2
  simpa only [neg_sub, neg_neg] using hp.1

/-- Each actual smooth observation is an L2 function on any fixed
compact region, including its discarded early representatives. -/
theorem observation_memLp_on_compact {g : VelocityField} (hg : ContDiff ℝ ∞ g)
    (ℓ δ a c : ℝ) (i : Observation) {K : Set ProfilePoint} (hK : IsCompact K) :
    MemLp (observation g ℓ δ a c i) 2 (volume.restrict K) := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hc := (observation_smooth hg ℓ δ a c i).continuous
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  apply MemLp.of_bound hc.aestronglyMeasurable (D.toNNReal : ℝ)
  filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
  exact (hD p hp).trans (Real.le_coe_toNNReal D)

/-- Actual prelimit derivatives identify each limiting row on the same
compact observation region and the same subsequence. -/
theorem derivative_identity_of_joint_limits
    {G : ℕ → VelocityField} {ℓ δ a c : ℕ → ℝ}
    (hG : ∀ n, ContDiff ℝ ∞ (G n)) {σ : ℕ → ℕ} {v : Observation → Profile}
    {K : Set ProfilePoint}
    (hweak : ∀ i w, MemLp w 2 (volume.restrict K) →
      Tendsto (fun n => ∫ p in K,
        observation (G (σ n)) (ℓ (σ n)) (δ (σ n)) (a (σ n)) (c (σ n)) i p * w p)
        atTop (𝓝 (∫ p in K, v i p * w p)))
    (i j : Fin 2) {φ : Profile} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ K) :
    (∫ p in K, v (i, none) p * directional (spaceDirection j) φ p) =
      -(∫ p in K, v (i, some j) p * φ p) := by
  let : (volume : Measure Plane).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  let : (volume : Measure ProfilePoint).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure Plane))
    infer_instance
  exact directional_identity_of_weak_limits
    (fun n => translatedComponent_smooth (hG (σ n)) _ _ _ _ (physicalComponent i))
    (spaceDirection j) (hweak (i, none)) (hweak (i, some j)) hφ hc hs

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingDriftCompactness
