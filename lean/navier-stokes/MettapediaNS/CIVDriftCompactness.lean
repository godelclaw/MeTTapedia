import MettapediaNS.CIVWeakFieldLimit
import MettapediaNS.CIVScalarProductLimit
import MettapediaNS.CIVDriftBounds
import MettapediaNS.CIVWeakSliceFields

/-!
# Simultaneous compactness of the actual lifted drift and its derivatives

The five lifted drift components and their 25 spatial derivatives are
extracted together on a countable family of compact space-time regions.
Every extraction refines the prescribed scalar subsequence. The limit
retains the original essential bounds and the spatial derivative identities.

The scalar-product consumer glues the compatible local representatives
into globally measurable fields. Their space-time derivative identities supply common-time scalar
coordinate tests on finite cylinders. Reconstructing the complete vector
weak derivative and assembling the limiting PDE remain separate steps.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVDriftCompactness

open Set Function Filter MeasureTheory
open CIVPotentialLift CIVPartialDiffusion CIVWeakFieldLimit CIVScalarCompactness
open _root_.NavierStokes.AxisymmetricFields (Profile partialS partialZ)
open scoped Topology NNReal ContDiff

/-- Four radial coordinates and one axial coordinate. -/
abbrev Coordinate := Fin 4 ⊕ Unit

/-- The linear observations of the actual lifted velocity. -/
def coordinate : Coordinate → LiftSpace →L[ℝ] ℝ
  | .inl i => (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ ℝ)
  | .inr _ => ContinuousLinearMap.snd ℝ _ ℝ

/-- Spatial directions carry zero time component in space-time. -/
def direction : Coordinate → ℝ × LiftSpace
  | .inl i => (0, radialDirection i)
  | .inr _ => (0, axialDirection)

/-- A drift component, or one of its genuine spatial derivatives. -/
def observation (B U : Profile) (i : Coordinate × Option Coordinate) :
    (ℝ × LiftSpace) → ℝ :=
  match i.2 with
  | none => fun p => coordinate i.1 (drift B U p.1 p.2)
  | some j => directional (direction j) (fun p => coordinate i.1 (drift B U p.1 p.2))

/-- The observations are jointly smooth because they come from the same
smooth physical profile pair. -/
theorem observation_smooth {B U : Profile} (hB : ContDiff ℝ ∞ B)
    (hU : ContDiff ℝ ∞ U) (i : Coordinate × Option Coordinate) :
    ContDiff ℝ ∞ (observation B U i) := by
  have h := (coordinate i.1).contDiff.comp (drift_smooth hB hU)
  cases hi : i.2 with
  | none => simpa [observation, hi, Function.comp_def, Function.uncurry] using h
  | some j =>
    simpa [observation, hi, Function.comp_def, Function.uncurry] using
      directional_smooth h (direction j)

private theorem coordinate_bound (i : Coordinate) (y : LiftSpace) :
    |coordinate i y| ≤ ‖y‖ := by
  cases i with
  | inl j =>
    simpa [coordinate, Real.norm_eq_abs] using
      (PiLp.norm_apply_le y.1 j).trans (norm_fst_le y)
  | inr j => simpa [coordinate, Real.norm_eq_abs] using norm_snd_le y

private theorem spatial_direction_norm (j : Coordinate) : ‖(direction j).2‖ = 1 := by
  cases j <;> simp [direction, radialDirection, axialDirection]

private theorem observation_spatial_derivative_eq {B U : Profile}
    (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U)
    (t : ℝ) (y : LiftSpace) (i j : Coordinate) :
    observation B U (i, some j) (t, y) =
      directional (direction j).2 (fun x => coordinate i (drift B U t x)) y := by
  let f : (ℝ × LiftSpace) → ℝ := fun p => coordinate i (drift B U p.1 p.2)
  have hf : ContDiff ℝ ∞ f :=
    (coordinate i).contDiff.comp (drift_smooth hB hU)
  have hs := ((hf.differentiable (by simp) (t, y)).hasFDerivAt).comp y
    (hasFDerivAt_prodMk_right t y)
  have hj : direction j = (0, (direction j).2) := by cases j <;> rfl
  change fderiv ℝ f (t, y) (direction j) =
    fderiv ℝ (fun x => f (t, x)) y (direction j).2
  rw [hj]
  exact (congrArg (fun A => A (direction j).2) hs.fderiv).symm

/-- A space-time derivative in a zero-time direction is the component of
the actual spatial drift derivative. This connects the compactness
observations with the cylindrical derivative estimates. -/
theorem observation_derivative_eq {B U : Profile} (hB : ContDiff ℝ ∞ B)
    (hU : ContDiff ℝ ∞ U) (t : ℝ) (y : LiftSpace) (i j : Coordinate) :
    observation B U (i, some j) (t, y) =
      coordinate i (fderiv ℝ (drift B U t) y (direction j).2) := by
  let f : (ℝ × LiftSpace) → ℝ := fun p => coordinate i (drift B U p.1 p.2)
  have hf : ContDiff ℝ ∞ f :=
    (coordinate i).contDiff.comp (drift_smooth hB hU)
  have hs := ((hf.differentiable (by simp) (t, y)).hasFDerivAt).comp y
    (hasFDerivAt_prodMk_right t y)
  have hd : ContDiff ℝ ∞ (drift B U t) :=
    (drift_smooth hB hU).comp (contDiff_const.prodMk contDiff_id)
  have hc := ((coordinate i).hasFDerivAt (x := drift B U t y)).comp y
    ((hd.differentiable (by simp) y).hasFDerivAt)
  have h1 : fderiv ℝ f (t, y) (0, (direction j).2) =
      fderiv ℝ (fun x => f (t, x)) y (direction j).2 :=
    (congrArg (fun A => A (direction j).2) hs.fderiv).symm
  have h2 : fderiv ℝ (fun x => coordinate i (drift B U t x)) y (direction j).2 =
      coordinate i (fderiv ℝ (drift B U t) y (direction j).2) :=
    congrArg (fun A => A (direction j).2) hc.fderiv
  have hj : direction j = (0, (direction j).2) := by cases j <;> rfl
  change fderiv ℝ f (t, y) (direction j) = _
  rw [hj]
  exact h1.trans h2

/-- The five diagonal observations are precisely the divergence in the
actual lifted equation. This uses the same profile pair as the drift;
no independent divergence field or singular quotient limit is supplied. -/
theorem sum_diagonal_observation {B U : Profile}
    (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U) (t : ℝ) (y : LiftSpace) :
    (∑ i : Coordinate, observation B U (i, some i) (t, y)) =
      CIVLiftedWeakEquation.liftedDivergence B U t y := by
  simpa [Fintype.sum_sum_type, observation_spatial_derivative_eq hB hU,
    coordinate, direction, CIVLiftedWeakEquation.liftedDivergence] using
    drift_divergence hB hU t y

private theorem observation_bound_of_drift_bounds {B U : Profile}
    (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U) (t : ℝ) (y : LiftSpace)
    {M L : ℝ} (hM : ‖drift B U t y‖ ≤ M)
    (hL : ‖fderiv ℝ (drift B U t) y‖ ≤ L) (i : Coordinate × Option Coordinate) :
    |observation B U i (t, y)| ≤ match i.2 with | none => M | some _ => L := by
  rcases i with ⟨i, _ | j⟩
  · exact (coordinate_bound i (drift B U t y)).trans hM
  · rw [observation_derivative_eq hB hU]
    calc
      _ ≤ ‖fderiv ℝ (drift B U t) y (direction j).2‖ := coordinate_bound i _
      _ ≤ ‖fderiv ℝ (drift B U t) y‖ * ‖(direction j).2‖ :=
        (fderiv ℝ (drift B U t) y).le_opNorm _
      _ ≤ L := by simpa only [spatial_direction_norm, mul_one] using hL

/-- The component hypotheses used by extraction follow from bounds on the
same cylindrical velocity and its first derivatives. All 30 observations
are controlled uniformly, including at the axis. -/
theorem observation_bound_of_profile_bounds {B U : Profile}
    (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U) (t : ℝ) (y : LiftSpace)
    {M L : ℝ} (hL : 0 ≤ L)
    (hV : ‖y.1‖ * |lift B t y| ≤ M) (hW : |lift U t y| ≤ M)
    (hb : |lift B t y| ≤ L)
    (hbr : |lift B t y + ‖y.1‖ ^ 2 * lift (partialS B) t y| ≤ L)
    (hbz : ‖y.1‖ * |lift (partialZ B) t y| ≤ L)
    (hur : ‖y.1‖ * |lift (partialS U) t y| ≤ L)
    (huz : |lift (partialZ U) t y| ≤ L)
    (i : Coordinate × Option Coordinate) :
    |observation B U i (t, y)| ≤ match i.2 with | none => M | some _ => 4 * L :=
  observation_bound_of_drift_bounds hB hU t y
    (CIVDriftBounds.norm_drift_le hV hW)
    (CIVDriftBounds.norm_fderiv_drift_le hB hU t y hL hb hbr hbz hur huz) i

/-- A common refinement of any scalar subsequence extracts all five drift
components and all their spatial derivatives on all prescribed compact
regions. The derivative relation is concluded from the actual smooth
prelimit fields; it is not a hypothesis about the limit. -/
theorem exists_lifted_drift_subsequence {B U : ℕ → Profile}
    (hB : ∀ n, ContDiff ℝ ∞ (B n)) (hU : ∀ n, ContDiff ℝ ∞ (U n))
    (K : ℕ → Set (ℝ × LiftSpace)) (hK : ∀ k, IsCompact (K k))
    (C : ℕ → Coordinate × Option Coordinate → ℝ≥0)
    (hb : ∀ k i n p, p ∈ K k → |observation (B n) (U n) i p| ≤ C k i)
    (τ : ℕ → ℕ) :
    ∃ v : ℕ → Coordinate × Option Coordinate → (ℝ × LiftSpace) → ℝ,
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ k i, MemLp (v k i) 2 (volume.restrict (K k))) ∧
      (∀ k i, ∀ᵐ p ∂volume.restrict (K k), |v k i p| ≤ C k i) ∧
      (∀ k i w, MemLp w 2 (volume.restrict (K k)) →
        Tendsto (fun n => ∫ p in K k, observation (B (τ (σ n))) (U (τ (σ n))) i p * w p)
          atTop (𝓝 (∫ p in K k, v k i p * w p))) ∧
      (∀ k i j (φ : (ℝ × LiftSpace) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ K k →
        (∫ p in K k, v k (i, none) p * directional (direction j) φ p) =
          -(∫ p in K k, v k (i, some j) p * φ p)) := by
  let μ (i : ℕ × (Coordinate × Option Coordinate)) : Measure (ℝ × LiftSpace) :=
    volume.restrict (K i.1)
  let : ∀ i : ℕ × (Coordinate × Option Coordinate), IsFiniteMeasure (μ i) :=
    fun i => isFiniteMeasure_restrict.mpr (hK i.1).measure_lt_top.ne
  let (i : ℕ × (Coordinate × Option Coordinate)) : IsSeparable (μ i) := inferInstance
  have hm (i : ℕ × (Coordinate × Option Coordinate)) (n : ℕ) :
      AEStronglyMeasurable (observation (B (τ n)) (U (τ n)) i.2) (μ i) :=
    (observation_smooth (hB (τ n)) (hU (τ n)) i.2).continuous.aestronglyMeasurable
  have hbound (i : ℕ × (Coordinate × Option Coordinate)) (n : ℕ) :
      ∀ᵐ p ∂μ i, |observation (B (τ n)) (U (τ n)) i.2 p| ≤ C i.1 i.2 := by
    filter_upwards [ae_restrict_mem (hK i.1).measurableSet] with p hp
    exact hb i.1 i.2 (τ n) p hp
  obtain ⟨v, σ, hσ, hv, hboundv, hlim⟩ :=
    exists_common_bounded_subsequence μ
      (fun i n => observation (B (τ n)) (U (τ n)) i.2)
      (fun i => C i.1 i.2) hm hbound
  refine ⟨fun k i => v (k, i), σ, hσ, ?_, ?_, ?_, ?_⟩
  · exact fun k i => hv (k, i)
  · exact fun k i => hboundv (k, i)
  · exact fun k i => hlim (k, i)
  · intro k i j φ hφ hc hs
    let : (volume : Measure LiftSpace).IsAddHaarMeasure := by
      change Measure.IsAddHaarMeasure
        ((volume : Measure (EuclideanSpace ℝ (Fin 4))).prod (volume : Measure ℝ))
      infer_instance
    let : (volume : Measure (ℝ × LiftSpace)).IsAddHaarMeasure := by
      change Measure.IsAddHaarMeasure
        ((volume : Measure ℝ).prod (volume : Measure LiftSpace))
      infer_instance
    exact directional_identity_of_weak_limits (K := K k)
      (fun n => observation_smooth (hB (τ (σ n))) (hU (τ (σ n))) (i, none))
      (direction j) (hlim (k, (i, none))) (hlim (k, (i, some j))) hφ hc hs

/-- The original compact-region bounds need hold only eventually in the
rescaling index. Smooth earlier extensions supply a finite extraction
bound, while the limit retains the original eventual constants. -/
theorem exists_lifted_drift_subsequence_eventual {B U : ℕ → Profile}
    (hB : ∀ n, ContDiff ℝ ∞ (B n)) (hU : ∀ n, ContDiff ℝ ∞ (U n))
    (K : ℕ → Set (ℝ × LiftSpace)) (hK : ∀ k, IsCompact (K k))
    (C : ℕ → Coordinate × Option Coordinate → ℝ≥0)
    (hb : ∀ k i, ∀ᶠ n in atTop, ∀ p ∈ K k,
      |observation (B n) (U n) i p| ≤ C k i)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    ∃ v : ℕ → Coordinate × Option Coordinate → (ℝ × LiftSpace) → ℝ,
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ k i, MemLp (v k i) 2 (volume.restrict (K k))) ∧
      (∀ k i, ∀ᵐ p ∂volume.restrict (K k), |v k i p| ≤ C k i) ∧
      (∀ k i w, MemLp w 2 (volume.restrict (K k)) →
        Tendsto (fun n => ∫ p in K k, observation (B (τ (σ n))) (U (τ (σ n))) i p * w p)
          atTop (𝓝 (∫ p in K k, v k i p * w p))) ∧
      (∀ k i j (φ : (ℝ × LiftSpace) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ K k →
        (∫ p in K k, v k (i, none) p * directional (direction j) φ p) =
          -(∫ p in K k, v k (i, some j) p * φ p)) := by
  choose D hD using fun k i => exists_uniform_bound_of_eventual (hK k)
    (fun n => (observation_smooth (hB n) (hU n) i).continuous.continuousOn) (C k i) (hb k i)
  obtain ⟨v, σ, hσ, hv, _, hw, hd⟩ :=
    exists_lifted_drift_subsequence hB hU K hK D hD τ
  refine ⟨v, σ, hσ, hv, ?_, hw, hd⟩
  intro k i
  let : IsFiniteMeasure (volume.restrict (K k)) :=
    isFiniteMeasure_restrict.mpr (hK k).measure_lt_top.ne
  have hm (n : ℕ) : MemLp (observation (B (τ (σ n))) (U (τ (σ n))) i)
      2 (volume.restrict (K k)) := by
    apply MemLp.of_bound
      (observation_smooth (hB (τ (σ n))) (hU (τ (σ n))) i).continuous.aestronglyMeasurable
      (D k i : ℝ)
    filter_upwards [ae_restrict_mem (hK k).measurableSet] with p hp
    simpa only [Real.norm_eq_abs] using hD k i (τ (σ n)) p hp
  apply ae_abs_le_of_eventual_weak_L2 (C k i) hm (hv k i) ?_ (hw k i)
  filter_upwards [(hτ.comp hσ).tendsto_atTop.eventually (hb k i)] with n hn
  filter_upwards [ae_restrict_mem (hK k).measurableSet] with p hp
  exact hn p hp

/-- Refining the scalar sequence preserves its compact-uniform limit.
Thus the drift extraction does not change the already identified scalar. -/
theorem scalar_limit_on_refinement {T : ℝ} {Q : ℕ → Profile}
    {q : C(AncientDomain T, ℝ)} {τ σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hq : ∀ K, IsCompact K →
      TendstoUniformlyOn (fun n p => lift (Q (τ n)) p.1.1 p.1.2) q atTop K) :
    ∀ K, IsCompact K →
      TendstoUniformlyOn (fun n p => lift (Q (τ (σ n))) p.1.1 p.1.2) q atTop K := by
  intro K hK
  exact (hq K hK).seq_tendstoUniformlyOn σ hσ.tendsto_atTop

/-- The common drift extraction and the already identified scalar limit
give convergence of the actual scalar--drift and scalar--derivative
products, including bounded test weights, on all prescribed compact
regions. The input bounds need hold only eventually. Both limits retain
those original bounds; larger bounds for the early extensions enter only
the product argument. The local drift observations are glued into global
measurable fields. No weak drift limit is assumed by this consumer. -/
theorem exists_scalar_drift_products {B U Q : ℕ → Profile}
    (hB : ∀ n, ContDiff ℝ ∞ (B n)) (hU : ∀ n, ContDiff ℝ ∞ (U n))
    (hQ : ∀ n, ContDiff ℝ ∞ (Q n)) {T : ℝ} {q : C(AncientDomain T, ℝ)}
    (K : ℕ → Set (ℝ × LiftSpace)) (hK : ∀ k, IsCompact (K k))
    (hKT : ∀ k p, p ∈ K k → p.1 ≤ T)
    (C : ℕ → Coordinate × Option Coordinate → ℝ≥0) (M : ℕ → ℝ≥0)
    (hb : ∀ k i, ∀ᶠ n in atTop, ∀ p ∈ K k,
      |observation (B n) (U n) i p| ≤ C k i)
    (hq : ∀ k, ∀ᶠ n in atTop, ∀ p ∈ K k, |lift (Q n) p.1 p.2| ≤ M k)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hlim : ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n p => lift (Q (τ n)) p.1.1 p.1.2) q atTop S) :
    ∃ v : Coordinate × Option Coordinate → (ℝ × LiftSpace) → ℝ,
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ i, Measurable (v i)) ∧
      (∀ k i, MemLp (v i) 2 (volume.restrict (K k))) ∧
      (∀ k i, ∀ᵐ p ∂volume.restrict (K k), |v i p| ≤ C k i) ∧
      (∀ k i w, MemLp w 2 (volume.restrict (K k)) →
        Tendsto (fun n => ∫ p in K k, observation (B (τ (σ n))) (U (τ (σ n))) i p * w p)
          atTop (𝓝 (∫ p in K k, v i p * w p))) ∧
      (∀ k i j (φ : (ℝ × LiftSpace) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ K k →
        (∫ p in K k, v (i, none) p * directional (direction j) φ p) =
          -(∫ p in K k, v (i, some j) p * φ p)) ∧
      (∀ k, ∀ᵐ p ∂volume.restrict (K k),
        |CIVScalarAxisLimit.zeroExtension q p| ≤ M k) ∧
      (∀ k i (φ : (ℝ × LiftSpace) → ℝ) (L : ℝ≥0),
        AEStronglyMeasurable φ (volume.restrict (K k)) →
        (∀ᵐ p ∂volume.restrict (K k), |φ p| ≤ L) →
        Tendsto (fun n => ∫ p in K k, lift (Q (τ (σ n))) p.1 p.2 *
          observation (B (τ (σ n))) (U (τ (σ n))) i p * φ p) atTop
          (𝓝 (∫ p in K k, CIVScalarAxisLimit.zeroExtension q p * v i p * φ p))) := by
  choose D hD using fun k i => exists_uniform_bound_of_eventual (hK k)
    (fun n => (observation_smooth (hB n) (hU n) i).continuous.continuousOn) (C k i) (hb k i)
  choose A hA using fun k => exists_uniform_bound_of_eventual (hK k)
    (fun n => (lift_smooth (hQ n)).continuous.continuousOn) (M k) (hq k)
  obtain ⟨u, σ, hσ, hu, hub, hw, hd⟩ :=
    exists_lifted_drift_subsequence_eventual hB hU K hK C hb τ hτ
  have hcompat (i : Coordinate × Option Coordinate) (k l : ℕ) :
      u k i =ᵐ[volume.restrict (K k ∩ K l)] u l i := by
    let : IsFiniteMeasure (volume.restrict (K k)) :=
      isFiniteMeasure_restrict.mpr (hK k).measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (K l)) :=
      isFiniteMeasure_restrict.mpr (hK l).measure_lt_top.ne
    exact ae_eq_on_overlap (hK k).measurableSet (hK l).measurableSet
      (hu k i) (hu l i) (hw k i) (hw l i)
  choose v hvm hve using fun i => exists_measurable_gluing K
    (fun k => (hK k).measurableSet) (fun k => u k i) (fun k => (hu k i).aestronglyMeasurable) (hcompat i)
  have hv (k : ℕ) (i : Coordinate × Option Coordinate) :
      MemLp (v i) 2 (volume.restrict (K k)) :=
    (memLp_congr_ae (hve i k)).mpr (hu k i)
  have hvb (k : ℕ) (i : Coordinate × Option Coordinate) :
      ∀ᵐ p ∂volume.restrict (K k), |v i p| ≤ C k i := by
    filter_upwards [hve i k, hub k i] with p hp hb'
    rwa [hp]
  have hw' (k : ℕ) (i : Coordinate × Option Coordinate) (w : (ℝ × LiftSpace) → ℝ)
      (hwm : MemLp w 2 (volume.restrict (K k))) :
      Tendsto (fun n => ∫ p in K k,
        observation (B (τ (σ n))) (U (τ (σ n))) i p * w p) atTop
          (𝓝 (∫ p in K k, v i p * w p)) := by
    have he : (∫ p in K k, v i p * w p) = ∫ p in K k, u k i p * w p := by
      apply integral_congr_ae
      filter_upwards [hve i k] with p hp
      rw [hp]
    rw [he]
    exact hw k i w hwm
  have hd' (k : ℕ) (i j : Coordinate) (φ : (ℝ × LiftSpace) → ℝ)
      (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ K k) :
      (∫ p in K k, v (i, none) p * directional (direction j) φ p) =
        -(∫ p in K k, v (i, some j) p * φ p) := by
    have h1 : (∫ p in K k, v (i, none) p * directional (direction j) φ p) =
        ∫ p in K k, u k (i, none) p * directional (direction j) φ p := by
      apply integral_congr_ae
      filter_upwards [hve (i, none) k] with p hp
      rw [hp]
    have h2 : (∫ p in K k, v (i, some j) p * φ p) =
        ∫ p in K k, u k (i, some j) p * φ p := by
      apply integral_congr_ae
      filter_upwards [hve (i, some j) k] with p hp
      rw [hp]
    rw [h1, h2]
    exact hd k i j φ hφ hc hs
  refine ⟨v, σ, hσ, hvm, hv, hvb, hw', hd', ?_, ?_⟩
  · intro k
    filter_upwards [CIVScalarAxisLimit.ae_tendsto_zeroExtension
      (scalar_limit_on_refinement hσ hlim) (hK k) (hKT k),
      ae_restrict_mem (hK k).measurableSet] with p hp hk
    apply le_of_tendsto hp.abs
    filter_upwards [(hτ.comp hσ).tendsto_atTop.eventually (hq k)] with n hn
    exact hn p hk
  · intro k i φ L hφ hφb
    have ha (n : ℕ) : AEStronglyMeasurable (observation (B n) (U n) i)
        (volume.restrict (K k)) :=
      (observation_smooth (hB n) (hU n) i).continuous.aestronglyMeasurable
    have hab (n : ℕ) : ∀ᵐ p ∂volume.restrict (K k),
        |observation (B n) (U n) i p| ≤ (C k i + D k i : ℝ≥0) := by
      filter_upwards [ae_restrict_mem (hK k).measurableSet] with p hp
      refine (hD k i n p hp).trans ?_
      rw [NNReal.coe_add]
      exact le_add_of_nonneg_left (C k i).coe_nonneg
    have hvb' : ∀ᵐ p ∂volume.restrict (K k),
        |v i p| ≤ (C k i + D k i : ℝ≥0) := by
      filter_upwards [hvb k i] with p hp
      refine hp.trans ?_
      rw [NNReal.coe_add]
      exact le_add_of_nonneg_right (D k i).coe_nonneg
    exact CIVScalarProductLimit.tendsto_weighted_observation_product_L2
      (Q := Q) (σ := fun n => τ (σ n))
      (a := fun n => observation (B n) (U n) i) (b := v i) hQ
      (scalar_limit_on_refinement hσ hlim) (hK k) (hKT k) (A k) (C k i + D k i) L
      (hA k) ha hab (hv k i).aestronglyMeasurable hvb' hφ hφb (fun w hwm => by
        simpa only [mul_comm] using hw' k i w hwm)

/-- The scalar--divergence term in the actual adjoint equation converges
by summing the five joint diagonal products. All integrability needed to
exchange the finite sum and integral follows from the smooth prelimit
fields, L2 limit fields and the bounded test weight. The limit is the
diagonal sum of that same observation family. Identifying its matrix
with the spatial weak derivative on almost every time slice remains a
separate step. -/
theorem tendsto_liftedDivergence_product {B U Q : ℕ → Profile}
    (hB : ∀ n, ContDiff ℝ ∞ (B n)) (hU : ∀ n, ContDiff ℝ ∞ (U n))
    (hQ : ∀ n, ContDiff ℝ ∞ (Q n))
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K)
    {q : (ℝ × LiftSpace) → ℝ} (hq : MemLp q 2 (volume.restrict K))
    {v : Coordinate × Option Coordinate → (ℝ × LiftSpace) → ℝ}
    (hv : ∀ i, MemLp (v (i, some i)) 2 (volume.restrict K))
    {φ : (ℝ × LiftSpace) → ℝ} (L : ℝ≥0)
    (hφ : AEStronglyMeasurable φ (volume.restrict K))
    (hφb : ∀ᵐ p ∂volume.restrict K, |φ p| ≤ L)
    (hprod : ∀ i : Coordinate,
      Tendsto (fun n => ∫ p in K, lift (Q n) p.1 p.2 *
        observation (B n) (U n) (i, some i) p * φ p) atTop
        (𝓝 (∫ p in K, q p * v (i, some i) p * φ p))) :
    Tendsto (fun n => ∫ p in K, lift (Q n) p.1 p.2 *
      CIVLiftedWeakEquation.liftedDivergence (B n) (U n) p.1 p.2 * φ p) atTop
      (𝓝 (∫ p in K, q p * (∑ i : Coordinate, v (i, some i) p) * φ p)) := by
  have hφnorm : ∀ᵐ p ∂volume.restrict K, ‖φ p‖ ≤ (L : ℝ) := by
    simpa only [Real.norm_eq_abs] using hφb
  have hpre (n : ℕ) (i : Coordinate) :
      IntegrableOn (fun p => lift (Q n) p.1 p.2 *
        observation (B n) (U n) (i, some i) p * φ p) K :=
    (((lift_smooth (hQ n)).continuous.mul
      (observation_smooth (hB n) (hU n) (i, some i)).continuous).continuousOn.integrableOn_compact
      hK).mul_bdd hφ hφnorm
  have hpost (i : Coordinate) :
      IntegrableOn (fun p => q p * v (i, some i) p * φ p) K :=
    (hq.integrable_mul (hv i)).mul_bdd hφ hφnorm
  have hs := tendsto_finsetSum Finset.univ (fun i _ => hprod i)
  have hp (n : ℕ) :
      (∫ p in K, lift (Q n) p.1 p.2 *
        CIVLiftedWeakEquation.liftedDivergence (B n) (U n) p.1 p.2 * φ p) =
      ∑ i : Coordinate, ∫ p in K, lift (Q n) p.1 p.2 *
        observation (B n) (U n) (i, some i) p * φ p := by
    simp_rw [← sum_diagonal_observation (hB n) (hU n)]
    simpa only [Finset.mul_sum, Finset.sum_mul] using
      integral_finsetSum Finset.univ (fun i _ => hpre n i)
  have hl :
      (∫ p in K, q p * (∑ i : Coordinate, v (i, some i) p) * φ p) =
      ∑ i : Coordinate, ∫ p in K, q p * v (i, some i) p * φ p := by
    simpa only [Finset.mul_sum, Finset.sum_mul] using
      integral_finsetSum Finset.univ (fun i _ => hpost i)
  simpa only [hp, hl] using hs


/-- The actual drift and derivative fields returned by common extraction
have one good-time set for all their spatial coordinate tests on a finite
cylinder. No slice derivative, L2-slice bound or time-observation equation
is an extra premise: these follow from the returned measurability,
essential bounds and space-time derivative identities. -/
theorem spatial_tests_of_drift_limit {I J : Set ℝ} {K : Set LiftSpace}
    (hI : IsOpen I) (hJ : IsCompact J) (hK : IsCompact K) (hIJ : I ⊆ J)
    (v : Coordinate × Option Coordinate → (ℝ × LiftSpace) → ℝ)
    (hm : ∀ i, Measurable (v i)) (C : Coordinate × Option Coordinate → ℝ≥0)
    (hb : ∀ i, ∀ᵐ p ∂volume.restrict (J ×ˢ K), |v i p| ≤ C i)
    (hw : ∀ i j (Φ : ℝ × LiftSpace → ℝ), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ J ×ˢ K →
        (∫ p in J ×ˢ K, v (i, none) p * directional (direction j) Φ p) =
          -(∫ p in J ×ˢ K, v (i, some j) p * Φ p)) :
    ∀ᵐ t ∂volume.restrict I, ∀ i j (φ : LiftSpace → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
        (∫ x in K, v (i, none) (t, x) * directional (direction j).2 φ x) +
          (∫ x in K, v (i, some j) (t, x) * φ x) = 0 := by
  let : (volume : Measure LiftSpace).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin 4))).prod (volume : Measure ℝ))
    infer_instance
  let : IsFiniteMeasure ((volume : Measure LiftSpace).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  let : IsSeparable ((volume : Measure LiftSpace).restrict K) := inferInstance
  have hprod : (volume.restrict J).prod ((volume : Measure LiftSpace).restrict K) =
      (volume : Measure (ℝ × LiftSpace)).restrict (J ×ˢ K) :=
    Measure.prod_restrict J K
  apply ae_all_iff.2
  intro i
  apply ae_all_iff.2
  intro j
  apply CIVWeakSliceFields.ae_all_directional_tests_of_spacetime
    (μ := (volume : Measure LiftSpace)) hI hJ hK hIJ
    (hm (i, none)) (hm (i, some j)) (C (i, none)) (C (i, some j))
    ?_ (direction j).2 ?_
  · rw [hprod]
    filter_upwards [hb (i, none), hb (i, some j)] with p h1 h2
    exact ⟨h1, h2⟩
  · intro Φ hΦ hc hΦK
    rw [hprod]
    have hj : direction j = (0, (direction j).2) := by cases j <;> rfl
    rw [← hj]
    exact hw i j Φ hΦ hc (hΦK.trans (Set.prod_mono hIJ Subset.rfl))


/-- The same scalar/drift extraction also supplies common-time spatial
tests on compact product cylinders. All weighted scalar products and the
original limiting bounds are retained on the SAME fields and subsequence.
No weak drift or spatial slice is supplied as an independent witness. -/
theorem exists_scalar_drift_products_with_spatial_tests {B U Q : ℕ → Profile}
    (hB : ∀ n, ContDiff ℝ ∞ (B n)) (hU : ∀ n, ContDiff ℝ ∞ (U n))
    (hQ : ∀ n, ContDiff ℝ ∞ (Q n)) {T : ℝ} {q : C(AncientDomain T, ℝ)}
    (J : ℕ → Set ℝ) (Kx : ℕ → Set LiftSpace)
    (hJ : ∀ k, IsCompact (J k)) (hL : ∀ k, IsCompact (Kx k))
    (I : ℕ → Set ℝ) (hI : ∀ k, IsOpen (I k)) (hIJ : ∀ k, I k ⊆ J k)
    (hJT : ∀ k t, t ∈ J k → t ≤ T)
    (C : ℕ → Coordinate × Option Coordinate → ℝ≥0) (M : ℕ → ℝ≥0)
    (hb : ∀ k i, ∀ᶠ n in atTop, ∀ p ∈ (J k ×ˢ Kx k),
      |observation (B n) (U n) i p| ≤ C k i)
    (hq : ∀ k, ∀ᶠ n in atTop, ∀ p ∈ (J k ×ˢ Kx k), |lift (Q n) p.1 p.2| ≤ M k)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hlim : ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n p => lift (Q (τ n)) p.1.1 p.1.2) q atTop S) :
    ∃ v : Coordinate × Option Coordinate → (ℝ × LiftSpace) → ℝ,
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ i, Measurable (v i)) ∧
      (∀ k i, MemLp (v i) 2 (volume.restrict ((J k ×ˢ Kx k)))) ∧
      (∀ k i, ∀ᵐ p ∂volume.restrict ((J k ×ˢ Kx k)), |v i p| ≤ C k i) ∧
      (∀ k i w, MemLp w 2 (volume.restrict ((J k ×ˢ Kx k))) →
        Tendsto (fun n => ∫ p in (J k ×ˢ Kx k), observation (B (τ (σ n))) (U (τ (σ n))) i p * w p)
          atTop (𝓝 (∫ p in (J k ×ˢ Kx k), v i p * w p))) ∧
      (∀ k i j (φ : (ℝ × LiftSpace) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (J k ×ˢ Kx k) →
        (∫ p in (J k ×ˢ Kx k), v (i, none) p * directional (direction j) φ p) =
          -(∫ p in (J k ×ˢ Kx k), v (i, some j) p * φ p)) ∧
      (∀ k, ∀ᵐ p ∂volume.restrict ((J k ×ˢ Kx k)),
        |CIVScalarAxisLimit.zeroExtension q p| ≤ M k) ∧
      (∀ k i (φ : (ℝ × LiftSpace) → ℝ) (L : ℝ≥0),
        AEStronglyMeasurable φ (volume.restrict ((J k ×ˢ Kx k))) →
        (∀ᵐ p ∂volume.restrict ((J k ×ˢ Kx k)), |φ p| ≤ L) →
        Tendsto (fun n => ∫ p in (J k ×ˢ Kx k), lift (Q (τ (σ n))) p.1 p.2 *
          observation (B (τ (σ n))) (U (τ (σ n))) i p * φ p) atTop
          (𝓝 (∫ p in (J k ×ˢ Kx k), CIVScalarAxisLimit.zeroExtension q p * v i p * φ p))) ∧
      (∀ k, ∀ᵐ t ∂volume.restrict (I k), ∀ i j (φ : LiftSpace → ℝ),
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Kx k →
          (∫ x in Kx k, v (i, none) (t, x) * directional (direction j).2 φ x) +
            (∫ x in Kx k, v (i, some j) (t, x) * φ x) = 0) := by
  obtain ⟨v, σ, hσ, hm, hv, hb', hw, hd, hqs, hp⟩ :=
    exists_scalar_drift_products hB hU hQ (fun k => J k ×ˢ Kx k)
      (fun k => (hJ k).prod (hL k)) (fun k p hp => hJT k p.1 hp.1)
      C M hb hq τ hτ hlim
  refine ⟨v, σ, hσ, hm, hv, hb', hw, hd, hqs, hp, ?_⟩
  intro k
  exact spatial_tests_of_drift_limit (hI k) (hJ k) (hL k) (hIJ k)
    v hm (C k) (hb' k) (hd k)


end Mettapedia.FluidDynamics.NavierStokes.CIVDriftCompactness
