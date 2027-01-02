import MettapediaNS.CIVDriftReconstruction

/-!
# The limiting scalar equation from the same drift observations

Scalar convergence and weak drift observations are combined in the
actual adjoint equation. The limiting velocity and divergence are
reconstructed from the same extracted components and derivative fields.
Radial diffusion is retained. Axial viscosity and the two source terms
are accounted for separately before any limiting equation is concluded.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVScalarWeakLimit

open Set Filter Function MeasureTheory
open CIVPotentialLift CIVPotentialRescaling CIVPartialDiffusion CIVLiftedWeakEquation
open CIVScalarCompactness CIVScalarAxisLimit CIVScalarProductLimit CIVDriftCompactness
open CIVWeakTimeEquation CIVDriftReconstruction
open _root_.NavierStokes.AxisymmetricFields (Profile)
open scoped Topology ContDiff NNReal

/-- The velocity reconstructed from the same five weak observations. -/
def limitDrift (v : Coordinate × Option Coordinate → (ℝ × LiftSpace) → ℝ)
    (t : ℝ) (y : LiftSpace) : LiftSpace := vector (fun i => v (i, none) (t, y))

/-- The divergence is the diagonal of the same extracted derivative. -/
def limitDivergence (v : Coordinate × Option Coordinate → (ℝ × LiftSpace) → ℝ)
    (t : ℝ) (y : LiftSpace) : ℝ := ∑ i, v (i, some i) (t, y)

theorem limitDivergence_eq_trace
    (v : Coordinate × Option Coordinate → (ℝ × LiftSpace) → ℝ) (t : ℝ) (y : LiftSpace) :
    limitDivergence v t y = LinearMap.trace ℝ LiftSpace
      (derivative (fun i j => v (i, some j) (t, y))).toLinearMap :=
  by simpa only [limitDivergence] using
    (trace_derivative (fun i j => v (i, some j) (t, y))).symm

private def linearWeight (Φ : ℝ × LiftSpace → ℝ) : ℝ × LiftSpace → ℝ :=
  fun p => directional (1, 0) Φ p +
    partialLaplacian (fun i => (0, radialDirection i)) Φ p

private def coordinateWeight (Φ : ℝ × LiftSpace → ℝ) (i : Coordinate) :
    ℝ × LiftSpace → ℝ := directional (direction i) Φ

private theorem linearWeight_smooth {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (linearWeight Φ) :=
  (directional_smooth hΦ _).add (partialLaplacian_smooth hΦ _)

private theorem linearWeight_compact {Φ : ℝ × LiftSpace → ℝ} (hc : HasCompactSupport Φ) :
    HasCompactSupport (linearWeight Φ) :=
  (directional_compact hc _).add (partialLaplacian_compact hc _)

private theorem coordinateWeight_eq {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (i : Coordinate) (p : ℝ × LiftSpace) :
    coordinateWeight Φ i p = fderiv ℝ (fun y => Φ (p.1, y)) p.2 (basisVector i) := by
  cases i <;> exact space_derivative (hΦ.of_le (by simp)) _ _ _

private theorem bound_on_compact {K : Set (ℝ × LiftSpace)} (hK : IsCompact K)
    {χ : ℝ × LiftSpace → ℝ} (hχ : Continuous χ) :
    ∃ L : ℝ≥0, ∀ p ∈ K, |χ p| ≤ L := by
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn hχ.continuousOn
  refine ⟨L.toNNReal, fun p hp => ?_⟩
  have hh : |χ p| ≤ L := by simpa only [Real.norm_eq_abs] using hL p hp
  exact hh.trans (Real.le_coe_toNNReal L)

private theorem scalar_weight_limit {T : ℝ} {Q : ℕ → Profile}
    (hQ : ∀ n, ContDiff ℝ ∞ (Q n)) {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ}
    (hlim : ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n p => lift (Q (σ n)) p.1.1 p.1.2) q atTop S)
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) (hKT : ∀ p ∈ K, p.1 ≤ T)
    (M L : ℝ≥0) (hq : ∀ n p, p ∈ K → |lift (Q n) p.1 p.2| ≤ M)
    {χ : ℝ × LiftSpace → ℝ}
    (hχ : AEStronglyMeasurable χ (volume.restrict K))
    (hb : ∀ᵐ p ∂volume.restrict K, |χ p| ≤ L) :
    Tendsto (fun n => ∫ p in K, lift (Q (σ n)) p.1 p.2 * χ p)
      atTop (𝓝 (∫ p in K, zeroExtension q p * χ p)) := by
  exact (tendsto_observation_product_L2 hQ hlim hK hKT M L hq
    (fun _ => hχ) (fun _ => hb) hχ hb (fun _ _ => tendsto_const_nhds)).2

/-- The part of the actual adjoint integrand which survives the zoom. -/
def partialPairing (B U Q : Profile) (Φ : ℝ × LiftSpace → ℝ) (p : ℝ × LiftSpace) : ℝ :=
  lift Q p.1 p.2 * testOperator radialDirection (drift B U) (liftedDivergence B U)
    (Function.curry Φ) p.1 p.2

/-- The limit uses the same extracted velocity and diagonal observations. -/
def limitPairing {T : ℝ} (q : C(AncientDomain T, ℝ))
    (v : Coordinate × Option Coordinate → (ℝ × LiftSpace) → ℝ)
    (Φ : ℝ × LiftSpace → ℝ) (p : ℝ × LiftSpace) : ℝ :=
  zeroExtension q p * testOperator radialDirection (limitDrift v) (limitDivergence v)
    (Function.curry Φ) p.1 p.2

private theorem partialPairing_eq {B U : Profile}
    (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U)
    (Q : Profile) {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (p : ℝ × LiftSpace) :
    partialPairing B U Q Φ p = lift Q p.1 p.2 * linearWeight Φ p +
      (∑ i : Coordinate, lift Q p.1 p.2 * observation B U (i, none) p * coordinateWeight Φ i p) +
      ∑ i : Coordinate, lift Q p.1 p.2 * observation B U (i, some i) p * Φ p := by
  unfold partialPairing testOperator linearWeight
  dsimp only [Function.curry]
  rw [show Function.curry Φ p.1 = (fun y => Φ (p.1, y)) from rfl]
  rw [← time_derivative (hΦ.of_le (by simp)) p.1 p.2,
    ← space_laplacian hΦ radialDirection p.1 p.2,
    linear_decomposition (fderiv ℝ (fun y => Φ (p.1, y)) p.2) (drift B U p.1 p.2),
    ← sum_diagonal_observation hB hU]
  simp only [coordinateWeight_eq hΦ, observation, directional, Prod.mk.eta]
  simp only [mul_add, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  ring

private theorem limitPairing_eq {T : ℝ} (q : C(AncientDomain T, ℝ))
    (v : Coordinate × Option Coordinate → (ℝ × LiftSpace) → ℝ)
    {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (p : ℝ × LiftSpace) :
    limitPairing q v Φ p = zeroExtension q p * linearWeight Φ p +
      (∑ i : Coordinate, zeroExtension q p * v (i, none) p * coordinateWeight Φ i p) +
      ∑ i : Coordinate, zeroExtension q p * v (i, some i) p * Φ p := by
  unfold limitPairing testOperator linearWeight limitDrift limitDivergence
  dsimp only [Function.curry]
  rw [show Function.curry Φ p.1 = (fun y => Φ (p.1, y)) from rfl]
  rw [← time_derivative (hΦ.of_le (by simp)) p.1 p.2,
    ← space_laplacian hΦ radialDirection p.1 p.2,
    linear_decomposition (fderiv ℝ (fun y => Φ (p.1, y)) p.2) (vector _)]
  simp only [coordinateWeight_eq hΦ, coordinate_vector, directional, Prod.mk.eta]
  simp only [mul_add, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  ring

private theorem directional_zero_off_support {Φ : ℝ × LiftSpace → ℝ}
    {p : ℝ × LiftSpace} (hp : p ∉ tsupport Φ) (v : ℝ × LiftSpace) :
    directional v Φ p = 0 := by simp [directional, fderiv_of_notMem_tsupport ℝ hp]

private theorem second_zero_off_support {Φ : ℝ × LiftSpace → ℝ}
    {p : ℝ × LiftSpace} (hp : p ∉ tsupport Φ) (v : ℝ × LiftSpace) :
    directional v (directional v Φ) p = 0 := by
  have hn : p ∉ tsupport (directional v Φ) :=
    fun h => hp ((tsupport_fderiv_apply_subset ℝ v) h)
  exact directional_zero_off_support hn v

/-- The original prelimit adjoint pairing is supported on the actual
test support, independently of the profile amplitudes. -/
theorem partialPairing_eq_zero_off_support {B U : Profile}
    (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U) (Q : Profile)
    {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {p : ℝ × LiftSpace}
    (hp : p ∉ tsupport Φ) : partialPairing B U Q Φ p = 0 := by
  rw [partialPairing_eq hB hU Q hΦ p]
  simp [linearWeight, coordinateWeight, partialLaplacian,
    directional_zero_off_support hp, second_zero_off_support hp,
    image_eq_zero_of_notMem_tsupport hp]

/-- Every prelimit surviving adjoint term is genuinely integrable against
an actual compact test, without any global bound on the smooth profiles. -/
theorem partialPairing_integrable {B U Q : Profile}
    (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U) (hQ : ContDiff ℝ ∞ Q)
    {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) :
    Integrable (partialPairing B U Q Φ) volume := by
  have he : partialPairing B U Q Φ = fun p =>
      lift Q p.1 p.2 * linearWeight Φ p +
        (∑ i : Coordinate, lift Q p.1 p.2 * observation B U (i, none) p * coordinateWeight Φ i p) +
        ∑ i : Coordinate, lift Q p.1 p.2 * observation B U (i, some i) p * Φ p := by
    funext p
    exact partialPairing_eq hB hU Q hΦ p
  rw [he]
  apply Continuous.integrable_of_hasCompactSupport
  · exact (((lift_smooth hQ).continuous.mul (linearWeight_smooth hΦ).continuous).add
      (continuous_finsetSum _ fun i _ =>
        (((lift_smooth hQ).continuous.mul (observation_smooth hB hU (i, none)).continuous).mul
          (directional_smooth hΦ (direction i)).continuous))).add
      (continuous_finsetSum _ fun i _ =>
        (((lift_smooth hQ).continuous.mul (observation_smooth hB hU (i, some i)).continuous).mul
          hΦ.continuous))
  · rw [← he]
    apply HasCompactSupport.of_support_subset_isCompact hc.isCompact
    intro p hp
    by_contra hn
    exact hp (partialPairing_eq_zero_off_support hB hU Q hΦ hn)

/-- The entire limiting adjoint integrand vanishes outside the actual
test support, even though the selected drift is only measurable. -/
theorem limitPairing_eq_zero_off_support {T : ℝ} (q : C(AncientDomain T, ℝ))
    (v : Coordinate × Option Coordinate → (ℝ × LiftSpace) → ℝ)
    {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {p : ℝ × LiftSpace}
    (hp : p ∉ tsupport Φ) : limitPairing q v Φ p = 0 := by
  rw [limitPairing_eq q v hΦ p]
  simp [linearWeight, coordinateWeight, partialLaplacian,
    directional_zero_off_support hp, second_zero_off_support hp,
    image_eq_zero_of_notMem_tsupport hp]

private theorem integral_linear_sums {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a : X → ℝ} {b c : Coordinate → X → ℝ}
    (ha : Integrable a μ) (hb : ∀ i, Integrable (b i) μ) (hc : ∀ i, Integrable (c i) μ) :
    (∫ p, a p + (∑ i, b i p) + ∑ i, c i p ∂μ) =
      (∫ p, a p ∂μ) + (∑ i, ∫ p, b i p ∂μ) + ∑ i, ∫ p, c i p ∂μ := by
  have h1 := integral_add (ha.add (integrable_finsetSum Finset.univ (fun i _ => hb i)))
    (integrable_finsetSum Finset.univ (fun i _ => hc i))
  have h2 := integral_add ha (integrable_finsetSum Finset.univ (fun i _ => hb i))
  have h3 := integral_finsetSum Finset.univ (fun i _ => hb i)
  have h4 := integral_finsetSum Finset.univ (fun i _ => hc i)
  change (∫ p, a p + (∑ i, b i p) + ∑ i, c i p ∂μ) =
    (∫ p, a p + ∑ i, b i p ∂μ) + ∫ p, ∑ i, c i p ∂μ at h1
  change (∫ p, a p + ∑ i, b i p ∂μ) = (∫ p, a p ∂μ) + ∫ p, ∑ i, b i p ∂μ at h2
  change (∫ p, ∑ i, b i p ∂μ) = ∑ i, ∫ p, b i p ∂μ at h3
  change (∫ p, ∑ i, c i p ∂μ) = ∑ i, ∫ p, c i p ∂μ at h4
  rw [h2, h3, h4] at h1
  exact h1

/-- Strong scalar convergence and the actual weak L2 observations pass the
complete surviving adjoint integrand to the limit. Products are derived,
not supplied as independent flux limits. The same derivative observations
provide the divergence term. -/
theorem tendsto_partialPairing {B U Q : ℕ → Profile}
    (hB : ∀ n, ContDiff ℝ ∞ (B n)) (hU : ∀ n, ContDiff ℝ ∞ (U n))
    (hQ : ∀ n, ContDiff ℝ ∞ (Q n)) {T : ℝ} {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ}
    (hlim : ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n p => lift (Q (σ n)) p.1.1 p.1.2) q atTop S)
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) (hKT : ∀ p ∈ K, p.1 ≤ T)
    (M : ℝ≥0) (C : Coordinate × Option Coordinate → ℝ≥0)
    (hq : ∀ n p, p ∈ K → |lift (Q n) p.1 p.2| ≤ M)
    (ho : ∀ i n p, p ∈ K → |observation (B n) (U n) i p| ≤ C i)
    {v : Coordinate × Option Coordinate → (ℝ × LiftSpace) → ℝ}
    (hv : ∀ i, MemLp (v i) 2 (volume.restrict K))
    (hvb : ∀ i, ∀ᵐ p ∂volume.restrict K, |v i p| ≤ C i)
    (hweak : ∀ i χ, MemLp χ 2 (volume.restrict K) →
      Tendsto (fun n => ∫ p in K, observation (B (σ n)) (U (σ n)) i p * χ p)
        atTop (𝓝 (∫ p in K, v i p * χ p)))
    {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    (∀ n, IntegrableOn (partialPairing (B (σ n)) (U (σ n)) (Q (σ n)) Φ) K) ∧
    IntegrableOn (limitPairing q v Φ) K ∧
    Tendsto (fun n => ∫ p in K, partialPairing (B (σ n)) (U (σ n)) (Q (σ n)) Φ p)
      atTop (𝓝 (∫ p in K, limitPairing q v Φ p)) := by
  have hqi := integrable_zeroExtension hQ hlim hK hKT M hq
  have hql := memLp_zeroExtension hQ hlim hK hKT M hq
  have hpre (n : ℕ) (i : Coordinate × Option Coordinate) (χ : ℝ × LiftSpace → ℝ)
      (hχ : Continuous χ) :
      IntegrableOn (fun p => lift (Q (σ n)) p.1 p.2 *
        observation (B (σ n)) (U (σ n)) i p * χ p) K :=
    (((lift_smooth (hQ (σ n))).continuous.mul
      (observation_smooth (hB (σ n)) (hU (σ n)) i).continuous).mul hχ).continuousOn.integrableOn_compact hK
  have hpost (i : Coordinate × Option Coordinate) (χ : ℝ × LiftSpace → ℝ)
      (hχ : Continuous χ) : IntegrableOn (fun p => zeroExtension q p * v i p * χ p) K := by
    obtain ⟨L, hb⟩ := bound_on_compact hK hχ
    apply (hql.integrable_mul (hv i)).mul_bdd hχ.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    simpa only [Real.norm_eq_abs] using hb p hp
  have hprod (i : Coordinate × Option Coordinate) (χ : ℝ × LiftSpace → ℝ)
      (hχ : Continuous χ) :
      Tendsto (fun n => ∫ p in K, lift (Q (σ n)) p.1 p.2 *
        observation (B (σ n)) (U (σ n)) i p * χ p)
        atTop (𝓝 (∫ p in K, zeroExtension q p * v i p * χ p)) := by
    obtain ⟨L, hb⟩ := bound_on_compact hK hχ
    exact tendsto_weighted_observation_product_L2
      (a := fun n => observation (B n) (U n) i) (b := v i) (φ := χ) hQ hlim hK hKT M (C i) L hq
      (fun n => (observation_smooth (hB n) (hU n) i).continuous.aestronglyMeasurable)
      (fun n => (ae_restrict_mem hK.measurableSet).mono fun p hp => ho i n p hp)
      (hv i).aestronglyMeasurable (hvb i) hχ.aestronglyMeasurable
      ((ae_restrict_mem hK.measurableSet).mono fun p hp => hb p hp)
      (fun χ hχ => by simpa only [mul_comm] using hweak i χ hχ)
  have hc (i : Coordinate) : Continuous (coordinateWeight Φ i) :=
    (directional_smooth hΦ _).continuous
  have hlinpre (n : ℕ) :
      IntegrableOn (fun p => lift (Q (σ n)) p.1 p.2 * linearWeight Φ p) K :=
    ((lift_smooth (hQ (σ n))).continuous.mul (linearWeight_smooth hΦ).continuous).continuousOn.integrableOn_compact hK
  obtain ⟨L, hb⟩ := bound_on_compact hK (linearWeight_smooth hΦ).continuous
  have hlinpost : IntegrableOn (fun p => zeroExtension q p * linearWeight Φ p) K :=
    hqi.mul_bdd (linearWeight_smooth hΦ).continuous.aestronglyMeasurable
      ((ae_restrict_mem hK.measurableSet).mono fun p hp => by
        simpa only [Real.norm_eq_abs] using hb p hp)
  have hlin := scalar_weight_limit hQ hlim hK hKT M L hq
    (linearWeight_smooth hΦ).continuous.aestronglyMeasurable
    ((ae_restrict_mem hK.measurableSet).mono fun p hp => hb p hp)
  have htrans := tendsto_finsetSum Finset.univ
    (fun i _ => hprod (i, none) (coordinateWeight Φ i) (hc i))
  have hdiag := tendsto_finsetSum Finset.univ (fun i _ => hprod (i, some i) Φ hΦ.continuous)
  have hpri (n : ℕ) :
      IntegrableOn (partialPairing (B (σ n)) (U (σ n)) (Q (σ n)) Φ) K := by
    have hh := ((hlinpre n).add (integrable_finsetSum Finset.univ
      (fun i _ => hpre n (i, none) _ (hc i)))).add
      (integrable_finsetSum Finset.univ (fun i _ => hpre n (i, some i) Φ hΦ.continuous))
    exact hh.congr (Eventually.of_forall fun p => (partialPairing_eq (hB (σ n)) (hU (σ n)) _ hΦ p).symm)
  have hpoi : IntegrableOn (limitPairing q v Φ) K := by
    have hh := (hlinpost.add (integrable_finsetSum Finset.univ
      (fun i _ => hpost (i, none) _ (hc i)))).add
      (integrable_finsetSum Finset.univ (fun i _ => hpost (i, some i) Φ hΦ.continuous))
    exact hh.congr (Eventually.of_forall fun p => (limitPairing_eq q v hΦ p).symm)
  have hepre (n : ℕ) :
      (∫ p in K, partialPairing (B (σ n)) (U (σ n)) (Q (σ n)) Φ p) =
      (∫ p in K, lift (Q (σ n)) p.1 p.2 * linearWeight Φ p) +
        (∑ i : Coordinate, ∫ p in K, lift (Q (σ n)) p.1 p.2 *
          observation (B (σ n)) (U (σ n)) (i, none) p * coordinateWeight Φ i p) +
        ∑ i : Coordinate, ∫ p in K, lift (Q (σ n)) p.1 p.2 *
          observation (B (σ n)) (U (σ n)) (i, some i) p * Φ p := by
    simp_rw [partialPairing_eq (hB (σ n)) (hU (σ n)) _ hΦ]
    exact integral_linear_sums (hlinpre n)
      (fun i => hpre n (i, none) _ (hc i))
      (fun i => hpre n (i, some i) Φ hΦ.continuous)
  have hepost : (∫ p in K, limitPairing q v Φ p) =
      (∫ p in K, zeroExtension q p * linearWeight Φ p) +
        (∑ i : Coordinate, ∫ p in K, zeroExtension q p * v (i, none) p * coordinateWeight Φ i p) +
        ∑ i : Coordinate, ∫ p in K, zeroExtension q p * v (i, some i) p * Φ p := by
    simp_rw [limitPairing_eq q v hΦ]
    exact integral_linear_sums hlinpost (fun i => hpost (i, none) _ (hc i))
      (fun i => hpost (i, some i) Φ hΦ.continuous)
  refine ⟨hpri, hpoi, ?_⟩
  simp_rw [hepre, hepost]
  exact (hlin.add htrans).add hdiag

end Mettapedia.FluidDynamics.NavierStokes.CIVScalarWeakLimit
