import MettapediaNS.CIVRawDerivativeLimit
import MettapediaNS.CIVRawObservationRelations

/-!
# Linear compatibility of the same actual weak limits

Weak extraction preserves the radial drift's shared trace and the
diagonal sum of its actual derivative observations. A vanishing uniform
scalar-curl error and strong scalar convergence identify the axial row.
Every relation uses the same subsequence and limiting fields. Compact
regions may meet the axis and need not have interior. The physical
prelimit identities remain explicit inputs to these limit passages.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawLimitCompatibility

open Set Filter Function MeasureTheory
open _root_.NavierStokes.AxisymmetricFields (Profile)
open CIVPotentialLift CIVPartialDiffusion CIVRawScalarSources CIVRawLiftEquation
open CIVDriftCompactness (Coordinate coordinate)
open scoped Topology ContDiff NNReal

private theorem ae_eq_of_pairings {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b : X → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hw : ∀ w, MemLp w 2 μ → (∫ x, a x * w x ∂μ) = ∫ x, b x * w x ∂μ) :
    a =ᵐ[μ] b := by
  have hd := ha.sub hb
  have he := hw (a - b) hd
  have hz : (∫ x, (a x - b x) * (a x - b x) ∂μ) = 0 := by
    have hf : (fun x => (a x - b x) * (a x - b x)) =
        (fun x => a x * (a x - b x)) - (fun x => b x * (a x - b x)) := by
      funext x
      simp only [Pi.sub_apply]
      ring
    rw [hf]
    have hi1 : Integrable (fun x => a x * (a x - b x)) μ := ha.integrable_mul hd
    have hi2 : Integrable (fun x => b x * (a x - b x)) μ := hb.integrable_mul hd
    change (∫ x, a x * (a x - b x) - b x * (a x - b x) ∂μ) = 0
    rw [integral_sub hi1 hi2]
    exact sub_eq_zero.mpr he
  have hh := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x => mul_self_nonneg (a x - b x))
    (hd.integrable_mul hd)).1 hz
  filter_upwards [hh] with x hx
  change (a x - b x) * (a x - b x) = 0 at hx
  have hzero : a x - b x = 0 := (mul_eq_zero.mp hx).elim id id
  exact sub_eq_zero.mp hzero

private theorem mul_memLp_of_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f w : X → ℝ} (hf : AEStronglyMeasurable f μ) (hw : MemLp w 2 μ)
    (C : ℝ≥0) (hb : ∀ᵐ x ∂μ, |f x| ≤ C) :
    MemLp (fun x => f x * w x) 2 μ := by
  apply (hw.norm.const_mul (C : ℝ)).mono' (hf.mul hw.aestronglyMeasurable)
  filter_upwards [hb] with x hx
  simpa only [Pi.mul_apply, norm_mul, Real.norm_eq_abs] using
    mul_le_mul_of_nonneg_right hx (abs_nonneg (w x))

private theorem compact_bound {K : Set (ℝ × LiftSpace)} (hK : IsCompact K)
    {f : (ℝ × LiftSpace) → ℝ} (hf : Continuous f) :
    ∃ C : ℝ≥0, ∀ᵐ p ∂volume.restrict K, |f p| ≤ C := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨A.toNNReal, ?_⟩
  filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
  have hh : |f p| ≤ A := by simpa only [Real.norm_eq_abs] using hA p hp
  exact hh.trans (Real.le_coe_toNNReal A)

private theorem derivative_memLp {B W : Profile}
    (hB : ContDiff ℝ ∞ B) (hW : ContDiff ℝ ∞ W)
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) (i j : Coordinate) :
    MemLp (CIVRawDerivativeObservations.observation B W i j) 2 (volume.restrict K) := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨D, hD⟩ := CIVRawDerivativeObservations.exists_compact_bound hB hW hK
  apply MemLp.of_bound
    (CIVRawDerivativeObservations.observation_measurable _ _ _ _).aestronglyMeasurable (D : ℝ)
  filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
  simpa only [Real.norm_eq_abs] using hD p hp i j

/-- The radial components of the SAME weak drift retain their shared
trace. Only weak L2 pairings are used; no strong velocity convergence
or separate trace field is introduced. -/
theorem radial_limit {B W : ℕ → Profile}
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) {σ : ℕ → ℕ}
    {a : Option Coordinate → (ℝ × LiftSpace) → ℝ}
    (ha : ∀ i, MemLp (a i) 2 (volume.restrict K))
    (hw : ∀ i w, MemLp w 2 (volume.restrict K) →
      Tendsto (fun n => ∫ p in K,
        CIVRawDriftCompactness.observation (B (σ n)) (W (σ n)) i p * w p)
          atTop (𝓝 (∫ p in K, a i p * w p))) (i : Fin 4) :
    ∀ᵐ p ∂volume.restrict K, a (some (.inl i)) p = (a none p / 2) * p.2.1 i := by
  let f : (ℝ × LiftSpace) → ℝ := fun p => p.2.1 i / 2
  have hf : Continuous f :=
    ((coordinate (.inl i)).continuous.comp continuous_snd).div_const 2
  obtain ⟨C, hC⟩ := compact_bound hK hf
  have hfm : AEStronglyMeasurable f (volume.restrict K) := hf.aestronglyMeasurable
  have hb : MemLp (fun p => f p * a none p) 2 (volume.restrict K) :=
    mul_memLp_of_bound hfm (ha none) C hC
  have he : a (some (.inl i)) =ᵐ[volume.restrict K] (fun p => f p * a none p) := by
    apply ae_eq_of_pairings (ha (some (.inl i))) hb
    intro w hwm
    have ht := hw none (fun p => f p * w p) (mul_memLp_of_bound hfm hwm C hC)
    have hpre (n : ℕ) :
        (∫ p in K, CIVRawDriftCompactness.observation (B (σ n)) (W (σ n))
          (some (.inl i)) p * w p) =
        ∫ p in K, CIVRawDriftCompactness.observation (B (σ n)) (W (σ n)) none p *
          (f p * w p) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by
        dsimp only
        rw [CIVRawObservationRelations.radial_observation]
        dsimp only [f]
        ring
    have ht' := hw (some (.inl i)) w hwm
    simp_rw [hpre] at ht'
    rw [tendsto_nhds_unique ht' ht]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by ring
  filter_upwards [he] with p hp
  rw [hp]
  dsimp only [f]
  ring

/-- The genuine prelimit diagonal identity passes to the derivative
matrix and the SAME retained sixth observation. Its hypothesis need
hold only eventually and almost everywhere on the compact region. -/
theorem trace_limit {B W : ℕ → Profile}
    (hB : ∀ n, ContDiff ℝ ∞ (B n)) (hW : ∀ n, ContDiff ℝ ∞ (W n))
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {a : Option Coordinate → (ℝ × LiftSpace) → ℝ}
    {g : Coordinate → Coordinate → (ℝ × LiftSpace) → ℝ}
    (ha : MemLp (a none) 2 (volume.restrict K))
    (hg : ∀ i j, MemLp (g i j) 2 (volume.restrict K))
    (hwa : ∀ w, MemLp w 2 (volume.restrict K) →
      Tendsto (fun n => ∫ p in K,
        CIVRawDriftCompactness.observation (B (σ n)) (W (σ n)) none p * w p)
          atTop (𝓝 (∫ p in K, a none p * w p)))
    (hwg : ∀ i j w, MemLp w 2 (volume.restrict K) →
      Tendsto (fun n => ∫ p in K,
        CIVRawDerivativeObservations.observation (B (σ n)) (W (σ n)) i j p * w p)
          atTop (𝓝 (∫ p in K, g i j p * w p)))
    (htrace : ∀ᶠ n in atTop, ∀ᵐ p ∂volume.restrict K,
      (∑ i : Coordinate, CIVRawDerivativeObservations.observation (B n) (W n) i i p) =
        CIVRawDriftCompactness.observation (B n) (W n) none p) :
    ∀ᵐ p ∂volume.restrict K, (∑ i : Coordinate, g i i p) = a none p := by
  have hgs : MemLp (fun p => ∑ i : Coordinate, g i i p) 2 (volume.restrict K) :=
    memLp_finsetSum Finset.univ (fun i _ => hg i i)
  apply ae_eq_of_pairings hgs ha
  intro w hwm
  have hp := tendsto_finsetSum Finset.univ (fun i _ => hwg i i w hwm)
  have hpost : (∫ p in K, (∑ i : Coordinate, g i i p) * w p) =
      ∑ i : Coordinate, ∫ p in K, g i i p * w p := by
    simp_rw [Finset.sum_mul]
    exact integral_finsetSum Finset.univ (fun i _ => (hg i i).integrable_mul hwm)
  have hpre_mem (n : ℕ) (i : Coordinate) : MemLp
      (CIVRawDerivativeObservations.observation (B (σ n)) (W (σ n)) i i)
        2 (volume.restrict K) := derivative_memLp (hB (σ n)) (hW (σ n)) hK i i
  have he : (fun n => ∑ i : Coordinate, ∫ p in K,
      CIVRawDerivativeObservations.observation (B (σ n)) (W (σ n)) i i p * w p) =ᶠ[atTop]
      (fun n => ∫ p in K,
        CIVRawDriftCompactness.observation (B (σ n)) (W (σ n)) none p * w p) := by
    filter_upwards [hσ.tendsto_atTop.eventually htrace] with n hn
    have hsum : (∫ p in K, ∑ i : Coordinate,
        CIVRawDerivativeObservations.observation (B (σ n)) (W (σ n)) i i p * w p) =
      ∑ i : Coordinate, ∫ p in K,
        CIVRawDerivativeObservations.observation (B (σ n)) (W (σ n)) i i p * w p :=
      integral_finsetSum Finset.univ (fun i _ => (hpre_mem n i).integrable_mul hwm)
    rw [← hsum]
    apply integral_congr_ae
    filter_upwards [hn] with p hp
    rw [← Finset.sum_mul, hp]
  rw [hpost]
  exact tendsto_nhds_unique hp ((hwa w hwm).congr' he.symm)

/-- A vanishing actual scalar-curl error identifies the axial row of
the SAME derivative matrix. Strong L1 scalar convergence suffices. The
axis is included in the weak passage; the prelimit error need hold only
almost everywhere, and no uniform force derivative is required. -/
theorem curl_limit {B W Q : ℕ → Profile}
    (hB : ∀ n, ContDiff ℝ ∞ (B n)) (hW : ∀ n, ContDiff ℝ ∞ (W n))
    (hQ : ∀ n, ContDiff ℝ ∞ (Q n))
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) {σ : ℕ → ℕ} (hσ : StrictMono σ) (i : Fin 4)
    {q g : (ℝ × LiftSpace) → ℝ}
    (hq : MemLp q 2 (volume.restrict K)) (hg : MemLp g 2 (volume.restrict K))
    (hstrong : Tendsto (fun n => ∫ p in K, |rawLift (Q (σ n)) p - q p|) atTop (𝓝 0))
    (hwg : ∀ w, MemLp w 2 (volume.restrict K) →
      Tendsto (fun n => ∫ p in K, CIVRawDerivativeObservations.observation
        (B (σ n)) (W (σ n)) (.inr ()) (.inl i) p * w p)
          atTop (𝓝 (∫ p in K, g p * w p)))
    (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (he0 : Tendsto e atTop (𝓝 0))
    (herr : ∀ᶠ n in atTop, ∀ᵐ p ∂volume.restrict K,
      |CIVRawDerivativeObservations.observation (B n) (W n) (.inr ()) (.inl i) p +
        p.2.1 i * rawLift (Q n) p| ≤ e n) :
    ∀ᵐ p ∂volume.restrict K, g p = -p.2.1 i * q p := by
  let μ := (volume : Measure (ℝ × LiftSpace)).restrict K
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  let f : (ℝ × LiftSpace) → ℝ := fun p => p.2.1 i
  have hf : Continuous f := (coordinate (.inl i)).continuous.comp continuous_snd
  obtain ⟨C, hC⟩ := compact_bound hK hf
  have hfm : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
  have htarget : MemLp (fun p => -p.2.1 i * q p) 2 μ := by
    have hh : MemLp (fun p => -(f p * q p)) 2 μ := (mul_memLp_of_bound hfm hq C hC).neg
    convert hh using 1
    funext p
    dsimp only [f]
    ring
  apply Integrable.ae_eq_of_forall_setIntegral_eq g (fun p => -p.2.1 i * q p)
    (hg.integrable (by norm_num)) (htarget.integrable (by norm_num))
  intro s hs _
  let φ : (ℝ × LiftSpace) → ℝ := s.indicator (fun _ => 1)
  let ψ : (ℝ × LiftSpace) → ℝ := fun p => f p * φ p
  have hφm : AEStronglyMeasurable φ μ := (measurable_const.indicator hs).aestronglyMeasurable
  have hφ2 : MemLp φ 2 μ := (memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet
  have hφb (p : ℝ × LiftSpace) : |φ p| ≤ 1 := by
    by_cases hp : p ∈ s <;> simp [φ, hp]
  have hψm : AEStronglyMeasurable ψ μ := hfm.mul hφm
  have hψb : ∀ᵐ p ∂μ, |ψ p| ≤ C := by
    filter_upwards [hC] with p hp
    dsimp only [ψ]
    rw [abs_mul]
    exact (mul_le_mul hp (hφb p) (abs_nonneg _) C.coe_nonneg).trans_eq (mul_one _)
  have hpreQ (n : ℕ) : Integrable (rawLift (Q (σ n))) μ :=
    (rawLift_continuous (hQ (σ n)).continuous).continuousOn.integrableOn_compact hK
  have hscalar := CIVScalarProductLimit.pairing_of_strong (μ := μ)
    (u := fun n => rawLift (Q (σ n))) (a := fun _ => ψ) (v := q) (b := ψ) C
    hpreQ (hq.integrable (by norm_num)) (fun _ => hψm) (fun _ => hψb)
    hstrong tendsto_const_nhds
  have hD (n : ℕ) : MemLp (CIVRawDerivativeObservations.observation
      (B (σ n)) (W (σ n)) (.inr ()) (.inl i)) 2 μ :=
    derivative_memLp (hB (σ n)) (hW (σ n)) hK _ _
  have hψnorm : ∀ᵐ p ∂μ, ‖ψ p‖ ≤ (C : ℝ) := by
    simpa only [Real.norm_eq_abs] using hψb
  have hz : Tendsto (fun n => ∫ p, (CIVRawDerivativeObservations.observation
      (B (σ n)) (W (σ n)) (.inr ()) (.inl i) p + f p * rawLift (Q (σ n)) p) * φ p ∂μ)
        atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_
      (by simpa only [zero_mul] using (he0.comp hσ.tendsto_atTop).mul_const (μ.real univ))
    filter_upwards [hσ.tendsto_atTop.eventually herr] with n hn
    calc
      _ ≤ ∫ _p, e (σ n) ∂μ := by
        apply norm_integral_le_of_norm_le (integrable_const _)
        filter_upwards [hn] with p hp
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul hp (hφb p) (abs_nonneg _) (he (σ n))).trans_eq (mul_one _)
      _ = _ := by simp only [integral_const, smul_eq_mul, Function.comp_def, mul_comm]
  have hsum := (hwg φ hφ2).add hscalar
  have hsplit (n : ℕ) :
      (∫ p, CIVRawDerivativeObservations.observation (B (σ n)) (W (σ n))
          (.inr ()) (.inl i) p * φ p ∂μ) +
        (∫ p, rawLift (Q (σ n)) p * ψ p ∂μ) =
      ∫ p, (CIVRawDerivativeObservations.observation (B (σ n)) (W (σ n))
          (.inr ()) (.inl i) p + f p * rawLift (Q (σ n)) p) * φ p ∂μ := by
    have hi1 : Integrable (fun p => CIVRawDerivativeObservations.observation
        (B (σ n)) (W (σ n)) (.inr ()) (.inl i) p * φ p) μ := (hD n).integrable_mul hφ2
    have hi2 : Integrable (fun p => rawLift (Q (σ n)) p * ψ p) μ :=
      (hpreQ n).mul_bdd hψm hψnorm
    rw [← integral_add hi1 hi2]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by dsimp only [ψ]; ring
  change Tendsto (fun n => (∫ p, CIVRawDerivativeObservations.observation
      (B (σ n)) (W (σ n)) (.inr ()) (.inl i) p * φ p ∂μ) +
      (∫ p, rawLift (Q (σ n)) p * ψ p ∂μ)) atTop
    (𝓝 ((∫ p, g p * φ p ∂μ) + (∫ p, q p * ψ p ∂μ))) at hsum
  simp_rw [hsplit] at hsum
  have heq := tendsto_nhds_unique hsum hz
  have hleft : (∫ p, g p * φ p ∂μ) = ∫ p in s, g p ∂μ := by
    simp only [φ, ← indicator_mul_right, mul_one, integral_indicator hs]
  have hright : (∫ p, q p * ψ p ∂μ) = ∫ p in s, f p * q p ∂μ := by
    calc
      _ = ∫ p, (f p * q p) * φ p ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun p => by dsimp only [ψ]; ring
      _ = _ := by
        rw [← integral_indicator hs]
        apply integral_congr_ae
        exact Eventually.of_forall fun p => by
          by_cases hp : p ∈ s <;> simp [φ, hp]
  rw [hleft, hright] at heq
  calc
    (∫ p in s, g p ∂μ) = -(∫ p in s, f p * q p ∂μ) := by linarith only [heq]
    _ = ∫ p in s, -p.2.1 i * q p ∂μ := by
      rw [← integral_neg]
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by dsimp only [f]; ring

end Mettapedia.FluidDynamics.NavierStokes.CIVRawLimitCompatibility
