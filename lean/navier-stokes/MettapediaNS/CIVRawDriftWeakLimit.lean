import MettapediaNS.CIVRawDriftCompactness
import MettapediaNS.CIVPrelimitWeakDivergence

/-!
# Weak divergence of the same raw drift limit

The five actual drift coordinates and the actual trace pass their
space-time divergence identity to one common weak limit. Compact C1
tests, including tests meeting the axis, are retained. The divergence
correction is the sixth observation; it is not replaced by zero.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawDriftWeakLimit

open Set Filter Function MeasureTheory
open _root_.NavierStokes.AxisymmetricFields (Profile)
open CIVPotentialLift CIVRawScalarSources CIVRawLiftEquation CIVRawDriftCompactness
open CIVDriftCompactness (Coordinate coordinate)
open CIVDriftReconstruction (vector basisVector coordinate_vector linear_decomposition)
open scoped Topology ContDiff NNReal

def limitDrift (a : Option Coordinate → (ℝ × LiftSpace) → ℝ)
    (p : ℝ × LiftSpace) : LiftSpace := vector (fun i => a (some i) p)

def prelimitPairing (B W : Profile) (Φ : (ℝ × LiftSpace) → ℝ) (p : ℝ × LiftSpace) : ℝ :=
  fderiv ℝ Φ p (0, rawDrift B W p) + Φ p * (-2 * rawLift B p)

def limitPairing (a : Option Coordinate → (ℝ × LiftSpace) → ℝ)
    (Φ : (ℝ × LiftSpace) → ℝ) (p : ℝ × LiftSpace) : ℝ :=
  fderiv ℝ Φ p (0, limitDrift a p) + Φ p * a none p

/-- The six linear weights of a space-time divergence test. -/
def weight (Φ : (ℝ × LiftSpace) → ℝ) :
    Option Coordinate → (ℝ × LiftSpace) → ℝ
  | none => Φ
  | some i => fun p => fderiv ℝ Φ p (0, basisVector i)

theorem weight_continuous {Φ : (ℝ × LiftSpace) → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (i : Option Coordinate) : Continuous (weight Φ i) := by
  cases i with
  | none => exact hΦ.continuous
  | some i => exact (hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem weight_compact {Φ : (ℝ × LiftSpace) → ℝ}
    (hc : HasCompactSupport Φ) (i : Option Coordinate) : HasCompactSupport (weight Φ i) := by
  cases i with
  | none => exact hc
  | some i => exact hc.fderiv_apply ℝ (0, basisVector i)

theorem prelimitPairing_eq_sum (B W : Profile) (Φ : (ℝ × LiftSpace) → ℝ)
    (p : ℝ × LiftSpace) :
    prelimitPairing B W Φ p = ∑ i : Option Coordinate, observation B W i p * weight Φ i p := by
  have he := linear_decomposition
    ((fderiv ℝ Φ p).comp (ContinuousLinearMap.inr ℝ ℝ LiftSpace)) (rawDrift B W p)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at he
  simp only [Fintype.sum_option, observation, weight, prelimitPairing]
  rw [he]
  ring

theorem limitPairing_eq_sum (a : Option Coordinate → (ℝ × LiftSpace) → ℝ)
    (Φ : (ℝ × LiftSpace) → ℝ) (p : ℝ × LiftSpace) :
    limitPairing a Φ p = ∑ i : Option Coordinate, a i p * weight Φ i p := by
  have he := linear_decomposition
    ((fderiv ℝ Φ p).comp (ContinuousLinearMap.inr ℝ ℝ LiftSpace)) (limitDrift a p)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    limitDrift, coordinate_vector] at he
  simp only [Fintype.sum_option, weight, limitPairing, limitDrift]
  rw [he]
  ring

theorem prelimitPairing_zero {Φ : (ℝ × LiftSpace) → ℝ} {p : ℝ × LiftSpace}
    (hp : p ∉ tsupport Φ) (B W : Profile) : prelimitPairing B W Φ p = 0 := by
  simp only [prelimitPairing, fderiv_of_notMem_tsupport ℝ hp, _root_.zero_apply,
    image_eq_zero_of_notMem_tsupport hp, zero_mul, zero_add]

theorem limitPairing_zero {Φ : (ℝ × LiftSpace) → ℝ} {p : ℝ × LiftSpace}
    (hp : p ∉ tsupport Φ) (a : Option Coordinate → (ℝ × LiftSpace) → ℝ) :
    limitPairing a Φ p = 0 := by
  simp only [limitPairing, fderiv_of_notMem_tsupport ℝ hp, _root_.zero_apply,
    image_eq_zero_of_notMem_tsupport hp, zero_mul, zero_add]

/-- The whole divergence pairing converges from joint weak L2
convergence. Its limit and all prelimit pairings are genuinely integrable
on the compact observation region. No spatial derivative of the limiting
drift is assumed by this passage. -/
theorem tendsto_pairing {B W : ℕ → Profile}
    (hB : ∀ n, Continuous (B n)) (hW : ∀ n, Continuous (W n))
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) {σ : ℕ → ℕ}
    {a : Option Coordinate → (ℝ × LiftSpace) → ℝ}
    (ha : ∀ i, MemLp (a i) 2 (volume.restrict K))
    (hw : ∀ i w, MemLp w 2 (volume.restrict K) →
      Tendsto (fun n => ∫ p in K, observation (B (σ n)) (W (σ n)) i p * w p)
        atTop (𝓝 (∫ p in K, a i p * w p)))
    {Φ : (ℝ × LiftSpace) → ℝ} (hΦ : ContDiff ℝ 1 Φ) (hc : HasCompactSupport Φ) :
    IntegrableOn (limitPairing a Φ) K ∧
      Tendsto (fun n => ∫ p in K, prelimitPairing (B (σ n)) (W (σ n)) Φ p)
        atTop (𝓝 (∫ p in K, limitPairing a Φ p)) := by
  have hweight (i : Option Coordinate) : MemLp (weight Φ i) 2 (volume.restrict K) :=
    ((weight_continuous hΦ i).memLp_of_hasCompactSupport (weight_compact hc i)).restrict K
  have hpost (i : Option Coordinate) : IntegrableOn (fun p => a i p * weight Φ i p) K :=
    (ha i).integrable_mul (hweight i)
  have hpre (n : ℕ) (i : Option Coordinate) : IntegrableOn
      (fun p => observation (B (σ n)) (W (σ n)) i p * weight Φ i p) K :=
    ((observation_continuous (hB (σ n)) (hW (σ n)) i).mul
      (weight_continuous hΦ i)).continuousOn.integrableOn_compact hK
  have hi : IntegrableOn (limitPairing a Φ) K := by
    have he : limitPairing a Φ = fun p => ∑ i : Option Coordinate, a i p * weight Φ i p :=
      funext (limitPairing_eq_sum a Φ)
    rw [he]
    exact integrable_finsetSum Finset.univ (fun i _ => hpost i)
  have hepre (n : ℕ) : (∫ p in K, prelimitPairing (B (σ n)) (W (σ n)) Φ p) =
      ∑ i : Option Coordinate, ∫ p in K, observation (B (σ n)) (W (σ n)) i p * weight Φ i p := by
    simp_rw [prelimitPairing_eq_sum]
    exact integral_finsetSum Finset.univ (fun i _ => hpre n i)
  have hepost : (∫ p in K, limitPairing a Φ p) =
      ∑ i : Option Coordinate, ∫ p in K, a i p * weight Φ i p := by
    simp_rw [limitPairing_eq_sum]
    exact integral_finsetSum Finset.univ (fun i _ => hpost i)
  refine ⟨hi, ?_⟩
  simp_rw [hepre, hepost]
  exact tendsto_finsetSum Finset.univ (fun i _ => hw i (weight Φ i) (hweight i))

/-- Actual prelimit incompressibility passes through the axis to the
same measurable drift and trace. The eventual prelimit identity is
consumed on the SAME subsequence used in weak extraction. -/
theorem integral_eq_zero_of_eventual_identity {B W : ℕ → Profile}
    (hB : ∀ n, Continuous (B n)) (hW : ∀ n, Continuous (W n))
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {a : Option Coordinate → (ℝ × LiftSpace) → ℝ}
    (ha : ∀ i, MemLp (a i) 2 (volume.restrict K))
    (hw : ∀ i w, MemLp w 2 (volume.restrict K) →
      Tendsto (fun n => ∫ p in K, observation (B (σ n)) (W (σ n)) i p * w p)
        atTop (𝓝 (∫ p in K, a i p * w p)))
    {Φ : (ℝ × LiftSpace) → ℝ} (hΦ : ContDiff ℝ 1 Φ) (hc : HasCompactSupport Φ)
    (hs : tsupport Φ ⊆ K)
    (hzero : ∀ᶠ n in atTop, (∫ p, prelimitPairing (B n) (W n) Φ p) = 0) :
    Integrable (limitPairing a Φ) volume ∧ (∫ p, limitPairing a Φ p) = 0 := by
  have hp := tendsto_pairing hB hW hK ha hw hΦ hc
  have hcompl (p : ℝ × LiftSpace) (hp : p ∉ K) : p ∉ tsupport Φ := fun hx => hp (hs hx)
  have hpre (n : ℕ) : (∫ p in K, prelimitPairing (B (σ n)) (W (σ n)) Φ p) =
      ∫ p, prelimitPairing (B (σ n)) (W (σ n)) Φ p :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => prelimitPairing_zero (hcompl p hp) _ _)
  have ht0 : Tendsto (fun n => ∫ p in K, prelimitPairing (B (σ n)) (W (σ n)) Φ p)
      atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hσ.tendsto_atTop.eventually hzero] with n hn
    exact (hpre n).trans hn |>.symm
  have he := tendsto_nhds_unique hp.2 ht0
  refine ⟨hp.1.integrable_of_forall_notMem_eq_zero
    (fun p hp => limitPairing_zero (hcompl p hp) a), ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := K) (fun p hp => limitPairing_zero (hcompl p hp) a)]
  exact he

end Mettapedia.FluidDynamics.NavierStokes.CIVRawDriftWeakLimit
