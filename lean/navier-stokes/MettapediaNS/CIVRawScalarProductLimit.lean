import MettapediaNS.CIVRawScalarAxisLimit
import MettapediaNS.CIVScalarProductLimit

/-!
# Products of the actual raw scalar and common weak observations

The same scalar limit is an L2 test on compact sets meeting the axis.
Its strong local convergence pays the error against a bounded weakly
convergent observation. The scalar and observation must use the SAME
subsequence. Actual weak drift/trace extraction and identification of
their derivatives remain separate obligations.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawScalarProductLimit

open Set Filter Function MeasureTheory
open _root_.NavierStokes.AxisymmetricFields (Profile)
open CIVPotentialLift CIVRawScalarSources CIVScalarCompactness CIVRawScalarAxisLimit
open CIVScalarAxisLimit (zeroExtension)
open CIVScalarProductLimit (pairing_of_strong)
open scoped Topology ContDiff NNReal

/-- The existing strong/weak product argument now consumes actual raw
scalars, with only eventual original-field bounds and no global smooth
energy-profile representation. The limiting observation remains joint
with the scalar through its specified common subsequence. -/
theorem tendsto_observation_product_L2 {T : ℝ} {Q : ℕ → Profile}
    (hQ : ∀ n, ContDiff ℝ ∞ (Q n)) {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ}
    (hσ : StrictMono σ)
    (hlim : ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n p => rawLift (Q (σ n)) p.1) q atTop S)
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) (hKT : ∀ p ∈ K, p.1 ≤ T)
    (M C : ℝ≥0) (hq : ∀ᶠ n in atTop, ∀ p ∈ K, |rawLift (Q n) p| ≤ M)
    {a : ℕ → (ℝ × LiftSpace) → ℝ} {b : (ℝ × LiftSpace) → ℝ}
    (ha : ∀ n, AEStronglyMeasurable (a n) (volume.restrict K))
    (hab : ∀ n, ∀ᵐ p ∂volume.restrict K, |a n p| ≤ C)
    (hb : AEStronglyMeasurable b (volume.restrict K))
    (hbb : ∀ᵐ p ∂volume.restrict K, |b p| ≤ C)
    (hweak : ∀ w : (ℝ × LiftSpace) → ℝ, MemLp w 2 (volume.restrict K) →
      Tendsto (fun n => ∫ p in K, w p * a (σ n) p) atTop (𝓝 (∫ p in K, w p * b p))) :
    IntegrableOn (fun p => zeroExtension q p * b p) K ∧
      Tendsto (fun n => ∫ p in K, rawLift (Q (σ n)) p * a (σ n) p)
        atTop (𝓝 (∫ p in K, zeroExtension q p * b p)) := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hmem := memLp_zeroExtension hσ hlim hK hKT M hq
  have hi := hmem.integrable (by norm_num)
  refine ⟨hi.mul_bdd hb (by simpa only [Real.norm_eq_abs] using hbb), ?_⟩
  apply pairing_of_strong C
    (fun n => (rawLift_continuous (hQ (σ n)).continuous).continuousOn.integrableOn_compact hK)
    hi (fun n => ha (σ n)) (fun n => hab (σ n))
  · simpa only [pow_one] using tendsto_integral_pow_error hQ hlim hK hKT M hq 1 (by norm_num)
  · exact hweak (zeroExtension q) hmem

end Mettapedia.FluidDynamics.NavierStokes.CIVRawScalarProductLimit
