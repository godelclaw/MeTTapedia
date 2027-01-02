import Mettapedia.QuantumTheory.YangMills.WilsonFlatGaussianSources
import Mettapedia.ProbabilityTheory.GaussianSourceTrace

/-!
# Covariance-trace prices for the Wilson reference source

The source covariance uses the complete generated Schur precision and the
next soft-block derivative at the same flat background. No bare-Maxwell
replacement or scalar stiffness substitution is made.

The trace-sensitive estimate can be combined with the existing row-count
bound. At the fixed source calibration its entropy is at most
`6 * localHistoryCoercivity 4 * card T`, with constants before volume,
finer depth, reference index, inverse coupling and flat background.

These are exact Gaussian reference estimates. Transferring them to a curved
generated Haar law still requires its nonlinear comparison, regional
normalizers and bad-field interfaces.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 1000000
noncomputable section

open MeasureTheory
open scoped Classical Quaternion InnerProductSpace Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonFlatGaussianSourceTrace

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock
  SU2WilsonAveragedRooted WilsonFlatGaussianSources WilsonKineticReference
  WilsonBlockGauge WilsonFlatKineticElimination
open WilsonKineticResponse (sourceRate sourceRate_pos energyUpper energyUpper_pos)
open Mettapedia.ProbabilityTheory GaussianSourceTrace

private lemma law_eq_rows (n j : ℕ) (α δ β : ℝ) (V : Field n) :
    law n j α δ β V = GaussianRealRows.law (rawRows n j α δ V) β := by
  unfold law
  congr! 8

/-- Effective source count at the full generated flat conditional precision. -/
def referenceLeverage (n j k : ℕ) (α δ : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) : ℝ :=
  leverage (GaussianRealRows.gram (rawRows n j α δ V))
    (GaussianRealRows.rows (scaledReferenceRows n k V T))

theorem referenceLeverage_bounds {α δ : ℝ} (hα : 4 ≤ α) (hδ : 4 ≤ δ)
    (n j k : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    0 ≤ referenceLeverage n j k α δ V T ∧
      referenceLeverage n j k α δ V T ≤ 9 * T.card := by
  have hg : 0 < 4 * SU2WilsonAveragedStiffness.uniformConditionalRate 4 := by
    positivity [SU2WilsonAveragedStiffness.uniformConditionalRate_pos (by norm_num : (0 : ℝ) < 4)]
  have h := leverage_bounds (GaussianRealRows.gram (rawRows n j α δ V))
    (GaussianRealRows.rows (scaledReferenceRows n k V T))
    (GaussianRealRows.gram_posDef _ hg (rawRows_gap hα hδ n j V hV))
    (GaussianRealRows.rows_domination _ _ (scaledReferenceRows_domination hα hδ n j k V hV T))
  simpa only [referenceLeverage, referenceIndex_card, Nat.cast_mul, Nat.cast_ofNat] using h

/-- The full inverse precision remains inside the price; all constants are volume independent. -/
theorem reference_entropy_trace {α δ β t : ℝ} (hα : 4 ≤ α) (hδ : 4 ≤ δ)
    (hβ : 0 < β) (ht0 : 0 ≤ t) (ht : t ≤ sourceRate) (n j k : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    Real.log (∫ x, Real.exp ((t * β / 2) *
        referenceMass k (referenceLift V) T (rootJet n (coordinates n x))) ∂law n j α δ β V) ≤
      sourceParameter t / (2 * (1 - sourceParameter t)) * referenceLeverage n j k α δ V T := by
  rw [law_eq_rows]
  unfold referenceLeverage
  have hg : 0 < 4 * SU2WilsonAveragedStiffness.uniformConditionalRate 4 := by
    positivity [SU2WilsonAveragedStiffness.uniformConditionalRate_pos (by norm_num : (0 : ℝ) < 4)]
  have h := rows_entropy (rawRows n j α δ V) (scaledReferenceRows n k V T)
    hg hβ (sourceParameter_nonneg ht0) (sourceParameter_lt_one ht)
    (rawRows_gap hα hδ n j V hV) (scaledReferenceRows_domination hα hδ n j k V hV T)
  have hf : (fun x : CoordinateIndex n → ℝ => Real.exp ((sourceParameter t * β / 2) *
      ∑ i, (scaledReferenceRows n k V T x i) ^ 2)) =
      (fun x : CoordinateIndex n → ℝ => Real.exp ((t * β / 2) *
        referenceMass k (referenceLift V) T (rootJet n (coordinates n x)))) := by
    funext x
    exact congrArg Real.exp (source_exponent n k β t V T x)
  have he := congrArg (fun f : (CoordinateIndex n → ℝ) → ℝ =>
    ∫ x, f x ∂GaussianRealRows.law (rawRows n j α δ V) β) hf
  calc
    _ = Real.log (∫ x, Real.exp ((sourceParameter t * β / 2) *
        ∑ i, (scaledReferenceRows n k V T x i) ^ 2)
        ∂GaussianRealRows.law (rawRows n j α δ V) β) := congrArg Real.log he.symm
    _ ≤ _ := h.2

/-- Keep the better of the existing and covariance-sensitive bounds. -/
theorem reference_entropy_adaptive {α δ β t : ℝ} (hα : 4 ≤ α) (hδ : 4 ≤ δ)
    (hβ : 0 < β) (ht0 : 0 ≤ t) (ht : t ≤ sourceRate) (n j k : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    Real.log (∫ x, Real.exp ((t * β / 2) *
        referenceMass k (referenceLift V) T (rootJet n (coordinates n x))) ∂law n j α δ β V) ≤
      min ((6 : ℝ) * T.card)
        (sourceParameter t / (2 * (1 - sourceParameter t)) * referenceLeverage n j k α δ V T) :=
  le_min (reference_entropy hα hδ hβ ht0 ht n j k V hV T).2
    (reference_entropy_trace hα hδ hβ ht0 ht n j k V hV T)

attribute [local irreducible] SU2WilsonAveragedStability.localHistoryCoercivity in
/-- Retaining the existing small classical coefficient sharpens the uniform entropy price. -/
theorem reference_entropy_classical {α δ β t : ℝ} (hα : 4 ≤ α) (hδ : 4 ≤ δ)
    (hβ : 0 < β) (ht0 : 0 ≤ t) (ht : t ≤ sourceRate) (n j k : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    0 ≤ Real.log (∫ x, Real.exp ((t * β / 2) *
        referenceMass k (referenceLift V) T (rootJet n (coordinates n x))) ∂law n j α δ β V) ∧
    Real.log (∫ x, Real.exp ((t * β / 2) *
        referenceMass k (referenceLift V) T (rootJet n (coordinates n x))) ∂law n j α δ β V) ≤
      6 * SU2WilsonAveragedStability.localHistoryCoercivity 4 * T.card := by
  let κ := SU2WilsonAveragedStability.localHistoryCoercivity 4
  have hk : 0 < κ := SU2WilsonAveragedStability.localHistoryCoercivity_pos (by norm_num)
  have hu : sourceParameter t ≤ 9 * κ / 16 := by
    have h := mul_le_mul_of_nonneg_right ht energyUpper_pos.le
    have hc := WilsonKineticResponse.sourceRate_mul_upper
    dsimp only [sourceParameter, κ]
    nlinarith
  have hp : (7 / 16 : ℝ) ≤ 1 - sourceParameter t := by
    linarith only [sourceParameter_le ht]
  have hd : 0 < 2 * (1 - sourceParameter t) := by linarith only [hp]
  have hc : sourceParameter t / (2 * (1 - sourceParameter t)) ≤ 9 * κ / 14 := by
    apply (div_le_iff₀ hd).mpr
    have h := mul_le_mul_of_nonneg_left hp (show 0 ≤ 9 * κ / 7 by positivity)
    nlinarith only [hu, h]
  have hv := referenceLeverage_bounds hα hδ n j k V hV T
  refine ⟨(reference_entropy hα hδ hβ ht0 ht n j k V hV T).1, ?_⟩
  calc
    _ ≤ sourceParameter t / (2 * (1 - sourceParameter t)) * referenceLeverage n j k α δ V T :=
      reference_entropy_trace hα hδ hβ ht0 ht n j k V hV T
    _ ≤ (9 * κ / 14) * referenceLeverage n j k α δ V T :=
      mul_le_mul_of_nonneg_right hc hv.1
    _ ≤ (9 * κ / 14) * (9 * T.card) :=
      mul_le_mul_of_nonneg_left hv.2 (by positivity)
    _ ≤ 6 * κ * T.card := by
      nlinarith [mul_nonneg hk.le (Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card)]

end Mettapedia.QuantumTheory.YangMills.WilsonFlatGaussianSourceTrace
