import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Uniform quadrature on a periodic unit cube

The mesh has `n + 3` points in each coordinate. Uniform grid sums converge
for bounded almost-everywhere continuous functions. Momentum indices and
their negation are retained explicitly, including the zero mode.
-/

set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory Topology UnitAddTorus
namespace Mettapedia.Analysis.PeriodicQuadrature

open BoxIntegral

/-- The real unit cube, with the half-open convention used by box integration. -/
def unitBox (ι : Type*) : Box ι := ⟨0, 1, fun _ => by norm_num⟩

theorem unitBox_integralVertices (ι : Type*) : hasIntegralVertices (unitBox ι) :=
  ⟨0, 1, fun _ => by simp [unitBox], fun _ => by simp [unitBox]⟩

variable {ι : Type*} [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Uniform Riemann sums with mesh `1/(n+3)`. -/
def gridSum (n : ℕ) (f : (ι → ℝ) → V) : V :=
  integralSum f (BoxAdditiveMap.toSMul (Measure.toBoxAdditive volume))
    (unitPartition.prepartition (n + 3) (unitBox ι))

/-- Bounded almost-everywhere continuous functions have convergent uniform grid sums. -/
theorem tendsto_gridSum {f : (ι → ℝ) → V}
    (hb : ∃ C : ℝ, ∀ x ∈ (unitBox ι).Icc, ‖f x‖ ≤ C)
    (hc : ∀ᵐ x ∂volume, ContinuousAt f x) :
    Tendsto (fun n => gridSum n f) atTop (𝓝 (∫ x in (unitBox ι : Set (ι → ℝ)), f x)) := by
  have hi := AEContinuous.hasBoxIntegral (volume : Measure (ι → ℝ)) hb hc IntegrationParams.Riemann
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨r, hr₁, hr₂⟩ := (hasIntegral_iff.mp hi) (ε / 2) (half_pos hε)
  refine ⟨⌈(r 0 0 : ℝ)⁻¹⌉₊, fun n hn => lt_of_le_of_lt ?_ (half_lt_self_iff.mpr hε)⟩
  apply hr₂ 0 _ _ (unitPartition.prepartition_isPartition (n + 3) (unitBox_integralVertices ι))
  refine ⟨?_, fun _ => ?_, fun h => ?_, fun h => ?_⟩
  · rw [show r 0 = fun _ => r 0 0 from funext_iff.mpr (hr₁ 0 rfl)]
    apply unitPartition.prepartition_isSubordinate (n + 3) (unitBox ι)
    rw [Nat.cast_add, Nat.cast_ofNat, one_div,
      inv_le_comm₀ (by positivity : (0 : ℝ) < n + 3) (r 0 0).prop]
    have hn' : (⌈(r 0 0 : ℝ)⁻¹⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Nat.le_ceil ((r 0 0 : ℝ)⁻¹)]
  · exact unitPartition.prepartition_isHenstock _ _
  · simp only [IntegrationParams.Riemann, Bool.false_eq_true] at h
  · simp only [IntegrationParams.Riemann, Bool.false_eq_true] at h

/-- Integer momentum indices of the uniform partition. -/
abbrev Mode (ι : Type*) [Fintype ι] (n : ℕ) :=
  {ν : ι → ℤ // ν ∈ unitPartition.admissibleIndex (n + 3) (unitBox ι)}

theorem mem_mode_iff (n : ℕ) (ν : ι → ℤ) :
    ν ∈ unitPartition.admissibleIndex (n + 3) (unitBox ι) ↔
      ∀ i, 0 ≤ ν i ∧ ν i ≤ (n : ℤ) + 2 := by
  simp only [unitPartition.mem_admissibleIndex_iff, Box.le_iff_bounds,
    unitPartition.box_lower, unitPartition.box_upper, unitBox, Pi.le_def,
    Pi.zero_apply, Pi.one_apply, ← forall_and]
  have hp : (0 : ℝ) < (n + 3 : ℕ) := by positivity
  simp only [le_div_iff₀ hp, div_le_iff₀ hp, zero_mul, one_mul]
  push_cast
  norm_cast
  exact forall_congr' fun i => by omega

/-- Negation permutes the right-endpoint momentum grid, fixing its zero mode. -/
def negMode {n : ℕ} (p : Mode ι n) : Mode ι n :=
  ⟨fun i => if p.val i = (n : ℤ) + 2 then p.val i else (n : ℤ) + 1 - p.val i,
    (mem_mode_iff n _).mpr fun i => by
      have hi := (mem_mode_iff n p.val).mp p.property i
      split_ifs <;> omega⟩

theorem negMode_involutive (n : ℕ) : Function.Involutive (@negMode ι _ n) := by
  intro p
  apply Subtype.ext
  funext i
  have hi := (mem_mode_iff n p.val).mp p.property i
  simp only [negMode]
  split_ifs <;> omega

def negModeEquiv (n : ℕ) : Mode ι n ≃ Mode ι n :=
  ⟨negMode, negMode, negMode_involutive n, negMode_involutive n⟩

/-- Momentum representatives `(ν+1)/(n+3)`, with `0 ≤ νᵢ < n+3`. -/
def momentum (n : ℕ) (p : Mode ι n) : UnitAddTorus ι :=
  fun i => (unitPartition.tag (n + 3) p.val i : UnitAddCircle)

theorem momentum_negMode {n : ℕ} (p : Mode ι n) : momentum n (negMode p) = -momentum n p := by
  funext i
  have hp : (n + 3 : ℝ) ≠ 0 := by positivity
  have hone : ((1 : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨1, by simp⟩
  simp only [momentum, unitPartition.tag_apply, negMode, Pi.neg_apply]
  split_ifs with hi
  · rw [hi]
    push_cast
    have he : ((n : ℝ) + 2 + 1) / (n + 3) = 1 := by field_simp; ring
    rw [he]
    simp [hone]
  · push_cast
    have he : ((n : ℝ) + 1 - (p.val i : ℝ) + 1) / (n + 3) =
        1 - ((p.val i : ℝ) + 1) / (n + 3) := by field_simp; ring
    rw [he, AddCircle.coe_sub]
    simp [hone]

omit [CompleteSpace V] in
theorem gridSum_eq (n : ℕ) (f : (ι → ℝ) → V) :
    gridSum n f = ((1 : ℝ) / (n + 3 : ℝ) ^ Fintype.card ι) •
      ∑ p : Mode ι n, f (unitPartition.tag (n + 3) p.val) := by
  classical
  unfold gridSum integralSum
  change (∑ J ∈ (unitPartition.admissibleIndex (n + 3) (unitBox ι)).image
      (unitPartition.box (n + 3)), _) = _
  rw [sum_image]
  · rw [← Finset.sum_coe_sort, Finset.smul_sum]
    apply sum_congr rfl
    intro p _
    rw [unitPartition.prepartition_tag _ p.property]
    simp only [BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply,
      measureReal_def, unitPartition.volume_box, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_natCast]
    norm_cast
  · exact fun _ _ _ _ h => unitPartition.box_injective _ h

end Mettapedia.Analysis.PeriodicQuadrature
