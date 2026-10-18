import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Sequences

/-!
# Compatible weak limits of countably many bounded fields

The CIV compactness argument needs one subsequence for the drift, all its
spatial derivatives and a countable family of compact space-time regions.
Sequential Banach--Alaoglu and the Riesz representation theorem provide
actual Hilbert-space limits on one common subsequence. The L2 consumer
retains the underlying measurable fields and their integral pairings.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVWeakCompactness

open Set Function Filter MeasureTheory
open scoped Topology NNReal

/-- A single subsequence works for a countable family of bounded sequences
in separable real Hilbert spaces. In particular the spaces may correspond
to different compact regions, rather than just different components. -/
theorem exists_common_hilbert_subsequence {ι : Type*} [Countable ι]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℝ (H i)] [∀ i, CompleteSpace (H i)]
    [∀ i, TopologicalSpace.SeparableSpace (H i)]
    (u : ∀ i, ℕ → H i) (R : ι → ℝ) (hb : ∀ i n, ‖u i n‖ ≤ R i) :
    ∃ v : ∀ i, H i, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ i, ‖v i‖ ≤ R i) ∧
      ∀ i w, Tendsto (fun n => inner ℝ (u i (σ n)) w) atTop (𝓝 (inner ℝ (v i) w)) := by
  let K (i : ι) : Set (WeakDual ℝ (H i)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (R i)
  have hc (i : ι) : IsCompact (K i) := WeakDual.isCompact_closedBall 0 (R i)
  let (i : ι) : CompactSpace (K i) := isCompact_iff_compactSpace.mp (hc i)
  let (i : ι) : TopologicalSpace.MetrizableSpace (K i) :=
    WeakDual.metrizable_of_isCompact ℝ (H i) (K i) (hc i)
  let f (n : ℕ) (i : ι) : K i :=
    ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (H i) (u i n)), by
      simpa [K, Metric.mem_closedBall, dist_zero_right] using hb i n⟩
  obtain ⟨g, σ, hσ, hlim⟩ := CompactSpace.tendsto_subseq f
  let v (i : ι) : H i := (InnerProductSpace.toDual ℝ (H i)).symm
    (WeakDual.toStrongDual (g i).1)
  refine ⟨v, σ, hσ, ?_, ?_⟩
  · intro i
    have hi : WeakDual.toStrongDual (g i).1 ∈ Metric.closedBall 0 (R i) := (g i).2
    rw [Metric.mem_closedBall, dist_zero_right] at hi
    simpa only [v, LinearIsometryEquiv.norm_map] using hi
  · intro i w
    have hp := ((WeakDual.eval_continuous w).comp
      (continuous_subtype_val.comp (continuous_apply i))).tendsto g |>.comp hlim
    simpa [f, v, Function.comp_def, InnerProductSpace.toDual_apply_apply] using hp

/-- Countably many uniformly bounded measurable scalar fields have actual
L2 weak limits on one subsequence. Measures may vary with the index. This
asserts convergence against L2 tests, not yet against all L1 tests. -/
theorem exists_common_L2_subsequence {ι X : Type*} [Countable ι] [MeasurableSpace X]
    (μ : ι → Measure X) [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsSeparable (μ i)]
    (u : ι → ℕ → X → ℝ) (C : ι → ℝ≥0)
    (hm : ∀ i n, AEStronglyMeasurable (u i n) (μ i))
    (hb : ∀ i n, ∀ᵐ x ∂μ i, |u i n x| ≤ C i) :
    ∃ v : ι → X → ℝ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ i, MemLp (v i) 2 (μ i)) ∧
      ∀ i w, MemLp w 2 (μ i) →
        Tendsto (fun n => ∫ x, u i (σ n) x * w x ∂μ i) atTop
          (𝓝 (∫ x, v i x * w x ∂μ i)) := by
  have hu (i : ι) (n : ℕ) : MemLp (u i n) 2 (μ i) :=
    MemLp.of_bound (hm i n) (C i) (by simpa only [Real.norm_eq_abs] using hb i n)
  let U (i : ι) (n : ℕ) : Lp ℝ 2 (μ i) := (hu i n).toLp (u i n)
  let Z (i : ι) : Lp ℝ 2 (μ i) :=
    (memLp_const (p := 2) (μ := μ i) (C i : ℝ)).toLp (fun _ => (C i : ℝ))
  have hnorm (i : ι) (n : ℕ) : ‖U i n‖ ≤ ‖Z i‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(hu i n).coeFn_toLp,
      (memLp_const (p := 2) (μ := μ i) (C i : ℝ)).coeFn_toLp,
      hb i n] with x hx hz hbx
    simpa only [U, Z, hx, hz, Real.norm_eq_abs, abs_of_nonneg (C i).coe_nonneg] using hbx
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let (i : ι) : TopologicalSpace.SeparableSpace (Lp ℝ 2 (μ i)) := inferInstance
  obtain ⟨v, σ, hσ, _, hlim⟩ := exists_common_hilbert_subsequence U (fun i => ‖Z i‖) hnorm
  refine ⟨fun i => v i, σ, hσ, fun i => Lp.memLp (v i), ?_⟩
  intro i w hw
  have hp := hlim i (hw.toLp w)
  have he (n : ℕ) : inner ℝ (U i (σ n)) (hw.toLp w) =
      ∫ x, u i (σ n) x * w x ∂μ i := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hu i (σ n)).coeFn_toLp, hw.coeFn_toLp] with x hx hwx
    simp [U, hx, hwx, mul_comm]
  have hev : inner ℝ (v i) (hw.toLp w) = ∫ x, v i x * w x ∂μ i := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp] with x hx
    simp [hx, mul_comm]
  simpa only [he, hev] using hp

end Mettapedia.FluidDynamics.NavierStokes.CIVWeakCompactness
