module

public import Mettapedia.Computability.ProbabilisticTM

/-!
# Fixed-budget prefix stability

This module retains the conditional diagonal estimates for packed-prefix
experiments. Extra fuel preserves a successful run on a fixed input, and
each bounded event lies inside the existential output event. Changing the
prefix can change the input. The six results requiring stability under
that change take `isWellBehavedPTM M` explicitly.

`ProbabilisticTMBoundary` gives a counterexample to unrestricted diagonal
convergence. `ProbabilisticPrefixExperiment` instead accumulates all the
finite experiments up to each stage.
-/

@[expose] public section

open MeasureTheory Measure Filter
open scoped ENNReal NNReal

namespace Mettapedia.Computability

/-- Extending the prefix preserves every successful run at the same budget. -/
def isWellBehavedPTM (M : PTMIndex) : Prop :=
  ∀ (x : ℕ) (r : CantorSpace) (fuel numBits₁ numBits₂ : ℕ) (k : ℕ),
    numBits₁ ≤ numBits₂ →
    runPTMBounded M x r fuel numBits₁ = some k →
    runPTMBounded M x r fuel numBits₂ = some k

/-- More fuel preserves a successful bounded run. -/
theorem runPTMBounded_mono_fuel (M : PTMIndex) (x : ℕ) (r : CantorSpace) (numBits : ℕ)
    {fuel₁ fuel₂ : ℕ} (h : fuel₁ ≤ fuel₂) {k : ℕ}
    (hr : runPTMBounded M x r fuel₁ numBits = some k) :
    runPTMBounded M x r fuel₂ numBits = some k := by
  unfold runPTMBounded at hr ⊢
  have h_mem : k ∈ Nat.Partrec.Code.evaln fuel₁ M (Nat.pair x (encodeRandomBits r numBits)) := hr
  exact Nat.Partrec.Code.evaln_mono h h_mem

/-- For well-behaved PTMs, more random bits preserve a successful bounded run. -/
theorem runPTMBounded_mono_bits (M : PTMIndex) (hM : isWellBehavedPTM M)
    (x : ℕ) (r : CantorSpace) (fuel : ℕ)
    {numBits₁ numBits₂ : ℕ} (h : numBits₁ ≤ numBits₂) {k : ℕ}
    (hr : runPTMBounded M x r fuel numBits₁ = some k) :
    runPTMBounded M x r fuel numBits₂ = some k :=
  hM x r fuel numBits₁ numBits₂ k h hr

/-- Combined monotonicity for well-behaved PTMs. -/
theorem runPTMBounded_mono (M : PTMIndex) (hM : isWellBehavedPTM M)
    (x : ℕ) (r : CantorSpace)
    {fuel₁ fuel₂ numBits₁ numBits₂ : ℕ} (hf : fuel₁ ≤ fuel₂) (hn : numBits₁ ≤ numBits₂) {k : ℕ}
    (hr : runPTMBounded M x r fuel₁ numBits₁ = some k) :
    runPTMBounded M x r fuel₂ numBits₂ = some k := by
  have h_bits := runPTMBounded_mono_bits M hM x r fuel₁ hn hr
  exact runPTMBounded_mono_fuel M x r numBits₂ hf h_bits

/-- Diagonal bounded output sets are monotone for well-behaved PTMs. -/
theorem boundedOutputProb_mono_diag (M : PTMIndex) (hM : isWellBehavedPTM M) (x : ℕ)
    {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    boundedOutputProb M x n₁ n₁ ≤ boundedOutputProb M x n₂ n₂ := by
  unfold boundedOutputProb
  apply measure_mono
  intro r hr
  simp only [Set.mem_ofPred_eq] at hr ⊢
  exact runPTMBounded_mono M hM x r h h hr

/-- The diagonal bounded sets cover the full output set for well-behaved PTMs. -/
theorem outputOneSet_eq_iUnion (M : PTMIndex) (hM : isWellBehavedPTM M) (x : ℕ) :
    outputOneSet M x = ⋃ n : ℕ, {r : CantorSpace | runPTMBounded M x r n n = some 1} := by
  ext r
  simp only [outputOneSet, PTMHaltsWithOutput, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro hr
    rcases hr with ⟨fuel, numBits, hrun⟩
    refine ⟨max fuel numBits, ?_⟩
    exact runPTMBounded_mono M hM x r (le_max_left _ _) (le_max_right _ _) hrun
  · intro hr
    rcases hr with ⟨n, hrun⟩
    exact ⟨n, n, hrun⟩

/-- Every bounded approximation is below the full output probability. -/
theorem boundedOutputProb_le_outputProb (M : PTMIndex) (x : ℕ) (fuel numBits : ℕ) :
    boundedOutputProb M x fuel numBits ≤ outputProb M x := by
  unfold boundedOutputProb outputProb
  apply measure_mono
  intro r hr
  exact ⟨fuel, numBits, hr⟩

/-- The diagonal converges to the existential event measure under prefix stability. -/
theorem boundedOutputProb_tendsto (M : PTMIndex) (x : ℕ) (hM : isWellBehavedPTM M) :
    Filter.Tendsto (fun n => boundedOutputProb M x n n) Filter.atTop
      (nhds (outputProb M x)) := by
  unfold outputProb boundedOutputProb
  rw [outputOneSet_eq_iUnion M hM x]
  have h_mono : Monotone (fun n : ℕ => {r : CantorSpace | runPTMBounded M x r n n = some 1}) := by
    intro n₁ n₂ h r hr
    simp only [Set.mem_ofPred_eq] at hr ⊢
    exact runPTMBounded_mono M hM x r h h hr
  exact tendsto_measure_iUnion_atTop h_mono

/-- Under prefix stability the diagonal gives a monotone sequence of measures
converging from below. The statement concerns the existence of this sequence
of extended nonnegative reals. -/
theorem outputProb_limit_computable_below (M : PTMIndex) (x : ℕ) (hM : isWellBehavedPTM M) :
    ∃ f : ℕ → ℝ≥0∞, (∀ n, f n ≤ outputProb M x) ∧
                    Monotone f ∧
                    Filter.Tendsto f Filter.atTop
                      (nhds (outputProb M x)) := by
  refine ⟨fun n => boundedOutputProb M x n n, ?_, ?_, ?_⟩
  · intro n
    exact boundedOutputProb_le_outputProb M x n n
  · intro n₁ n₂ h
    exact boundedOutputProb_mono_diag M hM x h
  · exact boundedOutputProb_tendsto M x hM

end Mettapedia.Computability
