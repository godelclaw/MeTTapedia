import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Projections after the last exit from exceptional events

Use decreasing information along a finite history. In a Markov chain the
information at a given step can be the entire future from that step.
On a last exit event the initial observable can then be replaced by its
current prediction, even when the states themselves generate incomparable
sigma algebras. Joint probabilities of the remaining exceptional events
control the cost of the different exit times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped ENNReal

namespace Mettapedia.ProbabilityTheory.LastExit

variable {Ω E : Type*} {D : ℕ → Set Ω} {i n : ℕ}

/-- Every test from index i through n-1 is exceptional. -/
def run (D : ℕ → Set Ω) (i n : ℕ) : Set Ω := ⋂ j ∈ Set.Ico i n, D j

/-- The last nonexceptional test has index i, for i less than n. -/
def last (D : ℕ → Set Ω) (i n : ℕ) : Set Ω := run D (i+1) n \ D i

lemma mem_run {x : Ω} : x ∈ run D i n ↔ ∀ j, i ≤ j → j < n → x ∈ D j := by
  simp [run, Set.mem_Ico]

lemma split_run [NormedAddCommGroup E] (f : Ω → E) (D : ℕ → Set Ω) (hi : i < n) :
    (run D (i+1) n).indicator f =
      (run D i n).indicator f + (last D i n).indicator f := by
  ext x
  have he : x ∈ run D i n ↔ x ∈ run D (i+1) n ∧ x ∈ D i := by
    simp only [mem_run]
    refine ⟨fun h => ⟨fun j hj => h j (by omega), h i le_rfl hi⟩, ?_⟩
    rintro ⟨h, hx⟩ j hj hjn
    rcases hj.eq_or_lt with rfl | hj'
    · exact hx
    · exact h j hj' hjn
  by_cases ht : x ∈ run D (i+1) n <;> by_cases hd : x ∈ D i <;>
    simp [last, Set.indicator, he, ht, hd]

variable {F : ℕ → MeasurableSpace Ω} {G : MeasurableSpace Ω}

/-- At index i all later tests are known. -/
lemma measurable_run (ha : Antitone F) (hD : ∀ i < n, MeasurableSet[F i] (D i))
    (i : ℕ) : MeasurableSet[F i] (run D i n) := by
  apply MeasurableSet.biInter (Set.to_countable _)
  intro j hj
  exact ha hj.1 _ (hD j hj.2)

lemma measurable_last (ha : Antitone F) (hD : ∀ i < n, MeasurableSet[F i] (D i))
    (hi : i < n) : MeasurableSet[F i] (last D i n) :=
  (ha (Nat.le_succ i) _ (measurable_run ha hD (i+1))).diff (hD i hi)

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : Ω → E}

/-- Conditional expectation on the terminal information splits by the last
exit, with a separate term when no exit takes place. -/
theorem projection (ha : Antitone F) (hF : ∀ i, F i ≤ mΩ)
    (hG : ∀ i < n, G ≤ F i) (hD : ∀ i < n, MeasurableSet[F i] (D i))
    (hf : Integrable f μ) :
    μ[f | G] =ᵐ[μ] μ[(run D 0 n).indicator f | G] +
      ∑ i ∈ range n, μ[(last D i n).indicator μ[f | F i] | G] := by
  suffices ∀ k ≤ n, μ[(run D k n).indicator f | G] =ᵐ[μ]
      μ[(run D 0 n).indicator f | G] +
        ∑ i ∈ range k, μ[(last D i n).indicator μ[f | F i] | G] by
    simpa [run] using this n le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := hF k _ (measurable_run ha hD k)
    have hl := measurable_last ha hD (show k < n from hk)
    rw [split_run f D (show k < n from hk), sum_range_succ, ← add_assoc]
    refine (condExp_add (hf.indicator ht) (hf.indicator (hF k _ hl)) G).trans ?_
    refine (ih (by omega)).add ?_
    exact (condExp_condExp_of_le (hG k hk) (hF k)).symm.trans
      (condExp_congr_ae (condExp_indicator hf hl))


variable {p : ℝ≥0∞}

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma indicator_bound (hp : 1 ≤ p) (ht : p ≠ ∞)
    {A : ℝ} (hA : 0 ≤ A) {S T : Set Ω} (hs : MeasurableSet S) (hts : T ⊆ S)
    (hf : MemLp (T.indicator f) p μ) {e : Ω → ℝ} (he : MemLp e p μ)
    (hb : ∀ᵐ x ∂μ, x ∈ T → ‖f x‖ ≤ A + |e x|) :
    lpNorm (T.indicator f) p μ ≤ A * (μ.real S) ^ (1 / p.toReal) + lpNorm e p μ := by
  let g := S.indicator (fun _ => A)
  have hg : MemLp g p μ := (memLp_const A).indicator hs
  have hn : lpNorm g p μ = A * (μ.real S) ^ (1 / p.toReal) := by
    rw [← toReal_eLpNorm hg.1, eLpNorm_indicator_const hs (by positivity) ht,
      ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_enorm, Real.norm_of_nonneg hA]
    rfl
  have h : ∀ᵐ x ∂μ, ‖T.indicator f x‖ ≤ (g + (fun x => ‖e x‖)) x := by
    filter_upwards [hb] with x hx
    by_cases hxt : x ∈ T
    · simpa only [Pi.add_apply, g, Set.indicator_of_mem hxt,
        Set.indicator_of_mem (hts hxt), Real.norm_eq_abs] using hx hxt
    · rw [Set.indicator_of_notMem hxt, norm_zero, Pi.add_apply]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => hA) _) (norm_nonneg _)
  have hm := hg.add he.norm
  calc
    _ ≤ lpNorm (g + (fun x => ‖e x‖)) p μ := by
      rw [← toReal_eLpNorm hf.1, ← toReal_eLpNorm hm.1]
      exact ENNReal.toReal_mono hm.2.ne (eLpNorm_mono_ae_real h)
    _ ≤ _ := by
      refine (lpNorm_add_le hg hp).trans ?_
      rw [hn, ← toReal_eLpNorm he.norm.1, eLpNorm_norm, toReal_eLpNorm he.1]

/-- Joint exceptional probabilities suffice, with no bound on a reverse
conditional probability. The approximation errors can have arbitrary
dependence on the tests and on one another. -/
theorem lpNorm_projection (ha : Antitone F) (hF : ∀ i, F i ≤ mΩ)
    (hG : ∀ i < n, G ≤ F i) (hD : ∀ i < n, MeasurableSet[F i] (D i))
    (hp : 1 ≤ p) (ht : p ≠ ∞) (hf : MemLp f p μ)
    {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ᵐ x ∂μ, ‖f x‖ ≤ B)
    {A : ℕ → ℝ} (hA : ∀ i < n, 0 ≤ A i)
    {e : ℕ → Ω → ℝ} (he : ∀ i < n, MemLp (e i) p μ)
    (hb : ∀ i < n, ∀ᵐ x ∂μ, x ∉ D i → ‖μ[f | F i] x‖ ≤ A i + |e i x|) :
    lpNorm μ[f | G] p μ ≤ B * (μ.real (run D 0 n)) ^ (1 / p.toReal) +
        ∑ i ∈ range n, (A i * (μ.real (run D (i+1) n)) ^ (1 / p.toReal) +
          lpNorm (e i) p μ) := by
  have h0 := hf.indicator (hF 0 _ (measurable_run ha hD 0))
  have hi (i) (h : i ∈ range n) :
      MemLp ((last D i n).indicator μ[f | F i]) p μ :=
    (hf.condExp hp).indicator (hF i _ (measurable_last ha hD (mem_range.mp h)))
  have heq := projection ha hF hG hD (hf.integrable hp)
  rw [← toReal_eLpNorm (hf.condExp (m := G) hp).1, eLpNorm_congr_ae heq,
    toReal_eLpNorm ((hf.condExp (m := G) hp).1.congr heq)]
  refine (lpNorm_add_le (h0.condExp hp) hp).trans (add_le_add ?_ ?_)
  · refine (h0.lpNorm_condExp_le_lpNorm hp).trans ?_
    have h := indicator_bound hp ht hB (hF 0 _ (measurable_run ha hD 0))
      Set.Subset.rfl h0 (memLp_const (0 : ℝ)) (by
        filter_upwards [hfB] with x hx using fun _ => by simpa using hx)
    simpa using h
  · refine (lpNorm_sum_le (fun i h => (hi i h).condExp hp) hp).trans (sum_le_sum ?_)
    intro i h
    have hu := mem_range.mp h
    refine ((hi i h).lpNorm_condExp_le_lpNorm hp).trans (indicator_bound hp ht (hA i hu)
      (hF (i+1) _ (measurable_run ha hD (i+1))) Set.sdiff_subset (hi i h) (he i hu) ?_)
    filter_upwards [hb i hu] with x hx using fun hx' => hx hx'.2
private lemma geometric_sum {z t : ℝ} (ht : 0 ≤ t) (hz : 2 * t ≤ z) (n : ℕ) :
    ∑ i ∈ range (n+1), z ^ i * t ^ (n - i) ≤ 2 * z ^ n := by
  have hz' : 0 ≤ z := by linarith
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have eq : ∑ i ∈ range (n+1), z ^ i * t ^ (n+1-i) =
        (∑ i ∈ range (n+1), z ^ i * t ^ (n-i)) * t := by
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [show n+1-i = n-i+1 by omega, pow_succ, mul_assoc]
    rw [eq, pow_succ]
    have a := mul_le_mul_of_nonneg_right ih ht
    have b := mul_le_mul_of_nonneg_right hz (pow_nonneg hz' n)
    linarith

/-- For n+1 tests, geometric decay at rate z is preserved if the probability
of a run, raised to 1/p, decays at rate at most z/2. Only terminal runs
are tested. The last term records the actual errors of approximation. -/
theorem geometric (ha : Antitone F) (hF : ∀ i, F i ≤ mΩ)
    (hG : ∀ i ≤ n, G ≤ F i) (hD : ∀ i ≤ n, MeasurableSet[F i] (D i))
    (hp : 1 ≤ p) (htop : p ≠ ∞) (hf : MemLp f p μ)
    {A B z t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : 0 ≤ t) (hz : 2 * t ≤ z) (hfB : ∀ᵐ x ∂μ, ‖f x‖ ≤ B)
    (hr : ∀ i ≤ n+1, (μ.real (run D i (n+1))) ^ (1 / p.toReal) ≤ t ^ (n+1-i))
    {e : ℕ → Ω → ℝ} (he : ∀ i ≤ n, MemLp (e i) p μ)
    (hb : ∀ i ≤ n, ∀ᵐ x ∂μ, x ∉ D i → ‖μ[f | F i] x‖ ≤ A * z ^ i + |e i x|) :
    lpNorm μ[f | G] p μ ≤ (B * t + 2 * A) * z ^ n +
      ∑ i ∈ range (n+1), lpNorm (e i) p μ := by
  have hz' : 0 ≤ z := by linarith
  refine (lpNorm_projection (n := n+1) (D := D) (A := fun i => A * z ^ i) (e := e)
    ha hF (fun i hi => hG i (by omega)) (fun i hi => hD i (by omega))
    hp htop hf hB hfB (fun _ _ => by positivity) (fun i hi => he i (by omega))
    (fun i hi => hb i (by omega))).trans ?_
  rw [sum_add_distrib, ← add_assoc, add_mul]
  refine add_le_add_left (add_le_add ?_ ?_) _
  · have h := hr 0 (Nat.zero_le _)
    rw [Nat.sub_zero, pow_succ'] at h
    have htz : t ≤ z := by linarith
    exact (mul_le_mul_of_nonneg_left h hB).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htz n) (by positivity))
  · calc
      _ ≤ ∑ i ∈ range (n+1), A * (z ^ i * t ^ (n - i)) := by
        refine sum_le_sum fun i hi => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (by
          simpa using hr (i+1) (by have := mem_range.mp hi; omega)) (by positivity)
      _ ≤ _ := by
        rw [← mul_sum, mul_comm 2 A, mul_assoc]
        exact mul_le_mul_of_nonneg_left (geometric_sum ht hz n) hA

end Mettapedia.ProbabilityTheory.LastExit
