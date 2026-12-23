import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Kernel.Posterior

/-!
# Relative entropy of successive resampling steps

For Markov kernels with countably generated target the conditional divergence is
measurable. Integrating it gives the increase in relative entropy of the full
record, even for kernels that need not be mutually absolutely continuous. This
lets one charge a local approximation in the distribution of the exact input.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace Mettapedia.ProbabilityTheory.KernelEntropy

section Kernels

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (κ η : Kernel X Y) [IsFiniteKernel κ] [IsFiniteKernel η]

private def cost (x : X) (y : Y) : ℝ≥0∞ :=
  ENNReal.ofReal (klFun (κ.rnDeriv η x y).toReal)

omit [IsFiniteKernel κ] [IsFiniteKernel η] in
private lemma measurable_cost : Measurable (Function.uncurry (cost κ η)) :=
  (continuous_klFun.measurable.comp (κ.measurable_rnDeriv η).ennreal_toReal).ennreal_ofReal

private lemma cost_eq {x : X} (hx : κ x ≪ η x) :
    klDiv (κ x) (η x) = ∫⁻ y, cost κ η x y ∂η x := by
  rw [klDiv_eq_lintegral_klFun_of_ac hx]
  apply lintegral_congr_ae
  filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)] with y hy
  simp only [cost, hy]

/-- Jointly measurable kernel derivatives allow the value infinity on singular inputs. -/
theorem measurable_kl : Measurable fun x => klDiv (κ x) (η x) := by
  classical
  have he (x : X) : klDiv (κ x) (η x) =
      if κ x ≪ η x then ∫⁻ y, cost κ η x y ∂η x else ∞ := by
    split
    · exact cost_eq κ η ‹_›
    · exact klDiv_of_not_ac ‹_›
  simp_rw [he]
  exact Measurable.ite (κ.measurableSet_absolutelyContinuous η)
    ((measurable_cost κ η).lintegral_kernel_prod_right (κ := η)) measurable_const

/-- Relative entropy of two conditional samplers with a common input law. -/
theorem common_input (μ : Measure X) [IsFiniteMeasure μ] :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
  by_cases h : μ ⊗ₘ κ ≪ μ ⊗ₘ η
  · rw [klDiv_eq_lintegral_klFun_of_ac h]
    calc
      _ = ∫⁻ p, Function.uncurry (cost κ η) p ∂(μ ⊗ₘ η) := by
        apply lintegral_congr_ae
        filter_upwards [rnDeriv_measure_compProd_right μ κ η] with p hp
        simp only [hp, Function.uncurry, cost]
      _ = _ := by
        rw [Measure.lintegral_compProd (measurable_cost κ η)]
        exact lintegral_congr_ae (h.kernel_of_compProd.mono fun x hx => (cost_eq κ η hx).symm)
  rw [klDiv_of_not_ac h]
  symm
  by_contra hn
  apply h
  apply Measure.absolutelyContinuous_compProd_right_iff.mpr
  filter_upwards [ae_lt_top (measurable_kl κ η) hn] with x hx
  exact (klDiv_ne_top_iff.mp hx.ne).1

end Kernels

section Chain

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]

/-- Chain rule with an explicit conditional integral under the first input law. -/
theorem chain : klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) =
    klDiv μ ν + ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
  rw [klDiv_compProd_eq_add, common_input]

/-- Only the observation error under the first input law is charged. -/
theorem observe : klDiv (κ ∘ₘ μ) (η ∘ₘ ν) ≤
    klDiv μ ν + ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
  rw [← chain, ← Measure.snd_compProd, ← Measure.snd_compProd]
  exact klDiv_map_le _ _ measurable_snd

end Chain

section Reverse

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace.CountablyGenerated Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]

omit [StandardBorelSpace X] [Nonempty X] [MeasurableSpace.CountablyGenerated Y] in
private theorem swap (P Q : Measure (X × Y)) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    klDiv P Q = klDiv (P.map Prod.swap) (Q.map Prod.swap) := by
  refine le_antisymm ?_ (klDiv_map_le _ _ measurable_swap)
  have h := klDiv_map_le (P.map Prod.swap) (Q.map Prod.swap) measurable_swap
  simpa only [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq,
    Measure.map_id] using h

/-- Exact error split between the output of a sampler and its posterior. -/
theorem posterior_split :
    klDiv μ ν + (∫⁻ x, klDiv (κ x) (η x) ∂μ) =
      klDiv (κ ∘ₘ μ) (η ∘ₘ ν) +
        ∫⁻ y, klDiv ((posterior κ μ) y) ((posterior η ν) y) ∂(κ ∘ₘ μ) := by
  rw [← chain, ← chain, compProd_posterior_eq_map_swap, compProd_posterior_eq_map_swap, ← swap]

/-- At fixed boundary, X is the remote exterior. The entropy cost of resampling
from a law independent of X splits into mutual information and marginal error. -/
theorem independent_update (ρ : Measure Y) [IsProbabilityMeasure ρ] :
    (∫⁻ x, klDiv (κ x) ρ ∂μ) =
      (∫⁻ x, klDiv (κ x) (κ ∘ₘ μ) ∂μ) + klDiv (κ ∘ₘ μ) ρ := by
  have he (σ : Measure Y) [IsProbabilityMeasure σ] :
      (∫⁻ x, klDiv (κ x) σ ∂μ) =
        klDiv (κ ∘ₘ μ) σ +
          klDiv ((κ ∘ₘ μ) ⊗ₘ posterior κ μ) ((κ ∘ₘ μ).prod μ) := by
    have hc := klDiv_compProd_eq_add (κ ∘ₘ μ) σ (posterior κ μ) (Kernel.const Y μ)
    rw [compProd_posterior_eq_map_swap, Measure.compProd_const, Measure.compProd_const] at hc
    have hk := common_input κ (Kernel.const X σ) μ
    simp only [Measure.compProd_const, Kernel.const_apply] at hk
    rw [← hk, swap, Measure.prod_swap, hc, compProd_posterior_eq_map_swap]
  rw [he ρ, he (κ ∘ₘ μ), klDiv_self, zero_add, add_comm]

end Reverse

section Record

universe u

/-- At step i the sampler emits an observation of type Y i. This may include
the new state together with extra readings, such as a posterior sample. -/
def Record (X : Type u) (Y : ℕ → Type u) : ℕ → Type u
  | 0 => X
  | n+1 => Record X Y n × Y n

variable {X : Type u} {Y : ℕ → Type u} [MeasurableSpace X] [∀ i, MeasurableSpace (Y i)]

instance recordSpace : ∀ n, MeasurableSpace (Record X Y n)
  | 0 => ‹MeasurableSpace X›
  | n+1 => @MeasurableSpace.prod (Record X Y n) (Y n) (recordSpace n) inferInstance

variable (next : ∀ i, Y i → X) (hm : ∀ i, Measurable (next i))

/-- The state used by the next update. -/
def state : ∀ n, Record X Y n → X
  | 0 => id
  | n+1 => fun p => next n (Prod.snd (α := Record X Y n) (β := Y n) p)

include hm in
lemma measurable_state (n : ℕ) : Measurable (state next n) := by
  cases n with
  | zero => exact measurable_id (α := X)
  | succ n => exact (hm n).comp (measurable_snd (α := Record X Y n) (β := Y n))

variable (μ ν : Measure X) (κ η : ∀ i, Kernel X (Y i))

/-- Distribution of the initial state together with all observations. -/
def law : ∀ n, Measure (Record X Y n)
  | 0 => μ
  | n+1 => law n ⊗ₘ (κ n).comap _ (measurable_state next hm n)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (η i)]

instance law_probability : ∀ n, IsProbabilityMeasure (law next hm μ κ n) := by
  intro n
  induction n with
  | zero => exact ‹IsProbabilityMeasure μ›
  | succ n ih =>
    change IsProbabilityMeasure
      (law next hm μ κ n ⊗ₘ (κ n).comap _ (measurable_state next hm n))
    infer_instance

/-- Recover the exact state law at every step from its one-step recursion. -/
theorem marginal (p : ℕ → Measure X) (h0 : p 0 = μ)
    (hs : ∀ i, p (i+1) = ((κ i) ∘ₘ p i).map (next i)) (n : ℕ) :
    (law next hm μ κ n).map (state next n) = p n := by
  induction n with
  | zero =>
    change μ.map id = _
    rw [Measure.map_id, h0]
  | succ n ih =>
    let K := (κ n).comap _ (measurable_state next hm n)
    let L := law next hm μ κ n
    change (L ⊗ₘ K).map (next n ∘ Prod.snd) = _
    rw [hs, ← ih, ← Measure.map_map (hm n) measurable_snd]
    change (L ⊗ₘ K).snd.map (next n) = _
    rw [Measure.snd_compProd, ← Measure.deterministic_comp_eq_map
      (measurable_state next hm n), Measure.comp_assoc, Kernel.comp_deterministic_eq_comap]

variable [∀ i, MeasurableSpace.CountablyGenerated (Y i)]

/-- Exact entropy of the complete record. The comparison law need not
preserve any of the state marginals p. -/
theorem recorded_entropy (p : ℕ → Measure X) (h0 : p 0 = μ)
    (hs : ∀ i, p (i+1) = ((κ i) ∘ₘ p i).map (next i)) (n : ℕ) :
    klDiv (law next hm μ κ n) (law next hm ν η n) =
      klDiv μ ν + ∑ i ∈ Finset.range n, ∫⁻ x, klDiv (κ i x) (η i x) ∂p i := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, add_zero]
    rfl
  | succ n ih =>
    change klDiv (law next hm μ κ n ⊗ₘ (κ n).comap _ (measurable_state next hm n))
      (law next hm ν η n ⊗ₘ (η n).comap _ (measurable_state next hm n)) = _
    rw [chain, ih, Finset.sum_range_succ, ← add_assoc,
      ← marginal next hm μ κ p h0 hs n,
      lintegral_map (measurable_kl (κ n) (η n)) (measurable_state next hm n)]
    rfl

/-- Repeated updates preserving μ, followed by any measurable reading of
the record. Only the exact sampler is required to preserve μ. -/
theorem resampling_bound {Z : Type*} [MeasurableSpace Z]
    (hs : ∀ i, ((κ i) ∘ₘ μ).map (next i) = μ) (ε : ℕ → ℝ≥0∞)
    (he : ∀ i, (∫⁻ x, klDiv (κ i x) (η i x) ∂μ) ≤ ε i)
    (n : ℕ) {f : Record X Y n → Z} (hf : Measurable f) :
    klDiv ((law next hm μ κ n).map f) ((law next hm μ η n).map f) ≤
      ∑ i ∈ Finset.range n, ε i := by
  apply (klDiv_map_le _ _ hf).trans
  rw [recorded_entropy next hm μ μ κ η (fun _ => μ) rfl (fun i => (hs i).symm),
    klDiv_self, zero_add]
  exact Finset.sum_le_sum fun i _ => he i

end Record

section Density

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}

/-- A squared likelihood error pays the entropy cost inside a chart. -/
theorem quadratic [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≪ ν) :
    klDiv μ ν ≤ ∫⁻ x, ENNReal.ofReal ((((∂μ/∂ν) x).toReal - 1)^2) ∂ν := by
  rw [klDiv_eq_lintegral_klFun_of_ac h]
  refine lintegral_mono fun x => ?_
  let t := ((∂μ/∂ν) x).toReal
  have ht : 0 ≤ t := ENNReal.toReal_nonneg
  apply ENNReal.ofReal_le_ofReal
  change t * Real.log t + 1 - t ≤ (t - 1)^2
  rcases ht.eq_or_lt with ht | ht
  · rw [← ht]
    norm_num
  nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht) ht.le]

private lemma shifted_bound {B t : ℝ} (ht : 0 ≤ t) (ha : t ≤ Real.exp B) :
    klFun t ≤ (B + 1) * max (t - 1) 0 - (t - 1) := by
  unfold klFun
  rcases le_total t 1 with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith [mul_nonpos_of_nonneg_of_nonpos ht (Real.log_nonpos ht h)]
  rw [max_eq_left (sub_nonneg.mpr h)]
  have hp : 0 < t := zero_lt_one.trans_le h
  have hb : Real.log t ≤ B := (Real.log_le_iff_le_exp hp).mpr ha
  linarith [Real.log_le_sub_one_of_pos hp, mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h)]

/-- A one-sided bound on the log likelihood gives a reverse entropy bound
in terms of total variation, written as the integral of the positive excess. -/
theorem of_log_bound [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : μ ≪ ν) {B : ℝ} (hb : ∀ᵐ x ∂ν, ((∂μ/∂ν) x).toReal ≤ Real.exp B) :
    klDiv μ ν ≤ ENNReal.ofReal
      ((B + 1) * ∫ x, max (((∂μ/∂ν) x).toReal - 1) 0 ∂ν) := by
  let f : X → ℝ := fun x => ((∂μ/∂ν) x).toReal - 1
  let g : X → ℝ := fun x => (B + 1) * max (f x) 0 - f x
  have hf : Integrable f ν := Measure.integrable_toReal_rnDeriv.sub (integrable_const 1)
  have he : (∫ x, f x ∂ν) = 0 := by
    unfold f
    rw [integral_sub Measure.integrable_toReal_rnDeriv (integrable_const _),
      Measure.integral_toReal_rnDeriv h]
    simp
  have hp : Integrable (fun x => max (f x) 0) ν := hf.sup (integrable_const 0)
  have hg : Integrable g ν := (hp.const_mul _).sub hf
  have hn : 0 ≤ᵐ[ν] g := by
    filter_upwards [hb] with x hx
    exact (klFun_nonneg ENNReal.toReal_nonneg).trans (shifted_bound ENNReal.toReal_nonneg hx)
  rw [klDiv_eq_lintegral_klFun_of_ac h]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hb] with x hx
      exact ENNReal.ofReal_le_ofReal (shifted_bound ENNReal.toReal_nonneg hx)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hg hn]
      unfold g
      rw [integral_sub (hp.const_mul _) hf, integral_const_mul, he, sub_zero]

end Density

end Mettapedia.ProbabilityTheory.KernelEntropy
