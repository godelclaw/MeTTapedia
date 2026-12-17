import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-!
# Multiplicative errors under successive conditional integrations

The output sigma-algebras may vary without nesting. The reference law is
fixed on a common history, so a change of weight is made before projecting
to each new observation. The norm exponent decreases by a prescribed
increment in its reciprocal.

The second argument uses a partial change of variables at each step.
Here the probability space can change and the exponent stays fixed.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Finset
open scoped ENNReal

namespace Mettapedia.ProbabilityTheory.LikelihoodIteration

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma norm_one {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (1 : Ω → ℝ) p μ = 1 := by
  change eLpNorm (fun _ : Ω => (1 : ℝ)) p μ = 1
  rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (by exact NeZero.ne μ)]
  simp

omit [IsProbabilityMeasure μ] in
private lemma holder {D F : Ω → ℝ} {p q r : ℝ≥0∞} [p.HolderTriple q r]
    (hd : MemLp D p μ) (hf : MemLp F q μ) :
    eLpNorm (D * F) r μ ≤ eLpNorm D p μ * eLpNorm F q μ := by
  have ht := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := p) (q := q) (r := r) hd.1 hf.1
    (· * ·) 1 (.of_forall fun x => by simp [nnnorm_mul])
  rw [ENNReal.coe_one, one_mul] at ht
  exact ht

/-- One step, including the interaction between the old and new errors. -/
theorem step {D F : Ω → ℝ} {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {p q r : ℝ≥0∞} [p.HolderTriple q r] (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hd : MemLp D p μ) (hf : MemLp F q μ) :
    1 + eLpNorm (μ[D * F | m] - 1) r μ ≤
      (1 + eLpNorm (D - 1) p μ) * (1 + eLpNorm (F - 1) q μ) := by
  let : MeasurableSpace Ω := m₀
  have hc : MemLp (1 : Ω → ℝ) p μ := memLp_const _
  have hc' : MemLp (1 : Ω → ℝ) q μ := memLp_const _
  have he := condExp_sub ((hf.mul hd : MemLp (D * F) r μ).integrable hr)
    (hc.integrable hp) m
  rw [show μ[(1 : Ω → ℝ) | m] = 1 from condExp_const hm (1 : ℝ)] at he
  have hprod := holder (r := r) hd (hf.sub hc')
  have hid := holder (r := r) (hd.sub hc) hc'
  rw [mul_one, norm_one hq, mul_one] at hid
  have hD : eLpNorm D p μ ≤ 1 + eLpNorm (D - 1) p μ := by
    have h := eLpNorm_add_le hc.1 (hd.sub hc).1 hp
    rwa [norm_one hp, add_sub_cancel] at h
  have hdec : D * F - 1 = D * (F - 1) + (D - 1) := by ring
  have hsum : eLpNorm (D * F - 1) r μ ≤
      (1 + eLpNorm (D - 1) p μ) * eLpNorm (F - 1) q μ + eLpNorm (D - 1) p μ := by
    rw [hdec]
    refine (eLpNorm_add_le ((hf.sub hc').mul hd : MemLp _ r μ).1 (hd.sub hc).1 hr).trans ?_
    exact add_le_add (hprod.trans (mul_le_mul' hD le_rfl)) hid
  rw [← eLpNorm_congr_ae he]
  refine le_trans (add_le_add le_rfl ((eLpNorm_condExp_le_eLpNorm (m := m) (μ := μ) (D * F - 1) hr).trans hsum)) ?_
  apply le_of_eq
  ring

/-- No restriction that a later observation determine an earlier one. -/
def density (μ : Measure Ω) (m : ℕ → MeasurableSpace Ω) (F : ℕ → Ω → ℝ) :
    ℕ → Ω → ℝ
  | 0 => 1
  | i + 1 => μ[density μ m F i * F i | m i]

/-- The Hölder cost of each of the first i transitions is 1/q. -/
def exponent (q : ℝ≥0∞) (i : ℕ) := ((i : ℝ≥0∞) / q)⁻¹

lemma exponent_ge {q : ℝ≥0∞} {i : ℕ} (hi : (i : ℝ≥0∞) ≤ q) :
    1 ≤ exponent q i :=
  ENNReal.one_le_inv.mpr ((ENNReal.div_le_div_right hi q).trans ENNReal.div_self_le_one)

lemma exponent_step (q : ℝ≥0∞) (i : ℕ) :
    (exponent q i).HolderTriple q (exponent q (i+1)) := by
  constructor
  simp only [exponent, inv_inv, Nat.cast_add, Nat.cast_one, ENNReal.add_div, one_div]

/-- Every factor can include a cutoff. No lower bound on the resulting
densities is needed for this estimate. -/
theorem iterate (m : ℕ → MeasurableSpace Ω) (F : ℕ → Ω → ℝ)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (n : ℕ) (hn : (n : ℝ≥0∞) ≤ q)
    (hm : ∀ i < n, m i ≤ m₀) (hF : ∀ i < n, MemLp (F i) q μ) :
    MemLp (density μ m F n) (exponent q n) μ ∧
    1 + eLpNorm (density μ m F n - 1) (exponent q n) μ ≤
      ∏ i ∈ range n, (1 + eLpNorm (F i - 1) q μ) := by
  induction n with
  | zero =>
    rw [density]
    exact ⟨memLp_const _, by simp⟩
  | succ n ih =>
    have hn' : (n : ℝ≥0∞) ≤ q := le_trans (by exact_mod_cast n.le_succ) hn
    obtain ⟨hd, h⟩ := ih hn' (fun i hi => hm i (Nat.lt_succ_of_lt hi))
      (fun i hi => hF i (Nat.lt_succ_of_lt hi))
    have := exponent_step q n
    have hf := hF n n.lt_succ_self
    rw [density, prod_range_succ]
    refine ⟨MemLp.condExp (exponent_ge hn) (hf.mul hd), ?_⟩
    exact (step (hm n n.lt_succ_self) (exponent_ge hn') hq (exponent_ge hn) hd hf).trans
      (mul_le_mul' h le_rfl)

/-- For q at least the number of steps, the same exponential majorant
bounds every prefix in its own output norm. -/
theorem prefix_bound (m : ℕ → MeasurableSpace Ω) (F : ℕ → Ω → ℝ)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {n : ℕ} (hn : (n : ℝ≥0∞) ≤ q)
    (hm : ∀ i < n, m i ≤ m₀) (hF : ∀ i < n, MemLp (F i) q μ)
    (ε : ℕ → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (he : ∀ i < n, lpNorm (F i - 1) q μ ≤ ε i) {k : ℕ} (hk : k ≤ n) :
    lpNorm (density μ m F k - 1) (exponent q k) μ ≤
      Real.exp (∑ i ∈ range n, ε i) - 1 := by
  obtain ⟨hd,h⟩ := iterate m F hq k (le_trans (by exact_mod_cast hk) hn)
    (fun i hi => hm i (hi.trans_le hk)) (fun i hi => hF i (hi.trans_le hk))
  have hs : (∏ i ∈ range k, (1 + eLpNorm (F i - 1) q μ)) ≤
      ∏ i ∈ range k, ENNReal.ofReal (1 + ε i) := by
    refine prod_le_prod' fun i hi => ?_
    have hi' := (mem_range.mp hi).trans_le hk
    have hf := (hF i hi').sub (show MemLp (1 : Ω → ℝ) q μ from memLp_const _)
    rw [ENNReal.ofReal_add zero_le_one (hε i), ENNReal.ofReal_one, ← ofReal_lpNorm hf]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (he i hi'))
  have hsub := hd.sub (show MemLp (1 : Ω → ℝ) (exponent q k) μ from memLp_const _)
  have he' : (∏ i ∈ range k, ENNReal.ofReal (1 + ε i)) ≤
      ENNReal.ofReal (Real.exp (∑ i ∈ range n, ε i)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => add_nonneg zero_le_one (hε i))]
    exact ENNReal.ofReal_le_ofReal ((Real.prod_one_add_le_exp_sum _ hε).trans
      (Real.exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg (range_mono hk)
        (fun i _ _ => hε i))))
  have ht := h.trans (hs.trans he')
  rw [← ofReal_lpNorm hsub, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one lpNorm_nonneg,
    ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at ht
  exact le_sub_iff_add_le'.mpr ht

section Changes

variable {Ξ : Type*} [mΞ : MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]

/-- Regular joint density after a partial change of variables. Only the
values of the inverse on the image of the regular branch matter. -/
def pull (s : Set Ξ) (T : Ξ → Ω) (b : Ξ → ℝ) (D : Ω → ℝ) : Ξ → ℝ :=
  s.indicator (fun x => b x * D (T x))

omit [IsProbabilityMeasure μ] in
/-- The pullback need only be dominated on the regular branch. There is
a separate cost for the missing part of the image. -/
theorem pull_error {s : Set Ξ} (hs : MeasurableSet s) {T : Ξ → Ω} (ht : Measurable T)
    {b : Ξ → ℝ} (hb : Measurable b) {ε : ℝ} (he : 0 ≤ ε)
    (hε : ∀ x ∈ s, ‖b x - 1‖ ≤ ε)
    {c : ℝ≥0∞} (hc : (ν.restrict s).map T ≤ c • μ)
    {D : Ω → ℝ} (hd : Measurable D)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hfin : p ≠ ⊤) :
    eLpNorm (pull s T b D - 1) p ν ≤
      ENNReal.ofReal (1 + ε) * c ^ (1 / p.toReal) * eLpNorm (D - 1) p μ +
        ENNReal.ofReal ε + ν sᶜ ^ (1 / p.toReal) := by
  let f := s.indicator (fun x => b x * (D (T x) - 1))
  let g := s.indicator (fun x => b x - 1)
  let a := sᶜ.indicator (fun _ => (1 : ℝ))
  have hf : Measurable f := (hb.mul ((hd.comp ht).sub measurable_const)).indicator hs
  have hg : Measurable g := (hb.sub measurable_const).indicator hs
  have ha : Measurable a := measurable_const.indicator hs.compl
  have hid : pull s T b D - 1 = (f + g) - a := by
    funext x
    by_cases h : x ∈ s <;> simp [pull, f, g, a, h]
    ring
  have ha' : eLpNorm a p ν = ν sᶜ ^ (1 / p.toReal) := by
    dsimp only [a]
    rw [eLpNorm_indicator_const hs.compl
      (zero_lt_one.trans_le hp).ne' hfin]
    simp
  have hg' : eLpNorm g p ν ≤ ENNReal.ofReal ε := by
    have hu : ∀ᵐ x ∂ν, ‖g x‖ ≤ ε := by
      refine .of_forall fun x => ?_
      by_cases h : x ∈ s
      · simpa [g, h] using hε x h
      · simpa [g, h] using he
    simpa using eLpNorm_le_of_ae_bound (p := p) hu
  have hf' : eLpNorm f p ν ≤
      ENNReal.ofReal (1 + ε) * c ^ (1 / p.toReal) * eLpNorm (D - 1) p μ := by
    have hmul : ∀ᵐ x ∂ν.restrict s, ‖b x * (D (T x) - 1)‖ ≤
        (1 + ε) * ‖((D - 1) ∘ T) x‖ := by
      filter_upwards [ae_restrict_mem hs] with x hx
      rw [norm_mul]
      have h := (norm_sub_le (1 : ℝ) (1 - b x))
      rw [sub_sub_cancel, Real.norm_eq_abs (1 : ℝ), abs_one, norm_sub_rev] at h
      exact mul_le_mul_of_nonneg_right (h.trans (add_le_add le_rfl (hε x hx))) (norm_nonneg _)
    have hm : Measurable (D - 1) := hd.sub measurable_const
    dsimp only [f]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs, mul_assoc]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmul p).trans (mul_le_mul' le_rfl ?_)
    rw [← eLpNorm_map_measure hm.aestronglyMeasurable ht.aemeasurable]
    refine (eLpNorm_mono_measure _ hc).trans ?_
    rw [eLpNorm_smul_measure_of_ne_top hfin, smul_eq_mul]
    simp
  rw [hid]
  refine (eLpNorm_sub_le (hf.add hg).aestronglyMeasurable ha.aestronglyMeasurable hp).trans ?_
  exact add_le_add ((eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable hp).trans
    (add_le_add hf' hg')) ha'.le

/-- Project the changed joint density, allowing both the reference space
and the dimension to change. The laws of the retained and discarded
coordinates need not agree between successive scales. -/
theorem project_error {s : Set Ξ} (hs : MeasurableSet s) {T : Ξ → Ω} (ht : Measurable T)
    {b : Ξ → ℝ} (hb : Measurable b) {ε : ℝ} (he : 0 ≤ ε)
    (hε : ∀ x ∈ s, ‖b x - 1‖ ≤ ε)
    (hc : (ν.restrict s).map T ≤ ENNReal.ofReal (1 + ε) • μ)
    {D : Ω → ℝ} (hd : Measurable D)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hfin : p ≠ ⊤) (hdp : MemLp D p μ)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} {Y : Ξ → Ω'}
    (hY : MeasurePreserving Y ν μ') {m : MeasurableSpace Ξ} (hm : m ≤ mΞ)
    {D' : Ω' → ℝ} (hd' : Measurable D')
    (hproj : D' ∘ Y =ᵐ[ν] ν[pull s T b D | m]) :
    MemLp D' p μ' ∧
    1 + eLpNorm (D' - 1) p μ' ≤ (1 + eLpNorm (D - 1) p μ) *
      ((1 + ENNReal.ofReal ε)^2 + ν sᶜ ^ (1 / p.toReal)) := by
  let : MeasurableSpace Ξ := mΞ
  have hh := pull_error hs ht hb he hε hc hd hp hfin
  have hpow : ENNReal.ofReal (1 + ε) ^ (1 / p.toReal) ≤ 1 + ENNReal.ofReal ε := by
    rw [ENNReal.ofReal_add zero_le_one he, ENNReal.ofReal_one]
    have hpt : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hfin hp
    exact (ENNReal.rpow_le_rpow_of_exponent_le (le_self_add)
      (one_div_le_one_div_of_le zero_lt_one hpt)).trans (by simp)
  have hc' : MemLp (1 : Ω → ℝ) p μ := memLp_const _
  have hb' : Measurable (pull s T b D) := (hb.mul (hd.comp ht)).indicator hs
  have hf : MemLp (pull s T b D - 1) p ν := by
    refine ⟨(hb'.sub measurable_const).aestronglyMeasurable, hh.trans_lt ?_⟩
    have hlt : ENNReal.ofReal (1 + ε) ^ (1 / p.toReal) < ⊤ :=
      hpow.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt) (hdp.sub hc').2,
      ENNReal.ofReal_lt_top⟩, ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top _ _)⟩
  have hcν : MemLp (1 : Ξ → ℝ) p ν := memLp_const _
  have hi : MemLp (pull s T b D) p ν := by simpa using hf.add hcν
  have hdiff : (D' - 1) ∘ Y =ᵐ[ν] ν[pull s T b D - 1 | m] := by
    have hh' := condExp_sub (hi.integrable hp) (hcν.integrable hp) m
    rw [show ν[(1 : Ξ → ℝ) | m] = 1 from condExp_const hm (1 : ℝ)] at hh'
    exact (hproj.sub (Filter.EventuallyEq.rfl : (1 : Ξ → ℝ) =ᵐ[ν] 1)).trans hh'.symm
  have hbound : eLpNorm (D' - 1) p μ' ≤ eLpNorm (pull s T b D - 1) p ν := by
    rw [← hY.map_eq, eLpNorm_map_measure
      (show Measurable (D' - 1) from hd'.sub measurable_const).aestronglyMeasurable
      hY.measurable.aemeasurable, eLpNorm_congr_ae hdiff]
    exact eLpNorm_condExp_le_eLpNorm _ hp
  refine ⟨⟨hd'.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [← hY.map_eq, eLpNorm_map_measure hd'.aestronglyMeasurable hY.measurable.aemeasurable,
      eLpNorm_congr_ae hproj]
    exact (hi.condExp hp).2
  · have hu := add_le_add (le_refl (1 : ℝ≥0∞)) (hbound.trans (hh.trans
      (add_le_add (add_le_add (mul_le_mul' (mul_le_mul' le_rfl hpow) le_rfl) le_rfl) le_rfl)))
    rw [ENNReal.ofReal_add zero_le_one he, ENNReal.ofReal_one] at hu
    refine hu.trans ?_
    generalize eLpNorm (D - 1) p μ = r
    generalize ENNReal.ofReal ε = a
    generalize ν sᶜ ^ (1 / p.toReal) = t
    calc
      _ ≤ 1 + ((1 + a) * (1 + a) * r + a + t) + (a + a^2 + r*t) := le_self_add
      _ = _ := by ring

/-- Iterate on different spaces at a single fixed finite exponent.
The inverse T may read only the old state and forget any fresh randomness.
A joint space Z may include all the saved discarded coordinates. -/
theorem project_chain {X Z : ℕ → Type*} [mX : ∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace (Z i)] (μ : ∀ i, Measure (X i))
    (ν : ∀ i, Measure (Z i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (D : ∀ i, X i → ℝ)
    (s : ∀ i, Set (Z i)) (T : ∀ i, Z i → X i) (b : ∀ i, Z i → ℝ)
    (Y : ∀ i, Z i → X (i+1))
    (ε : ℕ → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hfin : p ≠ ⊤)
    (hd : ∀ i, Measurable (D i)) (h0 : MemLp (D 0) p (μ 0))
    (n : ℕ)
    (hstep : ∀ i < n, MeasurableSet (s i) ∧ Measurable (T i) ∧ Measurable (b i) ∧
      0 ≤ ε i ∧ (∀ x ∈ s i, ‖b i x - 1‖ ≤ ε i) ∧
      ((ν i).restrict (s i)).map (T i) ≤ ENNReal.ofReal (1 + ε i) • μ i ∧
      MeasurePreserving (Y i) (ν i) (μ (i+1)) ∧
      (D (i+1) ∘ Y i =ᵐ[ν i] (ν i)[pull (s i) (T i) (b i) (D i) |
        MeasurableSpace.comap (Y i) (mX (i+1))])) :
    MemLp (D n) p (μ n) ∧
    1 + eLpNorm (D n - 1) p (μ n) ≤ (1 + eLpNorm (D 0 - 1) p (μ 0)) *
      ∏ i ∈ range n, ((1 + ENNReal.ofReal (ε i))^2 + ν i (s i)ᶜ ^ (1 / p.toReal)) := by
  induction n with
  | zero => exact ⟨h0, by simp⟩
  | succ n ih =>
    obtain ⟨hf,hu⟩ := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    obtain ⟨hs,ht,hb,he,hε,hc,hy,hd'⟩ := hstep n n.lt_succ_self
    obtain ⟨hf',hu'⟩ := project_error hs ht hb he hε hc (hd n) hp hfin hf hy hy.measurable.comap_le
      (hd (n+1)) hd'
    rw [prod_range_succ, ← mul_assoc]
    exact ⟨hf',hu'.trans (mul_le_mul' hu le_rfl)⟩

end Changes

end Mettapedia.ProbabilityTheory.LikelihoodIteration
