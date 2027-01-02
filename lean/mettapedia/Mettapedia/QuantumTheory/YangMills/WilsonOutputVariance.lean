import Mettapedia.QuantumTheory.YangMills.WilsonConditionalProjection
import Mettapedia.QuantumTheory.YangMills.WilsonTimeDifferences
import Mettapedia.QuantumTheory.YangMills.CompactHeatBath
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mettapedia.QuantumTheory.YangMills.WilsonOutputRotations

/-!
# Reverse variance comparison for a generated SU(2) field

When the generated density has small four-value influences, the
variance retained by the normalized kernel is controlled by the
discarded variance. The bound is uniform in the number of output
links and requires no mixing hypothesis on the input law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open Function (update)
open scoped Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonOutputComparison

open WilsonBlockElimination WilsonGeneratedFisher CompactHeatBath
open SU2WilsonAveragedKernel SU2WilsonBlockPilot SU2WilsonCoordinates
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma turn_update (i : ι) (q : SU2) (v : ι → SU2) :
    turn i q v = update v i (q * v i) := by
  ext1 j
  by_cases h : j = i
  · subst j; simp
  rw [turn_other h, Function.update_of_ne h]

lemma crossBound_of_cross (G : C(ι → SU2,ℝ)) (hG : ∀ v, 0 < G v)
    {c : ι → ι → ℝ} (hc : Cross G c) {r : ℝ} (hr : ∀ j, ∑ i ∈ univ.erase j, c j i ≤ r) :
    CrossBound G r := by
  intro v q j
  refine le_trans (sum_le_sum fun i hi ↦ ?_) (hr j)
  have hij := (mem_erase.mp hi).1
  have H := hc j i hij v (q j * v j) (q i * v i) (v i)
  rw [Function.update_eq_self, show update (update v j (q j * v j)) i (v i) =
    update v j (q j * v j) by
      conv_lhs => arg 3; rw [← Function.update_of_ne hij (q j * v j) v]
      rw [Function.update_eq_self]] at H
  have hh := mul_pos (hG (turn j (q j) v)) (hG (turn i (q i) v))
  rw [div_sub_one hh.ne', abs_div, abs_of_pos hh, div_le_iff₀ hh,
    mul_comm (G v), mul_comm (G (turn j (q j) v))]
  simpa only [turn_update, Function.update_of_ne hij] using H

lemma stationary_volume :
    Stationary (volume : Measure SU2) (volume : Measure (ι → SU2)) := by
  intro i g
  have he (v : ι → SU2) :
      (∫ x, g (update v i x)) = ∫ a, g (turn i a v) := by
    simp_rw [turn_update]
    exact (integral_mul_right_eq_self (fun x ↦ g (update v i x)) (v i)).symm
  simp_rw [he]
  rw [integral_integral_swap (by
    exact integrable_continuous_fun _ (f := fun p : (ι → SU2) × SU2 ↦
      g (turn i p.2 p.1)) (by fun_prop))]
  have hf (a : SU2) : (∫ v, g (turn i a v)) = ∫ v, g v :=
    integral_mul_left_eq_self g (Pi.mulSingle i a)
  simp_rw [hf]
  simp


private def cost (G f : C(ι → SU2,ℝ)) (i : ι) : C(SU2 × (ι → SU2),ℝ) :=
  ⟨fun p ↦ G p.2 * (f (turn i p.1 p.2) - f p.2)^2, by fun_prop⟩

private lemma cost_integral (G f : C(ι → SU2,ℝ)) (i : ι) :
    (∫ v, G v * ∫ x, (f (update v i x) - f v)^2) =
      ∫ a, marginal volume (cost G f i) a := by
  rw [integral_marginal, integral_prod_symm _ (integrable_continuous_fun _ (cost G f i).continuous)]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  have hc (a : SU2) : cost G f i (a, v) = G v * (f (turn i a v) - f v)^2 := rfl
  simp_rw [hc, turn_update]
  rw [integral_const_mul]
  exact congrArg (G v * ·)
    (integral_mul_right_eq_self (fun x ↦ (f (update v i x) - f v)^2) (v i)).symm

/-- The measured squared differences dominate the output variance. -/
theorem variance_to_changes [Nonempty ι] (G : C(ι → SU2,ℝ)) (hG : ∀ v, 0 < G v)
    {c : ι → ι → ℝ} (hc : ∀ j i, i ≠ j → 0 ≤ c j i) (hcross : Cross G c)
    {r : ℝ} (hr : 0 ≤ r) (hrow : ∀ j, ∑ i ∈ univ.erase j, c j i ≤ r)
    (f : C(ι → SU2,ℝ)) {C : ℝ} (h : ∀ a, changes G f a ≤ C) :
    (1-r) * covariance volume G f f * (∫ v, G v) ≤ C := by
  have H := poincare volume G hG volume stationary_volume hc hcross hr hrow f
  apply (mul_le_mul_of_nonneg_right H (partition_pos volume G hG).le).trans
  rw [sum_mul]
  refine (sum_le_sum (s := univ) (fun i _ ↦
    (replacement volume G hG volume stationary_volume i f).trans_eq (cost_integral G f i))).trans ?_
  rw [← integral_finsetSum _ (fun i _ ↦ integrable_continuous_fun _
    (marginal volume (cost G f i)).continuous)]
  have he (a : SU2) : ∑ i, marginal volume (cost G f i) a ≤ C := by
    refine le_trans (le_of_eq ?_) (h (fun _ ↦ a))
    unfold changes
    simp only [mul_sum]
    rw [integral_finsetSum _ (fun i _ ↦ integrable_continuous_fun _ (by fun_prop))]
    rfl
  have hh := integral_mono (μ := volume) (integrable_continuous_fun _
    (continuous_finsetSum _ (fun i _ ↦ (marginal volume (cost G f i)).continuous)))
    (integrable_const C) he
  simpa only [integral_const, probReal_univ, one_smul] using hh

variable [Nonempty ι]

/-- Reverse variance comparison for arbitrary input weights and bounded
centers with the actual normalization at every output link. -/
theorem reverse_variance {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {s : ℝ} (hs : 0 ≤ s)
    (Q : C(X,ι → ℍ)) (hQ : ∀ x i, ‖Q x i‖ ≤ 1) (W : C(X,ℝ)) (hW : ∀ x, 0 < W x)
    {B : ℝ} (hb : 0 ≤ B) (hB : LinkBound (generatedWeight μ s Q W) B)
    {c : ι → ι → ℝ} (hc : ∀ j i, i ≠ j → 0 ≤ c j i) (hcross : Cross (generatedWeight μ s Q W) c)
    {r : ℝ} (hr : 0 ≤ r) (hrow : ∀ j, ∑ i ∈ univ.erase j, c j i ≤ r)
    (F : C(X,ℝ)) {k : ℕ} (hk : 0 < k) (hks : s * Real.pi ^ 2 ≤ (k:ℝ)^2) :
    (1-r) * covariance volume (generatedWeight μ s Q W)
      (prediction μ s Q W hW F) (prediction μ s Q W hW F) ≤
      (k:ℝ)^2 * (Real.exp 1 * B^2 + B*r) *
        expectation volume (generatedWeight μ s Q W) (discarded μ s Q W hW F) := by
  have hG (v) : 0 < generatedWeight μ s Q W v :=
    partition_pos μ ((jointDensity s Q W).curry v) (fun x ↦ jointDensity_pos s Q W hW (v,x))
  rw [expectation, ← mul_div_assoc, le_div_iff₀ (partition_pos volume _ hG), mul_assoc ((k:ℝ)^2)]
  exact variance_to_changes _ hG hc hcross hr hrow _ fun a ↦ full_changes μ hs Q hQ W hW hb hr
    hB (crossBound_of_cross _ hG hcross hrow) F a hk hks


lemma rotation_count {s : ℝ} (hs : 0 ≤ s) :
    ∃ k : ℕ, 0 < k ∧ s * Real.pi ^ 2 ≤ (k:ℝ)^2 ∧ (k:ℝ)^2 ≤ 11 * (1+s) := by
  let x := Real.pi * Real.sqrt s
  have hx : 0 ≤ x := by unfold x; positivity
  have he : x^2 = s * Real.pi ^ 2 := by rw [show x = Real.pi * Real.sqrt s from rfl, mul_pow, Real.sq_sqrt hs, mul_comm]
  refine ⟨⌊x⌋₊+1, Nat.succ_pos _, ?_, ?_⟩
  · rw [← he, Nat.cast_add, Nat.cast_one]
    exact pow_le_pow_left₀ hx (Nat.lt_floor_add_one x).le 2
  rw [Nat.cast_add, Nat.cast_one]
  refine (pow_le_pow_left₀ (by positivity) (add_le_add_left (Nat.floor_le hx) 1) 2).trans ?_
  have hp : Real.pi ^ 2 ≤ 10 :=
    (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2).trans (by norm_num)
  refine le_trans (b := (1 + Real.pi ^ 2) * (1+s)) ?_
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  unfold x
  nlinarith only [Real.sq_sqrt hs, sq_nonneg (Real.pi - Real.sqrt s),
    congrArg (fun y ↦ Real.pi^2 * y) (Real.sq_sqrt hs)]

open WilsonDyadicGeometry StrongCouplingCrossing SU2WilsonAveragedPaths
open SU2WilsonAveragedBlock (Field coarseDensity coarseDensity_pos)

private lemma last_succ (n : ℕ) : Fin.last (n+1) = (Fin.last n).succ := rfl
open SU2WilsonAveragedChain

/-- After any positive number of normalized dyadic steps, the last output
interaction suffices to compare the terminal and last discarded variances. -/
theorem terminal_bound (n : ℕ) {s : ℝ} (hs : 0 ≤ s)
    {B : ℝ} (hb : 0 ≤ B) {c : Link 4 n → Link 4 n → ℝ} (hc : ∀ j i, i ≠ j → 0 ≤ c j i)
    {r : ℝ} (hr : 0 ≤ r) (hrow : ∀ j, ∑ i ∈ univ.erase j, c j i ≤ r) :
    ∀ j (W : C(Field (scaleIndex n (j+1)),ℝ)) (hW : ∀ v, 0 < W v)
    (F : C(Field (scaleIndex n (j+1)),ℝ)),
    LinkBound (density n s (j+1) W) B → Cross (density n s (j+1) W) c →
    (1-r) * varianceSlot n (j+1) s W hW F 0 ≤
      11 * (1+s) * (Real.exp 1 * B^2 + B*r) * varianceSlot n (j+1) s W hW F (Fin.last (j+1)) := by
  intro j
  induction j with
  | zero =>
    intro W hW F hB hcross
    obtain ⟨k, hk, hks, hle⟩ := rotation_count hs
    have H := reverse_variance (X := Link 4 (doubleIndex n) → SU2) volume hs (actualCenters n) (fun u i ↦ norm_mean_le u i)
      W hW hb hB hc hcross hr hrow F hk hks
    have hp := varianceSlot_nonneg n 1 s W hW F (Fin.last 1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ Real.exp 1 * B^2 + B*r)) hp)
    simpa only [varianceSlot, last_succ, Fin.cases_zero, Fin.cases_succ,
      density, mark, contribution, scaleIndex] using! H
  | succ j ih =>
    intro W hW F hB hcross
    have H := ih (coarseDensity (scaleIndex n (j+1)) s W)
      (coarseDensity_pos (scaleIndex n (j+1)) s W hW)
      (SU2WilsonAveragedBlock.project (scaleIndex n (j+1)) s W hW F) hB hcross
    simpa only [varianceSlot, last_succ, Fin.cases_zero, Fin.cases_succ,
      density, mark, contribution] using H

section Interaction

open WilsonConditionalProjection.PairedHaar WilsonLocalResponse

variable (Φ : Finset ι → C(ι → SU2,ℝ))

/-- The diagonal counts the entire one-site budget, and each set in a
row contributes at its support multiplicity. -/
def pairMass (j i : ι) :=
  ∑ S : Finset ι, if j ∈ S ∧ i ∈ S then ‖Φ S‖ else 0

omit [Nonempty ι] in
lemma pairMass_nonneg (j i : ι) : 0 ≤ pairMass Φ j i :=
  sum_nonneg fun _ _ ↦ by split <;> positivity

omit [Nonempty ι] in
lemma pairMass_row (j : ι) :
    ∑ i, pairMass Φ j i =
      ∑ S ∈ univ.filter (fun S : Finset ι ↦ j ∈ S), (S.card:ℝ) * ‖Φ S‖ := by
  unfold pairMass
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun S _ ↦ ?_
  by_cases hj : j ∈ S
  · simp only [hj, true_and, ite_true, ← sum_filter]
    rw [show univ.filter (fun i ↦ i ∈ S) = S by ext; simp, sum_const, nsmul_eq_mul]
  simp [hj]

omit [Nonempty ι] in
theorem pairMass_le_of_interactionNorm (hs : interactionNorm 8 Φ ≤ 1/2) (j : ι) :
    ∑ i, pairMass Φ j i ≤ 1/16 := by
  have H := (interactionRow_le 8 j Φ).trans hs
  rw [interactionRow_apply] at H
  rw [pairMass_row]
  suffices 8 * (∑ S ∈ univ.filter (fun S : Finset ι ↦ j ∈ S), (S.card:ℝ) * ‖Φ S‖) ≤ 1/2 by
    linarith
  rw [mul_sum]
  refine le_trans (sum_le_sum fun S _ ↦ ?_) H
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (8 * S.card)]) (norm_nonneg _)

private lemma exp_bound {t u : ℝ} (ht : t ≤ u) (hu : u < 1) :
    Real.exp t ≤ 1 / (1 - u) := by
  rw [le_div_iff₀ (by linarith)]
  have he : 1 - u ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  exact (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; simp)

private lemma cross_exp (a b : ℝ) {u : ℝ} (hu : u ≤ 1/4) (h : |a - b| ≤ u) :
    |Real.exp a - Real.exp b| ≤ (4/3 * u) * Real.exp b := by
  have hp := (Real.exp_pos b)
  rw [← div_le_iff₀ hp, ← abs_of_pos hp, ← abs_div, sub_div, abs_of_pos hp, div_self hp.ne',
    ← Real.exp_sub]
  have hb := abs_le.mp h
  have hx := (abs_nonneg _).trans h
  refine abs_le.mpr ⟨by linarith [Real.add_one_le_exp (a-b)], ?_⟩
  have he := exp_bound hb.2 (by linarith : u < 1)
  have hc : 1/(1-u) ≤ 1 + 4/3 * u :=
    (div_le_iff₀ (by linarith)).mpr (by nlinarith [mul_nonneg hx (sub_nonneg.mpr hu)])
  linarith

omit [Fintype ι] [Nonempty ι] in
private lemma unchanged {S : Finset ι} {f : C(ι → SU2,ℝ)} (hf : DependsOn S f)
    {i : ι} (hi : i ∉ S) (v : ι → SU2) (x : SU2) : f (update v i x) = f v := by
  exact hf _ _ fun j hj ↦ Function.update_of_ne (by rintro rfl; contradiction) _ _


omit [Nonempty ι] in
lemma bounds_of_decomposition (hl : ∀ S, DependsOn S (Φ S))
    (hs : ∀ j, ∑ i, pairMass Φ j i ≤ 1/16)
    (G : C(ι → SU2,ℝ)) (d : ℝ) (hd : ∀ v, G v = Real.exp (d + ∑ S, Φ S v)) :
    LinkBound G (8/7) ∧ Cross G (fun j i ↦ 16/3 * pairMass Φ j i) := by
  have ht (j i : ι) : pairMass Φ j i ≤ 1/16 :=
    (single_le_sum (f := pairMass Φ j) (fun k _ ↦ pairMass_nonneg Φ j k)
      (mem_univ i)).trans (hs j)
  have hn (S) (v) : |Φ S v| ≤ ‖Φ S‖ := (Φ S).norm_coe_le_norm _
  constructor
  · intro v i a
    rw [turn_update, hd, hd, ← div_le_iff₀ (Real.exp_pos _), ← Real.exp_sub, add_sub_add_left_eq_sub,
      ← sum_sub_distrib]
    refine le_trans (exp_bound (u := 1/8) ?_ (by norm_num)) (by norm_num)
    refine le_trans (b := 2 * pairMass Φ i i) ?_ (by linarith [ht i i])
    unfold pairMass
    rw [mul_sum]
    refine sum_le_sum fun S _ ↦ ?_
    by_cases hi : i ∈ S
    · simp only [hi, and_self, ite_true]
      linarith [(abs_le.mp (hn S (update v i (a * v i)))).2, (abs_le.mp (hn S v)).1]
    simp [hi, unchanged (hl S) hi]
  · intro j i hij v y x z
    simp only [hd, ← Real.exp_add]
    rw [show 16/3 * pairMass Φ j i = 4/3 * (4 * pairMass Φ j i) by ring]
    refine cross_exp _ _ (by linarith [ht j i]) ?_
    simp only [add_assoc, add_left_comm _ d, add_sub_add_left_eq_sub, ← sum_add_distrib,
      ← sum_sub_distrib]
    unfold pairMass
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ ↦ ?_)
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp only [hi, hj, and_self, ite_true]
        have h1 := abs_le.mp (hn S (update (update v j y) i x))
        have h2 := abs_le.mp (hn S (update v i z))
        have h3 := abs_le.mp (hn S (update v i x))
        have h4 := abs_le.mp (hn S (update (update v j y) i z))
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [Function.update_comm hij.symm, Function.update_comm hij.symm]
      simp [unchanged (hl S) hj, hj]
    simp [unchanged (hl S) hi, hi, add_comm]


/-- Terminal comparison at the support multiplicity threshold. The
vacuum term is arbitrary. No dependence on the depth or volume occurs
in the coefficient of the last discarded contribution. -/
theorem terminal_of_pairMass {s : ℝ} (hs : 0 ≤ s) (n j : ℕ)
    (W : C(Field (scaleIndex n (j+1)),ℝ)) (hW : ∀ v, 0 < W v)
    (Φ : Finset (Link 4 n) → C(Field n,ℝ)) (hl : ∀ S, DependsOn S (Φ S))
    (hΦ : ∀ l, ∑ i, pairMass Φ l i ≤ 1/16)
    (d : ℝ) (hd : ∀ v, density n s (j+1) W v = Real.exp (d + ∑ S, Φ S v))
    (F : C(Field (scaleIndex n (j+1)),ℝ)) :
    varianceSlot n (j+1) s W hW F 0 ≤
      72 * (1+s) * varianceSlot n (j+1) s W hW F (Fin.last (j+1)) := by
  obtain ⟨hb, hc⟩ := bounds_of_decomposition Φ hl hΦ _ _ hd
  let c (l i : Link 4 n) := 16/3 * pairMass Φ l i
  have hp (l i : Link 4 n) : 0 ≤ c l i :=
    mul_nonneg (by norm_num) (pairMass_nonneg Φ _ _)
  have hr (l : Link 4 n) : ∑ i ∈ univ.erase l, c l i ≤ 1/3 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun i _ _ ↦ hp l i)) ?_
    unfold c
    rw [← mul_sum]
    linarith [hΦ l]
  have H := terminal_bound n hs (B := 8/7) (by norm_num) (c := c) (fun l i _ ↦ hp l i)
    (by norm_num : (0:ℝ) ≤ 1/3) hr j W hW F hb hc
  have he : 11 * (Real.exp 1 * (8/7)^2 + (8/7)*(1/3)) ≤ (1-1/3) * 72 := by
    linarith [Real.exp_one_lt_d9]
  have H' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ 1+s)) (varianceSlot_nonneg n (j+1) s W hW F (Fin.last (j+1)))
  linarith only [H, H']

/-- The existing spatial interaction radius suffices at the terminal output,
provided the expansion includes the entire generated log density. -/
theorem terminal_of_spatialNorm {s : ℝ} (hs : 0 ≤ s) (n j : ℕ)
    [PseudoMetricSpace (Link 4 n)]
    (W : C(Field (scaleIndex n (j+1)),ℝ)) (hW : ∀ v, 0 < W v)
    (Φ : Finset (Link 4 n) → C(Field n,ℝ)) (hl : ∀ S, DependsOn S (Φ S))
    {η : ℝ} (hη : 0 ≤ η) (hΦ : spatialInteractionNorm 8 η Φ ≤ 1/2)
    (d : ℝ) (hd : ∀ v, density n s (j+1) W v = Real.exp (d + ∑ S, Φ S v))
    (F : C(Field (scaleIndex n (j+1)),ℝ)) :
    varianceSlot n (j+1) s W hW F 0 ≤
      72 * (1+s) * varianceSlot n (j+1) s W hW F (Fin.last (j+1)) :=
  terminal_of_pairMass hs n j W hW Φ hl (pairMass_le_of_interactionNorm Φ
    ((interactionNorm_le_spatial 8 hη Φ).trans hΦ)) d hd F

end Interaction

end Mettapedia.QuantumTheory.YangMills.WilsonOutputComparison
