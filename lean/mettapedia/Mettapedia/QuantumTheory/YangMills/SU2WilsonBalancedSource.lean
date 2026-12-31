import Mettapedia.QuantumTheory.YangMills.SU2WilsonBalancedChain
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedPlaneSigns
import Mettapedia.QuantumTheory.YangMills.WilsonThermalPolynomial

/-!
# Comparison at arbitrary terminal fields for a finite Wilson source

A nonnegative local observable times a Wilson weight has a common
polynomial approximation under the chain. Pointwise relative control
of the positive polynomial gives a multiplicative bound on the actual
integrals. The number of allowed marks and the total source budget
grow with the depth. The budget counts the sum of absolute couplings.
-/

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonBalanced

open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAveragedBlock (Field)
open WilsonLocalResponse (DependsOn)
open SU2CenteredBlock.ThermalPolynomial (truncation truncation_ge truncation_le loss)
open SU2WilsonAveragedPlaneSigns (strip_vacuum)
open SU2BoundaryResponse (plaquetteTrace abs_plaquetteTrace_le)

variable {n j : ℕ}

theorem source_abs (b : Plaquette 4 n → ℝ) (U : Field n) :
    |source b U| ≤ ∑ p, |b p| := by
  simp only [source,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  rw [abs_mul,abs_neg]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_plaquetteTrace_le p U)

private def polynomial (b : Plaquette 4 n → ℝ) (r : ℝ) (k : ℕ) : C(Field n, ℝ) :=
  ∑ l ∈ range (k+1), (l.factorial : ℝ)⁻¹ • (source b + r • (1 : C(Field n, ℝ))) ^ l

private lemma polynomial_apply (b : Plaquette 4 n → ℝ) (r : ℝ) (k : ℕ) (U : Field n) :
    polynomial b r k U = truncation k (source b U + r) := by
  simp only [truncation,polynomial,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    ContinuousMap.pow_apply,ContinuousMap.add_apply,ContinuousMap.one_apply,smul_eq_mul,
    mul_one,div_eq_inv_mul]

variable (K : ∀ l, Observation l)
  {E : Finset (Link 4 (scaleIndex n j))} {F : C(Field (scaleIndex n j), ℝ)}
  {b : Plaquette 4 (scaleIndex n j) → ℝ} {k : ℕ}

private theorem polynomial_eq (hF : DependsOn E F)
    (h : E.card + 4*k < 7^j) (b : Plaquette 4 (scaleIndex n j) → ℝ)
    (r : ℝ) (V W : Field n) :
    chain K n j (F * polynomial b r k) V = chain K n j (F * polynomial b r k) W := by
  have hm (l : ℕ) (hl : l ≤ k) :
      chain K n j (F * (source b + r • (1 : C(Field (scaleIndex n j), ℝ))) ^ l) V =
      chain K n j (F * (source b + r • (1 : C(Field (scaleIndex n j), ℝ))) ^ l) W := by
    rw [add_pow,mul_sum,map_sum,ContinuousMap.sum_apply,ContinuousMap.sum_apply]
    apply sum_congr rfl
    intro m hm
    have hc : E.card + 4*m < 7^j := by have := mem_range.mp hm; omega
    let d := r^(l-m) * (l.choose m : ℝ)
    have he : F * (source b ^ m * (r • (1 : C(Field (scaleIndex n j), ℝ))) ^ (l-m) *
        (l.choose m : C(Field (scaleIndex n j), ℝ))) = d • (F * source b ^ m) := by
      ext U
      simp only [d,ContinuousMap.mul_apply,ContinuousMap.smul_apply,
        ContinuousMap.pow_apply,ContinuousMap.one_apply,ContinuousMap.natCast_apply,smul_eq_mul]
      ring
    rw [he,map_smul,ContinuousMap.smul_apply,ContinuousMap.smul_apply,
      source_moment K n j hF b m hc V,source_moment K n j hF b m hc W]
  rw [polynomial,mul_sum,map_sum,ContinuousMap.sum_apply,ContinuousMap.sum_apply]
  refine sum_congr rfl fun l hl => ?_
  rw [mul_smul_comm,map_smul,ContinuousMap.smul_apply,ContinuousMap.smul_apply,
    hm l (Nat.le_of_lt_succ (mem_range.mp hl))]


/-- The factor left by any positive scalar multiple of the
inhomogeneous Wilson density. -/
theorem source_compare (hF : DependsOn E F) (hFp : 0 ≤ F)
    (h : E.card + 4*k < 7^j) (hk : 0 < k) (hb : 16 * ∑ p, |b p| ≤ (k : ℝ))
    {H : C(Field (scaleIndex n j), ℝ)} {c : ℝ}
    (hH : ∀ U, H U = Real.exp (source b U + c)) (V W : Field n) :
    chain K n j (F * H) V ≤ Real.exp (loss k) * chain K n j (F * H) W := by
  let r := ∑ p, |b p|
  let P := polynomial b r k
  let a := Real.exp (r-c)
  have he (U) : a * H U = Real.exp (source b U + r) := by
    rw [hH,← Real.exp_add,show r-c+(source b U+c) = source b U+r by ring]
  have hl : a • (F * H) ≤ Real.exp (loss k) • (F * P) := by
    intro U
    have hu : -r ≤ source b U ∧ source b U ≤ r := abs_le.mp (source_abs b U)
    have ht : 8*(source b U + r) ≤ (k:ℝ) := by
      change 16*r ≤ (k:ℝ) at hb
      linarith
    have hg := mul_le_mul_of_nonneg_left (truncation_ge (by linarith) ht hk) (Real.exp_pos (loss k)).le
    rw [← Real.exp_add,show loss k + (source b U + r - loss k) = source b U+r by ring] at hg
    change a * (F U * H U) ≤ Real.exp (loss k) * (F U * polynomial b r k U)
    rw [polynomial_apply,mul_left_comm a,mul_left_comm (Real.exp _),he]
    exact mul_le_mul_of_nonneg_left hg (hFp U)
  have hr : F * P ≤ a • (F * H) := by
    intro U
    have hu : -r ≤ source b U := (abs_le.mp (source_abs b U)).1
    change F U * polynomial b r k U ≤ a * (F U * H U)
    rw [polynomial_apply,mul_left_comm,he]
    exact mul_le_mul_of_nonneg_left (truncation_le k (by linarith)) (hFp U)
  have h₁ := chain_mono K n j hl V
  have h₂ := chain_mono K n j hr W
  have hs : chain K n j (F * P) V = chain K n j (F * P) W := polynomial_eq K hF h b r V W
  simp only [map_smul] at h₁ h₂
  change a * chain K n j (F * H) V ≤ Real.exp (loss k) * chain K n j (F * P) V at h₁
  rw [hs] at h₁
  apply le_of_mul_le_mul_left _ (show 0 < a from Real.exp_pos _)
  rw [mul_left_comm a]
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le)

open SU2WilsonAssembly.ScaleTwo (fineDensity) in
private lemma fine_exponent (l : ℕ) (β : ℝ) (U : Field (doubleIndex l)) :
    fineDensity l β U = Real.exp (source (n := doubleIndex l) (fun _ => β) U +
      -(β * Fintype.card (Plaquette 4 (doubleIndex l)))) := by
  have he : Real.exp (source (fun _ : Plaquette 4 (doubleIndex l) => β) U) =
      Real.exp (β * Fintype.card (Plaquette 4 (doubleIndex l))) *
      fineDensity l β U := by
    simp only [source,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    exact strip_vacuum β U
  rw [Real.exp_add,he,Real.exp_neg,mul_right_comm,mul_inv_cancel₀ (Real.exp_pos _).ne',one_mul]

open SU2WilsonAssembly.ScaleTwo (fineDensity) in
/-- Uniform coupling on the whole fine torus, including the vacuum
factor. The hypothesis on the total coupling is extensive. -/
theorem wilson_compare (n j : ℕ) {E : Finset (Link 4 (doubleIndex (scaleIndex n j)))}
    {F : C(Field (doubleIndex (scaleIndex n j)), ℝ)} (hF : DependsOn E F) (hFp : 0 ≤ F)
    (h : E.card + 4*k < 7^(j+1)) (hk : 0 < k) {β : ℝ}
    (hb : 16 * (Fintype.card (Plaquette 4 (doubleIndex (scaleIndex n j))) * |β|) ≤ (k : ℝ))
    (V W : Field n) :
    chain K n (j+1) (F * fineDensity (scaleIndex n j) β) V ≤
      Real.exp (loss k) * chain K n (j+1) (F * fineDensity (scaleIndex n j) β) W := by
  refine source_compare K (n := n) (j := j+1) hF hFp h hk (b := fun _ => β)
    (by rw [sum_const,card_univ,nsmul_eq_mul]; exact hb)
    (c := -(β * Fintype.card (Plaquette 4 (doubleIndex (scaleIndex n j))))) ?_ V W
  exact fine_exponent (scaleIndex n j) β

private lemma integrate_compare {G : C(Field (scaleIndex n j), ℝ)} {a : ℝ}
    (h : ∀ V W, chain K n j G V ≤ a * chain K n j G W) (V : Field n) :
    chain K n j G V ≤ a * (∫ U, G U) ∧ (∫ U, G U) ≤ a * chain K n j G V := by
  rw [← chain_partition K n j G]
  have hi := CompactTransferGap.IntegralKernel.integrable_continuous_fun
    (volume : Measure (Field n)) (chain K n j G).continuous
  constructor
  · have hh := integral_mono (integrable_const _) (hi.const_mul a) (h V)
    simpa [integral_const_mul] using hh
  · have hh := integral_mono hi (integrable_const _) (fun W => h W V)
    simpa [integral_const_mul] using hh

private lemma ratio_le {A B C D a : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ C)
    (hb : 0 < B) (hd : 0 < D) (hx : A ≤ a*C) (hy : D ≤ a*B) :
    A / B ≤ a^2 * (C / D) := by
  rw [← mul_div_assoc,div_le_div_iff₀ hb hd]
  exact (mul_le_mul hx hy hd.le (mul_nonneg ha hc)).trans_eq (by ring)

/-- Compare the normalized posterior of a nonnegative local mark
against its original Wilson expectation, at every terminal field. -/
theorem posterior_compare (hF : DependsOn E F) (hFp : 0 ≤ F)
    (h : E.card + 4*k < 7^j) (hk : 0 < k) (hb : 16 * ∑ p, |b p| ≤ (k : ℝ))
    {H : C(Field (scaleIndex n j), ℝ)} {c : ℝ}
    (hH : ∀ U, H U = Real.exp (source b U + c)) (V : Field n) :
    let T := chain K n j
    let posterior := T (F * H) V / T H V
    let original := (∫ U, F U * H U) / (∫ U, H U)
    posterior ≤ Real.exp (2 * loss k) * original ∧
    original ≤ Real.exp (2 * loss k) * posterior := by
  have hh : ∀ U, 0 < H U := fun U => (hH U).symm ▸ Real.exp_pos _
  have hn : 0 < ∫ U, H U := WilsonBlockElimination.partition_pos volume H hh
  have ho : DependsOn (∅ : Finset (Link 4 (scaleIndex n j))) (1 : C(Field (scaleIndex n j), ℝ)) :=
    fun _ _ _ => rfl
  have hi : ∀ V W, chain K n j H V ≤ Real.exp (loss k) * chain K n j H W := by
    simpa only [one_mul] using source_compare K ho zero_le_one
      (k := k) (by rw [card_empty]; omega) hk hb hH
  obtain ⟨hl,hr⟩ := integrate_compare K hi V
  have ht : 0 < chain K n j H V :=
    pos_of_mul_pos_right (hn.trans_le hr) (Real.exp_pos _).le
  obtain ⟨hp,hq⟩ := integrate_compare K (source_compare K hF hFp h hk hb hH) V
  have hf : 0 ≤ ∫ U, (F * H) U :=
    integral_nonneg fun U => mul_nonneg (hFp U) (hh U).le
  have hg : 0 ≤ chain K n j (F * H) V :=
    nonneg_of_mul_nonneg_right (hf.trans hq) (Real.exp_pos _)
  have he : Real.exp (2 * loss k) = Real.exp (loss k) ^ 2 := by
    rw [two_mul,Real.exp_add,pow_two]
  dsimp only
  rw [he]
  exact ⟨ratio_le (Real.exp_pos _).le hf ht hn hp hr,ratio_le (Real.exp_pos _).le hg hn ht hq hl⟩

end Mettapedia.QuantumTheory.YangMills.SU2WilsonBalanced
