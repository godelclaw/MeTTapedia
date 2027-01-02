import Mathlib.Analysis.Complex.ExponentialBounds
import Mettapedia.QuantumTheory.YangMills.SU2CenteredEvolution
/-!
# Positive polynomial bounds on the bare Wilson integrals

The shift by two units of plaquette cost gives a nonnegative argument
at every group element. Comparing the positive exponential series at
two arguments bounds the relative tail of every plaquette. A second
cube cancels the shift exactly, before taking any cutoff limit.
-/

set_option autoImplicit false
noncomputable section
open Real MeasureTheory Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.ThermalPolynomial

/-- An exponential polynomial of degree k. -/
def truncation (k : ℕ) (x : ℝ) : ℝ :=
  ∑ l ∈ range (k+1), x^l / (l.factorial : ℝ)

@[fun_prop] theorem continuous_truncation (k : ℕ) : Continuous (truncation k) := by
  unfold truncation
  fun_prop

private lemma tail (k : ℕ) (x : ℝ) :
    HasSum (fun n : ℕ => x^(n+(k+1)) / ((n+(k+1)).factorial : ℝ))
      (Real.exp x - truncation k x) := by
  rw [exp_eq_exp_ℝ]
  exact (hasSum_nat_add_iff' (k+1)).mpr (NormedSpace.expSeries_div_hasSum_exp x)

theorem truncation_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : truncation k x ≤ Real.exp x :=
  sub_nonneg.mp ((tail k x).nonneg (by intro n; positivity))

/-- The factor 4 in the tilted series leaves room for a relative
error of at most the inverse kth power of two. -/
theorem tilted_tail {x : ℝ} {k : ℕ} (hx : 0 ≤ x) (hk : 8*x ≤ k) :
    2^k * (Real.exp x - truncation k x) ≤ Real.exp x := by
  have ht := hasSum_le (by
      intro i
      rw [mul_pow, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (by omega)) (by positivity))
    ((tail k x).mul_left (4^k)) (tail k (4*x))
  have hn : 0 ≤ truncation k (4*x) := by
    unfold truncation
    exact sum_nonneg (fun _ _ => by positivity)
  have he : Real.exp (4*x) ≤ 2^k * Real.exp x := by
    rw [← exp_log (by norm_num : (0:ℝ) < 2), ← exp_nat_mul, ← exp_add, exp_le_exp]
    linarith only [hx,hk,mul_le_mul_of_nonneg_left
      (show 1/2 ≤ log 2 by linarith only [log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) k)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^k by positivity)
  rw [← mul_assoc, ← mul_pow, show (2:ℝ)*2 = 4 by norm_num]
  exact ht.trans ((sub_le_self _ hn).trans he)

def loss (k : ℕ) : ℝ := 2 / 2^k

theorem truncation_ge {x : ℝ} {k : ℕ} (hx : 0 ≤ x)
    (hk : 8*x ≤ k) (hk' : 0 < k) :
    Real.exp (x - loss k) ≤ truncation k x := by
  let c : ℝ := 1 / 2^k
  have hc : 0 < c := by unfold c; positivity
  have h₀ : c ≤ 1/2 := by
    exact one_div_le_one_div_of_le (by norm_num)
      (by simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hk')
  have he : 1 ≤ (1-c) * Real.exp (2*c) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp (2*c)) (by linarith))
    nlinarith
  have ht : Real.exp x - truncation k x ≤ c * Real.exp x := by
    unfold c
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
    exact tilted_tail hx hk
  rw [show loss k = 2*c by unfold c loss; ring, exp_sub, div_le_iff₀ (exp_pos _)]
  calc
    Real.exp x ≤ Real.exp x * ((1-c)*Real.exp (2*c)) := le_mul_of_one_le_right (exp_pos _).le he
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [ht]) (exp_pos _).le

open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential potential_bounds)
open CenteredConnectors (Axis)
open CenteredWords (Field)
open StrongCouplingCrossing (Plane)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

variable {X Y : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]

/-- Every geometric plaquette occurs once. -/
def density (e : Axis → X) (β : ℝ) (k : ℕ) : C(Field X SU2, ℝ) :=
  ⟨fun U => ∏ i : Plane 4 × X,
      truncation k (β * (2 - potential (face e U i.2 (i.1.1.1,false) (i.1.1.2,false)))),
    by unfold face; fun_prop⟩

private lemma product_exp (e : Axis → X) (U : Field X SU2) (β t : ℝ) :
    (∏ i : Plane 4 × X,
      Real.exp (β * (2 - potential (face e U i.2 (i.1.1.1,false) (i.1.1.2,false))) - t))
      = Real.exp (6 * Fintype.card X * (2*β-t)) * wilson e β U := by
  have hc : Fintype.card (Plane 4) = 6 := by decide
  simp only [← exp_sum, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_prod, hc, nsmul_eq_mul, wilson, ContinuousMap.coe_mk, ← exp_add]
  rw [Fintype.sum_prod_type]
  simp only [action, planeCost, Nat.cast_mul, Nat.cast_ofNat]
  congr 1
  ring

theorem pointwise (e : Axis → X) (U : Field X SU2) {β : ℝ} {k : ℕ}
    (hb : 0 ≤ β) (hk : 16*β ≤ k) (hk' : 0 < k) :
    Real.exp (6 * Fintype.card X * (2*β-loss k)) * wilson e β U ≤ density e β k U ∧
    density e β k U ≤ Real.exp (6 * Fintype.card X * (2*β)) * wilson e β U := by
  let x (i : Plane 4 × X) :=
    β * (2 - potential (face e U i.2 (i.1.1.1,false) (i.1.1.2,false)))
  have hx (i) : 0 ≤ x i :=
    mul_nonneg hb (sub_nonneg.mpr (potential_bounds _).2)
  have he (i) : 8*x i ≤ k := by
    refine le_trans ?_ hk
    unfold x
    linarith only [mul_nonneg hb (potential_bounds (face e U i.2
      (i.1.1.1,false) (i.1.1.2,false))).1]
  constructor
  · rw [← product_exp]
    exact prod_le_prod₀ (fun _ _ => (exp_pos _).le)
      (fun i _ => truncation_ge (hx i) (he i) hk')
  · have hh := product_exp e U β 0
    simp only [sub_zero] at hh
    rw [← hh]
    exact prod_le_prod₀ (fun i _ => (exp_pos _).le.trans (truncation_ge (hx i) (he i) hk'))
      (fun i _ => truncation_le k (hx i))

def partition (e : Axis → X) (β : ℝ) (k : ℕ) : ℝ :=
  ∫ U, density e β k U

private theorem bounds (e : Axis → X) {β : ℝ} {k : ℕ}
    (hb : 0 ≤ β) (hk : 16*β ≤ k) (hk' : 0 < k) :
    Real.exp (6 * Fintype.card X * (2*β-loss k)) * (∫ U, wilson e β U) ≤ partition e β k ∧
    partition e β k ≤ Real.exp (6 * Fintype.card X * (2*β)) * (∫ U, wilson e β U) := by
  have hw := integrable_continuous_fun volume (wilson e β).continuous
  have hd := integrable_continuous_fun volume (density e β k).continuous
  rw [← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono (hw.const_mul _) hd (fun U => (pointwise e U hb hk hk').1),
    integral_mono hd (hw.const_mul _) (fun U => (pointwise e U hb hk hk').2)⟩

theorem partition_pos (e : Axis → X) {β : ℝ} {k : ℕ}
    (hb : 0 ≤ β) (hk : 16*β ≤ k) (hk' : 0 < k) :
    0 < partition e β k :=
  lt_of_lt_of_le (mul_pos (exp_pos _) (WilsonBlockElimination.partition_pos volume
    (wilson e β) (fun _ => exp_pos _))) (bounds e hb hk hk').1

/-- The factor extracted from an individual integral is common per
site. The remaining log error is one-sided. -/
theorem log_partition (e : Axis → X) {β : ℝ} {k : ℕ}
    (hb : 0 ≤ β) (hk : 16*β ≤ k) (hk' : 0 < k) :
    let a := Real.log (partition e β k) - Real.log (∫ U, wilson e β U)
    6 * Fintype.card X * (2*β-loss k) ≤ a ∧ a ≤ 6 * Fintype.card X * (2*β) := by
  have hw := WilsonBlockElimination.partition_pos volume (wilson e β) (fun _ => exp_pos _)
  have hp := partition_pos e hb hk hk'
  obtain ⟨hl,hu⟩ := bounds e hb hk hk'
  have ha := log_le_log (mul_pos (exp_pos _) hw) hl
  have hd := log_le_log hp hu
  rw [Real.log_mul (exp_pos _).ne' hw.ne', log_exp] at ha hd
  exact ⟨le_sub_iff_add_le.mpr ha, sub_le_iff_le_add.mpr hd⟩

/-- On a pair of tori with volume ratio sixteen, the common shift
cancels. Either sign of the log error costs at most one full volume
of the larger torus. -/
theorem contrast (e : Axis → X) (f : Axis → Y)
    (hV : Fintype.card Y = 16 * Fintype.card X) {β : ℝ} {k : ℕ}
    (hb : 0 ≤ β) (hk : 16*β ≤ k) (hk' : 0 < k) :
    |Real.log ((partition e β k)^16 / partition f β k) -
      (16 * Real.log (∫ U, wilson e β U) - Real.log (∫ V, wilson f β V))| ≤
      96 * Fintype.card X * loss k := by
  have h₁ := log_partition e hb hk hk'
  have h₂ := log_partition f hb hk hk'
  rw [Real.log_div (pow_pos (partition_pos e hb hk hk') 16).ne'
    (partition_pos f hb hk hk').ne', Real.log_pow, abs_le]
  simp only [hV, Nat.cast_mul, Nat.cast_ofNat] at h₂ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

/-- A finite sufficient condition for the physical logarithmic test.
The last assumption is an independent cutoff comparison. -/
theorem pass (e : Axis → X) (f : Axis → Y)
    (hV : Fintype.card Y = 16 * Fintype.card X) {β D ε : ℝ} {k : ℕ}
    (hb : 0 ≤ β) (hk : 16*β ≤ k) (hk' : 0 < k)
    (hpoly : (partition e β k)^16 / partition f β k < 201/200)
    (hsmall : ε + 96 * Fintype.card X * loss k ≤ 1/200)
    (hcut : D ≤ 16 * Real.log (∫ U, wilson e β U) -
      Real.log (∫ V, wilson f β V) + ε) :
    D < 1/100 := by
  have ht := (abs_le.mp (contrast e f hV hb hk hk')).1
  have hl := log_le_sub_one_of_pos
    (div_pos (pow_pos (partition_pos e hb hk hk') 16) (partition_pos f hb hk hk'))
  linarith only [ht,hl,hpoly,hsmall,hcut]

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.ThermalPolynomial
