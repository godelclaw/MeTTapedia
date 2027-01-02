import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.Ring

/-!
# Propagation of the support of an analytic heat trace

A detected set of states cannot disappear at just one point of an
analytic family. The individual state labels and energies need no
regularity. The hypotheses involve traces at arbitrarily short times.
The index type may depend on the parameter.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace Mettapedia.Analysis.ThermalSupport

/-- Each power may use a different local majorant and a different constant. -/
theorem eq_zero_of_all_powers {I : Set ℝ} (ho : IsOpen I) (hc : IsPreconnected I)
    {a : ℝ} (ha : a ∈ I) {F : ℝ → ℝ} (hF : AnalyticOnNhd ℝ F I)
    (hp : ∀ n : ℕ, ∃ (G : ℝ → ℝ) (C : ℝ), AnalyticAt ℝ G a ∧ G a = 0 ∧
        ∀ x ∈ I, |F x| ≤ C * |G x| ^ (n + 1)) :
    EqOn F 0 I := by
  refine hF.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc ha ?_
  change ∀ᶠ x in 𝓝 a, F x = 0
  by_contra hn
  obtain ⟨n, f, hf, hf0, he⟩ :=
    (hF a ha).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  obtain ⟨G, C, hG, hG0, hb⟩ := hp n
  let g := dslope G a
  have hg : ContinuousAt g a := continuousAt_dslope_same.mpr hG.differentiableAt
  have ht : ContinuousAt (fun x => C * |x - a| * |g x| ^ (n + 1)) a :=
    (continuousAt_const.mul (continuousAt_id.sub continuousAt_const).abs).mul (hg.abs.pow (n+1))
  have hz : |f a| ≤ C * |a - a| * |g a| ^ (n + 1) := by
    refine le_of_tendsto_of_tendsto
      (tendsto_nhdsWithin_of_tendsto_nhds (s := {a}ᶜ) hf.continuousAt.abs)
      (tendsto_nhdsWithin_of_tendsto_nhds ht) ?_
    filter_upwards [eventually_mem_nhdsWithin,
      he.filter_mono nhdsWithin_le_nhds, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ha)]
      with x hxa hx hxi
    have hgx : G x = (x - a) * g x := by
      simpa [hG0, g] using (sub_smul_dslope G a x).symm
    apply (mul_le_mul_iff_right₀ (pow_pos (abs_pos.mpr
      (sub_ne_zero.mpr (show x ≠ a from hxa))) n)).mp
    have hi := hb x hxi
    rw [hx, smul_eq_mul, abs_mul, abs_pow, hgx, abs_mul, mul_pow, pow_succ |x - a|] at hi
    exact hi.trans_eq (by ring)
  exact (abs_pos.mpr hf0).not_ge (by simpa using hz)

/-- The shorter time is divided by the power. The larger test must be at
least one at every atom where the smaller test is positive. -/
theorem sum_le_pow {ι : Type*} (n : ℕ) {w f g : ι → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, f i ≤ C) (hg : ∀ i, 0 ≤ g i)
    (hfg : ∀ i, 0 < f i → 1 ≤ g i)
    (hF : Summable fun i => f i * w i ^ (n + 1))
    (hG : Summable fun i => g i * w i) :
    (∑' i, f i * w i ^ (n + 1)) ≤ C * (∑' i, g i * w i) ^ (n + 1) := by
  let S := ∑' i, g i * w i
  have hn (i) := mul_nonneg (hg i) (hw i)
  have hS : 0 ≤ S := tsum_nonneg hn
  calc
    _ ≤ ∑' i, C * S ^ n * (g i * w i) := by
      refine hF.tsum_le_tsum (fun i => ?_) (hG.mul_left _)
      by_cases hi : 0 < f i
      · have hwi : w i ≤ g i * w i := le_mul_of_one_le_left (hw i) (hfg i hi)
        have his : w i ≤ S := hwi.trans (hG.le_tsum i (fun j _ => hn j))
        rw [pow_succ, ← mul_assoc]
        exact mul_le_mul (mul_le_mul (hf i) (pow_le_pow_left₀ (hw i) his n)
          (pow_nonneg (hw i) _) hc) hwi (hw i) (mul_nonneg hc (pow_nonneg hS _))
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi)
          (pow_nonneg (hw i) _)) (mul_nonneg (mul_nonneg hc (pow_nonneg hS _)) (hn i))
    _ = _ := by rw [hG.tsum_mul_left, pow_succ, mul_assoc]

/-- If the larger test misses the entire spectrum at one parameter, the
smaller one misses the spectrum everywhere on the connected interval.
Analyticity for the larger test is needed only at the reference point. -/
theorem propagate {I : Set ℝ} (ho : IsOpen I) (hc : IsPreconnected I)
    {a : ℝ} (ha : a ∈ I)
    {ι : ℝ → Type*} (E f g : (x : ℝ) → ι x → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x ∈ I, ∀ i, 0 ≤ f x i ∧ f x i ≤ C)
    (hg : ∀ x ∈ I, ∀ i, 0 ≤ g x i)
    (hfg : ∀ x ∈ I, ∀ i, 0 < f x i → 1 ≤ g x i)
    (hs : ∀ x ∈ I, Summable fun i => f x i * Real.exp (-E x i))
    (ht : ∀ x ∈ I, ∀ n : ℕ, Summable fun i => g x i * Real.exp (-E x i / (n + 1 : ℝ)))
    (hF : AnalyticOnNhd ℝ (fun x => ∑' i, f x i * Real.exp (-E x i)) I)
    (hG : ∀ n : ℕ, AnalyticAt ℝ
      (fun x => ∑' i, g x i * Real.exp (-E x i / (n + 1 : ℝ))) a)
    (h0 : ∀ i, g a i = 0) : ∀ x ∈ I, ∀ i, f x i = 0 := by
  have hn (x) (hx : x ∈ I) (i) := mul_nonneg (hf x hx i).1 (Real.exp_pos (-E x i)).le
  have h := eq_zero_of_all_powers ho hc ha hF
  have hZ : EqOn (fun x => ∑' i, f x i * Real.exp (-E x i)) 0 I := by
    refine h fun n => ⟨_, C, hG n, by simp [h0], ?_⟩
    intro x hx
    let w := fun i => Real.exp (-E x i / (n + 1 : ℝ))
    have hw (i) : w i ^ (n + 1) = Real.exp (-E x i) := by
      unfold w
      rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity)]
    rw [abs_of_nonneg (tsum_nonneg (hn x hx)), abs_of_nonneg
      (tsum_nonneg (fun i => mul_nonneg (hg x hx i) (Real.exp_pos _).le))]
    have hsum : Summable fun i => f x i * w i ^ (n + 1) := by
      simpa only [hw] using (show Summable (fun i => f x i * Real.exp (-E x i)) from hs x hx)
    have hm := sum_le_pow n hC (fun i => (Real.exp_pos _).le : ∀ i, 0 ≤ w i)
      (fun i => (hf x hx i).2) (hg x hx) (hfg x hx) hsum (ht x hx n)
    simp_rw [← hw]
    exact hm
  intro x hx i
  have hi := (hs x hx).le_tsum i (fun j _ => hn x hx j)
  have hi : f x i * Real.exp (-E x i) ≤ 0 := hi.trans_eq (hZ hx)
  exact le_antisymm (nonpos_of_mul_nonpos_left hi (Real.exp_pos _)) (hf x hx i).1

end Mettapedia.Analysis.ThermalSupport
