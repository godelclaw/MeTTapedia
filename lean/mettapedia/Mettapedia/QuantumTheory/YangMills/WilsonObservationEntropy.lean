import Mettapedia.QuantumTheory.YangMills.WilsonObservationVolume

/-!
# Local comparison with the identity observation

Pin a forest to the identity and compare the remaining observed links
with independent one-link Wilson weights at the rotation parameter.
The product normalization cancels exactly against the bound from
paired rotations. Only a first moment of the free edge costs remains.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory Real
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume

open CenteredConnectors
open SU2WilsonBlockPilot (SU2)
open SU2CenteredBlock.Tree (Edge)
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2WilsonAveragedClassical (kernelCorrection)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open Wall (Config)
open WilsonBlockElimination (partition_pos)
open WilsonPinnedIntegral (pin pinMap average_local average_nested)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)]
  {W : C(Config n,ℝ)} {z : ℝ} {S T : Finset (Edge n)}

theorem CanFix.mass (hf : CanFix S) (hg : Invariant W) (U) :
    partialMass S W U = ∫ V, W V := by
  have he (V) : partialMass S W V = partialMass S W 1 := by
    obtain ⟨g,hr⟩ := hf V
    rw [← partial_invariant S hg g V]
    exact average_local _ _ _ _ _ hr
  have hi : (∫ V, partialMass S W V) = ∫ V, W V := by
    rw [volume_pi]
    exact WilsonPinnedIntegral.integral_average _ _ W
  rw [← hi,he]
  simp_rw [he]
  simp

theorem CanFix.peak (hf : CanFix S) (hg : Invariant W)
    (hw : ∀ U, 0 < W U) (hp : PairBound W z) (hs : S ⊆ T) (U) :
    log (partialMass T W U) ≤ log (∫ V, W V) + (T \ S).card * kernelCorrection z := by
  have hu := hp.increment hw hs U
  rwa [hf.mass hg] at hu

def freeCost (L : Finset (Edge n)) : C(Config n,ℝ) :=
  ⟨fun X => ∑ i ∈ L, potential (X i), by fun_prop⟩

private lemma entropy_scalar {m d c y : ℝ} (hm : 0 < m)
    (h : 2*log m ≤ y + c + 2*d) :
    (c-y) * m ≤ 2*(Real.exp (c-d) - m) + 4*(m*d) := by
  have hb := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (c-d-log m)) hm.le
  rw [exp_sub,exp_log hm,div_mul_cancel₀ _ hm.ne'] at hb
  linarith only [mul_le_mul_of_nonneg_right h hm.le,hb]

private lemma entropy_point (hf : CanFix S) (hg : Invariant W)
    (hw : ∀ U, 0 < W U) (hp : PairBound W z) (hs : S ⊆ T) (X : Config n) :
    let c := log (∫ V, W V) + (T \ S).card * kernelCorrection z
    let m := partialMass T W (pin S 1 X)
    (c - log (partialMass T W 1))*m ≤
      2 * (Real.exp c * cost (T \ S) z X - m) + 4*z*(m*freeCost (T \ S) X) := by
  let Y := pin (T \ S) X 1
  have hn : ∀ l ∉ T, Y l = 1 := fun l hl => by simp [Y,pin,hl]
  have hy : ∑ l, potential (Y l) = freeCost (T \ S) X := by
    have hz : potential (1:SU2) = 0 := by
      have hh := SU2WilsonCoordinates.norm_quaternion_sub_one_sq (1:SU2)
      simp at hh
      linarith
    change _ = ∑ l ∈ T \ S, potential (X l)
    rw [← show univ.filter (fun l => l ∈ T \ S) = T \ S by ext; simp, sum_filter]
    refine sum_congr rfl fun l _ => ?_
    by_cases h : l ∈ T \ S <;> simp [Y,pin,h,hz]
  have he : partialMass T W Y = partialMass T W (pin S 1 X) := by
    apply average_local
    intro l hl
    by_cases h : l ∈ S <;> simp [Y,pin,h,hl]
  have hh := hp.pinned hw T Y Y hn
  rw [inv_mul_cancel,hy,he] at hh
  have hu := hf.peak hg hw hp hs (Y*Y)
  let c := log (∫ V, W V) + (T \ S).card * kernelCorrection z
  have hd := entropy_scalar (partial_pos T hw (pin S 1 X))
    (d := z * freeCost (T \ S) X) (c := c) (y := log (partialMass T W 1))
    (by unfold c; linarith only [hh,hu])
  rw [sub_eq_add_neg c (z * freeCost (T \ S) X), exp_add] at hd
  simp only [c,cost,freeCost,ContinuousMap.coe_mk,neg_mul] at hd ⊢
  linarith only [hd]

private def branch (S T : Finset (Edge n)) (W : C(Config n,ℝ)) : C(Config n,ℝ) :=
  ((partialMass T W).comp (pinMap S)).curry 1

private theorem branch_mass (hf : CanFix S) (hg : Invariant W) (hs : S ⊆ T) :
    (∫ X, branch S T W X) = ∫ V, W V := by
  have he : partialMass S (partialMass T W) = partialMass S W := average_nested _ hs _
  rw [← hf.mass hg 1,← he,partial_apply]
  rfl

private theorem branch_cost (hf : CanFix S) (hg : Invariant W) (hw : ∀ U, 0 < W U)
    (hs : S ⊆ T) (D : C(Config n,ℝ)) (hd : Invariant D)
    (hD : ∀ V, (∀ l ∈ S, V l = 1) → freeCost (T \ S) V ≤ D V) :
    (∫ X, branch S T W X * freeCost (T \ S) X) ≤ ∫ V, W V * D V := by
  have hi : Invariant (W*D) := fun g U => congrArg₂ (· * ·) (hg g U) (hd g U)
  refine le_trans ?_ (branch_mass hf hi hs).le
  apply integral_mono (integrable_continuous_fun _ ((branch S T W).continuous.mul
    (freeCost (T \ S)).continuous)) (integrable_continuous_fun _ (branch S T (W*D)).continuous)
  intro X
  let U := pin S (1 : Config n) X
  change partialMass T W U * freeCost (T \ S) X ≤ partialMass T (W*D) U
  rw [partial_apply,partial_apply,← integral_mul_const]
  apply integral_mono ((integrable_continuous_fun _
    (((W.comp (pinMap T)).curry U).continuous)).mul_const _)
    (integrable_continuous_fun _ ((((W*D).comp (pinMap T)).curry U).continuous))
  intro V
  change W (pin T U V) * _ ≤ W (pin T U V) * D (pin T U V)
  apply mul_le_mul_of_nonneg_left _ (hw _).le
  refine le_trans ?_ (hD _ fun l hl => by simp [U,pin,hl,hs hl])
  refine le_of_eq (sum_congr rfl fun l hl => ?_)
  obtain ⟨hl,hn⟩ := mem_sdiff.mp hl
  simp [U,pin,hl,hn]

/-- A gauge-invariant majorant for the free links is needed only in
the gauge where all edges in S are the identity. -/
theorem identity_cost (hf : CanFix S) (hg : Invariant W) (hw : ∀ U, 0 < W U)
    (hp : PairBound W z) (hz : 0 ≤ z) (hs : S ⊆ T)
    (D : C(Config n,ℝ)) (hd : Invariant D)
    (hD : ∀ V, (∀ l ∈ S, V l = 1) → freeCost (T \ S) V ≤ D V) :
    log (∫ V, W V) + (T \ S).card * kernelCorrection z ≤
      log (partialMass T W 1) + 4*z * ((∫ V, W V * D V)/(∫ V, W V)) := by
  let c := log (∫ V, W V) + (T \ S).card * kernelCorrection z
  let M := branch S T W
  let C := cost (T \ S) z
  let D' := freeCost (T \ S)
  have he : Real.exp c * (∫ X, C X) = ∫ V, W V := by
    rw [show (∫ X, C X) = _ from integral_cost _ _,← exp_add]
    unfold c
    rw [add_neg_cancel_right,exp_log (partition_pos volume _ hw)]
  have hm := branch_mass hf hg hs
  have hd' := mul_le_mul_of_nonneg_left (branch_cost hf hg hw hs D hd hD)
    (show 0 ≤ 4*z by positivity)
  have hh : (c - log (partialMass T W 1)) * (∫ X, M X) ≤
      2 * (Real.exp c * (∫ X, C X) - ∫ X, M X) + 4*z*(∫ X, M X * D' X) := by
    have hi := integrable_continuous_fun volume M.continuous
    have hj := integrable_continuous_fun volume C.continuous
    have hk := integrable_continuous_fun volume (M.continuous.mul D'.continuous)
    have hp1 : Integrable (fun x => 2 * (Real.exp c * C x - M x)) volume :=
      ((hj.const_mul _).sub hi).const_mul _
    have hp2 : Integrable (fun x => 4*z * (M x * D' x)) volume := hk.const_mul _
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hj.const_mul _) hi,
      ← integral_const_mul, ← integral_const_mul, ← integral_add hp1 hp2]
    exact integral_mono (hi.const_mul _) (hp1.add hp2) (entropy_point hf hg hw hp hs)
  rw [he,show (∫ X, M X) = _ from hm,sub_self,mul_zero,zero_add] at hh
  rw [← sub_le_iff_le_add',← mul_div_assoc]
  exact (le_div_iff₀ (partition_pos volume _ hw)).mpr (hh.trans hd')

/-- The number of free coordinates, including all gauge volume terms,
has canceled. A second weight can include a source on any region. -/
theorem local_comparison (hf : CanFix S) (hg : Invariant W) (hw : ∀ U, 0 < W U)
    (hp : PairBound W z) (hz : 0 ≤ z) (hs : S ⊆ T)
    (D : C(Config n,ℝ)) (hd : Invariant D)
    (hD : ∀ V, (∀ l ∈ S, V l = 1) → freeCost (T \ S) V ≤ D V)
    {Z : C(Config n,ℝ)} (hZ : Invariant Z) (hv : ∀ U, 0 < Z U)
    (hb : PairBound Z z) (U) :
    log (partialMass T Z U) - log (partialMass T W 1) ≤
      log (∫ V, Z V) - log (∫ V, W V) + 4*z * ((∫ V, W V * D V)/(∫ V, W V)) := by
  linarith only [hf.peak hZ hv hb hs U,identity_cost hf hg hw hp hz hs D hd hD]

theorem local_source (hf : CanFix S) (hg : Invariant W) (hw : ∀ U, 0 < W U)
    (hp : PairBound W z) (hz : 0 ≤ z) (hs : S ⊆ T)
    (D : C(Config n,ℝ)) (hd : Invariant D)
    (hD : ∀ V, (∀ l ∈ S, V l = 1) → freeCost (T \ S) V ≤ D V)
    {Z : C(Config n,ℝ)} (hZ : Invariant Z) (hv : ∀ U, 0 < Z U)
    (hb : PairBound Z z) (U : Config n) {e : ℝ}
    (he : ∀ X, (∀ l ∈ T, X l = U l) → W X * Real.exp e ≤ Z X) :
    log (partialMass T W U) - log (partialMass T W 1) + e ≤
      log (∫ V, Z V) - log (∫ V, W V) + 4*z * ((∫ V, W V * D V)/(∫ V, W V)) := by
  have ha : partialMass T W U * Real.exp e ≤ partialMass T Z U := by
    rw [partial_apply,partial_apply,← integral_mul_const]
    apply integral_mono ((integrable_continuous_fun _
      (((W.comp (pinMap T)).curry U).continuous)).mul_const _)
      (integrable_continuous_fun _ (((Z.comp (pinMap T)).curry U).continuous))
    intro X
    exact he (pin T U X) (fun l hl => by simp [pin,hl])
  have hl := log_le_log (mul_pos (partial_pos T hw U) (exp_pos _)) ha
  rw [log_mul (partial_pos T hw U).ne' (exp_pos _).ne',log_exp] at hl
  linarith only [hl,local_comparison hf hg hw hp hz hs D hd hD hZ hv hb U]

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume
