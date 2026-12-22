import Mettapedia.QuantumTheory.YangMills.WilsonGaugeEnvelope
import Mettapedia.QuantumTheory.YangMills.CenteredWilsonEnvelope

/-!
# Gauge-orbit tests and local exponential moments

A test at one fixed observed field involves no integration over the
last noises. The input gauge may depend on the input field. The
observed field stays outside the expectation. Passing back to moments
uses only a precision ratio and the number of observed links.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory Real
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open SU2WilsonAveragedClassical (kernelCorrection)
open SU2WilsonSourceEnvelope (price)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open SU2CenteredBlock.Tree (Edge)
open Wall (Config)
open WilsonBlockElimination
open WilsonLocalResponse (DependsOn)
open WilsonPinnedIntegral (pin average_mul_of_local)
open Block (exponential probe)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)]
  {A T : Finset (Edge n)} {k : ℕ} {s ε δ R c : ℝ}

omit [∀ i, NeZero (n i)] in
theorem gauge_positive (k : ℕ) (T : Finset (Edge n)) (s : ℝ) (V : Config n)
    (U : Config (dilate k n)) : 0 < gaugeEnvelope k T s V U :=
  (exp_pos _).trans_le (gauge_trial T s V U)

omit [∀ i, NeZero (n i)] in
theorem soften (hε : 0 ≤ ε) (hu : ε ≤ 1) (T : Finset (Edge n)) (s : ℝ)
    (V : Config n) (U : Config (dilate k n)) (b : ℝ) :
    Real.exp ((1-ε)*b) * gaugeEnvelope k T ((1-ε)*s) V U ≤
      ((1-ε)*Real.exp b) * gaugeEnvelope k T s V U + ε := by
  let z := ((1-ε)*Real.exp b) * gaugeEnvelope k T s V U + ε
  have ha := sub_nonneg.mpr hu
  have hz : 0 ≤ z := add_nonneg (mul_nonneg (mul_nonneg ha (exp_pos _).le)
    (gauge_positive ..).le) hε
  rw [← le_div_iff₀' (exp_pos _)]
  change ‖(gaugeTest k T ((1-ε)*s) V).curry U‖ ≤ z / _
  apply (ContinuousMap.norm_le _ (div_nonneg hz (exp_pos _).le)).mpr
  intro g
  let d := price ((rectangle k n).center (CenteredWords.gauge (unit _) g U)) T V
  change ‖Real.exp (-((1-ε)*s)*d)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _), le_div_iff₀' (exp_pos _),← exp_add]
  have hl := gauge_trial T s V (CenteredWords.gauge (unit _) g U)
  rw [gauge_invariant k T s V g U] at hl
  have hv := convexOn_exp.2 (Set.mem_univ (b + -s*d)) (Set.mem_univ 0)
    ha hε (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one, exp_add] at hv
  rw [show (1-ε)*b + -((1-ε)*s)*d = (1-ε)*(b + -s*d) by ring]
  refine hv.trans ?_
  unfold z
  rw [←mul_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hl (mul_nonneg ha (exp_pos _).le)) _

theorem soften_mean (hε : 0 ≤ ε) (hu : ε ≤ 1)
    {W : C(Config (dilate k n),ℝ)} (hw : ∀ U, 0 < W U) (V : Config n)
    (h : Real.exp c * expectation volume W (gaugeEnvelope k T s V) ≤ 1) :
    Real.exp ((1-ε)*c) * expectation volume W (gaugeEnvelope k T ((1-ε)*s) V) ≤ 1 := by
  let G := gaugeEnvelope k T s V
  rw [← expectation_const_mul]
  refine (expectation_mono _ _ _ (ContinuousMap.const _ ((1-ε)*Real.exp c)*G +
    ContinuousMap.const _ ε * 1) hw fun U => ?_).trans ?_
  · simpa only [ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.const_apply,
      ContinuousMap.one_apply,mul_one] using! soften hε hu T s V U c
  · rw [expectation_add,expectation_const_mul,expectation_const_mul,expectation_one _ _ hw]
    dsimp only [G]
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu)]

/-- Integrating in a forest gauge costs exactly one radial Laplace
factor per remaining observed edge. -/
theorem integrate_test (hf : CanFix A)
    {W : C(Config n,ℝ)} (hg : Invariant W)
    (F : C(Config n,ℝ)) (hi : Invariant F) (hl : DependsOn T F)
    (h : ∀ V, (∀ l ∈ A, V l = 1) →
      Real.exp (F V + δ * freeCost (T \ A) V) *
        (partialMass T W V / (∫ U, W U)) ≤ Real.exp c) :
    expectation volume W (exponential 1 F) ≤
      Real.exp (c - (T \ A).card * kernelCorrection δ) := by
  let B := exponential 1 F
  have he : Invariant (W*B) := by
    intro g V
    simp only [ContinuousMap.mul_apply,hg g V,B,exponential,ContinuousMap.coe_mk,hi g V]
  have hb : DependsOn T B := by
    intro U V huv
    simp only [B,exponential,ContinuousMap.coe_mk,hl U V huv]
  change (∫ U, (W*B) U) / (∫ U, W U) ≤ _
  rw [← hf.mass (partial_invariant T he) 1 |>.trans
    (show (∫ V, partialMass T (W*B) V) = ∫ V, (W*B) V by
      rw [volume_pi]; exact WilsonPinnedIntegral.integral_average _ _ _)]
  rw [show partialMass T (W*B) = partialMass T W * B from average_mul_of_local volume T W B hb,
    partial_apply,← integral_div,sub_eq_add_neg, exp_add,← integral_cost,← integral_const_mul]
  let Z := ((partialMass T W * B).comp (WilsonPinnedIntegral.pinMap A)).curry 1
  apply integral_mono ((integrable_continuous_fun volume Z.continuous).div_const _)
    ((integrable_continuous_fun volume (cost (T \ A) δ).continuous).const_mul _)
  intro U
  let V := pin A (1 : Config n) U
  have hd : cost (T \ A) δ U = Real.exp (-(δ * freeCost (T \ A) V)) := by
    have hu : freeCost (T \ A) V = freeCost (T \ A) U := by
      refine sum_congr rfl fun l hl => ?_
      simp [V,pin,(mem_sdiff.mp hl).2]
    rw [hu, ← neg_mul]
    rfl
  change partialMass T W V * Real.exp (1 * F V) / (∫ X, W X) ≤ Real.exp c * cost (T \ A) δ U
  rw [hd, exp_neg,← div_eq_mul_inv, le_div_iff₀ (exp_pos _),one_mul]
  have hh := h V fun l hl => by simp [V,pin,hl]
  rw [exp_add] at hh
  refine le_trans (le_of_eq ?_) hh
  ring

/-- A sufficient local source test under the law before the last
integration. The loss is independent of the number of untested edges
and remains bounded per tested edge when the precision ratio is fixed. -/
theorem source_of_orbit (hf : CanFix A) (hA : A ⊆ T)
    (β : ℝ) (r : Schedule) (k : ℕ) (hs : 0 ≤ s) (hε : 0 < ε) (hu : ε ≤ 1)
    (hδ : 0 ≤ δ) (hR : 1 ≤ R) (hr : s ≤ R*((1-ε)*δ))
    (F : C(Config n,ℝ)) (hi : Invariant F) (hl : DependsOn T F)
    (h : ∀ V, (∀ l ∈ A, V l = 1) →
      Real.exp (F V + δ * freeCost (T \ A) V) *
        expectation volume (evolve β (dilate k n) r) (gaugeEnvelope k T s V) ≤ Real.exp c) :
    expectation volume (evolve β n ((k,s)::r)) (exponential (1-ε) F) ≤
      Real.exp ((1-ε)*c + (T \ A).card * (3/2*log R) - A.card * (3/2*log ε)) := by
  let G := ContinuousMap.const (Config n) (1-ε)*F
  have he : exponential (1-ε) F = exponential 1 G := by
    ext V
    simp [G,exponential]
  rw [he]
  refine (integrate_test hf (T := T) (evolve_gauge β n ((k,s)::r)) G
    (fun g V => by simp only [G,ContinuousMap.mul_apply,ContinuousMap.const_apply,hi g V])
    (fun V U he => by simp only [G,ContinuousMap.mul_apply,ContinuousMap.const_apply,hl V U he])
    (c := (1-ε)*c + orbitCharge s ε A T) (δ := (1-ε)*δ) ?_).trans ?_
  · intro V hv
    let x := F V + δ * freeCost (T \ A) V
    let W := evolve β (dilate k n) r
    have hh : Real.exp (x-c) * expectation volume W (gaugeEnvelope k T s V) ≤ 1 := by
      rw [exp_sub,div_mul_eq_mul_div,div_le_one (exp_pos _)]
      exact h V hv
    have hm := soften_mean hε.le hu (evolve_pos β (dilate k n) r) V hh
    refine (mul_le_mul_of_nonneg_left (generated_orbit hf hA β r k hs hε hu V)
      (exp_pos _).le).trans ?_
    have hj := mul_le_mul_of_nonneg_left hm
      (exp_pos ((1-ε)*c + orbitCharge s ε A T)).le
    rw [mul_one,←mul_assoc,←exp_add] at hj
    rw [←mul_assoc,←exp_add]
    refine le_trans (le_of_eq ?_) hj
    simp only [G,x,ContinuousMap.mul_apply,ContinuousMap.const_apply]
    congr 2
    ring
  · refine exp_le_exp.mpr ?_
    unfold orbitCharge
    have hh := correction_gap (mul_nonneg (sub_nonneg.mpr hu) hδ) hR hr
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (T \ A).card)]

open SU2WilsonAveragedKernel (frame pairing_frame)

omit [∀ i, NeZero (n i)] in
theorem gauge_price (T : Finset (Edge n)) (U : Config (dilate k n))
    (V : Config n) (g : Box (dilate k n) → SU2) :
    price ((rectangle k n).center (CenteredWords.gauge (unit _) g U))
      T (CenteredWords.gauge (unit _) (g ∘ anchor k n) V) =
      price ((rectangle k n).center U) T V := by
  let B := rectangle k n
  change price (B.center (CenteredWords.gauge B.fine g U))
    T (CenteredWords.gauge B.coarse (g ∘ B.anchor) V) = price (B.center U) T V
  refine sum_congr rfl fun l _ => ?_
  rw [B.center_gauge,(frame _ _).norm_map]
  simp only [CenteredWords.gauge,Function.comp_apply,pairing_frame]

omit [∀ i, NeZero (n i)] in
theorem orbit_le_envelope (F : C(Config n,ℝ)) (hi : Invariant F)
    (T : Finset (Edge n)) (s a : ℝ) (V : Config n) (U : Config (dilate k n)) :
    Real.exp (s * (a * F V)) * gaugeEnvelope k T s V U ≤
      (rectangle k n).envelope s a 1 T F U := by
  rw [← le_div_iff₀' (exp_pos _)]
  let B := rectangle k n
  have hn : 0 ≤ B.envelope s a 1 T F U := norm_nonneg ((B.payoff s a 1 T F).curry U)
  change ‖(gaugeTest k T s V).curry U‖ ≤ _
  apply (ContinuousMap.norm_le _ (div_nonneg hn (exp_pos _).le)).mpr
  intro g
  let f := g ∘ anchor k n
  let X := CenteredWords.gauge (unit _) f⁻¹ V
  have he : CenteredWords.gauge (unit _) f X = V := by
    funext l
    simp [X,CenteredWords.gauge,mul_assoc]
  have hp := gauge_price T U X g
  rw [show g ∘ anchor k n = f from rfl,he] at hp
  change ‖Real.exp (-s * price ((rectangle k n).center
    (CenteredWords.gauge (unit _) g U)) T V)‖ ≤ _
  rw [hp,Real.norm_eq_abs,abs_of_pos (exp_pos _), le_div_iff₀' (exp_pos _),← exp_add]
  have hm := ((B.payoff s a 1 T F).curry U).norm_coe_le_norm X
  change ‖Real.exp (s*(a*F X-1*price (B.center U) T X))‖ ≤ _ at hm
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),hi f⁻¹ V,one_mul,mul_sub] at hm
  rw [neg_mul, ← sub_eq_add_neg]
  exact hm

/-- Necessity for gauge-invariant, positively weighted Wilson probes.
The four edges of each individual loop must be distinct. Different
loops can share edges and the gauge is common to all of them. -/
theorem orbit_of_source (β : ℝ) (r : Schedule) (k : ℕ) (hs : 0 ≤ s)
    {J : Type} (P : Finset J) (e : J → Fin 4 → Edge n) (w : J → ℝ)
    (he : ∀ p ∈ P, Function.Injective (e p)) (hw : ∀ p ∈ P, 0 ≤ w p)
    (hT : ∀ p ∈ P, ∀ i, e p i ∈ T) (hi : Invariant (probe P e w))
    (hε : 0 < ε) (hu : ε ≤ 1) (V : Config n) :
    Real.exp (s * ((1-ε)*probe P e w V)) *
        expectation volume (evolve β (dilate k n) r) (gaugeEnvelope k T s V) ≤
      Real.exp (T.card * kernelCorrection (6/ε)) *
        expectation volume (evolve β n ((k,s)::r)) (exponential s (probe P e w)) := by
  rw [← expectation_const_mul]
  refine le_trans ?_ (generated_envelopes β r k hs P e w he hw T hT hε hu).1
  exact expectation_mono _ _ _ _ (evolve_pos β (dilate k n) r)
    (orbit_le_envelope _ hi T s (1-ε) V)

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume
