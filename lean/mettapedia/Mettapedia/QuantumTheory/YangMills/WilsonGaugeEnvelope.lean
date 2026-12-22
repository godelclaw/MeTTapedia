import Mettapedia.QuantumTheory.YangMills.WilsonObservationEntropy
import Mettapedia.QuantumTheory.YangMills.SU2WilsonSourceEnvelope

/-!
# Optimizing the gauge before integrating the last Wilson noises

For a fixed link prescription, maximize the exponential of the negative
kernel discrepancy over a common site gauge. The preceding generated
law is integrated exactly. A forest in the prescription carries
normalized kernels, leaving a peak charge only on the remaining links.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory Real
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open SU2WilsonAveragedKernel (rho rho_pos pairing abs_pairing_le)
open SU2WilsonAveragedClassical (kernelCorrection relativeKernelCost relativeKernelCost_ge)
open SU2WilsonSourceEnvelope (price)
open SU2WilsonForwardNoise (one_link square)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open SU2CenteredBlock.Tree (Edge)
open Wall (Config)
open Exterior (restricted peak_eq)
open WilsonBlockElimination (expectation partition_pos)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)]
  {A T : Finset (Edge n)} {k : ℕ} {s ε : ℝ}

theorem pinned_output (T : Finset (Edge n)) (s : ℝ)
    (W : C(Config (dilate k n),ℝ)) (V : Config n) :
    partialMass T ((rectangle k n).output s W) V =
      ∫ U, W U * restricted k n (fun _ => s) T (V,U) := by
  rw [← Exterior.update_one,partialMass,Exterior.average_update T _ W V (fun _ _ _ => rfl)]
  simp

theorem output_invariant {W : C(Config (dilate k n),ℝ)} (hw : Invariant W) (s : ℝ) :
    Invariant ((rectangle k n).output s W) := by
  intro g V
  let f := Function.extend (anchor k n) g (fun _ => 1)
  have he : f ∘ (rectangle k n).anchor = g :=
    funext fun x => (anchor_inj k n).extend_apply g (fun _ => 1) x
  have hh := (rectangle k n).output_gauge s _ f (hw f) V
  rw [he] at hh
  exact hh

def gaugeTest (k : ℕ) (T : Finset (Edge n)) (s : ℝ) (V : Config n) :
    C(Config (dilate k n) × (Box (dilate k n) → SU2),ℝ) :=
  ⟨fun u => Real.exp (-s * price
    ((rectangle k n).center (CenteredWords.gauge (unit _) u.2 u.1)) T V), by
    have hc : Continuous (fun u : Config (dilate k n) × (Box (dilate k n) → SU2) =>
        CenteredWords.gauge (unit _) u.2 u.1) := by
      unfold CenteredWords.gauge
      fun_prop
    unfold price pairing
    fun_prop⟩

def gaugeEnvelope (k : ℕ) (T : Finset (Edge n)) (s : ℝ) (V : Config n) :
    C(Config (dilate k n),ℝ) :=
  ⟨fun U => ‖(gaugeTest k T s V).curry U‖, (gaugeTest k T s V).curry.continuous.norm⟩

omit [∀ i, NeZero (n i)] in
theorem gauge_trial (T : Finset (Edge n)) (s : ℝ) (V : Config n) (U : Config (dilate k n)) :
    Real.exp (-s * price ((rectangle k n).center U) T V) ≤ gaugeEnvelope k T s V U := by
  have hh := ((gaugeTest k T s V).curry U).norm_coe_le_norm 1
  have he : CenteredWords.gauge (unit _) 1 U = U := by ext; simp [CenteredWords.gauge]
  change ‖Real.exp (-s * price ((rectangle k n).center
    (CenteredWords.gauge (unit _) 1 U)) T V)‖ ≤ _ at hh
  rwa [he, Real.norm_eq_abs,abs_of_pos (exp_pos _)] at hh

omit [∀ i, NeZero (n i)] in
theorem gauge_invariant (k : ℕ) (T : Finset (Edge n)) (s : ℝ) (V : Config n) :
    Invariant (gaugeEnvelope k T s V) := by
  intro g U
  let p := gaugeTest k T s V
  have he (f) : p.curry (CenteredWords.gauge (unit _) g U) f = p.curry U (f*g) := by
    have ha : CenteredWords.gauge (unit _) f (CenteredWords.gauge (unit _) g U) =
        CenteredWords.gauge (unit _) (f*g) U := by
      funext l
      simp only [CenteredWords.gauge,Pi.mul_apply,mul_inv_rev,mul_assoc]
    simp only [p, ContinuousMap.curry_apply, gaugeTest,ContinuousMap.coe_mk,ha]
  change ‖p.curry (CenteredWords.gauge (unit _) g U)‖ = ‖p.curry U‖
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro f
    rw [he]
    exact (p.curry U).norm_coe_le_norm _
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro f
    have hh := (p.curry (CenteredWords.gauge (unit _) g U)).norm_coe_le_norm (f*g⁻¹)
    rw [he,inv_mul_cancel_right] at hh
    exact hh

def orbitCharge (s ε : ℝ) (A T : Finset (Edge n)) :=
  (T \ A).card * kernelCorrection s - A.card * (3/2 * log ε)

omit [∀ i, NeZero (n i)] in
theorem split_kernel (hA : A ⊆ T) (hs : 0 ≤ s) (hε : 0 < ε) (hu : ε ≤ 1)
    (V : Config n) (U : Config (dilate k n)) :
    restricted k n (fun _ => s) T (V,U) ≤
      Real.exp (orbitCharge s ε A T) * gaugeEnvelope k T ((1-ε)*s) V U *
        restricted k n (fun _ => ε*s) A (V,U) := by
  let q := (rectangle k n).center U
  let d (l) := ‖q l‖ - pairing (V l) (q l)
  let f (z : ℝ) (l) := log (rho z (q l) (V l)) + (1-ε)*s * d l
  have hh : ∑ l ∈ A, f s l ≤
      ∑ l ∈ A, (log (rho (ε*s) (q l) (V l)) - 3/2 * log ε) := by
    refine sum_le_sum fun l _ => ?_
    have ha := one_link hε hu hs (q l) (V l)
    unfold f d
    unfold square at ha
    linarith only [ha]
  have hi : ∑ l ∈ T \ A, f s l ≤ ∑ _l ∈ T \ A, kernelCorrection s := by
    refine sum_le_sum fun l _ => ?_
    have hq : ‖q l‖ ≤ 1 := norm_mean_le ..
    have ha := relativeKernelCost_ge hs hq (V l)
    rw [relativeKernelCost,peak_eq] at ha
    have hc := (abs_le.mp (abs_pairing_le (V l) (q l))).2
    unfold f d
    linarith only [ha,mul_nonneg (mul_nonneg hε.le hs) (sub_nonneg.mpr hc)]
  have he := add_le_add hi hh
  rw [sum_sdiff hA,sum_const,nsmul_eq_mul,sum_sub_distrib,sum_const,nsmul_eq_mul] at he
  unfold f at he
  rw [sum_add_distrib,←mul_sum] at he
  have hr (z : ℝ) (L : Finset (Edge n)) :
      0 < restricted k n (fun _ => z) L (V,U) :=
    prod_pos fun l _ => rho_pos ..
  have hl (z : ℝ) (L : Finset (Edge n)) :
      log (restricted k n (fun _ => z) L (V,U)) =
        ∑ l ∈ L, log (rho z (q l) (V l)) :=
    log_prod fun l _ => (rho_pos ..).ne'
  have hg := gauge_trial T ((1-ε)*s) V U
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg (exp_pos _).le) (hr (ε*s) A).le)
  rw [← exp_add]
  apply (Real.log_le_log_iff (hr s T) (mul_pos (exp_pos _) (hr (ε*s) A))).mp
  rw [Real.log_mul (exp_pos _).ne' (hr _ _).ne',log_exp,hl,hl]
  change _ ≤ orbitCharge s ε A T + -((1-ε)*s)*(∑ l ∈ T, d l) + _
  unfold orbitCharge
  linarith only [he]


theorem orbit_bound (hf : CanFix A) (hA : A ⊆ T)
    {W : C(Config (dilate k n),ℝ)} (hg : Invariant W) (hw : ∀ U, 0 ≤ W U)
    (hs : 0 ≤ s) (hε : 0 < ε) (hu : ε ≤ 1) (V : Config n) :
    partialMass T ((rectangle k n).output s W) V ≤
      Real.exp (orbitCharge s ε A T) * ∫ U, W U * gaugeEnvelope k T ((1-ε)*s) V U := by
  let G := gaugeEnvelope k T ((1-ε)*s) V
  have hi : Invariant (W*G) := fun g U =>
    congrArg₂ (· * ·) (hg g U) (gauge_invariant k T ((1-ε)*s) V g U)
  change _ ≤ _ * ∫ U, (W*G) U
  rw [← (rectangle k n).partition (ε*s) (W*G),
    ← hf.mass (output_invariant hi (ε*s)) V,pinned_output,pinned_output,← integral_const_mul]
  apply integral_mono (integrable_continuous_fun _ (by fun_prop))
    (integrable_continuous_fun _ (by fun_prop))
  intro U
  refine (mul_le_mul_of_nonneg_left (split_kernel hA hs hε hu V U) (hw U)).trans_eq ?_
  simp only [ContinuousMap.mul_apply, G]
  ring

/-- All earlier integrations are kept in the preceding normalized law.
Only the observed edges outside the gauge fixing carry a peak cost. -/
theorem generated_orbit (hf : CanFix A) (hA : A ⊆ T)
    (β : ℝ) (r : Schedule) (k : ℕ) (hs : 0 ≤ s) (hε : 0 < ε) (hu : ε ≤ 1) (V : Config n) :
    partialMass T (evolve β n ((k,s)::r)) V / (∫ X, evolve β n ((k,s)::r) X) ≤
      Real.exp (orbitCharge s ε A T) * expectation volume (evolve β (dilate k n) r)
        (gaugeEnvelope k T ((1-ε)*s) V) := by
  rw [evolve, (rectangle k n).partition, expectation, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (orbit_bound hf hA (evolve_gauge β (dilate k n) r)
      (fun U => (evolve_pos β _ r U).le) hs hε hu V)
    (partition_pos volume _ (evolve_pos β (dilate k n) r)).le

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume
