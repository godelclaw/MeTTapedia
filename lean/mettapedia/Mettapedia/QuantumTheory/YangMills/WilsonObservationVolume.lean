import Mettapedia.QuantumTheory.YangMills.WilsonSourceTest
import Mettapedia.QuantumTheory.YangMills.GaugeObservation

/-!
# Haar costs for arbitrary observed Wilson links

A paired rotation estimate passes to every marginal by Cauchy–Schwarz.
Reveal the links in two stages, first the observations and then their
complement at identity. The free coordinates from the two gauge
choices together save one link per site except at a single root.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory Real
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume

open CenteredConnectors
open SU2WilsonBlockPilot (SU2)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open SU2CenteredBlock.Tree (Edge)
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2WilsonAveragedClassical (kernelCorrection kernelCorrection_nonneg)
open Wall (Variation Config log_pair)
open WilsonPinnedIntegral (pin pinMap average_local average_nested)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)]
  {W : C(Config n,ℝ)} {z : ℝ} {S T : Finset (Edge n)}

def PairBound (W : C(Config n,ℝ)) (z : ℝ) :=
  ∀ X U, 2 * log (W U) - log (W (X*U)) - log (W (X⁻¹*U)) ≤
    2 * z * ∑ i, potential (X i)

theorem PairBound.pinned (hb : PairBound W z) (hw : ∀ U, 0 < W U) (S : Finset (Edge n))
    (X U : Config n) (hx : ∀ i ∉ S, X i = 1) :
    2 * log (partialMass S W U) - log (partialMass S W (X*U)) -
      log (partialMass S W (X⁻¹*U)) ≤ 2 * z * ∑ i, potential (X i) := by
  let F (A : Config n) := (W.comp (pinMap S)).curry A
  simp_rw [partial_apply]
  refine log_pair (F U) (F (X*U)) (F (X⁻¹*U)) (fun _ => hw _) (fun _ => hw _)
    (fun _ => hw _) ?_
  intro V
  have he : X * pin S U V = pin S (X*U) V := by
    funext l
    by_cases h : l ∈ S <;> simp [pin,h,hx]
  have hi : X⁻¹ * pin S U V = pin S (X⁻¹*U) V := by
    funext l
    by_cases h : l ∈ S <;> simp [pin,h,hx]
  have hh := hb X (pin S U V)
  rw [he,hi] at hh
  exact hh

private theorem partial_integral (W : C(Config n,ℝ)) (h : S ⊆ T) (U : Config n) :
    (∫ X : Config n, partialMass T W (pin (T \ S) X 1 * U)) = partialMass S W U := by
  have hm : MeasurePreserving (fun X : Config n => X*U) volume volume :=
    measurePreserving_pi (fun _ => volume) (fun _ => volume)
      (fun l => measurePreserving_mul_right volume (U l))
  let G := ((partialMass T W).comp (pinMap S)).curry U
  have hi := integral_map_of_stronglyMeasurable (μ := (volume : Measure (Config n)))
    hm.measurable G.continuous.stronglyMeasurable
  rw [hm.map_eq] at hi
  have he : partialMass S (partialMass T W) = partialMass S W := average_nested _ h _
  rw [← he,partial_apply]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun X => ?_)) hi.symm
  apply average_local
  intro l hl
  by_cases hs : l ∈ S <;> simp [pinMap,pin,hl,hs]

theorem PairBound.increment (hb : PairBound W z) (hw : ∀ U, 0 < W U) (h : S ⊆ T)
    (U : Config n) :
    log (partialMass T W U) ≤ log (partialMass S W U) + (T \ S).card * kernelCorrection z := by
  let F := cost (T \ S) z
  let G : C(Config n,ℝ) := ⟨fun X => partialMass T W (pin (T \ S) X 1 * U), by
    exact (partialMass T W).continuous.comp
      (((pinMap (T \ S)).continuous.comp (continuous_id.prodMk continuous_const)).mul
        continuous_const)⟩
  let H : C(Config n,ℝ) := ⟨fun X => G X⁻¹, by fun_prop⟩
  have hi : (∫ X, H X) = ∫ X, G X := by
    have hm := integral_map_of_stronglyMeasurable (μ := volume) (Exterior.preserving_inv n).measurable
      G.continuous.stronglyMeasurable
    rw [(Exterior.preserving_inv n).map_eq] at hm
    exact hm.symm
  have ht (X) : 2 * log (F X) - log (G X) - log (H X) ≤ -2 * log (partialMass T W U) := by
    let Y := pin (T \ S) X 1
    have hy : ∑ l, potential (Y l) = ∑ l ∈ T \ S, potential (X l) := by
      have hz : potential (1:SU2) = 0 := by
        have hh := SU2WilsonCoordinates.norm_quaternion_sub_one_sq (1:SU2)
        simp at hh
        linarith
      rw [← show univ.filter (fun l => l ∈ T \ S) = T \ S by ext; simp, sum_filter]
      refine sum_congr rfl fun l _ => ?_
      by_cases hl : l ∈ T \ S <;> simp [Y,pin,hl,hz]
    have hn : Y⁻¹ = pin (T \ S) X⁻¹ 1 := by
      funext l
      by_cases hl : l ∈ T \ S <;> simp [Y,pin,hl]
    have hh := hb.pinned hw T Y U (fun i hi => by simp [Y,pin,hi])
    rw [hy,hn] at hh
    simp only [F,cost,G,H,ContinuousMap.coe_mk,log_exp]
    unfold Y at hh
    linarith only [hh]
  have ho := log_pair F G H (fun x => exp_pos _) (fun x => partial_pos T hw (pin (T \ S) x 1 * U))
    (fun x => partial_pos T hw (pin (T \ S) x⁻¹ 1 * U)) ht
  rw [hi,show (∫ X, G X) = _ from partial_integral W h U,
    show (∫ X, F X) = _ from integral_cost _ _, log_exp] at ho
  linarith only [ho]

theorem coupled (S : Finset (Edge n)) {Z : C(Config n,ℝ)} (hz : 0 ≤ z)
    (hw : ∀ U, 0 < W U) (hg : Invariant W) (hb : PairBound W z)
    (hv : ∀ U, 0 < Z U) (hf : Invariant Z) (hc : PairBound Z z) (U : Config n) :
    log (partialMass S Z U) - log (partialMass S W 1) ≤
      log (∫ V, Z V) - log (W 1) +
        (3*(Fintype.card (Box n) : ℝ)+1) * kernelCorrection z := by
  obtain ⟨A,B,ha,hb',hs,ht,he⟩ := split_observation S hg hf
  have hn := hc.increment hv ha U
  rw [ht] at hn
  have hi := hb.increment hw (subset_univ B) 1
  have h1 : partialMass univ W 1 = W 1 := by
    have hu (X : Config n) : pin univ 1 X = 1 := by ext; simp [pin]
    rw [partial_apply]
    simp_rw [hu]
    simp
  rw [he,h1,show univ \ B = Bᶜ by ext; simp] at hi
  have hr : ((S \ A).card:ℝ) + Bᶜ.card ≤ 3*(Fintype.card (Box n) : ℝ)+1 := by
    exact_mod_cast hs
  linarith only [hn,hi,mul_le_mul_of_nonneg_right hr (kernelCorrection_nonneg hz)]

variable {K h a R : ℝ}

/-- The comparison applies to any lower bound for the full action over
completions of the observed links. The loss is independent of the mask. -/
theorem observation (S : Finset (Edge n)) (hw : ∀ U, 0 < W U) (hg : Invariant W)
    (hk : 0 ≤ K) (hp : Variation univ W K) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (hr : 1 ≤ R) (hu : 4*K+24*h ≤ R*a)
    (U : Config n) {e : ℝ}
    (he : ∀ X : Config n, (∀ l ∈ S, X l = U l) → e ≤ action (unit n) X) :
    log (partialMass S W U) - log (partialMass S W 1) + h*e ≤
      log ‖tilt W (h+a)‖ - log (W 1) + charge (Fintype.card (Box n)) a R := by
  have hb : PairBound W (4*K+24*h) := by
    intro X Y
    have ho := tilted_pair hw hk hp (le_refl 0) X Y
    have h0 : tilt W 0 = W := by ext V; simp [tilt_apply]
    rw [h0] at ho
    exact ho.trans (mul_le_mul_of_nonneg_right (by linarith)
      (sum_nonneg fun _ _ => (potential_bounds _).1))
  have hi : Invariant (tilt W h) := by
    intro g V
    rw [tilt_apply,tilt_apply,hg _ _,action_gauge]
  have hc := coupled S (show 0 ≤ 4*K+24*h by positivity) hw hg hb (tilt_pos hw _)
    hi (tilted_pair hw hk hp hh) U
  have hl : partialMass S W U * Real.exp (h*e) ≤ partialMass S (tilt W h) U := by
    rw [partial_apply,partial_apply,← integral_mul_const]
    apply integral_mono (integrable_continuous_fun _
      (((W.comp (pinMap S)).curry U).continuous.mul continuous_const))
      (integrable_continuous_fun _
        ((((tilt W h).comp (pinMap S)).curry U).continuous))
    intro X
    change W (pin S U X) * Real.exp (h*e) ≤ tilt W h (pin S U X)
    rw [tilt_apply]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (he _ fun l hl => by simp [pin,hl]) hh)) (hw _).le
  have hl' := log_le_log (mul_pos (partial_pos S hw U) (exp_pos _)) hl
  rw [log_mul (partial_pos S hw U).ne' (exp_pos _).ne',log_exp] at hl'
  have hd' := difference_bound (Fintype.card (Box n)) ha hr hu
  unfold difference at hd'
  linarith only [hc,hl',log_tilt_upper hw h ha,hd']

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume
