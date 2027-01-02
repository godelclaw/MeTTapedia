/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonReferenceCollarExpansion
import Mettapedia.QuantumTheory.YangMills.WilsonReplicaExterior
import Mettapedia.QuantumTheory.YangMills.WilsonMatchedKernelForce
import Mettapedia.QuantumTheory.YangMills.WilsonGibbsCumulants

/-!
# Mixed response of the incoming Wilson law

Distinct retained-link rotations change distinct output factors of the
actual normalized kernel. The mixed logarithmic response therefore uses
only the covariance of the two local scores under the same full-Haar
posterior. Short rotation rectangles stay in the regular retained-field
class without changing the conditional measure.

The normalized response along an affine comparison of collar costs keeps
the trial-subtracted contact, all three covariance terms and the third
cumulant.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open Finset MeasureTheory
open scoped Classical Quaternion InnerProductSpace Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonIncomingMixedResponse

open StrongCouplingCrossing (Link Plaquette holonomy linkAt step)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion)
open SU2WilsonAveragedBlock (Field density coarseDensity wilsonDensity)
open SU2WilsonAveragedKernel (rho pairing)
open SU2WilsonAveragedPaths (mean continuous_mean)
open WilsonDyadicGeometry (doubleIndex)
open WilsonOrderedLie (rotateLink rotateLink_add)
open WilsonKernelOutputResponse (Frame flow flow_add mark continuous_flow mark_bound hasDerivAt_rho_flow)
open WilsonBlockElimination (expectation covariance)
open WilsonBoundaryResponse (logPartition)

section Rotation

variable {n : ℕ}

/-- Two independent rotations of distinct retained links. All
intermediate fields lie in the actual output group. -/
def outputRectangle (V : Field n) (l k : Link 4 n) (a b : Frame) (t u : ℝ) : Field n :=
  rotateLink k b u (rotateLink l a t V)

private lemma rectangle_left {l k : Link 4 n} (hlk : l ≠ k) (V : Field n)
    (a b : Frame) (t u : ℝ) :
    outputRectangle V l k a b t u = rotateLink l a t (rotateLink k b u V) := by
  funext e
  by_cases hel : e = l
  · subst e
    simp [outputRectangle, rotateLink, hlk]
  · by_cases hek : e = k
    · subst e
      simp [outputRectangle, rotateLink, hel]
    · simp [outputRectangle, rotateLink, hel, hek]

/-- The unnormalized fine weight at a specified retained field. -/
def posteriorWeight (s : ℝ) (W : C(Field (doubleIndex n), ℝ)) (V : Field n) :
    C(Field (doubleIndex n), ℝ) :=
  W * (density n s).curry V

lemma posteriorWeight_pos (s : ℝ) (W : C(Field (doubleIndex n), ℝ))
    (hW : ∀ Y, 0 < W Y) (V : Field n) (Y : Field (doubleIndex n)) :
    0 < posteriorWeight s W V Y :=
  mul_pos (hW Y) (SU2WilsonAveragedBlock.density_pos n s (V,Y))

theorem logPartition_posteriorWeight (s : ℝ) (W : C(Field (doubleIndex n), ℝ)) (V : Field n) :
    logPartition volume (posteriorWeight s W V) = Real.log (coarseDensity n s W V) := rfl

/-- Logarithmic derivative of one output factor in a unit Lie frame.
Its Haar normalizer is independent of the retained link value. -/
def outputScore (s : ℝ) (l : Link 4 n) (a : Frame) (V : Field n) :
    C(Field (doubleIndex n), ℝ) :=
  ⟨fun Y => mark s a.1 (mean Y l) (V l), by
    unfold mark pairing
    exact (continuous_const.inner (continuous_mean l)).const_mul s⟩

private lemma outputScore_other (s : ℝ) {l k : Link 4 n} (hlk : l ≠ k)
    (a b : Frame) (u : ℝ) (V : Field n) :
    outputScore s l a (rotateLink k b u V) = outputScore s l a V := by
  ext Y
  simp [outputScore, rotateLink, hlk]

private lemma hasDerivAt_rho_at_angle (s : ℝ) (a : Frame) (q : ℍ) (v : SU2) (t : ℝ) :
    HasDerivAt (fun x => rho s q (flow a x * v))
      (rho s q (flow a t * v) * mark s a.1 q (flow a t * v)) t := by
  have h₀ : HasDerivAt (fun x => rho s q (flow a x * (flow a t*v)))
      (rho s q (flow a t*v) * mark s a.1 q (flow a t*v)) ((fun x : ℝ => x-t) t) := by
    simpa only [sub_self] using hasDerivAt_rho_flow s a q (flow a t*v)
  have h := h₀.comp (h := fun x : ℝ => x-t) t
    (show HasDerivAt (fun x : ℝ => x-t) 1 t from (hasDerivAt_id t).sub_const t)
  simp only [mul_one] at h
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun x => by
    simp only [Function.comp_def, ← mul_assoc, ← flow_add, sub_add_cancel]

lemma hasDerivAt_posteriorWeight_rotate (s : ℝ) (W : C(Field (doubleIndex n), ℝ))
    (V : Field n) (l : Link 4 n) (a : Frame) (t : ℝ) (Y : Field (doubleIndex n)) :
    HasDerivAt (fun x => posteriorWeight s W (rotateLink l a x V) Y)
      (posteriorWeight s W (rotateLink l a t V) Y * outputScore s l a (rotateLink l a t V) Y) t := by
  let C := W Y * ∏ k ∈ (univ : Finset (Link 4 n)).erase l, rho s (mean Y k) (V k)
  have hw (x : ℝ) : posteriorWeight s W (rotateLink l a x V) Y = C * rho s (mean Y l) (flow a x * V l) := by
    change W Y * (∏ k : Link 4 n, rho s (mean Y k) (rotateLink l a x V k)) = _
    rw [← mul_prod_erase univ _ (mem_univ l)]
    have ho :
        (∏ k ∈ (univ : Finset (Link 4 n)).erase l, rho s (mean Y k) (rotateLink l a x V k)) =
           ∏ k ∈ (univ : Finset (Link 4 n)).erase l, rho s (mean Y k) (V k) :=
      prod_congr rfl (fun k hk => by
        simp only [rotateLink, ite_eq_right (ne_of_mem_erase hk)])
    rw [ho]
    simp only [rotateLink, ite_true]
    dsimp only [C]
    ring
  simp_rw [hw]
  simpa only [outputScore, ContinuousMap.coe_mk, rotateLink, ite_true, mul_assoc] using
    (hasDerivAt_rho_at_angle s a (mean Y l) (V l) t).const_mul C

private lemma continuous_rotate_joint (V : Field n) (l : Link 4 n) (a : Frame) :
    Continuous (fun t => rotateLink l a t V) := by
  apply continuous_pi
  intro k
  by_cases h : k = l
  · simp only [rotateLink, ite_eq_left h]
    exact (continuous_flow a).mul_const (V k)
  · simpa only [rotateLink, ite_eq_right h] using (continuous_const : Continuous (fun _ : ℝ => V k))

lemma continuous_posteriorWeight_rotate (s : ℝ) (W : C(Field (doubleIndex n), ℝ))
    (V : Field n) (l : Link 4 n) (a : Frame) :
    Continuous (fun z : ℝ × Field (doubleIndex n) => posteriorWeight s W (rotateLink l a z.1 V) z.2) := by
  let f (z : ℝ × Field (doubleIndex n)) : Field n × Field (doubleIndex n) :=
    (rotateLink l a z.1 V,z.2)
  have hf : Continuous f := ((continuous_rotate_joint V l a).comp continuous_fst).prodMk continuous_snd
  change Continuous (fun z : ℝ × Field (doubleIndex n) => W z.2 * density n s (f z))
  exact (W.continuous.comp continuous_snd).mul ((density n s).continuous.comp hf)

private lemma continuous_outputScore_rotate (s : ℝ) (V : Field n) (l : Link 4 n) (a : Frame) :
    Continuous (fun z : ℝ × Field (doubleIndex n) => outputScore s l a (rotateLink l a z.1 V) z.2) := by
  have hr := (continuous_rotate_joint V l a).comp
    (continuous_fst (Y := Field (doubleIndex n)))
  have hv := (continuous_apply l).comp hr
  have hq := SU2WilsonCoordinates.continuous_quaternion.comp (hv.const_mul a.1)
  have hm := (continuous_mean l).comp (continuous_snd (X := ℝ))
  have h := (hq.inner hm (𝕜 := ℝ)).const_mul s
  exact h

theorem hasDerivAt_log_coarseDensity_rotate (s : ℝ) (W : C(Field (doubleIndex n), ℝ))
    (hW : ∀ Y, 0 < W Y) (V : Field n) (l : Link 4 n) (a : Frame) (t : ℝ) :
    HasDerivAt (fun x => Real.log (coarseDensity n s W (rotateLink l a x V)))
      (expectation volume (posteriorWeight s W (rotateLink l a t V))
        (outputScore s l a (rotateLink l a t V))) t := by
  let Wt := fun x => posteriorWeight s W (rotateLink l a x V)
  let At := fun x => outputScore s l a (rotateLink l a x V)
  have hd := WilsonBoundaryResponse.hasDerivAt_logPartition volume (-1) Wt At
    (continuous_posteriorWeight_rotate s W V l a) (continuous_outputScore_rotate s V l a)
    (fun x Y => by simpa only [neg_neg, one_mul] using hasDerivAt_posteriorWeight_rotate s W V l a x Y)
    t (posteriorWeight_pos s W hW _)
  simpa only [Wt, At, neg_neg, one_mul, logPartition_posteriorWeight] using hd

theorem hasDerivAt_expectation_rotate (s : ℝ) (W F : C(Field (doubleIndex n), ℝ))
    (hW : ∀ Y, 0 < W Y) (V : Field n) (l : Link 4 n) (a : Frame) (t : ℝ) :
    HasDerivAt (fun x => expectation volume (posteriorWeight s W (rotateLink l a x V)) F)
      (covariance volume (posteriorWeight s W (rotateLink l a t V)) F
        (outputScore s l a (rotateLink l a t V))) t := by
  let Wt := fun x => posteriorWeight s W (rotateLink l a x V)
  let At := fun x => outputScore s l a (rotateLink l a x V)
  have hd := WilsonBoundaryResponse.hasDerivAt_expectation volume (-1) Wt At (fun _ => F) (fun _ => 0)
    (continuous_posteriorWeight_rotate s W V l a) (continuous_outputScore_rotate s V l a)
    (F.continuous.comp continuous_snd)
    (show Continuous (fun _ : ℝ × Field (doubleIndex n) => (0:ℝ)) from continuous_const)
    (fun x Y => by simpa only [neg_neg, one_mul] using hasDerivAt_posteriorWeight_rotate s W V l a x Y)
    (fun x Y => by simpa only [ContinuousMap.zero_apply] using hasDerivAt_const x (F Y))
    t (posteriorWeight_pos s W hW _)
  simpa only [Wt, At, WilsonBlockElimination.expectation_zero, neg_mul, one_mul, zero_sub, neg_neg] using hd

theorem hasDerivAt_log_coarseDensity_mixed (s : ℝ) (W : C(Field (doubleIndex n), ℝ))
    (hW : ∀ Y, 0 < W Y) (V : Field n) {l k : Link 4 n} (hlk : l ≠ k)
    (a b : Frame) (t u : ℝ) :
    let U := outputRectangle V l k a b t u
    HasDerivAt
      (fun y => deriv (fun x => Real.log (coarseDensity n s W (outputRectangle V l k a b x y))) t)
      (covariance volume (posteriorWeight s W U) (outputScore s l a U) (outputScore s k b U)) u := by
  intro U
  have he (y : ℝ) :
      deriv (fun x => Real.log (coarseDensity n s W (outputRectangle V l k a b x y))) t =
        expectation volume (posteriorWeight s W (outputRectangle V l k a b t y))
          (outputScore s l a (rotateLink l a t V)) := by
    simp_rw [rectangle_left hlk V a b _ y]
    rw [(hasDerivAt_log_coarseDensity_rotate s W hW (rotateLink k b y V) l a t).deriv,
      ← rectangle_left hlk V a b t y]
    simp only [outputRectangle, outputScore_other s hlk]
  simp_rw [he]
  have hd := hasDerivAt_expectation_rotate s W (outputScore s l a (rotateLink l a t V)) hW
    (rotateLink l a t V) k b u
  change HasDerivAt _ (covariance volume (posteriorWeight s W U)
    (outputScore s l a (rotateLink l a t V)) (outputScore s k b U)) u at hd
  simpa only [U, outputRectangle, outputScore_other s hlk] using hd

end Rotation

section RootedPosterior

open SU2WilsonAveragedRooted (RootConfig rootedSection continuous_rootedSection mean_referenceLift)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig)
open SU2WilsonAveragedFixedRoot (fixedWeight)
open SU2WilsonAveragedFiniteEnergy (fixedLaw norm_quaternion_mul_difference_le)
open SU2WilsonAveragedLaplace (exp_neg_historyCost linkCount)
open SU2WilsonAveragedRegional (meanEdges meanSupport
  card_meanSupport_le kernelSupport mean_rootedSection_depends)
open SU2WilsonAveragedClassical (path_eq_gaugeFix_pair)
open SU2WilsonAveragedPaths (path)
open SU2WilsonCoordinates (norm_quaternion)
open WilsonBlockGauge (gaugeFix referenceLift)
open WilsonHistoryCollarConcentration (pinnedLaw curvedNoiseSourceRate curvedNoiseSourceRate_pos
  curvedShellBudget selectedPotential)
open WilsonCollarNormalization (pinnedLaw_chordMass_scaled_moment)

variable {n : ℕ}

open SU2WilsonAssembly.ScaleTwo.TreeGauge (referenceField)

/-- Coordinatewise right translation from the rooted reference at
the held field to the rooted reference at the current field. -/
def rootedRebase (B V : Field n) : RootConfig n :=
  Sum.elim (fun l => B l * (V l)⁻¹)
    (fun i => referenceField n B i * (referenceField n V i)⁻¹)

theorem rootedSection_rebase (B V : Field n) (u : RootConfig n) :
    rootedSection n V (u * rootedRebase B V) = rootedSection n B u := by
  unfold rootedSection
  congr 1
  · ext l : 1
    simp [rootedRebase, Pi.mul_apply, mul_assoc]
  · ext i : 1
    simp [rootedRebase, Pi.mul_apply, mul_assoc]

theorem measurePreserving_rootedRebase (B V : Field n) :
    MeasurePreserving (fun u : RootConfig n => u * rootedRebase B V) volume volume :=
  measurePreserving_pi (fun _ => (volume : Measure SU2)) (fun _ => volume)
    (fun i => measurePreserving_mul_right volume (rootedRebase B V i))

private lemma quaternion_relative_norm (b v : SU2) :
    ‖quaternion (b * v⁻¹) - 1‖ = ‖quaternion b - quaternion v‖ := by
  rw [show quaternion (b * v⁻¹) - 1 =
    (quaternion b - quaternion v) * quaternion v⁻¹ by
      rw [sub_mul, ← SU2WilsonCoordinates.quaternion_mul,
        ← SU2WilsonCoordinates.quaternion_mul, mul_inv_cancel, SU2WilsonCoordinates.quaternion_one],
    norm_mul, norm_quaternion, mul_one]

/-- The older chart translation is bounded by the largest actual
retained-link chord. The estimate holds across the periodic seam. -/
theorem rootedRebase_chord_le (B V : Field n) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ l, ‖quaternion (B l) - quaternion (V l)‖ ≤ r)
    (a : SU2WilsonAveragedRooted.RootIndex n) :
    ‖quaternion (rootedRebase B V a) - 1‖ ≤ r := by
  rcases a with l | j
  · simpa only [rootedRebase, Sum.elim_inl, quaternion_relative_norm] using h l
  · simp only [rootedRebase, Sum.elim_inr, quaternion_relative_norm, referenceField, referenceLift]
    split_ifs
    · exact h _
    · simpa only [sub_self, norm_zero] using hr

private def rootedMap (V : Field n) : C(RootConfig n, Field (doubleIndex n)) :=
  ⟨rootedSection n V, continuous_rootedSection n V⟩

def rootedOutputScore (s : ℝ) (l : Link 4 n) (a : Frame) (V : Field n) :
    C(NoiseConfig n 0, ℝ) :=
  (outputScore s l a V).comp (rootedMap V)

private lemma outputScore_gaugeFix (s : ℝ) (l : Link 4 n) (a : Frame) (V : Field n)
    (Y : Field (doubleIndex n)) :
    outputScore s l a V (gaugeFix Y) = outputScore s l a V Y := by
  simp only [outputScore, ContinuousMap.coe_mk, SU2WilsonAveragedGauge.mean_gaugeFix]

private lemma expectation_wilson_rooted (β α : ℝ) (V : Field n)
    (F : C(Field (doubleIndex n), ℝ)) (hF : ∀ Y, F (gaugeFix Y) = F Y) :
    expectation volume (posteriorWeight (α*β) (wilsonDensity n β) V) F =
      expectation volume (fixedWeight n 0 β α V) (F.comp (rootedMap V)) := by
  let W := posteriorWeight (α*β) (wilsonDensity n β) V
  let R := fixedWeight n 0 β α V
  let c := (rho (α*β) (1:ℍ) 1)^linkCount n 0
  have hc : c ≠ 0 := (pow_pos (SU2WilsonAveragedKernel.rho_pos _ _ _) _).ne'
  have hw (Y : Field (doubleIndex n)) : W (gaugeFix Y) = W Y := by
    change wilsonDensity n β (gaugeFix Y) * density n (α*β) (V,gaugeFix Y) = _
    rw [SU2WilsonAveragedGauge.density_gaugeFix]
    exact congrArg (fun x => x * density n (α*β) (V,Y))
      (SU2WilsonAssembly.ScaleTwo.fineDensity_gauge n β (WilsonBlockGauge.coordinateGauge Y) Y)
  have hp (x : RootConfig n) : W (rootedSection n V x) = c*R x := by
    have h := exp_neg_historyCost n 0 β α V (rootedSection n V x)
    change R x = W (rootedSection n V x) / c at h
    exact ((eq_div_iff hc).mp h).symm.trans (mul_comm _ _)
  have hn : (∫ Y, W Y * F Y) = ∫ x : RootConfig n, W (rootedSection n V x) * F (rootedSection n V x) :=
    SU2WilsonAveragedRooted.integral_rootedSection n V (W*F) (fun Y => by
      simp only [ContinuousMap.mul_apply, hw Y, hF Y])
  have hd := SU2WilsonAveragedRooted.integral_rootedSection n V W hw
  change (∫ Y, W Y * F Y) / (∫ Y, W Y) =
    (∫ x : RootConfig n, R x * F (rootedSection n V x)) / (∫ x, R x)
  rw [hn, hd]
  simp_rw [hp, mul_assoc]
  rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hc]
  rfl

/-- Covariance transport keeps the full fine Wilson law and its
normalized kernel, with the same two physical output scores. -/
theorem covariance_wilson_rooted (β α s : ℝ) (V : Field n) (l k : Link 4 n) (a b : Frame) :
    covariance volume (posteriorWeight (α*β) (wilsonDensity n β) V)
        (outputScore s l a V) (outputScore s k b V) =
      _root_.ProbabilityTheory.covariance (rootedOutputScore s l a V) (rootedOutputScore s k b V)
        (fixedLaw n 0 β α V) := by
  rw [fixedLaw, WilsonBlockElimination.covariance_normalizedLaw volume _
    (SU2WilsonAveragedFiniteEnergy.fixedWeight_pos n 0 β α V)]
  let F := outputScore s l a V
  let G := outputScore s k b V
  have hF := outputScore_gaugeFix s l a V
  have hG := outputScore_gaugeFix s k b V
  have hFG (Y : Field (doubleIndex n)) : (F*G) (gaugeFix Y) = (F*G) Y := by
    simp only [ContinuousMap.mul_apply, F, G, hF Y, hG Y]
  unfold covariance
  rw [expectation_wilson_rooted β α V (F*G) hFG,
    expectation_wilson_rooted β α V F hF, expectation_wilson_rooted β α V G hG]
  rfl

theorem rootedOutputScore_depends (s : ℝ) (l : Link 4 n) (a : Frame) (V : Field n)
    (x y : NoiseConfig n 0) (h : ∀ i ∈ meanSupport n l, x i = y i) :
    rootedOutputScore s l a V x = rootedOutputScore s l a V y := by
  change mark s a.1 (mean (rootedSection n V x) l) (V l) =
    mark s a.1 (mean (rootedSection n V y) l) (V l)
  rw [mean_rootedSection_depends n V l x y h]

private lemma rootedOutputScore_local (s : ℝ) (l : Link 4 n) (a : Frame) (V : Field n)
    (x y : NoiseConfig n 0)
    (h : ∀ i, dist l (SU2WilsonAveragedResolvent.origin n 0 i) ≤ 4 → x i = y i) :
    rootedOutputScore s l a V x = rootedOutputScore s l a V y := by
  apply rootedOutputScore_depends s l a V x y
  intro i hi
  apply h i
  have hd : dist (SU2WilsonAveragedResolvent.origin n 0 i) l ≤ 2 :=
    WilsonCurrentSourceGeometry.kernelSupport_anchor_distance n 0 l i hi
  rw [dist_comm]
  exact hd.trans (by norm_num)

lemma mean_rootedSection_chord_sq (V : Field n) (l : Link 4 n) (x : RootConfig n) :
    ‖mean (rootedSection n V x) l - quaternion (V l)‖^2 ≤
      8*selectedPotential (meanSupport n l) x := by
  let U := rootedSection n V x
  let R := referenceLift V
  let D := ∑ e ∈ meanEdges n l, ‖quaternion (U e)-quaternion (R e)‖^2
  have hD : 0 ≤ D := sum_nonneg (fun e _ => sq_nonneg _)
  have he (e : Link 4 (doubleIndex n)) (hm : e ∈ meanEdges n l) :
      ‖quaternion (U e)-quaternion (R e)‖ ≤ Real.sqrt D :=
    Real.le_sqrt_of_sq_le (single_le_sum (f := fun j => ‖quaternion (U j)-quaternion (R j)‖^2)
      (fun _ _ => sq_nonneg _) hm)
  have hg : gaugeFix U = U := SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField n _ _
  have hp (i : MaxwellAveragedBlock.Cell 4) :
      ‖quaternion (path U l i) - quaternion (path R l i)‖ ≤ 2*Real.sqrt D := by
    let u : Link 4 (doubleIndex n) := (MaxwellAveragedBlock.cellPoint l.1 i, l.2)
    let v : Link 4 (doubleIndex n) := (MaxwellAveragedBlock.cellPoint l.1 i + step l.2, l.2)
    have hu : u ∈ meanEdges n l := mem_biUnion.mpr ⟨i, mem_univ _, by simp [u]⟩
    have hv : v ∈ meanEdges n l := mem_biUnion.mpr ⟨i, mem_univ _, by simp [v]⟩
    rw [path_eq_gaugeFix_pair, path_eq_gaugeFix_pair, hg,
      show gaugeFix R = R from WilsonBlockGauge.gaugeFix_referenceLift V]
    exact (norm_quaternion_mul_difference_le (U u) (U v) (R u) (R v)).trans
      ((add_le_add (he u hu) (he v hv)).trans_eq (by ring))
  have hnorm : ‖mean U l - mean R l‖ ≤ 2*Real.sqrt D := by
    rw [mean, mean, ← smul_sub, ← sum_sub_distrib, norm_smul, Real.norm_eq_abs]
    norm_num only [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/16)]
    have h := (norm_sum_le _ _).trans (sum_le_sum (fun i (_ : i ∈ univ) => hp i))
    have hh := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1/16)
    simpa only [sum_const, card_univ, show Fintype.card (MaxwellAveragedBlock.Cell 4) = 16 by decide,
      nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc, show (1/16:ℝ)*16 = 1 by norm_num, one_mul] using hh
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
  have hh : ‖mean U l - quaternion (V l)‖^2 ≤ 4*D := by
    rw [mean_referenceLift, mul_pow, Real.sq_sqrt hD] at hsq
    nlinarith only [hsq]
  have hlocal : D ≤ 2*selectedPotential (meanSupport n l) x :=
    WilsonMatchedKernelForce.sum_chord_sq_rootedSection_le V x (meanEdges n l)
  exact hh.trans ((mul_le_mul_of_nonneg_left hlocal (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))

private lemma rootedOutputScore_sq_le (s : ℝ) (l : Link 4 n) (a : Frame) (V : Field n)
    (x : NoiseConfig n 0) :
    (rootedOutputScore s l a V x)^2 ≤ 8*s^2*selectedPotential (meanSupport n l) x := by
  let v := V l
  let q := mean (rootedSection n V x) l
  have ha : pairing (a.1*v) (quaternion v) = 0 := by
    rw [SU2WilsonAveragedKernel.pairing_eq_re, ← SU2WilsonAveragedLinearization.quaternion_inv_star,
      ← SU2WilsonCoordinates.quaternion_mul, mul_inv_cancel_right,
      ← SU2WilsonCoordinates.scalar_eq_quaternion_re]
    exact a.2
  have h : rootedOutputScore s l a V x =
      s*⟪quaternion (a.1*v), q-quaternion v⟫_ℝ := by
    change s * pairing (a.1*v) q = _
    rw [inner_sub_right]
    change s * pairing (a.1*v) q = s * (pairing (a.1*v) q - pairing (a.1*v) (quaternion v))
    rw [ha, sub_zero]
  have hb : |rootedOutputScore s l a V x| ≤ |s| * ‖q-quaternion v‖ := by
    rw [h, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa only [norm_quaternion, one_mul] using abs_real_inner_le_norm (quaternion (a.1*v)) (q-quaternion v)
  have hs := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mpr hb
  rw [sq_abs, mul_pow, sq_abs] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_left (mean_rootedSection_chord_sq V l x) (sq_nonneg s)).trans_eq (by ring))

/-- Even-moment budget for the output score divided by its thermal
scale. The entropy enters polynomially at each order, before volume. -/
def outputScoreEvenMoment (α uV : ℝ) (m : ℕ) : ℝ :=
  (m.factorial : ℝ) *
    (8*(1+32*|2*curvedShellBudget α 0 uV 0+1|)/curvedNoiseSourceRate α 0)^m * Real.exp 1

theorem rootedOutputScore_even_le {β α uV : ℝ} (hβ : 0 < β) (hα : 0 < α) (huV : 0 ≤ uV)
    (V : Field n) (hV : ∀ p, β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ≤ uV)
    (l : Link 4 n) (a : Frame) (m : ℕ) :
    (∫ x, (rootedOutputScore (Real.sqrt β) l a V x)^(2*m) ∂fixedLaw n 0 β α V) ≤
      outputScoreEvenMoment α uV m := by
  let P : Finset (NoiseIndex n 0) := ∅
  let e : NoiseIndex n 0 ↪ (↑(Pᶜ) : Type _) :=
    ⟨fun i => ⟨i, by simp [P]⟩, fun _ _ h => congrArg Subtype.val h⟩
  let S := meanSupport n l
  let T := S.map e
  let μ := fixedLaw n 0 β α V
  let Z (x : NoiseConfig n 0) := ∑ i ∈ S, ‖quaternion (x i)-1‖^2
  have hZ (x : NoiseConfig n 0) : Z x = 2*selectedPotential S x := by
    simp only [Z, SU2WilsonCoordinates.norm_quaternion_sub_one_sq, selectedPotential, mul_sum]
  have hpt (x : NoiseConfig n 0) : (rootedOutputScore (Real.sqrt β) l a V x)^(2*m) ≤
      (4*β)^m*(Z x)^m := by
    have h := rootedOutputScore_sq_le (Real.sqrt β) l a V x
    rw [Real.sq_sqrt hβ.le] at h
    rw [pow_mul, ← mul_pow]
    apply pow_le_pow_left₀ (sq_nonneg _)
    rw [hZ]
    exact h.trans_eq (by dsimp only [S]; ring)
  have hm := pinnedLaw_chordMass_scaled_moment n 0 hα hβ huV (show (0:ℝ) ≤ 0 by rfl) V hV
    P (1 : NoiseConfig n 0) (by simp [P]) T m
  let H := |2*curvedShellBudget α 0 uV 0+1|
  let σ := curvedNoiseSourceRate α 0
  have hσ : 0 < σ := curvedNoiseSourceRate_pos hα 0
  have hcard : (T.card:ℝ) ≤ 32 := by
    exact_mod_cast (show T.card ≤ 32 by simpa only [T, card_map] using card_meanSupport_le n l)
  have hx : 2*(1+|(2*curvedShellBudget α 0 uV 0+1)*(T.card:ℝ)|)/(β*σ) ≤
      2*(1+32*H)/(β*σ) := by
    simp only [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ T.card from Nat.cast_nonneg _)]
    apply div_le_div_of_nonneg_right _ (mul_nonneg hβ.le hσ.le)
    dsimp only [H]
    nlinarith only [mul_le_mul_of_nonneg_left hcard (abs_nonneg (2*curvedShellBudget α 0 uV 0+1))]
  have hM : (∫ x, (Z x)^m ∂μ) ≤ (m.factorial:ℝ)*(2*(1+32*H)/(β*σ))^m*Real.exp 1 := by
    dsimp only at hm
    simp only [T, sum_map, e, Function.Embedding.coeFn_mk, P, WilsonHistoryCollarConcentration.pinnedLaw_empty] at hm
    apply hm.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hx m) (Nat.cast_nonneg _)) (Real.exp_nonneg _)
  have hcont : Continuous Z := by dsimp only [Z]; fun_prop
  have hscale : (4*β)*(2*(1+32*H)/(β*σ)) = 8*(1+32*H)/σ := by
    field_simp [hβ.ne', hσ.ne']
    ring
  calc
    _ ≤ ∫ x, (4*β)^m*(Z x)^m ∂μ := integral_mono
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ
        ((rootedOutputScore (Real.sqrt β) l a V).continuous.pow (2*m)))
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ ((hcont.pow m).const_mul _)) hpt
    _ ≤ (4*β)^m*((m.factorial:ℝ)*(2*(1+32*H)/(β*σ))^m*Real.exp 1) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hM (by positivity)
    _ = (m.factorial : ℝ)*((4*β)*(2*(1+32*H)/(β*σ)))^m*Real.exp 1 := by
      rw [mul_pow (4*β) (2*(1+32*H)/(β*σ))]
      ring
    _ = _ := by rw [hscale]; rfl

abbrev outputScoreFourth (α uV : ℝ) : ℝ := outputScoreEvenMoment α uV 2

end RootedPosterior

section SpatialResponse

open WilsonHistoryLocalConfinement (curvedRegularRadius curvedHessianRate)
open WilsonReplicaExterior (curvedChartRate thermalCovarianceAmplitude)
open WilsonReplicaPaths (connectionThreshold one_le_connectionThreshold)
open WilsonReplicaChart (pathFlagBudget)
open WilsonHistoryCollarConcentration (pinnedLaw pinnedLaw_empty)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig)

variable {n : ℕ}

theorem abs_outputScore_covariance_le {α β r uV : ℝ} (hα : 0 < α) (hα8 : α ≤ 8)
    (hr : 0 < r) (hrbound : 3*r ≤ curvedRegularRadius α 0) (huV : 0 ≤ uV)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α 0 ≤ β)
    (hthreshold : let rate := curvedChartRate α 0
      connectionThreshold α (rate/32) (pathFlagBudget α 0 rate (r^2/2) uV) uV 0 r 0 ≤ β)
    (V : Field n) {θ : ℝ} (hθ : 0 ≤ θ) (hθsmall : θ ≤ curvedHessianRate α 0/1728)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ θ)
    (hVbudget : β*θ^2/2 ≤ uV) (l k : Link 4 n) (a b : Frame) :
    |covariance volume (posteriorWeight (α*β) (wilsonDensity n β) V)
      (outputScore (α*β) l a V) (outputScore (α*β) k b V)| ≤
      α^2*β*(thermalCovarianceAmplitude α 0 r uV+2*(1+outputScoreFourth α uV))*
        Real.exp (-(curvedChartRate α 0/384)*dist l k) := by
  have hβ : 0 < β := zero_lt_one.trans_le ((one_le_connectionThreshold _ _ _ _ _ _ _).trans hthreshold)
  have ha (p : Plaquette 4 n) : β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ≤ uV := by
    have hs := pow_le_pow_left₀ (norm_nonneg _) (hV p) 2
    have he := SU2WilsonCoordinates.norm_quaternion_sub_one_sq (holonomy (fun i => V (linkAt p i)))
    rw [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
    rw [he] at hs
    have h := mul_le_mul_of_nonneg_left hs hβ.le
    linarith only [h, hVbudget]
  let P : Finset (NoiseIndex n 0) := ∅
  let ξ : NoiseConfig n 0 := 1
  let F := rootedOutputScore (Real.sqrt β) l a V
  let G := rootedOutputScore (Real.sqrt β) k b V
  have hF : (∫ x, (F x)^4 ∂pinnedLaw n 0 β α V P ξ) ≤ outputScoreFourth α uV := by
    simpa only [P, pinnedLaw_empty] using rootedOutputScore_even_le hβ hα huV V ha l a 2
  have hG : (∫ x, (G x)^4 ∂pinnedLaw n 0 β α V P ξ) ≤ outputScoreFourth α uV := by
    simpa only [P, pinnedLaw_empty] using rootedOutputScore_even_le hβ hα huV V ha k b 2
  have h := WilsonReplicaExterior.abs_covariance_curved_pinnedLaw_of_fourthMoment
    0 hα hα8 hr hrbound huV (show (0:ℝ) ≤ 0 by rfl) hthermal hthreshold
    V hθ hθsmall hV hVbudget P ξ (by simp [P]) (by simp [P]) l k F G
    (rootedOutputScore_local _ l a V) (rootedOutputScore_local _ k b V)
    (by unfold outputScoreFourth outputScoreEvenMoment; positivity) hF hG
  simp only [P, pinnedLaw_empty] at h
  have hscale (j : Link 4 n) (c : Frame) :
      outputScore (α*β) j c V = (α*Real.sqrt β) • outputScore (Real.sqrt β) j c V := by
    ext Y
    change α*β*pairing (c.1*V j) (mean Y j) =
      (α*Real.sqrt β)*(Real.sqrt β*pairing (c.1*V j) (mean Y j))
    calc
      _ = α*(Real.sqrt β)^2*pairing (c.1*V j) (mean Y j) := by rw [Real.sq_sqrt hβ.le]
      _ = _ := by ring
  rw [hscale l a, hscale k b, WilsonBlockElimination.covariance_smul, covariance_wilson_rooted,
    abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (by positivity))]
  have heq : (α*Real.sqrt β)*(α*Real.sqrt β) = α^2*β := by
    rw [← pow_two, mul_pow, Real.sq_sqrt hβ.le]
  rw [heq]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

private lemma norm_flow_mul_sub_le (a : Frame) (v : SU2) (t : ℝ) :
    ‖quaternion (flow a t*v)-quaternion v‖ ≤ |t| := by
  have he : ‖quaternion (flow a t*v)-quaternion v‖ = ‖quaternion (flow a t)-1‖ := by
    rw [SU2WilsonCoordinates.quaternion_mul,
      show quaternion (flow a t)*quaternion v - quaternion v =
        (quaternion (flow a t)-1)*quaternion v by rw [sub_mul, one_mul],
      norm_mul, SU2WilsonCoordinates.norm_quaternion, mul_one]
  rw [he]
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs, SU2WilsonCoordinates.norm_quaternion_sub_one_sq]
  have hc : SU2WilsonBlockIntegration.Thermal.scalar (flow a t) = Real.cos t := by
    rw [SU2WilsonCoordinates.scalar_eq_quaternion_re, WilsonKernelOutputResponse.quaternion_flow]
    simp [WilsonKernelOutputResponse.generator_re]
  rw [SU2WilsonBlockIntegration.Thermal.potential_eq, hc]
  have ht := Real.cos_two_mul (t/2)
  rw [show 2*(t/2)=t by ring] at ht
  have hs : |Real.sin (t/2)| ≤ |t/2| := Real.abs_sin_le_abs
  have hb := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hs
  rw [sq_abs, sq_abs] at hb
  nlinarith only [ht, hb, Real.sin_sq_add_cos_sq (t/2)]

lemma plaquette_chord_le_of_link_chord (U V : Field n) {c : ℝ}
    (hv : ∀ l, ‖quaternion (U l)-quaternion (V l)‖ ≤ c) (p : Plaquette 4 n) :
    ‖quaternion (holonomy (fun i => U (linkAt p i))) - 1‖ ≤
      ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ + 4*c := by
  have h := SU2WilsonAveragedFiniteEnergy.norm_holonomy_difference_le
    (fun i => U (linkAt p i)) (fun i => V (linkAt p i))
  have hs := sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ => hv (linkAt p i))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs
  let q := quaternion (holonomy (fun i => U (linkAt p i)))
  let q₀ := quaternion (holonomy (fun i => V (linkAt p i)))
  have hz : ‖q-1‖ ≤ ‖q-q₀‖+‖q₀-1‖ := by
    rw [← sub_add_sub_cancel q q₀ (1:ℍ)]
    exact norm_add_le _ _
  change ‖q-1‖ ≤ ‖q₀-1‖+4*c
  linarith only [hz, hs, h]

theorem rectangle_plaquette_chord_le (V : Field n) {l k : Link 4 n} (hlk : l ≠ k)
    (a b : Frame) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (p : Plaquette 4 n) :
    ‖quaternion (holonomy (fun i => outputRectangle V l k a b t u (linkAt p i))) - 1‖ ≤
      ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ + 4*(t+u) := by
  let U := outputRectangle V l k a b t u
  have hv (e : Link 4 n) : ‖quaternion (U e)-quaternion (V e)‖ ≤ t+u := by
    by_cases hel : e = l
    · subst e
      change ‖quaternion (outputRectangle V l k a b t u l)-quaternion (V l)‖ ≤ _
      simp only [outputRectangle, rotateLink, ite_eq_right hlk, ite_true]
      exact (norm_flow_mul_sub_le a (V l) t).trans (by rw [abs_of_nonneg ht]; linarith only [hu])
    · by_cases hek : e = k
      · subst e
        change ‖quaternion (outputRectangle V l k a b t u k)-quaternion (V k)‖ ≤ _
        simp only [outputRectangle, rotateLink, ite_eq_right hlk.symm, ite_true]
        exact (norm_flow_mul_sub_le b (V k) u).trans (by rw [abs_of_nonneg hu]; linarith only [ht])
      · simp only [U, outputRectangle, rotateLink, ite_eq_right hel, ite_eq_right hek, sub_self, norm_zero]
        exact add_nonneg ht hu
  exact plaquette_chord_le_of_link_chord U V hv p

private lemma abs_endpoint_sub_le {f g : ℝ → ℝ} {T C : ℝ} (hT : 0 ≤ T)
    (hd : ∀ t ∈ Set.Icc 0 T, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Set.Icc 0 T, |g t| ≤ C) : |f T-f 0| ≤ C*T := by
  simpa only [Real.norm_eq_abs, sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht => (hd t ht).hasDerivWithinAt)
      (fun t (ht : t ∈ Set.Ico 0 T) => by
        simpa only [Real.norm_eq_abs] using hg t (Set.Ico_subset_Icc_self ht))
      T (Set.right_mem_Icc.mpr hT)

/-- A thermal rectangle of actual output rotations has a volume-uniform
mixed log-density bound. The two rotation lengths multiply the local
score covariance. The complete incoming Wilson partition is used at
all four corners and throughout the comparison. -/
theorem abs_wilson_log_rectangle_le {α β r uV : ℝ} (hα : 0 < α) (hα8 : α ≤ 8)
    (hr : 0 < r) (hrbound : 3*r ≤ curvedRegularRadius α 0) (huV : 0 ≤ uV)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α 0 ≤ β)
    (hthreshold : let rate := curvedChartRate α 0
      connectionThreshold α (rate/32) (pathFlagBudget α 0 rate (r^2/2) uV) uV 0 r 0 ≤ β)
    (V : Field n) {θ₀ θ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθsmall : θ ≤ curvedHessianRate α 0/1728)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ θ₀)
    (hVbudget : β*θ^2/2 ≤ uV) {l k : Link 4 n} (hlk : l ≠ k)
    (a b : Frame) {T U : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U) (hroom : θ₀+4*(T+U) ≤ θ) :
    let L := fun t u => Real.log (coarseDensity n (α*β) (wilsonDensity n β) (outputRectangle V l k a b t u))
    |L T U+L 0 0-L T 0-L 0 U| ≤
      α^2*β*(thermalCovarianceAmplitude α 0 r uV+2*(1+outputScoreFourth α uV))*
        Real.exp (-(curvedChartRate α 0/384)*dist l k)*T*U := by
  intro L
  let D := fun t u => deriv (fun x => L x u) t
  let A := α^2*β*(thermalCovarianceAmplitude α 0 r uV+2*(1+outputScoreFourth α uV))*
    Real.exp (-(curvedChartRate α 0/384)*dist l k)
  let W := wilsonDensity n β
  let s := α*β
  let C := fun t u =>
    covariance volume (posteriorWeight s W (outputRectangle V l k a b t u))
      (outputScore s l a (outputRectangle V l k a b t u)) (outputScore s k b (outputRectangle V l k a b t u))
  have hp := SU2WilsonAveragedBlock.wilsonDensity_pos n β
  have hθ : 0 ≤ θ := by linarith only [hθ₀,hT,hU,hroom]
  have hC (t u : ℝ) (ht : t ∈ Set.Icc 0 T) (hu : u ∈ Set.Icc 0 U) : |C t u| ≤ A := by
    have hchord (p : Plaquette 4 n) :
        ‖quaternion (holonomy (fun i => outputRectangle V l k a b t u (linkAt p i))) - 1‖ ≤ θ :=
      (rectangle_plaquette_chord_le V hlk a b (Set.mem_Icc.mp ht).1 (Set.mem_Icc.mp hu).1 p).trans (by
        linarith only [hV p,(Set.mem_Icc.mp ht).2,(Set.mem_Icc.mp hu).2,hroom])
    exact abs_outputScore_covariance_le hα hα8 hr hrbound huV hthermal hthreshold
      (outputRectangle V l k a b t u) hθ hθsmall hchord hVbudget l k a b
  have hD (t : ℝ) (ht : t ∈ Set.Icc 0 T) : |D t U-D t 0| ≤ A*U :=
    abs_endpoint_sub_le hU (fun u _ => hasDerivAt_log_coarseDensity_mixed s W hp V hlk a b t u)
      (fun u hu => hC t u ht hu)
  have hL (t u : ℝ) : HasDerivAt (fun x => L x u) (D t u) t := by
    have h := hasDerivAt_log_coarseDensity_rotate s W hp (rotateLink k b u V) l a t
    simp_rw [← rectangle_left hlk V a b _ u] at h
    exact h.congr_deriv h.deriv.symm
  have hh := abs_endpoint_sub_le hT (fun t _ => (hL t U).sub (hL t 0)) hD
  change |(L T U-L T 0)-(L 0 U-L 0 0)| ≤ (A*U)*T at hh
  change |L T U+L 0 0-L T 0-L 0 U| ≤ A*T*U
  rw [show L T U+L 0 0-L T 0-L 0 U = (L T U-L T 0)-(L 0 U-L 0 0) by ring]
  exact hh.trans_eq (by ring)

private lemma abs_telescope_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (F : Finset ι → ℝ) (M : ι → ℝ)
    (h : ∀ C ⊆ S, ∀ e ∈ S, e ∉ C → |F (insert e C)-F C| ≤ M e) :
    |F S-F ∅| ≤ ∑ e ∈ S, M e := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    have hs : S ⊆ insert e S := subset_insert _ _
    have hstep := h S hs e (mem_insert_self _ _) he
    rw [sum_insert he]
    calc
      _ = |(F (insert e S)-F S)+(F S-F ∅)| := by
        rw [sub_add_sub_cancel]
      _ ≤ |F (insert e S)-F S|+|F S-F ∅| := abs_add_le _ _
      _ ≤ _ := add_le_add hstep (ih (fun C hC f hf => h C (hC.trans hs) f (hs hf)))

private lemma abs_patch_telescope_le {ι : Type*} [DecidableEq ι] (S T : Finset ι) (hST : Disjoint S T)
    (F : Finset ι → ℝ) (M : ι → ι → ℝ)
    (h : ∀ C ⊆ S ∪ T, ∀ e ∈ S, ∀ f ∈ T, e ∉ C → f ∉ C →
      |F (insert e (insert f C))+F C-F (insert e C)-F (insert f C)| ≤ M e f) :
    |F (S ∪ T)+F ∅-F S-F T| ≤ ∑ e ∈ S, ∑ f ∈ T, M e f := by
  let A (B : Finset ι) := F (B ∪ T)-F B
  have hA := abs_telescope_le S A (fun e => ∑ f ∈ T, M e f)
  have hbound (B : Finset ι) (hB : B ⊆ S) (e : ι) (he : e ∈ S) (heB : e ∉ B) :
      |A (insert e B)-A B| ≤ ∑ f ∈ T, M e f := by
    let G (D : Finset ι) := F (insert e (B ∪ D))-F (B ∪ D)
    have hG (D : Finset ι) (hD : D ⊆ T) (f : ι) (hf : f ∈ T) (hfD : f ∉ D) :
        |G (insert f D)-G D| ≤ M e f := by
      have heT : e ∉ T := fun hmem => disjoint_left.mp hST he hmem
      have hfS : f ∉ S := fun hmem => disjoint_left.mp hST hmem hf
      have hh := h (B ∪ D) (union_subset_union hB hD) e he f hf
        (fun he' => (mem_union.mp he').elim heB (fun hmem => heT (hD hmem)))
        (fun hf' => (mem_union.mp hf').elim (fun hmem => hfS (hB hmem)) hfD)
      dsimp only [G]
      rw [union_insert]
      rw [show F (insert e (insert f (B ∪ D)))-F (insert f (B ∪ D))-
        (F (insert e (B ∪ D))-F (B ∪ D)) =
        F (insert e (insert f (B ∪ D)))+F (B ∪ D)-F (insert e (B ∪ D))-F (insert f (B ∪ D))
          by ring]
      exact hh
    have hg := abs_telescope_le T G (M e) hG
    simp only [G, union_empty] at hg
    simp only [A, insert_union]
    rw [show F (insert e (B ∪ T))-F (insert e B)-(F (B ∪ T)-F B) =
      F (insert e (B ∪ T))-F (B ∪ T)-(F (insert e B)-F B) by ring]
    exact hg
  have hh := hA hbound
  simp only [A, empty_union] at hh
  rw [show F (S ∪ T)+F ∅-F S-F T = F (S ∪ T)-F S-(F T-F ∅) by ring]
  exact hh

/-- Rotate a chosen retained patch using independently prescribed frames
and angles, leaving the other links at the common original field. -/
def rotatePatch (V : Field n) (frame : Link 4 n → Frame) (angle : Link 4 n → ℝ)
    (S : Finset (Link 4 n)) : Field n :=
  fun l => if l ∈ S then flow (frame l) (angle l)*V l else V l

@[simp] lemma rotatePatch_empty (V : Field n) (frame : Link 4 n → Frame) (angle : Link 4 n → ℝ) :
    rotatePatch V frame angle ∅ = V := by
  funext l
  simp [rotatePatch]

private lemma rotatePatch_insert {S : Finset (Link 4 n)} {l : Link 4 n} (hl : l ∉ S)
    (V : Field n) (frame : Link 4 n → Frame) (angle : Link 4 n → ℝ) :
    rotatePatch V frame angle (insert l S) =
      rotateLink l (frame l) (angle l) (rotatePatch V frame angle S) := by
  funext e
  by_cases h : e = l
  · subst e
    simp [rotatePatch, rotateLink, hl]
  · simp [rotatePatch, rotateLink, h]

private lemma rotatePatch_chord_le (V : Field n) (frame : Link 4 n → Frame) (angle : Link 4 n → ℝ)
    {K : Finset (Link 4 n)} {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ l ∈ K, 0 ≤ angle l ∧ angle l ≤ c) (p : Plaquette 4 n) :
    ‖quaternion (holonomy (fun i => rotatePatch V frame angle K (linkAt p i))) - 1‖ ≤
      ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ + 4*c := by
  let U := rotatePatch V frame angle K
  have hv (l : Link 4 n) : ‖quaternion (U l)-quaternion (V l)‖ ≤ c := by
    by_cases hk : l ∈ K
    · simp only [U, rotatePatch, hk, ite_true]
      exact (norm_flow_mul_sub_le (frame l) (V l) (angle l)).trans (by
        rw [abs_of_nonneg (ha l hk).1]; exact (ha l hk).2)
    · simp only [U, rotatePatch, hk, ite_false, sub_self, norm_zero]
      exact hc
  exact plaquette_chord_le_of_link_chord U V hv p

/-- The exact mixed logarithmic change for two finite retained patches
is bounded by the sum of their link-to-link responses. The curvature
and coupling conditions precede volume, sizes, locations and frames. -/
theorem abs_wilson_log_patches_le {α β r uV : ℝ} (hα : 0 < α) (hα8 : α ≤ 8)
    (hr : 0 < r) (hrbound : 3*r ≤ curvedRegularRadius α 0) (huV : 0 ≤ uV)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α 0 ≤ β)
    (hthreshold : let rate := curvedChartRate α 0
      connectionThreshold α (rate/32) (pathFlagBudget α 0 rate (r^2/2) uV) uV 0 r 0 ≤ β)
    (V : Field n) {θ₀ θ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθsmall : θ ≤ curvedHessianRate α 0/1728)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ θ₀)
    (hVbudget : β*θ^2/2 ≤ uV) (S T : Finset (Link 4 n)) (hST : Disjoint S T)
    (frame : Link 4 n → Frame) (angle : Link 4 n → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ l ∈ S ∪ T, 0 ≤ angle l ∧ angle l ≤ c) (hroom : θ₀+12*c ≤ θ) :
    let L := fun K => Real.log (coarseDensity n (α*β) (wilsonDensity n β) (rotatePatch V frame angle K))
    |L (S ∪ T)+L ∅-L S-L T| ≤ ∑ l ∈ S, ∑ k ∈ T,
      α^2*β*(thermalCovarianceAmplitude α 0 r uV+2*(1+outputScoreFourth α uV))*
        Real.exp (-(curvedChartRate α 0/384)*dist l k)*angle l*angle k := by
  intro L
  apply abs_patch_telescope_le S T hST L
  intro C hC l hl k hk hlC hkC
  have hlk : l ≠ k := fun h => disjoint_left.mp hST hl (h.symm ▸ hk)
  have hal := ha l (mem_union_left _ hl)
  have hak := ha k (mem_union_right _ hk)
  let V₀ := rotatePatch V frame angle C
  have hV₀ (p : Plaquette 4 n) : ‖quaternion (holonomy (fun i => V₀ (linkAt p i))) - 1‖ ≤ θ₀+4*c :=
    (rotatePatch_chord_le V frame angle hc (fun e he => ha e (hC he)) p).trans
      (add_le_add (hV p) le_rfl)
  have h := abs_wilson_log_rectangle_le hα hα8 hr hrbound huV hthermal hthreshold V₀
    (show 0 ≤ θ₀+4*c by positivity) hθsmall hV₀ hVbudget hlk (frame l) (frame k) hal.1 hak.1
    (show θ₀+4*c+4*(angle l+angle k) ≤ θ by linarith only [hal.2, hak.2, hroom])
  have hswap : insert l (insert k C) = insert k (insert l C) := insert_comm _ _ _
  have hkC' : k ∉ insert l C := fun hx => (mem_insert.mp hx).elim (Ne.symm hlk) hkC
  dsimp only [L]
  rw [hswap, rotatePatch_insert hkC' V frame angle, rotatePatch_insert hlC V frame angle,
    rotatePatch_insert hkC V frame angle]
  simpa only [outputRectangle, WilsonOrderedLie.rotateLink_zero] using h

end SpatialResponse

section CentralSeam

open scoped ContDiff
open SU2WilsonCoordinates (Vector expChart expChart_zero)
open WilsonFlatGauge (holonomySeam holonomySeam_flat)
open WilsonKineticResponse (Tangent rotate)

/-- Left log directions that vary only the four based seam holonomies. -/
def seamTangent (n : ℕ) : (Fin 4 → Vector) →ₗ[ℝ] Tangent n where
  toFun a e := if (e.1 e.2).val + 1 = n + 3 then a e.2 else 0
  map_add' a b := by
    funext e
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' t a := by
    funext e
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

lemma rotate_holonomySeam {n : ℕ} (u : Fin 4 → SU2) (a : Fin 4 → Vector) :
    rotate (holonomySeam u : Field n) (seamTangent n a) =
      holonomySeam (fun μ => expChart (a μ) * u μ) := by
  funext e
  simp only [rotate, holonomySeam, seamTangent, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> simp

/-- At central holonomies, rotating one seam in any Lie direction is an
exact flat curve. Several such directions need not commute. -/
theorem centralSeam_single_flat {n : ℕ} (u : Fin 4 → SU2)
    (hu : ∀ μ q, Commute (u μ) q) (μ : Fin 4) (v : Vector) (t : ℝ)
    (p : Plaquette 4 n) :
    holonomy (fun i => rotate (holonomySeam u : Field n)
      (t • seamTangent n (Pi.single μ v)) (linkAt p i)) = 1 := by
  rw [← map_smul, rotate_holonomySeam]
  apply holonomySeam_flat
  intro i j
  by_cases hi : i = μ
  · by_cases hj : j = μ
    · subst i j
      exact Commute.refl _
    · simp only [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, expChart_zero, one_mul]
      exact (hu j _).symm
  · simp only [Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero, expChart_zero, one_mul]
    exact hu i _

/-- Matching the full Hessian along every flat field kills its first
variation in every seam direction at central holonomies. Linearity in the
differentiating slot is what allows noncommuting seam directions to be added. -/
theorem centralSeam_hessian_fderiv_eq_zero {n : ℕ} (u : Fin 4 → SU2)
    (hu : ∀ μ q, Commute (u μ) q) (F : Tangent n → ℝ)
    (hF : ContDiffAt ℝ 3 F 0)
    (hflat : ∀ a : Tangent n,
      (∀ p : Plaquette 4 n, holonomy (fun i => rotate (holonomySeam u : Field n) a
        (linkAt p i)) = 1) → fderiv ℝ (fderiv ℝ F) a = 0)
    (a : Fin 4 → Vector) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ F)) 0 (seamTangent n a) = 0 := by
  let H := fderiv ℝ (fderiv ℝ F)
  have hH : DifferentiableAt ℝ H 0 :=
    ((hF.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  have hsingle (μ : Fin 4) :
      fderiv ℝ H 0 (seamTangent n (Pi.single μ (a μ))) = 0 := by
    let A := seamTangent n (Pi.single μ (a μ))
    ext B C
    change fderiv ℝ H 0 A B C = 0
    have hline : HasDerivAt (fun t : ℝ => t • A) A 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const A
    have heval := (hH.hasFDerivAt.clm_apply (hasFDerivAt_const B (0 : Tangent n))).clm_apply
      (hasFDerivAt_const C (0 : Tangent n))
    have hh := heval.comp_hasDerivAt_of_eq (f := fun t : ℝ => t • A) 0 hline
      (zero_smul ℝ A).symm
    have hd : HasDerivAt (fun t : ℝ => H (t • A) B C) (fderiv ℝ H 0 A B C) 0 := by
      simpa only [Function.comp_def, _root_.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, _root_.zero_apply, map_zero, add_zero, zero_add] using hh
    have he : (fun t : ℝ => H (t • A) B C) = fun _ => 0 := by
      funext t
      have hz : H (t • A) = 0 := hflat _ (centralSeam_single_flat u hu μ (a μ) t)
      simp only [hz, _root_.zero_apply]
    rw [he] at hd
    simpa only [deriv_const] using hd.deriv.symm
  have ha : a = ∑ μ : Fin 4, Pi.single μ (a μ) := by
    funext μ
    rw [Finset.sum_apply, Finset.sum_eq_single μ]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj.symm]
    · simp
  change fderiv ℝ H 0 (seamTangent n a) = 0
  conv_lhs => rw [ha]
  rw [map_sum, map_sum]
  exact Finset.sum_eq_zero (fun μ _ => hsingle μ)

end CentralSeam

section SignedInterpolation

open WilsonBlockElimination (thirdCumulant interpolationWeight interpolationWeight_pos)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Signed change of the second free-energy response along the exponential
interpolation of two costs. The response marks of the cost difference may
include the exact common-trial subtraction. -/
theorem hasDerivAt_signedInterpolationHessian
    (R H F G J B D L : C(X, ℝ)) (t : ℝ) :
    HasDerivAt (fun s => expectation μ (interpolationWeight R H s) (J + s • L) -
        covariance μ (interpolationWeight R H s) (F + s • B) (G + s • D))
      (expectation μ (interpolationWeight R H t) L -
        covariance μ (interpolationWeight R H t) B (G + t • D) -
        covariance μ (interpolationWeight R H t) (F + t • B) D -
        covariance μ (interpolationWeight R H t) (J + t • L) H +
        thirdCumulant μ (interpolationWeight R H t) (F + t • B) (G + t • D) H) t := by
  have := nonempty_of_isProbabilityMeasure μ
  have hWeight : Continuous (fun z : ℝ × X => interpolationWeight R H z.1 z.2) := by
    simp only [interpolationWeight, ContinuousMap.coe_mk]
    fun_prop
  have hAffine (A C : C(X, ℝ)) : Continuous (fun z : ℝ × X => (A + z.1 • C) z.2) := by
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    fun_prop
  have hdWeight (s : ℝ) (x : X) : HasDerivAt (fun u => interpolationWeight R H u x)
      (-(1 : ℝ) * (interpolationWeight R H s x * H x)) s := by
    convert (((hasDerivAt_const s (R x)).add ((hasDerivAt_id s).mul_const (H x))).neg.exp)
      using 1 <;> simp [interpolationWeight]
  have hdAffine (A C : C(X, ℝ)) (s : ℝ) (x : X) :
      HasDerivAt (fun u : ℝ => (A + u • C) x) (C x) s := by
    simpa only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, id_eq, one_mul,
      Pi.add_apply, zero_add] using! ((hasDerivAt_id s).mul_const (C x)).const_add (A x)
  have h := WilsonBoundaryResponse.hasDerivAt_logPartitionHessian μ 1
    (interpolationWeight R H) (fun _ => H) (fun s => F + s • B) (fun s => G + s • D)
    (fun s => J + s • L) (fun _ => B) (fun _ => D) (fun _ => L)
    hWeight (H.continuous.comp continuous_snd) (hAffine F B) (hAffine G D) (hAffine J L)
    (B.continuous.comp continuous_snd) (D.continuous.comp continuous_snd)
    (L.continuous.comp continuous_snd) hdWeight (hdAffine F B) (hdAffine G D) (hdAffine J L)
    t (interpolationWeight_pos R H t)
  simp only [one_pow, one_mul] at h
  refine (h.neg.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall (fun s => by simp only [Pi.neg_apply]; ring)

end SignedInterpolation

end Mettapedia.QuantumTheory.YangMills.WilsonIncomingMixedResponse
