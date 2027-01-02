/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCrossingRow

/-!
# Contact of the held Wilson pin predictor

Root the two older fields together, transporting the previous kernel
centers in the same frames as the intermediate links. The affine
predictor then consists of rooted two-link words and held leg terms.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Finset MeasureTheory
open scoped Classical InnerProductSpace Quaternion Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonCrossingContact

open StrongCouplingCrossing (Link Site step)
open WilsonDyadicGeometry (doubleIndex doubleSite gaugeAct)
open WilsonMaxwellBlock (lowerSite lowerSite_doubleSite)
open WilsonBlockGauge (coordinateGauge coordinateGauge_eq_one gaugeFix gaugeFix_tree
  gaugeFix_idempotent IsTree)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates
open SU2WilsonAveragedBlock (Field density density_gauge density_pos)
open SU2WilsonAveragedKernel (frame frame_apply)
open SU2WilsonAveragedPaths (mean mean_gauge)
open SU2WilsonAveragedRooted (RootConfig rootedSection integral_rootedSection)
open SU2WilsonAveragedOddRows (CrossingOffset crossingLink withinLink rooted_mean_eq_crossing_sum)
open WilsonCrossingRow

variable {n : ℕ}

/-- The affine predictor summed over the actual rows of the incoming score. -/
def affinePinScore (s : ℝ) (U : Field n) (a : Link 4 n → Vector)
    (X : Field (doubleIndex n)) (Y : Field (doubleIndex (doubleIndex n))) : ℝ :=
  ∑ l, affineRowPinScore s (leftLeg X l) (rightLeg X l) (U l) (previousCenters X Y l) (a l)

@[fun_prop] theorem continuous_affinePinScore (s : ℝ) (U : Field n) (a : Link 4 n → Vector) :
    Continuous (fun p : Field (doubleIndex n) × Field (doubleIndex (doubleIndex n)) =>
      affinePinScore s U a p.1 p.2) := by
  let P := Field (doubleIndex n) × Field (doubleIndex (doubleIndex n))
  have hX : Continuous (fun p : P => p.1) := continuous_fst
  have hY : Continuous (fun p : P => p.2) := continuous_snd
  have hg (x : Site 4 (doubleIndex n)) := (WilsonBlockGauge.continuous_coordinateGauge x).comp hX
  have hq (e : Link 4 (doubleIndex n)) :=
    continuous_quaternion.comp ((continuous_apply e).comp (WilsonBlockGauge.continuous_gaugeFix.comp hX))
  unfold affinePinScore
  apply continuous_finsetSum
  intro l _
  let q := quaternion (U l)
  have hc : Continuous (fun _ : P => q * imaginary (a l)) := continuous_const
  have hM (i : CrossingOffset l.2) : Continuous (fun p : P => previousCenters p.1 p.2 l i) := by
    let e := crossingLink l i
    have h := ((continuous_quaternion.comp (hg e.1)).mul
      ((SU2WilsonAveragedPaths.continuous_mean e).comp hY)).mul
        (continuous_quaternion.comp (hg (e.1 + step e.2)).inv)
    exact h
  have hL := continuous_finsetSum (univ : Finset (CrossingOffset l.2)) fun i _ =>
    hc.inner (hM i) (𝕜 := ℝ)
  have hR := continuous_finsetSum (univ : Finset (CrossingOffset l.2)) fun i _ =>
    ((hq (withinLink l i)).mul_const q).add ((hq (withinLink (l.1+step l.2,l.2) i)).const_mul q)
  have h := (hL.add ((hc.inner (hR.const_smul (1/16:ℝ)) (𝕜 := ℝ)).const_mul (8:ℝ))).const_mul (-(s/9))
  exact h

private theorem coordinateGauge_one_of_rooted (X : Field (doubleIndex n)) (hX : gaugeFix X = X) :
    coordinateGauge X = 1 := by
  apply coordinateGauge_eq_one
  intro e he
  rw [← hX]
  exact gaugeFix_tree X e he

private theorem previousCenters_of_rooted (X : Field (doubleIndex n)) (hX : gaugeFix X = X)
    (Y : Field (doubleIndex (doubleIndex n))) (l : Link 4 n) :
    previousCenters X Y l = fun ε => mean Y (crossingLink l ε) := by
  unfold previousCenters
  rw [coordinateGauge_one_of_rooted X hX]
  simp only [Pi.one_apply, frame_apply, inv_one, quaternion_one, one_mul, mul_one]

/-- In an absolute rooted frame the predictor retains the two within-cell
leg terms and the actual older path centers. -/
theorem affinePinScore_rooted (s : ℝ) (U : Field n) (a : Link 4 n → Vector)
    (X : Field (doubleIndex n)) (hX : gaugeFix X = X) (Y : Field (doubleIndex (doubleIndex n))) :
    affinePinScore s U a X Y =
      -(s / 9) * ∑ l : Link 4 n,
        ((∑ ε : CrossingOffset l.2, ⟪quaternion (U l) * imaginary (a l), mean Y (crossingLink l ε)⟫_ℝ) +
        (1 / 2 : ℝ) * ∑ ε : CrossingOffset l.2,
          ⟪quaternion (U l) * imaginary (a l),
            quaternion (X (withinLink l ε)) * quaternion (U l) +
            quaternion (U l) * quaternion (X (withinLink (l.1 + step l.2,l.2) ε))⟫_ℝ) := by
  unfold affinePinScore
  rw [mul_sum]
  apply sum_congr rfl
  intro l _
  rw [affineRowPinScore, previousCenters_of_rooted X hX Y l]
  simp only [rowCenter, leftLeg, rightLeg, hX, inner_smul_right, inner_sum]
  ring

private def olderGauge (X : Field (doubleIndex n)) :
    Site 4 (doubleIndex (doubleIndex n)) → SU2 :=
  fun y => coordinateGauge X (lowerSite y)

private theorem affinePinScore_pair_gaugeFix (s : ℝ) (U : Field n) (a : Link 4 n → Vector)
    (X : Field (doubleIndex n)) (Y : Field (doubleIndex (doubleIndex n))) :
    affinePinScore s U a (gaugeFix X) (gaugeAct (olderGauge X) Y) = affinePinScore s U a X Y := by
  have hM (l : Link 4 n) :
      previousCenters (gaugeFix X) (gaugeAct (olderGauge X) Y) l = previousCenters X Y l := by
    rw [previousCenters_of_rooted _ (gaugeFix_idempotent X)]
    funext ε
    rw [mean_gauge]
    simp only [olderGauge, lowerSite_doubleSite, previousCenters, frame_apply]
  have hA (l : Link 4 n) : leftLeg (gaugeFix X) l = leftLeg X l := by
    unfold leftLeg
    rw [gaugeFix_idempotent]
  have hB (l : Link 4 n) : rightLeg (gaugeFix X) l = rightLeg X l := by
    unfold rightLeg
    rw [gaugeFix_idempotent]
  simp only [affinePinScore, hA, hB, hM]

private theorem affinePinScore_older_gaugeFix (s : ℝ) (U : Field n) (a : Link 4 n → Vector)
    (X : Field (doubleIndex n)) (Y : Field (doubleIndex (doubleIndex n))) :
    affinePinScore s U a X (gaugeFix Y) = affinePinScore s U a X Y := by
  simp only [affinePinScore, affineRowPinScore, previousCenters, WilsonCrossingRotation.mean_gaugeFix]

/-- Absolute rooted variables for two older layers have their product Haar
reference. The entire prefix and the two normalized likelihoods remain
inside the marked integral. -/
theorem integral_affinePinScore_rooted (s : ℝ) (U : Field n) (a : Link 4 n → Vector)
    (W : C(Field (doubleIndex (doubleIndex n)),ℝ))
    (hW : ∀ g Y,W (gaugeAct g Y) = W Y) (H : C(ℝ,ℝ)) :
    let D (X : Field (doubleIndex n)) (Y : Field (doubleIndex (doubleIndex n))) :=
      W Y * density (doubleIndex n) s (X,Y) * density n s (U,X) *
        H (affinePinScore s U a X Y)
    (∫ p : Field (doubleIndex n) × Field (doubleIndex (doubleIndex n)), D p.1 p.2
      ∂(volume.prod volume)) =
      ∫ p : RootConfig n × RootConfig (doubleIndex n),
        D (rootedSection n 1 p.1) (rootedSection (doubleIndex n) 1 p.2) ∂(volume.prod volume) := by
  intro D
  let F : C(Field (doubleIndex n) × Field (doubleIndex (doubleIndex n)),ℝ) :=
    ⟨fun p => D p.1 p.2, by dsimp only [D]; fun_prop⟩
  have hY (X : Field (doubleIndex n)) (Y : Field (doubleIndex (doubleIndex n))) :
      F (X,gaugeFix Y) = F (X,Y) := by
    change D X (gaugeFix Y) = D X Y
    dsimp only [D]
    rw [show W (gaugeFix Y) = W Y from hW (coordinateGauge Y) Y,
      SU2WilsonAveragedGauge.density_gaugeFix, affinePinScore_older_gaugeFix]
  have hXY (X : Field (doubleIndex n)) (Y : Field (doubleIndex (doubleIndex n))) :
      F (gaugeFix X,gaugeAct (olderGauge X) Y) = F (X,Y) := by
    have hd := density_gauge (doubleIndex n) s (olderGauge X) Y X
    simp only [olderGauge, lowerSite_doubleSite] at hd
    change density (doubleIndex n) s (gaugeFix X,gaugeAct (olderGauge X) Y) =
      density (doubleIndex n) s (X,Y) at hd
    change D (gaugeFix X) (gaugeAct (olderGauge X) Y) = D X Y
    dsimp only [D]
    rw [hW, hd, SU2WilsonAveragedGauge.density_gaugeFix, affinePinScore_pair_gaugeFix]
  let G : C(Field (doubleIndex n),ℝ) := ⟨fun X => ∫ Y,F (X,Y),
    by
      simpa only [Measure.restrict_univ] using
        (continuous_parametric_integral_of_continuous
          (μ := (volume : Measure (Field (doubleIndex (doubleIndex n)))))
          F.continuous (s := Set.univ) isCompact_univ)⟩
  have hG (X : Field (doubleIndex n)) : G (gaugeFix X) = G X := by
    change (∫ Y,F (gaugeFix X,Y)) = ∫ Y,F (X,Y)
    have hm := SU2WilsonAveragedGauge.measurePreserving_gaugeAct (olderGauge X)
    have hp : Continuous (fun Y : Field (doubleIndex (doubleIndex n)) => (gaugeFix X,Y)) :=
      continuous_const.prodMk continuous_id
    have hf := F.continuous.comp hp
    have h := integral_map_of_stronglyMeasurable
      (μ := (volume : Measure (Field (doubleIndex (doubleIndex n)))))
      hm.measurable hf.stronglyMeasurable
    rw [hm.map_eq] at h
    refine h.trans ?_
    exact integral_congr_ae (ae_of_all _ (hXY X))
  let Froot : C(RootConfig n × RootConfig (doubleIndex n),ℝ) :=
    ⟨fun p => D (rootedSection n 1 p.1) (rootedSection (doubleIndex n) 1 p.2),
      by
        have hp : Continuous (fun p : RootConfig n × RootConfig (doubleIndex n) =>
            (rootedSection n 1 p.1, rootedSection (doubleIndex n) 1 p.2)) :=
          ((SU2WilsonAveragedRooted.continuous_rootedSection n 1).comp continuous_fst).prodMk
            ((SU2WilsonAveragedRooted.continuous_rootedSection (doubleIndex n) 1).comp continuous_snd)
        have h := F.continuous.comp hp
        exact h⟩
  change (∫ p,F p ∂(volume.prod volume)) = ∫ p,Froot p ∂(volume.prod volume)
  rw [integral_prod _ (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ F.continuous),
    integral_prod _ (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ Froot.continuous)]
  change (∫ X,G X) = _
  rw [integral_rootedSection n 1 G hG]
  apply integral_congr_ae
  filter_upwards [] with p
  let J : C(Field (doubleIndex (doubleIndex n)),ℝ) :=
    ⟨fun Y => F (rootedSection n 1 p,Y), by
      have hp : Continuous (fun Y : Field (doubleIndex (doubleIndex n)) => (rootedSection n 1 p,Y)) :=
        continuous_const.prodMk continuous_id
      have h := F.continuous.comp hp
      exact h⟩
  exact integral_rootedSection (doubleIndex n) 1 J (hY (rootedSection n 1 p))

open WilsonBlockElimination (normalizedLaw integral_normalizedLaw expectation)

/-- The actual two-kernel weight at a held pin, with its preceding density. -/
def heldWeight (s : ℝ) (U : Field n) (W : C(Field (doubleIndex (doubleIndex n)),ℝ)) :
    C(Field (doubleIndex n) × Field (doubleIndex (doubleIndex n)),ℝ) :=
  ⟨fun p => W p.2 * density (doubleIndex n) s (p.1,p.2) * density n s (U,p.1), by fun_prop⟩

/-- Independent absolute rooted coordinates for the two older fields. -/
def rootedFields (n : ℕ) : C(RootConfig n × RootConfig (doubleIndex n),
    Field (doubleIndex n) × Field (doubleIndex (doubleIndex n))) :=
  ⟨fun p => (rootedSection n 1 p.1,rootedSection (doubleIndex n) 1 p.2),
    ((SU2WilsonAveragedRooted.continuous_rootedSection n 1).comp continuous_fst).prodMk
      ((SU2WilsonAveragedRooted.continuous_rootedSection (doubleIndex n) 1).comp continuous_snd)⟩

/-- Expectations of the actual affine mark in the two normalized laws
agree. Taking the identity and its square preserves the variance. -/
theorem integral_normalized_affinePinScore_rooted (s : ℝ) (U : Field n) (a : Link 4 n → Vector)
    (W : C(Field (doubleIndex (doubleIndex n)),ℝ))
    (hW : ∀ g Y,W (gaugeAct g Y) = W Y) (hW₀ : ∀ Y,0 < W Y) (H : C(ℝ,ℝ)) :
    let F := heldWeight s U W
    let e := rootedFields n
    (∫ p,H (affinePinScore s U a p.1 p.2) ∂normalizedLaw (volume.prod volume) F) =
      ∫ q,H (affinePinScore s U a (e q).1 (e q).2) ∂normalizedLaw (volume.prod volume) (F.comp e) := by
  intro F e
  let M : C(Field (doubleIndex n) × Field (doubleIndex (doubleIndex n)),ℝ) :=
    ⟨fun p => H (affinePinScore s U a p.1 p.2), by fun_prop⟩
  have hF (p : Field (doubleIndex n) × Field (doubleIndex (doubleIndex n))) : 0 < F p :=
    mul_pos (mul_pos (hW₀ p.2) (density_pos _ _ _)) (density_pos _ _ _)
  have hFe (q : RootConfig n × RootConfig (doubleIndex n)) : 0 < (F.comp e) q := hF (e q)
  change (∫ p,M p ∂normalizedLaw (volume.prod volume) F) =
    ∫ q,(M.comp e) q ∂normalizedLaw (volume.prod volume) (F.comp e)
  rw [integral_normalizedLaw _ F hF M, integral_normalizedLaw _ (F.comp e) hFe (M.comp e)]
  unfold expectation
  congr 1
  · exact integral_affinePinScore_rooted s U a W hW H
  · simpa only [ContinuousMap.one_apply, mul_one, F, e, heldWeight, rootedFields, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk] using
      integral_affinePinScore_rooted s U a W hW 1

/-- The normalized transport for every actual Wilson prefix and any fixed pin. -/
theorem integral_wilsonPrefix_affinePinScore_rooted (h : ℕ) (β : ℝ) (U : Field n)
    (a : Link 4 n → Vector) (H : C(ℝ,ℝ)) :
    let s := 4 * β
    let F := heldWeight s U (WilsonRegionalMinimum.wilsonPrefix n h β)
    let e := rootedFields n
    (∫ p,H (affinePinScore s U a p.1 p.2) ∂normalizedLaw (volume.prod volume) F) =
      ∫ q,H (affinePinScore s U a (e q).1 (e q).2) ∂normalizedLaw (volume.prod volume) (F.comp e) :=
  integral_normalized_affinePinScore_rooted (4 * β) U a _
    (WilsonKernelGaugeOrbit.wilsonPrefix_gauge n h β)
    (WilsonRegionalMinimum.wilsonPrefix_pos n h β) H

/-! ## Right translations of absolute rooted links -/

/-- Translate each link on the right by its prescribed Lie direction. -/
def translateField (X : Field n) (b : Link 4 n → Vector) (t : ℝ) : Field n :=
  fun e => X e * expChart (t • b e)

/-- Right translations with zero velocity on the tree stay in the rooted section. -/
theorem translateField_rooted (X : Field (doubleIndex n)) (hX : gaugeFix X = X)
    (b : Link 4 (doubleIndex n) → Vector) (hb : ∀ e,IsTree e → b e = 0) (t : ℝ) :
    gaugeFix (translateField X b t) = translateField X b t := by
  have hg : coordinateGauge (translateField X b t) = 1 := by
    apply coordinateGauge_eq_one
    intro e he
    have hx : X e = 1 := hX ▸ gaugeFix_tree X e he
    simp only [translateField, hx, hb _ he, smul_zero, expChart_zero, mul_one]
  rw [gaugeFix, hg]
  funext e
  simp only [gaugeAct, Pi.one_apply, inv_one, one_mul, mul_one]

/-- Insert the two Lie directions into an ordered two-link product. -/
def pathRate (x y : SU2) (a b : Vector) : ℍ :=
  (quaternion x * imaginary a) * quaternion y +
    (quaternion x * quaternion y) * imaginary b

private theorem hasDerivAt_link (X : Field n) (a : Link 4 n → Vector) (e : Link 4 n) :
    HasDerivAt (fun t => quaternion (translateField X a t e))
      (quaternion (X e) * imaginary (a e)) 0 := by
  simpa only [translateField, quaternion_mul] using
    (SU2WilsonAveragedHessian.hasDerivAt_expChart (a e)).const_mul (quaternion (X e))

private theorem hasDerivAt_path (X : Field n) (a : Link 4 n → Vector) (e f : Link 4 n) :
    HasDerivAt (fun t => quaternion (translateField X a t e) * quaternion (translateField X a t f))
      (pathRate (X e) (X f) (a e) (a f)) 0 := by
  simpa only [translateField, zero_smul, expChart_zero, mul_one, pathRate, add_comm, mul_assoc] using
    (hasDerivAt_link X a e).fun_mul (hasDerivAt_link X a f)

/-- Two independent unit letters give a bilinear chord bound for the
change of their ordered derivative. -/
theorem norm_pathRate_sub_le (x y x₀ y₀ : SU2) (a b : Vector) :
    ‖pathRate x y a b - pathRate x₀ y₀ a b‖ ≤
      (‖a‖ + ‖b‖) * (‖quaternion x - quaternion x₀‖ + ‖quaternion y - quaternion y₀‖) := by
  let d := quaternion x - quaternion x₀
  let e := quaternion y - quaternion y₀
  have h : pathRate x y a b - pathRate x₀ y₀ a b =
      (d * imaginary a * quaternion y + quaternion x₀ * imaginary a * e) +
      ((d * quaternion y + quaternion x₀ * e) * imaginary b) := by
    unfold pathRate d e
    noncomm_ring
  rw [h]
  have hi : ‖(d * quaternion y + quaternion x₀ * e) * imaginary b‖ ≤
      (‖d * quaternion y‖ + ‖quaternion x₀ * e‖) * ‖imaginary b‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) hi)).trans_eq ?_
  simp only [norm_mul, norm_quaternion, norm_imaginary, one_mul, mul_one, d, e]
  ring

/-- The derivative of the actual ordered path mean on the absolute rooted section. -/
def rootedMeanRate (Y : Field (doubleIndex n)) (c : Link 4 (doubleIndex n) → Vector)
    (l : Link 4 n) : ℍ :=
  (1 / 16 : ℝ) • ∑ ε : CrossingOffset l.2,
    let e := crossingLink l ε
    let f := withinLink l ε
    let g := withinLink (l.1 + step l.2,l.2) ε
    pathRate (Y f) (Y e) (c f) (c e) + pathRate (Y e) (Y g) (c e) (c g)

/-- Differentiation of the actual ordered mean in the rooted section. -/
theorem hasDerivAt_rootedMeanRate (Y : Field (doubleIndex n)) (hY : gaugeFix Y = Y)
    (c : Link 4 (doubleIndex n) → Vector) (hc : ∀ e,IsTree e → c e = 0) (l : Link 4 n) :
    HasDerivAt (fun t => mean (translateField Y c t) l) (rootedMeanRate Y c l) 0 := by
  have he (t : ℝ) := rooted_mean_eq_crossing_sum (translateField Y c t)
    (translateField_rooted Y hY c hc t) l
  rw [funext he]
  exact (HasDerivAt.fun_sum (u := (univ : Finset (CrossingOffset l.2))) fun ε _ =>
    (hasDerivAt_path Y c (withinLink l ε) (crossingLink l ε)).fun_add
      (hasDerivAt_path Y c (crossingLink l ε)
        (withinLink (l.1 + step l.2,l.2) ε))).const_smul (1 / 16 : ℝ)

/-- The affine predictor's contact under simultaneous absolute rooted
translations of the intermediate and preceding fields. -/
def affinePinContact (s : ℝ) (U : Field n) (a : Link 4 n → Vector)
    (X : Field (doubleIndex n)) (b : Link 4 (doubleIndex n) → Vector)
    (Y : Field (doubleIndex (doubleIndex n)))
    (c : Link 4 (doubleIndex (doubleIndex n)) → Vector) : ℝ :=
  -(s / 9) * ∑ l : Link 4 n,
    ((∑ ε : CrossingOffset l.2,
      ⟪quaternion (U l) * imaginary (a l), rootedMeanRate Y c (crossingLink l ε)⟫_ℝ) +
    (1 / 2 : ℝ) * ∑ ε : CrossingOffset l.2,
      let f := withinLink l ε
      let g := withinLink (l.1 + step l.2,l.2) ε
      ⟪quaternion (U l) * imaginary (a l),
        (quaternion (X f) * imaginary (b f)) * quaternion (U l) +
          quaternion (U l) * (quaternion (X g) * imaginary (b g))⟫_ℝ)

theorem hasDerivAt_affinePinScore (s : ℝ) (U : Field n) (a : Link 4 n → Vector)
    (X : Field (doubleIndex n)) (hX : gaugeFix X = X)
    (b : Link 4 (doubleIndex n) → Vector) (hb : ∀ e,IsTree e → b e = 0)
    (Y : Field (doubleIndex (doubleIndex n))) (hY : gaugeFix Y = Y)
    (c : Link 4 (doubleIndex (doubleIndex n)) → Vector) (hc : ∀ e,IsTree e → c e = 0) :
    HasDerivAt (fun t => affinePinScore s U a (translateField X b t) (translateField Y c t))
      (affinePinContact s U a X b Y c) 0 := by
  have he (t : ℝ) := affinePinScore_rooted s U a (translateField X b t)
    (translateField_rooted X hX b hb t) (translateField Y c t)
  rw [funext he]
  unfold affinePinContact
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro l _
  apply HasDerivAt.fun_add
  · apply HasDerivAt.fun_sum
    intro ε _
    simpa only [inner_zero_left, add_zero] using
      (hasDerivAt_const (0 : ℝ) (quaternion (U l) * imaginary (a l))).inner ℝ
        (hasDerivAt_rootedMeanRate Y hY c hc (crossingLink l ε))
  · apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro ε _
    let f := withinLink l ε
    let g := withinLink (l.1 + step l.2,l.2) ε
    have h := ((hasDerivAt_link X b f).mul_const (quaternion (U l))).fun_add
      ((hasDerivAt_link X b g).const_mul (quaternion (U l)))
    simpa only [inner_zero_left, add_zero, f, g] using
      (hasDerivAt_const (0 : ℝ) (quaternion (U l) * imaginary (a l))).inner ℝ h

open SU2WilsonAveragedLinearization (colorBlock hasDerivAt_mean_expChart)

private theorem gaugeFix_one (n : ℕ) : gaugeFix (1 : Field (doubleIndex n)) = 1 := by
  rw [gaugeFix, coordinateGauge_eq_one (1 : Field (doubleIndex n)) fun _ _ => rfl]
  funext e
  simp only [gaugeAct, Pi.one_apply, inv_one, mul_one]

private theorem rootedMeanRate_one (b : Link 4 (doubleIndex n) → Vector)
    (hb : ∀ e,IsTree e → b e = 0) (l : Link 4 n) :
    rootedMeanRate 1 b l = imaginary (colorBlock b l) := by
  have h := hasDerivAt_rootedMeanRate (1 : Field (doubleIndex n)) (gaugeFix_one n) b hb l
  have he (t : ℝ) : translateField (1 : Field (doubleIndex n)) b t = fun e => expChart (t • b e) := by
    funext e
    simp only [translateField, Pi.one_apply, one_mul]
  rw [funext he] at h
  exact h.unique (hasDerivAt_mean_expChart b l)

private theorem inner_imaginary (a b : Vector) : ⟪imaginary a, imaginary b⟫_ℝ = ⟪a,b⟫_ℝ :=
  (⟨imaginary,norm_imaginary⟩ : Vector →ₗᵢ[ℝ] ℍ).inner_map_map a b

private theorem sum_within_contact (a : Vector) (b : Link 4 (doubleIndex n) → Vector)
    (hb : ∀ e,IsTree e → b e = 0) (l : Link 4 n) :
    (1 / 2 : ℝ) * (∑ ε : CrossingOffset l.2,
      (⟪a,b (withinLink l ε)⟫_ℝ + ⟪a,b (withinLink (l.1 + step l.2,l.2) ε)⟫_ℝ)) =
      8 * ⟪a,colorBlock b l⟫_ℝ - ∑ ε : CrossingOffset l.2,⟪a,b (crossingLink l ε)⟫_ℝ := by
  have h := congrArg (fun q : ℍ => ⟪imaginary a,q⟫_ℝ) (rootedMeanRate_one b hb l)
  simp only [rootedMeanRate, pathRate, Pi.one_apply, quaternion_one, one_mul, mul_one,
    inner_smul_right, inner_sum, inner_add_right, inner_imaginary, sum_add_distrib] at h
  simp only [sum_add_distrib]
  linear_combination 8 * h

/-- At the identity, the two rooted ordered-path derivatives give the
older block source and the current source with its crossing part removed. -/
theorem affinePinContact_one (s : ℝ) (a : Link 4 n → Vector)
    (b : Link 4 (doubleIndex n) → Vector) (hb : ∀ e,IsTree e → b e = 0)
    (c : Link 4 (doubleIndex (doubleIndex n)) → Vector) (hc : ∀ e,IsTree e → c e = 0) :
    affinePinContact s 1 a 1 b 1 c = -(s / 9) * ∑ l : Link 4 n,
      (8 * ⟪a l,colorBlock b l⟫_ℝ - (∑ ε : CrossingOffset l.2,⟪a l,b (crossingLink l ε)⟫_ℝ) +
        ∑ ε : CrossingOffset l.2,⟪a l,colorBlock c (crossingLink l ε)⟫_ℝ) := by
  unfold affinePinContact
  congr 1
  apply sum_congr rfl
  intro l _
  simp only [Pi.one_apply, quaternion_one, one_mul, mul_one,
    rootedMeanRate_one c hc, inner_add_right, inner_imaginary]
  rw [sum_within_contact _ _ hb]
  ring

/-- Sum of the directional chord costs over the sixteen ordered words. -/
def meanRateChordBudget (Y Y₀ : Field (doubleIndex n))
    (c : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) : ℝ :=
  (1 / 16 : ℝ) * ∑ ε : CrossingOffset l.2,
    let e := crossingLink l ε
    let f := withinLink l ε
    let g := withinLink (l.1 + step l.2,l.2) ε
    let d (i : Link 4 (doubleIndex n)) := ‖quaternion (Y i) - quaternion (Y₀ i)‖
    (‖c f‖ + ‖c e‖) * (d f + d e) + (‖c e‖ + ‖c g‖) * (d e + d g)

private theorem norm_rootedMeanRate_sub_le (Y Y₀ : Field (doubleIndex n))
    (c : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) :
    ‖rootedMeanRate Y c l - rootedMeanRate Y₀ c l‖ ≤ meanRateChordBudget Y Y₀ c l := by
  unfold rootedMeanRate meanRateChordBudget
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 16),
    ← sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum ?_)) (by norm_num)
  intro ε _
  dsimp only
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add (norm_pathRate_sub_le _ _ _ _ _ _)
    (norm_pathRate_sub_le _ _ _ _ _ _))

private theorem norm_twoLegContact_sub_le (x y x₀ y₀ v : SU2) (b c : Vector) :
    ‖((quaternion x * imaginary b) * quaternion v + quaternion v * (quaternion y * imaginary c)) -
        ((quaternion x₀ * imaginary b) * quaternion v + quaternion v * (quaternion y₀ * imaginary c))‖ ≤
      ‖b‖ * ‖quaternion x - quaternion x₀‖ + ‖c‖ * ‖quaternion y - quaternion y₀‖ := by
  rw [add_sub_add_comm, ← sub_mul, ← sub_mul, ← mul_sub, ← sub_mul]
  apply (norm_add_le _ _).trans_eq
  simp only [norm_mul, norm_quaternion, norm_imaginary, one_mul, mul_one]
  ring

/-- A pointwise contact comparison against any two reference fields.
Each budget uses the direction norm and chords on the actual local paths. -/
theorem affinePinContact_abs_sub_le (s : ℝ) (U : Field n) (a : Link 4 n → Vector)
    (X X₀ : Field (doubleIndex n)) (b : Link 4 (doubleIndex n) → Vector)
    (Y Y₀ : Field (doubleIndex (doubleIndex n)))
    (c : Link 4 (doubleIndex (doubleIndex n)) → Vector) :
    |affinePinContact s U a X b Y c - affinePinContact s U a X₀ b Y₀ c| ≤ |s| / 9 *
      ∑ l : Link 4 n, ‖a l‖ *
        ((∑ ε : CrossingOffset l.2, meanRateChordBudget Y Y₀ c (crossingLink l ε)) +
        (1 / 2 : ℝ) * ∑ ε : CrossingOffset l.2,
          let f := withinLink l ε
          let g := withinLink (l.1 + step l.2,l.2) ε
          ‖b f‖ * ‖quaternion (X f) - quaternion (X₀ f)‖ +
            ‖b g‖ * ‖quaternion (X g) - quaternion (X₀ g)‖) := by
  unfold affinePinContact
  rw [← mul_sub, abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 9),
    ← sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)) (by positivity)
  intro l _
  rw [add_sub_add_comm, ← mul_sub, ← sum_sub_distrib, ← sum_sub_distrib]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2), mul_add, mul_left_comm _ (1 / 2 : ℝ)]
  refine add_le_add ((abs_sum_le_sum_abs _ _).trans ?_)
    (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (by norm_num))
  · rw [mul_sum]
    apply sum_le_sum
    intro ε _
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_mul, norm_quaternion, one_mul, norm_imaginary]
    exact mul_le_mul_of_nonneg_left (norm_rootedMeanRate_sub_le _ _ _ _) (norm_nonneg _)
  · rw [mul_sum]
    apply sum_le_sum
    intro ε _
    dsimp only
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_mul, norm_quaternion, one_mul, norm_imaginary]
    exact mul_le_mul_of_nonneg_left (norm_twoLegContact_sub_le _ _ _ _ _ _ _) (norm_nonneg _)

/-! ## The kinetic shift of the held mark -/

section Kinetic

variable {X Y U : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Two adjacent kernel precisions and the preceding quadratic form. -/
def kineticForm (Q : X →ₗ[ℝ] U) (R : Y →ₗ[ℝ] X)
    (B : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (s : ℝ) (p q : X × Y) : ℝ :=
  B p.2 q.2 + s * ⟪p.1 - R p.2, q.1 - R q.2⟫_ℝ + s * ⟪Q p.1, Q q.1⟫_ℝ

/-- The source from the pin before eliminating its incoming crossings. -/
def rawKineticScore (Q : X →ₗ[ℝ] U) (s : ℝ) (a : U) (q : X × Y) : ℝ :=
  -s * ⟪a, Q q.1⟫_ℝ

/-- The linear source from the within legs and the previous normalized
kernel centers. Here `w` repeats the pin direction on the eight crossings. -/
def affineKineticScore (Q : X →ₗ[ℝ] U) (R : Y →ₗ[ℝ] X) (s : ℝ)
    (a : U) (w : X) (q : X × Y) : ℝ :=
  -(s / 9) * (8 * ⟪a, Q q.1⟫_ℝ - ⟪w, q.1⟫_ℝ + ⟪w, R q.2⟫_ℝ)

theorem affineKineticScore_eq_shift_raw (Q : X →ₗ[ℝ] U) (R : Y →ₗ[ℝ] X)
    (B : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (s : ℝ) (a : U) (w : X) (hQw : Q w = a)
    (q : X × Y) :
    affineKineticScore Q R s a w q =
      rawKineticScore Q s a q + kineticForm Q R B s (w,0) q / 9 := by
  simp only [affineKineticScore, rawKineticScore, kineticForm, map_zero,
    sub_zero, LinearMap.zero_apply, zero_add, inner_sub_right, hQw]
  ring

/-- The same matched solve works after adding one ninth of the crossing
lift. The older precision is unchanged and can include winding terms. -/
theorem kineticForm_affineLift (Q : X →ₗ[ℝ] U) (R : Y →ₗ[ℝ] X)
    (B : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (s : ℝ) (a : U) (w : X) (hQw : Q w = a)
    (m : X × Y) (hm : ∀ q, kineticForm Q R B s m q = rawKineticScore Q s a q)
    (q : X × Y) :
    kineticForm Q R B s (m.1 + (1 / 9 : ℝ) • w,m.2) q = affineKineticScore Q R s a w q := by
  rw [affineKineticScore_eq_shift_raw Q R B s a w hQw, ← hm q]
  simp only [kineticForm, map_zero, sub_zero, LinearMap.zero_apply, zero_add,
    add_sub_right_comm, map_add, map_smul, inner_add_left, real_inner_smul_left]
  ring

/-- Conditioning away the crossings subtracts exactly the Gaussian
within-row variance from the raw matched energy. -/
theorem affineKineticScore_matchedEnergy (Q : X →ₗ[ℝ] U) (R : Y →ₗ[ℝ] X)
    (B : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (s : ℝ) (a : U) (w : X) (hQw : Q w = a)
    (hw : ⟪w, w⟫_ℝ = 8 * ⟪a, a⟫_ℝ)
    (m : X × Y) (hm : ∀ q, kineticForm Q R B s m q = rawKineticScore Q s a q) :
    affineKineticScore Q R s a w (m.1 + (1 / 9 : ℝ) • w,m.2) =
      rawKineticScore Q s a m - (s / 9) * ⟪a, a⟫_ℝ := by
  have h := hm (w,0)
  simp only [kineticForm, rawKineticScore, LinearMap.map_zero,
    zero_add, sub_zero, hQw, inner_sub_left] at h
  rw [real_inner_comm w m.1, real_inner_comm w (R m.2), real_inner_comm a (Q m.1)] at h
  simp only [affineKineticScore, rawKineticScore, map_add, map_smul, hQw, inner_add_right,
    real_inner_smul_right, hw]
  linear_combination h / 9

/-- A shift of the preceding layer alone cannot match the held source
when the preceding block is positive and sees the crossing direction. -/
theorem not_affineKineticScore_olderOnly (Q : X →ₗ[ℝ] U) (R : Y →ₗ[ℝ] X)
    (B : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (s : ℝ) (hs : 0 < s) (a : U)
    (w : X) (hQw : Q w = a) (hw : ⟪w, w⟫_ℝ = 8 * ⟪a, a⟫_ℝ)
    (hpos : ∀ y : Y, y ≠ 0 → 0 < B y y + s * ⟪R y,R y⟫_ℝ)
    (hv : ∃ y, ⟪w,R y⟫_ℝ ≠ 0) (m : Y) :
    ¬ ∀ q, kineticForm Q R B s (0,m) q = affineKineticScore Q R s a w q := by
  intro hm
  have hcross := hm (w,0)
  simp only [kineticForm, affineKineticScore, map_zero,
    zero_sub, sub_zero, inner_neg_left, inner_zero_left, inner_zero_right, hQw, hw] at hcross
  have hz : ⟪w,R m⟫_ℝ = 0 := by
    rw [real_inner_comm w (R m)] at hcross
    have he : s * ⟪w,R m⟫_ℝ = 0 := by linear_combination -hcross
    exact (mul_eq_zero.mp he).resolve_left hs.ne'
  have hm₀ : m = 0 := by
    by_contra hne
    have hh := hm (0,m)
    simp only [kineticForm, affineKineticScore, map_zero, zero_sub, inner_neg_left,
      inner_neg_right, neg_neg, inner_zero_right, hz] at hh
    linarith only [hh,hpos m hne]
  obtain ⟨y, hy⟩ := hv
  have hh := hm (0,y)
  simp only [hm₀, kineticForm, affineKineticScore, map_zero, LinearMap.zero_apply,
    zero_sub, neg_zero, inner_zero_left, inner_zero_right, mul_zero, add_zero] at hh
  apply hy
  have he : s * ⟪w,R y⟫_ℝ = 0 := by linear_combination 9 * hh
  exact (mul_eq_zero.mp he).resolve_left hs.ne'

end Kinetic

end Mettapedia.QuantumTheory.YangMills.WilsonCrossingContact
