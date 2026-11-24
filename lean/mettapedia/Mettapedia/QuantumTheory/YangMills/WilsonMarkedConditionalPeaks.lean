/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonFlatConditionalPeaks
import Mettapedia.QuantumTheory.YangMills.WilsonBoundaryScoreForcing
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLines

/-!
# Wilson collar peaks with an older curvature source

The soft history below the immediately older field already controls its
physical curvature. The current winding source and a source on the
immediately older plaquettes together spend at most one eighth of the
global nonlinear history action at the stated rates.
In the Gaussian law, the older source partition and the remaining collar
Schur determinant are both paid by the cardinalities of their own rows.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section

open Finset Matrix MeasureTheory
open scoped Classical Quaternion InnerProductSpace ComplexOrder

namespace Mettapedia.QuantumTheory.YangMills.WilsonMarkedConditionalPeaks

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted SU2WilsonAveragedFixedRoot
open SU2WilsonAveragedHaarHistory WilsonFlatKineticComparison WilsonFlatKineticElimination
open WilsonFlatGaussianSources WilsonFlatConditionalPeaks WilsonHistoryNormalizerBudget
open WilsonBoundaryScoreForcing (coarsestL coarsest_rebaseJets)
open WilsonKineticResponse (sourceRate energyUpper energyUpper_pos)
open WilsonKernelSourcedCore (incomingPlaquettes incomingPlaquettes_card)
open Mettapedia.ProbabilityTheory.GaussianConditionalPeaks
open Mettapedia.ProbabilityTheory.GaussianQuadraticSources (tiltedPrecision)
open Mettapedia.ProbabilityTheory.GaussianRealRows (gram rows)

abbrev OlderSourceIndex {n : ℕ} (I : Finset (Plaquette 4 (doubleIndex (doubleIndex n)))) :=
  ↥I × Fin 3

/-- Selected physical curl of the immediately older field, in three real
colors and divided by three for the soft kinetic lower rate. -/
def olderSourceRows (n j : ℕ) (V : Field n)
    (I : Finset (Plaquette 4 (doubleIndex (doubleIndex n)))) :
    (OlderIndex n j → ℝ) →ₗ[ℝ] (OlderSourceIndex I → ℝ) :=
  (1/3:ℝ) • ((sourceRows (doubleIndex n) (referenceLift V) I).comp
    ((coarsestL (doubleIndex n) j).toLinearMap.comp (olderCoordinates n j).toLinearMap))

lemma older_source_mass (n j : ℕ) (V : Field n)
    (I : Finset (Plaquette 4 (doubleIndex (doubleIndex n)))) (x : OlderIndex n j → ℝ) :
    (∑i,(olderSourceRows n j V I x i)^2) = (1/9:ℝ)*
      selectedEnergy (referenceLift (referenceLift V)) I
        (rootJet (doubleIndex n) (coarsestL (doubleIndex n) j (olderCoordinates n j x))) := by
  simp only [olderSourceRows,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,mul_pow,
    ←Finset.mul_sum,LinearMap.comp_apply,ContinuousLinearMap.coe_coe]
  rw [sourceRows_mass]
  norm_num

/-- The source is paid by the older suffix before either adjacent
mismatch is used. The current roots can have arbitrary joint variation. -/
theorem older_source_le_joint (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0)
    (D : Finset (RootIndex n)) (I : Finset (Plaquette 4 (doubleIndex (doubleIndex n))))
    (x : OlderIndex n j → ℝ) (y : CollarIndex D → ℝ) :
    (∑ i, (olderSourceRows n j V I x i)^2) ≤ ‖olderRows n j V x+variedRows n j V D y‖^2 := by
  let m := doubleIndex n
  let W := referenceLift V
  let a := coordinates n (collarExtension D y)
  let b := olderCoordinates n j x
  let B := referenceFamily m W
  let H := historyJets m j (rootVectorL n a,b)
  let R := rebaseJets m j H
  have hW : SU2WilsonAssembly.ScaleTwo.totalAction m W = 0 := referenceFamily_flat n V hV 1
  have hb : ∀ k,blockField (B (k+1))=B k := fun _ => blockField_referenceLift _
  have hc := uniform_covariant_history_coercivity (by norm_num : (0:ℝ)<4) (doubleIndex m)
    (shiftFamily B) (shiftFamily_flat B (referenceFamily_flat m W hW)) (shiftFamily_block B hb)
    j R (rebaseJets_pure m j H (historyJets_pure m j (rootVectorL n a,b)))
  change MaxwellAveragedSoft.softRate 4*fieldEnergy (referenceLift W)
    (jetCoarse (doubleIndex m) j R) ≤ jetCost (shiftFamily B) 4 j R at hc
  rw [show jetCoarse (doubleIndex m) j R = rootJet m (coarsestL m j b) from
    coarsest_rebaseJets m j (rootVectorL n a) b] at hc
  have hsf : MaxwellAveragedSoft.softRate 4 = 1/9 := by norm_num [MaxwellAveragedSoft.softRate]
  rw [hsf] at hc
  have hsum := selectedEnergy_le (referenceLift W) I (rootJet m (coarsestL m j b))
  have hcost := rebaseJets_cost B 4 j H
  have hN : 0 ≤ 4*countingMass (firstMismatch B j H) := by
    exact mul_nonneg (by norm_num) (countingMass_nonneg _)
  have hrow := rowL_norm_sq (by norm_num : (0:ℝ)≤4) m j W hW (rootVectorL n a,b)
  change ‖rowL m j 4 W (rootVectorL n a,b)‖^2 = jetCost B 4 (j+1) H at hrow
  rw [older_source_mass,joint_rows_mass]
  change (1/9:ℝ)*selectedEnergy (referenceLift W) I (rootJet m (coarsestL m j b)) ≤
    ‖noiseRows m j 4 W b+retainedRows m j 4 W (rootVectorL n a)‖^2+
      4*countingMass (rootBlockL n V a)
  rw [←rowL_split,hrow,hcost]
  have hQ : 0 ≤ 4*countingMass (rootBlockL n V a) :=
    mul_nonneg (by norm_num) (countingMass_nonneg _)
  have hp := mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ)≤1/9)
  linarith only [hp,hc,hN,hQ]

private lemma current_source_le_joint {t : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ sourceRate)
    (n j k : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0)
    (D : Finset (RootIndex n)) (T : Finset (Plaquette 4 (doubleIndex n)))
    (x : OlderIndex n j → ℝ) (y : CollarIndex D → ℝ) :
    t*(∑ i,(collarSource n k V D T y i)^2) ≤
      (9/16:ℝ)*‖olderRows n j V x+variedRows n j V D y‖^2 := by
  have h := scaledReferenceRows_domination (le_refl (4:ℝ)) (le_refl (4:ℝ))
    n j k V hV T (collarExtension D y)
  rw [scaledReferenceRows_mass,←collarSource_mass n k V D T y] at h
  have hsrc := mul_le_mul_of_nonneg_left h (sourceParameter_nonneg ht₀)
  have he : sourceParameter t*((∑ i,(collarSource n k V D T y i)^2)/(9*energyUpper)) =
      t*(∑ i,(collarSource n k V D T y i)^2) := by
    unfold sourceParameter
    field_simp [ne_of_gt energyUpper_pos]
  rw [he] at hsrc
  exact hsrc.trans ((mul_le_mul_of_nonneg_right (sourceParameter_le ht) (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (schurRows_le_joint n j V D x y) (by norm_num)))

/-- With the current complete source and the actual incoming curvature
mark, the old determinant uses its selected plaquette count and the
conditional determinant uses its varied root count. -/
theorem log_average_marked_peak_le {β t ε : ℝ}
    (hβ : 0 < β) (ht₀ : 0 ≤ t) (ht : t ≤ sourceRate) (hε₀ : 0 ≤ ε) (hε : ε ≤ 1/576)
    (n j k : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0)
    (D : Finset (RootIndex n)) (T : Finset (Plaquette 4 (doubleIndex n))) :
    let N := olderRows n j V
    let J := variedRows n j V D
    let R := olderSourceRows n j V (incomingPlaquettes n D)
    let A := gram N
    let A' := tiltedPrecision A (rows R) (36*ε)
    let B := mixedGram N J
    let H := tiltedPrecision (gram J) (rows (collarSource n k V D T)) t
    let I := ∫ x, Real.exp (β*logPeakGain A B H x+(β*(36*ε)/2)*(∑ i,(R x i)^2))
      ∂(Mettapedia.ProbabilityTheory.GaussianRealRows.law N β)
    0 < I ∧
    2*Real.log I = Real.log A.det.re - Real.log A'.det.re +
      (Real.log H.det.re - Real.log (H-B.conjTranspose*A'⁻¹*B).det.re) ∧
    Real.log I ≤ (3*D.card:ℝ)/2*Real.log (5/((3/2)*SU2WilsonAveragedStiffness.uniformConditionalRate 4)) +
      384*D.card*Real.log (16/15) := by
  intro N J R A A' B H I
  let γ := SU2WilsonAveragedStiffness.uniformConditionalRate 4
  have hg : 0 < (3/2:ℝ)*γ := mul_pos (by norm_num)
    (SU2WilsonAveragedStiffness.uniformConditionalRate_pos (by norm_num))
  have hr₀ : 0 ≤ 36*ε := by positivity
  have hr : 36*ε ≤ 1/16 := by linarith
  have hR (x : OlderIndex n j → ℝ) : (∑ i,(R x i)^2) ≤ ‖N x‖^2 := by
    simpa only [N,J,map_zero,add_zero] using older_source_le_joint n j V hV D (incomingPlaquettes n D) x 0
  have hlo (x : OlderIndex n j → ℝ) (y : CollarIndex D → ℝ) :
      (3/2:ℝ)*γ*(∑ i,(y i)^2) ≤ ‖N x+J y‖^2-t*(∑ i,(collarSource n k V D T y i)^2)-
        (36*ε)*(∑ i,(R x i)^2) := by
    have hg' := rawRows_gap (le_refl (4:ℝ)) (le_refl (4:ℝ)) n j V hV (collarExtension D y)
    rw [collarExtension_mass] at hg'
    have hj : 4*γ*(∑ i,(y i)^2) ≤ ‖N x+J y‖^2 := hg'.trans (schurRows_le_joint n j V D x y)
    have hc := current_source_le_joint ht₀ ht n j k V hV D T x y
    have hro : (∑ i,(R x i)^2) ≤ ‖N x+J y‖^2 :=
      older_source_le_joint n j V hV D (incomingPlaquettes n D) x y
    have hrr := (mul_le_mul_of_nonneg_left hro hr₀).trans (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
    change _ ≤ ‖N x+J y‖^2 at hj
    change _ ≤ (9/16:ℝ)*‖N x+J y‖^2 at hc
    linarith only [hj,hc,hrr]
  have hres := log_average_marked_row_peak_le N J (collarSource n k V D T) R
    hg (by norm_num : (0:ℝ)<5) hβ ht₀ hr₀ (hr.trans_lt (by norm_num)) (older_gram_posDef n j V hV)
    hR hlo (variedRows_upper n j V D)
  change 0 < I ∧ 2*Real.log I = _ ∧ _ at hres
  refine ⟨hres.1,hres.2.1,hres.2.2.trans ?_⟩
  have hd : (Fintype.card (CollarIndex D):ℝ) = 3*D.card := by
    simp only [CollarIndex,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hp : (Fintype.card (OlderSourceIndex (incomingPlaquettes n D)):ℝ) ≤ 768*D.card := by
    simp only [OlderSourceIndex,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    have h := (show ((incomingPlaquettes n D).card:ℝ) ≤ 256*D.card by
      exact_mod_cast incomingPlaquettes_card n D)
    linarith only [h]
  have hl : -Real.log (1-36*ε) ≤ Real.log (16/15) := by
    rw [show Real.log (16/15) = -Real.log (15/16) by rw [←Real.log_inv]; norm_num]
    exact neg_le_neg (Real.log_le_log (by norm_num) (by linarith only [hr]))
  have hl₀ : 0 ≤ Real.log (16/15) := Real.log_nonneg (by norm_num)
  have hu := (mul_le_mul_of_nonneg_left hl (show 0≤(Fintype.card (OlderSourceIndex (incomingPlaquettes n D)):ℝ)/2 by positivity)).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp (by norm_num : (0:ℝ)≤2)) hl₀)
  rw [hd]
  dsimp only [γ] at *
  linarith only [hu]

section Nonlinear

open SU2WilsonAveragedLaplace (History historyAction historyCost historyCost_bounds)
open SU2WilsonAveragedClassical (softPenalty softPenalty_nonneg)
open SU2WilsonAveragedEntropy (curvatureAmplification curvatureAmplification_pos)
open SU2WilsonAveragedRelativeEntropy (coarsestField)
open SU2WilsonAveragedRootedHistory (NoiseConfig noisePotential)
open SU2WilsonAveragedLines (olderField)
open SU2WilsonAveragedStability (historyAction_extensive_lower localHistoryCoercivity)
open SU2WilsonAssembly.ScaleTwo (totalAction totalAction_apply totalAction_nonneg)
open WilsonKineticWinding (integerEnergy integerEnergy_mono integerEnergy_nonneg integerEnergy_upper)
open WilsonKineticResponse (sourceRate_mul_upper)
open WilsonKernelSourcedCore (incomingCurvature)

private lemma rebase_coarsest (n : ℕ) : ∀ j (h : History n (j+1)),
    (rebaseHistory n j h).1 = coarsestField n (j+1) h
  | 0, _ => rfl
  | j+1, h => rebase_coarsest n j h.2

private lemma older_rebase (n : ℕ) : ∀ j (h : History n (j+1)),
    olderField n j h = coarsestField (doubleIndex n) j (rebaseHistory n j h).2
  | 0, _ => rfl
  | j+1, h => older_rebase n j h.2

private lemma coarsest_curvature_le_action (n j : ℕ) (V : Field n) (h : History n j) :
    curvatureRate 4*totalAction (doubleIndex n) (coarsestField n j h) ≤ historyAction n j 4 (V,h) := by
  cases j with
  | zero =>
    have hr := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) (localHistoryCoercivity 4))
      (totalAction_nonneg _ h)
    change _ ≤ totalAction (doubleIndex n) h+4*softPenalty V h
    exact (by simpa only [curvatureRate,coarsestField,one_mul] using hr :
      curvatureRate 4*totalAction (doubleIndex n) (coarsestField n 0 h) ≤ totalAction (doubleIndex n) h).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ)≤4) (softPenalty_nonneg _ _)))
  | succ j =>
    rw [rebaseHistory_action,←rebase_coarsest]
    have hr := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (localHistoryCoercivity 4))
      (totalAction_nonneg _ (rebaseHistory n j h).1)
    exact (hr.trans (historyAction_extensive_lower (by norm_num) _ j (rebaseHistory n j h))).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ)≤4) (softPenalty_nonneg _ _)))

/-- A shared positive older-source rate for the exact nonlinear action
and for its flat Gaussian comparison. -/
def olderCurvatureSourceRate : ℝ := min (1/576) (curvatureRate 4/64)

theorem olderCurvatureSourceRate_pos : 0 < olderCurvatureSourceRate :=
  lt_min (by norm_num) (div_pos (curvatureRate_pos (by norm_num)) (by norm_num))

/-- Both selected source insertions leave seven eighths of the complete
nonlinear action under the exact normalized soft kernels. This is a
pointwise history comparison relative to the aligned kernel baseline. -/
theorem historyCost_marked_lower {β β' t ε : ℝ} (hβ' : 0 ≤ β') (hβ : β' ≤ β)
    (ht₀ : 0 ≤ t) (ht : t ≤ sourceRate) (hε₀ : 0 ≤ ε) (hε : ε ≤ olderCurvatureSourceRate)
    (n j k : ℕ) (V : Field n) (h : History n (j+1))
    (D : Finset (RootIndex n)) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (7/8:ℝ)*β*historyAction n (j+1) 4 (V,h) ≤
      historyCost n (j+1) β 4 (V,h)-t*β'*integerEnergy k T (coarsestField n (j+1) h)-
        ε*(4*β)*incomingCurvature n D (olderField n j h) := by
  let p := rebaseHistory n j h
  let U := p.1
  let X := olderField n j h
  let H := historyAction n (j+1) 4 (V,h)
  have hb := hβ'.trans hβ
  have hU : localHistoryCoercivity 4*totalAction (doubleIndex n) U ≤ H :=
    (historyAction_extensive_lower (by norm_num) _ j p).trans (by
      dsimp only [H,U,p]
      rw [rebaseHistory_action]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ)≤4) (softPenalty_nonneg _ _)))
  have hE : integerEnergy k T U ≤ energyUpper*totalAction (doubleIndex n) U :=
    (integerEnergy_mono k (subset_univ T) U).trans ((integerEnergy_upper k U).trans
      (mul_le_mul_of_nonneg_right WilsonKineticWindingSources.integerEnergyUpper_le (totalAction_nonneg _ U)))
  have hcur : t*β'*integerEnergy k T U ≤ β*H/16 := by
    have hs := mul_le_mul_of_nonneg_left hE ht₀
    have hr := (mul_le_mul_of_nonneg_right ht energyUpper_pos.le).trans sourceRate_mul_upper
    have hcoupling := mul_le_mul_of_nonneg_right hβ
      (mul_nonneg ht₀ (integerEnergy_nonneg k T U))
    have hsource := mul_le_mul_of_nonneg_right hr (totalAction_nonneg _ U)
    have hbudget : t*integerEnergy k T U ≤ H/16 := by linarith only [hs,hsource,hU]
    have hbudget' := mul_le_mul_of_nonneg_left hbudget hb
    linarith only [hcoupling,hbudget']
  have hX : curvatureRate 4*totalAction (doubleIndex (doubleIndex n)) X ≤ H := by
    dsimp only [X,H]
    rw [older_rebase,rebaseHistory_action]
    exact (coarsest_curvature_le_action _ j p.1 p.2).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ)≤4) (softPenalty_nonneg _ _)))
  have hI : incomingCurvature n D X ≤ totalAction (doubleIndex (doubleIndex n)) X := by
    rw [totalAction_apply,incomingCurvature]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
      (SU2WilsonBlockIntegration.potential_bounds _).1)
  have hold : ε*(4*β)*incomingCurvature n D X ≤ β*H/16 := by
    have hp := mul_le_mul_of_nonneg_left hI (show 0 ≤ 4*ε by positivity)
    have hr : 4*ε ≤ curvatureRate 4/16 := by
      have h := hε.trans (min_le_right (1/576:ℝ) (curvatureRate 4/64))
      linarith only [h]
    have hs := mul_le_mul_of_nonneg_right hr (totalAction_nonneg _ X)
    have hbudget : 4*ε*incomingCurvature n D X ≤ H/16 := by linarith only [hp,hs,hX]
    have hbudget' := mul_le_mul_of_nonneg_right hbudget hb
    linarith only [hbudget']
  have hcost := (historyCost_bounds n hb (by norm_num : (0:ℝ)≤4) (j+1) V h).1
  rw [←rebase_coarsest]
  change (7/8:ℝ)*β*H ≤ historyCost n (j+1) β 4 (V,h)-t*β'*integerEnergy k T U-
    ε*(4*β)*incomingCurvature n D X
  change β*H ≤ _ at hcost
  linarith only [hcur,hold,hcost]

/-- A global Haar integrability envelope after both insertions. The
independent-root comparison rate retains its explicit depth dependence. -/
theorem fixedMarkedWeight_potential_bound {β β' t ε : ℝ} (hβ' : 0 ≤ β') (hβ : β' ≤ β)
    (ht₀ : 0 ≤ t) (ht : t ≤ sourceRate) (hε₀ : 0 ≤ ε) (hε : ε ≤ olderCurvatureSourceRate)
    (n j k : ℕ) (V : Field n) (D : Finset (RootIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (w : NoiseConfig n (j+1)) :
    let h := fixedRootMap n (j+1) V w
    Real.exp (-historyCost n (j+1) β 4 (V,h)+t*β'*integerEnergy k T (coarsestField n (j+1) h)+
      ε*(4*β)*incomingCurvature n D (olderField n j h)) ≤
      Real.exp (-(7/8:ℝ)*β*fixedNoiseRate 4 (j+1)*SU2HaarLaplace.coordinatePotential w) := by
  intro h
  have hα : (0:ℝ)<4 := by norm_num
  have hr : 0 < fixedNoiseFactor 4 (j+1)*(curvatureAmplification 4 (j+1)+1) :=
    mul_pos (fixedNoiseFactor_pos hα _) (by positivity [curvatureAmplification_pos hα (j+1)])
  have hd : fixedNoiseRate 4 (j+1)*SU2HaarLaplace.coordinatePotential w ≤ historyAction n (j+1) 4 (V,h) := by
    unfold fixedNoiseRate SU2HaarLaplace.coordinatePotential
    rw [mul_comm,←div_eq_mul_inv]
    exact (div_le_iff₀ hr).mpr (by
      simpa only [noisePotential,mul_comm] using fixed_noise_le_historyAction hα n (j+1) V w)
  have hc := mul_le_mul_of_nonneg_left hd (show 0 ≤ (7/8:ℝ)*β by positivity [hβ'.trans hβ])
  have hW := historyCost_marked_lower hβ' hβ ht₀ ht hε₀ hε n j k V h D T
  apply Real.exp_le_exp.mpr
  linarith only [hc,hW]

end Nonlinear

end Mettapedia.QuantumTheory.YangMills.WilsonMarkedConditionalPeaks
