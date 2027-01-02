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
The full Haar peak ratio reduces to integrated collar partitions at the
same winding source, with logarithmic curvature coefficients on the
two physical neighborhoods. Its exact action-minimum shift is shared
by the joint density before the current collar is integrated.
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
open Mettapedia.ProbabilityTheory.GaussianQuadraticMoments (realEmbed)
open Mettapedia.ProbabilityTheory.GaussianQuadraticSources
  (tiltedPrecision minimumShift sourceVector)
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination (quadratic)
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

/-- The finite-rank Gaussian bound with its affine older mean retained.
The debit comes from the older precision after optimizing the collar. -/
theorem log_average_shifted_marked_peak_le {β t ε : ℝ}
    (hβ : 0 < β) (ht₀ : 0 ≤ t) (ht : t ≤ sourceRate) (hε₀ : 0 ≤ ε) (hε : ε ≤ 1/576)
    (n j k : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0)
    (D : Finset (RootIndex n)) (T : Finset (Plaquette 4 (doubleIndex n))) (m : OlderIndex n j → ℝ) :
    let N := olderRows n j V
    let J := variedRows n j V D
    let R := olderSourceRows n j V (incomingPlaquettes n D)
    let A := gram N
    let A' := tiltedPrecision A (rows R) (36*ε)
    let B := mixedGram N J
    let H := tiltedPrecision (gram J) (rows (collarSource n k V D T)) t
    let P := A-B*H⁻¹*B.conjTranspose
    let I := ∫ x, Real.exp (β*logPeakGain A B H x+(β*(36*ε)/2)*(∑ i,(R (x+m) i)^2))
      ∂(Mettapedia.ProbabilityTheory.GaussianRealRows.law N β)
    let debit := β*minimumShift P (rows R) (36*ε) (realEmbed m)
    0 < I ∧
    (β*(36*ε)/2)*(∑ i,(R m i)^2) ≤ debit ∧
    2*(Real.log I-debit) = Real.log A.det.re - Real.log A'.det.re +
      (Real.log H.det.re - Real.log (H-B.conjTranspose*A'⁻¹*B).det.re) ∧
    Real.log I-debit ≤ (3*D.card:ℝ)/2*Real.log (5/((3/2)*SU2WilsonAveragedStiffness.uniformConditionalRate 4)) +
      384*D.card*Real.log (16/15) := by
  intro N J R A A' B H P I debit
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
  have hres := log_average_shifted_marked_row_peak_le N J (collarSource n k V D T) R
    hg (by norm_num : (0:ℝ)<5) hβ ht₀ hr₀ (hr.trans_lt (by norm_num)) (older_gram_posDef n j V hV)
    hR hlo (variedRows_upper n j V D) m
  change 0 < I ∧ _ ∧ 2*(Real.log I-debit) = _ ∧ _ at hres
  refine ⟨hres.1,hres.2.1,hres.2.2.1,hres.2.2.2.trans ?_⟩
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

/-- The older mean vanishes at the aligned flat trial. -/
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
  have h := log_average_shifted_marked_peak_le hβ ht₀ ht hε₀ hε n j k V hV D T 0
  dsimp only at h ⊢
  have he₀ : realEmbed (0 : OlderIndex n j → ℝ) = 0 := by funext i; simp [realEmbed]
  simp [he₀,minimumShift,sourceVector,quadratic] at h
  exact h

open SU2WilsonAveragedRegional (rootLink)
open SU2WilsonAveragedFiniteEnergy (meanCurvatureNeighborhood)
open SU2WilsonAveragedFourier (cellPoint_eq_embed)
open WilsonMaxwellBlock (embed embed_corner_lowerSite embed_corner_parity)

/-- One physical older plaquette in the actual incoming mask of the
direction-one anchored root at the origin. -/
theorem transverse_plaquette_mem_incoming (n : ℕ) :
    let i : RootIndex n := .inl (0,1)
    let p : Plaquette 4 (doubleIndex (doubleIndex n)) :=
      (doubleSite (step (n:=doubleIndex n) 1),⟨(0,1),by decide⟩)
    p ∈ incomingPlaquettes n {i} := by
  intro i p
  let y : Site 4 (doubleIndex n) := step 1
  let b : MaxwellAveragedBlock.Cell 4 := ![1,1,0,0]
  show p ∈ (Finset.image (rootLink n) {i}).biUnion meanCurvatureNeighborhood
  refine mem_biUnion.mpr ⟨rootLink n i, mem_image_of_mem _ (mem_singleton_self _), ?_⟩
  have hz : doubleSite (0 : Site 4 n) = 0 := by
    funext k
    exact map_zero (doubleCoordinate n)
  have hi : rootLink n i = (y,1) := by
    simp [i, y, rootLink, hz]
  rw [hi]
  apply mem_biUnion.mpr
  refine ⟨b,mem_univ _,mem_union_left _ ?_⟩
  rw [cellPoint_eq_embed]
  change p ∈ linkNeighborhood (embed y (WilsonMaxwellBlock.Cell.corner b),1)
  rw [linkNeighborhood,embed_corner_lowerSite,embed_corner_parity]
  refine mem_biUnion.mpr ⟨(0,0),mem_univ _,?_⟩
  change p ∈ (faceSlot y b 1 0 0).toFinset
  have hbase : embed y (WilsonMaxwellBlock.Cell.shiftedPrefix b 0 1 0) =
      doubleSite y := by
    funext k
    fin_cases k <;> simp [embed,doubleSite,WilsonMaxwellBlock.Cell.shiftedPrefix,
      WilsonMaxwellBlock.Cell.pathPrefix]
  have hp : faceSlot y b 1 0 0 = some p := by
    unfold faceSlot
    rw [ite_eq_right (show b 0 ≠ 0 by decide),dite_eq_right (by decide : ¬ (1:Fin 4)<0),
      dite_eq_left (show (0:Fin 4)<1 ∧ b 1=1 by decide),hbase]
  simp [hp]

section HaarPeak

open SU2WilsonBlockPilot (SU2)
open WilsonKernelSourcedCore (OldField jointSource jointSource_pos incomingCurvature continuous_incomingCurvature)
open WilsonKernelSourceComparison (coreFiber corePeak corePeak_pos)
open WilsonRegionalMinimum (wilsonPrefix wilsonPrefix_pos)
open WilsonBlockElimination (normalizedLaw isProbabilityMeasure_normalizedLaw integral_normalizedLaw
  partition_pos)
open WilsonCoherentConcentration (tiltWeight tiltWeight_pos tiltLogMoment hasDerivAt_tiltLogMoment)
open WilsonBoundaryResponse (logPartition)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

/-- The actual older prior weighted by the attained current profile peak. -/
def peakWeight (n h k : ℕ) (β β' t : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n)) (ξ : RootConfig n) :
    C(OldField n,ℝ) :=
  wilsonPrefix n h β *
    (corePeak n D (jointSource n k (4*β) β' t V T)).comp ⟨fun X => (X,ξ),by fun_prop⟩

lemma peakWeight_pos (n h k : ℕ) (β β' t : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n)) (ξ : RootConfig n)
    (X : OldField n) : 0 < peakWeight n h k β β' t V T D ξ X :=
  mul_pos (wilsonPrefix_pos n h β X)
    (corePeak_pos n D _ (jointSource_pos n k (4*β) β' t V T) X ξ)

/-- The older tilt is differentiated under the law weighted by the attained
peak. The peak function is independent of the older tilt parameter. -/
theorem hasDerivAt_incoming_peak_logPartition (n h k : ℕ) (β β' t ε : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n)) (ξ : RootConfig n) :
    let W := peakWeight n h k β β' t V T D ξ
    let Q : C(OldField n,ℝ) := ⟨fun X => (4*β)*incomingCurvature n D X,by fun_prop⟩
    HasDerivAt (fun a : ℝ => Real.log (∫ X,W X*Real.exp (a*(4*β)*incomingCurvature n D X)))
      ((4*β)*(∫ X,incomingCurvature n D X ∂normalizedLaw volume (tiltWeight W Q ε))) ε := by
  intro W Q
  have hW := peakWeight_pos n h k β β' t V T D ξ
  have hQ := tiltWeight_pos W Q hW ε
  have hderiv := (hasDerivAt_tiltLogMoment volume W Q hW ε).add_const (logPartition volume W)
  rw [←integral_normalizedLaw volume (tiltWeight W Q ε) hQ Q] at hderiv
  change HasDerivAt _ (∫ X,(4*β)*incomingCurvature n D X ∂
    normalizedLaw volume (tiltWeight W Q ε)) ε at hderiv
  rw [integral_const_mul] at hderiv
  simpa only [tiltLogMoment,sub_add_cancel,logPartition,tiltWeight,
    ContinuousMap.coe_mk,Q,mul_assoc] using hderiv

/-- Jensen's inequality under the exact unmarked peak law forces the
older mean curvature into the log ratio for every current marginal trial.
The older history, both kernels and the current winding source are shared. -/
theorem older_curvature_mean_le_log_peak_ratio (n h k : ℕ) (β β' t ε : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n)) (ξ : RootConfig n)
    (u : D → SU2) :
    let W := peakWeight n h k β β' t V T D ξ
    let F := coreFiber n D (jointSource n k (4*β) β' t V T)
    ε*(4*β)*(∫ X, incomingCurvature n D X ∂normalizedLaw volume W) ≤
      Real.log ((∫ X, W X*Real.exp (ε*(4*β)*incomingCurvature n D X))/
        (∫ X, wilsonPrefix n h β X*F (X,ξ) u)) := by
  intro W F
  let L := ε*(4*β)
  let φ : C(OldField n,ℝ) := ⟨incomingCurvature n D,continuous_incomingCurvature n D⟩
  let mark : C(OldField n,ℝ) := ⟨fun X => Real.exp (L*φ X),by fun_prop⟩
  let prior := wilsonPrefix n h β
  let base : C(OldField n,ℝ) := ⟨fun X => prior X*F (X,ξ) u, by fun_prop⟩
  let μ := normalizedLaw volume W
  have hW := peakWeight_pos n h k β β' t V T D ξ
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedLaw volume W hW
  have hb (X : OldField n) : 0 < base X := by
    change 0 < prior X*jointSource n k (4*β) β' t V T (X,Function.updateFinset ξ D u)
    exact mul_pos (wilsonPrefix_pos n h β X) (jointSource_pos n k (4*β) β' t V T _)
  have hmass : (∫ X, base X) ≤ ∫ X, W X := by
    apply integral_mono (integrable_continuous_fun _ base.continuous)
      (integrable_continuous_fun _ W.continuous)
    intro X
    have hsup := ContinuousMap.norm_coe_le_norm (F (X,ξ)) u
    rw [Real.norm_eq_abs] at hsup
    have hm : F (X,ξ) u ≤ corePeak n D (jointSource n k (4*β) β' t V T) (X,ξ) :=
      (le_abs_self _).trans hsup
    exact mul_le_mul_of_nonneg_left hm (wilsonPrefix_pos n h β X).le
  have hL : Continuous (fun X => L*φ X) := continuous_const.mul φ.continuous
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall (fun _ => Set.mem_univ _))
    (integrable_continuous_fun μ hL) (integrable_continuous_fun μ hL.rexp)
  change Real.exp (∫ X,L*φ X ∂μ) ≤ ∫ X,mark X ∂μ at hj
  rw [integral_const_mul,integral_normalizedLaw volume W hW mark] at hj
  change Real.exp (L*(∫ X,φ X ∂μ)) ≤ (∫ X,W X*mark X)/(∫ X,W X) at hj
  have hpos : 0 < ∫ X,W X*mark X :=
    partition_pos volume (W*mark) (fun X => mul_pos (hW X) (Real.exp_pos _))
  have hle := hj.trans (div_le_div_of_nonneg_left hpos.le (partition_pos volume base hb) hmass)
  have hlog := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp] at hlog
  exact hlog

open WilsonKernelSourcedCore
  (widthDefectCharge outgoingCurvature core_trial_le_log_curvature_partition
    core_log_curvature_partition_le_peak)
open WilsonBlockElimination (marginal marginal_pos)

/-- The integrated collar law shares both kernels and the full Wilson
prefix with the attained peak. The two insertions use the actual
incoming and outgoing physical plaquette neighborhoods. -/
def markedCollarWeight (n h k : ℕ) (β β' t b c : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n)) (ξ : RootConfig n) :
    C(OldField n × (D→SU2),ℝ) := by
  let F := coreFiber n D (jointSource n k (4*β) β' t V T)
  let U (u : D→SU2) := rootedSection n V (Function.updateFinset ξ D u)
  have hF : Continuous (fun p : OldField n × (D→SU2) => F (p.1,ξ) p.2) :=
    continuous_eval.comp ((F.continuous.comp (continuous_fst.prodMk continuous_const)).prodMk continuous_snd)
  have hU : Continuous U :=
    (continuous_rootedSection n V).comp (WilsonPinnedIntegral.continuous_updateFinset ξ D)
  refine ⟨fun p=>wilsonPrefix n h β p.1*F (p.1,ξ) p.2*
    Real.exp (b*incomingCurvature n D p.1+c*outgoingCurvature n D (U p.2)),?_⟩
  have hA : Continuous (fun p : OldField n × (D→SU2)=>wilsonPrefix n h β p.1) :=
    (wilsonPrefix n h β).continuous.comp continuous_fst
  fun_prop

lemma markedCollarWeight_pos (n h k : ℕ) (β β' t b c : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n)) (ξ : RootConfig n)
    (p : OldField n × (D→SU2)) :
    0<markedCollarWeight n h k β β' t b c V T D ξ p :=
  mul_pos (mul_pos (wilsonPrefix_pos n h β p.1)
    (jointSource_pos n k (4*β) β' t V T _)) (Real.exp_pos _)

def markedCollarPartition (n h k : ℕ) (β β' t b c : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n)) (ξ : RootConfig n) : ℝ :=
  ∫ X,marginal volume (markedCollarWeight n h k β β' t b c V T D ξ) X

lemma markedCollarPartition_pos (n h k : ℕ) (β β' t b c : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n)) (ξ : RootConfig n) :
    0<markedCollarPartition n h k β β' t b c V T D ξ :=
  partition_pos volume _ (marginal_pos volume _ (markedCollarWeight_pos n h k β β' t b c V T D ξ))

private lemma markedCollarMarginal_apply (n h k : ℕ) (β β' t b c : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n)) (ξ : RootConfig n)
    (X : OldField n) :
    let F := coreFiber n D (jointSource n k (4*β) β' t V T) (X,ξ)
    let U (u : D→SU2) := rootedSection n V (Function.updateFinset ξ D u)
    marginal volume (markedCollarWeight n h k β β' t b c V T D ξ) X=
      (wilsonPrefix n h β X*Real.exp (b*incomingCurvature n D X))*
        ∫ u : D→SU2,F u*Real.exp (c*outgoingCurvature n D (U u)) := by
  intro F U
  change (∫u : D→SU2,wilsonPrefix n h β X*F u*
    Real.exp (b*incomingCurvature n D X+c*outgoingCurvature n D (U u)))=_
  rw [←integral_const_mul]
  congr with u
  rw [Real.exp_add]
  ring

/-- Eliminate the pointwise collar maximum from the finite-temperature
comparison. Only logarithmic curvature coefficients are added to the
adjacent plaquettes. The winding source is unchanged in both integrals. -/
theorem marked_peak_ratio_le_collar_partitions (n h k : ℕ) {β β' t : ℝ}
    (hβ : (2:ℝ)^26≤β) (hβ' : 0≤β') (hscale : β'≤β) (ht : 0≤t) (htmax : t≤sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (ξ : RootConfig n) (b : ℝ) :
    let W := peakWeight n h k β β' t V T D ξ
    let B := widthDefectCharge (4*β)
    let Z (q r : ℝ) := markedCollarPartition n h k β β' t q r V T D ξ
    (∫ X,W X*Real.exp (b*incomingCurvature n D X))/(∫ X,W X)≤
      ((2:ℝ)^(808*D.card)*Real.exp (D.card:ℝ))*(Z b B/Z (-B) 0) := by
  intro W B Z
  let s := 4*β
  let F := jointSource n k s β' t V T
  let L := SU2WilsonBlockIntegration.Thermal.laplace (s/48)^D.card
  let C := (2:ℝ)^(808*D.card)*Real.exp (D.card:ℝ)
  have hs : (2:ℝ)^28≤s := by dsimp only [s]; norm_num at hβ ⊢; linarith only [hβ]
  have hs₁ : (1:ℝ)≤s := (by norm_num : (1:ℝ)≤2^28).trans hs
  have hwidth : 4*β'≤s := by dsimp only [s]; linarith only [hscale]
  let G : C(OldField n,ℝ) :=
    ⟨fun X=>W X*Real.exp (b*incomingCurvature n D X),by fun_prop⟩
  let Y (q r : ℝ) := marginal volume (markedCollarWeight n h k β β' t q r V T D ξ)
  have hG (X : OldField n) : G X*L≤C*Y b B X := by
    obtain ⟨w,_,hpeak⟩ := WilsonSourceCoreEntropy.exists_peak D (F.curry X)
      (fun _=>jointSource_pos n k s β' t V T _) ξ
    change corePeak n D F (X,ξ)=coreFiber n D F (X,ξ) w at hpeak
    have hb := core_trial_le_log_curvature_partition n k hs hβ' hwidth ht htmax V T D (X,ξ) w
    rw [markedCollarMarginal_apply]
    calc
      _=(wilsonPrefix n h β X*Real.exp (b*incomingCurvature n D X))*
          (coreFiber n D F (X,ξ) w*L) := by
        change (wilsonPrefix n h β X*corePeak n D F (X,ξ)*Real.exp (b*incomingCurvature n D X))*L=_
        rw [hpeak]
        ring
      _≤_ := (mul_le_mul_of_nonneg_left hb (mul_pos (wilsonPrefix_pos n h β X)
        (Real.exp_pos _)).le).trans_eq (by dsimp only [C]; ring)
  have hW (X : OldField n) : Y (-B) 0 X≤W X*L := by
    have hb := core_log_curvature_partition_le_peak n k hs₁ hβ' hwidth ht htmax V T D (X,ξ)
    change (∫u : D→SU2,coreFiber n D F (X,ξ) u*Real.exp (-(B*incomingCurvature n D X)))≤
      corePeak n D F (X,ξ)*L at hb
    rw [integral_mul_const] at hb
    rw [markedCollarMarginal_apply]
    simp only [zero_mul,Real.exp_zero,mul_one,neg_mul]
    change _≤(wilsonPrefix n h β X*corePeak n D F (X,ξ))*L
    calc
      _=wilsonPrefix n h β X*((∫u : D→SU2,coreFiber n D F (X,ξ) u)*
          Real.exp (-(B*incomingCurvature n D X))) := by ring
      _≤_ := (mul_le_mul_of_nonneg_left hb (wilsonPrefix_pos n h β X).le).trans_eq (by ring)
  have hu := integral_mono (integrable_continuous_fun volume (G.continuous.mul continuous_const))
    (integrable_continuous_fun volume (continuous_const.mul (Y b B).continuous)) hG
  have hl := integral_mono (integrable_continuous_fun volume (Y (-B) 0).continuous)
    (integrable_continuous_fun volume (W.continuous.mul continuous_const)) hW
  change (∫ X,G X*L)≤∫ X,C*Y b B X at hu
  change (∫ X,Y (-B) 0 X)≤∫ X,W X*L at hl
  rw [integral_mul_const,integral_const_mul] at hu
  rw [integral_mul_const] at hl
  change (∫ X,G X)*L≤C*Z b B at hu
  change Z (-B) 0≤(∫ X,W X)*L at hl
  have hG₀ : 0≤∫ X,G X := integral_nonneg (fun X=>mul_nonneg
    (peakWeight_pos n h k β β' t V T D ξ X).le (Real.exp_pos _).le)
  have hW₀ : 0<∫ X,W X := partition_pos volume W (peakWeight_pos n h k β β' t V T D ξ)
  have hZ₀ : 0<Z (-B) 0 := markedCollarPartition_pos n h k β β' t (-B) 0 V T D ξ
  rw [←mul_div_assoc]
  apply (le_div_iff₀ hZ₀).mpr
  calc
    _≤((∫ X,G X)/(∫ X,W X))*((∫ X,W X)*L) :=
      mul_le_mul_of_nonneg_left hl (div_nonneg hG₀ hW₀.le)
    _=(∫ X,G X)*L := by rw [←mul_assoc,div_mul_cancel₀ _ hW₀.ne']
    _≤_ := hu

/-- The minimized older peak action and the joint action have the same
minimum before integrating the current collar. -/
theorem markedCollarWeight_norm_eq (n h k : ℕ) (β β' t b : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n)) (ξ : RootConfig n) :
    let W := peakWeight n h k β β' t V T D ξ
    let Q : C(OldField n,ℝ) := ⟨fun X=>W X*Real.exp (b*incomingCurvature n D X),by fun_prop⟩
    ‖markedCollarWeight n h k β β' t b 0 V T D ξ‖=‖Q‖ := by
  intro W Q
  let F := jointSource n k (4*β) β' t V T
  let H := markedCollarWeight n h k β β' t b 0 V T D ξ
  have hH (X : OldField n) (u : D→SU2) :
      H (X,u)=wilsonPrefix n h β X*coreFiber n D F (X,ξ) u*
        Real.exp (b*incomingCurvature n D X) := by
    change _*Real.exp (_+0*outgoingCurvature n D _)=_
    rw [zero_mul,add_zero]
  have hQ (X : OldField n) :
      Q X=wilsonPrefix n h β X*corePeak n D F (X,ξ)*Real.exp (b*incomingCurvature n D X) := rfl
  have hHpos := markedCollarWeight_pos n h k β β' t b 0 V T D ξ
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg Q)).mpr
    rintro ⟨X,u⟩
    rw [Real.norm_eq_abs,abs_of_pos (hHpos _),hH]
    have hc := ContinuousMap.norm_coe_le_norm (coreFiber n D F (X,ξ)) u
    rw [Real.norm_eq_abs,abs_of_pos (show 0<coreFiber n D F (X,ξ) u from
      jointSource_pos n k (4*β) β' t V T _)] at hc
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (wilsonPrefix_pos n h β X).le)
      (Real.exp_pos (b*incomingCurvature n D X)).le
    exact (hh.trans_eq (hQ X).symm).trans (le_abs_self _ |>.trans (by
      simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm Q X))
  · apply (ContinuousMap.norm_le _ (norm_nonneg H)).mpr
    intro X
    obtain ⟨w,_,hpeak⟩ := WilsonSourceCoreEntropy.exists_peak D (F.curry X)
      (fun _=>jointSource_pos n k (4*β) β' t V T _) ξ
    change corePeak n D F (X,ξ)=coreFiber n D F (X,ξ) w at hpeak
    rw [hQ,hpeak,←hH]
    exact ContinuousMap.norm_coe_le_norm H (X,w)

/-- Minimum-adjusted peak entropy reduces to ordinary joint Haar entropy
and the two explicit logarithmic-width changes in the joint partition. -/
theorem marked_peak_centered_le_collar_partitions (n h k : ℕ) {β β' t : ℝ}
    (hβ : (2:ℝ)^26≤β) (hβ' : 0≤β') (hscale : β'≤β) (ht : 0≤t) (htmax : t≤sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (ξ : RootConfig n) (b : ℝ) :
    let W := peakWeight n h k β β' t V T D ξ
    let B := widthDefectCharge (4*β)
    let Z (q r : ℝ) := markedCollarPartition n h k β β' t q r V T D ξ
    let m := Real.log ‖markedCollarWeight n h k β β' t b 0 V T D ξ‖-
      Real.log ‖markedCollarWeight n h k β β' t 0 0 V T D ξ‖
    Real.log (∫ X,W X*Real.exp (b*incomingCurvature n D X))-Real.log (∫ X,W X)-m≤
      (808*Real.log 2+1)*(D.card:ℝ)+(Real.log (Z b 0)-Real.log (Z 0 0)-m)+
        (Real.log (Z b B)-Real.log (Z b 0))+(Real.log (Z 0 0)-Real.log (Z (-B) 0)) := by
  intro W B Z m
  have hW := peakWeight_pos n h k β β' t V T D ξ
  have hW₀ := partition_pos volume W hW
  let G : C(OldField n,ℝ) := ⟨fun X=>W X*Real.exp (b*incomingCurvature n D X),by fun_prop⟩
  have hG₀ := partition_pos volume G (fun X=>mul_pos (hW X) (Real.exp_pos _))
  have hZ q r := markedCollarPartition_pos n h k β β' t q r V T D ξ
  have h := marked_peak_ratio_le_collar_partitions n h k hβ hβ' hscale ht htmax V T D ξ b
  change (∫ X,G X)/(∫ X,W X)≤
    ((2:ℝ)^(808*D.card)*Real.exp (D.card:ℝ))*(Z b B/Z (-B) 0) at h
  have hlog := Real.log_le_log (div_pos hG₀ hW₀) h
  rw [Real.log_div hG₀.ne' hW₀.ne',Real.log_mul (by positivity) (div_pos (hZ b B) (hZ (-B) 0)).ne',
    Real.log_mul (by positivity) (Real.exp_ne_zero _),Real.log_exp,Real.log_pow,
    Real.log_div (hZ b B).ne' (hZ (-B) 0).ne'] at hlog
  push_cast at hlog
  change Real.log (∫ X,G X)-Real.log (∫ X,W X)-m≤_
  linarith only [hlog]

end HaarPeak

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

attribute [local irreducible] SU2WilsonAveragedStability.localHistoryCoercivity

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
