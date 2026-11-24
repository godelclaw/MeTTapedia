/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.GaussianConditionalPeaks
import Mettapedia.QuantumTheory.YangMills.WilsonFlatKineticBounds
import Mettapedia.QuantumTheory.YangMills.WilsonKernelSourcedCore
import Mettapedia.QuantumTheory.YangMills.WilsonPinnedGaugeResponse

/-!
# Averaged conditional peaks in the flat Wilson tangent law

Pin the current rooted coordinates at their flat reference, then vary
only a chosen set of roots. The older Gaussian conditional retains
every previous penalty and the initial Wilson curl rows. The next
ordered path mean and all selected completed reference source rows
enter the joint quadratic before the current roots are optimized.

Averaging that optimized gain costs at most a fixed amount per varied
root. The bound holds at every flat retained field, including winding
holonomy, and every older depth. It applies to the quadratic tangent,
with all exterior variations pinned at zero.

For the actual Haar law, changing the trial along a site gauge orbit
can incur a positive outgoing cost even at zero physical curvature.
The averaged conditional peak relative to such a trial has a matching
lower bound. This quantifies the need to pay the trial excess.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section

open Finset Matrix MeasureTheory
open scoped Classical Quaternion InnerProductSpace ComplexOrder

namespace Mettapedia.QuantumTheory.YangMills.WilsonFlatConditionalPeaks

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedHaarHistory SU2WilsonAveragedFixedRoot
open SU2WilsonAveragedLaplace WilsonFlatKineticElimination WilsonFlatKineticBounds
open WilsonFlatGaussianSources
open WilsonFlatKineticComparison (countingMass)
open WilsonKineticResponse (sourceRate)
open Mettapedia.Analysis.HilbertQuadraticElimination
open Mettapedia.ProbabilityTheory.GaussianConditionalPeaks
open Mettapedia.ProbabilityTheory.GaussianQuadraticMoments (realEmbed realDensity)
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination (quadratic)
open Mettapedia.ProbabilityTheory.GaussianQuadraticSources (tiltedPrecision)
open Mettapedia.ProbabilityTheory.GaussianRealRows (gram rows gram_real_quadratic)

abbrev OlderIndex (n j : ℕ) := NoiseIndex (doubleIndex n) j × Fin 3
abbrev CollarIndex {n : ℕ} (D : Finset (RootIndex n)) := ↥D × Fin 3

/-- All coordinate directions of the older rooted Haar history. -/
def olderCoordinates (n j : ℕ) :
    (OlderIndex n j → ℝ) ≃ₗ[ℝ] HistoryTangent (doubleIndex n) j where
  toFun x i := WithLp.toLp 2 (fun k => x (i,k))
  invFun a i := WithLp.ofLp (a i.1) i.2
  left_inv x := by ext i; cases i; rfl
  right_inv a := by ext i k; rfl
  map_add' x y := by ext i k; rfl
  map_smul' r x := by ext i k; rfl

lemma olderCoordinates_mass (n j : ℕ) (x : OlderIndex n j → ℝ) :
    SU2HaarLaplace.coordinateMass (olderCoordinates n j x) = ∑ i, (x i)^2 := by
  unfold SU2HaarLaplace.coordinateMass
  simp only [olderCoordinates,LinearEquiv.coe_mk,EuclideanSpace.real_norm_sq_eq]
  rw [Fintype.sum_prod_type]
  rfl

/-- Extend a collar variation by zero on the exterior roots. -/
def collarExtension {n : ℕ} (D : Finset (RootIndex n)) :
    (CollarIndex D → ℝ) →ₗ[ℝ] (CoordinateIndex n → ℝ) where
  toFun y i := if hi : i.1 ∈ D then y (⟨i.1,hi⟩,i.2) else 0
  map_add' y z := by ext i; by_cases hi : i.1 ∈ D <;> simp [hi]
  map_smul' r y := by ext i; by_cases hi : i.1 ∈ D <;> simp [hi]

lemma collarExtension_mass {n : ℕ} (D : Finset (RootIndex n)) (y : CollarIndex D → ℝ) :
    (∑ i,(collarExtension D y i)^2) = ∑ i,(y i)^2 := by
  let e : CollarIndex D ↪ CoordinateIndex n := ⟨fun i => (i.1.val,i.2), fun i j h =>
    Prod.ext (Subtype.ext (congrArg (fun i : CoordinateIndex n => i.1) h))
      (congrArg (fun i : CoordinateIndex n => i.2) h)⟩
  calc
    _ = ∑ i ∈ Finset.univ.map e, (collarExtension D y i)^2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hn : i.1 ∉ D := fun hin => hi (Finset.mem_map.mpr
        ⟨(⟨i.1,hin⟩,i.2), mem_univ _, by cases i; rfl⟩)
      simp [collarExtension,hn]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _
      simp [e,collarExtension,i.1.property]

/-- Old rows at zero current variation, including curvature and every earlier kernel. -/
def olderRows (n j : ℕ) (V : Field n) : (OlderIndex n j → ℝ) →ₗ[ℝ] CurrentRows n j :=
  (WithLp.linearEquiv 2 ℝ (Rows (doubleIndex n) j × MeanRows n)).symm.toLinearMap.comp
    (((noiseRows (doubleIndex n) j 4 (referenceLift V)).comp
      (olderCoordinates n j).toLinearMap).prod 0)

private lemma olderRows_mass (n j : ℕ) (V : Field n) (x : OlderIndex n j → ℝ) :
    ‖olderRows n j V x‖^2=
      ‖noiseRows (doubleIndex n) j 4 (referenceLift V) (olderCoordinates n j x)‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖noiseRows (doubleIndex n) j 4 (referenceLift V) (olderCoordinates n j x)‖^2 +
    ‖(0 : MeanRows n)‖^2=_
  simp

/-- Direct current rows before the older variables are completed out. -/
def variedRows (n j : ℕ) (V : Field n) (D : Finset (RootIndex n)) :
    (CollarIndex D → ℝ) →ₗ[ℝ] CurrentRows n j :=
  (WithLp.linearEquiv 2 ℝ (Rows (doubleIndex n) j × MeanRows n)).symm.toLinearMap.comp
    ((((retainedRows (doubleIndex n) j 4 (referenceLift V)).comp (rootVectorL n)).prod
      (Real.sqrt 4 • meanRows n V)).comp ((coordinates n).comp (collarExtension D)))

/-- The selected physical reference source in the same current coordinates. -/
def collarSource (n k : ℕ) (V : Field n) (D : Finset (RootIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) : (CollarIndex D → ℝ) →ₗ[ℝ] (ReferenceIndex T → ℝ) :=
  (referenceRows k (referenceLift V) T).comp ((rootJetL n).comp ((coordinates n).comp (collarExtension D)))

lemma collarSource_mass (n k : ℕ) (V : Field n) (D : Finset (RootIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (y : CollarIndex D → ℝ) :
    (∑ i,(collarSource n k V D T y i)^2) =
      referenceMass k (referenceLift V) T (rootJet n (coordinates n (collarExtension D y))) :=
  referenceRows_mass _ _ _ _ (rootJet_re_zero n _)

lemma joint_rows_mass (n j : ℕ) (V : Field n) (D : Finset (RootIndex n))
    (x : OlderIndex n j → ℝ) (y : CollarIndex D → ℝ) :
    let a := coordinates n (collarExtension D y)
    ‖olderRows n j V x+variedRows n j V D y‖^2 =
      ‖noiseRows (doubleIndex n) j 4 (referenceLift V) (olderCoordinates n j x)+
        retainedRows (doubleIndex n) j 4 (referenceLift V) (rootVectorL n a)‖^2+
        4*countingMass (rootBlockL n V a) := by
  intro a
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change _ + ‖(0 : MeanRows n)+Real.sqrt 4 • meanRows n V a‖^2 = _
  rw [zero_add,norm_smul,mul_pow,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num)]
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Link 4 n => ℍ) (meanRows n V a)
  rw [h]
  rfl

/-- The pinned real precision uses exactly the initial Wilson and older
kernel Hessians at the same flat retained field. -/
theorem pinned_density (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0)
    (β : ℝ) (x : OlderIndex n j → ℝ) :
    realDensity (β • gram (olderRows n j V)) x =
      Real.exp (-β*fixedTangentAction (doubleIndex n) j 4
        (referenceLift V) (olderCoordinates n j x)) := by
  rw [Mettapedia.ProbabilityTheory.GaussianRealRows.density_eq]
  have hflat : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (referenceLift V) = 0 :=
    referenceFamily_flat n V hV 1
  rw [olderRows_mass,noiseRows_norm_sq (by norm_num) _ _ _ hflat]
  congr 1
  ring

lemma older_gram_posDef (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0) : (gram (olderRows n j V)).PosDef := by
  have hflat : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (referenceLift V) = 0 :=
    referenceFamily_flat n V hV 1
  let c := 4*fixedNoiseRate 4 j/Real.pi^2
  have hc : 0 < c := by dsimp only [c]; positivity [fixedNoiseRate_pos (by norm_num : (0:ℝ)<4) j]
  apply Mettapedia.ProbabilityTheory.GaussianRealRows.gram_posDef _ hc
  intro x
  rw [olderRows_mass, noiseRows_norm_sq (by norm_num) _ _ _ hflat]
  have hr := SU2WilsonAveragedGaussian.fixedTangentAction_lower
    (by norm_num : (0:ℝ)<4) (doubleIndex n) j (referenceLift V) hflat (olderCoordinates n j x)
  rw [olderCoordinates_mass] at hr
  calc
    _ = 2*((2*fixedNoiseRate 4 j/Real.pi^2)*(∑ i,(x i)^2)) := by dsimp only [c]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by norm_num)

/-- The same collar after minimizing all older quadratic displacements. -/
lemma schurRows_le_joint (n j : ℕ) (V : Field n) (D : Finset (RootIndex n))
    (x : OlderIndex n j → ℝ) (y : CollarIndex D → ℝ) :
    ‖rawRows n j 4 4 V (collarExtension D y)‖^2 ≤
      ‖olderRows n j V x + variedRows n j V D y‖^2 := by
  let a := coordinates n (collarExtension D y)
  change ‖currentRows n j 4 4 V a‖^2 ≤ _
  rw [currentRows_norm (by norm_num),joint_rows_mass]
  have he := eliminated_le (noiseRows (doubleIndex n) j 4 (referenceLift V))
    (retainedRows (doubleIndex n) j 4 (referenceLift V) (rootVectorL n a)) (olderCoordinates n j x)
  change 2*(_/2)+4*countingMass (rootBlockL n V a) ≤
    ‖noiseRows (doubleIndex n) j 4 (referenceLift V) (olderCoordinates n j x)+
      retainedRows (doubleIndex n) j 4 (referenceLift V) (rootVectorL n a)‖^2+
      4*countingMass (rootBlockL n V a)
  linarith only [he]

/-- The direct current cost precedes the older elimination and any source subtraction. -/
lemma variedRows_upper (n j : ℕ) (V : Field n) (D : Finset (RootIndex n))
    (y : CollarIndex D → ℝ) : ‖variedRows n j V D y‖^2 ≤ 5*(∑ i,(y i)^2) := by
  have h := joint_rows_mass n j V D 0 y
  dsimp only at h
  simp only [map_zero,zero_add] at h
  rw [h,retainedRows_norm_sq (by norm_num),rootVectorL_mass]
  have hu := rootBlockL_mass_le n V (coordinates n (collarExtension D y))
  rw [coordinate_mass,collarExtension_mass] at hu ⊢
  linarith only [hu]

/-- The bound is uniform in volume, older history length and flat
holonomy. It applies for every retained reference source in the prescribed
interval and every finite collar, including the empty collar. -/
theorem log_average_peak_le {β t : ℝ} (hβ : 0 < β) (ht₀ : 0 ≤ t) (ht : t ≤ sourceRate)
    (n j k : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0)
    (D : Finset (RootIndex n)) (T : Finset (Plaquette 4 (doubleIndex n))) :
    let N := olderRows n j V
    let J := variedRows n j V D
    let A := gram N
    let B := mixedGram N J
    let H := tiltedPrecision (gram J) (rows (collarSource n k V D T)) t
    let I := ∫ x, Real.exp (β*logPeakGain A B H x)
      ∂(Mettapedia.ProbabilityTheory.GaussianRealRows.law N β)
    0 < I ∧
    2*Real.log I = Real.log H.det.re - Real.log (H-B.conjTranspose*A⁻¹*B).det.re ∧
    Real.log I ≤ (3*D.card:ℝ)/2*Real.log (5/((7/4)*SU2WilsonAveragedStiffness.uniformConditionalRate 4)) := by
  let γ := SU2WilsonAveragedStiffness.uniformConditionalRate 4
  have hγ : 0 < (7/4:ℝ)*γ := by
    dsimp only [γ]
    exact mul_pos (by norm_num) (SU2WilsonAveragedStiffness.uniformConditionalRate_pos (by norm_num))
  have hlo (x : OlderIndex n j → ℝ) (y : CollarIndex D → ℝ) :
      (7/4:ℝ)*γ*(∑ i, (y i)^2) ≤ ‖olderRows n j V x + variedRows n j V D y‖^2 -
        t*(∑ i, (collarSource n k V D T y i)^2) := by
    have hg := reference_tilt_gap (le_refl (4:ℝ)) (le_refl (4:ℝ)) ht₀ ht n j k V hV T
      (collarExtension D y)
    rw [collarExtension_mass,←collarSource_mass] at hg
    exact hg.trans (sub_le_sub_right (schurRows_le_joint n j V D x y) _)
  have h := log_average_row_peak_le (olderRows n j V) (variedRows n j V D)
    (collarSource n k V D T) hγ (by norm_num : (0:ℝ)<5) hβ ht₀ (older_gram_posDef n j V hV)
    hlo (variedRows_upper n j V D)
  have hcard : (Fintype.card (CollarIndex D):ℝ) = 3*D.card := by
    simp only [CollarIndex,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    ring
  simpa only [hcard,γ] using h

section HaarTrial

open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential potential_bounds)
open WilsonPinnedGaugeResponse (cellGauge gaugeRootValue gaugeRoots rootedSection_gaugeRoots
  wilson_aligned_gauge_pins_log)
open WilsonRegionalMinimum (currentWeight currentWeight_pos wilsonPrefix wilsonPrefix_pos)
open WilsonKernelGaugeOrbit (fillRoots selectedWeight)
open WilsonKernelSourcedCore (OldField jointKernel jointKernel_pos)
open WilsonKernelSourceComparison (coreFiber corePeak)
open WilsonKernelConditionalCoercivity (twoKernel wilson_currentWeight_eq_twoKernel_integral)
open SU2WilsonAveragedRegional (rootLink rootLink_injective)
open WilsonMaxwellBlock (lowerSite parity embed_lowerSite_parity)
open SU2WilsonAveragedFourier (cellPoint_eq_embed)

/-- The exact Haar peak ratio at an off-center gauge trial pays the outgoing
gauge cost. The aligned point must be reachable by varying the collar. -/
theorem wilson_peak_ratio_ge_trial_gauge_cost (n h : ℕ) (β : ℝ) (V : Field n)
    (D : Finset (RootIndex n)) (g : Site 4 n → SU2)
    (hsupp : ∀ i ∉ D, gaugeRoots g V 1 i = 1) :
    let A := wilsonPrefix n h β
    let w := gaugeRoots g V 1
    let K := jointKernel n (4*β) V
    Real.exp (4*β*(∑ l, potential (gaugeAct g⁻¹ V l * (V l)⁻¹))) ≤
      (∫ X : OldField n, A X * corePeak n D K (X,w)) / currentWeight n (4*β) A V w := by
  intro A w K
  let W := currentWeight n (4*β) A V
  let G : C(Field (doubleIndex n),ℝ) := 1
  have hW (u : RootConfig n) : 0 < W u :=
    currentWeight_pos n (4*β) A (wilsonPrefix_pos n h β) V u
  have hselected (u : RootConfig n) : selectedWeight n (4*β) A V univ G u = W u := by
    have hfill (b : {i : RootIndex n // i ∉ (univ : Finset (RootIndex n))} → SU2) :
        fillRoots univ u b = u := by
      funext i
      simp [fillRoots]
    simp [selectedWeight,G,hfill, W]
  have hcost := wilson_aligned_gauge_pins_log h β V univ G
    (fun _ _ => rfl) (fun _ => zero_lt_one) g (fun _ _ => Finset.subset_univ _)
  dsimp only at hcost
  change -Real.log (selectedWeight n (4*β) A V univ G w) =
    -Real.log (selectedWeight n (4*β) A V univ G 1) +
      4*β*(∑ l, potential (gaugeAct g⁻¹ V l * (V l)⁻¹)) at hcost
  rw [hselected,hselected] at hcost
  have hr : Real.exp (4*β*(∑ l, potential (gaugeAct g⁻¹ V l * (V l)⁻¹))) = W 1 / W w := by
    rw [←Real.exp_log (div_pos (hW 1) (hW w)), Real.log_div (hW 1).ne' (hW w).ne']
    congr 1
    linarith only [hcost]
  have hupdate : Function.updateFinset w D (1 : D → SU2) = 1 := by
    funext i
    by_cases hi : i ∈ D
    · simp [Function.updateFinset, hi]
    · simpa [Function.updateFinset, hi] using hsupp i hi
  rw [hr]
  refine div_le_div_of_nonneg_right ?_ (hW w).le
  change currentWeight n (4*β) (wilsonPrefix n h β) V 1 ≤ _
  rw [wilson_currentWeight_eq_twoKernel_integral]
  have hLeft : Continuous (fun X : OldField n => A X * K (X,1)) :=
    A.continuous.mul (K.continuous.comp (continuous_id.prodMk continuous_const))
  have hRight : Continuous (fun X : OldField n => A X * corePeak n D K (X,w)) :=
    A.continuous.mul ((corePeak n D K).continuous.comp (continuous_id.prodMk continuous_const))
  apply integral_mono (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume hLeft)
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume hRight)
  intro X
  apply mul_le_mul_of_nonneg_left _ (wilsonPrefix_pos n h β X).le
  have he : coreFiber n D K (X,w) (1 : D → SU2) = K (X,1) := by
    change K (X,Function.updateFinset w D (1 : D → SU2)) = _
    rw [hupdate]
  have hp := ContinuousMap.norm_coe_le_norm (coreFiber n D K (X,w)) (1 : D → SU2)
  rw [he, Real.norm_of_nonneg (jointKernel_pos n (4*β) V (X,1)).le] at hp
  exact hp

/-- Roots incident to the cell of the origin, independent of the trial angle. -/
def originGaugeCollar (n : ℕ) : Finset (RootIndex n) :=
  univ.filter fun i => lowerSite (rootLink n i).1 = 0 ∨
    lowerSite ((rootLink n i).1 + step (rootLink n i).2) = 0

theorem originGaugeCollar_card (n : ℕ) : (originGaugeCollar n).card ≤ 128 := by
  let S := (univ : Finset (MaxwellAveragedBlock.Cell 4 × Fin 4))
  let start : MaxwellAveragedBlock.Cell 4 × Fin 4 → Link 4 (doubleIndex n) :=
    fun p => (MaxwellAveragedBlock.cellPoint 0 p.1,p.2)
  let finish : MaxwellAveragedBlock.Cell 4 × Fin 4 → Link 4 (doubleIndex n) :=
    fun p => (MaxwellAveragedBlock.cellPoint 0 p.1 - step p.2,p.2)
  have hcard : S.card = 64 := by simp [S,MaxwellAveragedBlock.Cell]
  rw [←Finset.card_image_of_injective _ (rootLink_injective n)]
  refine (Finset.card_le_card (t:=S.image start ∪ S.image finish) ?_).trans ?_
  · intro e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    have hu (x : Site 4 (doubleIndex n)) (hx : lowerSite x = 0) :
        MaxwellAveragedBlock.cellPoint 0 (parity x) = x := by
      rw [←hx,cellPoint_eq_embed,embed_lowerSite_parity]
    rcases (Finset.mem_filter.mp hi).2 with hl | hr
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨(parity (rootLink n i).1,(rootLink n i).2), mem_univ _, by
        simp only [start,hu _ hl]⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(parity ((rootLink n i).1+step (rootLink n i).2),(rootLink n i).2),
        mem_univ _, by simp [finish,hu _ hr]⟩
  · have hstart := Finset.card_image_le (s:=S) (f:=start)
    have hfinish := Finset.card_image_le (s:=S) (f:=finish)
    exact (Finset.card_union_le _ _).trans (by omega)

/-- At identity retention these gauge trials are flat and every outgoing
path mean has unit norm. -/
theorem gauge_trial_flat (n : ℕ) (g : Site 4 n → SU2) :
    let U := rootedSection n (1 : Field n) (gaugeRoots g (1 : Field n) 1)
    SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U = 0 ∧
      ∀ l : Link 4 n, ‖SU2WilsonAveragedPaths.mean U l‖ = 1 := by
  intro U
  have he : U = referenceLift (gaugeAct g (1 : Field n)) := by
    dsimp only [U]
    rw [rootedSection_gaugeRoots,rootedSection_one,referenceLift_gaugeAct]
    rfl
  constructor
  · rw [he,referenceLift_gaugeAct,referenceLift_one,SU2WilsonAssembly.ScaleTwo.totalAction_gauge]
    exact SU2WilsonAveragedLimit.action_one (doubleIndex n)
  · intro l
    rw [he,mean_referenceLift]
    exact norm_quaternion _

/-- A single retained-site gauge move at thermal radius p/√β already
produces a lower bound exponential in p² for an uncorrected trial.
Both the older Wilson law and next Haar kernel have their exact width.
Only roots incident to the origin cell are varied. -/
theorem wilson_peak_ratio_thermal_trial (n h : ℕ) {β p : ℝ} (hβ : 0 < β)
    (hp : 0 ≤ p) (hr : p/Real.sqrt β ≤ Real.pi) (a : Vector) (ha : ‖a‖ = 1) :
    let g : Site 4 n → SU2 := fun x => if x=0 then (expChart ((p/Real.sqrt β) • a))⁻¹ else 1
    let A := wilsonPrefix n h β
    let w := gaugeRoots g (1 : Field n) 1
    let K := jointKernel n (4*β) (1 : Field n)
    Real.exp ((8/Real.pi^2)*p^2) ≤
      (∫ X : OldField n, A X * corePeak n (originGaugeCollar n) K (X,w)) /
        currentWeight n (4*β) A (1 : Field n) w := by
  intro g A w K
  have hsupport (i : RootIndex n) (hi : i ∉ originGaugeCollar n) :
      gaugeRoots g (1 : Field n) 1 i = 1 := by
    have hu := fun h => hi (Finset.mem_filter.mpr ⟨mem_univ i,h⟩)
    have h₁ : lowerSite (rootLink n i).1 ≠ 0 := fun h => hu (Or.inl h)
    have h₂ : lowerSite ((rootLink n i).1+step (rootLink n i).2) ≠ 0 := fun h => hu (Or.inr h)
    simp [gaugeRoots,gaugeRootValue,cellGauge,referenceLift_one,g,h₁,h₂]
  refine le_trans ?_ (wilson_peak_ratio_ge_trial_gauge_cost n h β (1 : Field n) (originGaugeCollar n) g hsupport)
  apply Real.exp_le_exp.mpr
  let e : Link 4 n := (0,0)
  have hstep : (step (n:=n) (0 : Fin 4)) ≠ 0 := by
    intro hz
    have h := congrFun hz (0 : Fin 4)
    have : Fact (1<n+3) := ⟨by omega⟩
    exact one_ne_zero (show (1 : ZMod (n+3)) = 0 by simpa only [step, ite_true, Pi.zero_apply] using h)
  have he : gaugeAct g⁻¹ (1 : Field n) e * ((1 : Field n) e)⁻¹ =
      expChart ((p/Real.sqrt β) • a) := by
    simp [e,g,gaugeAct,hstep]
  have hx := single_le_sum (f:=fun l : Link 4 n =>
    potential (gaugeAct g⁻¹ (1 : Field n) l * ((1 : Field n) l)⁻¹))
    (fun l _ => (potential_bounds _).1) (mem_univ e)
  rw [he] at hx
  have hm : ‖(p/Real.sqrt β) • a‖ = p/Real.sqrt β := by
    rw [norm_smul,ha,mul_one,Real.norm_of_nonneg (div_nonneg hp (Real.sqrt_nonneg β))]
  have hpot := SU2HaarLaplace.potential_expChart_lower (hm.trans_le hr)
  rw [hm] at hpot
  calc
    _ = (4*β)*((2/Real.pi^2)*(p/Real.sqrt β)^2) := by
      rw [div_pow,Real.sq_sqrt hβ.le]
      field_simp [hβ.ne',Real.pi_ne_zero]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hpot.trans hx) (by positivity)

end HaarTrial

end Mettapedia.QuantumTheory.YangMills.WilsonFlatConditionalPeaks
