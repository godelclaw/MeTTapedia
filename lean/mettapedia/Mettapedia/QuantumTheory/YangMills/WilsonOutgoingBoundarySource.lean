/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonHistoryCollarConcentration
import Mettapedia.ProbabilityTheory.FiniteExponentialSources

/-!
# Outgoing Wilson sources with held data

The outgoing alignment cost dominates both the peak-relative kernel
cost and the square of the mean-to-target chord, including zero path
means. Its pinned moments use the literal normalized kernels in both
partitions and the spatial boundary load of the full Haar law.
-/

noncomputable section
set_option autoImplicit false
open Finset MeasureTheory
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonOutgoingBoundarySource

open StrongCouplingCrossing (Link exponentialVolumeBound)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedPaths (mean norm_mean_le continuous_mean)
open SU2WilsonAveragedKernel (pairing abs_pairing_le)
open SU2WilsonAveragedClassical (relativeKernelCost)
open SU2WilsonCoordinates (quaternion norm_quaternion)
open SU2WilsonAveragedRegional (meanSupport mean_rootedSection_depends card_meanSupport_le)
open SU2WilsonAveragedRooted (rootedSection RootConfig rootedDistance_rootedSection)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig)
open SU2WilsonAveragedFixedRoot (fixedRootMap fixedWeight continuous_fixedRootMap)
open SU2WilsonAveragedFiniteEnergy (fixedWeight_pos fixedLaw)
open SU2WilsonAveragedPressure (noiseMultiplicity)
open SU2WilsonAveragedRelativeEntropy (coarsestField continuous_coarsestField)
open SU2WilsonAveragedResolvent (origin)
open SU2WilsonAveragedEntropyLocality (sum_exp_origins)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2WilsonAssembly.Periodic (potential_one)
open WilsonBoundaryScoreForcing (coarsestIndex meanSupport_sum_le)
open WilsonHistoryCollarConcentration
open WilsonHistoryLocalConfinement (upperCostFactor upperCostFactor_pos)
open WilsonPinnedIntegral (weightedProject)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

/-- Root coordinates read by a set of outgoing kernel rows. -/
def outgoingSupport (n j : ℕ) (X : Finset (Link 4 n)) : Finset (NoiseIndex n j) :=
  (X.biUnion (meanSupport n)).image (coarsestIndex n j)

lemma card_outgoingSupport_le (n j : ℕ) (X : Finset (Link 4 n)) :
    (outgoingSupport n j X).card ≤ 32*X.card := by
  unfold outgoingSupport
  exact card_image_le.trans (by
    simpa only [Nat.mul_comm] using card_biUnion_le_card_mul X _ 32 (fun l _ => card_meanSupport_le n l))

/-- Positive alignment cost of the selected actual path means. The chord
to the retained link and the kernel's peak-relative cost are both dominated
by this source. -/
def outgoingCost (n j : ℕ) (s : ℝ) (V : Field n) (X : Finset (Link 4 n)) :
    C(NoiseConfig n j, ℝ) :=
  ⟨fun w => s*∑ l ∈ X, (1 - pairing (V l) (mean (coarsestField n j (fixedRootMap n j V w)) l)),
    by fun_prop⟩

theorem relativeCost_sum_le_outgoingCost {s : ℝ} (hs : 0 ≤ s) (n j : ℕ) (V : Field n)
    (X : Finset (Link 4 n)) (w : NoiseConfig n j) :
    (∑ l ∈ X,relativeKernelCost s (mean (coarsestField n j (fixedRootMap n j V w)) l) (V l)) ≤
      outgoingCost n j s V X w := by
  change _ ≤ s*∑ l ∈ X, (1-pairing (V l) (mean (coarsestField n j (fixedRootMap n j V w)) l))
  rw [mul_sum]
  exact sum_le_sum (fun l _ => WilsonRegionalNormalization.relativeCost_upper_linear hs
    (norm_mean_le _ l) (V l))

theorem chord_sq_le_outgoingCost {s : ℝ} (hs : 0 ≤ s) (n j : ℕ) (V : Field n)
    (X : Finset (Link 4 n)) (w : NoiseConfig n j) :
    (s/2)*∑ l ∈ X, ‖quaternion (V l) - mean (coarsestField n j (fixedRootMap n j V w)) l‖^2 ≤
      outgoingCost n j s V X w := by
  change _ ≤ s*∑ l ∈ X, (1-pairing (V l) (mean (coarsestField n j (fixedRootMap n j V w)) l))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro l _
  let q := mean (coarsestField n j (fixedRootMap n j V w)) l
  have hq : ‖q‖^2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg q) (by norm_num)).mpr (norm_mean_le _ l)
  have h : ‖quaternion (V l)-q‖^2 ≤ 2*(1-pairing (V l) q) := by
    rw [norm_sub_sq_real,norm_quaternion,pairing]
    linarith only [hq]
  calc
    _ ≤ (s/2)*(2*(1-pairing (V l) q)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by dsimp only [q]; ring

set_option maxHeartbeats 600000 in
/-- Erasing roots outside the selected rows preserves their exact factors.
The sum bound pays shared reads once. -/
theorem outgoingCost_le {s : ℝ} (hs : 0 ≤ s) (n j : ℕ) (V : Field n)
    (X : Finset (Link 4 n)) (w : NoiseConfig n j) :
    outgoingCost n j s V X w ≤ (s/4)*selectedPotential (outgoingSupport n j X) w := by
  let D := X.biUnion (meanSupport n)
  let u : RootConfig n := fun i => if i ∈ D then w (coarsestIndex n j i) else 1
  let U := rootedSection n V u
  have hmean (l : Link 4 n) (hl : l ∈ X) :
      mean (coarsestField n j (fixedRootMap n j V w)) l = mean U l := by
    rw [coarsest_fixedRootMap]
    apply mean_rootedSection_depends
    intro i hi
    exact (ite_eq_left (mem_biUnion.mpr ⟨l,hl,hi⟩) : u i = w (coarsestIndex n j i)).symm
  have h := mul_le_mul_of_nonneg_left (WilsonRegionalNormalization.sum_path_defect_le V U) hs
  rw [rootedDistance_rootedSection] at h
  have hmass : (∑ i, potential (u i)) = selectedPotential (outgoingSupport n j X) w := by
    unfold selectedPotential outgoingSupport
    rw [sum_image (fun a _ b _ hab => coarsestIndex_injective n j hab)]
    simp only [u,apply_ite potential,potential_one,sum_ite_mem,univ_inter,D]
  rw [hmass] at h
  have hpos (l : Link 4 n) : 0 ≤ 1-pairing (V l) (mean U l) := by
    have hp : pairing (V l) (mean U l) ≤ ‖mean U l‖ := (abs_le.mp (abs_pairing_le _ _)).2
    exact sub_nonneg.mpr (hp.trans (norm_mean_le U l))
  change s*(∑ l ∈ X, (1-pairing (V l) (mean (coarsestField n j (fixedRootMap n j V w)) l))) ≤ _
  calc
    _ = s*∑ l ∈ X,(1-pairing (V l) (mean U l)) :=
      congrArg (s*·) (sum_congr rfl (fun l hl => by rw [hmean l hl]))
    _ ≤ s*∑ l : Link 4 n,(1-pairing (V l) (mean U l)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ _ => hpos l)) hs
    _ ≤ _ := h.trans_eq (by ring)

/-- Fractional rooted sources retain the sum of the same per-root
entropies, including their spatial boundary costs. -/
theorem pinned_weighted_root_source {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (n j : ℕ) (V : Field n) (P S : Finset (NoiseIndex n j)) (b : NoiseConfig n j)
    (a : NoiseIndex n j → ℝ) (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1) :
    (∫ w,Real.exp (∑ i ∈ S,a i*(β*curvedNoiseSourceRate α j*potential (w i)))
      ∂pinnedLaw n j β α V P b) ≤
        Real.exp (∑ i ∈ S,a i*localNoiseEntropy n j β α V P b i) := by
  let μ := pinnedLaw n j β α V P b
  let f (i : NoiseIndex n j) (w : NoiseConfig n j) := β*curvedNoiseSourceRate α j*potential (w i)
  apply (Mettapedia.ProbabilityTheory.FiniteExponentialSources.fractional_source μ S f _ a
    (fun i => (show Continuous (f i) by fun_prop).measurable) ha ha'
    (fun T _ => integrable_continuous_fun μ (by fun_prop)) ?_).2
  intro T _
  simpa only [f,←mul_sum,selectedPotential] using
    pinned_local_exponential_moment_with_boundary hα hβ n j V P T b

/-- Exact conditional moment as a continuous function of the prescribed
held values. Both partitions keep the identical normalized history. -/
def pinnedOutgoingMoment (n j : ℕ) (β α t : ℝ) (V : Field n)
    (P : Finset (NoiseIndex n j)) (X : Finset (Link 4 n)) : C(NoiseConfig n j, ℝ) :=
  weightedProject volume (fixedWeight n j β α V) (fixedWeight_pos n j β α V) P
    ⟨fun w => Real.exp (t*outgoingCost n j (α*β) V X w), by fun_prop⟩

theorem pinnedProjection_eq_integral (n j : ℕ) (β α : ℝ) (V : Field n)
    (P : Finset (NoiseIndex n j)) (b : NoiseConfig n j) (F : C(NoiseConfig n j,ℝ)) :
    weightedProject volume (fixedWeight n j β α V) (fixedWeight_pos n j β α V) P F b =
      ∫ w,F w ∂pinnedLaw n j β α V P b := by
  rw [integral_pinnedLaw n j β α V P b F F.continuous.measurable]
  change (WilsonPinnedIntegral.average volume P (fixedWeight n j β α V * F) b) /
    WilsonPinnedIntegral.average volume P (fixedWeight n j β α V) b = _
  simp only [WilsonPinnedIntegral.average_apply,ContinuousMap.mul_apply,WilsonPinnedIntegral.integral_pin]
  rw [WilsonPinnedIntegral.integral_pin volume P b (fun w => fixedWeight n j β α V w*F w)]

theorem pinnedOutgoingMoment_eq_integral (n j : ℕ) (β α t : ℝ) (V : Field n)
    (P : Finset (NoiseIndex n j)) (X : Finset (Link 4 n)) (b : NoiseConfig n j) :
    pinnedOutgoingMoment n j β α t V P X b =
      ∫ w,Real.exp (t*outgoingCost n j (α*β) V X w) ∂pinnedLaw n j β α V P b :=
  pinnedProjection_eq_integral n j β α V P b _

/-- A cutoff requiring the squared mismatch on every marked row pays an
explicit price against the same normalized outgoing source. -/
theorem pinnedMarkedChords_le {α β t δ : ℝ} (hs : 0 ≤ α*β) (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (n j : ℕ) (V : Field n) (P : Finset (NoiseIndex n j)) (X : Finset (Link 4 n))
    (b : NoiseConfig n j) (M : C(NoiseConfig n j,ℝ)) (hM : ∀ w, M w ∈ Set.Icc (0:ℝ) 1)
    (hbad : ∀ w, M w ≠ 0 → ∀ l ∈ X,
      δ ≤ ‖quaternion (V l) - mean (coarsestField n j (fixedRootMap n j V w)) l‖) :
    weightedProject volume (fixedWeight n j β α V) (fixedWeight_pos n j β α V) P M b ≤
      Real.exp (-t*(α*β/2*δ^2*X.card))*pinnedOutgoingMoment n j β α t V P X b := by
  let μ := pinnedLaw n j β α V P b
  let A := α*β/2*δ^2*X.card
  let E (w : NoiseConfig n j) := Real.exp (t*outgoingCost n j (α*β) V X w)
  have h (w : NoiseConfig n j) : M w ≤ Real.exp (-t*A)*E w := by
    by_cases hw : M w = 0
    · rw [hw]; positivity
    have hsum : δ^2*X.card ≤
        ∑ l ∈ X,‖quaternion (V l)-mean (coarsestField n j (fixedRootMap n j V w)) l‖^2 := by
      have h := sum_le_sum (s := X) (fun l hl => (sq_le_sq₀ hδ (norm_nonneg _)).mpr (hbad w hw l hl))
      simpa only [sum_const,nsmul_eq_mul,mul_comm (X.card:ℝ)] using h
    have hc : A ≤ outgoingCost n j (α*β) V X w := by
      apply le_trans _ (chord_sq_le_outgoingCost hs n j V X w)
      simpa only [A,mul_assoc] using mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ α*β/2)
    refine (hM w).2.trans ?_
    dsimp only [E]
    rw [←Real.exp_add]
    exact Real.one_le_exp (by linarith only [mul_le_mul_of_nonneg_left hc ht])
  rw [pinnedProjection_eq_integral,pinnedOutgoingMoment_eq_integral,←integral_const_mul]
  exact integral_mono (μ := μ) (integrable_continuous_fun μ M.continuous)
    ((integrable_continuous_fun μ (show Continuous E by unfold E; fun_prop)).const_mul _) h

/-- The outgoing source is bounded under the literal pinned Haar law for
arbitrary retained fields and held data. The mark strength is proportional
to the allowed rooted source rate. -/
theorem pinnedOutgoingMoment_le {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (n j : ℕ) (ht : 0 ≤ t) (ht' : α*t ≤ 4*curvedNoiseSourceRate α j)
    (V : Field n) (P : Finset (NoiseIndex n j)) (X : Finset (Link 4 n))
    (b : NoiseConfig n j) :
    pinnedOutgoingMoment n j β α t V P X b ≤ Real.exp
      ((α*t/(4*curvedNoiseSourceRate α j)) *
        ∑ i ∈ outgoingSupport n j X, localNoiseEntropy n j β α V P b i) := by
  let μ := pinnedLaw n j β α V P b
  let a := α*t/(4*curvedNoiseSourceRate α j)
  let S := outgoingSupport n j X
  have ha : 0 ≤ a := by dsimp only [a]; positivity [curvedNoiseSourceRate_pos hα j]
  have ha' : a ≤ 1 := (div_le_one (by positivity [curvedNoiseSourceRate_pos hα j])).mpr ht'
  have he : a*(β*curvedNoiseSourceRate α j)=t*(α*β/4) := by
    dsimp only [a]
    field_simp [(curvedNoiseSourceRate_pos hα j).ne']
  have hwise (w : NoiseConfig n j) : Real.exp (t*outgoingCost n j (α*β) V X w) ≤
      Real.exp (∑ i ∈ S,a*(β*curvedNoiseSourceRate α j*potential (w i))) := by
    apply Real.exp_le_exp.mpr
    simp only [←mul_assoc,he,←mul_sum]
    have h := mul_le_mul_of_nonneg_left (outgoingCost_le (s := α*β) (by positivity) n j V X w) ht
    simpa only [mul_assoc,selectedPotential,S] using h
  rw [pinnedOutgoingMoment_eq_integral]
  refine (integral_mono (μ := μ) (integrable_continuous_fun μ (by fun_prop))
    (integrable_continuous_fun μ (by fun_prop)) hwise).trans ?_
  simpa only [←mul_sum] using
    pinned_weighted_root_source hα hβ n j V P S b (fun _ => a) (fun _ => ha) (fun _ => ha')

private def pinKernel (n j : ℕ) (α : ℝ) (P : Finset (NoiseIndex n j))
    (k i : NoiseIndex n j) : ℝ :=
  if i ∈ P then Real.exp (-(curvedShellSpatialRate α j)*dist (origin n j k) (origin n j i)) else 0

/-- Total weight transferred to a given pin by all the marked regions.
Each region may hold a distinct set of links. -/
def outgoingPinLoad {ι : Type*} (n j : ℕ) (α : ℝ) (F : Finset ι)
    (P : ι → Finset (NoiseIndex n j)) (X : ι → Finset (Link 4 n)) (i : NoiseIndex n j) : ℝ :=
  ∑ r ∈ F, ∑ k ∈ outgoingSupport n j (X r), pinKernel n j α (P r) k i

private lemma outgoingPinLoad_nonneg {ι : Type*} (n j : ℕ) (α : ℝ) (F : Finset ι)
    (P : ι → Finset (NoiseIndex n j)) (X : ι → Finset (Link 4 n)) (i : NoiseIndex n j) :
    0 ≤ outgoingPinLoad n j α F P X i := by
  apply sum_nonneg
  intro r _
  apply sum_nonneg
  intro k _
  unfold pinKernel
  split_ifs <;> positivity

private lemma sum_outgoingSupport_le (n j : ℕ) (X : Finset (Link 4 n))
    (f : NoiseIndex n j → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ k ∈ outgoingSupport n j X, f k) ≤
      ∑ l ∈ X, ∑ k ∈ meanSupport n l, f (coarsestIndex n j k) := by
  unfold outgoingSupport
  rw [sum_image (fun a _ b _ hab => coarsestIndex_injective n j hab)]
  have he (l : Link 4 n) : (∑ k ∈ meanSupport n l,f (coarsestIndex n j k)) =
      ∑ k,if k ∈ meanSupport n l then f (coarsestIndex n j k) else 0 := by
    simp only [sum_ite_mem,univ_inter]
  simp_rw [he]
  rw [sum_comm (s := X)]
  have hleft : (∑ k ∈ X.biUnion (meanSupport n),f (coarsestIndex n j k)) =
      ∑ k, if k ∈ X.biUnion (meanSupport n) then f (coarsestIndex n j k) else 0 := by
    simp only [sum_ite_mem,univ_inter]
  rw [hleft]
  apply sum_le_sum
  intro k _
  split_ifs with hk
  · obtain ⟨l,hl,hkl⟩ := mem_biUnion.mp hk
    have h := single_le_sum (f := fun l => if k ∈ meanSupport n l then f (coarsestIndex n j k) else 0)
      (fun l _ => by split_ifs <;> first | exact hf _ | exact le_rfl) hl
    simpa only [ite_eq_left hkl] using h
  · exact sum_nonneg (fun l _ => by split_ifs <;> first | exact hf _ | exact le_rfl)

/-- Distinct outgoing rows give a uniform column budget, even if the
regional integration domains and their held sets overlap. -/
theorem outgoingPinLoad_le {ι : Type*} {α : ℝ} (hα : 0 < α) (n j : ℕ)
    (F : Finset ι) (P : ι → Finset (NoiseIndex n j)) (X : ι → Finset (Link 4 n))
    (hX : (↑F : Set ι).PairwiseDisjoint X) (i : NoiseIndex n j) :
    outgoingPinLoad n j α F P X i ≤
      2*((noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 (curvedShellSpatialRate α j)) := by
  let e (k : NoiseIndex n j) := Real.exp (-(curvedShellSpatialRate α j)*dist (origin n j k) (origin n j i))
  have h (r : ι) (k : NoiseIndex n j) : pinKernel n j α (P r) k i ≤ e k := by
    unfold pinKernel e
    split_ifs
    · exact le_rfl
    · positivity
  have he (k : NoiseIndex n j) : 0 ≤ e k := (Real.exp_pos _).le
  have hroots : (∑ k, e (coarsestIndex n j k)) ≤ ∑ k, e k := by
    rw [← sum_image (s := (univ : Finset (SU2WilsonAveragedRooted.RootIndex n)))
      (f := e) (g := coarsestIndex n j) (fun a _ b _ hab => coarsestIndex_injective n j hab)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => he k)
  have hcol : (∑ k, e k) ≤ (noiseMultiplicity j:ℝ)*
      exponentialVolumeBound 4 (curvedShellSpatialRate α j) := by
    simpa only [e,dist_comm] using sum_exp_origins (curvedShellSpatialRate_pos hα j) n j (origin n j i)
  calc
    _ ≤ ∑ r ∈ F, ∑ k ∈ outgoingSupport n j (X r), e k :=
      sum_le_sum (fun r _ => sum_le_sum (fun k _ => h r k))
    _ ≤ ∑ r ∈ F, ∑ l ∈ X r, ∑ k ∈ meanSupport n l, e (coarsestIndex n j k) :=
      sum_le_sum (fun r _ => sum_outgoingSupport_le n j (X r) e he)
    _ = ∑ l ∈ F.biUnion X, ∑ k ∈ meanSupport n l, e (coarsestIndex n j k) :=
      (sum_biUnion hX).symm
    _ ≤ ∑ l : Link 4 n, ∑ k ∈ meanSupport n l, e (coarsestIndex n j k) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ _ => sum_nonneg (fun k _ => he _))
    _ ≤ 2*∑ k, e (coarsestIndex n j k) := meanSupport_sum_le n _ (fun k => he _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hroots.trans hcol) (by norm_num)

/-- The source weights paid by the exterior law, in units of its
available rooted source strength. -/
def outgoingPinWeights {ι : Type*} (n j : ℕ) (α a : ℝ) (F : Finset ι)
    (P : ι → Finset (NoiseIndex n j)) (X : ι → Finset (Link 4 n)) (i : NoiseIndex n j) : ℝ :=
  (2*a*upperCostFactor α/curvedNoiseSourceRate α j) * outgoingPinLoad n j α F P X i

private lemma outgoingPinWeights_half {ι : Type*} {α a : ℝ} (hα : 0 < α) (ha : 0 ≤ a)
    (n j : ℕ) (F : Finset ι) (P : ι → Finset (NoiseIndex n j)) (X : ι → Finset (Link 4 n))
    (hX : (↑F : Set ι).PairwiseDisjoint X)
    (hsize : 8*a*upperCostFactor α*((noiseMultiplicity j:ℝ)*
      exponentialVolumeBound 4 (curvedShellSpatialRate α j)) ≤ curvedNoiseSourceRate α j)
    (i : NoiseIndex n j) : outgoingPinWeights n j α a F P X i ≤ 1/2 := by
  have hσ := curvedNoiseSourceRate_pos hα j
  have hC := upperCostFactor_pos hα.le
  unfold outgoingPinWeights
  refine (mul_le_mul_of_nonneg_left (outgoingPinLoad_le hα n j F P X hX i) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hσ]
  nlinarith only [hsize]

private lemma outgoingEntropy_sum_eq {ι : Type*} {α : ℝ} (hα : 0 < α) (n j : ℕ) (β a : ℝ)
    (V : Field n) (F : Finset ι) (P : ι → Finset (NoiseIndex n j)) (X : ι → Finset (Link 4 n))
    (b : NoiseConfig n j) :
    (∑ r ∈ F,a*∑ k ∈ outgoingSupport n j (X r),localNoiseEntropy n j β α V (P r) b k) =
      a*(∑ r ∈ F,∑ k ∈ outgoingSupport n j (X r),localNoiseEntropy n j β α V ∅ 1 k) +
        ∑ i, outgoingPinWeights n j α a F P X i*(β*curvedNoiseSourceRate α j*potential (b i)) := by
  have h (r : ι) (k : NoiseIndex n j) :
      localNoiseEntropy n j β α V (P r) b k = localNoiseEntropy n j β α V ∅ 1 k +
        (2*β*upperCostFactor α)*∑ i, pinKernel n j α (P r) k i*potential (b i) :=
    localNoiseEntropy_eq_add_pins n j β α V (P r) b k
  have hσ := curvedNoiseSourceRate_pos hα j
  simp only [h,sum_add_distrib,←mul_sum,mul_add]
  congr 1
  calc
    _ = (a*(2*β*upperCostFactor α)) *
        ∑ r ∈ F, ∑ k ∈ outgoingSupport n j (X r), ∑ i, pinKernel n j α (P r) k i*potential (b i) := by
      simp only [mul_assoc]
    _ = (a*(2*β*upperCostFactor α)) * ∑ i,outgoingPinLoad n j α F P X i*potential (b i) := by
      congr 1
      simp only [outgoingPinLoad,sum_mul]
      have hswap (r : ι) :
          (∑ k ∈ outgoingSupport n j (X r),∑ i,pinKernel n j α (P r) k i*potential (b i)) =
            ∑ i,∑ k ∈ outgoingSupport n j (X r),pinKernel n j α (P r) k i*potential (b i) := sum_comm
      simp only [hswap]
      rw [sum_comm (s := F)]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      unfold outgoingPinWeights
      field_simp [hσ.ne']

/-- Products of the actual regional outgoing moments can be integrated
against the original full Haar posterior. The source rate only pays the
column load of selected rows. It is independent of the number of regions
and allows overlap among their held sets. -/
theorem fixedLaw_marked_outgoingMoments_le {ι : Type*} {α β a : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ha : 0 ≤ a) (ha' : a ≤ 1) (n j : ℕ) (V : Field n)
    (F : Finset ι) (P : ι → Finset (NoiseIndex n j)) (X : ι → Finset (Link 4 n))
    (hX : (↑F : Set ι).PairwiseDisjoint X)
    (hsize : 8*a*upperCostFactor α*((noiseMultiplicity j:ℝ)*
      exponentialVolumeBound 4 (curvedShellSpatialRate α j)) ≤ curvedNoiseSourceRate α j)
    (M : NoiseConfig n j → ℝ) (hMm : Measurable M) (hM : ∀ w, M w ∈ Set.Icc (0:ℝ) 1) :
    let μ := fixedLaw n j β α V
    let t := 4*curvedNoiseSourceRate α j*a/α
    let h₀ := localNoiseEntropy n j β α V ∅ 1
    (∫ b,M b*(∏ r ∈ F,pinnedOutgoingMoment n j β α t V (P r) (X r) b) ∂μ) ≤
      Real.sqrt (∫ b,M b ∂μ) * Real.exp
        (a*(∑ r ∈ F,∑ k ∈ outgoingSupport n j (X r),h₀ k) +
          ∑ i,outgoingPinWeights n j α a F P X i*h₀ i) := by
  intro μ t h₀
  let w := outgoingPinWeights n j α a F P X
  let hA := a*(∑ r ∈ F,∑ k ∈ outgoingSupport n j (X r),h₀ k)
  let f (i : NoiseIndex n j) (b : NoiseConfig n j) := β*curvedNoiseSourceRate α j*potential (b i)
  have hC := upperCostFactor_pos hα.le
  have hσ := curvedNoiseSourceRate_pos hα j
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hrate : α*t = 4*curvedNoiseSourceRate α j*a := by dsimp only [t]; field_simp [hα.ne']
  have hfrac : α*t/(4*curvedNoiseSourceRate α j) = a := by rw [hrate]; field_simp [hσ.ne']
  have hw (i : NoiseIndex n j) : 0 ≤ w i := by
    unfold w outgoingPinWeights
    exact mul_nonneg (by positivity) (outgoingPinLoad_nonneg n j α F P X i)
  have hw' := outgoingPinWeights_half hα ha n j F P X hX hsize
  have hb (b : NoiseConfig n j) : (∏ r ∈ F,pinnedOutgoingMoment n j β α t V (P r) (X r) b) ≤
      Real.exp hA * Real.exp (∑ i,w i*f i b) := by
    have hR (r : ι) : 0 ≤ pinnedOutgoingMoment n j β α t V (P r) (X r) b := by
      rw [pinnedOutgoingMoment_eq_integral]
      exact integral_nonneg (fun _ => (Real.exp_pos _).le)
    have hR' (r : ι) := pinnedOutgoingMoment_le hα hβ n j ht
      (by rw [hrate]; exact mul_le_of_le_one_right (by positivity) ha') V (P r) (X r) b
    simp only [hfrac] at hR'
    refine (prod_le_prod (fun r _ => hR r) (fun r _ => hR' r)).trans_eq ?_
    rw [←Real.exp_sum,←Real.exp_add,outgoingEntropy_sum_eq hα]
  have hi (T : Finset (NoiseIndex n j)) : Integrable (fun b => Real.exp (∑ i ∈ T,f i b)) μ :=
    integrable_continuous_fun μ (by fun_prop)
  have hm (T : Finset (NoiseIndex n j)) :
      (∫ b,Real.exp (∑ i ∈ T,f i b) ∂μ) ≤ Real.exp (∑ i ∈ T,h₀ i) := by
    simpa only [f,h₀,μ,←mul_sum,selectedPotential,pinnedLaw_empty] using
      pinned_local_exponential_moment_with_boundary hα hβ n j V ∅ T 1
  have hpay := Mettapedia.ProbabilityTheory.FiniteExponentialSources.integral_mul_fractional_source_le
    μ univ f h₀ w M (fun i => (show Continuous (f i) by fun_prop).measurable)
      hw hw' hMm hM (fun T _ => hi T) (fun T _ => hm T)
  have hMmul (G : NoiseConfig n j → ℝ) (hG : Continuous G) : Integrable (fun b => M b*G b) μ := by
    have h := integrable_continuous_fun μ hG.norm
    apply h.mono' (hMm.mul hG.measurable).aestronglyMeasurable
    exact ae_of_all _ (fun b => by
      change ‖M b*G b‖ ≤ ‖G b‖
      rw [norm_mul,Real.norm_of_nonneg (hM b).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hM b).2)
  have hleft := hMmul (fun b => ∏ r ∈ F,pinnedOutgoingMoment n j β α t V (P r) (X r) b) (by fun_prop)
  have hright := hMmul (fun b => Real.exp hA * Real.exp (∑ i,w i*f i b)) (by fun_prop)
  refine (integral_mono hleft hright (fun b => mul_le_mul_of_nonneg_left (hb b) (hM b).1)).trans ?_
  simp_rw [show ∀ b, M b*(Real.exp hA*Real.exp (∑ i,w i*f i b)) =
    Real.exp hA*(M b*Real.exp (∑ i,w i*f i b)) from fun b => by ring]
  rw [integral_const_mul,Real.exp_add]
  calc
    _ ≤ Real.exp hA*(Real.sqrt (∫ b,M b ∂μ)*Real.exp (∑ i,w i*h₀ i)) :=
      mul_le_mul_of_nonneg_left hpay (Real.exp_pos _).le
    _ = _ := by ring

end Mettapedia.QuantumTheory.YangMills.WilsonOutgoingBoundarySource
