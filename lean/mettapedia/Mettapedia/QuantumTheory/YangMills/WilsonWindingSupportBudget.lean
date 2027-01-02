import Mettapedia.Analysis.ExponentialLatticeMoments
import Mettapedia.Analysis.UnitTorusFourierMoments
import Mettapedia.QuantumTheory.YangMills.WilsonCenterSupport
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalWinding
import Mettapedia.QuantumTheory.YangMills.WilsonGaussianSourceLocality
import Mettapedia.QuantumTheory.YangMills.WilsonKineticCalibration
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Full winding-source budget in the retained-field support norm

The weighted square row of the actual integer Fourier coefficients controls
the fourth pair moment. The physical support includes both the current word
and the retained labels it can read in the aligned rooted chart.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
noncomputable section

namespace Mettapedia.QuantumTheory.YangMills.WilsonWindingSupportBudget

open scoped Classical Quaternion ContDiff
open Finset UnitAddTorus
open Mettapedia.Analysis.ExponentialLattice
open Mettapedia.Analysis.PeriodicFourierLocalization (realLift)
open Mettapedia.Analysis.UnitTorusFourierMoments
open Mettapedia.Combinatorics.PolymerGas
open StrongCouplingCrossing WilsonDyadicGeometry WilsonCenterSupport
open WilsonKineticReference WilsonKineticWinding WilsonConditionalWinding
open WilsonGaussianSourceLocality (frozenSpatialRate frozenSpatialRate_pos)
open WilsonKineticCalibration (factorDecayRate_le_one localHistoryCoercivity_upper)
open WilsonKineticResponse (sourceRate sourceRate_pos sourceRate_mul_upper energyUpper kernelBudget)
open SU2WilsonAveragedStability (localHistoryCoercivity)

local notation "δ" => factorDecayRate
local notation "η" => frozenSpatialRate

private lemma exp_length_le_sum (k : Offset) :
    Real.exp (δ*(length k : ℝ)) ≤ ∑ i : Fin 4, Real.exp (4*δ*|(k i : ℝ)|) := by
  obtain ⟨i, _, hi⟩ := exists_max_image (univ : Finset (Fin 4))
    (fun j => (k j).natAbs) univ_nonempty
  have hsum : length k ≤ 4*(k i).natAbs := by
    calc
      length k ≤ ∑ _j : Fin 4, (k i).natAbs := sum_le_sum hi
      _ = _ := by simp
  have hlen : (length k : ℝ) ≤ 4*|(k i : ℝ)| := by
    have he : ((k i).natAbs : ℝ) = |(k i : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← he]
    exact_mod_cast hsum
  refine (Real.exp_le_exp.mpr ?_).trans (single_le_sum (fun j _ => Real.exp_nonneg _) (mem_univ i))
  nlinarith only [mul_le_mul_of_nonneg_left hlen factorDecayRate_pos.le]

/-- The full decay rate occurs in the square row, with constants preceding
reference depth and the frequency cutoff. -/
theorem factorCoefficient_square_row_le (j : ℕ) (μ ν : Fin 4) (K : Finset Offset) :
    (∑ k ∈ K, Real.exp (δ*(length k : ℝ))*‖factorCoefficient j μ ν k‖^2) ≤ 72*40000^2 := by
  have hr : δ*Real.pi = factorRadius/2 := by
    unfold factorDecayRate
    field_simp [Real.pi_ne_zero]
  have har : 4*δ ≤ (4/3)*(factorRadius/2) := by
    rw [← hr]
    nlinarith only [mul_le_mul_of_nonneg_left Real.pi_gt_three.le factorDecayRate_pos.le]
  have hi (i : Fin 4) :
      (∑ k ∈ K, Real.exp (4*δ*|(k i : ℝ)|)*‖factorCoefficient j μ ν k‖^2) ≤ 18*40000^2 :=
    sum_exp_norm_mFourierCoeff_sq_le (torusFactor j μ ν) i
      (by positivity [factorDecayRate_pos]) (half_pos factorRadius_pos) har
      (fun p => by simpa only [realLift_torusFactor] using contDiff_momentumFactor_coordinate j p i μ ν)
      (fun p n x => by simpa only [realLift_torusFactor] using
        momentumFactor_iteratedDeriv_bound j p i μ ν n x) K
  calc
    _ ≤ ∑ k ∈ K, (∑ i : Fin 4, Real.exp (4*δ*|(k i : ℝ)|))*‖factorCoefficient j μ ν k‖^2 :=
      sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (exp_length_le_sum k) (sq_nonneg _))
    _ = ∑ i : Fin 4, ∑ k ∈ K, Real.exp (4*δ*|(k i : ℝ)|)*‖factorCoefficient j μ ν k‖^2 := by
      simp only [sum_mul]; rw [sum_comm]
    _ ≤ _ := by
      calc
        _ ≤ ∑ _i : Fin 4, (18*40000^2 : ℝ) := sum_le_sum (fun i _ => hi i)
        _ = _ := by norm_num

theorem factorCoefficient_pair_moment_le (j : ℕ) (μ ν : Fin 4) (K H : Finset Offset) :
    (∑ k ∈ K, ∑ l ∈ H, ‖factorCoefficient j μ ν k‖ * ‖factorCoefficient j μ ν l‖ *
      Real.exp (δ*(length k+length l : ℝ)/8) * (pairCost k l : ℝ)^4) ≤ 10^26/δ^8 := by
  have h := weighted_pair_fourth_moment_le (factorCoefficient j μ ν) factorDecayRate_pos
    factorDecayRate_le_one (by norm_num) (factorCoefficient_square_row_le j μ ν) K H
  simp only [pairCost, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  exact h.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

attribute [local irreducible] localHistoryCoercivity in
private lemma sourceRate_div_radius_le : sourceRate / δ^8 ≤ localHistoryCoercivity 4 := by
  have hx : 0 < 1-Real.exp (-(δ/8)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
    linarith [factorDecayRate_pos]))
  have hsmall : 1-Real.exp (-(δ/8)) ≤ δ := by
    linarith only [Real.add_one_le_exp (-(δ/8)), factorDecayRate_pos]
  have hbase : δ⁻¹ ≤ 2*(1-Real.exp (-(δ/8)))⁻¹ := by
    rw [← one_div, ← one_div, mul_one_div]
    apply (div_le_div_iff₀ factorDecayRate_pos hx).mpr
    linarith [factorDecayRate_pos]
  have hdelta : (δ^8)⁻¹ ≤ energyUpper := by
    have hp := pow_le_pow_left₀ (by positivity [factorDecayRate_pos] : 0 ≤ δ⁻¹) hbase 4
    have hK : (δ⁻¹)^4 ≤ kernelBudget := by
      unfold kernelBudget exponentialVolumeBound
      norm_num only [Nat.cast_ofNat, show δ/2/4 = δ/8 by ring]
      exact hp.trans (by nlinarith only [pow_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2)
        (inv_nonneg.mpr hx.le)) 4])
    calc
      _ = ((δ⁻¹)^4)^2 := by rw [← inv_pow, ← pow_mul]
      _ ≤ kernelBudget^2 := pow_le_pow_left₀ (by positivity [factorDecayRate_pos]) hK 2
      _ ≤ _ := by unfold energyUpper wilsonReserve; linarith
  have h := (mul_le_mul_of_nonneg_left hdelta sourceRate_pos.le).trans sourceRate_mul_upper
  rw [div_eq_mul_inv]
  exact h.trans (by linarith only [localHistoryCoercivity_upper,
    SU2WilsonAveragedStability.localHistoryCoercivity_pos (by norm_num : (0:ℝ)<4)])

/-- At the fixed source rate the fourth length moment has a small absolute
budget, uniformly over arbitrary cutoffs. -/
theorem scaled_pair_moment_le (j : ℕ) (μ ν : Fin 4) (K H : Finset Offset)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ sourceRate) :
    t * (∑ k ∈ K, ∑ l ∈ H, ‖factorCoefficient j μ ν k‖ * ‖factorCoefficient j μ ν l‖ *
      Real.exp (δ*(length k+length l : ℝ)/8) * (pairCost k l : ℝ)^4) ≤ 1/(10 : ℝ)^104 := by
  calc
    _ ≤ t*(10^26/δ^8) := mul_le_mul_of_nonneg_left (factorCoefficient_pair_moment_le j μ ν K H) ht
    _ = 10^26*(t/δ^8) := by ring
    _ ≤ 10^26*localHistoryCoercivity 4 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (div_le_div_of_nonneg_right ht' (pow_nonneg factorDecayRate_pos.le _)).trans sourceRate_div_radius_le
    _ ≤ (10 : ℝ)^26*(1/10^130) := mul_le_mul_of_nonneg_left localHistoryCoercivity_upper (by norm_num)
    _ = _ := by norm_num

open WilsonBlockGauge SU2WilsonAveragedRooted SU2WilsonAveragedRegional
open SU2WilsonAveragedBlock (Field)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (Vector)

private def currentLabel {n : ℕ} (e : Link 4 (doubleIndex n)) : Link 4 (doubleIndex (doubleIndex n)) :=
  blockEdge e 0

private def retainedLabel {n : ℕ} (e : Link 4 (doubleIndex n)) : Link 4 (doubleIndex (doubleIndex n)) :=
  currentLabel (blockEdge (halfLink e) 0)

/-- A finite physical support for the pair in rooted coordinates. The extra
labels name the retained inputs to the relative link variables. -/
def physicalPairSupport {n : ℕ} (p : Plaquette 4 (doubleIndex n)) (k l : Offset) :
    Finset (Link 4 (doubleIndex (doubleIndex n))) :=
  (integerPairEdges p k l).image currentLabel ∪ (integerPairEdges p k l).image retainedLabel

private lemma label_distance_le {n : ℕ} (e : Link 4 (doubleIndex n)) :
    dist (currentLabel e) (retainedLabel e) ≤ 2 := by
  change dist (blockEdge e 0) (blockEdge (blockEdge (halfLink e) 0) 0) ≤ 2
  rw [dist_blockEdge_zero]
  have h := dist_fineLink_le e (blockEdge (halfLink e) 0)
  rw [halfLink_blockEdge, dist_self, mul_zero, zero_add] at h
  linarith

private theorem treeNetwork_currentLabel {n : ℕ} {S : Finset (Link 4 (doubleIndex n))} {r : ℝ}
    (h : TreeNetwork S r) : TreeNetwork (S.image currentLabel) (2*r) := by
  induction h with
  | empty => simpa using (TreeNetwork.empty : TreeNetwork
      (∅ : Finset (Link 4 (doubleIndex (doubleIndex n)))) 0)
  | leaf e => simpa using TreeNetwork.leaf (currentLabel e)
  | @join S T s t hS hT x y hx hy hs ht =>
    rw [image_union]
    have hj := TreeNetwork.join hs ht (currentLabel x) (currentLabel y)
      (mem_image_of_mem currentLabel hx) (mem_image_of_mem currentLabel hy)
    simpa only [currentLabel, dist_blockEdge_zero, mul_add] using hj
  | enlarge _ hst ih => exact ih.enlarge (mul_le_mul_of_nonneg_left hst (by norm_num))

private theorem treeLength_attach_retained {n : ℕ}
    {S U : Finset (Link 4 (doubleIndex n))} (hU : U ⊆ S) :
    treeLength (S.image currentLabel ∪ U.image retainedLabel) ≤ treeLength (S.image currentLabel)+2*U.card := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert e U he ih =>
    have hsub : U ⊆ S := (subset_insert _ _).trans hU
    have heS : e ∈ S := hU (mem_insert_self e U)
    let B := S.image currentLabel ∪ U.image retainedLabel
    let T := ({currentLabel e, retainedLabel e} : Finset (Link 4 (doubleIndex (doubleIndex n))))
    have hb : currentLabel e ∈ B := mem_union_left _ (mem_image_of_mem _ heS)
    have hi : ¬ Disjoint B T := not_disjoint_iff.mpr ⟨currentLabel e, hb, by simp [T]⟩
    have hT : treeLength T ≤ 2 :=
      (treeLength_le_of_network (T := T) Subset.rfl (by
        simpa only [T, singleton_union, zero_add] using TreeNetwork.join
          (.leaf (currentLabel e)) (.leaf (retainedLabel e)) (currentLabel e) (retainedLabel e)
          (by simp) (by simp))).trans (label_distance_le e)
    have hdef : S.image currentLabel ∪ (insert e U).image retainedLabel = B ∪ T := by
      ext x
      have hx : x = currentLabel e → x ∈ S.image currentLabel := fun h => h ▸ mem_image_of_mem _ heS
      simp only [T, B, image_insert, mem_union, mem_insert, mem_singleton]
      tauto
    rw [hdef, card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
    have hj := treeLength_union_le hi
    linarith only [hj, ih hsub, hT]

theorem physicalPairSupport_cost_le {n : ℕ} (p : Plaquette 4 (doubleIndex n)) (k l : Offset) :
    ((physicalPairSupport p k l).card : ℝ) + treeLength (physicalPairSupport p k l) ≤ 6*pairCost k l := by
  let E := integerPairEdges p k l
  have hcard : (physicalPairSupport p k l).card ≤ 2*pairCost k l := by
    apply (card_union_le _ _).trans
    change (E.image currentLabel).card + (E.image retainedLabel).card ≤ 2*pairCost k l
    have h₀ := card_image_le (s := E) (f := currentLabel)
    have h₁ := card_image_le (s := E) (f := retainedLabel)
    have h₂ : E.card ≤ pairCost k l := integerPairEdges_card p k l
    omega
  obtain ⟨S, hS, _, ht⟩ := integerPairEdges_network p k l
  have hbase : treeLength (E.image currentLabel) ≤ 2*(pairCost k l : ℝ) :=
    treeLength_le_of_network (image_subset_image hS) (treeNetwork_currentLabel ht)
  have htree : treeLength (physicalPairSupport p k l) ≤ 4*(pairCost k l : ℝ) := by
    have h := treeLength_attach_retained (S := E) Subset.rfl
    change treeLength (physicalPairSupport p k l) ≤ _ at h
    have hE : (E.card : ℝ) ≤ (pairCost k l : ℝ) := by
      exact_mod_cast (show E.card ≤ pairCost k l from integerPairEdges_card p k l)
    linarith only [h, hbase, hE]
  have hc : ((physicalPairSupport p k l).card : ℝ) ≤ 2*(pairCost k l : ℝ) := by exact_mod_cast hcard
  linarith only [hc, htree]

private theorem rootedChart_retained_congr {n : ℕ} (V W : Field n) (B : Tangent n)
    (e : Link 4 (doubleIndex n)) (h : V (halfLink e) = W (halfLink e)) :
    rootedChart n V B e = rootedChart n W B e := by
  obtain ⟨s, rfl⟩ := (blockIndexEquiv 4 n).surjective e
  rcases s with (l|l)|k
  · simp only [rootedChart, rootedSection, blockIndexEquiv_first,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField, SU2WilsonAssembly.ScaleTwo.chart_first,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first]
  · simp only [blockIndexEquiv_second, halfLink_blockEdge] at h
    simp only [rootedChart, rootedSection, blockIndexEquiv_second,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField, SU2WilsonAssembly.ScaleTwo.chart_second,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first, Pi.one_apply, inv_one, one_mul,
      Pi.mul_apply, h]
  · by_cases hk : IsTree k.val
    · simp only [rootedChart, rootedSection, blockIndexEquiv_unused,
        SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField, SU2WilsonAssembly.ScaleTwo.chart_unused,
        SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_tree n (1,1) _ k hk]
    · simp only [blockIndexEquiv_unused] at h
      simp only [rootedChart, rootedSection, blockIndexEquiv_unused,
        SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField, SU2WilsonAssembly.ScaleTwo.chart_unused,
        SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_cotree n (1,1) _ k hk, Pi.mul_apply,
        SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField, referenceLift]
      split_ifs
      · exact congrArg _ h
      · rfl

/-- Agreement on the declared physical labels includes agreement on the
retained inputs. The entire function of the rooted log coordinates agrees. -/
theorem pairTerm_eq_of_retained_labels (n j : ℕ) (V W : Field n)
    (p : Plaquette 4 (doubleIndex n)) (k l : Offset)
    (h : ∀ v : Link 4 n, blockEdge (blockEdge v 0) 0 ∈ physicalPairSupport p k l → V v = W v) :
    pairTerm n j V p k l = pairTerm n j W p k l := by
  funext B
  have he (e : Link 4 (doubleIndex n)) (he : e ∈ integerPairEdges p k l) :
      rootedChart n V B e = rootedChart n W B e :=
    rootedChart_retained_congr V W B e (h _ (mem_union_right _ (mem_image_of_mem _ he)))
  have hk := integerBased_depends (rootedChart n V B) (rootedChart n W B) p k
    (fun e hE => he e (mem_union_left _ hE))
  have hl := integerBased_depends (rootedChart n V B) (rootedChart n W B) p l
    (fun e hE => he e (mem_union_right _ hE))
  simp only [pairTerm, hk, hl]

private lemma physicalPairSupport_weight_le {n : ℕ} (p : Plaquette 4 (doubleIndex n)) (k l : Offset) :
    Real.exp (6*η*((physicalPairSupport p k l).card+treeLength (physicalPairSupport p k l))) ≤
      3*Real.exp (δ*(length k+length l : ℝ)/8) := by
  have hη : η ≤ δ/1024 := by
    unfold frozenSpatialRate
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hn : 0 ≤ (length k+length l : ℝ) := by positivity
  have he : (36 : ℝ)*η*(pairCost k l : ℝ) ≤ 1+δ*(length k+length l : ℝ)/8 := by
    unfold pairCost
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hη hn, hη, factorDecayRate_le_one,
      mul_nonneg factorDecayRate_pos.le hn]
  calc
    _ ≤ Real.exp (36*η*(pairCost k l : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (physicalPairSupport_cost_le p k l)
        (by positivity [frozenSpatialRate_pos] : 0 ≤ 6*η)
      linarith only [h]
    _ ≤ Real.exp (1+δ*(length k+length l : ℝ)/8) := Real.exp_le_exp.mpr he
    _ ≤ _ := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_nonneg _)

private theorem single_root_norm_le {n : ℕ} (i : RootIndex n) (A : Vector) (hA : ‖A‖ ≤ 1) :
    ‖(Pi.single i A : Tangent n)‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro x
  by_cases h : x = i
  · subst x
    simpa only [Pi.single_eq_same] using hA
  · simp [Pi.single_eq_of_ne h]

open scoped Matrix

private lemma hessian_apply_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → ℝ) (b u v : X) :
    |iteratedFDeriv ℝ 2 f b ![u,v]| ≤ ‖iteratedFDeriv ℝ 2 f b‖ * (‖u‖ * ‖v‖) := by
  simpa only [Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
    (iteratedFDeriv ℝ 2 f b).le_opNorm (fun a : Fin 2 => ![u,v] a)

/-- Every Hessian block with two unit coordinate directions is bounded by
the same supported entry envelope, uniformly in the rotation directions. -/
theorem pairTerm_hessian_entry_le (n j : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀ i, ‖B i‖ ≤ 1) (p : Plaquette 4 (doubleIndex n)) (k l : Offset)
    (i x : RootIndex n) (u v : Vector) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |iteratedFDeriv ℝ 2 (pairTerm n j V p k l) B ![Pi.single i u, Pi.single x v]| ≤
      if i ∈ pairRootSupport n p k l ∧ x ∈ pairRootSupport n p k l
      then 9*pairMajorant j p.2.1.1 p.2.1.2 k l 2 else 0 := by
  let S := pairRootSupport n p k l
  let F := pairTerm n j V p k l
  split_ifs with h
  · have hb := pairTerm_response n j V B hB p k l 2
    norm_num only [show (3 : ℝ)^2 = 9 by norm_num] at hb
    have he := hessian_apply_le F B (Pi.single i u) (Pi.single x v)
    have hm : ‖(Pi.single i u : Tangent n)‖ * ‖(Pi.single x v : Tangent n)‖ ≤ 1 := by
      simpa only [one_mul] using mul_le_mul (single_root_norm_le i u hu) (single_root_norm_le x v hv)
        (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have hmaj : 0 ≤ 9*pairMajorant j p.2.1.1 p.2.1.2 k l 2 :=
      mul_nonneg (by norm_num) (pairMajorant_nonneg j p.2.1.1 p.2.1.2 k l 2)
    exact he.trans ((mul_le_mul hb hm (by positivity) hmaj).trans_eq (mul_one _))
  · let P := WilsonConditionalThird.projectSupport n S
    have he : F = F ∘ P := by
      funext X
      apply pairTerm_depends
      intro y hy
      change y ∈ S at hy
      simp only [P, WilsonConditionalThird.projectSupport_apply, hy, ite_true]
    have hb : iteratedFDeriv ℝ 2 F B =
        (iteratedFDeriv ℝ 2 F (P B)).compContinuousLinearMap (fun _ => P) := by
      calc
        _ = iteratedFDeriv ℝ 2 (F ∘ P) B := congrArg (fun f => iteratedFDeriv ℝ 2 f B) he
        _ = _ := P.iteratedFDeriv_comp_right (pairTerm_smooth n j V p k l) B (by simp)
    have hproj (y : RootIndex n) (w : Vector) (hy : y ∉ S) :
        P (Pi.single y w) = 0 := by
      funext z
      by_cases hz : z = y
      · subst z
        simp [P, WilsonConditionalThird.projectSupport_apply, hy]
      · simp [P, WilsonConditionalThird.projectSupport_apply, Pi.single_eq_of_ne hz]
    have hzero : iteratedFDeriv ℝ 2 F B ![Pi.single i u, Pi.single x v] = 0 := by
      rw [hb, ContinuousMultilinearMap.compContinuousLinearMap_apply]
      rcases not_and_or.mp h with hi | hx
      · apply ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 2)
        exact hproj i u hi
      · apply ContinuousMultilinearMap.map_coord_zero _ (1 : Fin 2)
        exact hproj x v hx
    change |iteratedFDeriv ℝ 2 F B ![Pi.single i u, Pi.single x v]| ≤ 0
    rw [hzero, abs_zero]

/-- A bound for the sum over column roots of a pair Hessian. The weight is
applied to the entire physical dependency support of the pair. -/
def pairHessianRowEnvelope (n j : ℕ) (i : RootIndex n)
    (p : Plaquette 4 (doubleIndex n)) (k l : Offset) : ℝ :=
  if rootLink n i ∈ integerPairEdges p k l then
    Real.exp (6*η*((physicalPairSupport p k l).card+treeLength (physicalPairSupport p k l))) *
      (9*pairMajorant j p.2.1.1 p.2.1.2 k l 2*(pairRootSupport n p k l).card)
  else 0

theorem pairTerm_weighted_hessian_row_le (n j : ℕ) (V : Field n) (B : Tangent n)
    (hB : ∀ i, ‖B i‖ ≤ 1) (p : Plaquette 4 (doubleIndex n)) (k l : Offset)
    (i : RootIndex n) (u v : RootIndex n → Vector) (hu : ∀ x, ‖u x‖ ≤ 1)
    (hv : ∀ x, ‖v x‖ ≤ 1) :
    (∑ x : RootIndex n,
      Real.exp (6*η*((physicalPairSupport p k l).card+treeLength (physicalPairSupport p k l))) *
      |iteratedFDeriv ℝ 2 (pairTerm n j V p k l) B ![Pi.single i (u x), Pi.single x (v x)]|) ≤
      pairHessianRowEnvelope n j i p k l := by
  let w := Real.exp (6*η*((physicalPairSupport p k l).card+treeLength (physicalPairSupport p k l)))
  let S := pairRootSupport n p k l
  let M := 9*pairMajorant j p.2.1.1 p.2.1.2 k l 2
  have hsum := sum_le_sum (s := (univ : Finset (RootIndex n))) (fun x _ =>
    mul_le_mul_of_nonneg_left (pairTerm_hessian_entry_le n j V B hB p k l i x (u x) (v x) (hu x) (hv x))
      (show 0 ≤ w from Real.exp_nonneg _))
  change _ ≤ ∑ x : RootIndex n, w * (if i ∈ S ∧ x ∈ S then M else 0) at hsum
  refine hsum.trans_eq ?_
  unfold pairHessianRowEnvelope
  change (∑ x : RootIndex n, w * (if i ∈ S ∧ x ∈ S then M else 0)) =
      if rootLink n i ∈ integerPairEdges p k l then w*(M*S.card) else 0
  have hmem : i ∈ S ↔ rootLink n i ∈ integerPairEdges p k l := mem_pairRootSupport n p k l i
  by_cases hi : i ∈ S
  · rw [ite_eq_left (hmem.mp hi)]
    simp only [hi, true_and, ← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    ring
  · rw [ite_eq_right (fun h => hi (hmem.mpr h))]
    simp [hi]

private theorem pairHessianRowEnvelope_nonneg (n j : ℕ) (i : RootIndex n)
    (p : Plaquette 4 (doubleIndex n)) (k l : Offset) : 0 ≤ pairHessianRowEnvelope n j i p k l := by
  unfold pairHessianRowEnvelope
  split_ifs <;> positivity [pairMajorant_nonneg j p.2.1.1 p.2.1.2 k l 2]

private theorem sum_placements_le (n j : ℕ) (i : RootIndex n) (pl : Plane 4) (k l : Offset)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ x : Site 4 (doubleIndex n), t*pairHessianRowEnvelope n j i (x, pl) k l) ≤
      108*t*(‖factorCoefficient j pl.1.1 pl.1.2 k‖ * ‖factorCoefficient j pl.1.1 pl.1.2 l‖ *
        Real.exp (δ*(length k+length l : ℝ)/8) * (pairCost k l : ℝ)^4) := by
  let E := Real.exp (δ*(length k+length l : ℝ)/8)
  let L : ℝ := pairCost k l
  let M := 108*t*(‖factorCoefficient j pl.1.1 pl.1.2 k‖ * ‖factorCoefficient j pl.1.1 pl.1.2 l‖ * E * L^3)
  have hM : 0 ≤ M := by dsimp [M, E, L]; positivity
  have hw (x : Site 4 (doubleIndex n)) :
      t*pairHessianRowEnvelope n j i (x,pl) k l ≤
        M*(if rootLink n i ∈ integerPairEdges (x,pl) k l then 1 else 0) := by
    unfold pairHessianRowEnvelope
    split_ifs
    · rw [mul_one]
      have hW := physicalPairSupport_weight_le (x,pl) k l
      have hcard : ((pairRootSupport n (x,pl) k l).card : ℝ) ≤ L := by
        dsimp only [L]
        exact_mod_cast pairRootSupport_card n (x,pl) k l
      have hmaj := pairMajorant_nonneg j pl.1.1 pl.1.2 k l 2
      calc
        _ ≤ t * ((3*E) * (9*pairMajorant j pl.1.1 pl.1.2 k l 2*L)) := by gcongr
        _ = M := by dsimp [M, pairMajorant, L]; ring
    · simp
  calc
    _ ≤ ∑ x : Site 4 (doubleIndex n), M*(if rootLink n i ∈ integerPairEdges (x,pl) k l then 1 else 0) :=
      sum_le_sum (fun x _ => hw x)
    _ ≤ M*L := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (integerPair_translation_count pl k l (rootLink n i)) hM
    _ = _ := by dsimp [M, E, L]; ring

theorem sum_pairHessian_rows_le (n j : ℕ) (i : RootIndex n) (K H : Finset Offset)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ sourceRate) :
    (∑ p : Plaquette 4 (doubleIndex n), ∑ k ∈ K, ∑ l ∈ H, t*pairHessianRowEnvelope n j i p k l) ≤
      1/(10 : ℝ)^101 := by
  have hh (pl : Plane 4) :
      (∑ x : Site 4 (doubleIndex n), ∑ k ∈ K, ∑ l ∈ H, t*pairHessianRowEnvelope n j i (x,pl) k l) ≤
        108 / (10 : ℝ)^104 := by
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset (Site 4 (doubleIndex n)))) (t := H)]
    refine (sum_le_sum (fun k _ => sum_le_sum (fun l _ => sum_placements_le n j i pl k l ht))).trans ?_
    simp only [← mul_sum]
    rw [mul_assoc]
    calc
      _ ≤ 108*(1/(10 : ℝ)^104) := mul_le_mul_of_nonneg_left
        (scaled_pair_moment_le j pl.1.1 pl.1.2 K H ht ht') (by norm_num)
      _ = _ := by ring
  rw [Fintype.sum_prod_type, sum_comm]
  calc
    _ ≤ ∑ _ : Plane 4, 108/(10 : ℝ)^104 := sum_le_sum (fun pl _ => hh pl)
    _ ≤ _ := by
      simp only [sum_const, card_univ, show Fintype.card (Plane 4)=6 by decide, nsmul_eq_mul]
      norm_num

/-- The complete row is summable over the ordered integer offsets. The rate
can be the frozen source rate and is uniform before every retained field,
reference depth, root and spatial volume. -/
theorem has_full_pairHessian_row_budget (n j : ℕ) (i : RootIndex n)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ sourceRate) :
    Summable (fun a : Offset × Offset => ∑ p : Plaquette 4 (doubleIndex n),
      t * pairHessianRowEnvelope n j i p a.1 a.2) ∧
    (∑' a : Offset × Offset, ∑ p : Plaquette 4 (doubleIndex n),
      t*pairHessianRowEnvelope n j i p a.1 a.2) ≤ 1/(10 : ℝ)^101 := by
  let f (a : Offset × Offset) := ∑ p : Plaquette 4 (doubleIndex n),
    t*pairHessianRowEnvelope n j i p a.1 a.2
  have hpos (a : Offset × Offset) : 0 ≤ f a :=
    sum_nonneg (fun p _ => mul_nonneg ht (pairHessianRowEnvelope_nonneg n j i p a.1 a.2))
  have hbound (P : Finset (Offset × Offset)) : (∑ a ∈ P, f a) ≤ 1/(10 : ℝ)^101 := by
    let K := P.image Prod.fst
    let H := P.image Prod.snd
    have hsub : P ⊆ K ×ˢ H := fun a ha =>
      mem_product.mpr ⟨mem_image_of_mem Prod.fst ha, mem_image_of_mem Prod.snd ha⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hpos a)).trans ?_
    unfold f
    rw [sum_comm]
    simp only [sum_product]
    exact sum_pairHessian_rows_le n j i K H ht ht'
  exact ⟨summable_of_sum_le hpos hbound, Real.tsum_le_of_sum_le hpos hbound⟩

private theorem card_halfLink_fiber_le {n : ℕ} (e : Link 4 n) :
    (univ.filter (fun l : Link 4 (doubleIndex n) => halfLink l = e)).card ≤ 16 := by
  classical
  let parity (l : Link 4 (doubleIndex n)) (i : Fin 4) : Fin 2 :=
    ⟨(l.1 i).val % 2, Nat.mod_lt _ (by decide)⟩
  calc
    _ ≤ (univ : Finset (Fin 4 → Fin 2)).card := by
      apply card_le_card_of_injOn parity (fun _ _ => mem_univ _)
      intro l hl k hk h
      have he := (mem_filter.mp hl).2.trans ((mem_filter.mp hk).2).symm
      apply Prod.ext
      · funext i
        apply ZMod.val_injective
        have hdiv := congrArg (fun u : Link 4 n => (u.1 i).val) he
        simp only [halfLink, val_halfCoordinate] at hdiv
        have hmod := congrArg (fun u : Fin 4 → Fin 2 => (u i).val) h
        change (l.1 i).val % 2 = (k.1 i).val % 2 at hmod
        omega
      · exact congrArg (fun u : Link 4 n => u.2) he
    _ = 16 := by simp

/-- An incidence mark in the actual finest support pays for both the
current letter and all fine preimages of its retained label. -/
theorem physicalPairSupport_translation_count {n : ℕ} (pl : Plane 4) (k l : Offset)
    (v : Link 4 (doubleIndex (doubleIndex n))) :
    (∑ x : Site 4 (doubleIndex n),
      if v ∈ physicalPairSupport (x, pl) k l then (1 : ℝ) else 0) ≤ 17 * pairCost k l := by
  classical
  let F := univ.filter
    (fun e : Link 4 (doubleIndex n) => halfLink e = halfLink (halfLink v))
  let readAt (x : Site 4 (doubleIndex n)) (e : Link 4 (doubleIndex n)) : ℝ :=
    if e ∈ integerPairEdges (x, pl) k l then 1 else 0
  have hr (x e) : 0 ≤ readAt x e := by unfold readAt; split_ifs <;> norm_num
  have hrow (e) : (∑ x, readAt x e) ≤ (pairCost k l : ℝ) :=
    integerPair_translation_count pl k l e
  have hterm (x : Site 4 (doubleIndex n)) :
      (if v ∈ physicalPairSupport (x, pl) k l then (1 : ℝ) else 0) ≤
        readAt x (halfLink v) + ∑ e ∈ F, readAt x e := by
    split_ifs with hx
    · rcases mem_union.mp hx with hx | hx
      · obtain ⟨e, he, rfl⟩ := mem_image.mp hx
        have hc : readAt x (halfLink (currentLabel e)) = 1 := by
          rw [show halfLink (currentLabel e) = e from halfLink_blockEdge e 0]
          exact ite_eq_left he
        rw [hc]
        exact le_add_of_nonneg_right (sum_nonneg fun e _ => hr x e)
      · obtain ⟨e, he, hlabel⟩ := mem_image.mp hx
        have heF : e ∈ F := by
          change e ∈ univ.filter (fun e => halfLink e = halfLink (halfLink v))
          rw [← hlabel]
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          change halfLink e = halfLink (halfLink (blockEdge (blockEdge (halfLink e) 0) 0))
          rw [halfLink_blockEdge, halfLink_blockEdge]
        have he' : readAt x e = 1 := ite_eq_left he
        rw [← he']
        exact (single_le_sum (fun f _ => hr x f) heF).trans
          (le_add_of_nonneg_left (hr x _))
    · exact add_nonneg (hr x _) (sum_nonneg fun e _ => hr x e)
  have hcard : (F.card : ℝ) ≤ 16 := by
    exact_mod_cast card_halfLink_fiber_le (halfLink (halfLink v))
  calc
    _ ≤ ∑ x, (readAt x (halfLink v) + ∑ e ∈ F, readAt x e) :=
      sum_le_sum (fun x _ => hterm x)
    _ = (∑ x, readAt x (halfLink v)) + ∑ e ∈ F, ∑ x, readAt x e := by
      rw [sum_add_distrib, sum_comm]
    _ ≤ (pairCost k l : ℝ) + ∑ _e ∈ F, (pairCost k l : ℝ) :=
      add_le_add (hrow _) (sum_le_sum fun e _ => hrow e)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg (pairCost k l))]

/-- The fourth-weight absolute row for winding words of cost at least
`R`, with the mark in the actual current or retained support. -/
def guardedPairIncidence (n j : ℕ) (v : Link 4 (doubleIndex (doubleIndex n)))
    (r : ℕ) (R : ℝ) (k l : Offset) : ℝ :=
  ∑ p : Plaquette 4 (doubleIndex n),
    if v ∈ physicalPairSupport p k l ∧ R ≤ (pairCost k l : ℝ) then
      Real.exp (4 * η * ((physicalPairSupport p k l).card +
        treeLength (physicalPairSupport p k l))) * pairMajorant j p.2.1.1 p.2.1.2 k l r
    else 0

private theorem guardedPairIncidence_nonneg (n j : ℕ)
    (v : Link 4 (doubleIndex (doubleIndex n))) (r : ℕ) (R : ℝ) (k l : Offset) :
    0 ≤ guardedPairIncidence n j v r R k l := by
  unfold guardedPairIncidence
  apply sum_nonneg
  intro p _
  split_ifs <;> positivity [pairMajorant_nonneg j p.2.1.1 p.2.1.2 k l r]

theorem sum_guardedPairIncidence_le (n j : ℕ)
    (v : Link 4 (doubleIndex (doubleIndex n))) (r : ℕ) (R : ℝ) (K H : Finset Offset) :
    (∑ k ∈ K, ∑ l ∈ H, guardedPairIncidence n j v r R k l) ≤
      (102 * Real.exp (δ / 8) * pairBudget (r+1)) * Real.exp (-(δ/128) * R) := by
  let c := Real.exp (-(δ/128)*R)
  have hη : η ≤ δ/1024 := by
    unfold frozenSpatialRate
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hterm (pl : Plane 4) (k l : Offset) :
      (∑ x : Site 4 (doubleIndex n),
        if v ∈ physicalPairSupport (x, pl) k l ∧ R ≤ (pairCost k l : ℝ) then
          Real.exp (4*η*((physicalPairSupport (x, pl) k l).card +
            treeLength (physicalPairSupport (x, pl) k l))) *
            pairMajorant j pl.1.1 pl.1.2 k l r else 0) ≤
      17*c*(Real.exp (δ/32 * (pairCost k l : ℝ)) *
        pairMajorant j pl.1.1 pl.1.2 k l (r+1)) := by
    let w := Real.exp (δ/32 * (pairCost k l : ℝ)) * pairMajorant j pl.1.1 pl.1.2 k l r
    have hw : 0 ≤ w :=
      mul_nonneg (Real.exp_nonneg _) (pairMajorant_nonneg j pl.1.1 pl.1.2 k l r)
    have hpoint (x : Site 4 (doubleIndex n)) :
        (if v ∈ physicalPairSupport (x, pl) k l ∧ R ≤ (pairCost k l : ℝ) then
          Real.exp (4*η*((physicalPairSupport (x, pl) k l).card +
            treeLength (physicalPairSupport (x, pl) k l))) *
            pairMajorant j pl.1.1 pl.1.2 k l r else 0) ≤
        (c*w) * (if v ∈ physicalPairSupport (x, pl) k l then 1 else 0) := by
      split_ifs with h hv
      · rw [mul_one]
        have hS := physicalPairSupport_cost_le (x, pl) k l
        have hW :
            4*η*((physicalPairSupport (x, pl) k l).card +
              treeLength (physicalPairSupport (x, pl) k l)) ≤
              -(δ/128)*R + δ/32 * (pairCost k l : ℝ) := by
          have hcost := mul_le_mul_of_nonneg_left hS
            (by positivity [frozenSpatialRate_pos] : 0 ≤ 4*η)
          nlinarith only [hcost,
            mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (pairCost k l)),
            mul_le_mul_of_nonneg_left h.2 (by positivity [factorDecayRate_pos] : 0 ≤ δ/128)]
        dsimp only [c,w]
        rw [← mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hW) (pairMajorant_nonneg ..)
      · exact (hv h.1).elim
      · simpa using mul_nonneg (show 0 ≤ c from Real.exp_nonneg _) hw
      · simp
    calc
      _ ≤ ∑ x : Site 4 (doubleIndex n),
          (c*w) * (if v ∈ physicalPairSupport (x, pl) k l then 1 else 0) :=
        sum_le_sum fun x _ => hpoint x
      _ ≤ (c*w) * (17 * pairCost k l) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (physicalPairSupport_translation_count pl k l v)
          (mul_nonneg (Real.exp_nonneg _) hw)
      _ = _ := by simp only [w, pairMajorant, pow_succ]; ring
  have hplane (pl : Plane 4) :
      (∑ k ∈ K, ∑ l ∈ H, 17*c*(Real.exp (δ/32 * (pairCost k l : ℝ)) *
        pairMajorant j pl.1.1 pl.1.2 k l (r+1))) ≤
      17*c*(Real.exp (δ/8)*pairBudget (r+1)) := by
    simp only [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by dsimp [c]; positivity)
    simpa only [show 4*(δ/128) = δ/32 by ring] using
      @pairMajorant_weighted_wide j pl.1.1 pl.1.2 K H (r+1) (δ/128) le_rfl
  unfold guardedPairIncidence
  simp_rw [Fintype.sum_prod_type, sum_comm (s := (univ : Finset (Site 4 (doubleIndex n))))]
  simp_rw [sum_comm (s := H) (t := (univ : Finset (Plane 4)))]
  rw [sum_comm (s := K) (t := (univ : Finset (Plane 4)))]
  calc
    _ ≤ ∑ _pl : Plane 4, 17*c*(Real.exp (δ/8)*pairBudget (r+1)) := by
      exact sum_le_sum (fun pl _ =>
        (sum_le_sum (fun k _ => sum_le_sum (fun l _ => hterm pl k l))).trans (hplane pl))
    _ = _ := by
      simp only [sum_const, card_univ, show Fintype.card (Plane 4) = 6 by decide,
        nsmul_eq_mul]
      dsimp [c]
      ring

/-- The complete integer series has the same far-support estimate, with
the supremum over field values already taken in each word majorant. -/
theorem has_full_guardedPairIncidence_budget (n j : ℕ)
    (v : Link 4 (doubleIndex (doubleIndex n))) (r : ℕ) (R : ℝ) :
    Summable (fun q : Offset × Offset => guardedPairIncidence n j v r R q.1 q.2) ∧
    (∑' q : Offset × Offset, guardedPairIncidence n j v r R q.1 q.2) ≤
      (102 * Real.exp (δ / 8) * pairBudget (r+1)) * Real.exp (-(δ/128) * R) := by
  let f (q : Offset × Offset) := guardedPairIncidence n j v r R q.1 q.2
  have hpos (q : Offset × Offset) : 0 ≤ f q := guardedPairIncidence_nonneg n j v r R q.1 q.2
  have hbound (P : Finset (Offset × Offset)) :
      (∑ q ∈ P, f q) ≤ (102 * Real.exp (δ / 8) * pairBudget (r+1)) * Real.exp (-(δ/128) * R) := by
    let K := P.image Prod.fst
    let H := P.image Prod.snd
    have hsub : P ⊆ K ×ˢ H := fun q hq =>
      mem_product.mpr ⟨mem_image_of_mem Prod.fst hq, mem_image_of_mem Prod.snd hq⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hpos q)).trans ?_
    unfold f
    rw [sum_product]
    exact sum_guardedPairIncidence_le n j v r R K H
  exact ⟨summable_of_sum_le hpos hbound, Real.tsum_le_of_sum_le hpos hbound⟩

end Mettapedia.QuantumTheory.YangMills.WilsonWindingSupportBudget
