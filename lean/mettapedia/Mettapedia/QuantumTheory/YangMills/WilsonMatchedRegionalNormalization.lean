/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonReferenceTruncation
import Mettapedia.QuantumTheory.YangMills.WilsonRegionalNormalization
import Mettapedia.Analysis.HilbertQuadraticElimination

/-!
# Matched Wilson regional normalizers with a selected source

Positivity of the truncated square is preserved for arbitrary selected
plaquettes. Together with its volume-independent Wilson upper bound this
allows the same cutoff to be used in the reference and in a positive source.
The regional likelihood comparison is for the full normalized reference,
with its infinite paths, against the finite-path law on the same variables.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Finset MeasureTheory
open scoped Classical Quaternion InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonMatchedRegionalNormalization
open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAveragedBlock (Field)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential potential_bounds)
open WilsonKineticReference (wilsonReserve wilsonReserve_pos)
open WilsonKineticResponse (energyUpper energyUpper_pos sourceRate sourceRate_mul_upper)
open WilsonKineticWinding WilsonReferenceTruncation
open WilsonKineticWindingSources (integerEnergyUpper_le localHistoryCoercivity_four_le_radius)
open Mettapedia.Analysis.ExponentialLattice (length)

/-- A selected positive reference with the same cutoff in each square. -/
def selectedTruncatedEnergy {n : ℕ} (j : ℕ) (K : Finset Frequency)
    (T : Finset (Plaquette 4 n)) (U : Field n) : ℝ :=
  ∑p∈T,truncatedEnergyTerm j K U p

@[simp] lemma selectedTruncatedEnergy_univ {n : ℕ} (j : ℕ) (K : Finset Frequency) (U : Field n) :
    selectedTruncatedEnergy j K univ U=truncatedEnergy j K U := rfl

lemma truncatedEnergyTerm_nonneg {n : ℕ} (j : ℕ) (K : Finset Frequency) (U : Field n)
    (p : Plaquette 4 n) : 0≤truncatedEnergyTerm j K U p := by
  unfold truncatedEnergyTerm
  positivity [wilsonReserve_pos, (potential_bounds (holonomy (fun i=>U (linkAt p i)))).1]

@[fun_prop] lemma continuous_selectedTruncatedEnergy {n : ℕ} (j : ℕ) (K : Finset Frequency)
    (T : Finset (Plaquette 4 n)) : Continuous (selectedTruncatedEnergy j K T) := by
  unfold selectedTruncatedEnergy truncatedEnergyTerm
  apply continuous_finsetSum
  intro p _
  apply Continuous.add
  · exact (potential.continuous.comp (by unfold holonomy;fun_prop)).const_mul _
  · exact (((continuous_truncatedRow j K p false).norm.pow 2).add
      ((continuous_truncatedRow j K p true).norm.pow 2)).const_mul _

private lemma truncatedRow_plane_sq_le {n : ℕ} (j : ℕ) (K : Finset Frequency)
    (U : Field n) (p : Plane 4) (b : Bool) :
    (∑x : Site 4 n,‖truncatedRow j K U (x,p) b‖^2)≤2*coefficientBudget^2*planeAction U p := by
  have hr : (∑k∈K,rowVector j U p b k)=WithLp.toLp 2 (fun x=>truncatedRow j K U (x,p) b) := by
    let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Site 4 n=>ℍ)
    apply E.injective
    rw [map_sum]
    funext x
    simp only [Finset.sum_apply,E,PiLp.continuousLinearEquiv_apply,rowVector,truncatedRow,term]
  have hnorm : ‖∑k∈K,rowVector j U p b k‖≤coefficientBudget*Real.sqrt (2*planeAction U p) := by
    calc
      _≤∑k∈K,‖rowVector j U p b k‖ := norm_sum_le _ _
      _≤∑k∈K,‖factorCoefficient j p.1.1 p.1.2 k‖*Real.sqrt (2*planeAction U p) :=
        sum_le_sum (fun k _=>norm_rowVector_le j U p b k)
      _≤_ := by
        rw [←sum_mul]
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact ((summable_factorCoefficient j p.1.1 p.1.2).norm.sum_le_tsum K
          (fun _ _=>norm_nonneg _)).trans (tsum_factorCoefficient_norm_le _ _ _)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [hr,PiLp.norm_sq_eq_of_L2,mul_pow,Real.sq_sqrt (by positivity [planeAction_nonneg U p])] at hs
  simpa only [PiLp.toLp_apply,mul_left_comm,mul_assoc] using hs

/-- A cutoff does not increase the required Wilson majorant, uniformly in
the set of retained frequencies and in the selected source anchors. -/
theorem selectedTruncatedEnergy_upper {n : ℕ} (j : ℕ) (K : Finset Frequency)
    (T : Finset (Plaquette 4 n)) (U : Field n) :
    selectedTruncatedEnergy j K T U≤energyUpper*SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  have hp (p : Plane 4) : (∑x : Site 4 n,truncatedEnergyTerm j K U (x,p))≤
      integerEnergyUpper*planeAction U p := by
    simp only [truncatedEnergyTerm,sum_add_distrib,←mul_sum]
    have h0 := truncatedRow_plane_sq_le j K U p false
    have h1 := truncatedRow_plane_sq_le j K U p true
    unfold integerEnergyUpper planeAction
    unfold planeAction at h0 h1
    linarith only [h0,h1]
  have hfull : truncatedEnergy j K U ≤ integerEnergyUpper*SU2WilsonAssembly.ScaleTwo.totalAction n U := by
    unfold truncatedEnergy
    rw [Fintype.sum_prod_type,sum_comm,SU2WilsonAssembly.ScaleTwo.totalAction_apply,Fintype.sum_prod_type]
    conv_rhs => rw [sum_comm,mul_sum]
    exact sum_le_sum (fun p _=>hp p)
  have hsubset : selectedTruncatedEnergy j K T U≤truncatedEnergy j K U :=
    sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun p _ _=>truncatedEnergyTerm_nonneg j K U p)
  exact hsubset.trans (hfull.trans (mul_le_mul_of_nonneg_right integerEnergyUpper_le
    (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg n U)))

open SU2WilsonAveragedStability (localHistoryRadius)

/-- The fixed source rate leaves at least half of the bare Wilson reserve
even in the finite-path reference. -/
theorem reference_source_half_reserve : sourceRate*energyUpper≤wilsonReserve/2 :=
  sourceRate_mul_upper.trans ((div_le_div_of_nonneg_right localHistoryCoercivity_four_le_radius
    (by norm_num)).trans (by norm_num [localHistoryRadius,wilsonReserve]))

open SU2WilsonAveragedRooted (RootConfig rootedSection)
open SU2WilsonAveragedPaths (mean norm_mean_le)
open SU2WilsonAveragedClassical (relativeKernelCost relativeKernelCost_ge)
open SU2WilsonAveragedKernel (abs_pairing_le)
open SU2HaarLaplace (coordinatePotential)
open WilsonRegionalNormalization (cost cost_lower lowerRate lowerRate_pos)

/-- The truncated marked cost retains a global counting reserve around
the actual retained field. The source can mark any set of plaquettes. -/
theorem truncated_marked_cost_lower (n j k : ℕ) (K : Finset Frequency)
    {β β' s t : ℝ} (hβ : 0≤β) (hβ' : β/2≤β') (hcal : 4*β'≤s)
    (ht : 0≤t) (htmax : t≤sourceRate) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (u : RootConfig n) :
    let E : C(Field (doubleIndex n),ℝ) := ⟨truncatedEnergy j K,continuous_truncatedEnergy j K⟩
    β*(lowerRate/4)*coordinatePotential u ≤
      cost β' s E V u-t*β'*selectedTruncatedEnergy k K T (rootedSection n V u) := by
  intro E
  let U := rootedSection n V u
  have hB : 0≤β' := by linarith
  have hs : 0≤s := by linarith
  have hbase := cost_lower hB hcal E (truncatedEnergy_lower j K) V u
  have hdebit : t*selectedTruncatedEnergy k K T U≤E U/2 := by
    have h := mul_le_mul_of_nonneg_left (selectedTruncatedEnergy_upper k K T U) ht
    have hA := SU2WilsonAssembly.ScaleTwo.totalAction_nonneg (doubleIndex n) U
    have hh := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right htmax energyUpper_pos.le).trans reference_source_half_reserve) hA
    have hlow : wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤E U :=
      truncatedEnergy_lower j K U
    nlinarith only [h,hh,hlow]
  have hk : 0≤∑l : Link 4 n,relativeKernelCost s (mean U l) (V l) := by
    apply sum_nonneg
    intro l _
    exact (mul_nonneg hs (sub_nonneg.mpr ((le_abs_self _).trans (abs_pairing_le _ _)))).trans
      (relativeKernelCost_ge hs (norm_mean_le U l) (V l))
  have hP : 0≤coordinatePotential u := sum_nonneg (fun i _=>(potential_bounds (u i)).1)
  change β'*lowerRate*coordinatePotential u≤
    β'*E U+∑l : Link 4 n,relativeKernelCost s (mean U l) (V l) at hbase
  change _≤β'*E U+ (∑l : Link 4 n,relativeKernelCost s (mean U l) (V l))-
    t*β'*selectedTruncatedEnergy k K T U
  nlinarith only [hbase,hk,mul_le_mul_of_nonneg_left hdebit hB,
    mul_le_mul_of_nonneg_right hβ' (mul_nonneg lowerRate_pos.le hP)]

private lemma truncatedEnergyTerm_tail {n : ℕ} (j : ℕ) (K : Finset Frequency)
    (U : Field n) (p : Plaquette 4 n) :
    integerEnergyTerm j U p-truncatedEnergyTerm j K U p=
      ∑b : Bool,∑'q,tailPair j K U p b q := by
  simp only [integerEnergyTerm,truncatedEnergyTerm,Fintype.sum_bool,tsum_tailPair]
  ring

/-- The finite-path comparison costs only roots which can change. It is
uniform in a selected set of source anchors, including the full set. -/
theorem selected_regional_tail_increment {n : ℕ} (j : ℕ) (K : Finset Frequency) (N : ℕ)
    (hK : ∀k,k∉K→N≤length k) (T : Finset (Plaquette 4 n)) (U W : Field n)
    (S : Finset (Link 4 n)) (hUW : ∀e,e∉S→U e=W e) :
    |(integerEnergy j T U-selectedTruncatedEnergy j K T U)-
      (integerEnergy j T W-selectedTruncatedEnergy j K T W)|≤
      tailBudget*Real.exp (-tailRate*(N:ℝ))*S.card := by
  have ht (p : Plaquette 4 n) (b : Bool) :
      (∑'q,tailPair j K U p b q)-(∑'q,tailPair j K W p b q)=
        ∑'q,(tailPair j K U p b q-tailPair j K W p b q) :=
    ((summable_tailPair j K U p b).tsum_sub (summable_tailPair j K W p b)).symm
  simp only [integerEnergy,selectedTruncatedEnergy,←sum_sub_distrib,truncatedEnergyTerm_tail]
  calc
    _ ≤ ∑p∈T,∑b : Bool,∑'q,|tailPair j K U p b q-tailPair j K W p b q| := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro p _
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro b _
      rw [ht]
      have h := norm_tsum_le_tsum_norm (((summable_tailPair j K U p b).sub (summable_tailPair j K W p b)).norm)
      exact h
    _ ≤ ∑p : Plaquette 4 n,∑b : Bool,∑'q,|tailPair j K U p b q-tailPair j K W p b q| :=
      sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _=>
        sum_nonneg (fun _ _=>tsum_nonneg (fun _=>abs_nonneg _)))
    _ ≤ _ := by
      rw [Fintype.sum_prod_type,sum_comm]
      have hp (pl : Plane 4) :
          (∑x : Site 4 n,∑b : Bool,∑'q,|tailPair j K U (x,pl) b q-tailPair j K W (x,pl) b q|)≤
          2*(planeTailConstant*coefficientBudget^2*Real.exp (-tailRate*(N:ℝ))*S.card) := by
        rw [sum_comm]
        have hh:=sum_le_sum (s:=univ) (fun b _=>plane_tail_increment j K N hK U W S hUW pl b)
        simpa only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat] using hh
      have hh:=sum_le_sum (s:=univ) (fun pl _=>hp pl)
      have hc : Fintype.card (Plane 4)=6:=by decide
      simp only [sum_const,card_univ,hc,nsmul_eq_mul,Nat.cast_ofNat] at hh
      apply hh.trans_eq
      unfold tailBudget
      ring

section ReferenceLaws

open WilsonReferenceBoundaryLocality (conditionalEnergy conditionalWeight ratio_le_of_energy_oscillation boltzmann)
open WilsonWeightComparison (ratio)

/-- The declared reference including the inserted source. Its outgoing
kernel has exactly the same width and normalization as at zero source. -/
def markedReferenceCost (n j k : ℕ) (β s t : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (Link 4 (doubleIndex n)))
    (ξ : Field (doubleIndex n)) : C(S → SU2,ℝ) :=
  conditionalEnergy n j β s V S ξ-⟨fun u=>t*β*integerEnergy k T (Function.updateFinset ξ S u),
    ((continuous_integerEnergy k T).comp (WilsonPinnedIntegral.continuous_updateFinset ξ S)).const_mul _⟩

lemma marked_reference_weight_eq (n j k : ℕ) (β s t : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (Link 4 (doubleIndex n)))
    (ξ : Field (doubleIndex n)) (u : S → SU2) :
    boltzmann 1 (markedReferenceCost n j k β s t V T S ξ) u=
      conditionalWeight n j β s V S ξ u*
        Real.exp (t*β*integerEnergy k T (Function.updateFinset ξ S u)) := by
  let A := conditionalEnergy n j β s V S ξ u
  let Q := t*β*integerEnergy k T (Function.updateFinset ξ S u)
  change Real.exp (-(1:ℝ)*(A-Q))=Real.exp (-(1:ℝ)*A)*Real.exp Q
  rw [←Real.exp_add]
  congr 1
  ring

/-- Both reference energies are truncated before squaring the integer rows. -/
def truncatedMarkedReferenceCost (n j k : ℕ) (K : Finset Frequency) (β s t : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (S : Finset (Link 4 (doubleIndex n)))
    (ξ : Field (doubleIndex n)) : C(S → SU2,ℝ) :=
  truncatedConditionalEnergy n j K β s V S ξ-
    ⟨fun u=>t*β*selectedTruncatedEnergy k K T (Function.updateFinset ξ S u),
      ((continuous_selectedTruncatedEnergy k K T).comp
        (WilsonPinnedIntegral.continuous_updateFinset ξ S)).const_mul _⟩

theorem marked_reference_cutoff_oscillation (n j k : ℕ) {β t : ℝ} (hβ : 0≤β) (ht : 0≤t)
    (s : ℝ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (S : Finset (Link 4 (doubleIndex n))) (ξ : Field (doubleIndex n)) (u v : S → SU2) :
    let F := markedReferenceCost n j k β s t V T S ξ
    let G := truncatedMarkedReferenceCost n j k (frequencyCube (cutoff β)) β s t V T S ξ
    |(F u-F v)-(G u-G v)|≤(1+t)*(S.card:ℝ) := by
  intro F G
  let N := cutoff β
  let K := frequencyCube N
  let U (x : S → SU2) := Function.updateFinset ξ S x
  let B := tailBudget*Real.exp (-tailRate*(N:ℝ))*S.card
  have hc := conditional_oscillation n j K N (fun _ hk=>length_ge_of_not_mem_cube hk)
    hβ s V S ξ u v
  have hs := selected_regional_tail_increment k K N (fun _ hk=>length_ge_of_not_mem_cube hk)
    T (U u) (U v) S (by intro e he;simp only [U,Function.updateFinset,dite_eq_right he])
  let Q (x : S → SU2) := integerEnergy k T (U x)-selectedTruncatedEnergy k K T (U x)
  let H := conditionalEnergy n j β s V S ξ u-conditionalEnergy n j β s V S ξ v-
    truncatedConditionalEnergy n j K β s V S ξ u+truncatedConditionalEnergy n j K β s V S ξ v
  have hH : |H|≤β*B := hc
  have hQ : |Q u-Q v|≤B := hs
  have he : (F u-F v)-(G u-G v)=H-(t*β)*(Q u-Q v) := by
    simp only [F,G,H,Q,U,K,N,markedReferenceCost,truncatedMarkedReferenceCost,ContinuousMap.sub_apply,
      ContinuousMap.coe_mk]
    ring
  rw [he]
  have hB : β*B≤(S.card:ℝ) := by
    dsimp only [B,N]
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (cutoff_payment hβ) (Nat.cast_nonneg _)).trans_eq (one_mul _)
  calc
    _ ≤ |H|+|(t*β)*(Q u-Q v)| := abs_sub _ _
    _ ≤ β*B+(t*β)*B := by
      rw [abs_mul,abs_of_nonneg (mul_nonneg ht hβ)]
      exact add_le_add hH (mul_le_mul_of_nonneg_left hQ (mul_nonneg ht hβ))
    _ = (1+t)*(β*B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)

/-- Pointwise likelihood for the exact source-inserted reference law, relative
to its finite-path comparison. Both conditioning denominators are retained. -/
theorem marked_reference_ratio_cutoff (n j k : ℕ) {β t : ℝ} (hβ : 0≤β) (ht : 0≤t)
    (s : ℝ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (S : Finset (Link 4 (doubleIndex n))) (ξ : Field (doubleIndex n)) (u : S → SU2) :
    let F := markedReferenceCost n j k β s t V T S ξ
    let G := truncatedMarkedReferenceCost n j k (frequencyCube (cutoff β)) β s t V T S ξ
    ratio volume (boltzmann 1 G) (boltzmann 1 F) (fun v=>WilsonReferenceBoundaryLocality.boltzmann_pos 1 G v) u≤
      Real.exp ((1+t)*(S.card:ℝ)) := by
  intro F G
  have h (x y : S → SU2) : |F x-F y-G x+G y|≤(1+t)*(S.card:ℝ) := by
    rw [show F x-F y-G x+G y=(F x-F y)-(G x-G y) by ring]
    exact marked_reference_cutoff_oscillation n j k hβ ht s V T S ξ x y
  simpa only [one_mul] using ratio_le_of_energy_oscillation volume F G (β:=1) (by norm_num) h u

end ReferenceLaws

section RegionalIncrement

/-- The part of the complete based row whose ordered words read the link
mask. An integer connector counts even when its end face misses the mask. -/
def readingIntegerRow {n : ℕ} (j : ℕ) (D : Finset (Link 4 n)) (U : Field n)
    (p : Plaquette 4 n) (b : Bool) : ℍ :=
  ∑' k, if ∃ e ∈ D, e ∈ integerBasedEdges p k then term j U p b k else 0

/-- Restricting the integer paths bounds the row square by the selected
coefficient mass times the corresponding weighted endpoint curvature. -/
theorem integerRow_select_sq_le {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool)
    (J : Set Frequency) :
    let a := fun k => ‖factorCoefficient j p.2.1.1 p.2.1.2 k‖
    let P := fun k => SU2WilsonAssembly.ScaleTwo.plaquetteAction (p.1 + residue n k, p.2) U
    ‖∑' k, J.indicator (term j U p b) k‖ ^ 2 ≤
      (∑' k, J.indicator a k) * (2 * (∑' k, J.indicator (fun k => a k * P k) k)) := by
  intro a P
  let w := J.indicator a
  let c := J.indicator (realCoefficient j p.2.1.1 p.2.1.2 b)
  let v := fun k => WilsonKineticCompletion.chord (integerBased U p k)
  have hw (k : Frequency) : 0 ≤ w k := by
    by_cases hk : k ∈ J <;> simp [w, a, hk]
  have hc (k : Frequency) : |c k| ≤ w k := by
    by_cases hk : k ∈ J
    · simpa only [c, w, Set.indicator_of_mem hk] using
        abs_realCoefficient_le j p.2.1.1 p.2.1.2 b k
    · simp [c, w, hk]
  have hv (k : Frequency) : ‖v k‖ ≤ 2 := norm_chord_le_two _
  have hs : Summable w := ((summable_factorCoefficient j p.2.1.1 p.2.1.2).norm).indicator J
  have hs₂ : Summable (fun k => w k * ‖v k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hw k) (sq_nonneg _))
      (fun k => mul_le_mul_of_nonneg_left (show ‖v k‖ ^ 2 ≤ 4 by
        nlinarith only [hv k, norm_nonneg (v k)]) (hw k)) (hs.mul_right 4)
  have ht : Summable (fun k => c k • v k) := by
    apply Summable.of_norm_bounded (hs.mul_right 2)
    intro k
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hc k) (hv k) (norm_nonneg _) (hw k)
  have h := le_of_tendsto_of_tendsto' (ht.hasSum.norm.pow 2) (Filter.Tendsto.mul hs.hasSum hs₂.hasSum)
    (fun K : Finset Frequency => by
      have hn : ‖∑ k ∈ K, c k • v k‖ ≤ ∑ k ∈ K, w k * ‖v k‖ := by
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro k _
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hc k) (norm_nonneg _)
      have hcs := sum_mul_sq_le_sq_mul_sq K (fun k => Real.sqrt (w k))
        (fun k => Real.sqrt (w k) * ‖v k‖)
      simp only [mul_pow, Real.sq_sqrt (hw _), ← mul_assoc, Real.mul_self_sqrt (hw _)] at hcs
      exact ((sq_le_sq₀ (norm_nonneg _) (sum_nonneg (fun k _ =>
        mul_nonneg (hw k) (norm_nonneg _)))).mpr hn).trans hcs)
  have hterm (k : Frequency) : c k • v k = J.indicator (term j U p b) k := by
    by_cases hk : k ∈ J <;> simp [c, v, hk, term]
  have hmass (k : Frequency) : w k * ‖v k‖ ^ 2 = 2 * J.indicator (fun k => a k * P k) k := by
    rw [show ‖v k‖ ^ 2 = 2 * P k by
      simpa only [v, P, SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply] using
        norm_chord_integerBased_sq U p k]
    by_cases hk : k ∈ J <;> simp [w, hk, mul_left_comm]
  simp_rw [hterm, hmass, tsum_mul_left] at h
  exact h

/-- Avoiding words have a common value when the two fields agree off the
link mask. The formula includes all windings without a frequency cutoff. -/
theorem integerRow_sub_eq_readingIntegerRow_sub {n : ℕ} (j : ℕ)
    (D : Finset (Link 4 n)) (U W : Field n) (hUW : ∀ l ∉ D, U l = W l)
    (p : Plaquette 4 n) (b : Bool) :
    integerRow j U p b - integerRow j W p b =
      readingIntegerRow j D U p b - readingIntegerRow j D W p b := by
  have hr (V : Field n) : Summable (fun k : Frequency =>
      if ∃ e ∈ D, e ∈ integerBasedEdges p k then term j V p b k else 0) := by
    apply Summable.of_norm_bounded ((summable_factorCoefficient j p.2.1.1 p.2.1.2).norm.mul_left 2)
    intro k
    split_ifs
    · exact norm_integerTerm_le j V p b k
    · simp
  have hf (V : Field n) : Summable (term j V p b) := summable_integerRow j V p b
  change (∑' k, term j U p b k) - (∑' k, term j W p b k) = _
  rw [← (hf U).tsum_sub (hf W)]
  unfold readingIntegerRow
  rw [← (hr U).tsum_sub (hr W)]
  apply tsum_congr
  intro k
  by_cases hk : ∃ e ∈ D, e ∈ integerBasedEdges p k
  · simp only [ite_eq_left hk]
  · have he : integerBased U p k = integerBased W p k :=
      integerBased_depends U W p k (fun e he => hUW e (fun h => hk ⟨e, h, he⟩))
    simp only [ite_eq_right hk, term, he, sub_self]

private lemma scaled_cross_le {X : Type*} [NormedAddCommGroup X] (z x : X)
    {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) :
    2 * (‖z‖ * ‖x‖) ≤ ε * (‖x‖ ^ 2 / u) + ε⁻¹ * (u * ‖z‖ ^ 2) := by
  apply sub_nonneg.mp
  calc
    0 ≤ (ε * ‖x‖ - u * ‖z‖) ^ 2 / (ε * u) :=
      div_nonneg (sq_nonneg _) (mul_pos hε hu).le
    _ = ε * (‖x‖ ^ 2 / u) + ε⁻¹ * (u * ‖z‖ ^ 2) - 2 * (‖z‖ * ‖x‖) := by
      field_simp [hu.ne', hε.ne']
      ring

/-- Split the square of a full winding row at two profiles with common
holds. A small coefficient in the lower bound is charged to the changed
row, with its reciprocal confined to the shared row. -/
theorem integerRow_square_increment_bounds {n : ℕ} (j : ℕ)
    (D : Finset (Link 4 n)) (U W : Field n) (hUW : ∀ l ∉ D, U l = W l)
    (p : Plaquette 4 n) (b : Bool) {u ε : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) (hε : 0 < ε) :
    let X := readingIntegerRow j D U p b
    let Y := readingIntegerRow j D W p b
    let Z := integerRow j W p b - Y;
    -(ε * (‖X‖ ^ 2 / u) + 2 * (‖Y‖ ^ 2 / u) + (1 + ε⁻¹) * (u * ‖Z‖ ^ 2)) ≤
      ‖integerRow j U p b‖ ^ 2 - ‖integerRow j W p b‖ ^ 2 ∧
    ‖integerRow j U p b‖ ^ 2 - ‖integerRow j W p b‖ ^ 2 ≤
      2 * (‖X‖ ^ 2 / u) + ‖Y‖ ^ 2 / u + 2 * (u * ‖Z‖ ^ 2) := by
  intro X Y Z
  have hU : integerRow j U p b = Z + X := by
    dsimp only [Z, X, Y]
    have h := integerRow_sub_eq_readingIntegerRow_sub j D U W hUW p b
    calc
      _ = (integerRow j U p b - integerRow j W p b) + integerRow j W p b := by abel
      _ = _ := by rw [h]; abel
  have hW : integerRow j W p b = Z + Y := (sub_add_cancel _ _).symm
  have hXle : ‖X‖ ^ 2 ≤ ‖X‖ ^ 2 / u :=
    (le_div_iff₀ hu).mpr (mul_le_of_le_one_right (sq_nonneg _) hu₁)
  have hYle : ‖Y‖ ^ 2 ≤ ‖Y‖ ^ 2 / u :=
    (le_div_iff₀ hu).mpr (mul_le_of_le_one_right (sq_nonneg _) hu₁)
  have hx := abs_real_inner_le_norm Z X
  have hy := abs_real_inner_le_norm Z Y
  have hxl := (neg_abs_le (⟪Z, X⟫_ℝ)).trans' (neg_le_neg hx)
  have hyl := (neg_abs_le (⟪Z, Y⟫_ℝ)).trans' (neg_le_neg hy)
  have hxu := (le_abs_self (⟪Z, X⟫_ℝ)).trans hx
  have hyu := (le_abs_self (⟪Z, Y⟫_ℝ)).trans hy
  have hxe := scaled_cross_le Z X hu hε
  have hx1 := scaled_cross_le Z X hu zero_lt_one
  have hy1 := scaled_cross_le Z Y hu zero_lt_one
  simp only [one_mul, inv_one] at hx1 hy1
  rw [hU, hW, norm_add_sq_real, norm_add_sq_real]
  constructor
  · nlinarith only [sq_nonneg ‖X‖, hYle, hxl, hyu, hxe, hy1]
  · nlinarith only [sq_nonneg ‖Y‖, hXle, hxu, hyl, hx1, hy1]

end RegionalIncrement

section Quadratic

open Mettapedia.Analysis.HilbertQuadraticElimination (residual exists_shift)

/-- When both quadratic normalizers use the same stationary shift, the
leading score depends only on the pinned data. `extra` can carry arbitrary
signed current-field rows, in particular the outgoing penalty and the
common source. The older row is eliminated exactly by projection. -/
theorem pinned_schur_score_eq {X Y Z R : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup R] [InnerProductSpace ℝ R]
    (old : Y →ₗ[ℝ] R) (cur : X →ₗ[ℝ] R) (pins : X →ₗ[ℝ] Z)
    (extra : X →ₗ[ℝ] (X →ₗ[ℝ] ℝ))
    (d x y : X) (m a : Y) (hm : old m= -old.range.starProjection (cur d))
    (hstat : ∀ u v,pins u=0 → ⟪cur u+old v,cur d+old m⟫_ℝ+extra u d=0)
    (hxy : pins x=pins y) :
    ⟪cur x+old a,cur d+old m⟫_ℝ+extra x d=
      ⟪residual old (cur y),residual old (cur d)⟫_ℝ+extra y d := by
  obtain ⟨b,hb⟩ := exists_shift old (cur y)
  have hs := hstat (x-y) (a-b) (by rw [map_sub,hxy,sub_self])
  simp only [map_sub,sub_add_sub_comm,inner_sub_left,LinearMap.sub_apply] at hs
  have hd : cur d+old m=residual old (cur d) := by
    rw [hm,Mettapedia.Analysis.HilbertQuadraticElimination.residual,sub_eq_add_neg]
  have he : cur y+old b=residual old (cur y) := by
    rw [hb,Mettapedia.Analysis.HilbertQuadraticElimination.residual,sub_eq_add_neg]
  rw [←hd,←he]
  linarith only [hs]

end Quadratic

end Mettapedia.QuantumTheory.YangMills.WilsonMatchedRegionalNormalization
