import Mettapedia.QuantumTheory.YangMills.WilsonWindingEnergyAllocation
import Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingSources
import Mettapedia.QuantumTheory.YangMills.WilsonRegionalMinimum

/-!
# Local erasure of complete winding sources

All SU(2) fields, retained fields and exteriors are allowed. The complete
integer connector load of `WilsonWindingEnergyAllocation` is compared at two
fields by charging physical link displacement, with constant
`moveBudget = 512*integerEnergyUpper`, independent of volume and reference
index. Erasing only a declared rooted patch controls that displacement by
its existing local Wilson/kernel witness cost. At the unchanged source rate,

  sigma*beta*sum_i |E(U)-E(erase_i U)|
    <= 3*sigma*beta*sum_i load_i(U) + 10^(-9)*sum_i localCost_i(U).

Disjointness is unnecessary here; it is required for the existing allocation
of the common-field loads. Separate erased comparison fields do not share
an assumed reference field or a transported source bound.

`haar_local_bad_source_comparison` tempers only the declared local positive
cost. It retains the remote vacuum, all connector loads, an arbitrary
nonnegative interaction factor and the SAME uncut full-Haar reference
partition over the declared coordinates. The bad-cell price is
`exp(-beta*theta^2*card(B)/32)` and half the local cost remains.
`haar_generated_local_bad_source_comparison` keeps the actual generated
prefix through a literal positive correction factor. The Wilson consumer
uses every finite original prefix, width `4*betaStart` at every step and
`betaStart/2 <= beta <= betaStart`; its source and reference indices are
independent of prefix length. The raw source's exterior-dependent baseline
is factored exactly and never discarded.

The global comparison lemmas are weaker supporting consequences; they do
not replace local reference-normalizer payment. A completed kinetic
reference satisfies their Wilson-reserve hypothesis; an arbitrary generated
Hamiltonian has NOT been proved to satisfy it. The displayed local
comparison ratio and generated remainder are unpaid. No selected-cardinality
source entropy, generated-form preservation, connected interface bound or
signed effective-Hessian reserve is claimed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Quaternion Topology InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonRegionalSourceErasure
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonAveragedBlock
open SU2WilsonAveragedPaths SU2WilsonAveragedCurvature
open WilsonWindingEnergyAllocation WilsonKineticReference WilsonKineticWinding
open SU2WilsonAveragedRooted SU2WilsonAveragedRegional
open WilsonRegionalMinimum

/-- Physical displacement, with both fields in the same link frame. -/
def linkMove {n : ℕ} (U W : Field n) (e : Link 4 n) : ℝ := potential (W e*(U e)⁻¹)

lemma linkMove_nonneg {n : ℕ} (U W : Field n) (e : Link 4 n) : 0≤ linkMove U W e :=
  (potential_bounds _).1

lemma chordDistance_sq (u v : SU2) : chordDistance u v^2=2*potential (u*v⁻¹) := by
  have h:=chordDistance_mul_right u v v⁻¹
  simp only [mul_inv_cancel] at h
  rw [←h]
  exact norm_quaternion_sub_one_sq _

lemma holonomy_distance (v w : Fin 4→ SU2) :
    chordDistance (holonomy v) (holonomy w)≤ ∑i,chordDistance (v i) (w i) := by
  let q:=SU2WilsonAveragedCurvature.oriented (fun i=>quaternion (v i))
  let r:=SU2WilsonAveragedCurvature.oriented (fun i=>quaternion (w i))
  have hq (i : Fin 4) : ‖q i‖≤1 := by
    fin_cases i <;> simp [q,SU2WilsonAveragedCurvature.oriented,norm_quaternion]
  have hr (i : Fin 4) : ‖r i‖≤1 := by
    fin_cases i <;> simp [r,SU2WilsonAveragedCurvature.oriented,norm_quaternion]
  have h:=SU2WilsonAveragedCurvature.norm_product4_sub_le q r hq hr
  have hp (a : Fin 4→ SU2) : SU2WilsonAveragedCurvature.product4
      (SU2WilsonAveragedCurvature.oriented (fun i=>quaternion (a i)))=quaternion (holonomy a) := by
    change quaternion (a 0)*quaternion (a 1)*star (quaternion (a 2))*star (quaternion (a 3))=_
    simp only [holonomy,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star]
  have hd (i : Fin 4) : ‖q i-r i‖=chordDistance (v i) (w i) := by
    fin_cases i
    · rfl
    · rfl
    · change ‖star (quaternion (v 2))-star (quaternion (w 2))‖=‖quaternion (v 2)-quaternion (w 2)‖
      rw [←star_sub,norm_star]
    · change ‖star (quaternion (v 3))-star (quaternion (w 3))‖=‖quaternion (v 3)-quaternion (w 3)‖
      rw [←star_sub,norm_star]
  change ‖quaternion (holonomy v)-quaternion (holonomy w)‖≤ _
  have hpq : SU2WilsonAveragedCurvature.product4 q=quaternion (holonomy v) := hp v
  have hpr : SU2WilsonAveragedCurvature.product4 r=quaternion (holonomy w) := hp w
  rw [hpq,hpr] at h
  simpa only [hd] using h

lemma plaquette_move {n : ℕ} (U W : Field n) (p : Plaquette 4 n) :
    action W p≤2*action U p+8*(∑e∈support p,linkMove U W e) := by
  let v : Fin 4→ SU2:=fun i=>U (linkAt p i)
  let w : Fin 4→ SU2:=fun i=>W (linkAt p i)
  have hh:=holonomy_distance w v
  have hs : (∑i : Fin 4,chordDistance (w i) (v i))^2≤
      4*∑i : Fin 4,chordDistance (w i) (v i)^2 := by
    simp only [Fin.sum_univ_four]
    nlinarith only [sq_nonneg (chordDistance (w 0) (v 0)-chordDistance (w 1) (v 1)),
      sq_nonneg (chordDistance (w 0) (v 0)-chordDistance (w 2) (v 2)),
      sq_nonneg (chordDistance (w 0) (v 0)-chordDistance (w 3) (v 3)),
      sq_nonneg (chordDistance (w 1) (v 1)-chordDistance (w 2) (v 2)),
      sq_nonneg (chordDistance (w 1) (v 1)-chordDistance (w 3) (v 3)),
      sq_nonneg (chordDistance (w 2) (v 2)-chordDistance (w 3) (v 3))]
  have htri:=norm_add_le (quaternion (holonomy w)-quaternion (holonomy v)) (quaternion (holonomy v)-1)
  have he : (quaternion (holonomy w)-quaternion (holonomy v))+(quaternion (holonomy v)-1)=quaternion (holonomy w)-1 := by abel
  rw [he] at htri
  have ha:=norm_quaternion_sub_one_sq (holonomy w)
  have hb:=norm_quaternion_sub_one_sq (holonomy v)
  have hd : (∑e∈support p,linkMove U W e)=∑i : Fin 4,linkMove U W (linkAt p i) := by
    exact sum_image (fun i _ k _ h=>linkAt_injective p h)
  rw [hd]
  have heq : (∑i : Fin 4,chordDistance (w i) (v i)^2)=2*∑i : Fin 4,linkMove U W (linkAt p i) := by
    simp only [chordDistance_sq,w,v,linkMove,mul_sum]
  rw [heq] at hs
  have hh0 : 0≤ chordDistance (holonomy w) (holonomy v):=norm_nonneg _
  have hsum0 : 0≤ ∑i : Fin 4,chordDistance (w i) (v i):=sum_nonneg (fun _ _=>norm_nonneg _)
  have hsq:=mul_self_le_mul_self hh0 hh
  change potential (holonomy w)≤2*potential (holonomy v)+8*_
  have hc : 0≤‖quaternion (holonomy v)-1‖:=norm_nonneg _
  dsimp only [chordDistance] at hh0 hh hsq hs
  have htsq:=mul_self_le_mul_self (norm_nonneg _) htri
  nlinarith only [htsq,ha,hb,hs,hsq,sq_nonneg
    (‖quaternion (holonomy w)-quaternion (holonomy v)‖-‖quaternion (holonomy v)-1‖)]

def plaquetteMove {n : ℕ} (U W : Field n) (p : Plaquette 4 n) : ℝ := ∑e∈support p,linkMove U W e
lemma plaquetteMove_nonneg {n : ℕ} (U W : Field n) (p : Plaquette 4 n) : 0≤ plaquetteMove U W p :=
  sum_nonneg (fun e _=>linkMove_nonneg U W e)

def endpointMove {n : ℕ} (j : ℕ) (U W : Field n) (p : Plaquette 4 n) (k h : Frequency) : ℝ :=
  ‖factorCoefficient j p.2.1.1 p.2.1.2 k‖*‖factorCoefficient j p.2.1.1 p.2.1.2 h‖*
    (plaquetteMove U W (p.1+residue n k,p.2)+plaquetteMove U W (p.1+residue n h,p.2))
lemma endpointMove_nonneg {n : ℕ} (j : ℕ) (U W : Field n) (p : Plaquette 4 n) (k h : Frequency) :
    0≤ endpointMove j U W p k h := by
  unfold endpointMove
  exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (add_nonneg (plaquetteMove_nonneg U W _) (plaquetteMove_nonneg U W _))

lemma pairEnergy_comparison {n : ℕ} (j : ℕ) (U W : Field n) (p : Plaquette 4 n) (k h : Frequency) :
    pairEnergy j W p k h≤2*pairEnergy j U p k h+8*endpointMove j U W p k h := by
  have ha:=plaquette_move U W (p.1+residue n k,p.2)
  have hb:=plaquette_move U W (p.1+residue n h,p.2)
  have hh:=mul_le_mul_of_nonneg_left (add_le_add ha hb)
    (show 0≤‖factorCoefficient j p.2.1.1 p.2.1.2 k‖*‖factorCoefficient j p.2.1.1 p.2.1.2 h‖ from
      mul_nonneg (norm_nonneg _) (norm_nonneg _))
  unfold pairEnergy endpointMove plaquetteMove
  nlinarith only [hh]

def displacement {n : ℕ} (U W : Field n) : ℝ := ∑e,linkMove U W e
lemma displacement_nonneg {n : ℕ} (U W : Field n) : 0≤ displacement U W :=
  sum_nonneg (fun e _=>linkMove_nonneg U W e)

lemma plaquetteMove_sum_le {n : ℕ} (U W : Field n) :
    (∑p : Plaquette 4 n,plaquetteMove U W p)≤64*displacement U W := by
  have he (p : Plaquette 4 n) : plaquetteMove U W p=∑i : Fin 4,linkMove U W (linkAt p i) :=
    sum_image (fun i _ k _ h=>linkAt_injective p h)
  simp only [he]
  rw [sum_comm]
  calc
    _≤ ∑i : Fin 4,(4*4:ℝ)*(∑e,linkMove U W e) :=
      sum_le_sum (fun i _=>sum_linkAt_weight_le _ (fun e=>linkMove_nonneg U W e) i)
    _=_ := by simp [displacement];ring

lemma finiteCoefficient_norm_le (j : ℕ) (μ ν : Fin 4) (K : Finset Frequency) :
    (∑k∈K,‖factorCoefficient j μ ν k‖)≤ coefficientBudget := by
  exact ((summable_factorCoefficient j μ ν).norm.sum_le_tsum K (fun _ _=>norm_nonneg _)).trans
    (tsum_factorCoefficient_norm_le j μ ν)

def globalMove {n : ℕ} (j : ℕ) (K : Finset Frequency) (U W : Field n) : ℝ :=
  wilsonReserve*(∑p,plaquetteMove U W p)+(∑p,∑k∈K,∑h∈K,endpointMove j U W p k h)

lemma plaquetteMove_sum_shift {n : ℕ} (U W : Field n) (pl : Plane 4) (k : Frequency) :
    (∑x : Site 4 n,plaquetteMove U W (x+residue n k,pl))=∑x : Site 4 n,plaquetteMove U W (x,pl) :=
  Equiv.sum_comp (Equiv.addRight (residue n k)) (fun x=>plaquetteMove U W (x,pl))

lemma plane_endpointMove {n : ℕ} (j : ℕ) (K : Finset Frequency) (U W : Field n) (pl : Plane 4) :
    (∑x : Site 4 n,∑k∈K,∑h∈K,endpointMove j U W (x,pl) k h)=
      2*(∑k∈K,∑h∈K,‖factorCoefficient j pl.1.1 pl.1.2 k‖*
        ‖factorCoefficient j pl.1.1 pl.1.2 h‖)*
        (∑x : Site 4 n,plaquetteMove U W (x,pl)) := by
  calc
    _=∑k∈K,∑h∈K,∑x : Site 4 n,endpointMove j U W (x,pl) k h := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [sum_comm]
    _=∑k∈K,∑h∈K,(‖factorCoefficient j pl.1.1 pl.1.2 k‖*
        ‖factorCoefficient j pl.1.1 pl.1.2 h‖)*(2*(∑x : Site 4 n,plaquetteMove U W (x,pl))) := by
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro h _
      simp only [endpointMove,←mul_sum,sum_add_distrib,plaquetteMove_sum_shift]
      ring
    _=_ := by simp only [←sum_mul];ring

lemma globalMove_le {n : ℕ} (j : ℕ) (K : Finset Frequency) (U W : Field n) :
    globalMove j K U W≤64*integerEnergyUpper*displacement U W := by
  have hp : (∑p : Plaquette 4 n,∑k∈K,∑h∈K,endpointMove j U W p k h)≤
      2*coefficientBudget^2*(∑p : Plaquette 4 n,plaquetteMove U W p) := by
    rw [Fintype.sum_prod_type]
    rw [show (∑p : Plaquette 4 n,plaquetteMove U W p)=
      ∑pl : Plane 4,∑x : Site 4 n,plaquetteMove U W (x,pl) by rw [Fintype.sum_prod_type,sum_comm],mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro pl _
    have he : (∑k∈K,∑h∈K,‖factorCoefficient j pl.1.1 pl.1.2 k‖*‖factorCoefficient j pl.1.1 pl.1.2 h‖)=
        (∑k∈K,‖factorCoefficient j pl.1.1 pl.1.2 k‖)^2 := by
      rw [pow_two,sum_mul]
      apply sum_congr rfl
      intro k _
      rw [mul_sum]
    rw [plane_endpointMove,he]
    have hc:=sq_le_sq₀ (sum_nonneg (fun k _=>norm_nonneg _)) coefficientBudget_pos.le |>.mpr
      (finiteCoefficient_norm_le j pl.1.1 pl.1.2 K)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤2))
      (sum_nonneg (fun x _=>plaquetteMove_nonneg U W (x,pl)))
  have hh:=mul_le_mul_of_nonneg_left (plaquetteMove_sum_le U W) integerEnergyUpper_pos.le
  unfold globalMove integerEnergyUpper at *
  nlinarith only [hp,hh]

private lemma ite_comparison (P : Prop) [Decidable P] {a b c : ℝ} (hc : 0≤ c) (h : a≤2*b+8*c) :
    (if P then a else 0)≤2*(if P then b else 0)+8*c := by
  split_ifs <;> linarith only [h,hc]

lemma finiteEnergy_comparison {n : ℕ} (j : ℕ) (K : Finset Frequency)
    (T : Finset (Plaquette 4 n)) (S : Finset (Link 4 n)) (U W : Field n) :
    finiteEnergy j K T S W≤2*finiteEnergy j K T S U+8*globalMove j K U W := by
  have hw : (∑p∈T,if touches S (support p) then action W p else 0)≤
      2*(∑p∈T,if touches S (support p) then action U p else 0)+
        8*(∑p : Plaquette 4 n,plaquetteMove U W p) := by
    have h:=sum_le_sum (fun p (_ : p∈T)=>ite_comparison (touches S (support p))
      (plaquetteMove_nonneg U W p) (plaquette_move U W p))
    simp only [sum_add_distrib,←mul_sum] at h
    have hh : (∑p∈T,plaquetteMove U W p)≤ ∑p : Plaquette 4 n,plaquetteMove U W p :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _=>plaquetteMove_nonneg U W p)
    linarith only [h,hh]
  have hp : (∑p∈T,∑k∈K,∑h∈K,
        if touches S (WilsonConditionalWinding.integerPairEdges p k h) then pairEnergy j W p k h else 0)≤
      2*(∑p∈T,∑k∈K,∑h∈K,
        if touches S (WilsonConditionalWinding.integerPairEdges p k h) then pairEnergy j U p k h else 0)+
      8*(∑p : Plaquette 4 n,∑k∈K,∑h∈K,endpointMove j U W p k h) := by
    have hh:=sum_le_sum (fun p (_ : p∈T)=>sum_le_sum (fun k (_ : k∈K)=>sum_le_sum (fun h (_ : h∈K)=>
      ite_comparison (touches S (WilsonConditionalWinding.integerPairEdges p k h))
        (endpointMove_nonneg j U W p k h) (pairEnergy_comparison j U W p k h))))
    simp only [sum_add_distrib,←mul_sum] at hh
    have he : (∑p∈T,∑k∈K,∑h∈K,endpointMove j U W p k h)≤
        ∑p : Plaquette 4 n,∑k∈K,∑h∈K,endpointMove j U W p k h :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _=>sum_nonneg (fun k _=>sum_nonneg
        (fun h _=>endpointMove_nonneg j U W p k h)))
    linarith only [hh,he]
  have hh:=mul_le_mul_of_nonneg_left hw wilsonReserve_pos.le
  unfold finiteEnergy globalMove
  nlinarith only [hh,hp]

def moveBudget : ℝ := 512*integerEnergyUpper
lemma moveBudget_nonneg : 0≤ moveBudget := by unfold moveBudget;positivity [integerEnergyUpper_pos]

/-- Two arbitrary group fields. No regularity or rooted-coordinate bound. -/
lemma regionalEnergy_comparison {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    (S : Finset (Link 4 n)) (U W : Field n) :
    regionalEnergy j T S W≤2*regionalEnergy j T S U+moveBudget*displacement U W := by
  apply le_of_tendsto_of_tendsto' (finiteEnergy_tendsto j T S W)
    (((finiteEnergy_tendsto j T S U).const_mul 2).add tendsto_const_nhds)
  intro K
  have h:=finiteEnergy_comparison j K T S U W
  have hh:=mul_le_mul_of_nonneg_left (globalMove_le j K U W) (by norm_num : (0:ℝ)≤8)
  unfold moveBudget
  nlinarith only [h,hh]

lemma regional_load_nanobudget {n : ℕ} {κ : Type*} [DecidableEq κ]
    (I : Finset κ) (S : κ→ Finset (Link 4 n)) (hdis : (I : Set κ).PairwiseDisjoint S)
    (j : ℕ) (T : κ→ Finset (Plaquette 4 n)) (U : Field n) :
    WilsonKineticResponse.sourceRate*(∑i∈I,regionalEnergy j (T i) (S i) U)≤
      (1/1000000000:ℝ)*SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  have hm : (∑i∈I,regionalEnergy j (T i) (S i) U)≤ ∑i∈I,regionalEnergy j univ (S i) U :=
    sum_le_sum (fun i _=>regionalEnergy_mono j (subset_univ _) (S i) U)
  have hc := (mul_le_mul_of_nonneg_left allocationBudget_le_hessian
    WilsonKineticResponse.sourceRate_pos.le).trans WilsonWindingRegionalPayment.frozen_rate_hessian_nanobudget
  have hh:=mul_le_mul_of_nonneg_left (hm.trans (regional_allocation I S hdis j univ U))
    WilsonKineticResponse.sourceRate_pos.le
  have ha:=mul_le_mul_of_nonneg_right hc (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg n U)
  nlinarith only [hh,ha]

/-- The comparison fields' loads are replaced by explicit link motion. -/
theorem source_family_displacement {n : ℕ} {κ : Type*} [DecidableEq κ]
    (I : Finset κ) (S : κ→ Finset (Link 4 n)) (hdis : (I : Set κ).PairwiseDisjoint S)
    (j : ℕ) (T : κ→ Finset (Plaquette 4 n)) (U : Field n) (W : κ→ Field n)
    (heq : ∀i∈I,∀e,e∉S i→ U e=W i e) :
    WilsonKineticResponse.sourceRate*(∑i∈I,|integerEnergy j (T i) U-integerEnergy j (T i) (W i)|)≤
      (3/1000000000:ℝ)*SU2WilsonAssembly.ScaleTwo.totalAction n U+
        WilsonKineticResponse.sourceRate*moveBudget*(∑i∈I,displacement U (W i)) := by
  have h:=mul_le_mul_of_nonneg_left (sum_le_sum (fun i hi=>source_delta j (T i) U (W i) (S i) (heq i hi)))
    WilsonKineticResponse.sourceRate_pos.le
  have hm:=mul_le_mul_of_nonneg_left (sum_le_sum (fun i (_ : i∈I)=>regionalEnergy_comparison j (T i) (S i) U (W i)))
    WilsonKineticResponse.sourceRate_pos.le
  have ha:=regional_load_nanobudget I S hdis j T U
  simp only [sum_add_distrib,←mul_sum] at h hm
  nlinarith only [h,hm,ha]

/-- Local loads remain explicit. Disjointness is needed only when allocating them. -/
theorem source_family_local_displacement {n : ℕ} {κ : Type*}
    (I : Finset κ) (S : κ→ Finset (Link 4 n))
    (j : ℕ) (T : κ→ Finset (Plaquette 4 n)) (U : Field n) (W : κ→ Field n)
    (heq : ∀i∈I,∀e,e∉S i→ U e=W i e) :
    WilsonKineticResponse.sourceRate*(∑i∈I,|integerEnergy j (T i) U-integerEnergy j (T i) (W i)|)≤
      3*WilsonKineticResponse.sourceRate*(∑i∈I,regionalEnergy j (T i) (S i) U)+
        WilsonKineticResponse.sourceRate*moveBudget*(∑i∈I,displacement U (W i)) := by
  have h:=mul_le_mul_of_nonneg_left (sum_le_sum (fun i hi=>source_delta j (T i) U (W i) (S i) (heq i hi)))
    WilsonKineticResponse.sourceRate_pos.le
  have hm:=mul_le_mul_of_nonneg_left (sum_le_sum (fun i (_ : i∈I)=>regionalEnergy_comparison j (T i) (S i) U (W i)))
    WilsonKineticResponse.sourceRate_pos.le
  simp only [sum_add_distrib,←mul_sum] at h hm
  nlinarith only [h,hm]

@[fun_prop] lemma continuous_regionalEnergy {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    (S : Finset (Link 4 n)) : Continuous (regionalEnergy j T S) := by
  have ha (p : Plaquette 4 n) : Continuous (fun U : Field n=>action U p) :=
    potential.continuous.comp (by unfold holonomy;fun_prop)
  have hp (p : Plaquette 4 n) : Continuous (fun U : Field n=>∑'q : Frequency×Frequency,
      if touches S (WilsonConditionalWinding.integerPairEdges p q.1 q.2) then pairEnergy j U p q.1 q.2 else 0) := by
    apply continuous_tsum (u:=fun q : Frequency×Frequency=>
      4*(‖factorCoefficient j p.2.1.1 p.2.1.2 q.1‖*‖factorCoefficient j p.2.1.1 p.2.1.2 q.2‖))
    · intro q
      split_ifs
      · unfold pairEnergy
        exact continuous_const.mul ((ha _).add (ha _))
      · exact continuous_const
    · have hc:=(summable_factorCoefficient j p.2.1.1 p.2.1.2).norm
      exact (hc.mul_of_nonneg hc (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)).mul_left 4
    · intro q U
      split_ifs
      · rw [Real.norm_eq_abs,abs_of_nonneg (pairEnergy_nonneg j U p q.1 q.2)]
        simpa only [mul_assoc] using pairEnergy_le_four j U p q.1 q.2
      · simp only [norm_zero]
        positivity
  unfold regionalEnergy
  apply Continuous.add
  · apply continuous_const.mul
    apply continuous_finsetSum
    intro p _
    split_ifs
    · exact ha p
    · exact continuous_const
  · exact continuous_finsetSum _ (fun p _=>hp p)

lemma frozen_rate_move : WilsonKineticResponse.sourceRate*moveBudget≤32/(10:ℝ)^130 := by
  have hE:=mul_le_mul_of_nonneg_left WilsonKineticWindingSources.integerEnergyUpper_le
    WilsonKineticResponse.sourceRate_pos.le
  have hh:=mul_le_mul_of_nonneg_left (hE.trans WilsonKineticResponse.sourceRate_mul_upper)
    (by norm_num : (0:ℝ)≤512)
  have hc:=mul_le_mul_of_nonneg_left WilsonKineticCalibration.localHistoryCoercivity_upper
    (by norm_num : (0:ℝ)≤32)
  unfold moveBudget
  nlinarith only [hh,hc]

lemma frozen_rate_move_local : WilsonKineticResponse.sourceRate*moveBudget*25231360≤(1:ℝ)/1000000000 := by
  have h:=mul_le_mul_of_nonneg_right frozen_rate_move (by norm_num : (0:ℝ)≤25231360)
  norm_num at h ⊢
  linarith only [h]

open SU2WilsonAveragedHaarFrames SU2WilsonAveragedSmallFieldHessian

lemma displacement_rooted (n : ℕ) (V : Field n) (u v : RootConfig n) :
    displacement (rootedSection n V u) (rootedSection n V v)=∑r,potential (v r*(u r)⁻¹) := by
  have hcancel (a b c : SU2) : potential ((a*c)*(b*c)⁻¹)=potential (a*b⁻¹) := by
    congr 1
    group
  have hzero : SU2WilsonBlockIntegration.potential (1:SU2)=0 := by
    simp [Thermal.potential_eq,scalar_eq_quaternion_re,quaternion_one]
  have he (e : Link 4 (doubleIndex n)) :
      linkMove (rootedSection n V u) (rootedSection n V v) e=
        rootedAmplitude n (fun r=>potential (v r*(u r)⁻¹)) e := by
    unfold linkMove
    rw [rootedSection_eq_extendNoise,rootedSection_eq_extendNoise]
    simp only [Pi.mul_apply,hcancel]
    obtain ⟨x,rfl⟩:=(blockIndexEquiv 4 n).surjective e
    rcases x with (k|k)|k
    all_goals simp only [extendNoise_index,rootedAmplitude,Equiv.symm_apply_apply]
    all_goals first | rfl | (split_ifs <;> simp_all) | simp [hzero]
  unfold displacement
  simp_rw [he]
  exact WilsonConditionalCenter.rootedAmplitude_sum n _

/-- Erase only the declared independent coordinates. All other fields are retained. -/
def erase {n : ℕ} (S : Finset (RootIndex n)) (u : RootConfig n) : RootConfig n :=
  fun r=>if r∈S then 1 else u r

lemma erase_eq_off {n : ℕ} (S : Finset (RootIndex n)) (u : RootConfig n) (r : RootIndex n)
    (hr : r∉S) : u r=erase S u r := by simp [erase,hr]

lemma displacement_erase (n : ℕ) (V : Field n) (S : Finset (RootIndex n)) (u : RootConfig n) :
    displacement (rootedSection n V u) (rootedSection n V (erase S u))=∑r∈S,potential (u r) := by
  rw [displacement_rooted]
  have hzero : SU2WilsonBlockIntegration.potential (1:SU2)=0 := by
    simp [Thermal.potential_eq,scalar_eq_quaternion_re,quaternion_one]
  have hinv (v : SU2) : potential v⁻¹=potential v := by
    simp only [Thermal.potential_eq,scalar_eq_quaternion_re,
      SU2WilsonAveragedLinearization.quaternion_inv_star,Quaternion.re_star]
  calc
    _=∑r : RootIndex n,if r∈S then potential (u r) else 0 := by
      apply sum_congr rfl
      intro r _
      by_cases hr : r∈S
      · simp only [erase,ite_eq_left hr,one_mul,hinv]
      · simp only [erase,ite_eq_right hr,mul_inv_cancel]
        exact hzero
    _=_ := by simp

/-- Arbitrary retained field and arbitrary exterior. Erasure is used only as a source comparator. -/
theorem rooted_source_erasure_family {n : ℕ} {κ : Type*} [DecidableEq κ]
    (I : Finset κ) (S : κ→ Finset (RootIndex n)) (hdis : (I : Set κ).PairwiseDisjoint S)
    (j : ℕ) (T : κ→ Finset (Plaquette 4 (doubleIndex n))) (V : Field n) (u : RootConfig n) :
    WilsonKineticResponse.sourceRate*(∑i∈I,
      |integerEnergy j (T i) (rootedSection n V u)-integerEnergy j (T i) (rootedSection n V (erase (S i) u))|)≤
        (3/1000000000:ℝ)*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (rootedSection n V u)+
          WilsonKineticResponse.sourceRate*moveBudget*(∑i∈I,∑r∈S i,potential (u r)) := by
  have h:=source_family_displacement I (fun i=>(S i).image (rootLink n))
    (rootLink_pairwiseDisjoint I S hdis) j T (rootedSection n V u)
    (fun i=>rootedSection n V (erase (S i) u))
    (fun i _=>rootedSection_agree_off V (S i) u (erase (S i) u) (erase_eq_off (S i) u))
  simpa only [displacement_erase] using h

/-- Local source erasure, before allocating the physical path loads. The field and exterior are arbitrary. -/
theorem rooted_source_erasure_local {n : ℕ} {κ : Type*}
    (I : Finset κ) (S : κ→ Finset (RootIndex n))
    (j : ℕ) (T : κ→ Finset (Plaquette 4 (doubleIndex n))) (V : Field n) (u : RootConfig n)
    {β α : ℝ} (hβ : 0≤β) (hα : 4≤α) (B : κ→ Finset (Site 4 (doubleIndex n))) :
    WilsonKineticResponse.sourceRate*β*(∑i∈I,
      |integerEnergy j (T i) (rootedSection n V u)-integerEnergy j (T i) (rootedSection n V (erase (S i) u))|)≤
        3*WilsonKineticResponse.sourceRate*β*(∑i∈I,
          regionalEnergy j (T i) ((S i).image (rootLink n)) (rootedSection n V u))+
          (1/1000000000:ℝ)*(∑i∈I,WilsonRegionalLocalCost.localCost β α V (S i) (B i) u) := by
  have hh:=source_family_local_displacement I (fun i=>(S i).image (rootLink n))
    j T (rootedSection n V u) (fun i=>rootedSection n V (erase (S i) u))
    (fun i _=>rootedSection_agree_off V (S i) u (erase (S i) u) (erase_eq_off (S i) u))
  simp only [displacement_erase] at hh
  have h:=mul_le_mul_of_nonneg_left hh hβ
  have hc:=sum_le_sum (fun i (_ : i∈I)=>WilsonRegionalLocalCost.localCost_coercive hβ hα V (S i) (B i) u)
  simp only [←mul_sum] at hc
  have hm:=mul_le_mul_of_nonneg_left hc (mul_nonneg WilsonKineticResponse.sourceRate_pos.le moveBudget_nonneg)
  have hcost : 0≤ ∑i∈I,WilsonRegionalLocalCost.localCost β α V (S i) (B i) u :=
    sum_nonneg (fun i _=>WilsonRegionalLocalCost.localCost_nonneg hβ (by linarith only [hα]) V (S i) (B i) u)
  have hr:=mul_le_mul_of_nonneg_right frozen_rate_move_local hcost
  nlinarith only [h,hm,hr]

lemma erased_mass_family {n : ℕ} {κ : Type*} [DecidableEq κ]
    (I : Finset κ) (S : κ→ Finset (RootIndex n)) (hdis : (I : Set κ).PairwiseDisjoint S)
    (u : RootConfig n) : (∑i∈I,∑r∈S i,potential (u r))≤ SU2HaarLaplace.coordinatePotential u := by
  rw [←sum_biUnion hdis]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun r _ _=>(potential_bounds _).1)

open SU2WilsonAveragedClassical WilsonRegionalNormalization
abbrev primitiveCost (n : ℕ) (β s : ℝ) (V : Field n) (u : RootConfig n) : ℝ :=
  cost β s (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V u

lemma primitiveCost_action_lower (n : ℕ) {β s : ℝ} (hs : 0≤ s) (V : Field n) (u : RootConfig n) :
    β*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (rootedSection n V u)≤ primitiveCost n β s V u := by
  apply le_add_of_nonneg_right
  exact sum_nonneg (fun l _=>(mul_nonneg hs (softGap_nonneg V _ l)).trans
    (relativeKernelCost_ge hs (norm_mean_le _ _) _))

lemma primitiveCost_nonneg (n : ℕ) {β s : ℝ} (hβ : 0≤β) (hs : 0≤ s) (V : Field n) (u : RootConfig n) :
    0≤ primitiveCost n β s V u :=
  (mul_nonneg hβ (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ _)).trans
    (primitiveCost_action_lower n hs V u)

lemma frozen_rate_move_global : WilsonKineticResponse.sourceRate*moveBudget*65544≤(1:ℝ)/1000000000 := by
  have h:=mul_le_mul_of_nonneg_right frozen_rate_move (by norm_num : (0:ℝ)≤65544)
  norm_num at h ⊢
  linarith only [h]

/-- All-group source erasure spends one fraction of the actual primitive cost, shared by all regions. -/
theorem source_erasure_primitive_family {n : ℕ} {κ : Type*} [DecidableEq κ]
    (I : Finset κ) (S : κ→ Finset (RootIndex n)) (hdis : (I : Set κ).PairwiseDisjoint S)
    (j : ℕ) (T : κ→ Finset (Plaquette 4 (doubleIndex n))) (V : Field n) (u : RootConfig n)
    {β s : ℝ} (hβ : 0≤β) (hs : 4*β≤ s) :
    WilsonKineticResponse.sourceRate*β*(∑i∈I,
      |integerEnergy j (T i) (rootedSection n V u)-integerEnergy j (T i) (rootedSection n V (erase (S i) u))|)≤
        (4/1000000000:ℝ)*primitiveCost n β s V u := by
  have hs0 : 0≤ s:=by linarith only [hβ,hs]
  have h:=mul_le_mul_of_nonneg_left (rooted_source_erasure_family I S hdis j T V u) hβ
  have hm:=mul_le_mul_of_nonneg_left (erased_mass_family I S hdis u) hβ
  have hc:=WilsonWindingHaarIncrement.wilson_cost_lower n hβ hs V u
  have hm' : β*(∑i∈I,∑r∈S i,potential (u r))≤65544*primitiveCost n β s V u := by
    nlinarith only [hm,hc]
  have hd:=mul_le_mul_of_nonneg_left hm' (mul_nonneg WilsonKineticResponse.sourceRate_pos.le moveBudget_nonneg)
  have hr:=mul_le_mul_of_nonneg_right frozen_rate_move_global (primitiveCost_nonneg n hβ hs0 V u)
  have ha:=primitiveCost_action_lower n (β:=β) hs0 V u
  have hc0:=primitiveCost_nonneg n hβ hs0 V u
  nlinarith only [h,hd,hr,ha,hc0]

lemma reserve_primitive_le_cost (n : ℕ) {β s : ℝ} (hβ : 0≤β) (hs : 0≤ s)
    (E : C(Field (doubleIndex n),ℝ))
    (hE : ∀U,wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤ E U)
    (V : Field n) (u : RootConfig n) : wilsonReserve*primitiveCost n β s V u≤ cost β s E V u := by
  have he:=mul_le_mul_of_nonneg_left (hE (rootedSection n V u)) hβ
  have hk : 0≤ ∑l : Link 4 n,relativeKernelCost s (mean (rootedSection n V u) l) (V l) :=
    sum_nonneg (fun l _=>(mul_nonneg hs (softGap_nonneg V _ l)).trans
      (relativeKernelCost_ge hs (norm_mean_le _ _) _))
  have hw : wilsonReserve≤1 := by norm_num [wilsonReserve]
  have hmul:=mul_le_mul_of_nonneg_right hw hk
  unfold primitiveCost cost
  nlinarith only [he,hmul]

/-- A positive kinetic reference with the Wilson reserve suffices. No generated prior is identified by this premise. -/
theorem source_erasure_cost_family {n : ℕ} {κ : Type*} [DecidableEq κ]
    (I : Finset κ) (S : κ→ Finset (RootIndex n)) (hdis : (I : Set κ).PairwiseDisjoint S)
    (j : ℕ) (T : κ→ Finset (Plaquette 4 (doubleIndex n))) (V : Field n) (u : RootConfig n)
    {β s : ℝ} (hβ : 0≤β) (hs : 4*β≤ s) (E : C(Field (doubleIndex n),ℝ))
    (hE : ∀U,wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤ E U) :
    WilsonKineticResponse.sourceRate*β*(∑i∈I,
      |integerEnergy j (T i) (rootedSection n V u)-integerEnergy j (T i) (rootedSection n V (erase (S i) u))|)≤
        cost β s E V u/64 := by
  have hs0 : 0≤ s := by linarith only [hβ,hs]
  have h:=source_erasure_primitive_family I S hdis j T V u hβ hs
  have hc:=reserve_primitive_le_cost n hβ hs0 E hE V u
  have hnum : (4/1000000000:ℝ)≤ wilsonReserve/64 := by norm_num [wilsonReserve]
  have hh:=mul_le_mul_of_nonneg_right hnum (primitiveCost_nonneg n hβ hs0 V u)
  nlinarith only [h,hc,hh]

/-- The source index and the complete reference index are independent. -/
theorem completed_source_erasure_family {n : ℕ} {κ : Type*} [DecidableEq κ]
    (I : Finset κ) (S : κ→ Finset (RootIndex n)) (hdis : (I : Set κ).PairwiseDisjoint S)
    (j k : ℕ) (T : κ→ Finset (Plaquette 4 (doubleIndex n))) (V : Field n) (u : RootConfig n)
    {β s : ℝ} (hβ : 0≤β) (hs : 4*β≤ s) :
    WilsonKineticResponse.sourceRate*β*(∑i∈I,
      |integerEnergy j (T i) (rootedSection n V u)-integerEnergy j (T i) (rootedSection n V (erase (S i) u))|)≤
        cost β s (completedReference k) V u/64 :=
  source_erasure_cost_family I S hdis j T V u hβ hs _ (fun U=>(completedReference_bounds k U).1)

lemma source_erasure_cost {n : ℕ} (S : Finset (RootIndex n))
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (V : Field n) (u : RootConfig n)
    {β s : ℝ} (hβ : 0≤β) (hs : 4*β≤ s) (E : C(Field (doubleIndex n),ℝ))
    (hE : ∀U,wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤ E U) :
    WilsonKineticResponse.sourceRate*β*
      |integerEnergy j T (rootedSection n V u)-integerEnergy j T (rootedSection n V (erase S u))|≤
        cost β s E V u/64 := by
  have hd : ((univ : Finset Unit) : Set Unit).PairwiseDisjoint (fun _=>S) := by
    intro i _ k _ hne
    exact (hne (Subsingleton.elim _ _)).elim
  simpa only [sum_const,card_univ,Fintype.card_unique,one_smul] using
    source_erasure_cost_family (univ : Finset Unit) (fun _=>S) hd j (fun _=>T) V u hβ hs E hE

lemma erase_update {n : ℕ} (S : Finset (RootIndex n)) (ξ : RootConfig n) (u : S→ SU2) :
    erase S (Function.updateFinset ξ S u)=erase S ξ := by
  funext r
  by_cases hr : r∈S <;> simp [erase,Function.updateFinset,hr]

/-- The source's regional baseline is retained exactly, including all exterior and winding data. -/
lemma regional_erasure_cost {n : ℕ} (S : Finset (RootIndex n))
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (V : Field n) (ξ : RootConfig n) (u : S→ SU2)
    {β s : ℝ} (hβ : 0≤β) (hs : 4*β≤ s) (E : C(Field (doubleIndex n),ℝ))
    (hE : ∀U,wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤ E U) :
    WilsonKineticResponse.sourceRate*β*
      |integerEnergy j T (rootedSection n V (Function.updateFinset ξ S u))-
        integerEnergy j T (rootedSection n V (erase S ξ))|≤ cost β s E V (Function.updateFinset ξ S u)/64 := by
  simpa only [erase_update] using source_erasure_cost S j T V (Function.updateFinset ξ S u) hβ hs E hE

/-- A literal full-Haar cost comparison; each original kernel normalizer stays in the cost. -/
lemma regional_source_exponent {n : ℕ} (S : Finset (RootIndex n))
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (V : Field n) (ξ : RootConfig n) (u : S→ SU2)
    {β s : ℝ} (hβ : 0≤β) (hs : 4*β≤ s) (E : C(Field (doubleIndex n),ℝ))
    (hE : ∀U,wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤ E U) :
    WilsonKineticResponse.sourceRate*β*
      (integerEnergy j T (rootedSection n V (Function.updateFinset ξ S u))-
        integerEnergy j T (rootedSection n V (erase S ξ)))-cost β s E V (Function.updateFinset ξ S u)≤
      -(63/64:ℝ)*cost β s E V (Function.updateFinset ξ S u) := by
  have h:=regional_erasure_cost S j T V ξ u hβ hs E hE
  have hsign:=mul_le_mul_of_nonneg_left (le_abs_self (integerEnergy j T
    (rootedSection n V (Function.updateFinset ξ S u))-integerEnergy j T (rootedSection n V (erase S ξ))))
    (mul_nonneg WilsonKineticResponse.sourceRate_pos.le hβ)
  linarith only [h,hsign]

private lemma ci {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {f : X→ ℝ} (hf : Continuous f) :
    Integrable f μ := CompactTransferGap.IntegralKernel.integrable_continuous_fun μ hf

/-- The same bad variables, uncut reference denominator and arbitrary nonnegative interaction factor.
The tempered comparison integral is retained; it is not bounded here. -/
theorem haar_source_erasure_comparison {n : ℕ} (S : Finset (RootIndex n))
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (V : Field n) (ξ : RootConfig n)
    {β s : ℝ} (hβ : 0≤β) (hs : 4*β≤ s) (E : C(Field (doubleIndex n),ℝ))
    (hE : ∀U,wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤ E U)
    (B : C(S→ SU2,ℝ)) (hB : ∀u,0≤ B u) :
    (∫u,Real.exp (WilsonKineticResponse.sourceRate*β*
        (integerEnergy j T (rootedSection n V (Function.updateFinset ξ S u))-
          integerEnergy j T (rootedSection n V (erase S ξ))))*B u*
        WilsonRegionalBoundaryPayment.boundaryWeight β s E V S ξ u)/
        WilsonRegionalBoundaryPayment.boundaryPartition β s E V S ξ≤
      (∫u,B u*Real.exp (-(63/64:ℝ)*cost β s E V (Function.updateFinset ξ S u)))/
        WilsonRegionalBoundaryPayment.boundaryPartition β s E V S ξ := by
  apply div_le_div_of_nonneg_right _ (WilsonRegionalBoundaryPayment.boundaryPartition_pos β s E V S ξ).le
  have hu := WilsonPinnedIntegral.continuous_updateFinset ξ S
  apply integral_mono (ci volume (by fun_prop)) (ci volume (by fun_prop))
  intro u
  have he:=Real.exp_le_exp.mpr (regional_source_exponent S j T V ξ u hβ hs E hE)
  change Real.exp _*B u*Real.exp (-cost β s E V (Function.updateFinset ξ S u))≤_
  calc
    _=B u*Real.exp (WilsonKineticResponse.sourceRate*β*
      (integerEnergy j T (rootedSection n V (Function.updateFinset ξ S u))-
        integerEnergy j T (rootedSection n V (erase S ξ)))-cost β s E V (Function.updateFinset ξ S u)) := by
      simp only [sub_eq_add_neg,Real.exp_add]
      ring
    _≤_:=mul_le_mul_of_nonneg_left he (hB u)

/-- Arbitrary boundary values; the entire tempered reference cost remains explicit. -/
lemma regional_bad_source_exponent {n : ℕ} (S : Finset (RootIndex n))
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (V : Field n) (ξ : RootConfig n) (u : S→ SU2)
    {β s θ : ℝ} (hβ : 0≤β) (hs : 4*β≤ s) (hθ : 0<θ)
    (E : C(Field (doubleIndex n),ℝ))
    (hE : ∀U,wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤ E U)
    (B : Finset (Site 4 (doubleIndex n)))
    (hbad : WilsonFieldPartition.badMask θ B (rootedSection n V (Function.updateFinset ξ S u))≠0) :
    WilsonKineticResponse.sourceRate*β*
      (integerEnergy j T (rootedSection n V (Function.updateFinset ξ S u))-
        integerEnergy j T (rootedSection n V (erase S ξ)))-cost β s E V (Function.updateFinset ξ S u)≤
      -(β*wilsonReserve*θ^2*(B.card:ℝ)/512)-
        (31/32:ℝ)*cost β s E V (Function.updateFinset ξ S u) := by
  have h:=regional_source_exponent S j T V ξ u hβ hs E hE
  have ha:=WilsonRegionalBoundaryPayment.badMask_action hθ B _ hbad
  have ha':=mul_le_mul_of_nonneg_left ha (mul_nonneg hβ wilsonReserve_pos.le)
  have hc:=reserve_primitive_le_cost n (s:=s) hβ (by linarith only [hβ,hs]) E hE V (Function.updateFinset ξ S u)
  have hp:=mul_le_mul_of_nonneg_left (primitiveCost_action_lower n (β:=β) (s:=s)
    (by linarith only [hβ,hs]) V (Function.updateFinset ξ S u)) wilsonReserve_pos.le
  nlinarith only [h,ha',hc,hp]



/-- A continuous patch with the supplied exterior fixed. -/
def patchedField {n : ℕ} (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) :
    C(S→SU2,Field (doubleIndex n)) :=
  ⟨fun u=>rootedSection n V (Function.updateFinset ξ S u),
    (continuous_rootedSection n V).comp (WilsonPinnedIntegral.continuous_updateFinset ξ S)⟩

attribute [local irreducible] WilsonKineticResponse.sourceRate

/-- Erasure-centered source; its exterior-dependent baseline is not discarded. -/
def sourceExponent {n : ℕ} (β : ℝ) (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) : C(S→SU2,ℝ) :=
  ⟨fun u=>WilsonKineticResponse.sourceRate*β*
    (integerEnergy j T (patchedField V S ξ u)-integerEnergy j T (rootedSection n V (erase S ξ))),
    continuous_const.mul (((continuous_integerEnergy j T).comp (patchedField V S ξ).continuous).sub continuous_const)⟩

/-- The complete connector load touching the declared physical patch. -/
def sourceLoad {n : ℕ} (β : ℝ) (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) : C(S→SU2,ℝ) :=
  ⟨fun u=>3*WilsonKineticResponse.sourceRate*β*
    regionalEnergy j T (S.image (rootLink n)) (patchedField V S ξ u),
    continuous_const.mul ((continuous_regionalEnergy j T (S.image (rootLink n))).comp (patchedField V S ξ).continuous)⟩

lemma local_source_exponent {n : ℕ} {β α : ℝ} (hβ : 0≤β) (hα : 4≤α)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) (ξ : RootConfig n) (u : S→SU2) :
    sourceExponent β j T V S ξ u≤sourceLoad β j T V S ξ u+
      (1/1000000000:ℝ)*WilsonRegionalLocalCost.localCost β α V S B (Function.updateFinset ξ S u) := by
  have h:=rooted_source_erasure_local (univ : Finset Unit) (fun _=>S) j (fun _=>T)
    V (Function.updateFinset ξ S u) hβ hα (fun _=>B)
  simp only [sum_const,card_univ,Fintype.card_unique,one_smul,erase_update] at h
  have hs:=mul_le_mul_of_nonneg_left (le_abs_self (integerEnergy j T
    (rootedSection n V (Function.updateFinset ξ S u))-integerEnergy j T (rootedSection n V (erase S ξ))))
    (mul_nonneg WilsonKineticResponse.sourceRate_pos.le hβ)
  exact hs.trans h

/-- Only the declared local positive cost is tempered. All path loads remain explicit. -/
lemma local_bad_source_exponent {n : ℕ} {β α θ : ℝ} (hβ : 0≤β) (hα : 4≤α) (hθ : 0<θ)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) (ξ : RootConfig n) (u : S→SU2)
    (hbad : WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u≠0) :
    sourceExponent β j T V S ξ u-WilsonRegionalLocalCost.localCost β α V S B (Function.updateFinset ξ S u)≤
      sourceLoad β j T V S ξ u-β*θ^2*(B.card:ℝ)/32-
        WilsonRegionalLocalCost.localCost β α V S B (Function.updateFinset ξ S u)/2 := by
  have h:=local_source_exponent hβ hα j T V S B ξ u
  have ha:=WilsonRegionalLocalCost.localCost_action hβ (show 0≤α by linarith only [hα])
    V S B (Function.updateFinset ξ S u)
  have hb:=mul_le_mul_of_nonneg_left (WilsonRegionalLocalCost.badMask_localAction hθ S B
    (rootedSection n V (Function.updateFinset ξ S u)) hbad) hβ
  have hc:=WilsonRegionalLocalCost.localCost_nonneg hβ (show 0≤α by linarith only [hα])
    V S B (Function.updateFinset ξ S u)
  nlinarith only [h,ha,hb,hc]

private lemma exp_cost_comparison {a b c d r z : ℝ} (hr : 0≤r) (hz : 0≤z)
    (h : a-c≤b-d-c/2) : Real.exp a*(r*(z*Real.exp (-c)))≤
      Real.exp (-d)*z*(r*Real.exp (b-c/2)) := by
  have hh:=mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (mul_nonneg hr hz)
  have ha : Real.exp (a-c)=Real.exp a*Real.exp (-c) := by rw [sub_eq_add_neg,Real.exp_add]
  have hb : Real.exp (b-d-c/2)=Real.exp (-d)*Real.exp (b-c/2) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [ha,hb] at hh
  nlinarith only [hh]

/-- Same full Haar coordinates and the same uncut reference denominator on both sides.
Remote vacuum, local comparison integral and any generated interaction factor remain explicit. -/
theorem haar_local_bad_source_comparison {n : ℕ} {β α θ : ℝ}
    (hβ : 0≤β) (hα : 4≤α) (hθ : 0<θ)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) (ξ : RootConfig n)
    (E : C(Field (doubleIndex n),ℝ)) (R : C(S→SU2,ℝ)) (hR : ∀u,0≤R u) :
    (∫u,Real.exp (sourceExponent β j T V S ξ u)*WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u*
        R u*WilsonRegionalBoundaryPayment.boundaryWeight β (α*β)
          (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S ξ u)/
      WilsonRegionalBoundaryPayment.boundaryPartition β (α*β) E V S ξ≤
    (Real.exp (-β*θ^2*(B.card:ℝ)/32)*Real.exp (-WilsonRegionalLocalCost.remoteCost β α V S B ξ))*
      (∫u,R u*Real.exp (sourceLoad β j T V S ξ u-
        WilsonRegionalLocalCost.localCost β α V S B (Function.updateFinset ξ S u)/2))/
      WilsonRegionalBoundaryPayment.boundaryPartition β (α*β) E V S ξ := by
  have hu:=WilsonPinnedIntegral.continuous_updateFinset ξ S
  have hc:=WilsonRegionalLocalCost.continuous_localCost β α V S B
  apply div_le_div_of_nonneg_right _
    (WilsonRegionalBoundaryPayment.boundaryPartition_pos β (α*β) E V S ξ).le
  rw [←integral_const_mul]
  apply integral_mono (ci volume (by fun_prop)) (ci volume (by fun_prop))
  intro u
  dsimp only []
  rw [WilsonRegionalLocalCost.actualWeight_split β α V S B ξ]
  by_cases hz : WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u=0
  · rw [hz,mul_zero,zero_mul,zero_mul]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (mul_nonneg (hR u) (Real.exp_pos _).le)
  · have hb : WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u≤1 :=
      (WilsonRegionalBoundaryPayment.badMask_bounds θ B (patchedField V S ξ u)).2
    have hcut:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
      (Real.exp_pos (sourceExponent β j T V S ξ u)).le)
      (mul_nonneg (hR u) (show 0≤Real.exp (-WilsonRegionalLocalCost.remoteCost β α V S B ξ)*
        WilsonRegionalLocalCost.localWeight β α V S B ξ u from mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
    simp only [mul_one] at hcut
    have h := local_bad_source_exponent hβ hα hθ j T V S B ξ u hz
    simp only [mul_assoc] at hcut ⊢
    apply hcut.trans
    change Real.exp _*(R u*(Real.exp _*Real.exp (-WilsonRegionalLocalCost.localCost β α V S B (Function.updateFinset ξ S u))))≤_
    simpa only [neg_div,neg_mul,mul_assoc] using
      exp_cost_comparison (hR u) (Real.exp_pos (-WilsonRegionalLocalCost.remoteCost β α V S B ξ)).le h

/-- Raw source normalization retains its exact exterior-dependent erasure baseline. -/
lemma raw_source_integral {n : ℕ} (β : ℝ) (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (V : Field n) (S : Finset (RootIndex n)) (ξ : RootConfig n) (f : (S→SU2)→ℝ) :
    (∫u,Real.exp (WilsonKineticResponse.sourceRate*β*integerEnergy j T (patchedField V S ξ u))*f u)=
      Real.exp (WilsonKineticResponse.sourceRate*β*integerEnergy j T (rootedSection n V (erase S ξ)))*
        (∫u,Real.exp (sourceExponent β j T V S ξ u)*f u) := by
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [←mul_assoc,←Real.exp_add]
  congr 2
  change _= _+WilsonKineticResponse.sourceRate*β*(_-_)
  ring



/-- Literal generated-prefix correction to the primitive Wilson-plus-kernel cost.
It is retained as a function, without an interaction-norm bound. -/
def generatedRemainder (n : ℕ) (β s : ℝ)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (V : Field n) : C(RootConfig n,ℝ) :=
  ⟨fun u=>currentWeight n s A V u*Real.exp (primitiveCost n β s V u),by
    have hc:=continuous_cost β s (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V
    fun_prop⟩

lemma generatedRemainder_pos (n : ℕ) (β s : ℝ)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀U,0<A U) (V : Field n) (u : RootConfig n) :
    0<generatedRemainder n β s A V u :=
  mul_pos (currentWeight_pos n s A hA V u) (Real.exp_pos _)

lemma generatedRemainder_weight (n : ℕ) (β s : ℝ)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (V : Field n)
    (S : Finset (RootIndex n)) (ξ : RootConfig n) (u : S→SU2) :
    generatedRemainder n β s A V (Function.updateFinset ξ S u)*
      WilsonRegionalBoundaryPayment.boundaryWeight β s
        (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S ξ u=
      currentWeight n s A V (Function.updateFinset ξ S u) := by
  change (_*Real.exp _)*Real.exp (-_) = _
  rw [mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

/-- The actual positive generated prefix is kept exactly, including both levels of kernel normalizers.
The displayed remainder/load/reference ratio is still unpaid. -/
theorem haar_generated_local_bad_source_comparison {n : ℕ} {β α θ : ℝ}
    (hβ : 0≤β) (hα : 4≤α) (hθ : 0<θ)
    (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) (ξ : RootConfig n)
    (E : C(Field (doubleIndex n),ℝ)) (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (hA : ∀U,0<A U) :
    (∫u,Real.exp (sourceExponent β j T V S ξ u)*WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u*
        currentWeight n (α*β) A V (Function.updateFinset ξ S u))/
      WilsonRegionalBoundaryPayment.boundaryPartition β (α*β) E V S ξ≤
    (Real.exp (-β*θ^2*(B.card:ℝ)/32)*Real.exp (-WilsonRegionalLocalCost.remoteCost β α V S B ξ))*
      (∫u,generatedRemainder n β (α*β) A V (Function.updateFinset ξ S u)*
        Real.exp (sourceLoad β j T V S ξ u-
          WilsonRegionalLocalCost.localCost β α V S B (Function.updateFinset ξ S u)/2))/
      WilsonRegionalBoundaryPayment.boundaryPartition β (α*β) E V S ξ := by
  let R : C(S→SU2,ℝ):=(generatedRemainder n β (α*β) A V).comp
    ⟨Function.updateFinset ξ S,WilsonPinnedIntegral.continuous_updateFinset ξ S⟩
  have hh:=haar_local_bad_source_comparison hβ hα hθ j T V S B ξ E R
    (fun u=>(generatedRemainder_pos n β (α*β) A hA V _).le)
  have he (u : S→SU2) :
      Real.exp (sourceExponent β j T V S ξ u)*WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u*
          R u*WilsonRegionalBoundaryPayment.boundaryWeight β (α*β)
            (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V S ξ u=
        Real.exp (sourceExponent β j T V S ξ u)*WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u*
          currentWeight n (α*β) A V (Function.updateFinset ξ S u) := by
    rw [mul_assoc]
    exact congrArg (fun x=>Real.exp (sourceExponent β j T V S ξ u)*
      WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u*x)
      (generatedRemainder_weight n β (α*β) A V S ξ u)
  simp_rw [he] at hh
  simpa only [R,ContinuousMap.comp_apply,ContinuousMap.coe_mk] using hh



/-- Every finite actual fixed-width Wilson prefix; current coupling stays in the frozen window.
Reference index, source index and prefix length are independent. No bound on the displayed ratio is asserted. -/
theorem wilson_local_bad_source_comparison {n : ℕ} {βStart β θ : ℝ}
    (hβ : 0<β) (hlo : βStart/2≤β) (hhi : β≤βStart) (hθ : 0<θ)
    (h j k : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (V : Field n)
    (S : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n))) (ξ : RootConfig n) :
    (∫u,Real.exp (sourceExponent β j T V S ξ u)*WilsonRegionalBoundaryPayment.boundaryBadMask θ B V S ξ u*
        currentWeight n (4*βStart) (wilsonPrefix n h βStart) V (Function.updateFinset ξ S u))/
      WilsonRegionalBoundaryPayment.boundaryPartition β (4*βStart) (completedReference k) V S ξ≤
    (Real.exp (-β*θ^2*(B.card:ℝ)/32)*
      Real.exp (-WilsonRegionalLocalCost.remoteCost β (4*βStart/β) V S B ξ))*
      (∫u,generatedRemainder n β (4*βStart) (wilsonPrefix n h βStart) V (Function.updateFinset ξ S u)*
        Real.exp (sourceLoad β j T V S ξ u-
          WilsonRegionalLocalCost.localCost β (4*βStart/β) V S B (Function.updateFinset ξ S u)/2))/
      WilsonRegionalBoundaryPayment.boundaryPartition β (4*βStart) (completedReference k) V S ξ := by
  obtain ⟨hα,_,hcal⟩:=WilsonRegionalLocalCost.fixed_kernel_calibration hβ hlo hhi
  simpa only [hcal] using haar_generated_local_bad_source_comparison hβ.le hα hθ
    j T V S B ξ (completedReference k) (wilsonPrefix n h βStart) (wilsonPrefix_pos n h βStart)

end Mettapedia.QuantumTheory.YangMills.WilsonRegionalSourceErasure
