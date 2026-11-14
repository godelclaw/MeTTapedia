/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonWindingRegionalPayment

/-!
# Regional energy allocation for complete winding sources

For arbitrary SU(2) fields agreeing outside a physical link region S,
`source_delta` bounds the selected complete-reference source increment by
`regionalEnergy` at both fields. A winding pair is charged only if its full
integer connector support touches S. Its load uses the two translated
Wilson plaquette energies; no root-coordinate or plaquette regularity
assumption is needed.

For pairwise disjoint S_i, `regional_allocation` proves

  sum_i regionalEnergy(j,T,S_i,U) <= C_alloc * totalAction(U),
  C_alloc = 4*wilsonReserve + 2*pairResponseBudget(3).

This single constant precedes volume, reference index, source anchors,
regions and group fields. The infinite pair series is absolutely summable.
The loads are gauge invariant and vanish on every flat field, including
nontrivial flat torus holonomy.

The unchanged frozen source rate satisfies sigma*C_alloc <= wilsonReserve/64.
`frozen_allocation` allows a different anchor set for each region and pays
the common-field load from one sixty-fourth of its complete reference
energy. `source_delta_family` retains every comparison field's own load.
`source_tilt_absorption` leaves 63/64 of the common-field reference energy.
`rooted_source_delta_family` uses the actual regional Haar coordinates,
with arbitrary retained field and root exterior.

These are pointwise source and allocation estimates. They do not compare
the actual generated Hamiltonian with the complete reference, bound regional
partition ratios, pay connected activities or their interface derivatives,
or prove the signed curvature reserve. Different comparison fields cannot
share the common-field allocation without an additional compatibility proof.
The reference index is not a certified nonlinear integration depth.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
noncomputable section
open Finset Filter
open scoped Classical Quaternion InnerProductSpace Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonWindingEnergyAllocation
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonAveragedBlock SU2WilsonCoordinates SU2WilsonBlockIntegration
open WilsonKineticReference WilsonKineticWinding WilsonKineticCompletion WilsonConditionalWinding
open WilsonReferenceTruncation
open Mettapedia.Analysis.ExponentialLattice

abbrev Frequency := Fin 4→ ℤ

def action {n : ℕ} (U : Field n) (p : Plaquette 4 n) : ℝ :=
  potential (holonomy (fun i=>U (linkAt p i)))

lemma action_nonneg {n : ℕ} (U : Field n) (p : Plaquette 4 n) : 0≤ action U p :=
  (potential_bounds _).1

lemma action_le_two {n : ℕ} (U : Field n) (p : Plaquette 4 n) : action U p≤2 :=
  (potential_bounds _).2

def touches {ι : Type*} [DecidableEq ι] (S D : Finset ι) : Prop := (S∩D).Nonempty

lemma pair_unchanged {n : ℕ} (j : ℕ) (U W : Field n) (S : Finset (Link 4 n))
    (heq : ∀e,e∉S→ U e=W e) (p : Plaquette 4 n) (b : Bool) (k h : Frequency)
    (hnot : ¬touches S (integerPairEdges p k h)) :
    WilsonReferenceTruncation.pair j U p b (k,h)=WilsonReferenceTruncation.pair j W p b (k,h) := by
  have hh (e : Link 4 n) (hd : e∈integerPairEdges p k h) : U e=W e := by
    apply heq e
    intro hs
    exact hnot ⟨e,mem_inter.mpr ⟨hs,hd⟩⟩
  have hk:=integerBased_depends U W p k (fun e he=>hh e (mem_union_left _ he))
  have ht:=integerBased_depends U W p h (fun e he=>hh e (mem_union_right _ he))
  simp only [WilsonReferenceTruncation.pair,term,hk,ht]

def pairEnergy {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (k h : Frequency) : ℝ :=
  ‖factorCoefficient j p.2.1.1 p.2.1.2 k‖*‖factorCoefficient j p.2.1.1 p.2.1.2 h‖*
    (action U (p.1+residue n k,p.2)+action U (p.1+residue n h,p.2))

lemma pairEnergy_nonneg {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (k h : Frequency) :
    0≤ pairEnergy j U p k h := by
  unfold pairEnergy
  exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (add_nonneg (action_nonneg U _) (action_nonneg U _))

lemma abs_pair_energy {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) (k h : Frequency) :
    |WilsonReferenceTruncation.pair j U p b (k,h)|≤(1/2:ℝ)*pairEnergy j U p k h := by
  let x:=chord (integerBased U p k)
  let y:=chord (integerBased U p h)
  have hx : ‖x‖^2=2*action U (p.1+residue n k,p.2) := norm_chord_integerBased_sq U p k
  have hy : ‖y‖^2=2*action U (p.1+residue n h,p.2) := norm_chord_integerBased_sq U p h
  have hh : |⟪x,y⟫_ℝ|≤ action U (p.1+residue n k,p.2)+action U (p.1+residue n h,p.2) := by
    have hi:=abs_real_inner_le_norm x y
    nlinarith only [hi,hx,hy,sq_nonneg (‖x‖-‖y‖)]
  have hc:=mul_le_mul (abs_realCoefficient_le j p.2.1.1 p.2.1.2 b k)
    (abs_realCoefficient_le j p.2.1.1 p.2.1.2 b h) (abs_nonneg _) (norm_nonneg _)
  unfold WilsonReferenceTruncation.pair term
  simp only [real_inner_smul_left,real_inner_smul_right,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  change _≤(1/2:ℝ)*pairEnergy j U p k h
  have hm:=mul_le_mul hc hh (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  convert! mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤1/2) using 1
  all_goals dsimp only [x,y,pairEnergy]; ring

lemma action_gauge {n : ℕ} (U : Field n) (g : Site 4 n→ SU2) (p : Plaquette 4 n) :
    action (gaugeAct g U) p=action U p := by
  unfold action
  rw [holonomy_gaugeAct]
  exact (specialUnitaryWilsonPotential (Fin 2)).conjugation_invariant _ _

lemma pairEnergy_gauge {n : ℕ} (j : ℕ) (U : Field n) (g : Site 4 n→ SU2)
    (p : Plaquette 4 n) (k h : Frequency) : pairEnergy j (gaugeAct g U) p k h=pairEnergy j U p k h := by
  simp only [pairEnergy,action_gauge]

lemma pairEnergy_le_four {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (k h : Frequency) :
    pairEnergy j U p k h≤4*‖factorCoefficient j p.2.1.1 p.2.1.2 k‖*
      ‖factorCoefficient j p.2.1.1 p.2.1.2 h‖ := by
  unfold pairEnergy
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (action_le_two U _) (action_le_two U _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

lemma pair_delta_energy {n : ℕ} (j : ℕ) (U W : Field n) (S : Finset (Link 4 n))
    (heq : ∀e,e∉S→ U e=W e) (p : Plaquette 4 n) (b : Bool) (k h : Frequency) :
    |WilsonReferenceTruncation.pair j U p b (k,h)-WilsonReferenceTruncation.pair j W p b (k,h)|≤
      if touches S (integerPairEdges p k h) then
        (1/2:ℝ)*(pairEnergy j U p k h+pairEnergy j W p k h) else 0 := by
  by_cases ht : touches S (integerPairEdges p k h)
  · rw [ite_eq_left ht]
    exact (abs_sub _ _).trans ((add_le_add (abs_pair_energy j U p b k h)
      (abs_pair_energy j W p b k h)).trans_eq (by ring))
  · rw [ite_eq_right ht,pair_unchanged j U W S heq p b k h ht,sub_self,abs_zero]

def finiteEnergy {n : ℕ} (j : ℕ) (K : Finset Frequency) (T : Finset (Plaquette 4 n))
    (S : Finset (Link 4 n)) (U : Field n) : ℝ :=
  wilsonReserve*(∑p∈T,if touches S (support p) then action U p else 0)+
    ∑p∈T,∑k∈K,∑h∈K,if touches S (integerPairEdges p k h) then pairEnergy j U p k h else 0

lemma finiteEnergy_nonneg {n : ℕ} (j : ℕ) (K : Finset Frequency) (T : Finset (Plaquette 4 n))
    (S : Finset (Link 4 n)) (U : Field n) : 0≤ finiteEnergy j K T S U := by
  unfold finiteEnergy
  apply add_nonneg
  · apply mul_nonneg wilsonReserve_pos.le
    exact sum_nonneg (fun p _=>by split_ifs <;> first | exact action_nonneg U p | exact le_rfl)
  · exact sum_nonneg (fun p _=>sum_nonneg (fun k _=>sum_nonneg (fun h _=>by
      split_ifs <;> first | exact pairEnergy_nonneg j U p k h | exact le_rfl)))

lemma touch_count_le {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset κ) (S : κ→ Finset ι) (D : Finset ι)
    (hdis : (I : Set κ).PairwiseDisjoint S) :
    (∑i∈I,if touches (S i) D then (1:ℝ) else 0)≤ D.card := by
  have hi : (I : Set κ).PairwiseDisjoint (fun i=>S i∩D) := by
    intro i hi j hj hne
    exact (hdis hi hj hne).mono inter_subset_left inter_subset_left
  have hpoint (i : κ) : (if touches (S i) D then (1:ℕ) else 0)≤(S i∩D).card := by
    split_ifs with h
    · exact h.card_pos
    · exact Nat.zero_le _
  have hn : (∑i∈I,if touches (S i) D then (1:ℕ) else 0)≤ D.card := by
    apply (sum_le_sum (fun i (_ : i∈I)=>hpoint i)).trans
    rw [←card_biUnion hi]
    exact card_le_card (fun x hx=>by
      obtain ⟨i,_,hx⟩:=mem_biUnion.mp hx
      exact (mem_inter.mp hx).2)
  exact_mod_cast hn

lemma action_delta {n : ℕ} (U W : Field n) (S : Finset (Link 4 n))
    (heq : ∀e,e∉S→ U e=W e) (p : Plaquette 4 n) :
    |action U p-action W p|≤ if touches S (support p) then action U p+action W p else 0 := by
  by_cases ht : touches S (support p)
  · rw [ite_eq_left ht]
    have h:=abs_sub (action U p) (action W p)
    simpa only [abs_of_nonneg (action_nonneg U p),abs_of_nonneg (action_nonneg W p)] using h
  · have hh : (fun i=>U (linkAt p i))=(fun i=>W (linkAt p i)) := by
      funext i
      apply heq _
      intro hi
      exact ht ⟨linkAt p i,mem_inter.mpr ⟨hi,mem_image.mpr ⟨i,mem_univ i,rfl⟩⟩⟩
    simp only [ite_eq_right ht,action,hh,sub_self,abs_zero,le_refl]

lemma truncated_term_pairs {n : ℕ} (j : ℕ) (K : Finset Frequency) (U : Field n) (p : Plaquette 4 n) :
    truncatedEnergyTerm j K U p=wilsonReserve*action U p+
      (∑k∈K,∑h∈K,WilsonReferenceTruncation.pair j U p false (k,h))+
      ∑k∈K,∑h∈K,WilsonReferenceTruncation.pair j U p true (k,h) := by
  have hf:=WilsonReferenceTruncation.sum_pair j K U p false
  have ht:=WilsonReferenceTruncation.sum_pair j K U p true
  rw [sum_product] at hf ht
  unfold truncatedEnergyTerm action
  linarith only [hf,ht]

lemma pair_sum_delta {n : ℕ} (j : ℕ) (K : Finset Frequency) (U W : Field n)
    (S : Finset (Link 4 n)) (heq : ∀e,e∉S→ U e=W e) (p : Plaquette 4 n) (b : Bool) :
    |(∑k∈K,∑h∈K,WilsonReferenceTruncation.pair j U p b (k,h))-
        ∑k∈K,∑h∈K,WilsonReferenceTruncation.pair j W p b (k,h)|≤
      (1/2:ℝ)*((∑k∈K,∑h∈K,if touches S (integerPairEdges p k h) then pairEnergy j U p k h else 0)+
        ∑k∈K,∑h∈K,if touches S (integerPairEdges p k h) then pairEnergy j W p k h else 0) := by
  have he : ((∑k∈K,∑h∈K,WilsonReferenceTruncation.pair j U p b (k,h))-
      ∑k∈K,∑h∈K,WilsonReferenceTruncation.pair j W p b (k,h))=
      ∑k∈K,∑h∈K,(WilsonReferenceTruncation.pair j U p b (k,h)-
        WilsonReferenceTruncation.pair j W p b (k,h)) := by
    simp only [sum_sub_distrib]
  rw [he]
  apply ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun k _=>abs_sum_le_sum_abs _ _))).trans
  apply (sum_le_sum (fun k _=>sum_le_sum (fun h _=>pair_delta_energy j U W S heq p b k h))).trans_eq
  calc
    _=(∑k∈K,∑h∈K,((1/2:ℝ)*(if touches S (integerPairEdges p k h) then pairEnergy j U p k h else 0)+
      (1/2:ℝ)*(if touches S (integerPairEdges p k h) then pairEnergy j W p k h else 0))) := by
        apply sum_congr rfl
        intro k _
        apply sum_congr rfl
        intro h _
        split_ifs <;> ring
    _=_:=by simp only [sum_add_distrib,←mul_sum];ring

lemma finite_source_delta {n : ℕ} (j : ℕ) (K : Finset Frequency)
    (T : Finset (Plaquette 4 n)) (U W : Field n) (S : Finset (Link 4 n))
    (heq : ∀e,e∉S→ U e=W e) :
    |(∑p∈T,truncatedEnergyTerm j K U p)-∑p∈T,truncatedEnergyTerm j K W p|≤
      finiteEnergy j K T S U+finiteEnergy j K T S W := by
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have ha (p : Plaquette 4 n) :
      |truncatedEnergyTerm j K U p-truncatedEnergyTerm j K W p|≤
        wilsonReserve*((if touches S (support p) then action U p else 0)+
          (if touches S (support p) then action W p else 0))+
        (∑k∈K,∑h∈K,if touches S (integerPairEdges p k h) then pairEnergy j U p k h else 0)+
        ∑k∈K,∑h∈K,if touches S (integerPairEdges p k h) then pairEnergy j W p k h else 0 := by
    have h0:=mul_le_mul_of_nonneg_left (action_delta U W S heq p) wilsonReserve_pos.le
    have hf:=pair_sum_delta j K U W S heq p false
    have ht:=pair_sum_delta j K U W S heq p true
    rw [truncated_term_pairs,truncated_term_pairs]
    have hsplit :
        wilsonReserve*action U p+(∑k∈K,∑h∈K,WilsonReferenceTruncation.pair j U p false (k,h))+
            (∑k∈K,∑h∈K,WilsonReferenceTruncation.pair j U p true (k,h))-
          (wilsonReserve*action W p+(∑k∈K,∑h∈K,WilsonReferenceTruncation.pair j W p false (k,h))+
            (∑k∈K,∑h∈K,WilsonReferenceTruncation.pair j W p true (k,h)))=
        wilsonReserve*(action U p-action W p)+
          ((∑k∈K,∑h∈K,WilsonReferenceTruncation.pair j U p false (k,h))-
            ∑k∈K,∑h∈K,WilsonReferenceTruncation.pair j W p false (k,h))+
          ((∑k∈K,∑h∈K,WilsonReferenceTruncation.pair j U p true (k,h))-
            ∑k∈K,∑h∈K,WilsonReferenceTruncation.pair j W p true (k,h)) := by ring
    rw [hsplit]
    let v0 : ℝ:=wilsonReserve*(action U p-action W p)
    let v1 : ℝ:=(∑k∈K,∑h∈K,WilsonReferenceTruncation.pair j U p false (k,h))-
      ∑k∈K,∑h∈K,WilsonReferenceTruncation.pair j W p false (k,h)
    let v2 : ℝ:=(∑k∈K,∑h∈K,WilsonReferenceTruncation.pair j U p true (k,h))-
      ∑k∈K,∑h∈K,WilsonReferenceTruncation.pair j W p true (k,h)
    have htri : |v0+v1+v2|≤|v0|+|v1|+|v2| :=
      (abs_add_le (v0+v1) v2).trans (_root_.add_le_add (abs_add_le v0 v1) (le_refl |v2|))
    apply htri.trans
    dsimp only [v0,v1,v2]
    rw [abs_mul,abs_of_nonneg wilsonReserve_pos.le]
    have h0' : wilsonReserve*|action U p-action W p|≤ wilsonReserve*
        ((if touches S (support p) then action U p else 0)+(if touches S (support p) then action W p else 0)) := by
      convert! h0 using 1
      split_ifs <;> ring
    linarith only [h0',hf,ht]
  apply (sum_le_sum (fun p _=>ha p)).trans_eq
  simp only [finiteEnergy,sum_add_distrib,mul_add,←mul_sum]
  ring

lemma weighted_touch_count {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset κ) (S : κ→ Finset ι) (D : Finset ι)
    (hdis : (I : Set κ).PairwiseDisjoint S) {v : ℝ} (hv : 0≤ v) :
    (∑i∈I,if touches (S i) D then v else 0)≤ D.card*v := by
  have he : (∑i∈I,if touches (S i) D then v else 0)=
      (∑i∈I,if touches (S i) D then (1:ℝ) else 0)*v := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    split_ifs <;> ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (touch_count_le I S D hdis) hv

def finiteMoment {n : ℕ} (j : ℕ) (K : Finset Frequency)
    (T : Finset (Plaquette 4 n)) (U : Field n) : ℝ :=
  4*wilsonReserve*(∑p∈T,action U p)+
    ∑p∈T,∑k∈K,∑h∈K,(pairCost k h:ℝ)*pairEnergy j U p k h

lemma finiteEnergy_family_le {n : ℕ} {κ : Type*} [DecidableEq κ]
    (I : Finset κ) (S : κ→ Finset (Link 4 n)) (hdis : (I : Set κ).PairwiseDisjoint S)
    (j : ℕ) (K : Finset Frequency) (T : Finset (Plaquette 4 n)) (U : Field n) :
    (∑i∈I,finiteEnergy j K T (S i) U)≤ finiteMoment j K T U := by
  have hw : (∑i∈I,∑p∈T,if touches (S i) (support p) then action U p else 0)≤
      4*(∑p∈T,action U p) := by
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro p _
    exact (weighted_touch_count I S (support p) hdis (action_nonneg U p)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast card_support_le p) (action_nonneg U p))
  have hp : (∑i∈I,∑p∈T,∑k∈K,∑h∈K,
        if touches (S i) (integerPairEdges p k h) then pairEnergy j U p k h else 0)≤
      ∑p∈T,∑k∈K,∑h∈K,(pairCost k h:ℝ)*pairEnergy j U p k h := by
    rw [sum_comm]
    apply sum_le_sum
    intro p _
    rw [sum_comm]
    apply sum_le_sum
    intro k _
    rw [sum_comm]
    apply sum_le_sum
    intro h _
    exact (weighted_touch_count I S (integerPairEdges p k h) hdis (pairEnergy_nonneg j U p k h)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast integerPairEdges_card p k h) (pairEnergy_nonneg j U p k h))
  simp only [finiteEnergy,sum_add_distrib,←mul_sum,finiteMoment]
  nlinarith only [mul_le_mul_of_nonneg_left hw wilsonReserve_pos.le,hp]

lemma coefficient_moment (j : ℕ) (μ ν : Fin 4) (K : Finset Frequency) :
    (∑k∈K,∑h∈K,(pairCost k h:ℝ)*‖factorCoefficient j μ ν k‖*‖factorCoefficient j μ ν h‖)≤
      WilsonKineticResponse.pairResponseBudget 3 := by
  have hh:=pairMajorant_weighted_le j μ ν K K 3 (by norm_num)
    (η:=0) (by positivity [factorDecayRate_pos])
  simp only [mul_zero,zero_mul,Real.exp_zero,one_mul] at hh
  apply le_trans _ hh
  apply sum_le_sum
  intro k _
  apply sum_le_sum
  intro h _
  have hL : (1:ℝ)≤ pairCost k h := by
    unfold pairCost
    push_cast
    have hk : (0:ℝ)≤ length k:=Nat.cast_nonneg _
    have hh : (0:ℝ)≤ length h:=Nat.cast_nonneg _
    linarith only [hk,hh]
  have hc : 0≤‖factorCoefficient j μ ν k‖*‖factorCoefficient j μ ν h‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hpow : (pairCost k h:ℝ)≤(pairCost k h:ℝ)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (by norm_num : 1≤3)
  have hm:=mul_le_mul_of_nonneg_right hpow hc
  unfold pairMajorant
  nlinarith only [hm,mul_nonneg hc (pow_nonneg (le_trans (by norm_num) hL) 3)]

lemma action_sum_shift {n : ℕ} (U : Field n) (pl : Plane 4) (k : Frequency) :
    (∑x : Site 4 n,action U (x+residue n k,pl))=WilsonKineticWinding.planeAction U pl := by
  exact Equiv.sum_comp (Equiv.addRight (residue n k)) (fun x=>action U (x,pl))

lemma plane_pair_moment {n : ℕ} (j : ℕ) (K : Finset Frequency) (U : Field n) (pl : Plane 4) :
    (∑x : Site 4 n,∑k∈K,∑h∈K,(pairCost k h:ℝ)*pairEnergy j U (x,pl) k h)=
      2*(∑k∈K,∑h∈K,(pairCost k h:ℝ)*‖factorCoefficient j pl.1.1 pl.1.2 k‖*
        ‖factorCoefficient j pl.1.1 pl.1.2 h‖)*WilsonKineticWinding.planeAction U pl := by
  rw [sum_comm]
  simp only [mul_sum,sum_mul]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  simp only [pairEnergy,←mul_assoc,←mul_sum,sum_add_distrib,action_sum_shift]
  ring

lemma all_pair_moment_le {n : ℕ} (j : ℕ) (K : Finset Frequency) (U : Field n) :
    (∑p : Plaquette 4 n,∑k∈K,∑h∈K,(pairCost k h:ℝ)*pairEnergy j U p k h)≤
      2*WilsonKineticResponse.pairResponseBudget 3*SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  rw [Fintype.sum_prod_type,sum_comm]
  have hsum : SU2WilsonAssembly.ScaleTwo.totalAction n U=
      ∑pl : Plane 4,WilsonKineticWinding.planeAction U pl := by
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply,Fintype.sum_prod_type,sum_comm]
    rfl
  rw [hsum,mul_sum]
  apply sum_le_sum
  intro pl _
  rw [plane_pair_moment]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (coefficient_moment j pl.1.1 pl.1.2 K) (by norm_num : (0:ℝ)≤2))
    (WilsonKineticWinding.planeAction_nonneg U pl)

def allocationBudget : ℝ := 4*wilsonReserve+2*WilsonKineticResponse.pairResponseBudget 3

lemma allocationBudget_nonneg : 0≤ allocationBudget := by
  unfold allocationBudget
  have hB : 0≤ WilsonKineticResponse.pairResponseBudget 3 := by
    unfold WilsonKineticResponse.pairResponseBudget
    positivity [WilsonKineticResponse.responseOrder_pos 3]
  positivity [wilsonReserve_pos]

lemma finiteMoment_le_action {n : ℕ} (j : ℕ) (K : Finset Frequency)
    (T : Finset (Plaquette 4 n)) (U : Field n) :
    finiteMoment j K T U≤ allocationBudget*SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  have hw : (∑p∈T,action U p)≤ SU2WilsonAssembly.ScaleTwo.totalAction n U := by
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun p _ _=>action_nonneg U p)
  have hp : (∑p∈T,∑k∈K,∑h∈K,(pairCost k h:ℝ)*pairEnergy j U p k h)≤
      2*WilsonKineticResponse.pairResponseBudget 3*SU2WilsonAssembly.ScaleTwo.totalAction n U := by
    apply le_trans _ (all_pair_moment_le j K U)
    apply sum_le_sum_of_subset_of_nonneg (subset_univ T)
    intro p _ _
    exact sum_nonneg (fun k _=>sum_nonneg (fun h _=>mul_nonneg
      (Nat.cast_nonneg _) (pairEnergy_nonneg j U p k h)))
  unfold finiteMoment allocationBudget
  nlinarith only [mul_le_mul_of_nonneg_left hw (show 0≤4*wilsonReserve by positivity [wilsonReserve_pos]),hp]

lemma finite_allocation {n : ℕ} {κ : Type*} [DecidableEq κ]
    (I : Finset κ) (S : κ→ Finset (Link 4 n)) (hdis : (I : Set κ).PairwiseDisjoint S)
    (j : ℕ) (K : Finset Frequency) (T : Finset (Plaquette 4 n)) (U : Field n) :
    (∑i∈I,finiteEnergy j K T (S i) U)≤ allocationBudget*SU2WilsonAssembly.ScaleTwo.totalAction n U :=
  (finiteEnergy_family_le I S hdis j K T U).trans (finiteMoment_le_action j K T U)

lemma summable_pairEnergy {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) :
    Summable (fun q : Frequency×Frequency=>pairEnergy j U p q.1 q.2) := by
  have hc:=(summable_factorCoefficient j p.2.1.1 p.2.1.2).norm
  apply Summable.of_norm_bounded ((hc.mul_of_nonneg hc
    (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)).mul_left 4)
  intro q
  rw [Real.norm_eq_abs,abs_of_nonneg (pairEnergy_nonneg j U p q.1 q.2)]
  simpa only [mul_assoc] using pairEnergy_le_four j U p q.1 q.2

lemma summable_touched_pairEnergy {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n)
    (S : Finset (Link 4 n)) : Summable (fun q : Frequency×Frequency=>
      if touches S (integerPairEdges p q.1 q.2) then pairEnergy j U p q.1 q.2 else 0) := by
  apply Summable.of_nonneg_of_le (fun q=>by
    split_ifs <;> first | exact pairEnergy_nonneg j U p q.1 q.2 | exact le_rfl)
    (fun q=>by split_ifs <;> first | exact le_rfl | exact pairEnergy_nonneg j U p q.1 q.2)
    (summable_pairEnergy j U p)

def regionalEnergy {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    (S : Finset (Link 4 n)) (U : Field n) : ℝ :=
  wilsonReserve*(∑p∈T,if touches S (support p) then action U p else 0)+
    ∑p∈T,∑'q : Frequency×Frequency,
      if touches S (integerPairEdges p q.1 q.2) then pairEnergy j U p q.1 q.2 else 0

private lemma diagonal_rectangles_tendsto :
    Tendsto (fun K : Finset Frequency=>K×ˢK) atTop atTop := by
  apply Monotone.tendsto_atTop_atTop
  · intro K L hKL
    exact product_subset_product hKL hKL
  · intro D
    refine ⟨D.image Prod.fst∪D.image Prod.snd,?_⟩
    exact (subset_product (s:=D)).trans (product_subset_product subset_union_left subset_union_right)

private lemma rectangular_tsum (f : Frequency×Frequency→ ℝ) (hf : Summable f) :
    Tendsto (fun K : Finset Frequency=>∑k∈K,∑h∈K,f (k,h)) atTop (𝓝 (∑'q,f q)) := by
  have h := hf.hasSum.comp diagonal_rectangles_tendsto
  change Tendsto (fun K : Finset Frequency=>∑q∈K×ˢK,f q) atTop (𝓝 (∑'q,f q)) at h
  simpa only [sum_product] using h

lemma finiteEnergy_tendsto {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    (S : Finset (Link 4 n)) (U : Field n) :
    Tendsto (fun K : Finset Frequency=>finiteEnergy j K T S U) atTop (𝓝 (regionalEnergy j T S U)) := by
  unfold finiteEnergy regionalEnergy
  apply Tendsto.add tendsto_const_nhds
  exact tendsto_finsetSum T (fun p _=>rectangular_tsum _ (summable_touched_pairEnergy j U p S))

lemma truncated_selected_tendsto {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (U : Field n) :
    Tendsto (fun K : Finset Frequency=>∑p∈T,truncatedEnergyTerm j K U p) atTop
      (𝓝 (integerEnergy j T U)) := by
  unfold integerEnergy
  apply tendsto_finsetSum
  intro p _
  have hf : Tendsto (fun K : Finset Frequency=>truncatedRow j K U p false) atTop
      (𝓝 (integerRow j U p false)) := (summable_integerRow j U p false).hasSum
  have ht : Tendsto (fun K : Finset Frequency=>truncatedRow j K U p true) atTop
      (𝓝 (integerRow j U p true)) := (summable_integerRow j U p true).hasSum
  exact tendsto_const_nhds.add (((hf.norm.pow 2).add (ht.norm.pow 2)).const_mul (1/2:ℝ))

lemma regionalEnergy_nonneg {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    (S : Finset (Link 4 n)) (U : Field n) : 0≤ regionalEnergy j T S U :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds (finiteEnergy_tendsto j T S U)
    (fun K=>finiteEnergy_nonneg j K T S U)

/-- Arbitrary group fields; neither physical regularity nor a root-coordinate bound is assumed. -/
theorem source_delta {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    (U W : Field n) (S : Finset (Link 4 n)) (heq : ∀e,e∉S→ U e=W e) :
    |integerEnergy j T U-integerEnergy j T W|≤ regionalEnergy j T S U+regionalEnergy j T S W := by
  exact le_of_tendsto_of_tendsto' ((truncated_selected_tendsto j T U).sub
    (truncated_selected_tendsto j T W)).abs
    ((finiteEnergy_tendsto j T S U).add (finiteEnergy_tendsto j T S W))
    (fun K=>finite_source_delta j K T U W S heq)

/-- All disjoint regions draw from one energy budget. The number of regions is absent. -/
theorem regional_allocation {n : ℕ} {κ : Type*} [DecidableEq κ]
    (I : Finset κ) (S : κ→ Finset (Link 4 n)) (hdis : (I : Set κ).PairwiseDisjoint S)
    (j : ℕ) (T : Finset (Plaquette 4 n)) (U : Field n) :
    (∑i∈I,regionalEnergy j T (S i) U)≤ allocationBudget*SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  apply le_of_tendsto' (tendsto_finsetSum I (fun i _=>finiteEnergy_tendsto j T (S i) U))
  intro K
  exact finite_allocation I S hdis j K T U

lemma regionalEnergy_le_action {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    (S : Finset (Link 4 n)) (U : Field n) :
    regionalEnergy j T S U≤ allocationBudget*SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  have hd : ((univ : Finset Unit) : Set Unit).PairwiseDisjoint (fun _=>S) := by
    intro i _ k _ hne
    exact (hne (Subsingleton.elim _ _)).elim
  simpa only [sum_const,card_univ,Fintype.card_unique,Nat.cast_one,one_smul] using
    regional_allocation (univ : Finset Unit) (fun _=>S) hd j T U

/-- Includes flat fields with nontrivial torus holonomy. -/
lemma regionalEnergy_flat {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    (S : Finset (Link 4 n)) (U : Field n) (hflat : SU2WilsonAssembly.ScaleTwo.totalAction n U=0) :
    regionalEnergy j T S U=0 := by
  have h:=regionalEnergy_le_action j T S U
  rw [hflat,mul_zero] at h
  exact le_antisymm h (regionalEnergy_nonneg j T S U)

lemma regionalEnergy_gauge {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n))
    (S : Finset (Link 4 n)) (U : Field n) (g : Site 4 n→ SU2) :
    regionalEnergy j T S (gaugeAct g U)=regionalEnergy j T S U := by
  simp only [regionalEnergy,action_gauge,pairEnergy_gauge]

lemma regionalEnergy_mono {n : ℕ} (j : ℕ) {T T' : Finset (Plaquette 4 n)} (hT : T⊆T')
    (S : Finset (Link 4 n)) (U : Field n) : regionalEnergy j T S U≤ regionalEnergy j T' S U := by
  unfold regionalEnergy
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ wilsonReserve_pos.le
    apply sum_le_sum_of_subset_of_nonneg hT
    intro p _ _
    split_ifs <;> first | exact action_nonneg U p | exact le_rfl
  · apply sum_le_sum_of_subset_of_nonneg hT
    intro p _ _
    apply tsum_nonneg
    intro q
    split_ifs <;> first | exact pairEnergy_nonneg j U p q.1 q.2 | exact le_rfl

/-- The allocation constant is covered by the already calibrated response budget. -/
lemma allocationBudget_le_hessian : allocationBudget≤ WilsonConditionalReference.referenceHessianBudget := by
  have hB : 0≤ WilsonKineticResponse.pairResponseBudget 3 := by
    unfold WilsonKineticResponse.pairResponseBudget
    positivity [WilsonKineticResponse.responseOrder_pos 3]
  unfold allocationBudget WilsonConditionalReference.referenceHessianBudget
  linarith only [hB,wilsonReserve_pos]

/-- The source rate is unchanged; its allocation is smaller than one sixty-fourth of the Wilson reserve. -/
lemma frozen_rate_allocation : WilsonKineticResponse.sourceRate*allocationBudget≤ wilsonReserve/64 := by
  have h := (mul_le_mul_of_nonneg_left allocationBudget_le_hessian
    WilsonKineticResponse.sourceRate_pos.le).trans WilsonWindingRegionalPayment.frozen_rate_hessian_nanobudget
  have hnum : (1:ℝ)/1000000000≤ wilsonReserve/64 := by norm_num [wilsonReserve]
  exact h.trans hnum

/-- For one common field, disjoint regions share one complete reference energy debit. -/
theorem frozen_allocation {n : ℕ} {κ : Type*} [DecidableEq κ]
    (I : Finset κ) (S : κ→ Finset (Link 4 n)) (hdis : (I : Set κ).PairwiseDisjoint S)
    (j : ℕ) (T : κ→ Finset (Plaquette 4 n)) (U : Field n) :
    WilsonKineticResponse.sourceRate*(∑i∈I,regionalEnergy j (T i) (S i) U)≤ integerEnergy j univ U/64 := by
  have hmono : (∑i∈I,regionalEnergy j (T i) (S i) U)≤ ∑i∈I,regionalEnergy j univ (S i) U :=
    sum_le_sum (fun i _=>regionalEnergy_mono j (subset_univ _) (S i) U)
  have h := mul_le_mul_of_nonneg_left
    (hmono.trans (regional_allocation I S hdis j univ U)) WilsonKineticResponse.sourceRate_pos.le
  have halloc:=mul_le_mul_of_nonneg_right frozen_rate_allocation
    (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg n U)
  have hlower:=div_le_div_of_nonneg_right (integerEnergy_lower j U) (by norm_num : (0:ℝ)≤64)
  nlinarith only [h,halloc,hlower]

/-- Each comparison field has its own explicit energy debit. Only the common-field side is allocated. -/
theorem source_delta_family {n : ℕ} {κ : Type*} [DecidableEq κ]
    (I : Finset κ) (S : κ→ Finset (Link 4 n)) (hdis : (I : Set κ).PairwiseDisjoint S)
    (j : ℕ) (T : κ→ Finset (Plaquette 4 n)) (U : Field n) (W : κ→ Field n)
    (heq : ∀i∈I,∀e,e∉S i→ U e=W i e) :
    WilsonKineticResponse.sourceRate*(∑i∈I,|integerEnergy j (T i) U-integerEnergy j (T i) (W i)|)≤
      integerEnergy j univ U/64+WilsonKineticResponse.sourceRate*(∑i∈I,regionalEnergy j (T i) (S i) (W i)) := by
  have h:=mul_le_mul_of_nonneg_left (sum_le_sum (fun i hi=>source_delta j (T i) U (W i) (S i) (heq i hi)))
    WilsonKineticResponse.sourceRate_pos.le
  rw [sum_add_distrib,mul_add] at h
  exact h.trans (_root_.add_le_add (frozen_allocation I S hdis j T U) (le_refl _))

/-- Pointwise absorption leaves 63/64 of the complete reference energy.
No comparison-field partition ratio is discarded. -/
theorem source_tilt_absorption {n : ℕ} {κ : Type*} [DecidableEq κ]
    (I : Finset κ) (S : κ→ Finset (Link 4 n)) (hdis : (I : Set κ).PairwiseDisjoint S)
    (j : ℕ) (T : κ→ Finset (Plaquette 4 n)) (U : Field n) (W : κ→ Field n)
    (heq : ∀i∈I,∀e,e∉S i→ U e=W i e) {β : ℝ} (hβ : 0≤β) :
    Real.exp (WilsonKineticResponse.sourceRate*β*
        (∑i∈I,|integerEnergy j (T i) U-integerEnergy j (T i) (W i)|)) *
      Real.exp (-β*integerEnergy j univ U)≤
    Real.exp (WilsonKineticResponse.sourceRate*β*(∑i∈I,regionalEnergy j (T i) (S i) (W i))) *
      Real.exp (-(63/64:ℝ)*β*integerEnergy j univ U) := by
  rw [←Real.exp_add,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h:=mul_le_mul_of_nonneg_left (source_delta_family I S hdis j T U W heq) hβ
  nlinarith only [h]

open SU2WilsonAveragedRooted SU2WilsonAveragedRegional

/-- Physical links changed by an actual regional Haar-coordinate replacement. -/
lemma rootedSection_agree_off {n : ℕ} (V : Field n) (S : Finset (RootIndex n))
    (u v : RootConfig n) (heq : ∀i,i∉S→ u i=v i) :
    ∀e,e∉S.image (rootLink n)→ rootedSection n V u e=rootedSection n V v e := by
  intro e he
  apply rootedSection_depends
  intro i hi
  apply heq i
  intro hs
  exact he (mem_image.mpr ⟨i,hs,(mem_rootSupport n e i).mp hi⟩)

/-- Disjoint actual Haar regions are disjoint physical link regions. -/
lemma rootLink_pairwiseDisjoint {n : ℕ} {κ : Type*} [DecidableEq κ]
    (I : Finset κ) (S : κ→ Finset (RootIndex n)) (hdis : (I : Set κ).PairwiseDisjoint S) :
    (I : Set κ).PairwiseDisjoint (fun i=>(S i).image (rootLink n)) := by
  intro i hi j hj hne
  apply disjoint_left.mpr
  intro e hei hej
  obtain ⟨r,hr,he⟩:=mem_image.mp hei
  obtain ⟨s,hs,hf⟩:=mem_image.mp hej
  have hrs:=rootLink_injective n (he.trans hf.symm)
  subst s
  exact disjoint_left.mp (hdis hi hj hne) hr hs

/-- Specialization to the actual regional Haar fields, with arbitrary retained field and exterior. -/
theorem rooted_source_delta_family {n : ℕ} {κ : Type*} [DecidableEq κ]
    (I : Finset κ) (S : κ→ Finset (RootIndex n)) (hdis : (I : Set κ).PairwiseDisjoint S)
    (j : ℕ) (T : κ→ Finset (Plaquette 4 (doubleIndex n))) (V : Field n)
    (u : RootConfig n) (v : κ→ RootConfig n) (heq : ∀i∈I,∀r,r∉S i→ u r=v i r) :
    WilsonKineticResponse.sourceRate*(∑i∈I,
        |integerEnergy j (T i) (rootedSection n V u)-integerEnergy j (T i) (rootedSection n V (v i))|)≤
      integerEnergy j univ (rootedSection n V u)/64+
        WilsonKineticResponse.sourceRate*(∑i∈I,regionalEnergy j (T i) ((S i).image (rootLink n))
          (rootedSection n V (v i))) :=
  source_delta_family I (fun i=>(S i).image (rootLink n)) (rootLink_pairwiseDisjoint I S hdis)
    j T (rootedSection n V u) (fun i=>rootedSection n V (v i))
    (fun i hi=>rootedSection_agree_off V (S i) u (v i) (heq i hi))

end Mettapedia.QuantumTheory.YangMills.WilsonWindingEnergyAllocation
