/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonReferenceBoundaryLocality
import Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingSources

/-!
# Positive finite-path approximation of the complete kinetic reference

Truncate each integer Fourier row before squaring. The resulting nonlinear
energy is continuous and gauge invariant, and retains the positive Wilson
reserve. Integer connectors are ordered; their windings are never replaced
by shortest paths. The exact signed tail is an absolutely summable pair sum.

For fields agreeing outside a finite link set `S`, the change in that tail
is at most `tailBudget * exp (-tailRate * N) * card S`. These constants are
chosen before torus volume, reference index and arbitrary group fields.
A coordinate cube of radius `N` gives positive terms supported within
lattice distance `4*N+4`, with explicit polynomial support cardinality.

The full and truncated conditional laws contain the identical normalized
averaged kernel and their own partition functions. Their normalized density
ratios are bounded in both directions by the exponential of the regional
tail cost. A logarithmic cutoff pays at most `exp (card S)`. An arbitrary
common positive continuous interaction factor can remain in both laws;
the same bound then compares nonnegative continuous regional insertions.

This controls reference truncation, not a generated remainder. Local
partition costs, retained-field debits, compatible allocation of bad-region
activities, boundary/cutoff responses and the full-Haar signed curvature
reserve still need estimates under the actual generated law.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Finset MeasureTheory
open scoped Classical Quaternion Topology InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonReferenceTruncation
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock SU2WilsonAveragedKernel
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration SU2WilsonAveragedPaths
open WilsonKineticReference WilsonKineticResponse WilsonKineticWinding WilsonKineticCompletion
open Mettapedia.Analysis.ExponentialLattice

abbrev Frequency := Fin 4→ℤ

def term {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) (k : Frequency) : ℍ :=
  realCoefficient j p.2.1.1 p.2.1.2 b k • chord (integerBased U p k)

def pair {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) (q : Frequency×Frequency) : ℝ :=
  (1/2:ℝ)*⟪term j U p b q.1,term j U p b q.2⟫_ℝ

lemma abs_pair {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) (q : Frequency×Frequency) :
    |pair j U p b q|≤2*‖factorCoefficient j p.2.1.1 p.2.1.2 q.1‖*‖factorCoefficient j p.2.1.1 p.2.1.2 q.2‖ := by
  have h1:=norm_integerTerm_le j U p b q.1
  have h2:=norm_integerTerm_le j U p b q.2
  have h3:=(abs_real_inner_le_norm (term j U p b q.1) (term j U p b q.2)).trans
    (mul_le_mul h1 h2 (norm_nonneg _) (by positivity : (0:ℝ)≤2*‖factorCoefficient j p.2.1.1 p.2.1.2 q.1‖))
  unfold pair
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  nlinarith only [h3]

lemma summable_pair {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) :
    Summable (pair j U p b) := by
  have hc:=(summable_factorCoefficient j p.2.1.1 p.2.1.2).norm
  apply Summable.of_norm_bounded ((hc.mul_of_nonneg hc (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)).mul_left 2)
  intro q
  simpa only [Real.norm_eq_abs,mul_assoc] using abs_pair j U p b q

lemma tsum_pair {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) :
    (∑'q,pair j U p b q)=(1/2:ℝ)*‖integerRow j U p b‖^2 := by
  have hs : HasSum (term j U p b) (integerRow j U p b):=(summable_integerRow j U p b).hasSum
  have hf (k : Frequency) : HasSum (fun h=>pair j U p b (k,h))
      ((1/2:ℝ)*⟪term j U p b k,integerRow j U p b⟫_ℝ) :=
    (hs.mapL (innerSL ℝ (term j U p b k))).mul_left _
  have ho:= (hs.mapL ((innerSL ℝ (E:=ℍ)).flip (integerRow j U p b))).mul_left (1/2:ℝ)
  have hh:=HasSum.prod_fiberwise (summable_pair j U p b).hasSum hf
  have he : (∑'q,pair j U p b q)=(1/2:ℝ)*⟪integerRow j U p b,integerRow j U p b⟫_ℝ := hh.unique ho
  simpa only [real_inner_self_eq_norm_sq] using he

def truncatedRow {n : ℕ} (j : ℕ) (K : Finset Frequency) (U : Field n) (p : Plaquette 4 n) (b : Bool) : ℍ :=
  ∑k∈K,term j U p b k

def truncatedEnergyTerm {n : ℕ} (j : ℕ) (K : Finset Frequency) (U : Field n) (p : Plaquette 4 n) : ℝ :=
  wilsonReserve*potential (holonomy (fun i=>U (linkAt p i)))+
    (1/2:ℝ)*(‖truncatedRow j K U p false‖^2+‖truncatedRow j K U p true‖^2)

def truncatedEnergy {n : ℕ} (j : ℕ) (K : Finset Frequency) (U : Field n) : ℝ :=
  ∑p : Plaquette 4 n,truncatedEnergyTerm j K U p

lemma truncatedEnergy_lower {n : ℕ} (j : ℕ) (K : Finset Frequency) (U : Field n) :
    wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction n U≤truncatedEnergy j K U := by
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply,mul_sum,truncatedEnergy]
  apply sum_le_sum
  intro p _
  change _≤wilsonReserve*potential (holonomy (fun i=>U (linkAt p i)))+_
  exact le_add_of_nonneg_right (by positivity)

lemma sum_pair {n : ℕ} (j : ℕ) (K : Finset Frequency) (U : Field n) (p : Plaquette 4 n) (b : Bool) :
    (∑q∈K×ˢK,pair j U p b q)=(1/2:ℝ)*‖truncatedRow j K U p b‖^2 := by
  rw [truncatedRow,←real_inner_self_eq_norm_sq,Finset.sum_product]
  simp only [sum_inner,inner_sum,pair,mul_sum]
  rw [sum_comm]

def tailPair {n : ℕ} (j : ℕ) (K : Finset Frequency) (U : Field n)
    (p : Plaquette 4 n) (b : Bool) (q : Frequency×Frequency) : ℝ :=
  if q∈K×ˢK then 0 else pair j U p b q

lemma summable_tailPair {n : ℕ} (j : ℕ) (K : Finset Frequency) (U : Field n)
    (p : Plaquette 4 n) (b : Bool) : Summable (tailPair j K U p b) := by
  have hc:=(summable_factorCoefficient j p.2.1.1 p.2.1.2).norm
  apply Summable.of_norm_bounded ((hc.mul_of_nonneg hc (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)).mul_left 2)
  intro q
  simp only [tailPair]
  split_ifs
  · simp only [norm_zero];positivity
  · simpa only [Real.norm_eq_abs,mul_assoc] using abs_pair j U p b q

lemma tsum_tailPair {n : ℕ} (j : ℕ) (K : Finset Frequency) (U : Field n)
    (p : Plaquette 4 n) (b : Bool) :
    (∑'q,tailPair j K U p b q)=(1/2:ℝ)*‖integerRow j U p b‖^2-
      (1/2:ℝ)*‖truncatedRow j K U p b‖^2 := by
  have h:=(summable_pair j U p b).sum_add_tsum_compl (s:=K×ˢK)
  rw [sum_pair,tsum_pair] at h
  change _+(∑'q : {q // q∉K×ˢK},pair j U p b q.val)=_ at h
  have he : (∑'q,tailPair j K U p b q)=∑'q : {q // q∉K×ˢK},pair j U p b q.val := by
    calc
      _=∑'q,({q : Frequency×Frequency | q∉K×ˢK} : Set (Frequency×Frequency)).indicator (pair j U p b) q := by
        apply tsum_congr
        intro q
        simp only [tailPair,Set.indicator,Set.mem_ofPred_eq]
        split_ifs <;> simp_all
      _=_:=(_root_.tsum_subtype {q : Frequency×Frequency | q∉K×ˢK} (pair j U p b)).symm

  rw [he]
  linarith only [h]

lemma energy_tail {n : ℕ} (j : ℕ) (K : Finset Frequency) (U : Field n) :
    integerEnergy j univ U-truncatedEnergy j K U=
      ∑p : Plaquette 4 n,∑b : Bool,∑'q,tailPair j K U p b q := by
  simp only [integerEnergy,truncatedEnergy,truncatedEnergyTerm,integerEnergyTerm,Fintype.sum_bool,
    tsum_tailPair]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  ring

lemma tailPair_depends {n : ℕ} (j : ℕ) (K : Finset Frequency) (U W : Field n)
    (p : Plaquette 4 n) (b : Bool) (q : Frequency×Frequency)
    (h : ∀e∈windingPairEdges p q.1 q.2,U e=W e) : tailPair j K U p b q=tailPair j K W p b q := by
  have h1:=integerBased_depends U W p q.1 (fun e he=>h e (mem_union_left _ (mem_union_left _ he)))
  have h2:=integerBased_depends U W p q.2 (fun e he=>h e (mem_union_right _ (mem_union_left _ he)))
  simp only [tailPair,pair,term,h1,h2]

lemma abs_tailPair {n : ℕ} (j : ℕ) (K : Finset Frequency) (U : Field n)
    (p : Plaquette 4 n) (b : Bool) (q : Frequency×Frequency) :
    |tailPair j K U p b q|≤2*‖factorCoefficient j p.2.1.1 p.2.1.2 q.1‖*
      ‖factorCoefficient j p.2.1.1 p.2.1.2 q.2‖ := by
  unfold tailPair
  split_ifs
  · simp only [abs_zero];positivity
  · exact abs_pair j U p b q


lemma pair_delta_bound {n : ℕ} (j : ℕ) (K : Finset Frequency) (U W : Field n)
    (S : Finset (Link 4 n)) (hUW : ∀e,e∉S→U e=W e)
    (p : Plaquette 4 n) (b : Bool) (q : Frequency×Frequency) :
    |tailPair j K U p b q-tailPair j K W p b q|≤
      ∑e∈S,if e∈windingPairEdges p q.1 q.2 then
        4*‖factorCoefficient j p.2.1.1 p.2.1.2 q.1‖*‖factorCoefficient j p.2.1.1 p.2.1.2 q.2‖ else 0 := by
  by_cases h : ∃e∈S,e∈windingPairEdges p q.1 q.2
  · obtain ⟨e,he,heD⟩:=h
    have ha:=abs_sub (tailPair j K U p b q) (tailPair j K W p b q)
    have hb:=abs_tailPair j K U p b q
    have hc:=abs_tailPair j K W p b q
    apply (show |tailPair j K U p b q-tailPair j K W p b q|≤
      4*‖factorCoefficient j p.2.1.1 p.2.1.2 q.1‖*‖factorCoefficient j p.2.1.1 p.2.1.2 q.2‖ from by linarith).trans
    simpa only [ite_eq_left heD] using single_le_sum (f:=fun e=>if e∈windingPairEdges p q.1 q.2 then
      4*‖factorCoefficient j p.2.1.1 p.2.1.2 q.1‖*‖factorCoefficient j p.2.1.1 p.2.1.2 q.2‖ else 0)
      (fun e _=>by split_ifs <;> positivity) he
  · rw [tailPair_depends j K U W p b q (fun e he=>hUW e (fun hs=>h ⟨e,hs,he⟩)),sub_self,abs_zero]
    exact sum_nonneg (fun e _=>by split_ifs <;> positivity)

def weightedCoefficient (j : ℕ) (pl : Plane 4) (k : Frequency) : ℝ :=
  Real.exp ((factorDecayRate/8)*(length k:ℝ))*‖factorCoefficient j pl.1.1 pl.1.2 k‖

def tailRate : ℝ:=factorDecayRate/16
lemma tailRate_pos : 0<tailRate := by unfold tailRate;positivity [factorDecayRate_pos]
def planeTailConstant : ℝ:=4*integerResponseOrder 1*Real.exp (3*factorDecayRate/16)
lemma planeTailConstant_pos : 0<planeTailConstant := by unfold planeTailConstant;positivity [integerResponseOrder_pos 1]

lemma plane_pair_delta {n : ℕ} (j : ℕ) (K : Finset Frequency) (N : ℕ)
    (hK : ∀k,k∉K→N≤length k) (U W : Field n) (S : Finset (Link 4 n))
    (hUW : ∀e,e∉S→U e=W e) (pl : Plane 4) (b : Bool) (q : Frequency×Frequency) :
    (∑x : Site 4 n,|tailPair j K U (x,pl) b q-tailPair j K W (x,pl) b q|)≤
      planeTailConstant*Real.exp (-tailRate*(N:ℝ))*
        (weightedCoefficient j pl q.1*weightedCoefficient j pl q.2)*S.card := by
  by_cases hq : q∈K×ˢK
  · simp only [tailPair,ite_eq_left hq,sub_self,abs_zero,sum_const_zero]
    unfold weightedCoefficient
    positivity [planeTailConstant_pos]
  · let C:=4*‖factorCoefficient j pl.1.1 pl.1.2 q.1‖*‖factorCoefficient j pl.1.1 pl.1.2 q.2‖
    have hC : 0≤C := by dsimp [C];positivity
    have hs : (∑x : Site 4 n,|tailPair j K U (x,pl) b q-tailPair j K W (x,pl) b q|)≤
        C*(windingPairCost q.1 q.2:ℝ)*S.card := by
      calc
        _≤∑x : Site 4 n,∑e∈S,if e∈windingPairEdges (x,pl) q.1 q.2 then C else 0:=
          sum_le_sum (fun x _=>pair_delta_bound j K U W S hUW (x,pl) b q)
        _=∑e∈S,(∑x : Site 4 n,if e∈windingPairEdges (x,pl) q.1 q.2 then (1:ℝ) else 0)*C:=by
          rw [sum_comm]
          apply sum_congr rfl
          intro e _
          rw [sum_mul]
          apply sum_congr rfl
          intro x _
          split_ifs <;> ring
        _≤∑e∈S,(windingPairCost q.1 q.2:ℝ)*C:=sum_le_sum (fun e _=>
          mul_le_mul_of_nonneg_right (windingPair_translation_count pl q.1 q.2 e) hC)
        _=_:=by simp only [sum_const,nsmul_eq_mul];ring
    have hp : (windingPairCost q.1 q.2:ℝ)≤ integerResponseOrder 1*Real.exp (3*factorDecayRate/16)*
        Real.exp (-(factorDecayRate/16)*(N:ℝ))*
          (Real.exp ((factorDecayRate/8)*(length q.1:ℝ))*Real.exp ((factorDecayRate/8)*(length q.2:ℝ))) := by
      by_cases h1 : q.1∈K
      · have h2 : q.2∉K:=fun h2=>hq (mem_product.mpr ⟨h1,h2⟩)
        simpa only [mul_zero,zero_mul,Real.exp_zero,one_mul,pow_one] using
          windingPairCost_weighted_tail q.1 q.2 1 N (ε:=0) (by positivity [factorDecayRate_pos]) (hK q.2 h2)
      · have hh:=windingPairCost_weighted_tail q.2 q.1 1 N (ε:=0)
          (by positivity [factorDecayRate_pos]) (hK q.1 h1)
        simp only [mul_zero,zero_mul,Real.exp_zero,one_mul,pow_one] at hh
        have he : windingPairCost q.2 q.1=windingPairCost q.1 q.2 := by unfold windingPairCost;omega
        rw [he,mul_comm (Real.exp ((factorDecayRate/8)*(length q.2:ℝ)))] at hh
        exact hh
    apply hs.trans
    have hb:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC) (Nat.cast_nonneg S.card : (0:ℝ)≤S.card)
    convert! hb using 1
    unfold C planeTailConstant weightedCoefficient tailRate
    ring


lemma plane_tail_increment {n : ℕ} (j : ℕ) (K : Finset Frequency) (N : ℕ)
    (hK : ∀k,k∉K→N≤length k) (U W : Field n) (S : Finset (Link 4 n))
    (hUW : ∀e,e∉S→U e=W e) (pl : Plane 4) (b : Bool) :
    (∑x : Site 4 n,∑'q,|tailPair j K U (x,pl) b q-tailPair j K W (x,pl) b q|)≤
      planeTailConstant*coefficientBudget^2*Real.exp (-tailRate*(N:ℝ))*S.card := by
  let a:=weightedCoefficient j pl
  have ha : Summable a:=summable_factorCoefficient_weighted j pl.1.1 pl.1.2
  have ha0 (k) : 0≤a k := by dsimp [a,weightedCoefficient];positivity
  have hp:=ha.mul_of_nonneg ha ha0 ha0
  let C:=planeTailConstant*Real.exp (-tailRate*(N:ℝ))*(S.card:ℝ)
  have hC : 0≤C := by dsimp [C];positivity [planeTailConstant_pos]
  have hs (x : Site 4 n) : Summable (fun q=>|tailPair j K U (x,pl) b q-tailPair j K W (x,pl) b q|):=
    ((summable_tailPair j K U (x,pl) b).sub (summable_tailPair j K W (x,pl) b)).abs
  have hsall : Summable (fun q=>∑x : Site 4 n,|tailPair j K U (x,pl) b q-tailPair j K W (x,pl) b q|) :=
    Summable.of_nonneg_of_le (fun q=>sum_nonneg (fun x _=>abs_nonneg _))
      (fun q=>by simpa only [C,mul_assoc,mul_comm,mul_left_comm] using plane_pair_delta j K N hK U W S hUW pl b q)
      (hp.mul_left C)
  rw [←Summable.tsum_finsetSum (fun x (_ : x∈(univ : Finset (Site 4 n)))=>hs x)]
  calc
    _≤∑'q : Frequency×Frequency,C*(a q.1*a q.2):=
      Summable.tsum_le_tsum (fun q=>by simpa only [C,mul_assoc,mul_comm,mul_left_comm] using (plane_pair_delta j K N hK U W S hUW pl b q)) hsall (hp.mul_left C)
    _=C*(∑'k,a k)^2:=by rw [tsum_mul_left,←ha.tsum_mul_tsum ha hp,pow_two]
    _≤C*coefficientBudget^2:=mul_le_mul_of_nonneg_left
      (by simpa only [pow_two] using (mul_self_le_mul_self (tsum_nonneg ha0) (tsum_factorCoefficient_weighted_le j pl.1.1 pl.1.2))) hC
    _=_:=by dsimp only [C];ring

def tailBudget : ℝ:=12*planeTailConstant*coefficientBudget^2
lemma tailBudget_pos : 0<tailBudget := by unfold tailBudget;positivity [planeTailConstant_pos,coefficientBudget_pos]

/-- Only paths touching the changed region contribute; no volume cost is charged. -/
theorem regional_tail_increment {n : ℕ} (j : ℕ) (K : Finset Frequency) (N : ℕ)
    (hK : ∀k,k∉K→N≤length k) (U W : Field n) (S : Finset (Link 4 n))
    (hUW : ∀e,e∉S→U e=W e) :
    |(integerEnergy j univ U-truncatedEnergy j K U)-
      (integerEnergy j univ W-truncatedEnergy j K W)|≤
      tailBudget*Real.exp (-tailRate*(N:ℝ))*S.card := by
  rw [energy_tail,energy_tail,←sum_sub_distrib]
  have ht (p : Plaquette 4 n) (b : Bool) :
      (∑'q,tailPair j K U p b q)-(∑'q,tailPair j K W p b q)=
        ∑'q,(tailPair j K U p b q-tailPair j K W p b q) :=
    ((summable_tailPair j K U p b).tsum_sub (summable_tailPair j K W p b)).symm
  have hsum : |∑p : Plaquette 4 n,((∑b : Bool,∑'q,tailPair j K U p b q)-
      ∑b : Bool,∑'q,tailPair j K W p b q)|≤
      ∑p : Plaquette 4 n,∑b : Bool,∑'q,|tailPair j K U p b q-tailPair j K W p b q| := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro p _
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro b _
    rw [ht]
    have h := norm_tsum_le_tsum_norm (((summable_tailPair j K U p b).sub (summable_tailPair j K W p b)).norm)
    exact h
  apply hsum.trans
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


def frequencyCube (N : ℕ) : Finset Frequency :=
  Fintype.piFinset (fun _ : Fin 4=>Finset.Icc (-(N:ℤ)) (N:ℤ))

lemma mem_frequencyCube (N : ℕ) (k : Frequency) :
    k∈frequencyCube N ↔ ∀i,|k i|≤(N:ℤ) := by
  simp only [frequencyCube,Fintype.mem_piFinset,Finset.mem_Icc,←abs_le]

lemma card_frequencyCube (N : ℕ) : (frequencyCube N).card=(2*N+1)^4 := by
  rw [frequencyCube,Fintype.card_piFinset_const,Int.card_Icc]
  congr 1
  omega

lemma length_le_of_mem_cube {N : ℕ} {k : Frequency} (hk : k∈frequencyCube N) :
    length k≤4*N := by
  have h (i : Fin 4) : (k i).natAbs≤N := by
    have hh := (mem_frequencyCube N k).mp hk i
    rw [←Int.natCast_natAbs] at hh
    exact_mod_cast hh
  simpa only [length,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    sum_le_sum (s:=univ) (fun i _=>h i)

lemma length_ge_of_not_mem_cube {N : ℕ} {k : Frequency} (hk : k∉frequencyCube N) :
    N≤length k := by
  by_contra h
  apply hk
  rw [mem_frequencyCube]
  intro i
  have hi : (k i).natAbs≤length k:=single_le_sum (f:=fun i=>(k i).natAbs) (fun i _=>Nat.zero_le _) (mem_univ i)
  rw [←Int.natCast_natAbs]
  exact_mod_cast hi.trans (Nat.le_of_lt (Nat.lt_of_not_ge h))

def truncatedSupport {n : ℕ} (K : Finset Frequency) (p : Plaquette 4 n) : Finset (Link 4 n) :=
  support p ∪ K.biUnion (integerBasedEdges p)

lemma truncatedRow_depends {n : ℕ} (j : ℕ) (K : Finset Frequency) (p : Plaquette 4 n)
    (b : Bool) (U W : Field n) (h : ∀e∈truncatedSupport K p,U e=W e) :
    truncatedRow j K U p b=truncatedRow j K W p b := by
  unfold truncatedRow
  apply sum_congr rfl
  intro k hk
  unfold term
  rw [integerBased_depends U W p k (fun e he=>h e (mem_union_right _ (mem_biUnion.mpr ⟨k,hk,he⟩)))]

lemma truncatedEnergyTerm_depends {n : ℕ} (j : ℕ) (K : Finset Frequency) (p : Plaquette 4 n)
    (U W : Field n) (h : ∀e∈truncatedSupport K p,U e=W e) :
    truncatedEnergyTerm j K U p=truncatedEnergyTerm j K W p := by
  have he : (fun i=>U (linkAt p i))=(fun i=>W (linkAt p i)) := by
    funext i
    exact h _ (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  simp only [truncatedEnergyTerm,he,truncatedRow_depends j K p false U W h,
    truncatedRow_depends j K p true U W h]

lemma truncatedRow_gauge {n : ℕ} (j : ℕ) (K : Finset Frequency) (g : Site 4 n→SU2)
    (U : Field n) (p : Plaquette 4 n) (b : Bool) :
    truncatedRow j K (gaugeAct g U) p b=frame (g p.1) (g p.1) (truncatedRow j K U p b) := by
  simp only [truncatedRow,term,map_sum,integerBased_gauge,conjugate_chord,map_smul]

lemma truncatedEnergy_gauge {n : ℕ} (j : ℕ) (K : Finset Frequency) (g : Site 4 n→SU2) (U : Field n) :
    truncatedEnergy j K (gaugeAct g U)=truncatedEnergy j K U := by
  unfold truncatedEnergy
  apply sum_congr rfl
  intro p _
  simp only [truncatedEnergyTerm,holonomy_gaugeAct,truncatedRow_gauge,(frame _ _).norm_map]
  have hh : potential (g p.1*holonomy (fun i=>U (linkAt p i))*(g p.1)⁻¹)=potential (holonomy (fun i=>U (linkAt p i))) :=
    (specialUnitaryWilsonPotential (Fin 2)).conjugation_invariant _ _
  rw [hh]

lemma card_truncatedSupport {n : ℕ} (N : ℕ) (p : Plaquette 4 n) :
    (truncatedSupport (frequencyCube N) p).card≤4+(2*N+1)^4*(4*N+4) := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (card_support_le p)
  apply card_biUnion_le.trans
  calc
    _≤∑k∈frequencyCube N,(4*N+4):=sum_le_sum (fun k hk=>
      (card_integerBasedEdges_le p k).trans (Nat.add_le_add_right (length_le_of_mem_cube hk) 4))
    _=_:=by rw [sum_const,card_frequencyCube];rfl

lemma truncatedSupport_radius {n : ℕ} (N : ℕ) (p : Plaquette 4 n) (e : Link 4 n)
    (he : e∈truncatedSupport (frequencyCube N) p) : dist e (p.1,(0:Fin 4))≤(4*N+4:ℝ) := by
  rcases mem_union.mp he with he|he
  · apply (WilsonKineticLocality.support_distance_le_one p e he).trans
    have : (0:ℝ)≤N:=Nat.cast_nonneg N
    linarith
  · obtain ⟨k,hk,he⟩:=mem_biUnion.mp he
    obtain ⟨T,hT,hx,_,ht⟩:=integerBasedEdges_network p k
    apply (ht.dist_le (hT he) hx).trans
    exact_mod_cast Nat.add_le_add_right (length_le_of_mem_cube hk) 4

@[fun_prop] lemma continuous_truncatedRow {n : ℕ} (j : ℕ) (K : Finset Frequency)
    (p : Plaquette 4 n) (b : Bool) : Continuous (fun U : Field n=>truncatedRow j K U p b) := by
  unfold truncatedRow term
  apply continuous_finsetSum
  intro k _
  fun_prop

@[fun_prop] lemma continuous_truncatedEnergy {n : ℕ} (j : ℕ) (K : Finset Frequency) :
    Continuous (truncatedEnergy (n:=n) j K) := by
  unfold truncatedEnergy truncatedEnergyTerm
  apply continuous_finsetSum
  intro p _
  unfold SU2WilsonBlockIntegration.potential holonomy
  fun_prop

open WilsonReferenceBoundaryLocality WilsonWeightComparison WilsonBlockElimination

def truncatedConditionalEnergy (n j : ℕ) (K : Finset Frequency) (β s : ℝ) (V : Field n)
    (S : Finset (Link 4 (doubleIndex n))) (ξ : Field (doubleIndex n)) : C(S→SU2,ℝ) :=
  ⟨fun u=>β*truncatedEnergy j K (Function.updateFinset ξ S u)+
    kernelCost n s V (Function.updateFinset ξ S u),by
      exact ((continuous_truncatedEnergy j K).const_mul β |>.add (continuous_kernelCost n s V)).comp
        (WilsonPinnedIntegral.continuous_updateFinset ξ S)⟩

def truncatedConditionalWeight (n j : ℕ) (K : Finset Frequency) (β s : ℝ) (V : Field n)
    (S : Finset (Link 4 (doubleIndex n))) (ξ : Field (doubleIndex n)) : C(S→SU2,ℝ) :=
  boltzmann 1 (truncatedConditionalEnergy n j K β s V S ξ)

lemma truncatedConditionalWeight_pos (n j : ℕ) (K : Finset Frequency) (β s : ℝ) (V : Field n)
    (S : Finset (Link 4 (doubleIndex n))) (ξ : Field (doubleIndex n)) (u : S→SU2) :
    0<truncatedConditionalWeight n j K β s V S ξ u:=Real.exp_pos _

lemma conditional_oscillation (n j : ℕ) (K : Finset Frequency) (N : ℕ)
    (hK : ∀k,k∉K→N≤length k) {β : ℝ} (hβ : 0≤β) (s : ℝ) (V : Field n)
    (S : Finset (Link 4 (doubleIndex n))) (ξ : Field (doubleIndex n)) (u v : S→SU2) :
    |conditionalEnergy n j β s V S ξ u-conditionalEnergy n j β s V S ξ v-
      truncatedConditionalEnergy n j K β s V S ξ u+truncatedConditionalEnergy n j K β s V S ξ v|≤
      β*(tailBudget*Real.exp (-tailRate*(N:ℝ))*S.card) := by
  have h:=regional_tail_increment j K N hK (Function.updateFinset ξ S u) (Function.updateFinset ξ S v) S
    (by intro e he;simp only [Function.updateFinset,dite_eq_right he])
  have he : conditionalEnergy n j β s V S ξ u-conditionalEnergy n j β s V S ξ v-
      truncatedConditionalEnergy n j K β s V S ξ u+truncatedConditionalEnergy n j K β s V S ξ v=
        β*((integerEnergy j univ (Function.updateFinset ξ S u)-truncatedEnergy j K (Function.updateFinset ξ S u))-
          (integerEnergy j univ (Function.updateFinset ξ S v)-truncatedEnergy j K (Function.updateFinset ξ S v))) := by
    dsimp only [conditionalEnergy,truncatedConditionalEnergy,ContinuousMap.coe_mk]
    ring
  rw [he,abs_mul,abs_of_nonneg hβ]
  exact mul_le_mul_of_nonneg_left h hβ

/-- Both conditional normalizers and the implementing kernel remain in the ratio. -/
theorem conditional_ratio_truncated (n j : ℕ) (K : Finset Frequency) (N : ℕ)
    (hK : ∀k,k∉K→N≤length k) {β : ℝ} (hβ : 0≤β) (s : ℝ) (V : Field n)
    (S : Finset (Link 4 (doubleIndex n))) (ξ : Field (doubleIndex n)) (u : S→SU2) :
    ratio volume (truncatedConditionalWeight n j K β s V S ξ) (conditionalWeight n j β s V S ξ)
      (truncatedConditionalWeight_pos n j K β s V S ξ) u≤
        Real.exp (β*(tailBudget*Real.exp (-tailRate*(N:ℝ))*S.card)) := by
  simpa only [truncatedConditionalWeight,conditionalWeight,one_mul] using
    ratio_le_of_energy_oscillation volume (conditionalEnergy n j β s V S ξ)
      (truncatedConditionalEnergy n j K β s V S ξ) (β:=1) (by norm_num)
        (conditional_oscillation n j K N hK hβ s V S ξ) u

theorem truncated_ratio_conditional (n j : ℕ) (K : Finset Frequency) (N : ℕ)
    (hK : ∀k,k∉K→N≤length k) {β : ℝ} (hβ : 0≤β) (s : ℝ) (V : Field n)
    (S : Finset (Link 4 (doubleIndex n))) (ξ : Field (doubleIndex n)) (u : S→SU2) :
    ratio volume (conditionalWeight n j β s V S ξ) (truncatedConditionalWeight n j K β s V S ξ)
      (conditionalWeight_pos n j β s V S ξ) u≤
        Real.exp (β*(tailBudget*Real.exp (-tailRate*(N:ℝ))*S.card)) := by
  have h (u v : S→SU2) := conditional_oscillation n j K N hK hβ s V S ξ v u
  have he (u v : S→SU2) :
      truncatedConditionalEnergy n j K β s V S ξ u-truncatedConditionalEnergy n j K β s V S ξ v-
        conditionalEnergy n j β s V S ξ u+conditionalEnergy n j β s V S ξ v=
      conditionalEnergy n j β s V S ξ v-conditionalEnergy n j β s V S ξ u-
        truncatedConditionalEnergy n j K β s V S ξ v+truncatedConditionalEnergy n j K β s V S ξ u := by ring
  simpa only [truncatedConditionalWeight,conditionalWeight,one_mul] using
    ratio_le_of_energy_oscillation volume (truncatedConditionalEnergy n j K β s V S ξ)
      (conditionalEnergy n j β s V S ξ) (β:=1) (by norm_num) (by intro u v;rw [he];exact h u v) u

def cutoff (β : ℝ) : ℕ:=⌈Real.log (1+tailBudget*β)/tailRate⌉₊

lemma cutoff_payment {β : ℝ} (hβ : 0≤β) :
    β*(tailBudget*Real.exp (-tailRate*(cutoff β:ℝ)))≤1 := by
  have hp : 0<1+tailBudget*β:=by positivity [tailBudget_pos]
  have hc : Real.log (1+tailBudget*β)/tailRate≤(cutoff β:ℝ):=Nat.le_ceil _
  have he : Real.exp (-tailRate*(cutoff β:ℝ))≤(1+tailBudget*β)⁻¹ := by
    rw [←Real.exp_log hp,←Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hh:=(div_le_iff₀ tailRate_pos).mp hc
    nlinarith only [hh]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he tailBudget_pos.le) hβ).trans
  have hh : β*(tailBudget*(1+tailBudget*β)⁻¹)=(tailBudget*β)/(1+tailBudget*β):=by ring
  rw [hh]
  apply (div_le_one hp).mpr
  linarith

lemma cutoff_logarithmic {β : ℝ} (hβ : 1≤β) :
    (cutoff β:ℝ)≤(Real.log (1+tailBudget)+Real.log β)/tailRate+1 := by
  have hb : 0<β:=lt_of_lt_of_le zero_lt_one hβ
  have hB : 0<1+tailBudget:=by positivity [tailBudget_pos]
  have hn : 0≤Real.log (1+tailBudget*β)/tailRate:=by
    apply div_nonneg (Real.log_nonneg (by nlinarith only [mul_nonneg tailBudget_pos.le hb.le])) tailRate_pos.le
  apply (Nat.ceil_lt_add_one hn).le.trans
  apply add_le_add _ le_rfl
  apply div_le_div_of_nonneg_right _ tailRate_pos.le
  rw [←Real.log_mul hB.ne' hb.ne']
  apply Real.log_le_log (by positivity [tailBudget_pos])
  nlinarith only [hβ]

theorem conditional_ratio_cutoff (n j : ℕ) {β : ℝ} (hβ : 0≤β) (s : ℝ) (V : Field n)
    (S : Finset (Link 4 (doubleIndex n))) (ξ : Field (doubleIndex n)) (u : S→SU2) :
    ratio volume (truncatedConditionalWeight n j (frequencyCube (cutoff β)) β s V S ξ)
      (conditionalWeight n j β s V S ξ)
      (truncatedConditionalWeight_pos n j (frequencyCube (cutoff β)) β s V S ξ) u≤Real.exp (S.card:ℝ) := by
  apply (conditional_ratio_truncated n j _ (cutoff β) (fun _ hk=>length_ge_of_not_mem_cube hk) hβ s V S ξ u).trans
  apply Real.exp_le_exp.mpr
  have h:=mul_le_mul_of_nonneg_right (cutoff_payment hβ) (Nat.cast_nonneg S.card : (0:ℝ)≤S.card)
  nlinarith only [h]


lemma truncatedConditionalWeight_eq (n j : ℕ) (K : Finset Frequency) (β s : ℝ) (V : Field n)
    (S : Finset (Link 4 (doubleIndex n))) (ξ : Field (doubleIndex n)) (u : S→SU2) :
    truncatedConditionalWeight n j K β s V S ξ u=
      Real.exp (-β*truncatedEnergy j K (Function.updateFinset ξ S u))*
        SU2WilsonAveragedBlock.density n s (V,Function.updateFinset ξ S u) := by
  change Real.exp (-1*(β*truncatedEnergy j K (Function.updateFinset ξ S u)+
      kernelCost n s V (Function.updateFinset ξ S u)))=_
  rw [show -1*(β*truncatedEnergy j K (Function.updateFinset ξ S u)+
      kernelCost n s V (Function.updateFinset ξ S u))=
    -β*truncatedEnergy j K (Function.updateFinset ξ S u)+
      -kernelCost n s V (Function.updateFinset ξ S u) by ring,Real.exp_add,exp_neg_kernelCost]

section CommonWeight
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- An identical positive factor stays in both normalized laws. -/
lemma ratio_mul_common_of_oscillation (E H A : C(X,ℝ)) (hA : ∀x,0<A x)
    {β δ : ℝ} (hβ : 0≤β) (h : ∀x y,|E x-E y-H x+H y|≤δ) (x : X) :
    ratio μ (A*boltzmann β H) (A*boltzmann β E)
      (fun x=>mul_pos (hA x) (boltzmann_pos β H x)) x≤Real.exp (β*δ) := by
  apply ratio_le_of_cross μ _ _ (fun x=>mul_pos (hA x) (boltzmann_pos β H x))
    (fun x=>mul_pos (hA x) (boltzmann_pos β E x))
  intro u v
  have he : Real.exp (-β*E u)*Real.exp (-β*H v)≤
      Real.exp (β*δ)*Real.exp (-β*H u)*Real.exp (-β*E v) := by
    rw [←Real.exp_add,←Real.exp_add,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh:=mul_le_mul_of_nonneg_left (abs_le.mp (h u v)).1 hβ
    nlinarith only [hh]
  have hh:=mul_le_mul_of_nonneg_left he (mul_pos (hA u) (hA v)).le
  simpa only [boltzmann,ContinuousMap.mul_apply,ContinuousMap.coe_mk,mul_assoc,mul_comm,mul_left_comm] using hh
end CommonWeight

/-- A common generated interaction stays explicit on both sides of the comparison. -/
theorem conditional_ratio_common_cutoff (n j : ℕ) {β : ℝ} (hβ : 0≤β) (s : ℝ) (V : Field n)
    (S : Finset (Link 4 (doubleIndex n))) (ξ : Field (doubleIndex n))
    (A : C(S→SU2,ℝ)) (hA : ∀u,0<A u) (u : S→SU2) :
    ratio volume (A*truncatedConditionalWeight n j (frequencyCube (cutoff β)) β s V S ξ)
      (A*conditionalWeight n j β s V S ξ)
      (fun v=>mul_pos (hA v) (truncatedConditionalWeight_pos n j _ β s V S ξ v)) u≤Real.exp (S.card:ℝ) := by
  have h:=ratio_mul_common_of_oscillation volume (conditionalEnergy n j β s V S ξ)
    (truncatedConditionalEnergy n j (frequencyCube (cutoff β)) β s V S ξ) A hA
      (β:=1) (by norm_num) (conditional_oscillation n j _ (cutoff β)
        (fun _ hk=>length_ge_of_not_mem_cube hk) hβ s V S ξ) u
  apply h.trans
  apply Real.exp_le_exp.mpr
  have hh:=mul_le_mul_of_nonneg_right (cutoff_payment hβ) (Nat.cast_nonneg S.card : (0:ℝ)≤S.card)
  nlinarith only [hh]

/-- The same regional insertion is compared under the two exactly normalized laws. -/
theorem conditional_expectation_common_cutoff (n j : ℕ) {β : ℝ} (hβ : 0≤β) (s : ℝ) (V : Field n)
    (S : Finset (Link 4 (doubleIndex n))) (ξ : Field (doubleIndex n))
    (A : C(S→SU2,ℝ)) (hA : ∀u,0<A u) (F : C(S→SU2,ℝ)) (hF : ∀u,0≤F u) :
    expectation volume (A*conditionalWeight n j β s V S ξ) F≤
      Real.exp (S.card:ℝ)*expectation volume
        (A*truncatedConditionalWeight n j (frequencyCube (cutoff β)) β s V S ξ) F :=
  expectation_le_of_ratio volume _ _ F
    (fun v=>mul_pos (hA v) (truncatedConditionalWeight_pos n j _ β s V S ξ v))
    (fun v=>mul_pos (hA v) (conditionalWeight_pos n j β s V S ξ v))
    (conditional_ratio_common_cutoff n j hβ s V S ξ A hA) hF

end Mettapedia.QuantumTheory.YangMills.WilsonReferenceTruncation
