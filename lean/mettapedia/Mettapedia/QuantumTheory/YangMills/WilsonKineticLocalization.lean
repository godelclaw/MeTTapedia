/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKineticLocality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Regional localization of the positive Wilson kinetic reference

Scalar partitions of unity split the curvature rows of
`WilsonKineticReference.energy`. The exact signed interface keeps every
ordered SU(2) connector. Its absolute energy cost is controlled by the
Wilson action, uniformly in volume, reference depth and group background.

Cosine/sine cutoffs of the distance to any region have an explicit collar
radius for every prescribed relative energy error. Individual interface
pairs retain their original path supports. Their responses of every order
retain half the existing spatial rate and an explicit inverse-square
collar factor. All coincident endpoints and connector contacts are included.

This is the positive shortest-connector reference, not the full generated
Wilson action. The winding correction remains a separate interaction.
Masked curvature energies are nonnegative and gauge invariant; they are
not energies of independently replaced group fields. Their long connector
terms are retained, so no factorization of a Haar integral or normalized
regional partition-function comparison follows from this localization.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000
noncomputable section
open Finset Metric
open scoped Classical Quaternion Topology ContDiff InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticLocalization
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonAveragedBlock
open SU2WilsonAveragedPaths WilsonKineticReference WilsonKineticResponse
open SU2WilsonBlockIntegration SU2WilsonAveragedKernel

/-- The actual ordered curvature rows with a scalar mask on curvature endpoints. -/
def maskedRow {n : ℕ} (j : ℕ) (χ : Site 4 n → ℝ) (U : Field n)
    (p : Plaquette 4 n) (b : Bool) : ℍ :=
  ∑ y : Site 4 n, ((if b then (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).im
    else (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).re)*χ y) •
      WilsonKineticCompletion.chord (basedPlaquette U p.1 (y,p.2))

def maskedEnergyTerm {n : ℕ} (j : ℕ) (χ : Site 4 n → ℝ) (U : Field n)
    (p : Plaquette 4 n) : ℝ :=
  wilsonReserve*χ p.1^2*potential (holonomy (fun i => U (linkAt p i)))+
    (1/2:ℝ)*(‖maskedRow j χ U p false‖^2+‖maskedRow j χ U p true‖^2)

def maskedEnergy {n : ℕ} (j : ℕ) (χ : Site 4 n → ℝ) (U : Field n) : ℝ :=
  ∑ p : Plaquette 4 n, maskedEnergyTerm j χ U p

lemma maskedEnergyTerm_nonneg {n : ℕ} (j : ℕ) (χ : Site 4 n → ℝ) (U : Field n)
    (p : Plaquette 4 n) : 0≤maskedEnergyTerm j χ U p := by
  unfold maskedEnergyTerm
  positivity [(potential_bounds (holonomy (fun i => U (linkAt p i)))).1, wilsonReserve_pos]

lemma maskedEnergy_nonneg {n : ℕ} (j : ℕ) (χ : Site 4 n → ℝ) (U : Field n) :
    0≤maskedEnergy j χ U := sum_nonneg (fun p _ => maskedEnergyTerm_nonneg j χ U p)

lemma maskedRow_gauge {n : ℕ} (j : ℕ) (χ : Site 4 n → ℝ)
    (g : Site 4 n → SU2) (U : Field n) (p : Plaquette 4 n) (b : Bool) :
    maskedRow j χ (gaugeAct g U) p b=frame (g p.1) (g p.1) (maskedRow j χ U p b) := by
  simp only [maskedRow, basedPlaquette_gauge, WilsonKineticCompletion.conjugate_chord,
    map_sum, map_smul]

lemma maskedEnergy_gauge {n : ℕ} (j : ℕ) (χ : Site 4 n → ℝ)
    (g : Site 4 n → SU2) (U : Field n) :
    maskedEnergy j χ (gaugeAct g U)=maskedEnergy j χ U := by
  apply sum_congr rfl
  intro p _
  simp only [maskedEnergyTerm, holonomy_gaugeAct, maskedRow_gauge, (frame _ _).norm_map]
  have h : potential (g p.1*holonomy (fun i => U (linkAt p i))*(g p.1)⁻¹)=
      potential (holonomy (fun i => U (linkAt p i))) :=
    (specialUnitaryWilsonPotential (Fin 2)).conjugation_invariant _ _
  rw [h]

lemma maskedEnergyTerm_eq_pairs {n : ℕ} (j : ℕ) (χ : Site 4 n → ℝ)
    (U : Field n) (p : Plaquette 4 n) :
    maskedEnergyTerm j χ U p=wilsonReserve*χ p.1^2*
      potential (holonomy (fun i => U (linkAt p i)))+
        ∑ y : Site 4 n, ∑ z : Site 4 n, χ y*χ z*pairTerm j p y z U := by
  have hs (a : Site 4 n → ℝ) (v : Site 4 n → ℍ) :
      ‖∑ y, a y • v y‖^2=∑ y, ∑ z, a y*a z*⟪v y,v z⟫_ℝ := by
    rw [←real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro z _
    ring
  unfold maskedEnergyTerm maskedRow pairTerm pairCoefficient
  simp only [hs, Bool.false_eq_true, ↓reduceIte, mul_add,
    Finset.mul_sum, Finset.sum_add_distrib, add_mul]
  refine congrArg₂ (fun x y : ℝ => x + y) rfl ?_
  refine congrArg₂ (fun x y : ℝ => x + y) ?_ ?_ <;>
    (apply sum_congr rfl; intro y _; apply sum_congr rfl; intro z _; ring)

/-- The partition defect is nonnegative and vanishes on diagonal pairs. -/
def partitionDefect {ι : Type*} [Fintype ι] {n : ℕ}
    (χ : ι → Site 4 n → ℝ) (y z : Site 4 n) : ℝ := ∑ a, (χ a y-χ a z)^2

lemma partition_inner {ι : Type*} [Fintype ι] {n : ℕ}
    (χ : ι → Site 4 n → ℝ) (hχ : ∀ y, ∑ a, χ a y^2=1) (y z : Site 4 n) :
    (∑ a, χ a y*χ a z)-1=-(1/2:ℝ)*partitionDefect χ y z := by
  have he : partitionDefect χ y z=(∑ a, χ a y^2)+(∑ a, χ a z^2)-2*∑ a, χ a y*χ a z := by
    unfold partitionDefect
    simp only [mul_sum, ←sum_sub_distrib, ←sum_add_distrib]
    apply sum_congr rfl
    intro a _
    ring
  rw [hχ y,hχ z] at he
  linarith

/-- Exact signed interface at a reference-energy row. -/
def interfaceTerm {ι : Type*} [Fintype ι] {n : ℕ}
    (j : ℕ) (χ : ι → Site 4 n → ℝ) (U : Field n) (p : Plaquette 4 n) : ℝ :=
  -(1/2:ℝ)*∑ y : Site 4 n, ∑ z : Site 4 n,
    partitionDefect χ y z*pairTerm j p y z U

/-- Exact finite IMS identity for one row, retaining all ordered connectors. -/
theorem energyTerm_partition_identity {ι : Type*} [Fintype ι] {n : ℕ}
    (j : ℕ) (χ : ι → Site 4 n → ℝ) (hχ : ∀ y, ∑ a, χ a y^2=1)
    (U : Field n) (p : Plaquette 4 n) :
    (∑ a, maskedEnergyTerm j (χ a) U p)-energyTerm j U p=interfaceTerm j χ U p := by
  unfold interfaceTerm
  simp only [maskedEnergyTerm_eq_pairs, sum_add_distrib, energyTerm_eq_pairs]
  have hl : (∑ a, wilsonReserve*χ a p.1^2*potential (holonomy (fun i => U (linkAt p i))))=
      wilsonReserve*potential (holonomy (fun i => U (linkAt p i))) := by
    rw [←sum_mul, ←mul_sum, hχ p.1, mul_one]
  rw [hl, add_sub_add_left_eq_sub]
  rw [sum_comm]
  simp only [mul_sum]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  rw [sum_comm, ←sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  rw [←sum_mul]
  calc
    _=((∑ a, χ a y*χ a z)-1)*pairTerm j p y z U := by ring
    _=_ := by rw [partition_inner χ hχ]; ring

/-- Exact finite IMS identity for the noncommutative Wilson reference.
Only scalar masks are inserted; no connection, connector or Haar law is replaced. -/
theorem energy_partition_identity {ι : Type*} [Fintype ι] {n : ℕ}
    (j : ℕ) (χ : ι → Site 4 n → ℝ) (hχ : ∀ y, ∑ a, χ a y^2=1)
    (U : Field n) :
    (∑ a, maskedEnergy j (χ a) U)-energy j univ U=
      -(1/2:ℝ)*∑ p : Plaquette 4 n, ∑ y : Site 4 n, ∑ z : Site 4 n,
        partitionDefect χ y z*pairTerm j p y z U := by
  unfold maskedEnergy energy
  rw [sum_comm, ←sum_sub_distrib, mul_sum]
  exact sum_congr rfl (fun p _ => energyTerm_partition_identity j χ hχ U p)

/-- Half-rate weighted factor kernel. -/
def weightedKernel (n j : ℕ) (μ ν : Fin 4) (x y : Site 4 n) : ℝ :=
  Real.exp ((factorDecayRate/2)*dist (x,(0:Fin 4)) (y,(0:Fin 4)))*
    ‖factorKernel n j μ ν x y‖

lemma weightedKernel_nonneg (n j : ℕ) (μ ν : Fin 4) (x y : Site 4 n) :
    0≤weightedKernel n j μ ν x y := by unfold weightedKernel; positivity

lemma weightedKernel_row (n j : ℕ) (μ ν : Fin 4) (x : Site 4 n) :
    (∑ y, weightedKernel n j μ ν x y)≤kernelBudget := factorKernel_weighted_row_le n j μ ν x

lemma weightedKernel_column (n j : ℕ) (μ ν : Fin 4) (y : Site 4 n) :
    (∑ x, weightedKernel n j μ ν x y)≤kernelBudget := by
  have hp (x : Site 4 n) : weightedKernel n j μ ν x y≤
      80000*Real.exp (-(factorDecayRate/2)*dist (y,(0:Fin 4)) (x,(0:Fin 4))) := by
    unfold weightedKernel
    apply (mul_le_mul_of_nonneg_left (factorKernel_exp_decay n j μ ν x y) (Real.exp_nonneg _)).trans_eq
    rw [mul_left_comm, ←Real.exp_add, dist_comm (x,(0:Fin 4))]
    congr 2
    ring
  calc
    _≤∑ x, 80000*Real.exp (-(factorDecayRate/2)*dist (y,(0:Fin 4)) (x,(0:Fin 4))) :=
      sum_le_sum (fun x _ => hp x)
    _≤kernelBudget := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤80000)
      have h : (∑ x : Site 4 n, Real.exp (-(factorDecayRate/2)*dist (y,(0:Fin 4)) (x,(0:Fin 4))))≤
          ∑ e : Link 4 n, Real.exp (-(factorDecayRate/2)*dist (y,(0:Fin 4)) e) := by
        rw [Fintype.sum_prod_type]
        exact sum_le_sum (fun x _ => single_le_sum (fun _ _ => Real.exp_nonneg _) (mem_univ (0:Fin 4)))
      exact h.trans (sum_exp_dist_le (by decide) (by have h:=factorDecayRate_pos; positivity) (y,(0:Fin 4)))



private lemma distance_square_exp_bound {n : ℕ} {r : ℝ} (hr : 0<r) (x y z : Site 4 n) :
    dist (y,(0:Fin 4)) (z,(0:Fin 4))^2≤(2/r^2)*
      Real.exp (r*(dist (x,(0:Fin 4)) (y,(0:Fin 4))+dist (x,(0:Fin 4)) (z,(0:Fin 4)))) := by
  let d := dist (y,(0:Fin 4)) (z,(0:Fin 4))
  have hp := Real.pow_div_factorial_le_exp (r*d) (mul_nonneg hr.le dist_nonneg) 2
  norm_num [mul_pow] at hp
  have hpow : d^2≤(2/r^2)*Real.exp (r*d) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    nlinarith [hp]
  have ht : d≤dist (x,(0:Fin 4)) (y,(0:Fin 4))+dist (x,(0:Fin 4)) (z,(0:Fin 4)) := by
    simpa only [dist_comm (y,(0:Fin 4)) (x,(0:Fin 4))] using
      dist_triangle (y,(0:Fin 4)) (x,(0:Fin 4)) (z,(0:Fin 4))
  exact hpow.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hr.le)) (by positivity))

private lemma distance_square_bound {n : ℕ} (x y z : Site 4 n) :
    dist (y,(0:Fin 4)) (z,(0:Fin 4))^2≤(8/factorDecayRate^2)*
      (Real.exp ((factorDecayRate/2)*dist (x,(0:Fin 4)) (y,(0:Fin 4)))*
        Real.exp ((factorDecayRate/2)*dist (x,(0:Fin 4)) (z,(0:Fin 4)))) := by
  have h := distance_square_exp_bound (show 0<factorDecayRate/2 by have h:=factorDecayRate_pos; positivity) x y z
  rw [mul_add, Real.exp_add] at h
  convert h using 1
  ring

def pairEnvelope {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (y z : Site 4 n) (U : Field n) : ℝ :=
  weightedKernel n j p.2.1.1 p.2.1.2 p.1 y*weightedKernel n j p.2.1.1 p.2.1.2 p.1 z*
    (potential (holonomy (fun i => U (linkAt (y,p.2) i)))+
      potential (holonomy (fun i => U (linkAt (z,p.2) i))))

lemma pairEnvelope_nonneg {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (y z : Site 4 n) (U : Field n) :
    0≤pairEnvelope j p y z U := by
  unfold pairEnvelope
  exact mul_nonneg (mul_nonneg (weightedKernel_nonneg _ _ _ _ _ _) (weightedKernel_nonneg _ _ _ _ _ _))
    (add_nonneg (potential_bounds _).1 (potential_bounds _).1)

lemma distance_pairTerm_bound {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (y z : Site 4 n) (U : Field n) :
    dist (y,(0:Fin 4)) (z,(0:Fin 4))^2*|pairTerm j p y z U|≤
      (4/factorDecayRate^2)*pairEnvelope j p y z U := by
  calc
    _≤((8/factorDecayRate^2)*
        (Real.exp ((factorDecayRate/2)*dist (p.1,(0:Fin 4)) (y,(0:Fin 4)))*
          Real.exp ((factorDecayRate/2)*dist (p.1,(0:Fin 4)) (z,(0:Fin 4)))))*
        ((1/2:ℝ)*‖factorKernel n j p.2.1.1 p.2.1.2 p.1 y‖*
          ‖factorKernel n j p.2.1.1 p.2.1.2 p.1 z‖*
          (potential (holonomy (fun i => U (linkAt (y,p.2) i)))+
            potential (holonomy (fun i => U (linkAt (z,p.2) i))))) := by
      exact mul_le_mul (distance_square_bound p.1 y z) (abs_pairTerm_le_action j p y z U)
        (abs_nonneg _) (by positivity)
    _=_ := by unfold pairEnvelope weightedKernel; ring

lemma pairEnvelope_sum {n : ℕ} (j : ℕ) (U : Field n) :
    (∑ p : Plaquette 4 n, ∑ y : Site 4 n, ∑ z : Site 4 n, pairEnvelope j p y z U)≤
      2*kernelBudget^2*SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  have hr (p : Plaquette 4 n) : (∑ y : Site 4 n, ∑ z : Site 4 n, pairEnvelope j p y z U)≤
      2*kernelBudget*∑ y : Site 4 n, weightedKernel n j p.2.1.1 p.2.1.2 p.1 y*
        potential (holonomy (fun i => U (linkAt (y,p.2) i))) := by
    let g := fun y : Site 4 n => weightedKernel n j p.2.1.1 p.2.1.2 p.1 y
    let v := fun y : Site 4 n => potential (holonomy (fun i => U (linkAt (y,p.2) i)))
    have he : (∑ y, ∑ z, g y*g z*(v y+v z))=2*(∑ y,g y)*(∑ y,g y*v y) := by
      calc
        _=(∑ y,g y*v y)*(∑ z,g z)+(∑ y,g y)*(∑ z,g z*v z) := by
          simp only [mul_add, mul_sum, sum_mul, ←sum_add_distrib]
          apply sum_congr rfl
          intro y _
          apply sum_congr rfl
          intro z _
          ring
        _=_ := by ring
    change (∑ y,∑ z,g y*g z*(v y+v z))≤2*kernelBudget*(∑ y,g y*v y)
    rw [he]
    apply mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (weightedKernel_row _ _ _ _ _) (by norm_num))
    exact sum_nonneg (fun y _ => mul_nonneg (weightedKernel_nonneg _ _ _ _ _ _) (potential_bounds _).1)
  have hp (p : Plane 4) :
      (∑ x : Site 4 n, ∑ y : Site 4 n, weightedKernel n j p.1.1 p.1.2 x y*
        potential (holonomy (fun i => U (linkAt (y,p) i))))≤
      kernelBudget*∑ y : Site 4 n, potential (holonomy (fun i => U (linkAt (y,p) i))) := by
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro y _
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (weightedKernel_column n j p.1.1 p.1.2 y) (potential_bounds _).1
  have hsum : (∑ p : Plaquette 4 n, ∑ y : Site 4 n, weightedKernel n j p.2.1.1 p.2.1.2 p.1 y*
      potential (holonomy (fun i => U (linkAt (y,p.2) i))))≤
      kernelBudget*SU2WilsonAssembly.ScaleTwo.totalAction n U := by
    rw [Fintype.sum_prod_type, sum_comm, SU2WilsonAssembly.ScaleTwo.totalAction_apply,
      Fintype.sum_prod_type]
    conv_rhs => rw [sum_comm, mul_sum]
    exact sum_le_sum (fun p _ => hp p)
  calc
    _≤∑ p : Plaquette 4 n, 2*kernelBudget*∑ y : Site 4 n,
        weightedKernel n j p.2.1.1 p.2.1.2 p.1 y*potential (holonomy (fun i => U (linkAt (y,p.2) i))) :=
      sum_le_sum (fun p _ => hr p)
    _≤2*kernelBudget*(kernelBudget*SU2WilsonAssembly.ScaleTwo.totalAction n U) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) kernelBudget_nonneg)
    _=_ := by ring

/-- Independent of spatial volume, scale depth and SU(2) background. -/
def localizationBudget : ℝ := (4/factorDecayRate^2)*kernelBudget^2

lemma localizationBudget_nonneg : 0≤localizationBudget := by unfold localizationBudget; positivity

/-- A Lipschitz partition of curvature endpoints has an energy-relative interface cost.
The hypotheses concern only the scalar masks; every group background is allowed. -/
theorem energy_partition_bound {ι : Type*} [Fintype ι] {n : ℕ}
    (j : ℕ) (χ : ι → Site 4 n → ℝ) (hχ : ∀ y, ∑ a, χ a y^2=1)
    {a : ℝ} (ha : 0≤a)
    (hvar : ∀ y z, partitionDefect χ y z≤a*dist (y,(0:Fin 4)) (z,(0:Fin 4))^2)
    (U : Field n) :
    |(∑ i, maskedEnergy j (χ i) U)-energy j univ U|≤
      a*localizationBudget*SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  have ht (p : Plaquette 4 n) (y z : Site 4 n) :
      |partitionDefect χ y z*pairTerm j p y z U|≤
        (a*(4/factorDecayRate^2))*pairEnvelope j p y z U := by
    rw [abs_mul, abs_of_nonneg (show 0≤partitionDefect χ y z from sum_nonneg (fun i _ => sq_nonneg _))]
    calc
      _≤(a*dist (y,(0:Fin 4)) (z,(0:Fin 4))^2)*|pairTerm j p y z U| :=
        mul_le_mul_of_nonneg_right (hvar y z) (abs_nonneg _)
      _≤a*((4/factorDecayRate^2)*pairEnvelope j p y z U) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (distance_pairTerm_bound j p y z U) ha
      _=_ := by ring
  have hs : |∑ p : Plaquette 4 n, ∑ y : Site 4 n, ∑ z : Site 4 n,
      partitionDefect χ y z*pairTerm j p y z U|≤
      (a*(4/factorDecayRate^2))*(2*kernelBudget^2*SU2WilsonAssembly.ScaleTwo.totalAction n U) := by
    calc
      _≤∑ p : Plaquette 4 n, ∑ y : Site 4 n, ∑ z : Site 4 n,
          |partitionDefect χ y z*pairTerm j p y z U| := by
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun p _ =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun y _ => abs_sum_le_sum_abs _ _))))
      _≤∑ p : Plaquette 4 n, ∑ y : Site 4 n, ∑ z : Site 4 n,
          (a*(4/factorDecayRate^2))*pairEnvelope j p y z U :=
        sum_le_sum (fun p _ => sum_le_sum (fun y _ => sum_le_sum (fun z _ => ht p y z)))
      _≤_ := by
        simp only [←mul_sum]
        exact mul_le_mul_of_nonneg_left (pairEnvelope_sum j U) (by positivity)
  rw [energy_partition_identity j χ hχ, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤1/2)).trans_eq (by unfold localizationBudget; ring)



/-! ## Explicit regional cutoffs -/

/-- Distance cutoff of a region in the original circle-sup link pseudometric. -/
def regionPhase {n : ℕ} (R : ℝ) (X : Set (Link 4 n)) (y : Site 4 n) : ℝ :=
  min (Real.pi/2) (infDist (y,(0:Fin 4)) X/R)

/-- Cosine/sine masks, equal to `(1,0)` on the region and `(0,1)` beyond its collar. -/
def regionMask {n : ℕ} (R : ℝ) (X : Set (Link 4 n)) (b : Bool) (y : Site 4 n) : ℝ :=
  if b then Real.sin (regionPhase R X y) else Real.cos (regionPhase R X y)

lemma regionMask_partition {n : ℕ} (R : ℝ) (X : Set (Link 4 n)) (y : Site 4 n) :
    (∑ b : Bool, regionMask R X b y^2)=1 := by
  simp only [Fintype.sum_bool, regionMask, ↓reduceIte]
  exact Real.sin_sq_add_cos_sq _

lemma regionMask_inside {n : ℕ} {R : ℝ} (X : Set (Link 4 n)) (y : Site 4 n)
    (hy : (y,(0:Fin 4))∈X) :
    regionMask R X false y=1 ∧ regionMask R X true y=0 := by
  simp [regionMask, regionPhase, infDist_zero_of_mem hy, min_eq_right (by positivity : (0:ℝ)≤Real.pi/2)]

lemma regionMask_outside {n : ℕ} {R : ℝ} (hR : 0<R) (X : Set (Link 4 n)) (y : Site 4 n)
    (hy : (Real.pi/2)*R≤ infDist (y,(0:Fin 4)) X) :
    regionMask R X false y=0 ∧ regionMask R X true y=1 := by
  have h : regionPhase R X y=Real.pi/2 := min_eq_left ((le_div_iff₀ hR).mpr hy)
  simp [regionMask,h]

lemma regionPhase_variation {n : ℕ} {R : ℝ} (hR : 0<R) (X : Set (Link 4 n)) (y z : Site 4 n) :
    |regionPhase R X y-regionPhase R X z|≤dist (y,(0:Fin 4)) (z,(0:Fin 4))/R := by
  have hm := abs_min_sub_min_le_max (Real.pi/2) (infDist (y,(0:Fin 4)) X/R)
    (Real.pi/2) (infDist (z,(0:Fin 4)) X/R)
  simp only [sub_self, abs_zero, ←sub_div,
    abs_div, abs_of_pos hR] at hm
  rw [max_eq_right (div_nonneg (abs_nonneg _) hR.le)] at hm
  apply hm.trans
  apply div_le_div_of_nonneg_right _ hR.le
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    (lipschitz_infDist_pt X).dist_le_mul (y,(0:Fin 4)) (z,(0:Fin 4))

lemma regionMask_variation {n : ℕ} {R : ℝ} (hR : 0<R) (X : Set (Link 4 n)) (y z : Site 4 n) :
    partitionDefect (regionMask R X) y z≤(2/R^2)*dist (y,(0:Fin 4)) (z,(0:Fin 4))^2 := by
  have hs := (Real.abs_sin_sub_sin_le (regionPhase R X y) (regionPhase R X z)).trans
    (regionPhase_variation hR X y z)
  have hc := (Real.abs_cos_sub_cos_le (regionPhase R X y) (regionPhase R X z)).trans
    (regionPhase_variation hR X y z)
  have hs2 := sq_le_sq₀ (abs_nonneg _) (div_nonneg dist_nonneg hR.le) |>.mpr hs
  have hc2 := sq_le_sq₀ (abs_nonneg _) (div_nonneg dist_nonneg hR.le) |>.mpr hc
  simp only [sq_abs] at hs2 hc2
  simp only [partitionDefect,Fintype.sum_bool,regionMask,Bool.false_eq_true,↓reduceIte]
  calc
    _≤2*(dist (y,(0:Fin 4)) (z,(0:Fin 4))/R)^2 := by linarith
    _=_ := by ring

/-- Global nonlinear energy allocation into a region and its complement.
The collar scale is independent of volume, integration depth and background. -/
theorem region_energy_bound {n : ℕ} (j : ℕ) {R : ℝ} (hR : 0<R)
    (X : Set (Link 4 n)) (U : Field n) :
    |(∑ b : Bool, maskedEnergy j (regionMask R X b) U)-energy j univ U|≤
      (2*localizationBudget/R^2)*SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  convert energy_partition_bound j (regionMask R X) (regionMask_partition R X)
    (by positivity : 0≤2/R^2) (regionMask_variation hR X) U using 1
  ring

/-- An explicit volume- and depth-independent collar radius for a prescribed relative error. -/
def collarRadius (ε : ℝ) : ℝ := 1+Real.sqrt (2*localizationBudget/(wilsonReserve*ε))

lemma collarRadius_pos (ε : ℝ) : 0<collarRadius ε := by unfold collarRadius; positivity

lemma collarRadius_bound {ε : ℝ} (hε : 0<ε) :
    2*localizationBudget/(collarRadius ε)^2≤ε*wilsonReserve := by
  have h := Real.sq_sqrt (show 0≤2*localizationBudget/(wilsonReserve*ε) by positivity [wilsonReserve_pos,localizationBudget_nonneg])
  have ht : 2*localizationBudget/(wilsonReserve*ε)≤(collarRadius ε)^2 := by
    unfold collarRadius
    nlinarith [Real.sqrt_nonneg (2*localizationBudget/(wilsonReserve*ε))]
  have ht' := (div_le_iff₀ (mul_pos wilsonReserve_pos hε)).mp ht
  apply (div_le_iff₀ (sq_pos_of_pos (collarRadius_pos ε))).mpr
  nlinarith

/-- Both positive pieces together differ from the reference by at most `ε` of its energy.
This does not compare any normalized Haar partition functions. -/
theorem region_energy_relative {ε : ℝ} (hε : 0<ε) (n j : ℕ)
    (X : Set (Link 4 n)) (U : Field n) :
    |(∑ b : Bool, maskedEnergy j (regionMask (collarRadius ε) X b) U)-energy j univ U|≤
      ε*energy j univ U := by
  have he : wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction n U≤energy j univ U := by
    simpa only [SU2WilsonAssembly.ScaleTwo.totalAction_apply] using WilsonKineticReference.energy_lower j univ U
  have ha : 0≤SU2WilsonAssembly.ScaleTwo.totalAction n U := by
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
    exact sum_nonneg (fun p _ => (potential_bounds _).1)
  apply (region_energy_bound j (collarRadius_pos ε) X U).trans
  calc
    _≤(ε*wilsonReserve)*SU2WilsonAssembly.ScaleTwo.totalAction n U :=
      mul_le_mul_of_nonneg_right (collarRadius_bound hε) ha
    _≤ε*energy j univ U := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he hε.le



/-! ## Responses of the actual interface -/

lemma contDiff_interfaceTerm_rotation {ι : Type*} [Fintype ι] {n : ℕ}
    (j : ℕ) (χ : ι → Site 4 n → ℝ) (U : Field n) (p : Plaquette 4 n) :
    ContDiff ℝ ω (fun A => interfaceTerm j χ (rotate U A) p) := by
  exact contDiff_const.mul (ContDiff.sum (fun y _ => ContDiff.sum (fun z _ =>
    contDiff_const.mul (contDiff_pairTerm_rotation j U p y z))))

/-- Every order is controlled, with all contacts from ordered connectors retained.
The bound is per row; it is not the full generated-activity norm. -/
theorem interfaceTerm_response {ι : Type*} [Fintype ι] {n : ℕ}
    (j : ℕ) (χ : ι → Site 4 n → ℝ) {a : ℝ} (ha : 0≤a)
    (hvar : ∀ y z, partitionDefect χ y z≤a*dist (y,(0:Fin 4)) (z,(0:Fin 4))^2)
    (U : Field n) (p : Plaquette 4 n) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun A => interfaceTerm j χ (rotate U A) p) 0‖≤
      (a/responseRate^2)*pairResponseBudget k := by
  let f := fun (y z : Site 4 n) (A : Tangent n) => partitionDefect χ y z • pairTerm j p y z (rotate U A)
  let P := fun A => ∑ y : Site 4 n, ∑ z : Site 4 n, f y z A
  have hf (y z : Site 4 n) : ContDiff ℝ ω (f y z) :=
    (contDiff_pairTerm_rotation j U p y z).const_smul _
  have hP : ContDiff ℝ ω P := ContDiff.sum (fun y _ => ContDiff.sum (fun z _ => hf y z))
  have hdP : iteratedFDeriv ℝ k P 0=∑ y : Site 4 n, ∑ z : Site 4 n,
      partitionDefect χ y z • iteratedFDeriv ℝ k (fun A => pairTerm j p y z (rotate U A)) 0 := by
    unfold P
    rw [iteratedFDeriv_fun_sum_apply (fun y _ =>
      ((ContDiff.sum (fun z _ => hf y z)).of_le (by simp)).contDiffAt)]
    apply sum_congr rfl
    intro y _
    rw [iteratedFDeriv_fun_sum_apply (fun z _ => ((hf y z).of_le (by simp)).contDiffAt)]
    apply sum_congr rfl
    intro z _
    exact iteratedFDeriv_const_smul_apply' ((contDiff_pairTerm_rotation j U p y z).of_le (by simp)).contDiffAt
  have hc (y z : Site 4 n) : partitionDefect χ y z≤(a*(2/responseRate^2))*
      Real.exp (responseRate*(dist (p.1,(0:Fin 4)) (y,(0:Fin 4))+
        dist (p.1,(0:Fin 4)) (z,(0:Fin 4)))) := by
    exact (hvar y z).trans ((mul_le_mul_of_nonneg_left
      (distance_square_exp_bound responseRate_pos p.1 y z) ha).trans_eq (by ring))
  have hPb : ‖iteratedFDeriv ℝ k P 0‖≤(a*(2/responseRate^2))*pairResponseBudget k := by
    rw [hdP]
    calc
      _≤∑ y : Site 4 n, ∑ z : Site 4 n,
          ‖partitionDefect χ y z • iteratedFDeriv ℝ k (fun A => pairTerm j p y z (rotate U A)) 0‖ :=
        (norm_sum_le _ _).trans (sum_le_sum (fun y _ => norm_sum_le _ _))
      _≤∑ y : Site 4 n, ∑ z : Site 4 n,
          (a*(2/responseRate^2))*(Real.exp (responseRate*(dist (p.1,(0:Fin 4)) (y,(0:Fin 4))+
            dist (p.1,(0:Fin 4)) (z,(0:Fin 4))))*
            ‖iteratedFDeriv ℝ k (fun A => pairTerm j p y z (rotate U A)) 0‖) := by
        apply sum_le_sum
        intro y _
        apply sum_le_sum
        intro z _
        rw [norm_smul, Real.norm_of_nonneg (show 0≤partitionDefect χ y z from sum_nonneg (fun i _ => sq_nonneg _)), ←mul_assoc]
        exact mul_le_mul_of_nonneg_right (hc y z) (norm_nonneg _)
      _≤_ := by
        simp only [←mul_sum]
        exact mul_le_mul_of_nonneg_left (weighted_pair_response n j U p k) (by positivity)
  have he : (fun A => interfaceTerm j χ (rotate U A) p)=(fun A => -(1/2:ℝ) • P A) := rfl
  rw [he, iteratedFDeriv_const_smul_apply' (hP.of_le (by simp)).contDiffAt, norm_smul]
  norm_num only [Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  exact (mul_le_mul_of_nonneg_left hPb (by norm_num : (0:ℝ)≤1/2)).trans_eq (by ring)

theorem region_interface_response {n : ℕ} (j : ℕ) {R : ℝ} (hR : 0<R)
    (X : Set (Link 4 n)) (U : Field n) (p : Plaquette 4 n) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun A => interfaceTerm j (regionMask R X) (rotate U A) p) 0‖≤
      (2/(R^2*responseRate^2))*pairResponseBudget k := by
  convert interfaceTerm_response j (regionMask R X) (by positivity : 0≤2/R^2)
    (regionMask_variation hR X) U p k using 1
  ring



/-- One signed, ordered connector contribution to the interface. -/
def interfacePairTerm {ι : Type*} [Fintype ι] {n : ℕ}
    (j : ℕ) (χ : ι → Site 4 n → ℝ) (p : Plaquette 4 n) (y z : Site 4 n) (U : Field n) : ℝ :=
  (-(1/2:ℝ)*partitionDefect χ y z)*pairTerm j p y z U

lemma interfaceTerm_eq_sum {ι : Type*} [Fintype ι] {n : ℕ}
    (j : ℕ) (χ : ι → Site 4 n → ℝ) (U : Field n) (p : Plaquette 4 n) :
    interfaceTerm j χ U p=∑ y : Site 4 n, ∑ z : Site 4 n, interfacePairTerm j χ p y z U := by
  simp only [interfaceTerm,interfacePairTerm,mul_sum,mul_assoc]

/-- The interface retains a positive spatial rate, at every derivative order.
No distinctness assumptions exclude coincident endpoints or connector contacts. -/
theorem weighted_interface_response {ι : Type*} [Fintype ι] {n : ℕ}
    (j : ℕ) (χ : ι → Site 4 n → ℝ) {a : ℝ} (ha : 0≤a)
    (hvar : ∀ y z, partitionDefect χ y z≤a*dist (y,(0:Fin 4)) (z,(0:Fin 4))^2)
    (U : Field n) (p : Plaquette 4 n) (k : ℕ) :
    (∑ y : Site 4 n, ∑ z : Site 4 n,
      Real.exp ((responseRate/2)*(dist (p.1,(0:Fin 4)) (y,(0:Fin 4))+
        dist (p.1,(0:Fin 4)) (z,(0:Fin 4))))*
        ‖iteratedFDeriv ℝ k (fun A => interfacePairTerm j χ p y z (rotate U A)) 0‖)≤
      (4*a/responseRate^2)*pairResponseBudget k := by
  have hr : 0<responseRate/2 := by have h:=responseRate_pos; positivity
  have hp (y z : Site 4 n) :
      Real.exp ((responseRate/2)*(dist (p.1,(0:Fin 4)) (y,(0:Fin 4))+
        dist (p.1,(0:Fin 4)) (z,(0:Fin 4))))*
        ‖iteratedFDeriv ℝ k (fun A => interfacePairTerm j χ p y z (rotate U A)) 0‖≤
      (4*a/responseRate^2)*(Real.exp (responseRate*(dist (p.1,(0:Fin 4)) (y,(0:Fin 4))+
        dist (p.1,(0:Fin 4)) (z,(0:Fin 4))))*
        ‖iteratedFDeriv ℝ k (fun A => pairTerm j p y z (rotate U A)) 0‖) := by
    let D := dist (p.1,(0:Fin 4)) (y,(0:Fin 4))+dist (p.1,(0:Fin 4)) (z,(0:Fin 4))
    have hc : partitionDefect χ y z≤a*((2/(responseRate/2)^2)*Real.exp ((responseRate/2)*D)) :=
      (hvar y z).trans (mul_le_mul_of_nonneg_left (distance_square_exp_bound hr p.1 y z) ha)
    have hc' : Real.exp ((responseRate/2)*D)*((1/2:ℝ)*partitionDefect χ y z)≤
        (4*a/responseRate^2)*Real.exp (responseRate*D) := by
      calc
        _≤Real.exp ((responseRate/2)*D)*((1/2:ℝ)*(a*((2/(responseRate/2)^2)*Real.exp ((responseRate/2)*D)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by norm_num)) (Real.exp_nonneg _)
        _=_ := by
          have he : Real.exp (responseRate*D)=Real.exp ((responseRate/2)*D)*Real.exp ((responseRate/2)*D) := by
            rw [←Real.exp_add]
            congr 1
            ring
          rw [he]
          ring
    have he : (fun A => interfacePairTerm j χ p y z (rotate U A))=
        (fun A => (-(1/2:ℝ)*partitionDefect χ y z) • pairTerm j p y z (rotate U A)) := rfl
    rw [he,iteratedFDeriv_const_smul_apply' ((contDiff_pairTerm_rotation j U p y z).of_le (by simp)).contDiffAt,
      norm_smul,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/2),
      abs_of_nonneg (show 0≤partitionDefect χ y z from sum_nonneg (fun i _ => sq_nonneg _)),←mul_assoc,←mul_assoc]
    simpa only [D,mul_assoc] using mul_le_mul_of_nonneg_right hc'
      (norm_nonneg (iteratedFDeriv ℝ k (fun A : Tangent n => pairTerm j p y z (rotate U A)) 0))
  calc
    _≤∑ y : Site 4 n, ∑ z : Site 4 n,
        (4*a/responseRate^2)*(Real.exp (responseRate*(dist (p.1,(0:Fin 4)) (y,(0:Fin 4))+
          dist (p.1,(0:Fin 4)) (z,(0:Fin 4))))*
          ‖iteratedFDeriv ℝ k (fun A => pairTerm j p y z (rotate U A)) 0‖) :=
      sum_le_sum (fun y _ => sum_le_sum (fun z _ => hp y z))
    _≤_ := by
      simp only [←mul_sum]
      exact mul_le_mul_of_nonneg_left (weighted_pair_response n j U p k) (by positivity)



lemma interfacePairTerm_gauge {ι : Type*} [Fintype ι] {n : ℕ}
    (j : ℕ) (χ : ι → Site 4 n → ℝ) (p : Plaquette 4 n) (y z : Site 4 n)
    (g : Site 4 n → SU2) (U : Field n) :
    interfacePairTerm j χ p y z (gaugeAct g U)=interfacePairTerm j χ p y z U := by
  simp only [interfacePairTerm,pairTerm_gauge]

/-- Every component retains the original ordered finite path support.
The complete interface still sums over paths of all lengths. -/
lemma interfacePairTerm_depends {ι : Type*} [Fintype ι] {n : ℕ}
    (j : ℕ) (χ : ι → Site 4 n → ℝ) (p : Plaquette 4 n) (y z : Site 4 n)
    (U W : Field n) (h : ∀ e∈WilsonKineticLocality.pairEdges p y z, U e=W e) :
    interfacePairTerm j χ p y z U=interfacePairTerm j χ p y z W := by
  rw [interfacePairTerm, interfacePairTerm, WilsonKineticLocality.pairTerm_depends j p y z U W h]

theorem region_weighted_interface_response {n : ℕ} (j : ℕ) {R : ℝ} (hR : 0<R)
    (X : Set (Link 4 n)) (U : Field n) (p : Plaquette 4 n) (k : ℕ) :
    (∑ y : Site 4 n, ∑ z : Site 4 n,
      Real.exp ((responseRate/2)*(dist (p.1,(0:Fin 4)) (y,(0:Fin 4))+
        dist (p.1,(0:Fin 4)) (z,(0:Fin 4))))*
        ‖iteratedFDeriv ℝ k (fun A => interfacePairTerm j (regionMask R X) p y z (rotate U A)) 0‖)≤
      (8/(R^2*responseRate^2))*pairResponseBudget k := by
  convert weighted_interface_response j (regionMask R X) (by positivity : 0≤2/R^2)
    (regionMask_variation hR X) U p k using 1
  ring

lemma maskedEnergy_one {n : ℕ} (j : ℕ) (U : Field n) :
    maskedEnergy j (fun _ => 1) U=energy j univ U := by
  simp only [maskedEnergy,maskedEnergyTerm,maskedRow,mul_one,one_pow,energy,energyTerm,row]

lemma maskedEnergy_zero {n : ℕ} (j : ℕ) (U : Field n) :
    maskedEnergy j (fun _ => 0) U=0 := by
  simp [maskedEnergy,maskedEnergyTerm,maskedRow]

end Mettapedia.QuantumTheory.YangMills.WilsonKineticLocalization
