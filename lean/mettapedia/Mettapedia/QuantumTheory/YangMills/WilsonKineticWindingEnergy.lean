/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding
import Mathlib.Analysis.InnerProductSpace.PiL2
/-!
# Global action bound for the complete winding reference

The positive integer-path reference includes the entire ordered winding
interaction. At every depth and volume, for every SU(2) field, its energy lies
between `wilsonReserve * totalAction` and
`(wilsonReserve + 2 * coefficientBudget^2) * totalAction`.

Parallel transport is an isometry of the quaternion chord. Translation preserves
the counting norm, so the summable Fourier coefficient bound controls each full
integer row without a volume factor. No small-field restriction is used.

This is a value comparison for the declared nonlinear kinetic reference. It
does not identify that reference with a generated nonlinear action or bound
its normalized partition ratios under an arbitrary generated prior.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 512
open Finset
open scoped Classical Quaternion Topology InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAveragedKernel SU2WilsonAveragedPaths SU2WilsonAveragedBlock
open WilsonKineticReference WilsonKineticCompletion

lemma norm_chord_integerBased_sq {n : ℕ} (U : Field n) (p : Plaquette 4 n) (k : Fin 4→ℤ) :
    ‖chord (integerBased U p k)‖^2=2*potential (holonomy (fun i=>U (linkAt (p.1+residue n k,p.2) i))) := by
  rw [integerBased,conjugate_chord,(frame _ _).norm_map]
  exact norm_quaternion_sub_one_sq _

abbrev RowSpace (n : ℕ) := PiLp 2 (fun _ : Site 4 n=>ℍ)

def rowVector {n : ℕ} (j : ℕ) (U : Field n) (p : Plane 4) (b : Bool) (k : Fin 4→ℤ) : RowSpace n :=
  WithLp.toLp 2 (fun x=>realCoefficient j p.1.1 p.1.2 b k • chord (integerBased U (x,p) k))

def planeAction {n : ℕ} (U : Field n) (p : Plane 4) : ℝ:=
  ∑x : Site 4 n,potential (holonomy (fun i=>U (linkAt (x,p) i)))

lemma planeAction_nonneg {n : ℕ} (U : Field n) (p : Plane 4) : 0≤planeAction U p :=
  sum_nonneg (fun _ _=>(potential_bounds _).1)

lemma norm_rowVector_sq {n : ℕ} (j : ℕ) (U : Field n) (p : Plane 4) (b : Bool) (k : Fin 4→ℤ) :
    ‖rowVector j U p b k‖^2=|realCoefficient j p.1.1 p.1.2 b k|^2*(2*planeAction U p) := by
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑x : Site 4 n, ‖realCoefficient j p.1.1 p.1.2 b k • chord (integerBased U (x,p) k)‖^2)=_
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,norm_chord_integerBased_sq,←mul_sum]
  have h : (∑x : Site 4 n,potential (holonomy (fun i=>U (linkAt (x+residue n k,p) i)) ))=planeAction U p :=
    Equiv.sum_comp (Equiv.addRight (residue n k)) (fun x=>potential (holonomy (fun i=>U (linkAt (x,p) i))))
  rw [h]

lemma norm_rowVector_le {n : ℕ} (j : ℕ) (U : Field n) (p : Plane 4) (b : Bool) (k : Fin 4→ℤ) :
    ‖rowVector j U p b k‖≤‖factorCoefficient j p.1.1 p.1.2 k‖*Real.sqrt (2*planeAction U p) := by
  have he : ‖rowVector j U p b k‖=|realCoefficient j p.1.1 p.1.2 b k| * Real.sqrt (2*planeAction U p) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) (planeAction_nonneg U p))]
    exact norm_rowVector_sq j U p b k
  rw [he]
  exact mul_le_mul_of_nonneg_right (abs_realCoefficient_le _ _ _ _ _) (Real.sqrt_nonneg _)

lemma summable_rowVector {n : ℕ} (j : ℕ) (U : Field n) (p : Plane 4) (b : Bool) :
    Summable (rowVector j U p b) := by
  exact Summable.of_norm_bounded
    ((summable_factorCoefficient j p.1.1 p.1.2).norm.mul_right _)
    (norm_rowVector_le j U p b)

lemma rowVector_tsum {n : ℕ} (j : ℕ) (U : Field n) (p : Plane 4) (b : Bool) :
    (∑'k,rowVector j U p b k)=WithLp.toLp 2 (fun x=>integerRow j U (x,p) b) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Site 4 n=>ℍ)).injective
  rw [ContinuousLinearEquiv.map_tsum]
  funext x
  rw [Pi.tsum_apply ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Site 4 n=>ℍ)).summable.mpr
    (summable_rowVector j U p b))]
  rfl

lemma integerRow_plane_sq_le {n : ℕ} (j : ℕ) (U : Field n) (p : Plane 4) (b : Bool) :
    (∑x : Site 4 n, ‖integerRow j U (x,p) b‖^2)≤2*coefficientBudget^2*planeAction U p := by
  have hnorm : ‖∑'k,rowVector j U p b k‖≤coefficientBudget*Real.sqrt (2*planeAction U p) := by
    calc
      _≤∑'k,‖rowVector j U p b k‖ := norm_tsum_le_tsum_norm (summable_rowVector j U p b).norm
      _≤∑'k,‖factorCoefficient j p.1.1 p.1.2 k‖*Real.sqrt (2*planeAction U p) :=
        Summable.tsum_le_tsum (norm_rowVector_le j U p b) (summable_rowVector j U p b).norm
          ((summable_factorCoefficient j p.1.1 p.1.2).norm.mul_right _)
      _≤_ := by
        rw [tsum_mul_right]
        exact mul_le_mul_of_nonneg_right (tsum_factorCoefficient_norm_le _ _ _) (Real.sqrt_nonneg _)
  have hs:=mul_self_le_mul_self (norm_nonneg _) hnorm
  rw [←pow_two,←pow_two,rowVector_tsum,mul_pow,Real.sq_sqrt (by positivity [planeAction_nonneg U p]),
    PiLp.norm_sq_eq_of_L2] at hs
  simpa only [PiLp.toLp_apply,mul_left_comm,mul_assoc] using hs

/-- The nonlinear reference with every integer winding connector retained. -/
def integerEnergy {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (U : Field n) : ℝ :=
  ∑p∈T,integerEnergyTerm j U p

@[fun_prop] lemma continuous_integerEnergy {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) :
    Continuous (integerEnergy j T) := by
  have hp (p : Plaquette 4 n) : Continuous (fun U : Field n=>potential (holonomy (fun i=>U (linkAt p i)))) :=
    potential.continuous.comp (by unfold holonomy;fun_prop)
  unfold integerEnergy integerEnergyTerm
  apply continuous_finsetSum
  intro p _
  exact (continuous_const.mul (hp p)).add (continuous_const.mul
    (((continuous_integerRow j p false).norm.pow 2).add ((continuous_integerRow j p true).norm.pow 2)))

lemma integerEnergy_nonneg {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (U : Field n) :
    0≤ integerEnergy j T U :=
  sum_nonneg (fun p _=>(mul_nonneg wilsonReserve_pos.le (potential_bounds _).1).trans
    (integerEnergyTerm_lower j U p))

lemma integerEnergy_mono {n : ℕ} (j : ℕ) {T T' : Finset (Plaquette 4 n)} (h : T⊆T') (U : Field n) :
    integerEnergy j T U≤ integerEnergy j T' U :=
  sum_le_sum_of_subset_of_nonneg h (fun p _ _=>
    (mul_nonneg wilsonReserve_pos.le (potential_bounds _).1).trans (integerEnergyTerm_lower j U p))

lemma integerEnergy_gauge {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (U : Field n) (g : Site 4 n→SU2) :
    integerEnergy j T (gaugeAct g U)=integerEnergy j T U := by
  unfold integerEnergy
  simp only [integerEnergyTerm_gauge]

lemma integerEnergy_lower {n : ℕ} (j : ℕ) (U : Field n) :
    wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction n U≤ integerEnergy j univ U := by
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply,mul_sum]
  exact sum_le_sum (fun p _=>integerEnergyTerm_lower j U p)

def integerEnergyUpper : ℝ := wilsonReserve+2*coefficientBudget^2
lemma integerEnergyUpper_pos : 0< integerEnergyUpper :=
  add_pos_of_pos_of_nonneg wilsonReserve_pos (mul_nonneg (by norm_num) (sq_nonneg _))

/-- The complete winding reference is controlled by the Wilson action at every depth and volume. -/
theorem integerEnergy_upper {n : ℕ} (j : ℕ) (U : Field n) :
    integerEnergy j univ U≤ integerEnergyUpper*SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  have hp (p : Plane 4) :
      (∑x : Site 4 n,integerEnergyTerm j U (x,p))≤ integerEnergyUpper*planeAction U p := by
    simp only [integerEnergyTerm,sum_add_distrib,←mul_sum]
    have h0:=integerRow_plane_sq_le j U p false
    have h1:=integerRow_plane_sq_le j U p true
    unfold planeAction at *
    unfold integerEnergyUpper
    linarith only [h0,h1]
  unfold integerEnergy
  rw [Fintype.sum_prod_type,sum_comm,SU2WilsonAssembly.ScaleTwo.totalAction_apply,Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm,mul_sum]
  exact sum_le_sum (fun p _=>hp p)

lemma integerEnergy_eq_completed {n : ℕ} (j : ℕ) (T : Finset (Plaquette 4 n)) (U : Field n) :
    integerEnergy j T U=WilsonKineticReference.energy j T U+∑p∈T,kineticHolonomyTerm j U p := by
  unfold integerEnergy WilsonKineticReference.energy
  rw [←sum_add_distrib]
  exact sum_congr rfl (fun p _=>(energyTerm_add_kineticHolonomyTerm j U p).symm)

end Mettapedia.QuantumTheory.YangMills.WilsonKineticWinding
