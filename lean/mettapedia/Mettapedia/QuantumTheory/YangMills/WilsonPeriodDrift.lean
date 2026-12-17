import Mettapedia.ProbabilityTheory.Moments.Spherical
import Mettapedia.QuantumTheory.YangMills.CouplingDrift
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing

/-!
# The angular trace in period matching

We evaluate the homogeneous quartic integrand of the nonzero-mode
determinant on the three-sphere. The scalar term contains four matrices
in a specified order. The longitudinal correction is allowed an arbitrary
cubic column, without imposing the background equations of motion.

The approximation of the lattice symbol by its homogeneous part, the
frequency sum, and transport of the measured period are separate analytic
steps.
-/

noncomputable section
set_option autoImplicit false

open Matrix Finset Mettapedia.ProbabilityTheory.Spherical

namespace Mettapedia.QuantumTheory.YangMills.WilsonPeriodDrift

abbrev Angular := C(Direction (Fin 4), ℝ)

def quadratic (a : Fin 4 → Fin 4 → ℝ) : Angular :=
  ∑ i, ∑ j, a i j • (coord i * coord j)

def quartic (a : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Angular :=
  ∑ i, ∑ j, ∑ k, ∑ l, a i j k l • (coord i * coord j * coord k * coord l)

/-- The extra longitudinal column at a background which need not be stationary.
The two occurrences of the curvature in the spin term must both be kept. -/
theorem longitudinal_column {R : Type*} [Ring R] (D : Fin 4 → R) (i : Fin 4) :
    (-(∑ k, D k * D k)) * D i - D i * (-(∑ k, D k * D k)) -
      ∑ k, 2 * (D i * D k - D k * D i) * D k =
    ∑ k, (D k * (D i * D k - D k * D i) - (D i * D k - D k * D i) * D k) := by
  rw [neg_mul, mul_neg, sum_mul, mul_sum, ← sum_neg_distrib, ← sum_neg_distrib,
    ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by noncomm_ring

section Matrix

variable {ι : Type*} [Fintype ι]

abbrev ColorOp (ι : Type*) := Matrix ι ι ℝ
abbrev Background (ι : Type*) := Fin 4 → ColorOp ι

def bracket (A B : ColorOp ι) := A * B - B * A

def spin (A : Background ι) : ℝ :=
  ∑ i, ∑ j, trace (bracket (A i) (A j) * bracket (A i) (A j))

def orderFour (A : Background ι) (i j k l : Fin 4) :=
  trace (A i * A j * A k * A l)

def planar (A : Background ι) := ∑ i, ∑ j, orderFour A i i j j
def interleaved (A : Background ι) := ∑ i, ∑ j, orderFour A i j i j

/-- The noncommuting fourth coefficient of tr log of the scalar symbol. -/
def scalar (A : Background ι) : Angular :=
  (-planar A/2) • (1 : Angular) +
  (4 : ℝ) • quadratic (fun i j => ∑ k, orderFour A i j k k) -
  (4 : ℝ) • quartic (orderFour A)

/-- Coefficient of the extra longitudinal trace with an arbitrary column E. -/
def longitudinal (A E : Background ι) : Angular :=
  (4 : ℝ) • quadratic (fun i j => trace (A j * E i)) -
  (∑ i, trace (A i * E i)) • (1 : Angular)

def integrand (A E : Background ι) : Angular :=
  scalar A + spin A • (1 : Angular) - (1/2 : ℝ) • longitudinal A E

theorem longitudinal_zero (A E : Background ι) :
    mean (Fin 4) (longitudinal A E) = 0 := by
  rw [longitudinal, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mean_one,
    quadratic, mean_quadratic, Fintype.card_fin]
  push_cast
  ring

lemma cyclic (a b : ColorOp ι) : trace (a * b * b * a) = trace (a * a * b * b) := by
  rw [trace_mul_comm (a*b*b) a]
  simp only [Matrix.mul_assoc]

lemma spin_eq (A : Background ι) : spin A = 2 * (interleaved A - planar A) := by
  have he (a b : ColorOp ι) :
      trace (bracket a b * bracket a b) =
        2 * (trace (a * b * a * b) - trace (a * a * b * b)) := by
    have h₁ : trace (b * a * b * a) = trace (a * b * a * b) := by
      rw [trace_mul_comm (b*a*b) a]
      simp only [Matrix.mul_assoc]
    have h₂ : trace (b * a * a * b) = trace (a * a * b * b) := by
      rw [cyclic, Matrix.mul_assoc (b*b) a a, Matrix.mul_assoc (a*a) b b, trace_mul_comm]
    simp only [bracket, sub_mul, mul_sub, trace_sub, ← Matrix.mul_assoc, h₁, h₂, cyclic]
    ring
  simp only [spin, he, interleaved, planar, orderFour, sum_sub_distrib, ← mul_sum]

theorem scalar_mean (A : Background ι) :
    mean (Fin 4) (scalar A) = -spin A / 12 := by
  rw [scalar, map_sub, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, mean_one, quadratic, quartic, mean_quadratic, mean_quartic, Fintype.card_fin,
    spin_eq]
  have hc (i j : Fin 4) : orderFour A i j j i = orderFour A i i j j := cyclic _ _
  simp only [hc, sum_add_distrib, planar, interleaved, Nat.cast_ofNat]
  ring

theorem mean_integrand (A E : Background ι) :
    mean (Fin 4) (integrand A E) = 11/12 * spin A := by
  rw [integrand, map_sub, map_add, map_smul, map_smul, longitudinal_zero, scalar_mean,
    smul_eq_mul, smul_eq_mul, mean_one]
  ring

theorem vanishes_of_commuting (A E : Background ι)
    (h : ∀ i j, Commute (A i) (A j)) : mean (Fin 4) (integrand A E) = 0 := by
  have he (i j : Fin 4) : bracket (A i) (A j) = 0 := sub_eq_zero.mpr (h i j).eq
  simp [mean_integrand, spin, he]

end Matrix

section Quaternion

abbrev Vector3 := Fin 3 → ℝ

/-- Adjoint in imaginary quaternion coordinates. -/
def adj (x : Vector3) : ColorOp (Fin 3) :=
  !![0, -2*x 2, 2*x 1; 2*x 2, 0, -2*x 0; -2*x 1, 2*x 0, 0]

def curvature (x y : Vector3) : Vector3 := (2 : ℝ) • (x ⨯₃ y)

/-- One half the sum over unordered pairs. -/
def action (x : Fin 4 → Vector3) :=
  (∑ i, ∑ j, curvature (x i) (x j) ⬝ᵥ curvature (x i) (x j)) / 4

theorem adj_apply (x y : Vector3) : adj x *ᵥ y = curvature x y := by
  ext i
  fin_cases i <;>
    simp [adj, curvature, Matrix.mulVec, dotProduct, cross_apply, Fin.sum_univ_succ] <;> ring

theorem adj_bracket (x y : Vector3) : bracket (adj x) (adj y) = adj (curvature x y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj, curvature, bracket, cross_apply] <;> ring

theorem adj_trace (x : Vector3) : trace (adj x * adj x) = -8 * (x ⬝ᵥ x) := by
  simp [adj, trace, Fin.sum_univ_succ, dotProduct]
  ring

theorem spin_quaternion (x : Fin 4 → Vector3) :
    spin (fun i => adj (x i)) = -32 * action x := by
  simp only [spin, adj_bracket, adj_trace, ← mul_sum, action]
  ring

/-- Include the four-dimensional Fourier factor. This is the angular
calculation for the lattice normalization β = 4/g² in gauge coupling units. -/
theorem logarithm (x : Fin 4 → Vector3) (E : Background (Fin 3)) :
    2 * Real.pi ^ 2 / (2 * Real.pi) ^ 4 *
      mean (Fin 4) (integrand (fun i => adj (x i)) E) =
      -(4 * (2:ℝ)^2 * CouplingDrift.oneLoopCoefficient) * action x := by
  rw [mean_integrand, spin_quaternion, CouplingDrift.oneLoopCoefficient]
  field_simp
  ring

def probe (s t : ℝ) : Fin 4 → Vector3 :=
  ![![s,0,0], ![0,t,0], 0, 0]

theorem action_probe (s t : ℝ) : action (probe s t) = 2*s^2*t^2 := by
  simp [action, probe, curvature, Fin.sum_univ_succ, cross_apply, dotProduct]
  ring

end Quaternion

end Mettapedia.QuantumTheory.YangMills.WilsonPeriodDrift
