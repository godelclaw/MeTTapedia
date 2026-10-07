import Mettapedia.QuantumTheory.YangMills.WilsonMaxwellBlock
import Mathlib.Analysis.Normed.Group.Seminorm

/-!
# Nonlinear gauge control inside the scale-two Wilson fiber

Coordinate paths based at the even sites fix the redundant group-valued
variables without changing the coarse ordered products. Local plaquette
holonomies control the remaining links. All matrix norms below are Frobenius
norms, and the group products retain their order.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical BigOperators Matrix.Norms.Frobenius

namespace Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot
open WilsonMaxwellBlock

theorem matrixSquare_eq_trace (A : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixSquare A = (Matrix.trace (star A * A)).re := by
  simp [matrixSquare, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.sq_norm,
    Complex.normSq_apply, Complex.mul_re]
  ring

theorem norm_mul_left (U : SU2) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖U.val * A‖ = ‖A‖ := by
  have hu : star U.val * U.val = 1 := by
    simpa only [← Matrix.star_eq_inv, Matrix.specialUnitaryGroup.coe_star,
      Submonoid.coe_mul, Submonoid.coe_one] using
      congrArg Subtype.val (inv_mul_cancel U)
  have hs : ‖U.val * A‖ ^ 2 = ‖A‖ ^ 2 := by
    simp only [LocalRemainder.norm_sq_eq_matrixSquare, matrixSquare_eq_trace,
      star_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U.val), hu, one_mul]
  nlinarith [norm_nonneg (U.val * A), norm_nonneg A]

theorem norm_mul_right (A : Matrix (Fin 2) (Fin 2) ℂ) (U : SU2) :
    ‖A * U.val‖ = ‖A‖ := by
  have h := norm_mul_left (star U) (star A)
  simpa only [Matrix.specialUnitaryGroup.coe_star, ← star_mul, norm_star] using h

/-- Chordal distance to the identity, with no change of matrix norm. -/
def length : GroupSeminorm SU2 where
  toFun U := ‖U.val - 1‖
  map_one' := by simp
  mul_le' U V := by
    change ‖U.val * V.val - 1‖ ≤ ‖U.val - 1‖ + ‖V.val - 1‖
    calc
      _ = ‖(U.val - 1) * V.val + (V.val - 1)‖ := by congr 1; noncomm_ring
      _ ≤ ‖(U.val - 1) * V.val‖ + ‖V.val - 1‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul_right]
  inv' U := by
    change ‖(U⁻¹).val - 1‖ = ‖U.val - 1‖
    rw [← Matrix.star_eq_inv, Matrix.specialUnitaryGroup.coe_star]
    simpa only [star_sub, star_one] using norm_star (U.val - 1)

theorem length_conjugate (g U : SU2) : length (g * U * g⁻¹) = length U := by
  change ‖(g * U * g⁻¹).val - 1‖ = ‖U.val - 1‖
  have hg : g.val * (g⁻¹).val = 1 := by
    exact congrArg Subtype.val (mul_inv_cancel g)
  have he : (g * U * g⁻¹).val - 1 = g.val * (U.val - 1) * (g⁻¹).val := by
    simp only [Submonoid.coe_mul]
    rw [mul_sub, sub_mul, mul_one, hg]
  rw [he, norm_mul_right, norm_mul_left]

theorem length_sq_potential (U : SU2) :
    length U ^ 2 = 4 * SU2WilsonBlockIntegration.potential U := by
  change ‖U.val - 1‖ ^ 2 = _
  rw [LocalRemainder.norm_sq_eq_matrixSquare, potential_eq_matrixSquare]
  ring

theorem seminorm_triangle {E : Type*} [Group E] (δ : GroupSeminorm E) (a b c : E) :
    δ (a * c⁻¹) ≤ δ (a * b⁻¹) + δ (b * c⁻¹) := by
  calc
    _ = δ ((a * b⁻¹) * (b * c⁻¹)) := by congr 1; group
    _ ≤ _ := map_mul_le_add δ _ _

theorem seminorm_swap {E : Type*} [Group E] (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (s a b c d t : E) :
    δ ((s * a * b * t) * (s * d * c * t)⁻¹) = δ (a * b * c⁻¹ * d⁻¹) := by
  calc
    _ = δ (s * (a * b * c⁻¹ * d⁻¹) * s⁻¹) := by congr 1; group
    _ = _ := hc _ _

namespace Cell
open WilsonMaxwellBlock.Cell

abbrev Field (E : Type*) := BlockVertex → Fin 4 → E

variable {E : Type*} [Group E]

/-- The ordered coordinate path, starting at the even corner of the face. -/
def transport (U : Field E) (v : BlockVertex) : E :=
  (if v 0 = 1 then U (pathOrigin v 0) 0 else 1) *
  (if v 1 = 1 then U (pathOrigin v 1) 1 else 1) *
  (if v 2 = 1 then U (pathOrigin v 2) 2 else 1) *
  (if v 3 = 1 then U (pathOrigin v 3) 3 else 1)

def face (U : Field E) (v : BlockVertex) (μ ν : Fin 4) : E :=
  U v μ * U (next v μ) ν * (U (next v ν) μ)⁻¹ * (U v ν)⁻¹

def block (U : Field E) (μ : Fin 4) : E := U zero μ * U (next zero μ) μ

theorem face_swap (U : Field E) (v : BlockVertex) (μ ν : Fin 4) :
    face U v ν μ = (face U v μ ν)⁻¹ := by unfold face; group

theorem seminorm_face_swap (δ : GroupSeminorm E) (U : Field E)
    (v : BlockVertex) (μ ν : Fin 4) :
    δ (face U v ν μ) = δ (face U v μ ν) := by
  rw [face_swap, map_inv_eq_map]

/-- The same eight local face slots used by the infinitesimal path identity.
Inactive slots are the group identity. -/
def faceTerm (U : Field E) (b : Corner) (μ ν : Fin 4) (j : Fin 2) : E :=
  if b ν = 0 then 1 else
  if μ < ν then if j = 0 then face U (pathPrefix b ν) μ ν else 1 else
  if ν < μ ∧ b μ = 1 then face U (shiftedPrefix b ν μ j) ν μ else 1


/-! ## Ordered finite-cell path comparisons -/

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_0 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 0, 0, 0]) * U (corner ![0, 0, 0, 0]) 0 *
      (transport U (next (corner ![0, 0, 0, 0]) 0))⁻¹ *
      (if (![0, 0, 0, 0] : Corner) 0 = 1 then block U 0 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 0, 0, 0] 0 ν j) := by
  simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_1 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 0, 0, 0]) * U (corner ![0, 0, 0, 0]) 1 *
      (transport U (next (corner ![0, 0, 0, 0]) 1))⁻¹ *
      (if (![0, 0, 0, 0] : Corner) 1 = 1 then block U 1 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 0, 0, 0] 1 ν j) := by
  simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_2 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 0, 0, 0]) * U (corner ![0, 0, 0, 0]) 2 *
      (transport U (next (corner ![0, 0, 0, 0]) 2))⁻¹ *
      (if (![0, 0, 0, 0] : Corner) 2 = 1 then block U 2 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 0, 0, 0] 2 ν j) := by
  simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_3 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 0, 0, 0]) * U (corner ![0, 0, 0, 0]) 3 *
      (transport U (next (corner ![0, 0, 0, 0]) 3))⁻¹ *
      (if (![0, 0, 0, 0] : Corner) 3 = 1 then block U 3 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 0, 0, 0] 3 ν j) := by
  simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_4 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 0, 0, 1]) * U (corner ![0, 0, 0, 1]) 0 *
      (transport U (next (corner ![0, 0, 0, 1]) 0))⁻¹ *
      (if (![0, 0, 0, 1] : Corner) 0 = 1 then block U 0 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 0, 0, 1] 0 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 3))⁻¹) = δ (face U ![0, 0, 0, 0] 0 3) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 3) (U ![0, 0, 0, 1] 0) (U ![1, 0, 0, 0] 3) (U ![0, 0, 0, 0] 0) ((1 : E))
    rw [← seminorm_face_swap δ U ![0, 0, 0, 0] 0 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have hchain : δ (((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 3))⁻¹) ≤ δ (face U ![0, 0, 0, 0] 0 3) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_5 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 0, 0, 1]) * U (corner ![0, 0, 0, 1]) 1 *
      (transport U (next (corner ![0, 0, 0, 1]) 1))⁻¹ *
      (if (![0, 0, 0, 1] : Corner) 1 = 1 then block U 1 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 0, 0, 1] 1 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 1)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 3))⁻¹) = δ (face U ![0, 0, 0, 0] 1 3) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 3) (U ![0, 0, 0, 1] 1) (U ![0, 1, 0, 0] 3) (U ![0, 0, 0, 0] 1) ((1 : E))
    rw [← seminorm_face_swap δ U ![0, 0, 0, 0] 1 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have hchain : δ (((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 1)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 3))⁻¹) ≤ δ (face U ![0, 0, 0, 0] 1 3) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_6 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 0, 0, 1]) * U (corner ![0, 0, 0, 1]) 2 *
      (transport U (next (corner ![0, 0, 0, 1]) 2))⁻¹ *
      (if (![0, 0, 0, 1] : Corner) 2 = 1 then block U 2 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 0, 0, 1] 2 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 2)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 3))⁻¹) = δ (face U ![0, 0, 0, 0] 2 3) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 3) (U ![0, 0, 0, 1] 2) (U ![0, 0, 1, 0] 3) (U ![0, 0, 0, 0] 2) ((1 : E))
    rw [← seminorm_face_swap δ U ![0, 0, 0, 0] 2 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have hchain : δ (((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 2)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 3))⁻¹) ≤ δ (face U ![0, 0, 0, 0] 2 3) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_7 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 0, 0, 1]) * U (corner ![0, 0, 0, 1]) 3 *
      (transport U (next (corner ![0, 0, 0, 1]) 3))⁻¹ *
      (if (![0, 0, 0, 1] : Corner) 3 = 1 then block U 3 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 0, 0, 1] 3 ν j) := by
  simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_8 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 0, 1, 0]) * U (corner ![0, 0, 1, 0]) 0 *
      (transport U (next (corner ![0, 0, 1, 0]) 0))⁻¹ *
      (if (![0, 0, 1, 0] : Corner) 0 = 1 then block U 0 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 0, 1, 0] 0 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2))⁻¹) = δ (face U ![0, 0, 0, 0] 0 2) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 2) (U ![0, 0, 1, 0] 0) (U ![1, 0, 0, 0] 2) (U ![0, 0, 0, 0] 0) ((1 : E))
    rw [← seminorm_face_swap δ U ![0, 0, 0, 0] 0 2]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have hchain : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2))⁻¹) ≤ δ (face U ![0, 0, 0, 0] 0 2) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_9 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 0, 1, 0]) * U (corner ![0, 0, 1, 0]) 1 *
      (transport U (next (corner ![0, 0, 1, 0]) 1))⁻¹ *
      (if (![0, 0, 1, 0] : Corner) 1 = 1 then block U 1 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 0, 1, 0] 1 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 1)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2))⁻¹) = δ (face U ![0, 0, 0, 0] 1 2) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 2) (U ![0, 0, 1, 0] 1) (U ![0, 1, 0, 0] 2) (U ![0, 0, 0, 0] 1) ((1 : E))
    rw [← seminorm_face_swap δ U ![0, 0, 0, 0] 1 2]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have hchain : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 1)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2))⁻¹) ≤ δ (face U ![0, 0, 0, 0] 1 2) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_10 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 0, 1, 0]) * U (corner ![0, 0, 1, 0]) 2 *
      (transport U (next (corner ![0, 0, 1, 0]) 2))⁻¹ *
      (if (![0, 0, 1, 0] : Corner) 2 = 1 then block U 2 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 0, 1, 0] 2 ν j) := by
  simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_11 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 0, 1, 0]) * U (corner ![0, 0, 1, 0]) 3 *
      (transport U (next (corner ![0, 0, 1, 0]) 3))⁻¹ *
      (if (![0, 0, 1, 0] : Corner) 3 = 1 then block U 3 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 0, 1, 0] 3 ν j) := by
  simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_12 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 0, 1, 1]) * U (corner ![0, 0, 1, 1]) 0 *
      (transport U (next (corner ![0, 0, 1, 1]) 0))⁻¹ *
      (if (![0, 0, 1, 1] : Corner) 0 = 1 then block U 0 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 0, 1, 1] 0 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 3) * (U ![0, 0, 1, 1] 0)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 3))⁻¹) = δ (face U ![0, 0, 1, 0] 0 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 2)) (U ![0, 0, 1, 0] 3) (U ![0, 0, 1, 1] 0) (U ![1, 0, 1, 0] 3) (U ![0, 0, 1, 0] 0) ((1 : E))
    rw [← seminorm_face_swap δ U ![0, 0, 1, 0] 0 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 3)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 3))⁻¹) = δ (face U ![0, 0, 0, 0] 0 2) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 2) (U ![0, 0, 1, 0] 0) (U ![1, 0, 0, 0] 2) (U ![0, 0, 0, 0] 0) ((U ![1, 0, 1, 0] 3))
    rw [← seminorm_face_swap δ U ![0, 0, 0, 0] 0 2]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 3) * (U ![0, 0, 1, 1] 0)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 3)) ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 3))
  have hchain : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 3) * (U ![0, 0, 1, 1] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 3))⁻¹) ≤ δ (face U ![0, 0, 1, 0] 0 3) + δ (face U ![0, 0, 0, 0] 0 2) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_13 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 0, 1, 1]) * U (corner ![0, 0, 1, 1]) 1 *
      (transport U (next (corner ![0, 0, 1, 1]) 1))⁻¹ *
      (if (![0, 0, 1, 1] : Corner) 1 = 1 then block U 1 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 0, 1, 1] 1 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 3) * (U ![0, 0, 1, 1] 1)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 1) * (U ![0, 1, 1, 0] 3))⁻¹) = δ (face U ![0, 0, 1, 0] 1 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 2)) (U ![0, 0, 1, 0] 3) (U ![0, 0, 1, 1] 1) (U ![0, 1, 1, 0] 3) (U ![0, 0, 1, 0] 1) ((1 : E))
    rw [← seminorm_face_swap δ U ![0, 0, 1, 0] 1 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 1) * (U ![0, 1, 1, 0] 3)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 3))⁻¹) = δ (face U ![0, 0, 0, 0] 1 2) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 2) (U ![0, 0, 1, 0] 1) (U ![0, 1, 0, 0] 2) (U ![0, 0, 0, 0] 1) ((U ![0, 1, 1, 0] 3))
    rw [← seminorm_face_swap δ U ![0, 0, 0, 0] 1 2]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 3) * (U ![0, 0, 1, 1] 1)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 1) * (U ![0, 1, 1, 0] 3)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 3))
  have hchain : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 3) * (U ![0, 0, 1, 1] 1)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 3))⁻¹) ≤ δ (face U ![0, 0, 1, 0] 1 3) + δ (face U ![0, 0, 0, 0] 1 2) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_14 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 0, 1, 1]) * U (corner ![0, 0, 1, 1]) 2 *
      (transport U (next (corner ![0, 0, 1, 1]) 2))⁻¹ *
      (if (![0, 0, 1, 1] : Corner) 2 = 1 then block U 2 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 0, 1, 1] 2 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 3) * (U ![0, 0, 1, 1] 2)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 3))⁻¹) = δ (face U ![0, 0, 1, 0] 2 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 2)) (U ![0, 0, 1, 0] 3) (U ![0, 0, 1, 1] 2) (U ![0, 0, 2, 0] 3) (U ![0, 0, 1, 0] 2) ((1 : E))
    rw [← seminorm_face_swap δ U ![0, 0, 1, 0] 2 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have hchain : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 3) * (U ![0, 0, 1, 1] 2)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 3))⁻¹) ≤ δ (face U ![0, 0, 1, 0] 2 3) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_15 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 0, 1, 1]) * U (corner ![0, 0, 1, 1]) 3 *
      (transport U (next (corner ![0, 0, 1, 1]) 3))⁻¹ *
      (if (![0, 0, 1, 1] : Corner) 3 = 1 then block U 3 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 0, 1, 1] 3 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 3) * (U ![0, 0, 1, 1] 3)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 2) * (U ![0, 0, 1, 1] 3))⁻¹) = δ (face U ![0, 0, 0, 0] 2 3) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 2) (U ![0, 0, 1, 0] 3) (U ![0, 0, 0, 1] 2) (U ![0, 0, 0, 0] 3) ((U ![0, 0, 1, 1] 3))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 2) * (U ![0, 0, 1, 1] 3)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 2))⁻¹) = δ (face U ![0, 0, 0, 1] 2 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 3)) (U ![0, 0, 0, 1] 2) (U ![0, 0, 1, 1] 3) (U ![0, 0, 0, 2] 2) (U ![0, 0, 0, 1] 3) ((1 : E))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 3) * (U ![0, 0, 1, 1] 3)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 2) * (U ![0, 0, 1, 1] 3)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 2))
  have hchain : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 3) * (U ![0, 0, 1, 1] 3)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 2))⁻¹) ≤ δ (face U ![0, 0, 0, 0] 2 3) + δ (face U ![0, 0, 0, 1] 2 3) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_16 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 1, 0, 0]) * U (corner ![0, 1, 0, 0]) 0 *
      (transport U (next (corner ![0, 1, 0, 0]) 0))⁻¹ *
      (if (![0, 1, 0, 0] : Corner) 0 = 1 then block U 0 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 1, 0, 0] 0 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1))⁻¹) = δ (face U ![0, 0, 0, 0] 0 1) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 1) (U ![0, 1, 0, 0] 0) (U ![1, 0, 0, 0] 1) (U ![0, 0, 0, 0] 0) ((1 : E))
    rw [← seminorm_face_swap δ U ![0, 0, 0, 0] 0 1]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have hchain : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1))⁻¹) ≤ δ (face U ![0, 0, 0, 0] 0 1) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_17 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 1, 0, 0]) * U (corner ![0, 1, 0, 0]) 1 *
      (transport U (next (corner ![0, 1, 0, 0]) 1))⁻¹ *
      (if (![0, 1, 0, 0] : Corner) 1 = 1 then block U 1 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 1, 0, 0] 1 ν j) := by
  simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_18 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 1, 0, 0]) * U (corner ![0, 1, 0, 0]) 2 *
      (transport U (next (corner ![0, 1, 0, 0]) 2))⁻¹ *
      (if (![0, 1, 0, 0] : Corner) 2 = 1 then block U 2 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 1, 0, 0] 2 ν j) := by
  simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_19 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 1, 0, 0]) * U (corner ![0, 1, 0, 0]) 3 *
      (transport U (next (corner ![0, 1, 0, 0]) 3))⁻¹ *
      (if (![0, 1, 0, 0] : Corner) 3 = 1 then block U 3 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 1, 0, 0] 3 ν j) := by
  simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_20 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 1, 0, 1]) * U (corner ![0, 1, 0, 1]) 0 *
      (transport U (next (corner ![0, 1, 0, 1]) 0))⁻¹ *
      (if (![0, 1, 0, 1] : Corner) 0 = 1 then block U 0 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 1, 0, 1] 0 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 3) * (U ![0, 1, 0, 1] 0)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 3))⁻¹) = δ (face U ![0, 1, 0, 0] 0 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 1)) (U ![0, 1, 0, 0] 3) (U ![0, 1, 0, 1] 0) (U ![1, 1, 0, 0] 3) (U ![0, 1, 0, 0] 0) ((1 : E))
    rw [← seminorm_face_swap δ U ![0, 1, 0, 0] 0 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 3)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 3))⁻¹) = δ (face U ![0, 0, 0, 0] 0 1) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 1) (U ![0, 1, 0, 0] 0) (U ![1, 0, 0, 0] 1) (U ![0, 0, 0, 0] 0) ((U ![1, 1, 0, 0] 3))
    rw [← seminorm_face_swap δ U ![0, 0, 0, 0] 0 1]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 3) * (U ![0, 1, 0, 1] 0)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 3)) ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 3))
  have hchain : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 3) * (U ![0, 1, 0, 1] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 3))⁻¹) ≤ δ (face U ![0, 1, 0, 0] 0 3) + δ (face U ![0, 0, 0, 0] 0 1) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_21 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 1, 0, 1]) * U (corner ![0, 1, 0, 1]) 1 *
      (transport U (next (corner ![0, 1, 0, 1]) 1))⁻¹ *
      (if (![0, 1, 0, 1] : Corner) 1 = 1 then block U 1 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 1, 0, 1] 1 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 3) * (U ![0, 1, 0, 1] 1)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 1) * (U ![0, 2, 0, 0] 3))⁻¹) = δ (face U ![0, 1, 0, 0] 1 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 1)) (U ![0, 1, 0, 0] 3) (U ![0, 1, 0, 1] 1) (U ![0, 2, 0, 0] 3) (U ![0, 1, 0, 0] 1) ((1 : E))
    rw [← seminorm_face_swap δ U ![0, 1, 0, 0] 1 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have hchain : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 3) * (U ![0, 1, 0, 1] 1)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 1) * (U ![0, 2, 0, 0] 3))⁻¹) ≤ δ (face U ![0, 1, 0, 0] 1 3) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_22 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 1, 0, 1]) * U (corner ![0, 1, 0, 1]) 2 *
      (transport U (next (corner ![0, 1, 0, 1]) 2))⁻¹ *
      (if (![0, 1, 0, 1] : Corner) 2 = 1 then block U 2 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 1, 0, 1] 2 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 3) * (U ![0, 1, 0, 1] 2)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 3))⁻¹) = δ (face U ![0, 1, 0, 0] 2 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 1)) (U ![0, 1, 0, 0] 3) (U ![0, 1, 0, 1] 2) (U ![0, 1, 1, 0] 3) (U ![0, 1, 0, 0] 2) ((1 : E))
    rw [← seminorm_face_swap δ U ![0, 1, 0, 0] 2 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have hchain : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 3) * (U ![0, 1, 0, 1] 2)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 3))⁻¹) ≤ δ (face U ![0, 1, 0, 0] 2 3) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_23 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 1, 0, 1]) * U (corner ![0, 1, 0, 1]) 3 *
      (transport U (next (corner ![0, 1, 0, 1]) 3))⁻¹ *
      (if (![0, 1, 0, 1] : Corner) 3 = 1 then block U 3 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 1, 0, 1] 3 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 3) * (U ![0, 1, 0, 1] 3)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 1) * (U ![0, 1, 0, 1] 3))⁻¹) = δ (face U ![0, 0, 0, 0] 1 3) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 1) (U ![0, 1, 0, 0] 3) (U ![0, 0, 0, 1] 1) (U ![0, 0, 0, 0] 3) ((U ![0, 1, 0, 1] 3))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 1) * (U ![0, 1, 0, 1] 3)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 1))⁻¹) = δ (face U ![0, 0, 0, 1] 1 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 3)) (U ![0, 0, 0, 1] 1) (U ![0, 1, 0, 1] 3) (U ![0, 0, 0, 2] 1) (U ![0, 0, 0, 1] 3) ((1 : E))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 3) * (U ![0, 1, 0, 1] 3)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 1) * (U ![0, 1, 0, 1] 3)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 1))
  have hchain : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 3) * (U ![0, 1, 0, 1] 3)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 1))⁻¹) ≤ δ (face U ![0, 0, 0, 0] 1 3) + δ (face U ![0, 0, 0, 1] 1 3) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_24 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 1, 1, 0]) * U (corner ![0, 1, 1, 0]) 0 *
      (transport U (next (corner ![0, 1, 1, 0]) 0))⁻¹ *
      (if (![0, 1, 1, 0] : Corner) 0 = 1 then block U 0 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 1, 1, 0] 0 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 0)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 2))⁻¹) = δ (face U ![0, 1, 0, 0] 0 2) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 1)) (U ![0, 1, 0, 0] 2) (U ![0, 1, 1, 0] 0) (U ![1, 1, 0, 0] 2) (U ![0, 1, 0, 0] 0) ((1 : E))
    rw [← seminorm_face_swap δ U ![0, 1, 0, 0] 0 2]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 2)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2))⁻¹) = δ (face U ![0, 0, 0, 0] 0 1) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 1) (U ![0, 1, 0, 0] 0) (U ![1, 0, 0, 0] 1) (U ![0, 0, 0, 0] 0) ((U ![1, 1, 0, 0] 2))
    rw [← seminorm_face_swap δ U ![0, 0, 0, 0] 0 1]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 0)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 2)) ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2))
  have hchain : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2))⁻¹) ≤ δ (face U ![0, 1, 0, 0] 0 2) + δ (face U ![0, 0, 0, 0] 0 1) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_25 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 1, 1, 0]) * U (corner ![0, 1, 1, 0]) 1 *
      (transport U (next (corner ![0, 1, 1, 0]) 1))⁻¹ *
      (if (![0, 1, 1, 0] : Corner) 1 = 1 then block U 1 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 1, 1, 0] 1 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 1)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 1) * (U ![0, 2, 0, 0] 2))⁻¹) = δ (face U ![0, 1, 0, 0] 1 2) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 1)) (U ![0, 1, 0, 0] 2) (U ![0, 1, 1, 0] 1) (U ![0, 2, 0, 0] 2) (U ![0, 1, 0, 0] 1) ((1 : E))
    rw [← seminorm_face_swap δ U ![0, 1, 0, 0] 1 2]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have hchain : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 1)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 1) * (U ![0, 2, 0, 0] 2))⁻¹) ≤ δ (face U ![0, 1, 0, 0] 1 2) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_26 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 1, 1, 0]) * U (corner ![0, 1, 1, 0]) 2 *
      (transport U (next (corner ![0, 1, 1, 0]) 2))⁻¹ *
      (if (![0, 1, 1, 0] : Corner) 2 = 1 then block U 2 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 1, 1, 0] 2 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 2)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 1) * (U ![0, 1, 1, 0] 2))⁻¹) = δ (face U ![0, 0, 0, 0] 1 2) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 1) (U ![0, 1, 0, 0] 2) (U ![0, 0, 1, 0] 1) (U ![0, 0, 0, 0] 2) ((U ![0, 1, 1, 0] 2))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 1) * (U ![0, 1, 1, 0] 2)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 1))⁻¹) = δ (face U ![0, 0, 1, 0] 1 2) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 2)) (U ![0, 0, 1, 0] 1) (U ![0, 1, 1, 0] 2) (U ![0, 0, 2, 0] 1) (U ![0, 0, 1, 0] 2) ((1 : E))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 2)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 1) * (U ![0, 1, 1, 0] 2)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 1))
  have hchain : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 2)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 1))⁻¹) ≤ δ (face U ![0, 0, 0, 0] 1 2) + δ (face U ![0, 0, 1, 0] 1 2) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_27 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 1, 1, 0]) * U (corner ![0, 1, 1, 0]) 3 *
      (transport U (next (corner ![0, 1, 1, 0]) 3))⁻¹ *
      (if (![0, 1, 1, 0] : Corner) 3 = 1 then block U 3 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 1, 1, 0] 3 ν j) := by
  simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_28 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 1, 1, 1]) * U (corner ![0, 1, 1, 1]) 0 *
      (transport U (next (corner ![0, 1, 1, 1]) 0))⁻¹ *
      (if (![0, 1, 1, 1] : Corner) 0 = 1 then block U 0 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 1, 1, 1] 0 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 3) * (U ![0, 1, 1, 1] 0)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 0) * (U ![1, 1, 1, 0] 3))⁻¹) = δ (face U ![0, 1, 1, 0] 0 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2)) (U ![0, 1, 1, 0] 3) (U ![0, 1, 1, 1] 0) (U ![1, 1, 1, 0] 3) (U ![0, 1, 1, 0] 0) ((1 : E))
    rw [← seminorm_face_swap δ U ![0, 1, 1, 0] 0 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 0) * (U ![1, 1, 1, 0] 3)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3))⁻¹) = δ (face U ![0, 1, 0, 0] 0 2) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 1)) (U ![0, 1, 0, 0] 2) (U ![0, 1, 1, 0] 0) (U ![1, 1, 0, 0] 2) (U ![0, 1, 0, 0] 0) ((U ![1, 1, 1, 0] 3))
    rw [← seminorm_face_swap δ U ![0, 1, 0, 0] 0 2]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h2 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3))⁻¹) = δ (face U ![0, 0, 0, 0] 0 1) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 1) (U ![0, 1, 0, 0] 0) (U ![1, 0, 0, 0] 1) (U ![0, 0, 0, 0] 0) ((U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3))
    rw [← seminorm_face_swap δ U ![0, 0, 0, 0] 0 1]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 3) * (U ![0, 1, 1, 1] 0)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 0) * (U ![1, 1, 1, 0] 3)) ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3))
  have ht1 := seminorm_triangle δ ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 0) * (U ![1, 1, 1, 0] 3)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3)) ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3))
  have hchain : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 3) * (U ![0, 1, 1, 1] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3))⁻¹) ≤ δ (face U ![0, 1, 1, 0] 0 3) + δ (face U ![0, 1, 0, 0] 0 2) + δ (face U ![0, 0, 0, 0] 0 1) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_29 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 1, 1, 1]) * U (corner ![0, 1, 1, 1]) 1 *
      (transport U (next (corner ![0, 1, 1, 1]) 1))⁻¹ *
      (if (![0, 1, 1, 1] : Corner) 1 = 1 then block U 1 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 1, 1, 1] 1 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 3) * (U ![0, 1, 1, 1] 1)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 1) * (U ![0, 2, 1, 0] 3))⁻¹) = δ (face U ![0, 1, 1, 0] 1 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2)) (U ![0, 1, 1, 0] 3) (U ![0, 1, 1, 1] 1) (U ![0, 2, 1, 0] 3) (U ![0, 1, 1, 0] 1) ((1 : E))
    rw [← seminorm_face_swap δ U ![0, 1, 1, 0] 1 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 1) * (U ![0, 2, 1, 0] 3)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 1) * (U ![0, 2, 0, 0] 2) * (U ![0, 2, 1, 0] 3))⁻¹) = δ (face U ![0, 1, 0, 0] 1 2) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 1)) (U ![0, 1, 0, 0] 2) (U ![0, 1, 1, 0] 1) (U ![0, 2, 0, 0] 2) (U ![0, 1, 0, 0] 1) ((U ![0, 2, 1, 0] 3))
    rw [← seminorm_face_swap δ U ![0, 1, 0, 0] 1 2]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 3) * (U ![0, 1, 1, 1] 1)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 1) * (U ![0, 2, 1, 0] 3)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 1) * (U ![0, 2, 0, 0] 2) * (U ![0, 2, 1, 0] 3))
  have hchain : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 3) * (U ![0, 1, 1, 1] 1)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 1) * (U ![0, 2, 0, 0] 2) * (U ![0, 2, 1, 0] 3))⁻¹) ≤ δ (face U ![0, 1, 1, 0] 1 3) + δ (face U ![0, 1, 0, 0] 1 2) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_30 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 1, 1, 1]) * U (corner ![0, 1, 1, 1]) 2 *
      (transport U (next (corner ![0, 1, 1, 1]) 2))⁻¹ *
      (if (![0, 1, 1, 1] : Corner) 2 = 1 then block U 2 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 1, 1, 1] 2 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 3) * (U ![0, 1, 1, 1] 2)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 1) * (U ![0, 1, 1, 0] 3) * (U ![0, 1, 1, 1] 2))⁻¹) = δ (face U ![0, 0, 0, 0] 1 2) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 1) (U ![0, 1, 0, 0] 2) (U ![0, 0, 1, 0] 1) (U ![0, 0, 0, 0] 2) ((U ![0, 1, 1, 0] 3) * (U ![0, 1, 1, 1] 2))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 1) * (U ![0, 1, 1, 0] 3) * (U ![0, 1, 1, 1] 2)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 1) * (U ![0, 1, 1, 0] 2) * (U ![0, 1, 2, 0] 3))⁻¹) = δ (face U ![0, 1, 1, 0] 2 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 1)) (U ![0, 1, 1, 0] 3) (U ![0, 1, 1, 1] 2) (U ![0, 1, 2, 0] 3) (U ![0, 1, 1, 0] 2) ((1 : E))
    rw [← seminorm_face_swap δ U ![0, 1, 1, 0] 2 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h2 : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 1) * (U ![0, 1, 1, 0] 2) * (U ![0, 1, 2, 0] 3)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 1) * (U ![0, 1, 2, 0] 3))⁻¹) = δ (face U ![0, 0, 1, 0] 1 2) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 2)) (U ![0, 0, 1, 0] 1) (U ![0, 1, 1, 0] 2) (U ![0, 0, 2, 0] 1) (U ![0, 0, 1, 0] 2) ((U ![0, 1, 2, 0] 3))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 3) * (U ![0, 1, 1, 1] 2)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 1) * (U ![0, 1, 1, 0] 3) * (U ![0, 1, 1, 1] 2)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 1) * (U ![0, 1, 2, 0] 3))
  have ht1 := seminorm_triangle δ ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 1) * (U ![0, 1, 1, 0] 3) * (U ![0, 1, 1, 1] 2)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 1) * (U ![0, 1, 1, 0] 2) * (U ![0, 1, 2, 0] 3)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 1) * (U ![0, 1, 2, 0] 3))
  have hchain : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 3) * (U ![0, 1, 1, 1] 2)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 1) * (U ![0, 1, 2, 0] 3))⁻¹) ≤ δ (face U ![0, 0, 0, 0] 1 2) + δ (face U ![0, 1, 1, 0] 2 3) + δ (face U ![0, 0, 1, 0] 1 2) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_31 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![0, 1, 1, 1]) * U (corner ![0, 1, 1, 1]) 3 *
      (transport U (next (corner ![0, 1, 1, 1]) 3))⁻¹ *
      (if (![0, 1, 1, 1] : Corner) 3 = 1 then block U 3 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![0, 1, 1, 1] 3 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 3) * (U ![0, 1, 1, 1] 3)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 3) * (U ![0, 1, 0, 1] 2) * (U ![0, 1, 1, 1] 3))⁻¹) = δ (face U ![0, 1, 0, 0] 2 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 1)) (U ![0, 1, 0, 0] 2) (U ![0, 1, 1, 0] 3) (U ![0, 1, 0, 1] 2) (U ![0, 1, 0, 0] 3) ((U ![0, 1, 1, 1] 3))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 3) * (U ![0, 1, 0, 1] 2) * (U ![0, 1, 1, 1] 3)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 1) * (U ![0, 1, 0, 1] 2) * (U ![0, 1, 1, 1] 3))⁻¹) = δ (face U ![0, 0, 0, 0] 1 3) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 1) (U ![0, 1, 0, 0] 3) (U ![0, 0, 0, 1] 1) (U ![0, 0, 0, 0] 3) ((U ![0, 1, 0, 1] 2) * (U ![0, 1, 1, 1] 3))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h2 : δ (((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 1) * (U ![0, 1, 0, 1] 2) * (U ![0, 1, 1, 1] 3)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 1) * (U ![0, 1, 0, 1] 3) * (U ![0, 1, 0, 2] 2))⁻¹) = δ (face U ![0, 1, 0, 1] 2 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 1)) (U ![0, 1, 0, 1] 2) (U ![0, 1, 1, 1] 3) (U ![0, 1, 0, 2] 2) (U ![0, 1, 0, 1] 3) ((1 : E))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h3 : δ (((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 1) * (U ![0, 1, 0, 1] 3) * (U ![0, 1, 0, 2] 2)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 1) * (U ![0, 1, 0, 2] 2))⁻¹) = δ (face U ![0, 0, 0, 1] 1 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 3)) (U ![0, 0, 0, 1] 1) (U ![0, 1, 0, 1] 3) (U ![0, 0, 0, 2] 1) (U ![0, 0, 0, 1] 3) ((U ![0, 1, 0, 2] 2))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 3) * (U ![0, 1, 1, 1] 3)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 3) * (U ![0, 1, 0, 1] 2) * (U ![0, 1, 1, 1] 3)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 1) * (U ![0, 1, 0, 2] 2))
  have ht1 := seminorm_triangle δ ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 3) * (U ![0, 1, 0, 1] 2) * (U ![0, 1, 1, 1] 3)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 1) * (U ![0, 1, 0, 1] 2) * (U ![0, 1, 1, 1] 3)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 1) * (U ![0, 1, 0, 2] 2))
  have ht2 := seminorm_triangle δ ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 1) * (U ![0, 1, 0, 1] 2) * (U ![0, 1, 1, 1] 3)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 1) * (U ![0, 1, 0, 1] 3) * (U ![0, 1, 0, 2] 2)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 1) * (U ![0, 1, 0, 2] 2))
  have hchain : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 2) * (U ![0, 1, 1, 0] 3) * (U ![0, 1, 1, 1] 3)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 1) * (U ![0, 1, 0, 2] 2))⁻¹) ≤ δ (face U ![0, 1, 0, 0] 2 3) + δ (face U ![0, 0, 0, 0] 1 3) + δ (face U ![0, 1, 0, 1] 2 3) + δ (face U ![0, 0, 0, 1] 1 3) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_32 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 0, 0, 0]) * U (corner ![1, 0, 0, 0]) 0 *
      (transport U (next (corner ![1, 0, 0, 0]) 0))⁻¹ *
      (if (![1, 0, 0, 0] : Corner) 0 = 1 then block U 0 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 0, 0, 0] 0 ν j) := by
  simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_33 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 0, 0, 0]) * U (corner ![1, 0, 0, 0]) 1 *
      (transport U (next (corner ![1, 0, 0, 0]) 1))⁻¹ *
      (if (![1, 0, 0, 0] : Corner) 1 = 1 then block U 1 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 0, 0, 0] 1 ν j) := by
  simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_34 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 0, 0, 0]) * U (corner ![1, 0, 0, 0]) 2 *
      (transport U (next (corner ![1, 0, 0, 0]) 2))⁻¹ *
      (if (![1, 0, 0, 0] : Corner) 2 = 1 then block U 2 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 0, 0, 0] 2 ν j) := by
  simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_35 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 0, 0, 0]) * U (corner ![1, 0, 0, 0]) 3 *
      (transport U (next (corner ![1, 0, 0, 0]) 3))⁻¹ *
      (if (![1, 0, 0, 0] : Corner) 3 = 1 then block U 3 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 0, 0, 0] 3 ν j) := by
  simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_36 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 0, 0, 1]) * U (corner ![1, 0, 0, 1]) 0 *
      (transport U (next (corner ![1, 0, 0, 1]) 0))⁻¹ *
      (if (![1, 0, 0, 1] : Corner) 0 = 1 then block U 0 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 0, 0, 1] 0 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 3) * (U ![1, 0, 0, 1] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 0) * (U ![2, 0, 0, 0] 3))⁻¹) = δ (face U ![1, 0, 0, 0] 0 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0)) (U ![1, 0, 0, 0] 3) (U ![1, 0, 0, 1] 0) (U ![2, 0, 0, 0] 3) (U ![1, 0, 0, 0] 0) ((1 : E))
    rw [← seminorm_face_swap δ U ![1, 0, 0, 0] 0 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 3) * (U ![1, 0, 0, 1] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 0) * (U ![2, 0, 0, 0] 3))⁻¹) ≤ δ (face U ![1, 0, 0, 0] 0 3) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_37 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 0, 0, 1]) * U (corner ![1, 0, 0, 1]) 1 *
      (transport U (next (corner ![1, 0, 0, 1]) 1))⁻¹ *
      (if (![1, 0, 0, 1] : Corner) 1 = 1 then block U 1 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 0, 0, 1] 1 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 3) * (U ![1, 0, 0, 1] 1)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 3))⁻¹) = δ (face U ![1, 0, 0, 0] 1 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0)) (U ![1, 0, 0, 0] 3) (U ![1, 0, 0, 1] 1) (U ![1, 1, 0, 0] 3) (U ![1, 0, 0, 0] 1) ((1 : E))
    rw [← seminorm_face_swap δ U ![1, 0, 0, 0] 1 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 3) * (U ![1, 0, 0, 1] 1)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 3))⁻¹) ≤ δ (face U ![1, 0, 0, 0] 1 3) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_38 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 0, 0, 1]) * U (corner ![1, 0, 0, 1]) 2 *
      (transport U (next (corner ![1, 0, 0, 1]) 2))⁻¹ *
      (if (![1, 0, 0, 1] : Corner) 2 = 1 then block U 2 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 0, 0, 1] 2 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 3) * (U ![1, 0, 0, 1] 2)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 3))⁻¹) = δ (face U ![1, 0, 0, 0] 2 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0)) (U ![1, 0, 0, 0] 3) (U ![1, 0, 0, 1] 2) (U ![1, 0, 1, 0] 3) (U ![1, 0, 0, 0] 2) ((1 : E))
    rw [← seminorm_face_swap δ U ![1, 0, 0, 0] 2 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 3) * (U ![1, 0, 0, 1] 2)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 3))⁻¹) ≤ δ (face U ![1, 0, 0, 0] 2 3) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_39 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 0, 0, 1]) * U (corner ![1, 0, 0, 1]) 3 *
      (transport U (next (corner ![1, 0, 0, 1]) 3))⁻¹ *
      (if (![1, 0, 0, 1] : Corner) 3 = 1 then block U 3 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 0, 0, 1] 3 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 3) * (U ![1, 0, 0, 1] 3)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 3))⁻¹) = δ (face U ![0, 0, 0, 0] 0 3) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 0) (U ![1, 0, 0, 0] 3) (U ![0, 0, 0, 1] 0) (U ![0, 0, 0, 0] 3) ((U ![1, 0, 0, 1] 3))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 3)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 0))⁻¹) = δ (face U ![0, 0, 0, 1] 0 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 3)) (U ![0, 0, 0, 1] 0) (U ![1, 0, 0, 1] 3) (U ![0, 0, 0, 2] 0) (U ![0, 0, 0, 1] 3) ((1 : E))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 3) * (U ![1, 0, 0, 1] 3)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 3)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 0))
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 3) * (U ![1, 0, 0, 1] 3)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 0))⁻¹) ≤ δ (face U ![0, 0, 0, 0] 0 3) + δ (face U ![0, 0, 0, 1] 0 3) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_40 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 0, 1, 0]) * U (corner ![1, 0, 1, 0]) 0 *
      (transport U (next (corner ![1, 0, 1, 0]) 0))⁻¹ *
      (if (![1, 0, 1, 0] : Corner) 0 = 1 then block U 0 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 0, 1, 0] 0 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 0) * (U ![2, 0, 0, 0] 2))⁻¹) = δ (face U ![1, 0, 0, 0] 0 2) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0)) (U ![1, 0, 0, 0] 2) (U ![1, 0, 1, 0] 0) (U ![2, 0, 0, 0] 2) (U ![1, 0, 0, 0] 0) ((1 : E))
    rw [← seminorm_face_swap δ U ![1, 0, 0, 0] 0 2]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 0) * (U ![2, 0, 0, 0] 2))⁻¹) ≤ δ (face U ![1, 0, 0, 0] 0 2) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_41 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 0, 1, 0]) * U (corner ![1, 0, 1, 0]) 1 *
      (transport U (next (corner ![1, 0, 1, 0]) 1))⁻¹ *
      (if (![1, 0, 1, 0] : Corner) 1 = 1 then block U 1 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 0, 1, 0] 1 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 1)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2))⁻¹) = δ (face U ![1, 0, 0, 0] 1 2) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0)) (U ![1, 0, 0, 0] 2) (U ![1, 0, 1, 0] 1) (U ![1, 1, 0, 0] 2) (U ![1, 0, 0, 0] 1) ((1 : E))
    rw [← seminorm_face_swap δ U ![1, 0, 0, 0] 1 2]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 1)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2))⁻¹) ≤ δ (face U ![1, 0, 0, 0] 1 2) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_42 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 0, 1, 0]) * U (corner ![1, 0, 1, 0]) 2 *
      (transport U (next (corner ![1, 0, 1, 0]) 2))⁻¹ *
      (if (![1, 0, 1, 0] : Corner) 2 = 1 then block U 2 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 0, 1, 0] 2 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 2)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 2))⁻¹) = δ (face U ![0, 0, 0, 0] 0 2) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 0) (U ![1, 0, 0, 0] 2) (U ![0, 0, 1, 0] 0) (U ![0, 0, 0, 0] 2) ((U ![1, 0, 1, 0] 2))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 2)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 0))⁻¹) = δ (face U ![0, 0, 1, 0] 0 2) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 2)) (U ![0, 0, 1, 0] 0) (U ![1, 0, 1, 0] 2) (U ![0, 0, 2, 0] 0) (U ![0, 0, 1, 0] 2) ((1 : E))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 2)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 2)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 0))
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 2)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 0))⁻¹) ≤ δ (face U ![0, 0, 0, 0] 0 2) + δ (face U ![0, 0, 1, 0] 0 2) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_43 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 0, 1, 0]) * U (corner ![1, 0, 1, 0]) 3 *
      (transport U (next (corner ![1, 0, 1, 0]) 3))⁻¹ *
      (if (![1, 0, 1, 0] : Corner) 3 = 1 then block U 3 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 0, 1, 0] 3 ν j) := by
  simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_44 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 0, 1, 1]) * U (corner ![1, 0, 1, 1]) 0 *
      (transport U (next (corner ![1, 0, 1, 1]) 0))⁻¹ *
      (if (![1, 0, 1, 1] : Corner) 0 = 1 then block U 0 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 0, 1, 1] 0 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 3) * (U ![1, 0, 1, 1] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 0) * (U ![2, 0, 1, 0] 3))⁻¹) = δ (face U ![1, 0, 1, 0] 0 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2)) (U ![1, 0, 1, 0] 3) (U ![1, 0, 1, 1] 0) (U ![2, 0, 1, 0] 3) (U ![1, 0, 1, 0] 0) ((1 : E))
    rw [← seminorm_face_swap δ U ![1, 0, 1, 0] 0 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 0) * (U ![2, 0, 1, 0] 3)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 0) * (U ![2, 0, 0, 0] 2) * (U ![2, 0, 1, 0] 3))⁻¹) = δ (face U ![1, 0, 0, 0] 0 2) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0)) (U ![1, 0, 0, 0] 2) (U ![1, 0, 1, 0] 0) (U ![2, 0, 0, 0] 2) (U ![1, 0, 0, 0] 0) ((U ![2, 0, 1, 0] 3))
    rw [← seminorm_face_swap δ U ![1, 0, 0, 0] 0 2]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 3) * (U ![1, 0, 1, 1] 0)) ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 0) * (U ![2, 0, 1, 0] 3)) ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 0) * (U ![2, 0, 0, 0] 2) * (U ![2, 0, 1, 0] 3))
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 3) * (U ![1, 0, 1, 1] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 0) * (U ![2, 0, 0, 0] 2) * (U ![2, 0, 1, 0] 3))⁻¹) ≤ δ (face U ![1, 0, 1, 0] 0 3) + δ (face U ![1, 0, 0, 0] 0 2) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_45 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 0, 1, 1]) * U (corner ![1, 0, 1, 1]) 1 *
      (transport U (next (corner ![1, 0, 1, 1]) 1))⁻¹ *
      (if (![1, 0, 1, 1] : Corner) 1 = 1 then block U 1 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 0, 1, 1] 1 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 3) * (U ![1, 0, 1, 1] 1)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 3))⁻¹) = δ (face U ![1, 0, 1, 0] 1 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2)) (U ![1, 0, 1, 0] 3) (U ![1, 0, 1, 1] 1) (U ![1, 1, 1, 0] 3) (U ![1, 0, 1, 0] 1) ((1 : E))
    rw [← seminorm_face_swap δ U ![1, 0, 1, 0] 1 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 3)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3))⁻¹) = δ (face U ![1, 0, 0, 0] 1 2) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0)) (U ![1, 0, 0, 0] 2) (U ![1, 0, 1, 0] 1) (U ![1, 1, 0, 0] 2) (U ![1, 0, 0, 0] 1) ((U ![1, 1, 1, 0] 3))
    rw [← seminorm_face_swap δ U ![1, 0, 0, 0] 1 2]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 3) * (U ![1, 0, 1, 1] 1)) ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 3)) ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3))
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 3) * (U ![1, 0, 1, 1] 1)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3))⁻¹) ≤ δ (face U ![1, 0, 1, 0] 1 3) + δ (face U ![1, 0, 0, 0] 1 2) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_46 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 0, 1, 1]) * U (corner ![1, 0, 1, 1]) 2 *
      (transport U (next (corner ![1, 0, 1, 1]) 2))⁻¹ *
      (if (![1, 0, 1, 1] : Corner) 2 = 1 then block U 2 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 0, 1, 1] 2 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 3) * (U ![1, 0, 1, 1] 2)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 3) * (U ![1, 0, 1, 1] 2))⁻¹) = δ (face U ![0, 0, 0, 0] 0 2) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 0) (U ![1, 0, 0, 0] 2) (U ![0, 0, 1, 0] 0) (U ![0, 0, 0, 0] 2) ((U ![1, 0, 1, 0] 3) * (U ![1, 0, 1, 1] 2))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 3) * (U ![1, 0, 1, 1] 2)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 2) * (U ![1, 0, 2, 0] 3))⁻¹) = δ (face U ![1, 0, 1, 0] 2 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0)) (U ![1, 0, 1, 0] 3) (U ![1, 0, 1, 1] 2) (U ![1, 0, 2, 0] 3) (U ![1, 0, 1, 0] 2) ((1 : E))
    rw [← seminorm_face_swap δ U ![1, 0, 1, 0] 2 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h2 : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 2) * (U ![1, 0, 2, 0] 3)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 0) * (U ![1, 0, 2, 0] 3))⁻¹) = δ (face U ![0, 0, 1, 0] 0 2) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 2)) (U ![0, 0, 1, 0] 0) (U ![1, 0, 1, 0] 2) (U ![0, 0, 2, 0] 0) (U ![0, 0, 1, 0] 2) ((U ![1, 0, 2, 0] 3))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 3) * (U ![1, 0, 1, 1] 2)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 3) * (U ![1, 0, 1, 1] 2)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 0) * (U ![1, 0, 2, 0] 3))
  have ht1 := seminorm_triangle δ ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 3) * (U ![1, 0, 1, 1] 2)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 2) * (U ![1, 0, 2, 0] 3)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 0) * (U ![1, 0, 2, 0] 3))
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 3) * (U ![1, 0, 1, 1] 2)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 0) * (U ![1, 0, 2, 0] 3))⁻¹) ≤ δ (face U ![0, 0, 0, 0] 0 2) + δ (face U ![1, 0, 1, 0] 2 3) + δ (face U ![0, 0, 1, 0] 0 2) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_47 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 0, 1, 1]) * U (corner ![1, 0, 1, 1]) 3 *
      (transport U (next (corner ![1, 0, 1, 1]) 3))⁻¹ *
      (if (![1, 0, 1, 1] : Corner) 3 = 1 then block U 3 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 0, 1, 1] 3 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 3) * (U ![1, 0, 1, 1] 3)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 3) * (U ![1, 0, 0, 1] 2) * (U ![1, 0, 1, 1] 3))⁻¹) = δ (face U ![1, 0, 0, 0] 2 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0)) (U ![1, 0, 0, 0] 2) (U ![1, 0, 1, 0] 3) (U ![1, 0, 0, 1] 2) (U ![1, 0, 0, 0] 3) ((U ![1, 0, 1, 1] 3))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 3) * (U ![1, 0, 0, 1] 2) * (U ![1, 0, 1, 1] 3)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 2) * (U ![1, 0, 1, 1] 3))⁻¹) = δ (face U ![0, 0, 0, 0] 0 3) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 0) (U ![1, 0, 0, 0] 3) (U ![0, 0, 0, 1] 0) (U ![0, 0, 0, 0] 3) ((U ![1, 0, 0, 1] 2) * (U ![1, 0, 1, 1] 3))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h2 : δ (((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 2) * (U ![1, 0, 1, 1] 3)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 3) * (U ![1, 0, 0, 2] 2))⁻¹) = δ (face U ![1, 0, 0, 1] 2 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0)) (U ![1, 0, 0, 1] 2) (U ![1, 0, 1, 1] 3) (U ![1, 0, 0, 2] 2) (U ![1, 0, 0, 1] 3) ((1 : E))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h3 : δ (((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 3) * (U ![1, 0, 0, 2] 2)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 0) * (U ![1, 0, 0, 2] 2))⁻¹) = δ (face U ![0, 0, 0, 1] 0 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 3)) (U ![0, 0, 0, 1] 0) (U ![1, 0, 0, 1] 3) (U ![0, 0, 0, 2] 0) (U ![0, 0, 0, 1] 3) ((U ![1, 0, 0, 2] 2))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 3) * (U ![1, 0, 1, 1] 3)) ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 3) * (U ![1, 0, 0, 1] 2) * (U ![1, 0, 1, 1] 3)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 0) * (U ![1, 0, 0, 2] 2))
  have ht1 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 3) * (U ![1, 0, 0, 1] 2) * (U ![1, 0, 1, 1] 3)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 2) * (U ![1, 0, 1, 1] 3)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 0) * (U ![1, 0, 0, 2] 2))
  have ht2 := seminorm_triangle δ ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 2) * (U ![1, 0, 1, 1] 3)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 3) * (U ![1, 0, 0, 2] 2)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 0) * (U ![1, 0, 0, 2] 2))
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 3) * (U ![1, 0, 1, 1] 3)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 0) * (U ![1, 0, 0, 2] 2))⁻¹) ≤ δ (face U ![1, 0, 0, 0] 2 3) + δ (face U ![0, 0, 0, 0] 0 3) + δ (face U ![1, 0, 0, 1] 2 3) + δ (face U ![0, 0, 0, 1] 0 3) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_48 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 1, 0, 0]) * U (corner ![1, 1, 0, 0]) 0 *
      (transport U (next (corner ![1, 1, 0, 0]) 0))⁻¹ *
      (if (![1, 1, 0, 0] : Corner) 0 = 1 then block U 0 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 1, 0, 0] 0 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 0) * (U ![2, 0, 0, 0] 1))⁻¹) = δ (face U ![1, 0, 0, 0] 0 1) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0)) (U ![1, 0, 0, 0] 1) (U ![1, 1, 0, 0] 0) (U ![2, 0, 0, 0] 1) (U ![1, 0, 0, 0] 0) ((1 : E))
    rw [← seminorm_face_swap δ U ![1, 0, 0, 0] 0 1]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 0) * (U ![2, 0, 0, 0] 1))⁻¹) ≤ δ (face U ![1, 0, 0, 0] 0 1) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_49 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 1, 0, 0]) * U (corner ![1, 1, 0, 0]) 1 *
      (transport U (next (corner ![1, 1, 0, 0]) 1))⁻¹ *
      (if (![1, 1, 0, 0] : Corner) 1 = 1 then block U 1 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 1, 0, 0] 1 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 1)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 1))⁻¹) = δ (face U ![0, 0, 0, 0] 0 1) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 0) (U ![1, 0, 0, 0] 1) (U ![0, 1, 0, 0] 0) (U ![0, 0, 0, 0] 1) ((U ![1, 1, 0, 0] 1))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 1)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 1) * (U ![0, 2, 0, 0] 0))⁻¹) = δ (face U ![0, 1, 0, 0] 0 1) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 1)) (U ![0, 1, 0, 0] 0) (U ![1, 1, 0, 0] 1) (U ![0, 2, 0, 0] 0) (U ![0, 1, 0, 0] 1) ((1 : E))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 1)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 1)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 1) * (U ![0, 2, 0, 0] 0))
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 1)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 1) * (U ![0, 2, 0, 0] 0))⁻¹) ≤ δ (face U ![0, 0, 0, 0] 0 1) + δ (face U ![0, 1, 0, 0] 0 1) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_50 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 1, 0, 0]) * U (corner ![1, 1, 0, 0]) 2 *
      (transport U (next (corner ![1, 1, 0, 0]) 2))⁻¹ *
      (if (![1, 1, 0, 0] : Corner) 2 = 1 then block U 2 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 1, 0, 0] 2 ν j) := by
  simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_51 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 1, 0, 0]) * U (corner ![1, 1, 0, 0]) 3 *
      (transport U (next (corner ![1, 1, 0, 0]) 3))⁻¹ *
      (if (![1, 1, 0, 0] : Corner) 3 = 1 then block U 3 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 1, 0, 0] 3 ν j) := by
  simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_52 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 1, 0, 1]) * U (corner ![1, 1, 0, 1]) 0 *
      (transport U (next (corner ![1, 1, 0, 1]) 0))⁻¹ *
      (if (![1, 1, 0, 1] : Corner) 0 = 1 then block U 0 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 1, 0, 1] 0 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 3) * (U ![1, 1, 0, 1] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 0) * (U ![2, 1, 0, 0] 3))⁻¹) = δ (face U ![1, 1, 0, 0] 0 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1)) (U ![1, 1, 0, 0] 3) (U ![1, 1, 0, 1] 0) (U ![2, 1, 0, 0] 3) (U ![1, 1, 0, 0] 0) ((1 : E))
    rw [← seminorm_face_swap δ U ![1, 1, 0, 0] 0 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 0) * (U ![2, 1, 0, 0] 3)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 0) * (U ![2, 0, 0, 0] 1) * (U ![2, 1, 0, 0] 3))⁻¹) = δ (face U ![1, 0, 0, 0] 0 1) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0)) (U ![1, 0, 0, 0] 1) (U ![1, 1, 0, 0] 0) (U ![2, 0, 0, 0] 1) (U ![1, 0, 0, 0] 0) ((U ![2, 1, 0, 0] 3))
    rw [← seminorm_face_swap δ U ![1, 0, 0, 0] 0 1]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 3) * (U ![1, 1, 0, 1] 0)) ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 0) * (U ![2, 1, 0, 0] 3)) ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 0) * (U ![2, 0, 0, 0] 1) * (U ![2, 1, 0, 0] 3))
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 3) * (U ![1, 1, 0, 1] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 0) * (U ![2, 0, 0, 0] 1) * (U ![2, 1, 0, 0] 3))⁻¹) ≤ δ (face U ![1, 1, 0, 0] 0 3) + δ (face U ![1, 0, 0, 0] 0 1) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_53 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 1, 0, 1]) * U (corner ![1, 1, 0, 1]) 1 *
      (transport U (next (corner ![1, 1, 0, 1]) 1))⁻¹ *
      (if (![1, 1, 0, 1] : Corner) 1 = 1 then block U 1 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 1, 0, 1] 1 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 3) * (U ![1, 1, 0, 1] 1)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 3) * (U ![1, 1, 0, 1] 1))⁻¹) = δ (face U ![0, 0, 0, 0] 0 1) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 0) (U ![1, 0, 0, 0] 1) (U ![0, 1, 0, 0] 0) (U ![0, 0, 0, 0] 1) ((U ![1, 1, 0, 0] 3) * (U ![1, 1, 0, 1] 1))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 3) * (U ![1, 1, 0, 1] 1)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 1) * (U ![1, 2, 0, 0] 3))⁻¹) = δ (face U ![1, 1, 0, 0] 1 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0)) (U ![1, 1, 0, 0] 3) (U ![1, 1, 0, 1] 1) (U ![1, 2, 0, 0] 3) (U ![1, 1, 0, 0] 1) ((1 : E))
    rw [← seminorm_face_swap δ U ![1, 1, 0, 0] 1 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h2 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 1) * (U ![1, 2, 0, 0] 3)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 1) * (U ![0, 2, 0, 0] 0) * (U ![1, 2, 0, 0] 3))⁻¹) = δ (face U ![0, 1, 0, 0] 0 1) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 1)) (U ![0, 1, 0, 0] 0) (U ![1, 1, 0, 0] 1) (U ![0, 2, 0, 0] 0) (U ![0, 1, 0, 0] 1) ((U ![1, 2, 0, 0] 3))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 3) * (U ![1, 1, 0, 1] 1)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 3) * (U ![1, 1, 0, 1] 1)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 1) * (U ![0, 2, 0, 0] 0) * (U ![1, 2, 0, 0] 3))
  have ht1 := seminorm_triangle δ ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 3) * (U ![1, 1, 0, 1] 1)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 1) * (U ![1, 2, 0, 0] 3)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 1) * (U ![0, 2, 0, 0] 0) * (U ![1, 2, 0, 0] 3))
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 3) * (U ![1, 1, 0, 1] 1)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 1) * (U ![0, 2, 0, 0] 0) * (U ![1, 2, 0, 0] 3))⁻¹) ≤ δ (face U ![0, 0, 0, 0] 0 1) + δ (face U ![1, 1, 0, 0] 1 3) + δ (face U ![0, 1, 0, 0] 0 1) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_54 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 1, 0, 1]) * U (corner ![1, 1, 0, 1]) 2 *
      (transport U (next (corner ![1, 1, 0, 1]) 2))⁻¹ *
      (if (![1, 1, 0, 1] : Corner) 2 = 1 then block U 2 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 1, 0, 1] 2 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 3) * (U ![1, 1, 0, 1] 2)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3))⁻¹) = δ (face U ![1, 1, 0, 0] 2 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1)) (U ![1, 1, 0, 0] 3) (U ![1, 1, 0, 1] 2) (U ![1, 1, 1, 0] 3) (U ![1, 1, 0, 0] 2) ((1 : E))
    rw [← seminorm_face_swap δ U ![1, 1, 0, 0] 2 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 3) * (U ![1, 1, 0, 1] 2)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3))⁻¹) ≤ δ (face U ![1, 1, 0, 0] 2 3) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_55 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 1, 0, 1]) * U (corner ![1, 1, 0, 1]) 3 *
      (transport U (next (corner ![1, 1, 0, 1]) 3))⁻¹ *
      (if (![1, 1, 0, 1] : Corner) 3 = 1 then block U 3 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 1, 0, 1] 3 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 3) * (U ![1, 1, 0, 1] 3)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 3) * (U ![1, 0, 0, 1] 1) * (U ![1, 1, 0, 1] 3))⁻¹) = δ (face U ![1, 0, 0, 0] 1 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0)) (U ![1, 0, 0, 0] 1) (U ![1, 1, 0, 0] 3) (U ![1, 0, 0, 1] 1) (U ![1, 0, 0, 0] 3) ((U ![1, 1, 0, 1] 3))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 3) * (U ![1, 0, 0, 1] 1) * (U ![1, 1, 0, 1] 3)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 1) * (U ![1, 1, 0, 1] 3))⁻¹) = δ (face U ![0, 0, 0, 0] 0 3) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 0) (U ![1, 0, 0, 0] 3) (U ![0, 0, 0, 1] 0) (U ![0, 0, 0, 0] 3) ((U ![1, 0, 0, 1] 1) * (U ![1, 1, 0, 1] 3))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h2 : δ (((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 1) * (U ![1, 1, 0, 1] 3)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 3) * (U ![1, 0, 0, 2] 1))⁻¹) = δ (face U ![1, 0, 0, 1] 1 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0)) (U ![1, 0, 0, 1] 1) (U ![1, 1, 0, 1] 3) (U ![1, 0, 0, 2] 1) (U ![1, 0, 0, 1] 3) ((1 : E))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h3 : δ (((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 3) * (U ![1, 0, 0, 2] 1)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 0) * (U ![1, 0, 0, 2] 1))⁻¹) = δ (face U ![0, 0, 0, 1] 0 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 3)) (U ![0, 0, 0, 1] 0) (U ![1, 0, 0, 1] 3) (U ![0, 0, 0, 2] 0) (U ![0, 0, 0, 1] 3) ((U ![1, 0, 0, 2] 1))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 3) * (U ![1, 1, 0, 1] 3)) ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 3) * (U ![1, 0, 0, 1] 1) * (U ![1, 1, 0, 1] 3)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 0) * (U ![1, 0, 0, 2] 1))
  have ht1 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 3) * (U ![1, 0, 0, 1] 1) * (U ![1, 1, 0, 1] 3)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 1) * (U ![1, 1, 0, 1] 3)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 0) * (U ![1, 0, 0, 2] 1))
  have ht2 := seminorm_triangle δ ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 1) * (U ![1, 1, 0, 1] 3)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 3) * (U ![1, 0, 0, 2] 1)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 0) * (U ![1, 0, 0, 2] 1))
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 3) * (U ![1, 1, 0, 1] 3)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 0) * (U ![1, 0, 0, 2] 1))⁻¹) ≤ δ (face U ![1, 0, 0, 0] 1 3) + δ (face U ![0, 0, 0, 0] 0 3) + δ (face U ![1, 0, 0, 1] 1 3) + δ (face U ![0, 0, 0, 1] 0 3) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_56 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 1, 1, 0]) * U (corner ![1, 1, 1, 0]) 0 *
      (transport U (next (corner ![1, 1, 1, 0]) 0))⁻¹ *
      (if (![1, 1, 1, 0] : Corner) 0 = 1 then block U 0 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 1, 1, 0] 0 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 0) * (U ![2, 1, 0, 0] 2))⁻¹) = δ (face U ![1, 1, 0, 0] 0 2) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1)) (U ![1, 1, 0, 0] 2) (U ![1, 1, 1, 0] 0) (U ![2, 1, 0, 0] 2) (U ![1, 1, 0, 0] 0) ((1 : E))
    rw [← seminorm_face_swap δ U ![1, 1, 0, 0] 0 2]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 0) * (U ![2, 1, 0, 0] 2)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 0) * (U ![2, 0, 0, 0] 1) * (U ![2, 1, 0, 0] 2))⁻¹) = δ (face U ![1, 0, 0, 0] 0 1) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0)) (U ![1, 0, 0, 0] 1) (U ![1, 1, 0, 0] 0) (U ![2, 0, 0, 0] 1) (U ![1, 0, 0, 0] 0) ((U ![2, 1, 0, 0] 2))
    rw [← seminorm_face_swap δ U ![1, 0, 0, 0] 0 1]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 0)) ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 0) * (U ![2, 1, 0, 0] 2)) ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 0) * (U ![2, 0, 0, 0] 1) * (U ![2, 1, 0, 0] 2))
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 0) * (U ![2, 0, 0, 0] 1) * (U ![2, 1, 0, 0] 2))⁻¹) ≤ δ (face U ![1, 1, 0, 0] 0 2) + δ (face U ![1, 0, 0, 0] 0 1) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_57 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 1, 1, 0]) * U (corner ![1, 1, 1, 0]) 1 *
      (transport U (next (corner ![1, 1, 1, 0]) 1))⁻¹ *
      (if (![1, 1, 1, 0] : Corner) 1 = 1 then block U 1 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 1, 1, 0] 1 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 1)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 1))⁻¹) = δ (face U ![0, 0, 0, 0] 0 1) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 0) (U ![1, 0, 0, 0] 1) (U ![0, 1, 0, 0] 0) (U ![0, 0, 0, 0] 1) ((U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 1))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 1)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 1) * (U ![1, 2, 0, 0] 2))⁻¹) = δ (face U ![1, 1, 0, 0] 1 2) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0)) (U ![1, 1, 0, 0] 2) (U ![1, 1, 1, 0] 1) (U ![1, 2, 0, 0] 2) (U ![1, 1, 0, 0] 1) ((1 : E))
    rw [← seminorm_face_swap δ U ![1, 1, 0, 0] 1 2]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h2 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 1) * (U ![1, 2, 0, 0] 2)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 1) * (U ![0, 2, 0, 0] 0) * (U ![1, 2, 0, 0] 2))⁻¹) = δ (face U ![0, 1, 0, 0] 0 1) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 1)) (U ![0, 1, 0, 0] 0) (U ![1, 1, 0, 0] 1) (U ![0, 2, 0, 0] 0) (U ![0, 1, 0, 0] 1) ((U ![1, 2, 0, 0] 2))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 1)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 1)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 1) * (U ![0, 2, 0, 0] 0) * (U ![1, 2, 0, 0] 2))
  have ht1 := seminorm_triangle δ ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 1)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 1) * (U ![1, 2, 0, 0] 2)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 1) * (U ![0, 2, 0, 0] 0) * (U ![1, 2, 0, 0] 2))
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 1)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 1) * (U ![0, 2, 0, 0] 0) * (U ![1, 2, 0, 0] 2))⁻¹) ≤ δ (face U ![0, 0, 0, 0] 0 1) + δ (face U ![1, 1, 0, 0] 1 2) + δ (face U ![0, 1, 0, 0] 0 1) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_58 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 1, 1, 0]) * U (corner ![1, 1, 1, 0]) 2 *
      (transport U (next (corner ![1, 1, 1, 0]) 2))⁻¹ *
      (if (![1, 1, 1, 0] : Corner) 2 = 1 then block U 2 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 1, 1, 0] 2 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 2)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 2))⁻¹) = δ (face U ![1, 0, 0, 0] 1 2) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0)) (U ![1, 0, 0, 0] 1) (U ![1, 1, 0, 0] 2) (U ![1, 0, 1, 0] 1) (U ![1, 0, 0, 0] 2) ((U ![1, 1, 1, 0] 2))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 2)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 2))⁻¹) = δ (face U ![0, 0, 0, 0] 0 2) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 0) (U ![1, 0, 0, 0] 2) (U ![0, 0, 1, 0] 0) (U ![0, 0, 0, 0] 2) ((U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 2))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h2 : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 2)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 2) * (U ![1, 0, 2, 0] 1))⁻¹) = δ (face U ![1, 0, 1, 0] 1 2) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0)) (U ![1, 0, 1, 0] 1) (U ![1, 1, 1, 0] 2) (U ![1, 0, 2, 0] 1) (U ![1, 0, 1, 0] 2) ((1 : E))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h3 : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 2) * (U ![1, 0, 2, 0] 1)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 0) * (U ![1, 0, 2, 0] 1))⁻¹) = δ (face U ![0, 0, 1, 0] 0 2) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 2)) (U ![0, 0, 1, 0] 0) (U ![1, 0, 1, 0] 2) (U ![0, 0, 2, 0] 0) (U ![0, 0, 1, 0] 2) ((U ![1, 0, 2, 0] 1))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 2)) ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 2)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 0) * (U ![1, 0, 2, 0] 1))
  have ht1 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 2)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 2)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 0) * (U ![1, 0, 2, 0] 1))
  have ht2 := seminorm_triangle δ ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 2)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 2) * (U ![1, 0, 2, 0] 1)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 0) * (U ![1, 0, 2, 0] 1))
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 2)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 0) * (U ![1, 0, 2, 0] 1))⁻¹) ≤ δ (face U ![1, 0, 0, 0] 1 2) + δ (face U ![0, 0, 0, 0] 0 2) + δ (face U ![1, 0, 1, 0] 1 2) + δ (face U ![0, 0, 1, 0] 0 2) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_59 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 1, 1, 0]) * U (corner ![1, 1, 1, 0]) 3 *
      (transport U (next (corner ![1, 1, 1, 0]) 3))⁻¹ *
      (if (![1, 1, 1, 0] : Corner) 3 = 1 then block U 3 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 1, 1, 0] 3 ν j) := by
  simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_60 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 1, 1, 1]) * U (corner ![1, 1, 1, 1]) 0 *
      (transport U (next (corner ![1, 1, 1, 1]) 0))⁻¹ *
      (if (![1, 1, 1, 1] : Corner) 0 = 1 then block U 0 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 1, 1, 1] 0 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 0) * (U ![2, 1, 1, 0] 3))⁻¹) = δ (face U ![1, 1, 1, 0] 0 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2)) (U ![1, 1, 1, 0] 3) (U ![1, 1, 1, 1] 0) (U ![2, 1, 1, 0] 3) (U ![1, 1, 1, 0] 0) ((1 : E))
    rw [← seminorm_face_swap δ U ![1, 1, 1, 0] 0 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 0) * (U ![2, 1, 1, 0] 3)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 0) * (U ![2, 1, 0, 0] 2) * (U ![2, 1, 1, 0] 3))⁻¹) = δ (face U ![1, 1, 0, 0] 0 2) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1)) (U ![1, 1, 0, 0] 2) (U ![1, 1, 1, 0] 0) (U ![2, 1, 0, 0] 2) (U ![1, 1, 0, 0] 0) ((U ![2, 1, 1, 0] 3))
    rw [← seminorm_face_swap δ U ![1, 1, 0, 0] 0 2]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h2 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 0) * (U ![2, 1, 0, 0] 2) * (U ![2, 1, 1, 0] 3)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 0) * (U ![2, 0, 0, 0] 1) * (U ![2, 1, 0, 0] 2) * (U ![2, 1, 1, 0] 3))⁻¹) = δ (face U ![1, 0, 0, 0] 0 1) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0)) (U ![1, 0, 0, 0] 1) (U ![1, 1, 0, 0] 0) (U ![2, 0, 0, 0] 1) (U ![1, 0, 0, 0] 0) ((U ![2, 1, 0, 0] 2) * (U ![2, 1, 1, 0] 3))
    rw [← seminorm_face_swap δ U ![1, 0, 0, 0] 0 1]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 0)) ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 0) * (U ![2, 1, 1, 0] 3)) ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 0) * (U ![2, 0, 0, 0] 1) * (U ![2, 1, 0, 0] 2) * (U ![2, 1, 1, 0] 3))
  have ht1 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 0) * (U ![2, 1, 1, 0] 3)) ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 0) * (U ![2, 1, 0, 0] 2) * (U ![2, 1, 1, 0] 3)) ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 0) * (U ![2, 0, 0, 0] 1) * (U ![2, 1, 0, 0] 2) * (U ![2, 1, 1, 0] 3))
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 0)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 0) * (U ![2, 0, 0, 0] 1) * (U ![2, 1, 0, 0] 2) * (U ![2, 1, 1, 0] 3))⁻¹) ≤ δ (face U ![1, 1, 1, 0] 0 3) + δ (face U ![1, 1, 0, 0] 0 2) + δ (face U ![1, 0, 0, 0] 0 1) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_61 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 1, 1, 1]) * U (corner ![1, 1, 1, 1]) 1 *
      (transport U (next (corner ![1, 1, 1, 1]) 1))⁻¹ *
      (if (![1, 1, 1, 1] : Corner) 1 = 1 then block U 1 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 1, 1, 1] 1 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 1)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 1))⁻¹) = δ (face U ![0, 0, 0, 0] 0 1) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 0) (U ![1, 0, 0, 0] 1) (U ![0, 1, 0, 0] 0) (U ![0, 0, 0, 0] 1) ((U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 1))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 1)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 1) * (U ![1, 2, 1, 0] 3))⁻¹) = δ (face U ![1, 1, 1, 0] 1 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 2)) (U ![1, 1, 1, 0] 3) (U ![1, 1, 1, 1] 1) (U ![1, 2, 1, 0] 3) (U ![1, 1, 1, 0] 1) ((1 : E))
    rw [← seminorm_face_swap δ U ![1, 1, 1, 0] 1 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h2 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 1) * (U ![1, 2, 1, 0] 3)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 1) * (U ![1, 2, 0, 0] 2) * (U ![1, 2, 1, 0] 3))⁻¹) = δ (face U ![1, 1, 0, 0] 1 2) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0)) (U ![1, 1, 0, 0] 2) (U ![1, 1, 1, 0] 1) (U ![1, 2, 0, 0] 2) (U ![1, 1, 0, 0] 1) ((U ![1, 2, 1, 0] 3))
    rw [← seminorm_face_swap δ U ![1, 1, 0, 0] 1 2]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h3 : δ (((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 1) * (U ![1, 2, 0, 0] 2) * (U ![1, 2, 1, 0] 3)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 1) * (U ![0, 2, 0, 0] 0) * (U ![1, 2, 0, 0] 2) * (U ![1, 2, 1, 0] 3))⁻¹) = δ (face U ![0, 1, 0, 0] 0 1) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 1)) (U ![0, 1, 0, 0] 0) (U ![1, 1, 0, 0] 1) (U ![0, 2, 0, 0] 0) (U ![0, 1, 0, 0] 1) ((U ![1, 2, 0, 0] 2) * (U ![1, 2, 1, 0] 3))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 1)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 1)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 1) * (U ![0, 2, 0, 0] 0) * (U ![1, 2, 0, 0] 2) * (U ![1, 2, 1, 0] 3))
  have ht1 := seminorm_triangle δ ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 1)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 1) * (U ![1, 2, 1, 0] 3)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 1) * (U ![0, 2, 0, 0] 0) * (U ![1, 2, 0, 0] 2) * (U ![1, 2, 1, 0] 3))
  have ht2 := seminorm_triangle δ ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 1) * (U ![1, 2, 1, 0] 3)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 0) * (U ![1, 1, 0, 0] 1) * (U ![1, 2, 0, 0] 2) * (U ![1, 2, 1, 0] 3)) ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 1) * (U ![0, 2, 0, 0] 0) * (U ![1, 2, 0, 0] 2) * (U ![1, 2, 1, 0] 3))
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 1)) * ((U ![0, 0, 0, 0] 1) * (U ![0, 1, 0, 0] 1) * (U ![0, 2, 0, 0] 0) * (U ![1, 2, 0, 0] 2) * (U ![1, 2, 1, 0] 3))⁻¹) ≤ δ (face U ![0, 0, 0, 0] 0 1) + δ (face U ![1, 1, 1, 0] 1 3) + δ (face U ![1, 1, 0, 0] 1 2) + δ (face U ![0, 1, 0, 0] 0 1) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_62 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 1, 1, 1]) * U (corner ![1, 1, 1, 1]) 2 *
      (transport U (next (corner ![1, 1, 1, 1]) 2))⁻¹ *
      (if (![1, 1, 1, 1] : Corner) 2 = 1 then block U 2 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 1, 1, 1] 2 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 2)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 2))⁻¹) = δ (face U ![1, 0, 0, 0] 1 2) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0)) (U ![1, 0, 0, 0] 1) (U ![1, 1, 0, 0] 2) (U ![1, 0, 1, 0] 1) (U ![1, 0, 0, 0] 2) ((U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 2))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 2)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 2))⁻¹) = δ (face U ![0, 0, 0, 0] 0 2) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 0) (U ![1, 0, 0, 0] 2) (U ![0, 0, 1, 0] 0) (U ![0, 0, 0, 0] 2) ((U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 2))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h2 : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 2)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 2) * (U ![1, 1, 2, 0] 3))⁻¹) = δ (face U ![1, 1, 1, 0] 2 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 1)) (U ![1, 1, 1, 0] 3) (U ![1, 1, 1, 1] 2) (U ![1, 1, 2, 0] 3) (U ![1, 1, 1, 0] 2) ((1 : E))
    rw [← seminorm_face_swap δ U ![1, 1, 1, 0] 2 3]
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h3 : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 2) * (U ![1, 1, 2, 0] 3)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 2) * (U ![1, 0, 2, 0] 1) * (U ![1, 1, 2, 0] 3))⁻¹) = δ (face U ![1, 0, 1, 0] 1 2) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0)) (U ![1, 0, 1, 0] 1) (U ![1, 1, 1, 0] 2) (U ![1, 0, 2, 0] 1) (U ![1, 0, 1, 0] 2) ((U ![1, 1, 2, 0] 3))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h4 : δ (((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 2) * (U ![1, 0, 2, 0] 1) * (U ![1, 1, 2, 0] 3)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 0) * (U ![1, 0, 2, 0] 1) * (U ![1, 1, 2, 0] 3))⁻¹) = δ (face U ![0, 0, 1, 0] 0 2) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 2)) (U ![0, 0, 1, 0] 0) (U ![1, 0, 1, 0] 2) (U ![0, 0, 2, 0] 0) (U ![0, 0, 1, 0] 2) ((U ![1, 0, 2, 0] 1) * (U ![1, 1, 2, 0] 3))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 2)) ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 2)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 0) * (U ![1, 0, 2, 0] 1) * (U ![1, 1, 2, 0] 3))
  have ht1 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 2) * (U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 2)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 2)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 0) * (U ![1, 0, 2, 0] 1) * (U ![1, 1, 2, 0] 3))
  have ht2 := seminorm_triangle δ ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 2)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 2) * (U ![1, 1, 2, 0] 3)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 0) * (U ![1, 0, 2, 0] 1) * (U ![1, 1, 2, 0] 3))
  have ht3 := seminorm_triangle δ ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 1) * (U ![1, 1, 1, 0] 2) * (U ![1, 1, 2, 0] 3)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 0) * (U ![1, 0, 1, 0] 2) * (U ![1, 0, 2, 0] 1) * (U ![1, 1, 2, 0] 3)) ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 0) * (U ![1, 0, 2, 0] 1) * (U ![1, 1, 2, 0] 3))
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 2)) * ((U ![0, 0, 0, 0] 2) * (U ![0, 0, 1, 0] 2) * (U ![0, 0, 2, 0] 0) * (U ![1, 0, 2, 0] 1) * (U ![1, 1, 2, 0] 3))⁻¹) ≤ δ (face U ![1, 0, 0, 0] 1 2) + δ (face U ![0, 0, 0, 0] 0 2) + δ (face U ![1, 1, 1, 0] 2 3) + δ (face U ![1, 0, 1, 0] 1 2) + δ (face U ![0, 0, 1, 0] 0 2) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 500000 in
private theorem path_case_63 (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    :
    δ (transport U (corner ![1, 1, 1, 1]) * U (corner ![1, 1, 1, 1]) 3 *
      (transport U (next (corner ![1, 1, 1, 1]) 3))⁻¹ *
      (if (![1, 1, 1, 1] : Corner) 3 = 1 then block U 3 else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U ![1, 1, 1, 1] 3 ν j) := by
  have h0 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 3)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 3) * (U ![1, 1, 0, 1] 2) * (U ![1, 1, 1, 1] 3))⁻¹) = δ (face U ![1, 1, 0, 0] 2 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1)) (U ![1, 1, 0, 0] 2) (U ![1, 1, 1, 0] 3) (U ![1, 1, 0, 1] 2) (U ![1, 1, 0, 0] 3) ((U ![1, 1, 1, 1] 3))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h1 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 3) * (U ![1, 1, 0, 1] 2) * (U ![1, 1, 1, 1] 3)) * ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 3) * (U ![1, 0, 0, 1] 1) * (U ![1, 1, 0, 1] 2) * (U ![1, 1, 1, 1] 3))⁻¹) = δ (face U ![1, 0, 0, 0] 1 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 0)) (U ![1, 0, 0, 0] 1) (U ![1, 1, 0, 0] 3) (U ![1, 0, 0, 1] 1) (U ![1, 0, 0, 0] 3) ((U ![1, 1, 0, 1] 2) * (U ![1, 1, 1, 1] 3))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h2 : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 3) * (U ![1, 0, 0, 1] 1) * (U ![1, 1, 0, 1] 2) * (U ![1, 1, 1, 1] 3)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 1) * (U ![1, 1, 0, 1] 2) * (U ![1, 1, 1, 1] 3))⁻¹) = δ (face U ![0, 0, 0, 0] 0 3) := by
    have he := seminorm_swap δ hc ((1 : E)) (U ![0, 0, 0, 0] 0) (U ![1, 0, 0, 0] 3) (U ![0, 0, 0, 1] 0) (U ![0, 0, 0, 0] 3) ((U ![1, 0, 0, 1] 1) * (U ![1, 1, 0, 1] 2) * (U ![1, 1, 1, 1] 3))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h3 : δ (((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 1) * (U ![1, 1, 0, 1] 2) * (U ![1, 1, 1, 1] 3)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 1) * (U ![1, 1, 0, 1] 3) * (U ![1, 1, 0, 2] 2))⁻¹) = δ (face U ![1, 1, 0, 1] 2 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 1)) (U ![1, 1, 0, 1] 2) (U ![1, 1, 1, 1] 3) (U ![1, 1, 0, 2] 2) (U ![1, 1, 0, 1] 3) ((1 : E))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h4 : δ (((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 1) * (U ![1, 1, 0, 1] 3) * (U ![1, 1, 0, 2] 2)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 3) * (U ![1, 0, 0, 2] 1) * (U ![1, 1, 0, 2] 2))⁻¹) = δ (face U ![1, 0, 0, 1] 1 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0)) (U ![1, 0, 0, 1] 1) (U ![1, 1, 0, 1] 3) (U ![1, 0, 0, 2] 1) (U ![1, 0, 0, 1] 3) ((U ![1, 1, 0, 2] 2))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have h5 : δ (((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 3) * (U ![1, 0, 0, 2] 1) * (U ![1, 1, 0, 2] 2)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 0) * (U ![1, 0, 0, 2] 1) * (U ![1, 1, 0, 2] 2))⁻¹) = δ (face U ![0, 0, 0, 1] 0 3) := by
    have he := seminorm_swap δ hc ((U ![0, 0, 0, 0] 3)) (U ![0, 0, 0, 1] 0) (U ![1, 0, 0, 1] 3) (U ![0, 0, 0, 2] 0) (U ![0, 0, 0, 1] 3) ((U ![1, 0, 0, 2] 1) * (U ![1, 1, 0, 2] 2))
    simp only [face, next]
    convert he using 1 <;> (congr 1 <;> group)
  have ht0 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 3)) ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 3) * (U ![1, 1, 0, 1] 2) * (U ![1, 1, 1, 1] 3)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 0) * (U ![1, 0, 0, 2] 1) * (U ![1, 1, 0, 2] 2))
  have ht1 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 3) * (U ![1, 1, 0, 1] 2) * (U ![1, 1, 1, 1] 3)) ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 3) * (U ![1, 0, 0, 1] 1) * (U ![1, 1, 0, 1] 2) * (U ![1, 1, 1, 1] 3)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 0) * (U ![1, 0, 0, 2] 1) * (U ![1, 1, 0, 2] 2))
  have ht2 := seminorm_triangle δ ((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 3) * (U ![1, 0, 0, 1] 1) * (U ![1, 1, 0, 1] 2) * (U ![1, 1, 1, 1] 3)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 1) * (U ![1, 1, 0, 1] 2) * (U ![1, 1, 1, 1] 3)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 0) * (U ![1, 0, 0, 2] 1) * (U ![1, 1, 0, 2] 2))
  have ht3 := seminorm_triangle δ ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 1) * (U ![1, 1, 0, 1] 2) * (U ![1, 1, 1, 1] 3)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 1) * (U ![1, 1, 0, 1] 3) * (U ![1, 1, 0, 2] 2)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 0) * (U ![1, 0, 0, 2] 1) * (U ![1, 1, 0, 2] 2))
  have ht4 := seminorm_triangle δ ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 1) * (U ![1, 1, 0, 1] 3) * (U ![1, 1, 0, 2] 2)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 0) * (U ![1, 0, 0, 1] 3) * (U ![1, 0, 0, 2] 1) * (U ![1, 1, 0, 2] 2)) ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 0) * (U ![1, 0, 0, 2] 1) * (U ![1, 1, 0, 2] 2))
  have hchain : δ (((U ![0, 0, 0, 0] 0) * (U ![1, 0, 0, 0] 1) * (U ![1, 1, 0, 0] 2) * (U ![1, 1, 1, 0] 3) * (U ![1, 1, 1, 1] 3)) * ((U ![0, 0, 0, 0] 3) * (U ![0, 0, 0, 1] 3) * (U ![0, 0, 0, 2] 0) * (U ![1, 0, 0, 2] 1) * (U ![1, 1, 0, 2] 2))⁻¹) ≤ δ (face U ![1, 1, 0, 0] 2 3) + δ (face U ![1, 0, 0, 0] 1 3) + δ (face U ![0, 0, 0, 0] 0 3) + δ (face U ![1, 1, 0, 1] 2 3) + δ (face U ![1, 0, 0, 1] 1 3) + δ (face U ![0, 0, 0, 1] 0 3) := by linarith
  convert hchain using 1 <;> simp [transport, corner, next, pathOrigin, faceTerm, pathPrefix, shiftedPrefix, Fin.sum_univ_four, Fin.sum_univ_two, block, zero, mul_assoc] <;> ring

/-- An exact nonlinear local estimate using the eight Stokes face slots.
It requires only a conjugation-invariant group seminorm. -/
theorem transport_relative_length_le (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    (b : Corner) (μ : Fin 4) :
    δ (transport U (corner b) * U (corner b) μ *
      (transport U (next (corner b) μ))⁻¹ *
      (if b μ = 1 then block U μ else 1)⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U b μ ν j) := by
  have hvec : b = ![b 0, b 1, b 2, b 3] := by ext i; fin_cases i <;> rfl
  rw [hvec]
  generalize b 0 = a, b 1 = c, b 2 = e, b 3 = f
  fin_cases a <;> fin_cases c <;> fin_cases e <;> fin_cases f <;> fin_cases μ
  · exact path_case_0 δ hc U
  · exact path_case_1 δ hc U
  · exact path_case_2 δ hc U
  · exact path_case_3 δ hc U
  · exact path_case_4 δ hc U
  · exact path_case_5 δ hc U
  · exact path_case_6 δ hc U
  · exact path_case_7 δ hc U
  · exact path_case_8 δ hc U
  · exact path_case_9 δ hc U
  · exact path_case_10 δ hc U
  · exact path_case_11 δ hc U
  · exact path_case_12 δ hc U
  · exact path_case_13 δ hc U
  · exact path_case_14 δ hc U
  · exact path_case_15 δ hc U
  · exact path_case_16 δ hc U
  · exact path_case_17 δ hc U
  · exact path_case_18 δ hc U
  · exact path_case_19 δ hc U
  · exact path_case_20 δ hc U
  · exact path_case_21 δ hc U
  · exact path_case_22 δ hc U
  · exact path_case_23 δ hc U
  · exact path_case_24 δ hc U
  · exact path_case_25 δ hc U
  · exact path_case_26 δ hc U
  · exact path_case_27 δ hc U
  · exact path_case_28 δ hc U
  · exact path_case_29 δ hc U
  · exact path_case_30 δ hc U
  · exact path_case_31 δ hc U
  · exact path_case_32 δ hc U
  · exact path_case_33 δ hc U
  · exact path_case_34 δ hc U
  · exact path_case_35 δ hc U
  · exact path_case_36 δ hc U
  · exact path_case_37 δ hc U
  · exact path_case_38 δ hc U
  · exact path_case_39 δ hc U
  · exact path_case_40 δ hc U
  · exact path_case_41 δ hc U
  · exact path_case_42 δ hc U
  · exact path_case_43 δ hc U
  · exact path_case_44 δ hc U
  · exact path_case_45 δ hc U
  · exact path_case_46 δ hc U
  · exact path_case_47 δ hc U
  · exact path_case_48 δ hc U
  · exact path_case_49 δ hc U
  · exact path_case_50 δ hc U
  · exact path_case_51 δ hc U
  · exact path_case_52 δ hc U
  · exact path_case_53 δ hc U
  · exact path_case_54 δ hc U
  · exact path_case_55 δ hc U
  · exact path_case_56 δ hc U
  · exact path_case_57 δ hc U
  · exact path_case_58 δ hc U
  · exact path_case_59 δ hc U
  · exact path_case_60 δ hc U
  · exact path_case_61 δ hc U
  · exact path_case_62 δ hc U
  · exact path_case_63 δ hc U

/-- Identity-fiber specialization of the relative path estimate. -/
theorem transport_length_le (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g * U * g⁻¹) = δ U) (U : Field E)
    (hb : ∀ μ, block U μ = 1) (b : Corner) (μ : Fin 4) :
    δ (transport U (corner b) * U (corner b) μ *
      (transport U (next (corner b) μ))⁻¹) ≤
        ∑ ν : Fin 4, ∑ j : Fin 2, δ (faceTerm U b μ ν j) := by
  simpa only [hb, ite_self, inv_one, mul_one] using transport_relative_length_le δ hc U b μ

end Cell

end Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge
