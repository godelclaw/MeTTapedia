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

lemma length_mul_inv (U V : SU2WilsonBlockPilot.SU2) :
    length (U*V⁻¹)=‖U.val-V.val‖ := by
  have hv : V.val*(V⁻¹).val=1 := congrArg Subtype.val (mul_inv_cancel V)
  change ‖(U*V⁻¹).val-1‖=‖U.val-V.val‖
  calc
    _ = ‖(U.val-V.val)*(V⁻¹).val‖ := by
      congr 1
      simp only [Submonoid.coe_mul,sub_mul,hv]
    _ = _ := norm_mul_right _ _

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

/-- The distance between two group elements is a seminorm on their product
when the original seminorm is invariant under conjugation. -/
def pairDifference {E : Type*} [Group E] (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g*U*g⁻¹)=δ U) : GroupSeminorm (E×E) where
  toFun x := δ (x.1*x.2⁻¹)
  map_one' := by simp
  mul_le' x y := by
    change δ ((x.1*y.1)*(x.2*y.2)⁻¹) ≤ δ (x.1*x.2⁻¹)+δ (y.1*y.2⁻¹)
    calc
      _ = δ ((x.1*x.2⁻¹)*(x.2*(y.1*y.2⁻¹)*x.2⁻¹)) := by congr 1;group
      _ ≤ δ (x.1*x.2⁻¹)+δ (x.2*(y.1*y.2⁻¹)*x.2⁻¹) := map_mul_le_add δ _ _
      _ = _ := by rw [hc]
  inv' x := by
    change δ (x.1⁻¹*(x.2⁻¹)⁻¹)=δ (x.1*x.2⁻¹)
    calc
      _ = δ (x.1⁻¹*((x.1*x.2⁻¹)⁻¹)*(x.1⁻¹)⁻¹) := by congr 1;group
      _ = _ := by rw [hc,map_inv_eq_map]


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

/-! ## Rooted comparison without conjugation invariance -/

/-- The increasing-coordinate forest on the closed cell. Coordinates equal
to two belong to the neighboring rooted cell and are even. -/
def Rooted (U : Field E) : Prop :=
  ∀ v μ, v μ≠1 → (∀ ν, μ<ν → v ν≠1) → U v μ=1

def cornerWeight (b : Corner) : ℕ := ∑ i, (b i).val

lemma cornerWeight_le (b : Corner) : cornerWeight b≤4 := by
  have h (i : Fin 4) := (b i).isLt
  simp only [cornerWeight,Fin.sum_univ_four]
  omega

lemma cornerWeight_clear (b : Corner) (ν : Fin 4) (hν : b ν=1) :
    cornerWeight (Function.update b ν 0)+1=cornerWeight b := by
  fin_cases ν <;> simp_all [cornerWeight,Fin.sum_univ_four,Function.update] <;> omega

lemma corner_eq_one_iff (b : Corner) (i : Fin 4) : corner b i=1 ↔ b i=1 := by
  simp only [Fin.ext_iff,corner_apply,Fin.val_one]

lemma corner_next_clear (b : Corner) (ν : Fin 4) (hν : b ν=1) :
    next (corner (Function.update b ν 0)) ν=corner b := by
  funext i
  apply Fin.ext
  by_cases hi : i=ν
  · subst i;simp [next_apply,Fin.val_add,corner_apply,hν]
  · simp [next_apply,Ne.symm hi,corner_apply,Function.update_of_ne hi]

lemma exists_highest_one (b : Corner) (μ : Fin 4) (h : ∃ ν, μ<ν ∧ b ν=1) :
    ∃ ν, μ<ν ∧ b ν=1 ∧ ∀ i, ν < i → b i=0 := by
  let s : Finset (Fin 4) := univ.filter (fun i => b i=1)
  obtain ⟨j,hμj,hj⟩ := h
  have hjs : j∈s := by simp [s,hj]
  have hs : s.Nonempty := ⟨j,hjs⟩
  refine ⟨s.max' hs,lt_of_lt_of_le hμj (s.le_max' j hjs),?_,?_⟩
  · exact (mem_filter.mp (s.max'_mem hs)).2
  · intro i hi
    by_contra hz
    have hone : b i=1 := by
      have hb := (b i).isLt
      have hn : (b i).val≠0 := by intro hv;apply hz;exact Fin.ext hv
      apply Fin.ext
      omega
    have his : i∈s := by simp [s,hone]
    exact (not_le_of_gt hi) (s.le_max' i his)

lemma rooted_corner (U : Field E) (hU : Rooted U) (b : Corner) (μ : Fin 4)
    (hμ : b μ=0) (hh : ∀ ν, μ<ν → b ν=0) : U (corner b) μ=1 := by
  apply hU
  · simp only [ne_eq,corner_eq_one_iff,hμ];decide
  · intro ν hν
    simp only [ne_eq,corner_eq_one_iff,hh ν hν];decide

lemma rooted_clear_transverse (U : Field E) (hU : Rooted U) (b : Corner) (μ ν : Fin 4)
    (hμν : μ<ν) (hh : ∀ i, ν < i → b i=0) :
    U (corner (Function.update b ν 0)) ν=1 ∧
      U (next (corner (Function.update b ν 0)) μ) ν=1 := by
  constructor
  · apply rooted_corner U hU _ ν (by simp)
    intro i hi
    simp [Function.update_of_ne (ne_of_gt hi),hh i hi]
  · apply hU
    · simp only [next_apply,ite_eq_right (ne_of_lt hμν),ne_eq,corner_eq_one_iff]
      simp
    · intro i hi
      have hμi : μ≠i := ne_of_lt (lt_trans hμν hi)
      simp only [next_apply,ite_eq_right hμi,ne_eq,corner_eq_one_iff]
      simp [Function.update_of_ne (ne_of_gt hi),hh i hi]

lemma rooted_nonwrap_bound (δ : GroupSeminorm E) (U : Field E) (hU : Rooted U)
    {M : ℝ} (hM : 0≤M) (hf : ∀ b : Corner, ∀ μ ν : Fin 4, μ≠ν →
      δ (face U (corner b) μ ν)≤M) (b : Corner) (μ : Fin 4) (hμ : b μ=0) :
    δ (U (corner b) μ)≤(cornerWeight b : ℝ)*M := by
  suffices ∀ k, ∀ b : Corner, cornerWeight b=k → ∀ μ : Fin 4, b μ=0 →
      δ (U (corner b) μ)≤(k : ℝ)*M from this _ b rfl μ hμ
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro b hk μ hμ
    by_cases hh : ∀ ν, μ<ν → b ν=0
    · rw [rooted_corner U hU b μ hμ hh,map_one_eq_zero]
      positivity
    · have he : ∃ ν, μ<ν ∧ b ν=1 := by
        push Not at hh
        obtain ⟨ν,hμν,hν⟩ := hh
        refine ⟨ν,hμν,?_⟩
        apply Fin.ext
        have hb := (b ν).isLt
        have hn : (b ν).val≠0 := by intro hv;apply hν;exact Fin.ext hv
        omega
      obtain ⟨ν,hμν,hν,hhigh⟩ := exists_highest_one b μ he
      let a := Function.update b ν 0
      have hr := cornerWeight_clear b ν hν
      have hlt : cornerWeight a < k := by dsimp [a];omega
      have hrec := ih _ hlt a rfl μ (by simp [a,Function.update_of_ne (ne_of_lt hμν),hμ])
      obtain ⟨ht0,ht1⟩ := rooted_clear_transverse U hU b μ ν hμν hhigh
      have heq : U (corner b) μ=(face U (corner a) μ ν)⁻¹*U (corner a) μ := by
        simp only [face,a,ht0,ht1,corner_next_clear b ν hν,inv_one,mul_one]
        group
      rw [heq]
      calc
        _ ≤ δ ((face U (corner a) μ ν)⁻¹)+δ (U (corner a) μ) := map_mul_le_add δ _ _
        _ ≤ M+(cornerWeight a : ℝ)*M := add_le_add (by rw [map_inv_eq_map];exact hf a μ ν (ne_of_lt hμν)) hrec
        _ = (k : ℝ)*M := by
          have hr' : (cornerWeight a : ℝ)+1=k := by exact_mod_cast (hr.trans hk)
          nlinarith

lemma exists_highest_other_one (b : Corner) (μ : Fin 4)
    (h : ∃ ν, ν≠μ ∧ b ν=1) :
    ∃ ν, ν≠μ ∧ b ν=1 ∧ ∀ i, ν < i → i≠μ → b i=0 := by
  let s : Finset (Fin 4) := univ.filter (fun i => i≠μ ∧ b i=1)
  obtain ⟨j,hjμ,hj⟩ := h
  have hjs : j∈s := by simp [s,hjμ,hj]
  have hs : s.Nonempty := ⟨j,hjs⟩
  refine ⟨s.max' hs,(mem_filter.mp (s.max'_mem hs)).2.1,
    (mem_filter.mp (s.max'_mem hs)).2.2,?_⟩
  intro i hi hiμ
  by_contra hz
  have hone : b i=1 := by
    have hb := (b i).isLt
    have hn : (b i).val≠0 := by intro hv;apply hz;exact Fin.ext hv
    apply Fin.ext
    omega
  have his : i∈s := by simp [s,hiμ,hone]
  exact (not_le_of_gt hi) (s.le_max' i his)

lemma rooted_wrap_endpoint (U : Field E) (hU : Rooted U) (b : Corner) (μ ν : Fin 4)
    (hνμ : ν<μ) (hμ : b μ=1) (hh : ∀ i, ν < i → i≠μ → b i=0) :
    U (next (corner (Function.update b ν 0)) μ) ν=1 := by
  apply hU
  · simp only [next_apply,ite_eq_right (ne_of_gt hνμ),ne_eq,corner_eq_one_iff]
    simp
  · intro i hi
    by_cases hiμ : i=μ
    · subst i
      intro he
      have hv := congrArg Fin.val he
      simp [next_apply,Fin.val_add,corner_apply,Function.update_of_ne (ne_of_gt hνμ),hμ] at hv
    · simp only [next_apply,ite_eq_right (Ne.symm hiμ),ne_eq,corner_eq_one_iff]
      simp [Function.update_of_ne (ne_of_gt hi),hh i hi hiμ]

lemma corner_single_one (b : Corner) (μ : Fin 4) (hμ : b μ=1)
    (hh : ∀ ν, ν≠μ → b ν=0) : corner b=next zero μ := by
  funext i
  apply Fin.ext
  by_cases hi : i=μ
  · subst i
    simp only [corner_apply,hμ,next_apply,ite_true]
    fin_cases μ <;> rfl
  · simp only [corner_apply,hh i hi,next_apply,ite_eq_right (Ne.symm hi)]
    fin_cases i <;> rfl

/-- Rooted cell coercivity needs no conjugation invariance of the seminorm.
This permits its use on differences of fields with the same retained links. -/
theorem rooted_length_le_weight (δ : GroupSeminorm E) (U : Field E) (hU : Rooted U)
    (hB : ∀ μ, δ (block U μ)=0) {M : ℝ} (hM : 0≤M)
    (hf : ∀ b : Corner, ∀ μ ν : Fin 4, μ≠ν → δ (face U (corner b) μ ν)≤M)
    (b : Corner) (μ : Fin 4) : δ (U (corner b) μ)≤5*(cornerWeight b : ℝ)*M := by
  suffices ∀ k, ∀ b : Corner, cornerWeight b=k → ∀ μ : Fin 4,
      δ (U (corner b) μ)≤5*(k : ℝ)*M from this _ b rfl μ
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro b hk μ
    by_cases hμ0 : b μ=0
    · have hn := rooted_nonwrap_bound δ U hU hM hf b μ hμ0
      rw [hk] at hn
      nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ)≤k) hM]
    · have hμ : b μ=1 := by
        have hb := (b μ).isLt
        have hn : (b μ).val≠0 := by intro hv;apply hμ0;exact Fin.ext hv
        apply Fin.ext
        omega
      by_cases hh : ∀ ν, ν≠μ → b ν=0
      · have hz : U zero μ=1 := by
          apply hU
          · fin_cases μ <;> decide
          · intro ν _;fin_cases ν <;> decide
        rw [corner_single_one b μ hμ hh]
        have he : U (next zero μ) μ=block U μ := by simp [block,hz]
        rw [he,hB]
        positivity
      · have hex : ∃ ν, ν≠μ ∧ b ν=1 := by
          push Not at hh
          obtain ⟨ν,hνμ,hν⟩ := hh
          refine ⟨ν,hνμ,?_⟩
          have hb := (b ν).isLt
          have hn : (b ν).val≠0 := by intro hv;apply hν;exact Fin.ext hv
          apply Fin.ext
          omega
        obtain ⟨ν,hνμ,hν,hhigh⟩ := exists_highest_other_one b μ hex
        let a := Function.update b ν 0
        have hr := cornerWeight_clear b ν hν
        have hlt : cornerWeight a < k := by dsimp [a];omega
        have hrec := ih _ hlt a rfl μ
        have hr' : (cornerWeight a : ℝ)+1=k := by exact_mod_cast (hr.trans hk)
        rcases lt_or_gt_of_ne hνμ with hlt | hgt
        · have ht := rooted_wrap_endpoint U hU b μ ν hlt hμ hhigh
          have heq : U (corner b) μ=(U (corner a) ν)⁻¹*
              face U (corner a) ν μ*U (corner a) μ := by
            simp only [face,a,ht,corner_next_clear b ν hν,inv_one,mul_one]
            group
          have hn := rooted_nonwrap_bound δ U hU hM hf a ν (by simp [a])
          have hw : (cornerWeight a : ℝ)≤4 := by exact_mod_cast cornerWeight_le a
          have hf' := hf a ν μ hνμ
          rw [heq]
          calc
            _ ≤ δ ((U (corner a) ν)⁻¹*face U (corner a) ν μ)+δ (U (corner a) μ) := map_mul_le_add δ _ _
            _ ≤ δ ((U (corner a) ν)⁻¹)+δ (face U (corner a) ν μ)+δ (U (corner a) μ) :=
              add_le_add (map_mul_le_add δ _ _) le_rfl
            _ ≤ 5*(k : ℝ)*M := by rw [map_inv_eq_map];nlinarith
        · have hh' : ∀ i, ν < i → b i=0 := fun i hi =>
            hhigh i hi (ne_of_gt (lt_trans hgt hi))
          obtain ⟨ht0,ht1⟩ := rooted_clear_transverse U hU b μ ν hgt hh'
          have heq : U (corner b) μ=(face U (corner a) μ ν)⁻¹*U (corner a) μ := by
            simp only [face,a,ht0,ht1,corner_next_clear b ν hν,inv_one,mul_one]
            group
          rw [heq]
          calc
            _ ≤ δ ((face U (corner a) μ ν)⁻¹)+δ (U (corner a) μ) := map_mul_le_add δ _ _
            _ ≤ M+5*(cornerWeight a : ℝ)*M :=
              add_le_add (by rw [map_inv_eq_map];exact hf a μ ν hνμ.symm) hrec
            _ ≤ 5*(k : ℝ)*M := by nlinarith

theorem rooted_length_le (δ : GroupSeminorm E) (U : Field E) (hU : Rooted U)
    (hB : ∀ μ, δ (block U μ)=0) {M : ℝ} (hM : 0≤M)
    (hf : ∀ b : Corner, ∀ μ ν : Fin 4, μ≠ν → δ (face U (corner b) μ ν)≤M)
    (b : Corner) (μ : Fin 4) : δ (U (corner b) μ)≤20*M := by
  have h := rooted_length_le_weight δ U hU hB hM hf b μ
  have hw : (cornerWeight b : ℝ)≤4 := by exact_mod_cast cornerWeight_le b
  nlinarith

set_option maxHeartbeats 1000000 in
theorem rooted_sq_le (δ : GroupSeminorm E) (U : Field E) (hU : Rooted U)
    (hB : ∀ μ, δ (block U μ)=0) (b : Corner) (μ : Fin 4) :
    δ (U (corner b) μ)^2 ≤
      400*∑ a : Corner, ∑ ν : Fin 4, ∑ ρ : Fin 4, δ (face U (corner a) ν ρ)^2 := by
  let S : ℝ := ∑ a : Corner, ∑ ν : Fin 4, ∑ ρ : Fin 4, δ (face U (corner a) ν ρ)^2
  have hS : 0≤S := by dsimp [S];positivity
  have hf (a : Corner) (ν ρ : Fin 4) (_ : ν≠ρ) : δ (face U (corner a) ν ρ)≤Real.sqrt S := by
    apply Real.le_sqrt_of_sq_le
    calc
      _ ≤ ∑ i : Fin 4, δ (face U (corner a) ν i)^2 :=
        single_le_sum (fun i _ => sq_nonneg (δ (face U (corner a) ν i))) (mem_univ ρ)
      _ ≤ ∑ j : Fin 4, ∑ i : Fin 4, δ (face U (corner a) j i)^2 :=
        single_le_sum (fun j _ => sum_nonneg (fun i _ => sq_nonneg (δ (face U (corner a) j i)))) (mem_univ ν)
      _ ≤ S := by
        dsimp only [S]
        exact single_le_sum (fun a' _ => sum_nonneg (fun j _ =>
          sum_nonneg (fun i _ => sq_nonneg (δ (face U (corner a') j i))))) (mem_univ a)
  have h := rooted_length_le δ U hU hB (Real.sqrt_nonneg S) hf b μ
  have hs := (sq_le_sq₀ (apply_nonneg δ _) (by positivity : 0≤20*Real.sqrt S)).2 h
  change _≤400*S
  calc
    _ ≤ (20*Real.sqrt S)^2 := hs
    _ = 400*S := by rw [mul_pow,Real.sq_sqrt hS];norm_num

end Cell

end Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge
