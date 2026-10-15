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


/-- The curvature-dependent loss in changing a conjugating path. -/
theorem length_commutator_le (U V : SU2) :
    length (U*V*U⁻¹*V⁻¹)≤2*length U*length V := by
  have he : U*V*U⁻¹*V⁻¹=(U*V)*(V*U)⁻¹ :=by group
  rw [he,length_mul_inv]
  change ‖U.val*V.val-V.val*U.val‖≤2*‖U.val-1‖*‖V.val-1‖
  have heq : U.val*V.val-V.val*U.val=(U.val-1)*(V.val-1)-(V.val-1)*(U.val-1) :=by noncomm_ring
  rw [heq]
  calc
    _ ≤‖(U.val-1)*(V.val-1)‖+‖(V.val-1)*(U.val-1)‖ :=norm_sub_le _ _
    _ ≤‖U.val-1‖*‖V.val-1‖+‖V.val-1‖*‖U.val-1‖ :=add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ =_ :=by ring


/-- Changing the conjugating path pays the reference curvature explicitly. -/
theorem length_conjugation_pair_le (g h U V : SU2) :
    length ((g*U*g⁻¹)*(h*V*h⁻¹)⁻¹)≤
      length (U*V⁻¹)+2*length (g*h⁻¹)*length V := by
  have htri:=seminorm_triangle length (g*U*g⁻¹) (g*V*g⁻¹) (h*V*h⁻¹)
  have hfirst : length ((g*U*g⁻¹)*(g*V*g⁻¹)⁻¹)=length (U*V⁻¹) := by
    rw [show (g*U*g⁻¹)*(g*V*g⁻¹)⁻¹=g*(U*V⁻¹)*g⁻¹ by group,length_conjugate]
  have hlast : length ((g*V*g⁻¹)*(h*V*h⁻¹)⁻¹)=
      length ((h⁻¹*g)*V*(h⁻¹*g)⁻¹*V⁻¹) := by
    rw [show (g*V*g⁻¹)*(h*V*h⁻¹)⁻¹=
      h*((h⁻¹*g)*V*(h⁻¹*g)⁻¹*V⁻¹)*h⁻¹ by group,length_conjugate]
  have hpath : length (h⁻¹*g)=length (g*h⁻¹) :=by
    rw [show h⁻¹*g=h⁻¹*(g*h⁻¹)*(h⁻¹)⁻¹ by group,length_conjugate]
  have hc:=length_commutator_le (h⁻¹*g) V
  rw [hpath] at hc
  rw [hfirst,hlast] at htri
  linarith

lemma seminorm_mul_sq_le {E : Type*} [Group E] (δ : GroupSeminorm E) (a b : E) :
    δ (a*b)^2≤2*(δ a^2+δ b^2) := by
  have h:=map_mul_le_add δ a b
  have hsq:=(sq_le_sq₀ (apply_nonneg δ _) (add_nonneg (apply_nonneg δ _) (apply_nonneg δ _))).mpr h
  nlinarith [sq_nonneg (δ a-δ b)]

theorem sum_length_quotient_pair_le {I : Type*} [Fintype I]
    (U V R S : I → SU2) :
    (∑l,length ((U l*(R l)⁻¹)*(V l*(S l)⁻¹)⁻¹)^2)≤
      2*(∑l,length (U l*(V l)⁻¹)^2)+2*∑l,length (R l*(S l)⁻¹)^2 := by
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l _
  have h:=seminorm_mul_sq_le (pairDifference length length_conjugate) (U l,V l) (R l,S l)⁻¹
  rw [map_inv_eq_map] at h
  change length ((U l*(R l)⁻¹)*(V l*(S l)⁻¹)⁻¹)^2≤
    2*(length (U l*(V l)⁻¹)^2+length (R l*(S l)⁻¹)^2) at h
  nlinarith only [h]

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

/-- Rooted cell coercivity with the retained-link source kept explicit.
No conjugation invariance is required of the seminorm. -/
theorem rooted_length_le_weight_with_block (δ : GroupSeminorm E) (U : Field E) (hU : Rooted U)
    {M : ℝ} (hM : 0≤M) (hB : ∀ μ, δ (block U μ)≤M)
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
        rw [he]
        have hkpos : (1:ℝ)≤k := by
          have hh := Finset.single_le_sum (f:=fun i : Fin 4 => (b i).val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ μ)
          rw [hμ] at hh
          change 1≤cornerWeight b at hh
          rw [hk] at hh
          exact_mod_cast hh
        exact (hB μ).trans (by nlinarith)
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

theorem rooted_length_le_with_block (δ : GroupSeminorm E) (U : Field E) (hU : Rooted U)
    {M : ℝ} (hM : 0≤M) (hB : ∀ μ,δ (block U μ)≤M)
    (hf : ∀ b : Corner, ∀ μ ν : Fin 4, μ≠ν → δ (face U (corner b) μ ν)≤M)
    (b : Corner) (μ : Fin 4) : δ (U (corner b) μ)≤20*M := by
  have h:=rooted_length_le_weight_with_block δ U hU hM hB hf b μ
  have hw : (cornerWeight b : ℝ)≤4 :=by exact_mod_cast cornerWeight_le b
  nlinarith

set_option maxHeartbeats 1000000 in
theorem rooted_sq_le_with_block (δ : GroupSeminorm E) (U : Field E) (hU : Rooted U)
    (b : Corner) (μ : Fin 4) :
    δ (U (corner b) μ)^2≤400*((∑a : Corner,∑ν : Fin 4,∑ρ : Fin 4,
      δ (face U (corner a) ν ρ)^2)+∑ν : Fin 4,δ (block U ν)^2) := by
  let S : ℝ:=∑a : Corner,∑ν : Fin 4,∑ρ : Fin 4,δ (face U (corner a) ν ρ)^2
  let B : ℝ:=∑ν : Fin 4,δ (block U ν)^2
  have hS : 0≤S :=by dsimp [S];positivity
  have hB : 0≤B :=by dsimp [B];positivity
  have hf (a : Corner) (ν ρ : Fin 4) (_ : ν≠ρ) : δ (face U (corner a) ν ρ)≤Real.sqrt (S+B) := by
    apply Real.le_sqrt_of_sq_le
    apply le_trans ?_ (le_add_of_nonneg_right hB)
    calc
      _ ≤∑i : Fin 4,δ (face U (corner a) ν i)^2 :=
        single_le_sum (fun i _ => sq_nonneg _) (mem_univ ρ)
      _ ≤∑j : Fin 4,∑i : Fin 4,δ (face U (corner a) j i)^2 :=
        single_le_sum (fun j _ => sum_nonneg (fun i _ => sq_nonneg (δ (face U (corner a) j i)))) (mem_univ ν)
      _ ≤S :=by
        dsimp only [S]
        exact single_le_sum (fun a' _ => sum_nonneg (fun j _ => sum_nonneg
          (fun i _ => sq_nonneg (δ (face U (corner a') j i))))) (mem_univ a)
  have hb (ν : Fin 4) : δ (block U ν)≤Real.sqrt (S+B) := by
    apply Real.le_sqrt_of_sq_le
    exact (single_le_sum (fun i _ => sq_nonneg (δ (block U i))) (mem_univ ν)).trans (le_add_of_nonneg_left hS)
  have h:=rooted_length_le_with_block δ U hU (Real.sqrt_nonneg (S+B)) hb hf b μ
  have hs:=(sq_le_sq₀ (apply_nonneg δ _) (by positivity : 0≤20*Real.sqrt (S+B))).2 h
  change _≤400*(S+B)
  calc
    _ ≤(20*Real.sqrt (S+B))^2 :=hs
    _ =_ :=by rw [mul_pow,Real.sq_sqrt (add_nonneg hS hB)];norm_num

/-- The zero-retained-source specialization of the rooted cell estimate. -/
theorem rooted_length_le_weight (δ : GroupSeminorm E) (U : Field E) (hU : Rooted U)
    (hB : ∀ μ, δ (block U μ)=0) {M : ℝ} (hM : 0≤M)
    (hf : ∀ b : Corner, ∀ μ ν : Fin 4, μ≠ν → δ (face U (corner b) μ ν)≤M)
    (b : Corner) (μ : Fin 4) : δ (U (corner b) μ)≤5*(cornerWeight b : ℝ)*M := by
  exact rooted_length_le_weight_with_block δ U hU hM
    (fun ν => by rw [hB];exact hM) hf b μ

theorem rooted_length_le (δ : GroupSeminorm E) (U : Field E) (hU : Rooted U)
    (hB : ∀ μ, δ (block U μ)=0) {M : ℝ} (hM : 0≤M)
    (hf : ∀ b : Corner, ∀ μ ν : Fin 4, μ≠ν → δ (face U (corner b) μ ν)≤M)
    (b : Corner) (μ : Fin 4) : δ (U (corner b) μ)≤20*M := by
  exact rooted_length_le_with_block δ U hU hM
    (fun ν => by rw [hB];exact hM) hf b μ

theorem rooted_sq_le (δ : GroupSeminorm E) (U : Field E) (hU : Rooted U)
    (hB : ∀ μ, δ (block U μ)=0) (b : Corner) (μ : Fin 4) :
    δ (U (corner b) μ)^2 ≤
      400*∑ a : Corner, ∑ ν : Fin 4, ∑ ρ : Fin 4, δ (face U (corner a) ν ρ)^2 := by
  simpa only [hB,zero_pow (by decide : 2≠0),sum_const_zero,add_zero] using
    rooted_sq_le_with_block δ U hU b μ


end Cell

end Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge

section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Finset MeasureTheory
open scoped Classical BigOperators

namespace Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.BoxCell
variable {E : Type*} [Group E]
abbrev Point := Fin 4 → ℕ
abbrev Field (E : Type*) := Point → Fin 4 → E
abbrev Corner (w : Fin 4 → ℕ) := ∀i,Fin (w i)
def point {w : Fin 4 → ℕ} (b : Corner w) : Point := fun i => (b i).val
def next (v : Point) (μ : Fin 4) : Point := Function.update v μ (v μ+1)
def face (U : Field E) (v : Point) (μ ν : Fin 4) : E :=
  U v μ*U (next v μ) ν*(U (next v ν) μ)⁻¹*(U v ν)⁻¹

def Rooted (w : Fin 4 → ℕ) (U : Field E) : Prop :=
  ∀v μ,(∀i,v i≤w i) → (v μ+1<w μ ∨ v μ=w μ) →
    (∀i,μ < i → v i=0 ∨ v i=w i) → U v μ=1

def axisEnd (w : Fin 4 → ℕ) (μ : Fin 4) : Point := Function.update 0 μ (w μ-1)
def weight {w : Fin 4 → ℕ} (b : Corner w) : ℕ := ∑i,(b i).val

def lower {w : Fin 4 → ℕ} (b : Corner w) (ν : Fin 4) : Corner w :=
  Function.update b ν ⟨(b ν).val-1,(Nat.sub_le _ _).trans_lt (b ν).isLt⟩

lemma weight_le {w : Fin 4 → ℕ} (hw : ∀i,w i≤3) (b : Corner w) : weight b≤8 := by
  have h (i : Fin 4) : (b i).val≤2 := by have hb:=(b i).isLt;have hi:=hw i;omega
  simpa only [weight,Fin.sum_univ_four] using
    (show (b 0).val+(b 1).val+(b 2).val+(b 3).val≤8 by
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      have h3 := h 3
      omega)

lemma weight_lower {w : Fin 4 → ℕ} (b : Corner w) (ν : Fin 4) (hν : 0<(b ν).val) :
    weight (lower b ν)+1=weight b := by
  fin_cases ν <;> simp_all [weight,lower,Fin.sum_univ_four,Function.update] <;> omega

lemma next_lower {w : Fin 4 → ℕ} (b : Corner w) (ν : Fin 4) (hν : 0<(b ν).val) :
    next (point (lower b ν)) ν=point b := by
  funext i
  by_cases hi : i=ν
  · subst i
    simp only [next,Function.update_self,point,lower,Function.update_self]
    omega
  · simp only [next,Function.update_of_ne hi,point,lower,Function.update_of_ne hi]

lemma exists_highest {w : Fin 4 → ℕ} (b : Corner w) (μ : Fin 4)
    (h : ∃ν,μ < ν ∧ 0<(b ν).val) :
    ∃ν,μ < ν ∧ 0<(b ν).val ∧ ∀i,ν < i → (b i).val=0 := by
  let s := Finset.univ.filter (fun i => 0<(b i).val)
  obtain ⟨j,hμj,hj⟩:=h
  have hj' : j∈s := by simp [s,hj]
  have hs : s.Nonempty:=⟨j,hj'⟩
  refine ⟨s.max' hs,lt_of_lt_of_le hμj (s.le_max' j hj'),(mem_filter.mp (s.max'_mem hs)).2,?_⟩
  intro i hi
  by_contra hz
  have his : i∈s := by simp [s];omega
  exact (not_le_of_gt hi) (s.le_max' i his)

lemma exists_highest_other {w : Fin 4 → ℕ} (b : Corner w) (μ : Fin 4)
    (h : ∃ν,ν≠μ ∧ 0<(b ν).val) :
    ∃ν,ν≠μ ∧ 0<(b ν).val ∧ ∀i,ν < i → i≠μ → (b i).val=0 := by
  let s := Finset.univ.filter (fun i => i≠μ ∧ 0<(b i).val)
  obtain ⟨j,hjμ,hj⟩:=h
  have hj' : j∈s := by simp [s,hjμ,hj]
  have hs : s.Nonempty:=⟨j,hj'⟩
  refine ⟨s.max' hs,(mem_filter.mp (s.max'_mem hs)).2.1,
    (mem_filter.mp (s.max'_mem hs)).2.2,?_⟩
  intro i hi hiμ
  by_contra hz
  have his : i∈s := by simp [s,hiμ];omega
  exact (not_le_of_gt hi) (s.le_max' i his)

lemma rooted_corner {w : Fin 4 → ℕ} (U : Field E) (hU : Rooted w U) (b : Corner w)
    (μ : Fin 4) (hμ : (b μ).val+1<w μ) (hh : ∀i,μ < i → (b i).val=0) : U (point b) μ=1 :=
  hU _ _ (fun i => (b i).isLt.le) (Or.inl hμ) (fun i hi => Or.inl (hh i hi))

lemma rooted_transverse {w : Fin 4 → ℕ} (U : Field E) (hU : Rooted w U) (b : Corner w)
    (μ ν : Fin 4) (hμν : μ < ν) (hν : 0<(b ν).val)
    (hh : ∀i,ν < i → (b i).val=0) :
    U (point (lower b ν)) ν=1 ∧ U (next (point (lower b ν)) μ) ν=1 := by
  have hνw := (b ν).isLt
  constructor
  · apply rooted_corner U hU
    · simp only [lower,Function.update_self];omega
    · intro i hi
      simp only [lower,Function.update_of_ne (ne_of_gt hi)]
      exact hh i hi
  · apply hU
    · intro i
      by_cases hi : i=μ
      · subst i
        simp only [next,Function.update_self,point,lower,Function.update_of_ne (ne_of_lt hμν)]
        exact (b μ).isLt
      · simp only [next,Function.update_of_ne hi,point]
        exact (lower b ν i).isLt.le
    · apply Or.inl
      simp only [next,Function.update_of_ne (ne_of_gt hμν),point,lower,Function.update_self]
      omega
    · intro i hi
      apply Or.inl
      simp only [next,Function.update_of_ne (ne_of_gt (lt_trans hμν hi)),point,lower,
        Function.update_of_ne (ne_of_gt hi)]
      exact hh i hi

lemma rooted_wrap_endpoint {w : Fin 4 → ℕ} (U : Field E) (hU : Rooted w U) (b : Corner w)
    (μ ν : Fin 4) (hνμ : ν < μ) (hμ : (b μ).val+1=w μ) (hν : 0<(b ν).val)
    (hh : ∀i,ν < i → i≠μ → (b i).val=0) :
    U (next (point (lower b ν)) μ) ν=1 := by
  apply hU
  · intro i
    by_cases hi : i=μ
    · subst i
      simp only [next,Function.update_self,point,lower,Function.update_of_ne (ne_of_gt hνμ)]
      omega
    · simp only [next,Function.update_of_ne hi,point]
      exact (lower b ν i).isLt.le
  · apply Or.inl
    simp only [next,Function.update_of_ne (ne_of_lt hνμ),point,lower,Function.update_self]
    have hνw:=(b ν).isLt
    omega
  · intro i hi
    by_cases hiμ : i=μ
    · subst i
      apply Or.inr
      simpa only [next,Function.update_self,point,lower,Function.update_of_ne (ne_of_gt hνμ)] using hμ
    · apply Or.inl
      simp only [next,Function.update_of_ne hiμ,point,lower,Function.update_of_ne (ne_of_gt hi)]
      exact hh i hi hiμ

lemma rooted_nonwrap_bound {w : Fin 4 → ℕ} (δ : GroupSeminorm E) (U : Field E) (hU : Rooted w U)
    {M : ℝ} (hM : 0≤M)
    (hf : ∀b : Corner w,∀μ ν : Fin 4,μ≠ν → δ (face U (point b) μ ν)≤M)
    (b : Corner w) (μ : Fin 4) (hμ : (b μ).val+1<w μ) :
    δ (U (point b) μ)≤(weight b:ℝ)*M := by
  suffices ∀k,∀b : Corner w,weight b=k → ∀μ : Fin 4,(b μ).val+1<w μ →
      δ (U (point b) μ)≤(k:ℝ)*M from this _ b rfl μ hμ
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro b hk μ hμ
    by_cases hh : ∀ν,μ < ν → (b ν).val=0
    · rw [rooted_corner U hU b μ hμ hh,map_one_eq_zero]
      positivity
    · have hex : ∃ν,μ < ν ∧ 0<(b ν).val := by
        push Not at hh
        obtain ⟨ν,hμν,hν⟩:=hh
        exact ⟨ν,hμν,Nat.pos_of_ne_zero hν⟩
      obtain ⟨ν,hμν,hν,hhigh⟩:=exists_highest b μ hex
      let a:=lower b ν
      have hdec:=weight_lower b ν hν
      have hlt : weight a<k := by dsimp [a];omega
      have hrec:=ih _ hlt a rfl μ (by simpa only [a,lower,Function.update_of_ne (ne_of_lt hμν)] using hμ)
      obtain ⟨ht0,ht1⟩:=rooted_transverse U hU b μ ν hμν hν hhigh
      have he : U (point b) μ=(face U (point a) μ ν)⁻¹*U (point a) μ := by
        simp only [face,a,ht0,ht1,next_lower b ν hν,inv_one,mul_one]
        group
      rw [he]
      have hr : (weight a:ℝ)+1=k := by exact_mod_cast hdec.trans hk
      calc
        _ ≤δ ((face U (point a) μ ν)⁻¹)+δ (U (point a) μ) := map_mul_le_add δ _ _
        _ ≤(k:ℝ)*M := by rw [map_inv_eq_map];nlinarith [hf a μ ν (ne_of_lt hμν)]

lemma point_eq_axisEnd {w : Fin 4 → ℕ} (b : Corner w) (μ : Fin 4)
    (hμ : (b μ).val+1=w μ) (hh : ∀i,i≠μ → (b i).val=0) : point b=axisEnd w μ := by
  funext i
  by_cases hi : i=μ
  · subst i
    simp only [axisEnd,Function.update_self,point]
    omega
  · simp only [axisEnd,Function.update_of_ne hi,Pi.zero_apply,point,hh i hi]

/-- Rooted cell control for widths at most three, without a conjugation
invariance assumption on the seminorm. -/
theorem rooted_length_le_weight {w : Fin 4 → ℕ} (hw : ∀i,w i≤3)
    (δ : GroupSeminorm E) (U : Field E) (hU : Rooted w U)
    (hB : ∀μ,δ (U (axisEnd w μ) μ)=0) {M : ℝ} (hM : 0≤M)
    (hf : ∀b : Corner w,∀μ ν : Fin 4,μ≠ν → δ (face U (point b) μ ν)≤M)
    (b : Corner w) (μ : Fin 4) : δ (U (point b) μ)≤9*(weight b:ℝ)*M := by
  suffices ∀k,∀b : Corner w,weight b=k → ∀μ : Fin 4,
      δ (U (point b) μ)≤9*(k:ℝ)*M from this _ b rfl μ
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro b hk μ
    by_cases hμn : (b μ).val+1<w μ
    · have h:=rooted_nonwrap_bound δ U hU hM hf b μ hμn
      rw [hk] at h
      nlinarith [mul_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k) hM]
    · have hμ : (b μ).val+1=w μ := by have hb:=(b μ).isLt;omega
      by_cases hh : ∀ν,ν≠μ → (b ν).val=0
      · rw [point_eq_axisEnd b μ hμ hh,hB]
        positivity
      · have hex : ∃ν,ν≠μ ∧ 0<(b ν).val := by
          push Not at hh
          obtain ⟨ν,hνμ,hν⟩:=hh
          exact ⟨ν,hνμ,Nat.pos_of_ne_zero hν⟩
        obtain ⟨ν,hνμ,hν,hhigh⟩:=exists_highest_other b μ hex
        let a:=lower b ν
        have hdec:=weight_lower b ν hν
        have hlt : weight a<k := by dsimp [a];omega
        have hrec:=ih _ hlt a rfl μ
        have hr : (weight a:ℝ)+1=k := by exact_mod_cast hdec.trans hk
        rcases lt_or_gt_of_ne hνμ with hlt | hgt
        · have ht:=rooted_wrap_endpoint U hU b μ ν hlt hμ hν hhigh
          have he : U (point b) μ=(U (point a) ν)⁻¹*face U (point a) ν μ*U (point a) μ := by
            simp only [face,a,ht,next_lower b ν hν,inv_one,mul_one]
            group
          have hn:=rooted_nonwrap_bound δ U hU hM hf a ν (by
            dsimp [a,lower];simp only [Function.update_self];have hb:=(b ν).isLt;omega)
          have hw' : (weight a:ℝ)≤8 := by exact_mod_cast weight_le hw a
          rw [he]
          have hs0:=map_mul_le_add δ ((U (point a) ν)⁻¹*face U (point a) ν μ) (U (point a) μ)
          have hs1:=map_mul_le_add δ ((U (point a) ν)⁻¹) (face U (point a) ν μ)
          rw [map_inv_eq_map] at hs1
          nlinarith [hf a ν μ hνμ]
        · have hh' : ∀i,ν < i → (b i).val=0 := fun i hi => hhigh i hi (ne_of_gt (lt_trans hgt hi))
          obtain ⟨ht0,ht1⟩:=rooted_transverse U hU b μ ν hgt hν hh'
          have he : U (point b) μ=(face U (point a) μ ν)⁻¹*U (point a) μ := by
            simp only [face,a,ht0,ht1,next_lower b ν hν,inv_one,mul_one]
            group
          rw [he]
          have hs:=map_mul_le_add δ ((face U (point a) μ ν)⁻¹) (U (point a) μ)
          rw [map_inv_eq_map] at hs
          nlinarith [hf a μ ν hνμ.symm]

theorem rooted_length_le {w : Fin 4 → ℕ} (hw : ∀i,w i≤3)
    (δ : GroupSeminorm E) (U : Field E) (hU : Rooted w U)
    (hB : ∀μ,δ (U (axisEnd w μ) μ)=0) {M : ℝ} (hM : 0≤M)
    (hf : ∀b : Corner w,∀μ ν : Fin 4,μ≠ν → δ (face U (point b) μ ν)≤M)
    (b : Corner w) (μ : Fin 4) : δ (U (point b) μ)≤72*M := by
  have h:=rooted_length_le_weight hw δ U hU hB hM hf b μ
  have hw' : (weight b:ℝ)≤8 := by exact_mod_cast weight_le hw b
  nlinarith

/-- A uniform quadratic cell estimate for widths two or three. -/
theorem rooted_sq_le {w : Fin 4 → ℕ} (hw : ∀ i, w i ≤ 3)
    (δ : GroupSeminorm E) (U : Field E) (hU : Rooted w U)
    (hB : ∀ μ, δ (U (axisEnd w μ) μ) = 0) (b : Corner w) (μ : Fin 4) :
    δ (U (point b) μ)^2 ≤
      5184 * ∑ a : Corner w, ∑ ν : Fin 4, ∑ ρ : Fin 4, δ (face U (point a) ν ρ)^2 := by
  let S : ℝ := ∑ a : Corner w, ∑ ν : Fin 4, ∑ ρ : Fin 4, δ (face U (point a) ν ρ)^2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hf (a : Corner w) (ν ρ : Fin 4) (_ : ν ≠ ρ) : δ (face U (point a) ν ρ) ≤ Real.sqrt S := by
    apply Real.le_sqrt_of_sq_le
    calc
      _ ≤ ∑ i : Fin 4, δ (face U (point a) ν i)^2 :=
        single_le_sum (fun i _ => sq_nonneg (δ (face U (point a) ν i))) (mem_univ ρ)
      _ ≤ ∑ j : Fin 4, ∑ i : Fin 4, δ (face U (point a) j i)^2 :=
        single_le_sum (fun j _ => sum_nonneg (fun i _ => sq_nonneg (δ (face U (point a) j i)))) (mem_univ ν)
      _ ≤ S := by
        dsimp only [S]
        exact single_le_sum (fun a' _ => sum_nonneg (fun j _ =>
          sum_nonneg (fun i _ => sq_nonneg (δ (face U (point a') j i))))) (mem_univ a)
  have h := rooted_length_le hw δ U hU hB (Real.sqrt_nonneg S) hf b μ
  have hs := (sq_le_sq₀ (apply_nonneg δ _) (by positivity : 0 ≤ 72*Real.sqrt S)).mpr h
  change _ ≤ 5184*S
  calc
    _ ≤ (72*Real.sqrt S)^2 := hs
    _ = 5184*S := by rw [mul_pow,Real.sq_sqrt hS];norm_num

end Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.BoxCell


namespace Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Rectangle
variable {E : Type*} [Group E]

def path (u : ℕ → E) : ℕ → E
  | 0 => 1
  | n+1 => path u n * u n

def face (h v : ℕ → ℕ → E) (i j : ℕ) : E :=
  h i j * v (i+1) j * (h i (j+1))⁻¹ * (v i j)⁻¹

def column (h v : ℕ → ℕ → E) (i b : ℕ) : E :=
  h i 0 * path (v (i+1)) b * (h i b)⁻¹ * (path (v i) b)⁻¹

def boundary (h v : ℕ → ℕ → E) (a b : ℕ) : E :=
  path (fun i => h i 0) a * path (v a) b *
    (path (fun i => h i b) a)⁻¹ * (path (v 0) b)⁻¹

lemma column_succ (h v : ℕ → ℕ → E) (i b : ℕ) :
    column h v i (b+1) =
      (h i 0 * path (v (i+1)) b * (h i b)⁻¹) * face h v i b *
      (h i 0 * path (v (i+1)) b * (h i b)⁻¹)⁻¹ * column h v i b := by
  simp only [column,face,path]
  group

lemma boundary_succ (h v : ℕ → ℕ → E) (a b : ℕ) :
    boundary h v (a+1) b =
      path (fun i => h i 0) a * column h v a b *
        (path (fun i => h i 0) a)⁻¹ * boundary h v a b := by
  simp only [boundary,column,path]
  group

lemma column_length_le (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g*U*g⁻¹)=δ U) (h v : ℕ → ℕ → E) (i b : ℕ) :
    δ (column h v i b) ≤ ∑j ∈ range b,δ (face h v i j) := by
  induction b with
  | zero => simp [column,path]
  | succ b ih =>
    rw [column_succ,sum_range_succ]
    have hs:=map_mul_le_add δ
      ((h i 0 * path (v (i+1)) b * (h i b)⁻¹) * face h v i b *
        (h i 0 * path (v (i+1)) b * (h i b)⁻¹)⁻¹) (column h v i b)
    rw [hc] at hs
    linarith

/-- Every noncommutative rectangle is controlled by its ordered elementary faces. -/
theorem boundary_length_le (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g*U*g⁻¹)=δ U) (h v : ℕ → ℕ → E) (a b : ℕ) :
    δ (boundary h v a b) ≤ ∑i ∈ range a,∑j ∈ range b,δ (face h v i j) := by
  induction a with
  | zero => simp [boundary,path]
  | succ a ih =>
    rw [boundary_succ,sum_range_succ]
    have hs:=map_mul_le_add δ
      (path (fun i => h i 0) a * column h v a b * (path (fun i => h i 0) a)⁻¹)
      (boundary h v a b)
    rw [hc] at hs
    linarith [column_length_le δ hc h v a b]

theorem boundary_sq_le (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g*U*g⁻¹)=δ U) (h v : ℕ → ℕ → E) (a b : ℕ) :
    δ (boundary h v a b)^2 ≤ (a*b:ℕ)*∑i ∈ range a,∑j ∈ range b,δ (face h v i j)^2 := by
  have hl:=boundary_length_le δ hc h v a b
  have hs:=sq_sum_le_card_mul_sum_sq (s:=range a ×ˢ range b)
    (f:=fun ij : ℕ×ℕ => δ (face h v ij.1 ij.2))
  simp only [sum_product,card_product,card_range,Nat.cast_mul] at hs
  simpa only [Nat.cast_mul] using
    ((sq_le_sq₀ (apply_nonneg δ _) (by positivity)).mpr hl).trans hs

/-- Width-two or width-three rectangles cost at most nine physical plaquettes. -/
theorem boundary_sq_le_nine (δ : GroupSeminorm E)
    (hc : ∀ g U, δ (g*U*g⁻¹)=δ U) (h v : ℕ → ℕ → E)
    {a b : ℕ} (ha : a≤3) (hb : b≤3) :
    δ (boundary h v a b)^2 ≤ 9*∑i ∈ range a,∑j ∈ range b,δ (face h v i j)^2 := by
  apply (boundary_sq_le δ hc h v a b).trans
  have hab : (a*b:ℝ)≤9 := by exact_mod_cast (Nat.mul_le_mul ha hb)
  simp only [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right hab (by positivity)
end Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge.Rectangle


namespace Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge

/-- A directed forest with a natural height decreasing at each parent edge. -/
structure Forest (V I : Type*) where
  source : I → V
  target : I → V
  height : V → ℕ
  parent : V → V
  edge : V → I
  parent_height : ∀ x, 0 < height x → height x = height (parent x) + 1
  source_edge : ∀ x, 0 < height x → source (edge x) = parent x
  target_edge : ∀ x, 0 < height x → target (edge x) = x

namespace Forest
variable {V I E : Type*} [Group E] (D : Forest V I)

def IsTree (i : I) : Prop := ∃ x, 0 < D.height x ∧ D.edge x = i

def walk (D : Forest V I) (U : I → E) : ℕ → V → E
  | 0, _ => 1
  | k+1, x => walk D U k (D.parent x) * U (D.edge x)

def gauge (U : I → E) (x : V) : E := D.walk U (D.height x) x

lemma gauge_root (U : I → E) (x : V) (hx : D.height x = 0) : D.gauge U x = 1 := by
  simp only [gauge,hx,walk]

lemma gauge_step (U : I → E) (x : V) (hx : 0 < D.height x) :
    D.gauge U x = D.gauge U (D.parent x) * U (D.edge x) := by
  unfold gauge
  rw [D.parent_height x hx]
  rfl

lemma gauge_congr (U W : I → E) (h : ∀ i, D.IsTree i → U i = W i) :
    D.gauge U = D.gauge W := by
  funext x
  suffices ∀ k, ∀ x, D.height x = k → D.gauge U x = D.gauge W x from this _ x rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hx
    by_cases hzero : D.height x = 0
    · rw [D.gauge_root U x hzero,D.gauge_root W x hzero]
    · have hpos : 0 < D.height x := Nat.pos_of_ne_zero hzero
      have hp:=D.parent_height x hpos
      rw [D.gauge_step U x hpos,D.gauge_step W x hpos,
        ih (D.height (D.parent x)) (by omega) (D.parent x) rfl,
        h (D.edge x) ⟨x,hpos,rfl⟩]

lemma walk_one (k : ℕ) (x : V) : D.walk (1 : I → E) k x = 1 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [walk,ih,Pi.one_apply,mul_one]

lemma gauge_one : D.gauge (1 : I → E) = 1 := by
  funext x
  exact D.walk_one _ x

lemma gauge_eq_one (U : I → E) (h : ∀ i, D.IsTree i → U i = 1) : D.gauge U = 1 := by
  rw [D.gauge_congr U 1 h,D.gauge_one]

def gaugeFix (U : I → E) (i : I) : E :=
  D.gauge U (D.source i) * U i * (D.gauge U (D.target i))⁻¹

lemma gaugeFix_tree (U : I → E) (i : I) (hi : D.IsTree i) : D.gaugeFix U i = 1 := by
  obtain ⟨x,hx,rfl⟩:=hi
  simp only [gaugeFix,D.source_edge x hx,D.target_edge x hx,D.gauge_step U x hx,
    mul_inv_cancel]

lemma gaugeFix_idempotent (U : I → E) : D.gaugeFix (D.gaugeFix U) = D.gaugeFix U := by
  have hg:=D.gauge_eq_one (D.gaugeFix U) (D.gaugeFix_tree U)
  funext i
  simp only [gaugeFix,hg,Pi.one_apply,one_mul,inv_one,mul_one]

lemma treeEdge_injective : Function.Injective (fun x : {x : V // 0 < D.height x} => D.edge x.val) := by
  intro x y h
  apply Subtype.ext
  have ht:=congrArg D.target h
  simpa only [D.target_edge x.val x.property,D.target_edge y.val y.property] using ht

section Topology
variable [TopologicalSpace E] [IsTopologicalGroup E]

@[fun_prop] lemma continuous_walk (k : ℕ) (x : V) : Continuous (fun U : I → E => D.walk U k x) := by
  induction k generalizing x with
  | zero => exact continuous_const
  | succ k ih => exact (ih (D.parent x)).mul (continuous_apply (D.edge x))

@[fun_prop] lemma continuous_gauge : Continuous (D.gauge : (I → E) → V → E) := by
  exact continuous_pi (fun x => D.continuous_walk (D.height x) x)

@[fun_prop] lemma continuous_gaugeFix : Continuous (D.gaugeFix : (I → E) → I → E) := by
  apply continuous_pi
  intro i
  exact (((continuous_apply (D.source i)).comp D.continuous_gauge).mul (continuous_apply i)).mul
    (((continuous_apply (D.target i)).comp D.continuous_gauge).inv)
end Topology

section Haar
variable [Fintype I] [TopologicalSpace E] [IsTopologicalGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

abbrev Tree := {i : I // D.IsTree i}
abbrev Complement := {i : I // ¬D.IsTree i}

/-- The full set of link variables splits into tree and independent complement coordinates. -/
def join : ((D.Tree → E) × (D.Complement → E)) ≃ᵐ (I → E) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => E) D.IsTree).symm

@[simp] lemma join_tree (t : D.Tree → E) (v : D.Complement → E) (i : I) (hi : D.IsTree i) :
    D.join (t,v) i = t ⟨i,hi⟩ := by
  change (if h : D.IsTree i then t ⟨i,h⟩ else v ⟨i,h⟩) = _
  simp only [dite_eq_left hi]

@[simp] lemma join_complement (t : D.Tree → E) (v : D.Complement → E) (i : I) (hi : ¬D.IsTree i) :
    D.join (t,v) i = v ⟨i,hi⟩ := by
  change (if h : D.IsTree i then t ⟨i,h⟩ else v ⟨i,h⟩) = _
  simp only [dite_eq_right hi]

@[fun_prop] lemma continuous_join : Continuous (D.join : ((D.Tree → E) × (D.Complement → E)) → I → E) := by
  apply continuous_pi
  intro i
  change Continuous (fun p : (D.Tree → E) × (D.Complement → E) =>
    if h : D.IsTree i then p.1 ⟨i,h⟩ else p.2 ⟨i,h⟩)
  split_ifs <;> fun_prop

def sectionField (v : D.Complement → E) : I → E := D.join (1,v)

@[fun_prop] lemma continuous_sectionField : Continuous (D.sectionField : (D.Complement → E) → I → E) :=
  D.continuous_join.comp (continuous_const.prodMk continuous_id)

lemma gauge_join (t : D.Tree → E) (v : D.Complement → E) :
    D.gauge (D.join (t,v)) = D.gauge (D.join (t,1)) := by
  apply D.gauge_congr
  intro i hi
  rw [D.join_tree t v i hi,D.join_tree t 1 i hi]

def complementShift (t : D.Tree → E) (v : D.Complement → E) : D.Complement → E :=
  fun i => D.gauge (D.join (t,1)) (D.source i.val) * v i *
    (D.gauge (D.join (t,1)) (D.target i.val))⁻¹

@[fun_prop] lemma continuous_complementShift :
    Continuous (Function.uncurry (D.complementShift : (D.Tree → E) → (D.Complement → E) → D.Complement → E)) := by
  have hG (x : V) : Continuous (fun t : D.Tree → E => D.gauge (D.join (t,1)) x) :=
    ((continuous_apply x).comp D.continuous_gauge).comp
      (D.continuous_join.comp (continuous_id.prodMk continuous_const))
  apply continuous_pi
  intro i
  exact (((hG (D.source i.val)).comp continuous_fst).mul
    ((continuous_apply i).comp continuous_snd)).mul
    (((hG (D.target i.val)).comp continuous_fst).inv)

lemma gaugeFix_join (t : D.Tree → E) (v : D.Complement → E) :
    D.gaugeFix (D.join (t,v)) = D.sectionField (D.complementShift t v) := by
  funext i
  by_cases hi : D.IsTree i
  · rw [D.gaugeFix_tree _ i hi]
    simp only [sectionField,D.join_tree 1 _ i hi,Pi.one_apply]
  · change D.gauge (D.join (t,v)) (D.source i) * D.join (t,v) i *
      (D.gauge (D.join (t,v)) (D.target i))⁻¹ = D.join (1,D.complementShift t v) i
    rw [D.gauge_join,D.join_complement t v i hi,D.join_complement 1 _ i hi]
    rfl

variable (ν : Measure E) [IsProbabilityMeasure ν]
  [Measure.IsMulLeftInvariant ν] [Measure.IsMulRightInvariant ν]

lemma measurePreserving_join : MeasurePreserving (D.join : ((D.Tree → E) × (D.Complement → E)) → I → E)
    ((Measure.pi fun _ : D.Tree => ν).prod (Measure.pi fun _ : D.Complement => ν))
    (Measure.pi fun _ : I => ν) :=
  (measurePreserving_piEquivPiSubtypeProd (fun _ : I => ν) D.IsTree).symm

lemma measurePreserving_complementShift (t : D.Tree → E) :
    MeasurePreserving (D.complementShift t) (Measure.pi fun _ : D.Complement => ν)
      (Measure.pi fun _ : D.Complement => ν) :=
  measurePreserving_pi (fun _ => ν) (fun _ => ν)
    (fun i => (measurePreserving_mul_right ν _).comp (measurePreserving_mul_left ν _))

lemma measurePreserving_shift :
    MeasurePreserving (fun p : (D.Tree → E) × (D.Complement → E) => (p.1,D.complementShift p.1 p.2))
      ((Measure.pi fun _ : D.Tree => ν).prod (Measure.pi fun _ : D.Complement => ν))
      ((Measure.pi fun _ : D.Tree => ν).prod (Measure.pi fun _ : D.Complement => ν)) :=
  (MeasurePreserving.id (Measure.pi fun _ : D.Tree => ν)).skew_product
    D.continuous_complementShift.measurable
    (ae_of_all _ fun t => (D.measurePreserving_complementShift ν t).map_eq)

/-- Exact Haar reduction for any finite rooted forest. Tree dependence is retained
until the complement is translated by a measure-preserving skew product. -/
theorem integral_gaugeFix (F : C(I → E,ℝ)) :
    (∫U,F (D.gaugeFix U) ∂Measure.pi (fun _ : I => ν)) =
      ∫v,F (D.sectionField v) ∂Measure.pi (fun _ : D.Complement => ν) := by
  rw [←(D.measurePreserving_join ν).integral_comp' (fun U => F (D.gaugeFix U))]
  simp_rw [D.gaugeFix_join]
  let H : C((D.Tree → E) × (D.Complement → E),ℝ) :=
    ⟨fun p => F (D.sectionField p.2),F.continuous.comp (D.continuous_sectionField.comp continuous_snd)⟩
  have hm:=D.measurePreserving_shift ν
  have hi:=integral_map_of_stronglyMeasurable
    (μ:=((Measure.pi fun _ : D.Tree => ν).prod (Measure.pi fun _ : D.Complement => ν)))
    hm.measurable H.continuous.stronglyMeasurable
  rw [hm.map_eq] at hi
  change (∫p,H (p.1,D.complementShift p.1 p.2)
    ∂(Measure.pi (fun _ : D.Tree => ν)).prod (Measure.pi fun _ : D.Complement => ν)) = _
  rw [←hi]
  change (∫p : (D.Tree → E) × (D.Complement → E),(fun v => F (D.sectionField v)) p.2
    ∂(Measure.pi (fun _ : D.Tree => ν)).prod (Measure.pi fun _ : D.Complement => ν)) = _
  simpa using integral_fun_snd (μ:=Measure.pi (fun _ : D.Tree => ν))
    (ν:=Measure.pi (fun _ : D.Complement => ν)) (fun v => F (D.sectionField v))

/-- Gauge-invariant integrands may include the entire original positive density. -/
theorem integral_invariant (F : C(I → E,ℝ)) (hF : ∀ U, F (D.gaugeFix U) = F U) :
    (∫U,F U ∂Measure.pi (fun _ : I => ν)) =
      ∫v,F (D.sectionField v) ∂Measure.pi (fun _ : D.Complement => ν) := by
  simpa only [hF] using D.integral_gaugeFix ν F
end Haar

end Forest
end Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge

end
