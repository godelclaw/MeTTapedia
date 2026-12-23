import Mettapedia.QuantumTheory.YangMills.WilsonPlaquetteFourier

/-!
# Gauge completion of the Wilson Fourier Hessian

In the diagonal and mixed blocks of one face, the differential squared
is weighted by the scalar part of the background holonomy. The contact
terms retain the four left insertions in their cyclic order. Each mixed
block uses the orientation starting with its row direction.
-/

set_option autoImplicit false
noncomputable section
open Matrix Finset Mettapedia.Analysis.EntireResponse
open Mettapedia.ProbabilityTheory.Spherical
open Mettapedia.Analysis.LatticeQuadrature

namespace Mettapedia.QuantumTheory.YangMills.WilsonPeriodDrift.Fourier

def shifted (x : Field) (i : Axis) (M : Block R) :=
  transport x i * M * (transport x i)ᵀ

def leftLeg (x : Field) (i k : Axis) :=
  (shifted x i (backward x k))ᵀ

def rightLeg (x : Field) (i k : Axis) :=
  shifted x i (forward x k)

def thirdPlus (x : Field) (i k : Axis) :=
  phase k • shifted x i (transport x k)

def thirdMinus (x : Field) (i k : Axis) :=
  reversePhase k • shifted x i (transport x k)

/-- The two insertions of a fixed direction, at the first and third links. -/
def diagonalFace (x : Field) (i k : Axis) :=
  faceScalar x i k • (leftLeg x i k * rightLeg x i k) -
  contact x i k * thirdPlus x i k + (thirdMinus x i k)ᵀ * contact x i k

/-- All four mixed pairs, with the reversed order of the middle pair. -/
def mixedFace (x : Field) (i k : Axis) :=
  let U := phase i • transport x i
  let V := face x i k
  let J := contact x i k
  (-(faceScalar x i k • (leftLeg x i k * (forward x i - velocityFace x i k)))) +
    J * (U - V) + (thirdMinus x i k)ᵀ * J * (V + U)

/-- The gauge completion adds the outer product of the orbit columns
to every block. -/
def hessianBlock (x : Field) (i k : Axis) :=
  forward x i * (backward x k)ᵀ +
    if i = k then ∑ j ∈ univ.erase i, diagonalFace x i j else mixedFace x i k

abbrev Tangent := Axis × Color

def hessian (x : Field) : Matrix Tangent Tangent R :=
  of fun r c => hessianBlock x r.1 c.1 r.2 c.2

def gaugeColumn (x : Field) : Matrix Tangent Color R :=
  of fun r v => forward x r.1 r.2 v

def gaugeRow (x : Field) : Matrix Color Tangent R :=
  of fun u c => (backward x c.1)ᵀ u c.2

def laplace (x : Field) := ∑ i, (backward x i)ᵀ * forward x i

def bordered (x : Field) :=
  fromBlocks (hessian x) (gaugeColumn x) (-gaugeRow x) (0 : Block R)

theorem laplace_gram (x : Field) : laplace x = gaugeRow x * gaugeColumn x := by
  ext i j
  simp [laplace, gaugeRow, gaugeColumn, Matrix.sum_apply, Matrix.mul_apply,
    Fintype.sum_prod_type]

variable (x : Field) (i k : Axis)

lemma leftLeg_map (w : Domain) :
    (atPoint w).mapMatrix (leftLeg x i k) =
    (atPoint w).mapMatrix (transport x i) * (atPoint w).mapMatrix (backward x k)ᵀ *
      ((atPoint w).mapMatrix (transport x i))ᵀ := by
  simp only [leftLeg, shifted, transpose_mul, transpose_transpose, map_mul, map_flip,
    Matrix.mul_assoc]

lemma rightLeg_map (w : Domain) :
    (atPoint w).mapMatrix (rightLeg x i k) =
    (atPoint w).mapMatrix (transport x i) * (atPoint w).mapMatrix (forward x k) *
      ((atPoint w).mapMatrix (transport x i))ᵀ := by
  simp only [rightLeg, shifted, map_mul, map_flip]

lemma diagonal_flat (w : Parameters) :
    (atPoint (w,0)).mapMatrix (diagonalFace x i k) =
      (atPoint (w,0) (stepMinus k) * atPoint (w,0) (stepPlus k)) • (1 : Block ℂ) := by
  simp only [diagonalFace, map_add, map_sub, map_mul, map_scale, leftLeg_map, rightLeg_map,
    faceScalar_flat, contact_flat, backward_flat, forward_flat, transport_flat,
    zero_mul, mul_zero, sub_zero, add_zero, one_mul, transpose_one, mul_one,
    Matrix.mul_smul, smul_smul]
  rw [mul_comm]

lemma mixed_flat (w : Parameters) :
    (atPoint (w,0)).mapMatrix (mixedFace x i k) =
      -((atPoint (w,0) (stepMinus k) * atPoint (w,0) (stepPlus i)) • (1 : Block ℂ)) := by
  simp only [mixedFace, map_add, map_neg, map_sub, map_mul, map_scale, leftLeg_map,
    faceScalar_flat, contact_flat, backward_flat, forward_flat, velocityFace_flat, transport_flat,
    zero_mul, mul_zero, sub_zero, add_zero, one_mul, transpose_one, mul_one,
    Matrix.mul_smul, smul_smul]
  rw [mul_comm]

def flatValue (w : Parameters) :=
  ∑ j, atPoint (w,0) (stepMinus j) * atPoint (w,0) (stepPlus j)

lemma laplace_flat (w : Parameters) :
    (atPoint (w,0)).mapMatrix (laplace x) = flatValue w • (1 : Block ℂ) := by
  simp only [laplace, map_sum, map_mul, backward_flat, forward_flat,
    Matrix.mul_smul, mul_one, smul_smul, flatValue, Finset.sum_smul]
  exact sum_congr rfl fun _ _ => by rw [mul_comm]

lemma hessianBlock_flat (w : Parameters) :
    (atPoint (w,0)).mapMatrix (hessianBlock x i k) =
      if i = k then flatValue w • (1 : Block ℂ) else 0 := by
  by_cases h : i = k
  · subst k
    simp only [hessianBlock, ↓reduceIte, map_add, map_mul, map_sum, diagonal_flat,
      forward_flat, backward_flat, Matrix.mul_smul, mul_one, smul_smul, flatValue, Finset.sum_smul]
    exact add_sum_erase _ (fun j => (atPoint (w,0) (stepMinus j) *
      atPoint (w,0) (stepPlus j)) • (1 : Block ℂ)) (mem_univ i)
  · simp only [hessianBlock, h, ↓reduceIte, map_add, map_mul, mixed_flat, forward_flat,
      backward_flat, Matrix.mul_smul, mul_one, smul_smul, add_neg_cancel]

theorem hessian_flat (w : Parameters) :
    (atPoint (w,0)).mapMatrix (hessian x) =
      flatValue w • (1 : Matrix Tangent Tangent ℂ) := by
  ext ⟨i,u⟩ ⟨k,v⟩
  change (atPoint (w,0)).mapMatrix (hessianBlock x i k) u v = _
  rw [hessianBlock_flat]
  by_cases hi : i = k <;> simp [hi, Matrix.one_apply]

def colors (x : Field) : Background Color := fun j => adj (x j)

def leading (x : Field) (p : Ray) (t : ℝ) := wave (colors x) p t

variable (p : Ray) (t : ℝ)

lemma backward_transpose :
    ((atPoint (origin p t)).mapMatrix (backward x i))ᵀ =
      Complex.ofRealHom.mapMatrix (leading x p t i) :=
  backward_origin x i

lemma forward_leading :
    (atPoint (origin p t)).mapMatrix (forward x i) =
      Complex.ofRealHom.mapMatrix (leading x p t i) :=
  forward_origin x i

lemma diagonal_origin :
    (atPoint (origin p t)).mapMatrix (diagonalFace x i k) =
      Complex.ofRealHom.mapMatrix (leading x p t k * leading x p t k) := by
  simp only [diagonalFace, map_add, map_sub, map_mul, map_scale, leftLeg_map, rightLeg_map,
    faceScalar, map_pow, eval_origin, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_mul,
    _root_.map_one, sub_zero, one_smul, thirdPlus, thirdMinus, map_flip, shifted, phase,
    reversePhase, atPoint_exponential, map_neg, neg_zero, Complex.exp_zero, transport_origin,
    backward_transpose, forward_leading, transpose_one, mul_one, one_mul, sub_add_cancel]

lemma mixed_origin :
    (atPoint (origin p t)).mapMatrix (mixedFace x i k) =
      Complex.ofRealHom.mapMatrix (-(leading x p t k * leading x p t i) +
        t^2 • bracket (colors x i) (colors x k)) := by
  simp only [mixedFace, map_add, map_sub, map_neg, map_mul, map_scale, leftLeg_map,
    faceScalar, map_pow, eval_origin, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_mul,
    _root_.map_one, sub_zero, one_smul, thirdMinus, map_flip, shifted, phase, contact_origin,
    reversePhase, atPoint_exponential, neg_zero, Complex.exp_zero, transport_origin,
    backward_transpose, forward_leading, transpose_one, mul_one, one_mul, velocityFace, face,
    zero_smul, add_zero, sub_self, colors, Complex.ofRealHom_eq_coe,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div, Matrix.mul_add]
  module

lemma laplace_origin :
    (atPoint (origin p t)).mapMatrix (laplace x) =
      Complex.ofRealHom.mapMatrix (mass (leading x p t)) := by
  simp only [laplace, map_sum, map_mul, backward_origin, forward_origin, mass]
  rfl

lemma hessianBlock_origin :
    (atPoint (origin p t)).mapMatrix (hessianBlock x i k) =
      Complex.ofRealHom.mapMatrix
        ((if i = k then mass (leading x p t) else 0) +
          (2:ℝ) • bracket (leading x p t i) (leading x p t k)) := by
  have hb : (atPoint (origin p t)).mapMatrix (backward x k)ᵀ =
      Complex.ofRealHom.mapMatrix (leading x p t k) := backward_origin x k
  rw [hessianBlock, map_add, map_mul, hb, forward_leading, ← map_mul]
  split
  · next he =>
    subst k
    simp only [map_sum, diagonal_origin, bracket, sub_self, smul_zero, add_zero, mass]
    rw [← map_sum, ← map_add, ← map_sum]
    exact congrArg Complex.ofRealHom.mapMatrix (add_sum_erase _
      (fun j => leading x p t j * leading x p t j) (mem_univ i))
  · rw [mixed_origin, ← map_add, zero_add]
    apply congrArg Complex.ofRealHom.mapMatrix
    rw [← show bracket (leading x p t i) (leading x p t k) =
        t^2 • bracket (colors x i) (colors x k) from wave_bracket _ _ _ _ _]
    rw [two_smul, bracket]
    abel

theorem hessian_origin :
    (atPoint (origin p t)).mapMatrix (hessian x) =
    Complex.ofRealHom.mapMatrix (repeatBlock (mass (leading x p t)) +
      (2:ℝ) • magnetic (leading x p t)) := by
  ext ⟨i,u⟩ ⟨k,v⟩
  change (atPoint (origin p t)).mapMatrix (hessianBlock x i k) u v = _
  rw [hessianBlock_origin]
  by_cases he : i = k <;> simp [repeatBlock, combine, magnetic, he]

lemma gaugeColumn_origin :
    (gaugeColumn x).map (atPoint (origin p t)) =
      (column (leading x p t)).map Complex.ofRealHom := by
  ext ⟨i,u⟩ v
  exact congrArg (fun M => M u v) (forward_leading x i p t)

lemma gaugeRow_origin :
    (gaugeRow x).map (atPoint (origin p t)) =
      (row (leading x p t)).map Complex.ofRealHom := by
  ext u ⟨i,v⟩
  exact congrArg (fun M => M u v) (backward_transpose x i p t)

open Mettapedia.Analysis.LogDetVariation

theorem bordered_origin :
    (atPoint (origin p t)).mapMatrix (bordered x) =
      Complex.ofRealHom.mapMatrix
        (border (repeatBlock ((2:ℝ) • velocity (colors x) p))
          (repeatBlock (mass (colors x)) + (2:ℝ) • magnetic (colors x))
          (row (rays p)) (row (colors x)) (fun s => column (wave (colors x) p s)) t) := by
  have hh := hessian_origin x p t
  unfold leading at hh
  rw [wave_operator] at hh
  ext (a|a) (c|c)
  · exact congrArg (fun M => M a c) hh
  · exact congrArg (fun M => M a c) (gaugeColumn_origin x p t)
  · have he := congrArg (fun M => M a c) (gaugeRow_origin x p t)
    change atPoint (origin p t) (-gaugeRow x a c) =
      Complex.ofRealHom (-(row (leading x p t) a c))
    rw [map_neg, map_neg]
    exact congrArg Neg.neg he
  · exact (map_zero (atPoint (origin p t))).trans (map_zero Complex.ofRealHom).symm

end Mettapedia.QuantumTheory.YangMills.WilsonPeriodDrift.Fourier
