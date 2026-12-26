import Mettapedia.QuantumTheory.YangMills.CenteredStarIncidence

/-!
# Orienting the four orthogonal arms of a comparison field

Use one common left quaternion and four signs. Maximizing over the
quaternion turns the objective into a norm. The signs can be chosen
to keep at least the sum of the squares, even at prescribed vanishing
differences of outward values.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical Quaternion RealInnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths.Lift

open CenteredConnectors CenteredWords
open WilsonPathDispersion (Letter)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates

section Signs

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem signed_sum (s : Finset I) (v : I → E) :
    ∃ e : I → Bool, ∑ i ∈ s, ‖v i‖^2 ≤ ‖∑ i ∈ s, if e i then -v i else v i‖^2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => false,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨e,he⟩ := ih
    let x := ∑ i ∈ s, if e i then -v i else v i
    have H (b : Bool) : (∑ i ∈ insert a s,
        if Function.update e a b i then -v i else v i) =
        (if b then -v a else v a) + x := by
      rw [sum_insert ha,Function.update_self]
      exact congrArg (_ + ·) (sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (show i ≠ a by rintro rfl; contradiction)])
    change _ ≤ ‖x‖^2 at he
    rw [sum_insert ha]
    by_cases h : 0 ≤ ⟪v a,x⟫
    · refine ⟨Function.update e a false,?_⟩
      rw [H]
      simp only [Bool.false_eq_true,ite_false,norm_add_sq_real]
      linarith
    · refine ⟨Function.update e a true,?_⟩
      rw [H]
      simp only [ite_true,norm_add_sq_real,inner_neg_left,norm_neg]
      linarith

end Signs

theorem unit_columns : Orthonormal ℝ (fun i : Axis => quaternionBasis i) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [Quaternion.inner_def,Quaternion.re_mul,Quaternion.re_star,Quaternion.imI_star,
    Quaternion.imJ_star,Quaternion.imK_star]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff]

theorem shift_right (u v w : ℍ) (hw : ‖w‖ = 1) :
    ⟪u*w,v*w⟫ = ⟪u,v⟫ := by
  have he := norm_sub_sq_real (u*w) (v*w)
  rw [← sub_mul,norm_mul,norm_mul,norm_mul,hw,mul_one,norm_sub_sq_real] at he
  linarith

theorem shift_left (u v w : ℍ) (hu : ‖u‖ = 1) :
    ⟪u*v,u*w⟫ = ⟪v,w⟫ := by
  have he := norm_sub_sq_real (u*v) (u*w)
  rw [← mul_sub,norm_mul,norm_mul,norm_mul,hu,one_mul,norm_sub_sq_real] at he
  linarith

theorem supported_direction (v : ℍ) : ∃ h : ℍ, ‖h‖ = 1 ∧ ⟪h,v⟫ = ‖v‖ := by
  by_cases hv : v = 0
  · exact ⟨1,norm_one,by simp [hv]⟩
  have hn := norm_pos_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hn.ne']
  · rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp


theorem match_basis (w : Axis → ℍ) :
    ∃ x : Axis → ℍ, Orthonormal ℝ x ∧
      (∑ i, ‖w i‖)/2 ≤ ∑ i, ⟪x i,w i⟫ := by
  let v (i : Axis) := w i * (quaternionBasis i)⁻¹
  obtain ⟨e,he⟩ := signed_sum univ v
  let u (i : Axis) := if e i then -quaternionBasis i else quaternionBasis i
  let S := ∑ i, if e i then -v i else v i
  obtain ⟨g,hg,h⟩ := supported_direction S
  refine ⟨fun i => g * u i,?_,?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    rw [shift_left _ _ _ hg]
    have hi : ⟪quaternionBasis i,quaternionBasis j⟫ = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp unit_columns i j
    by_cases hij : i = j
    · subst j
      unfold u
      split <;> simp only [inner_neg_left,inner_neg_right,neg_neg,hi]
    · unfold u
      split_ifs <;> simp only [inner_neg_left,inner_neg_right,hi,ite_eq_right hij,neg_zero]
  have hi (i : Axis) : ‖quaternionBasis i‖ = 1 := unit_columns.1 i
  have hh (i : Axis) : ⟪g * u i, w i⟫ = ⟪g, if e i then -v i else v i⟫ := by
    have hu : quaternionBasis i ≠ 0 := norm_ne_zero_iff.mp (by rw [hi]; norm_num)
    have hf := shift_right g (v i) _ (hi i)
    unfold v at *
    rw [inv_mul_cancel_right₀ hu] at hf
    unfold u
    split <;> simp only [mul_neg,inner_neg_left,inner_neg_right,hf]
  simp_rw [hh]
  rw [← inner_sum,h]
  have hv (i : Axis) : ‖v i‖ = ‖w i‖ := by
    unfold v
    rw [norm_mul,norm_inv,hi,inv_one,mul_one]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : Axis => (1:ℝ)) (fun i => ‖w i‖)
  norm_num [Axis] at hc
  change _ ≤ ‖S‖^2 at he
  simp_rw [hv] at he
  nlinarith [norm_nonneg S]


def groupPoint (x : ℍ) (h : ‖x‖ = 1) : SU2 := ⟨matrix x, matrix_mem x h⟩

@[simp] theorem to_quaternion (x : ℍ) (h : ‖x‖ = 1) : quaternion (groupPoint x h) = x := by
  apply matrix_injective
  rw [matrix_quaternion]
  rfl

def Orthogonal (a : Pattern) : Prop := Orthonormal ℝ (fun i => quaternion (a i))

theorem Orthogonal.signed {a : Pattern} (ha : Orthogonal a) (l m : Letter)
    (hlm : l.1 ≠ m.1) :
    ⟪quaternion (pair a l),quaternion (pair a m)⟫ = 0 := by
  have he : ⟪quaternion (a l.1),quaternion (a m.1)⟫ = 0 := ha.2 hlm
  unfold pair
  split_ifs <;> simp only [quaternion_mul,SU2WilsonAveragedCenter.quaternion_minusOne,
    neg_mul,one_mul,inner_neg_left,inner_neg_right,he,neg_zero]

def offset (v : Letter → SU2) (i : Axis) := quaternion (v (i,false)) - quaternion (v (i,true))

def spread (v : Letter → SU2) := ∑ i, ‖offset v i‖

theorem spread_bounds (v : Letter → SU2) : 0 ≤ spread v ∧ spread v ≤ 8 := by
  refine ⟨sum_nonneg fun _ _ => norm_nonneg _,?_⟩
  have hi (i : Axis) : ‖offset v i‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_quaternion,norm_quaternion]; norm_num)
  exact (sum_le_sum (s := univ) (fun i _ => hi i)).trans_eq (by simp [Axis]; norm_num)

def score (v : Letter → SU2) (a : Pattern) :=
  ∑ l, ⟪quaternion (v l),quaternion (pair a l)⟫

theorem score_eq (v : Letter → SU2) (a : Pattern) :
    score v a = ∑ i, ⟪quaternion (a i),offset v i⟫ := by
  rw [score,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool,pair,offset,ite_true,Bool.false_eq_true,ite_false,
    quaternion_mul,SU2WilsonAveragedCenter.quaternion_minusOne,neg_mul,one_mul,
    inner_neg_right,inner_sub_right]
  rw [real_inner_comm (quaternion (v (i,true))),real_inner_comm (quaternion (v (i,false)))]
  ring

theorem score_le (v : Letter → SU2) (a : Pattern) : score v a ≤ spread v := by
  rw [score_eq]
  refine sum_le_sum fun i _ => (real_inner_le_norm _ _).trans ?_
  rw [norm_quaternion,one_mul]

/-- The basis is chosen after all eight outward values are prescribed. -/
theorem orientation (v : Letter → SU2) :
    ∃ a : Pattern, Orthogonal a ∧ spread v / 2 ≤ score v a := by
  obtain ⟨x,hx,he⟩ := match_basis (offset v)
  refine ⟨fun i => groupPoint (x i) (hx.1 i),?_,?_⟩
  · simpa only [Orthogonal,to_quaternion] using hx
  · simpa only [spread,score_eq,to_quaternion] using he

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths.Lift
