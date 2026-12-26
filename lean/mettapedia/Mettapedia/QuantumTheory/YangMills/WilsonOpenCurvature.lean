import Mettapedia.QuantumTheory.YangMills.CenteredTileExchange

/-!
# Covariant variation of open plaquettes

Keep the two endpoints of a square as separate frames. The difference
of the ordered two-edge products satisfies an exact Jacobi identity.
The commutator of a forward and a backward difference introduces one
curvature, giving a cubic price for control of the transverse directions.

All sums are counting sums. The shifts need only lie in a finite abelian
group. The estimates allow arbitrary SU(2) fields and do not use a
smallness hypothesis on the total action.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Quaternion RealInnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonOpenCurvature

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion quaternion_mul quaternion_one norm_quaternion)
open CenteredTileBound.Exchange (square)

variable {X : Type} [AddCommGroup X]

/-- Bracket of two arrays of parallel paths of displacements a and b. -/
def bracket (a b : X) (A B : X → ℍ) (x : X) :=
  A x * B (x+a) - B x * A (x+b)

theorem exchange (a b : X) (A B : X → ℍ) :
    bracket a b A B = -bracket b a B A := by
  funext x
  simp only [bracket, Pi.neg_apply,neg_sub]

theorem jacobi (a b c : X) (A B C : X → ℍ) :
    bracket a (b+c) A (bracket b c B C) -
      bracket b (a+c) B (bracket a c A C) =
      bracket (a+b) c (bracket a b A B) C := by
  funext x
  simp only [bracket, Pi.sub_apply,add_comm,add_left_comm]
  noncomm_ring

def link (U : X → SU2) (x : X) := quaternion (U x)
def back (a : X) (U : X → SU2) (x : X) := (U (x-a))⁻¹
def deriv (a b : X) (U : X → SU2) := bracket a b (link U)

private lemma cancel (u : SU2) :
    quaternion u * quaternion u⁻¹ = 1 ∧ quaternion u⁻¹ * quaternion u = 1 := by
  simp only [← quaternion_mul,mul_inv_cancel,inv_mul_cancel,quaternion_one,and_self]

theorem diamagnetic (a b : X) (U : X → SU2) (A : X → ℍ) (x : X) :
    |‖A (x+a)‖ - ‖A x‖| ≤ ‖deriv a b U A x‖ := by
  simpa only [deriv,bracket,link,norm_mul,norm_quaternion,one_mul,mul_one] using
    abs_norm_sub_norm_le (quaternion (U x) * A (x+a)) (A x * quaternion (U (x+b)))

theorem reverse_face (a b : X) (U V : X → SU2) (x : X) :
    bracket (-a) b (link (back a U)) (link V) x =
      -(link (back a U) x * bracket a b (link U) (link V) (x-a) *
        link (back a U) (x+b)) := by
  simp only [bracket,link,back,← sub_eq_add_neg,sub_add_cancel,sub_add_eq_add_sub]
  rw [mul_sub,sub_mul,← mul_assoc, (cancel _).2,one_mul,
    mul_assoc (quaternion (U (x-a))⁻¹),mul_assoc, (cancel _).1,mul_one,neg_sub]

theorem reverse_norm (a b : X) (U V : X → SU2) (x : X) :
    ‖bracket (-a) b (link (back a U)) (link V) x‖ =
      ‖bracket a b (link U) (link V) (x-a)‖ := by
  simp only [reverse_face,norm_neg,norm_mul,link,norm_quaternion,one_mul,mul_one]

private theorem inverse_flat (a : X) (U : X → SU2) :
    bracket (-a) a (link (back a U)) (link U) = 0 := by
  funext x
  simp only [bracket,link,back,add_sub_cancel_right,← sub_eq_add_neg,
    (cancel _).1,(cancel _).2,sub_self,Pi.zero_apply]

theorem normal (a b : X) (U : X → SU2) (A : X → ℍ) :
    deriv (-a) (a+b) (back a U) (deriv a b U A) =
      deriv a (-a+b) U (deriv (-a) b (back a U) A) := by
  apply sub_eq_zero.mp
  rw [deriv,deriv,deriv,deriv,jacobi,inverse_flat]
  funext x
  simp [bracket]

private theorem adj_left (u : SU2) (a b : ℍ) :
    ⟪quaternion u * a,b⟫ = ⟪a,quaternion u⁻¹ * b⟫ := by
  have he := norm_sub_sq_real (quaternion u * a) (quaternion u * (quaternion u⁻¹ * b))
  rw [← mul_sub,norm_mul,norm_quaternion,one_mul,norm_sub_sq_real,← mul_assoc,
    (cancel u).1,one_mul,norm_mul,norm_quaternion,one_mul] at he
  simp only [norm_mul,norm_quaternion,one_mul] at he
  linarith

private theorem adj_right (u : SU2) (a b : ℍ) :
    ⟪a * quaternion u,b⟫ = ⟪a,b * quaternion u⁻¹⟫ := by
  have he := norm_sub_sq_real (a * quaternion u) (b * quaternion u⁻¹ * quaternion u)
  rw [← sub_mul,norm_mul,norm_quaternion,mul_one,norm_sub_sq_real,mul_assoc,
    (cancel u).2,mul_one,norm_mul,norm_quaternion,mul_one] at he
  simp only [norm_mul,norm_quaternion,mul_one] at he
  linarith

variable [Fintype X]

def dot (A B : X → ℍ) := ∑ x, ⟪A x,B x⟫
def energy (A : X → ℍ) := ∑ x, ‖A x‖^2
def cubic (A : X → ℍ) := ∑ x, ‖A x‖^3

omit [AddCommGroup X] in
theorem dot_self (A : X → ℍ) : dot A A = energy A := by
  simp only [dot,energy,real_inner_self_eq_norm_sq]

omit [AddCommGroup X] in
theorem dot_comm (A B : X → ℍ) : dot A B = dot B A :=
  sum_congr rfl fun _ _ => real_inner_comm _ _

theorem adjoint (a b : X) (U : X → SU2) (A B : X → ℍ) :
    dot (deriv a b U A) B = dot A (deriv (-a) (a+b) (back a U) B) := by
  have hh (f : X → ℝ) : ∑ x, f (x+a) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight a) f
  simp only [dot,deriv,bracket,link,back,inner_sub_left,inner_sub_right,adj_left,
    adj_right,sum_sub_distrib,← sub_eq_add_neg,add_sub_cancel_left,add_sub_assoc]
  congr 1
  simpa [add_sub_cancel_right] using
    hh (fun x => ⟪A x,quaternion (U (x-a))⁻¹ * B (x-a)⟫)

theorem energy_back (a b : X) (U : X → SU2) (A : X → ℍ) :
    energy (deriv (-a) b (back a U) A) = energy (deriv a b U A) := by
  rw [← dot_self,← dot_self,adjoint a,normal,dot_comm A,
      adjoint a,add_neg_cancel_left]


omit [AddCommGroup X] in
theorem dot_sub (A B C : X → ℍ) : dot (A-B) C = dot A C - dot B C := by
  simp only [dot,Pi.sub_apply,inner_sub_left,sum_sub_distrib]

omit [AddCommGroup X] in
theorem dot_add (A B C : X → ℍ) : dot (A+B) C = dot A C + dot B C := by
  simp only [dot,Pi.add_apply,inner_add_left,sum_add_distrib]

omit [AddCommGroup X] in
theorem dot_bound (A B : X → ℍ) : 2*|dot A B| ≤ energy A + energy B := by
  unfold dot energy
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun x _ => by
    nlinarith only [abs_real_inner_le_norm (A x) (B x),sq_nonneg (‖A x‖-‖B x‖)]

private theorem am3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3*(a*b*c) ≤ a^3+b^3+c^3 := by
  nlinarith only [mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
    (add_nonneg (add_nonneg (sq_nonneg (a-b)) (sq_nonneg (b-c))) (sq_nonneg (a-c)))]

theorem bracket_bound (a b : X) (A B C : X → ℍ) :
    3*|dot (bracket a b A B) C| ≤ 2*(cubic A+cubic B+cubic C) := by
  have hh (f : X → ℝ) (s : X) : ∑ x, f (x+s) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight s) f
  have hp (x : X) :
      3 * |⟪bracket a b A B x,C x⟫| ≤
        (‖A x‖^3+‖B (x+a)‖^3+‖C x‖^3)+(‖B x‖^3+‖A (x+b)‖^3+‖C x‖^3) := by
    have hl := (abs_real_inner_le_norm (bracket a b A B x) (C x)).trans
      (mul_le_mul_of_nonneg_right
        (norm_sub_le (A x * B (x+a)) (B x * A (x+b))) (norm_nonneg _))
    rw [norm_mul,norm_mul] at hl
    linarith only [hl,am3 (norm_nonneg (A x)) (norm_nonneg (B (x+a))) (norm_nonneg (C x)),
       am3 (norm_nonneg (B x)) (norm_nonneg (A (x+b))) (norm_nonneg (C x))]
  unfold dot
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 3)) ?_
  rw [mul_sum]
  refine (sum_le_sum (s := univ) (fun x _ => hp x)).trans ?_
  simp only [cubic,sum_add_distrib]
  rw [hh (fun x => ‖B x‖^3),hh (fun x => ‖A x‖^3)]
  linarith

theorem swap (a b c : X) (U V : X → SU2) (A B : X → ℍ) :
    dot (deriv b (a+c) V A) (deriv a (b+c) U B) =
      dot (deriv (-a) (a+c) (back a U) A) (deriv (-b) (b+c) (back b V) B) +
      dot (bracket (-a+b) (a+c) (bracket (-a) b (link (back a U)) (link V)) A) B := by
  rw [dot_comm,adjoint,dot_comm B,← adjoint b c V,← dot_add]
  congr 1
  have he := jacobi (-a) b (a+c) (link (back a U)) (link V) A
  rw [neg_add_cancel_left,add_left_comm b] at he
  rw [← he]
  unfold deriv
  rw [add_comm _ (_ - _),sub_add_cancel]

/-- The order correction to summation by parts. -/
def correction (a b c : X) (U V : X → SU2) (A B : X → ℍ) :=
  |dot (bracket (-a+b) (a+c) (bracket (-a) b (link (back a U)) (link V)) A) B|

theorem swap_bound (a b c : X) (U V : X → SU2) (A B : X → ℍ) :
    2*|dot (deriv b (a+c) V A) (deriv a (b+c) U B)| ≤
      energy (deriv a (a+c) U A) + energy (deriv b (b+c) V B) +
        2*correction a b c U V A B := by
  rw [swap]
  have he := dot_bound (deriv (-a) (a+c) (back a U) A) (deriv (-b) (b+c) (back b V) B)
  rw [energy_back,energy_back] at he
  refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [mul_add]
  exact add_le_add he le_rfl

theorem correction_bound (a b c : X) (U V : X → SU2) (A B : X → ℍ) :
    3 * correction a b c U V A B ≤
      2 * (cubic (bracket a b (link U) (link V))+cubic A+cubic B) := by
  refine (bracket_bound _ _ _ _ _).trans ?_
  have h : cubic (bracket (-a) b (link (back a U)) (link V)) =
      cubic (bracket a b (link U) (link V)) := by
    simp only [cubic,reverse_norm]
    exact Equiv.sum_comp (Equiv.subRight a) (fun x => ‖bracket a b (link U) (link V) x‖^3)
  rw [h]

variable (e : Axis → X) (V : Field X SU2)

/-- The positive ordered square with both endpoints kept. -/
def face (i j : Axis) (x : X) := square e V x (i,false) (j,false)

def axisField (V : Field X SU2) (i : Axis) (x : X) := V (x,i)

omit [Fintype X] in
theorem face_eq (i j : Axis) :
    face e V i j = bracket (e i) (e j) (link (axisField V i)) (link (axisField V j)) := by
  funext x
  simp only [face,square,CenteredTileBound.Exchange.difference,CenteredWords.read,
    delta,Bool.false_eq_true,ite_false,quaternion_mul,axisField,bracket,link]

omit [Fintype X] in
theorem face_skew (i j : Axis) : face e V i j = -face e V j i := by
  rw [face_eq,face_eq,exchange]

abbrev Array (X : Type) := Axis → Axis → X → ℍ

variable (F : Array X)

def diff (k i j : Axis) :=
  deriv (e k) (e i + e j) (axisField V k) (F i j)

def defect (i j k : Axis) := diff e V F k i j + diff e V F i j k + diff e V F j k i

omit [Fintype X] in
theorem bianchi (i j k : Axis) : defect e V (face e V) i j k = 0 := by
  unfold defect diff deriv
  simp only [face_eq]
  have hh := jacobi (e k) (e i) (e j) (link (axisField V k)) (link (axisField V i))
    (link (axisField V j))
  rw [exchange (e k+e i),exchange (e k) (e j)] at hh
  have hn (a b : X) (A B : X → ℍ) : bracket a b A (-B) = -bracket a b A B := by
    funext x
    simp only [bracket,Pi.neg_apply,mul_neg,neg_mul,neg_sub_neg,neg_sub]
  rw [hn,add_comm (e k) (e j),sub_neg_eq_add] at hh
  rw [hh,neg_add_cancel]

def plane (i j : Axis) := energy (diff e V F i i j)
def variation (i j k : Axis) := energy (diff e V F k i j)
def error (i j k : Axis) :=
  correction (e i) (e k) (e j) (axisField V i) (axisField V k) (F i j) (F j k)

private theorem triple_estimate (i j k : Axis) (hf : ∀ i j, F i j = -F j i) :
    variation e V F i j k ≤ energy (defect e V F i j k) +
      (plane e V F i j + plane e V F k j + 2 * error e V F i j k) +
      (plane e V F j i + plane e V F k i + 2 * error e V F j i k) := by
  have hs (r s t : Axis) : diff e V F r s t = -diff e V F r t s := by
    funext x
    simp only [diff,deriv,bracket,Pi.neg_apply]
    rw [hf s t,add_comm (e s)]
    simp only [Pi.neg_apply,mul_neg,neg_mul,neg_sub_neg,neg_sub]
  have ht (r s : Axis) :
      2*|dot (diff e V F k r s) (diff e V F r s k)| ≤
        plane e V F r s + plane e V F k s + 2 * error e V F r s k := by
    have hh := swap_bound (e r) (e k) (e s) (axisField V r) (axisField V k) (F r s) (F s k)
    unfold plane error
    rw [hs k k s]
    simp only [energy,Pi.neg_apply,norm_neg]
    unfold diff
    rw [add_comm (e s) (e k)]
    exact hh
  have hu := ht i j
  have hv := ht j i
  rw [hs k j i,hs j i k] at hv
  have hneg (A B : X → ℍ) : dot (-A) (-B) = dot A B := by simp [dot]
  rw [hneg] at hv
  have hd := dot_bound (defect e V F i j k) (diff e V F k i j)
  rw [defect,dot_add,dot_add,dot_self,dot_comm (diff e V F i j k),dot_comm (diff e V F j k i)] at hd
  unfold variation
  unfold defect
  linarith only [hu,hv,neg_le_abs (dot (diff e V F k i j) (diff e V F i j k)),
    neg_le_abs (dot (diff e V F k i j) (diff e V F j k i)),hd,
    le_abs_self (energy (diff e V F k i j)+dot (diff e V F k i j) (diff e V F i j k)+
      dot (diff e V F k i j) (diff e V F j k i))]


private theorem count (f : Axis → Axis → ℝ) :
    (∑ i, ∑ j, ∑ _k : Axis, f i j) = 4*(∑ i, ∑ j, f i j) ∧
    (∑ i, ∑ _j : Axis, ∑ k, f k i) = 4*(∑ i, ∑ j, f i j) ∧
    (∑ _i : Axis, ∑ j, ∑ k, f k j) = 4*(∑ i, ∑ j, f i j) := by
  have hn : (Fintype.card Axis : ℝ) = 4 := by simp [Axis]
  have hc : ∑ i, ∑ j, f j i = ∑ i, ∑ j, f i j := sum_comm
  simp only [sum_const,card_univ,nsmul_eq_mul,hn,← mul_sum,hc,and_self]

/-- Covariant control for a skew array, including the cost of a mask that
interrupts the cube identity. -/
theorem masked (hf : ∀ i j, F i j = -F j i) :
    (∑ i, ∑ j, ∑ k, variation e V F i j k) ≤
    16*(∑ i, ∑ j, plane e V F i j) +
      (∑ i, ∑ j, ∑ k, energy (defect e V F i j k)) +
      4*(∑ i, ∑ j, ∑ k, error e V F i j k) := by
  have hh := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ =>
      sum_le_sum (s := univ) (fun k _ => triple_estimate e V F i j k hf)))
  have he : (∑ i, ∑ j, ∑ _k : Axis, plane e V F j i) =
      4*(∑ i, ∑ j, plane e V F i j) := sum_comm.trans (count (plane e V F)).1
  have hc : (∑ i, ∑ j, ∑ k, error e V F j i k) = ∑ i, ∑ j, ∑ k, error e V F i j k := sum_comm
  obtain ⟨h₁,h₂,h₃⟩ := count (plane e V F)
  simp only [sum_add_distrib,← mul_sum,h₁,h₂,h₃,he,hc] at hh
  linarith only [hh]

theorem cubic_bound :
    (∑ i, ∑ j, ∑ k, error e V (face e V) i j k) ≤
      8*(∑ i, ∑ j, cubic (face e V i j)) := by
  have hl (i j k : Axis) : 3 * error e V (face e V) i j k ≤
      2 * (cubic (face e V i k)+cubic (face e V i j)+cubic (face e V j k)) := by
    rw [face_eq e V i k]
    exact correction_bound _ _ _ _ _ _ _
  have hh := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ =>
    sum_le_sum (s := univ) (fun k _ => hl i j k)))
  let f (i j : Axis) := cubic (face e V i j)
  have hn : (Fintype.card Axis : ℝ) = 4 := by simp [Axis]
  have h₁ : ∑ i, ∑ _j : Axis, ∑ k, f i k = 4*(∑ i, ∑ j, f i j) := by
    simp only [sum_const,card_univ,nsmul_eq_mul,hn,← mul_sum]
  have h₂ : ∑ _i : Axis, ∑ j, ∑ k, f j k = 4*(∑ i, ∑ j, f i j) := by
    simp only [sum_const,card_univ,nsmul_eq_mul,hn]
  have h₃ := (count f).1
  unfold f at h₁ h₂ h₃
  simp only [sum_add_distrib,← mul_sum,h₁,h₂,h₃] at hh
  linarith only [hh]

/-- Every transverse difference is included, with no small-field restriction. -/
theorem all_directions :
    (∑ i, ∑ j, ∑ k, variation e V (face e V) i j k) ≤
      16*(∑ i, ∑ j, plane e V (face e V) i j) +
      32*(∑ i, ∑ j, cubic (face e V i j)) := by
  have hm := masked e V (face e V) (face_skew e V)
  have h0 : energy (0 : X → ℍ) = 0 := by simp [energy]
  simp only [bianchi,h0,sum_const_zero,add_zero] at hm
  linarith only [hm,cubic_bound e V]

end Mettapedia.QuantumTheory.YangMills.WilsonOpenCurvature
