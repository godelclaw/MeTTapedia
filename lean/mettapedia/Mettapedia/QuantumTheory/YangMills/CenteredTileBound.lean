import Mettapedia.QuantumTheory.YangMills.SU2CenteredEvolution
import Mettapedia.QuantumTheory.YangMills.SU2WilsonForwardNoise

/-!
# Nonlinear curvature of a centered Wilson step

Compare the two ordered paths round a square. Use the same translate
and the same order of the connectors on each edge. Separating the edge
averages costs a covariance on each path. The path variances are bounded
by squared sums of plaquette chords on strips. This comparison is valid
even when an edge mean vanishes.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Quaternion RealInnerProductSpace Classical

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound

open CenteredConnectors CenteredWords SU2CenteredBlock
open SU2WilsonCoordinates (quaternion quaternion_mul norm_quaternion)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonForwardNoise (square square_nonneg)
open WilsonPathDispersion (Letter Word)
open WilsonCenteredPaths (average)

variable {I : Type*} {s : Finset I}

open scoped BigOperators

private theorem avg (s : Finset I) (f : I → ℍ) :
    (𝔼 i ∈ s, f i) = (#s:ℝ)⁻¹ • ∑ i ∈ s, f i := by
  rw [expect, ← NNRat.cast_smul_eq_nnqsmul ℝ]
  simp

private theorem norm_expect_le {f : I → ℍ} :
    ‖𝔼 i ∈ s, f i‖ ≤ 𝔼 i ∈ s, ‖f i‖ := by
  rw [avg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),expect_eq_sum_div_card,
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

def mid (s : Finset I) (a : I → SU2) : ℍ := 𝔼 i ∈ s, quaternion (a i)

def cost (x : SU2) (m : ℍ) := Real.sqrt (square m x) + (1-‖m‖) + (1-‖m‖^2)/2

def gap (x y : SU2) := ‖quaternion x - quaternion y‖

theorem norm_mid (hs : s.Nonempty) (a : I → SU2) : ‖mid s a‖ ≤ 1 :=
  norm_expect_le.trans (expect_le hs fun i _ => (norm_quaternion (a i)).le)

theorem fluctuation (hs : s.Nonempty) (a : I → SU2) (x : ℍ) :
    (𝔼 i ∈ s, ‖quaternion (a i)-x‖^2) = 1 - ‖mid s a‖^2 + ‖mid s a - x‖^2 := by
  simp only [norm_sub_sq_real, norm_quaternion,expect_sub_distrib,expect_add_distrib,
    expect_const hs]
  rw [← mul_expect, mid, avg,real_inner_smul_left,sum_inner,expect_eq_sum_div_card,div_eq_inv_mul]
  ring

theorem variance (hs : s.Nonempty) (a : I → SU2) :
    (𝔼 i ∈ s, ‖quaternion (a i)-mid s a‖^2) = 1 - ‖mid s a‖^2 := by
  rw [fluctuation hs,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]

theorem covariance (hs : s.Nonempty) (a b : I → SU2) :
    ‖(𝔼 i ∈ s, quaternion (a i)*quaternion (b i)) - mid s a*mid s b‖ ≤
      (1-‖mid s a‖^2)/2 + (1-‖mid s b‖^2)/2 := by
  have he : (𝔼 i ∈ s, (quaternion (a i)-mid s a)*(quaternion (b i)-mid s b)) =
      (𝔼 i ∈ s, quaternion (a i)*quaternion (b i)) - mid s a*mid s b := by
    simp only [sub_mul,mul_sub,expect_sub_distrib,expect_const hs]
    rw [← expect_mul, ← mul_expect]
    unfold mid
    abel
  rw [← he, ← variance hs a, ← variance hs b, div_eq_inv_mul,div_eq_inv_mul,
    mul_expect,mul_expect, ← expect_add_distrib]
  refine norm_expect_le.trans (expect_le_expect fun i _ => ?_)
  rw [norm_mul]
  nlinarith [sq_nonneg (‖quaternion (a i) - mid s a‖ - ‖quaternion (b i) - mid s b‖)]

theorem approaching (u : SU2) (m : ℍ) (hm : ‖m‖ ≤ 1) :
    ‖quaternion u - m‖ ≤ Real.sqrt (square m u) + (1-‖m‖) := by
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hm))).mp
  have he := Real.sq_sqrt (square_nonneg m u)
  rw [norm_sub_sq_real,norm_quaternion]
  unfold square SU2WilsonAveragedKernel.pairing at *
  nlinarith [mul_nonneg (Real.sqrt_nonneg (2*(‖m‖-⟪quaternion u,m⟫))) (sub_nonneg.mpr hm)]

/-- Use the straight crossing as a reference. Both the radial defect
and half the variance are bounded by half the mean squared deviation. -/
theorem cost_bound (hs : s.Nonempty) (a : I → SU2) (u w : SU2) :
    cost u (mid s a) ≤ Real.sqrt (square (mid s a) u) +
        𝔼 i ∈ s, gap (a i) w ^ 2 := by
  unfold cost gap
  rw [fluctuation hs]
  have h := abs_norm_sub_norm_le (mid s a) (quaternion w)
  rw [norm_quaternion] at h
  have he := sq_le_sq₀ (abs_nonneg _) (norm_nonneg _) |>.mpr h
  rw [sq_abs] at he
  nlinarith [sq_nonneg (1 - ‖mid s a‖)]

theorem ordered_pair (hs : s.Nonempty) (a b : I → SU2) (u v : SU2) :
    ‖quaternion (u*v) - 𝔼 i ∈ s, quaternion (a i*b i)‖ ≤
      cost u (mid s a) + cost v (mid s b) := by
  simp only [quaternion_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (mid s a*mid s b) _).trans ?_
  rw [norm_sub_rev (mid s a*mid s b),show quaternion u * quaternion v - mid s a * mid s b =
    (quaternion u-mid s a)*quaternion v + mid s a*(quaternion v-mid s b) by noncomm_ring]
  refine le_trans (add_le_add (norm_add_le _ _) (covariance hs a b)) ?_
  rw [norm_mul,norm_mul,norm_quaternion]
  unfold cost
  linarith only [mul_le_of_le_one_left (norm_nonneg (quaternion v-mid s b)) (norm_mid hs a),
    approaching u _ (norm_mid hs a),approaching v _ (norm_mid hs b)]

theorem compare (hs : s.Nonempty) (a b c d : I → SU2) (u v w z : SU2) :
    gap (u*v) (w*z) ≤ (𝔼 i ∈ s, gap (a i*b i) (c i*d i)) +
      (cost u (mid s a) + cost v (mid s b) + (cost w (mid s c) + cost z (mid s d))) := by
  let ab := (𝔼 i ∈ s, quaternion (a i*b i))
  let cd := (𝔼 i ∈ s, quaternion (c i*d i))
  refine (norm_sub_le_norm_sub_add_norm_sub _ ab _).trans ?_
  have h : ‖ab-cd‖ ≤ (𝔼 i ∈ s, gap (a i*b i) (c i*d i)) := by
    unfold ab cd gap
    rw [← expect_sub_distrib]
    exact norm_expect_le
  have h' : ‖cd - quaternion (w*z)‖ ≤ cost w (mid s c) + cost z (mid s d) := by
    rw [norm_sub_rev]
    exact ordered_pair hs c d w z
  exact (add_le_add (ordered_pair hs a b u v)
    ((norm_sub_le_norm_sub_add_norm_sub _ cd _).trans (add_le_add h h'))).trans_eq (by ring)

theorem left (u v w : SU2) : gap (u*v) (u*w) = gap v w := by
  rw [gap,gap,quaternion_mul,quaternion_mul,← mul_sub,norm_mul,norm_quaternion,one_mul]

theorem right (u v w : SU2) : gap (u*w) (v*w) = gap u v := by
  rw [gap,gap,quaternion_mul,quaternion_mul,← sub_mul,norm_mul,norm_quaternion,mul_one]

theorem symm (u v : SU2) : gap u v = gap v u := norm_sub_rev _ _

theorem triangle (u v w : SU2) : gap u w ≤ gap u v + gap v w :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

/-- Comparison of the two orders of traversal of a rectangle.
The sides can be arbitrary words, including signed connectors. -/
def rect (e : Axis → X) (U : Field X SU2) (x : X) (w v : Word) :=
  gap (run e U x w * run e U (x+lengthVec e w) v)
    (run e U x v * run e U (x+lengthVec e v) w)

theorem swap (e : Axis → X) (U : Field X SU2) (x : X) (w v : Word) :
    rect e U x w v = rect e U x v w := symm _ _

@[simp] theorem empty_rect (e : Axis → X) (U : Field X SU2) (x : X) (v : Word) :
    rect e U x [] v = 0 := by
  simp [rect,run,lengthVec,gap]

theorem split_rect (e : Axis → X) (U : Field X SU2) (x : X) (a : Letter) (w v : Word) :
    rect e U x (a::w) v ≤ rect e U x [a] v + rect e U (x+delta e a) w v := by
  simp only [rect,run,lengthVec,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
    add_zero,mul_one,← add_assoc,add_right_comm x (delta e a) (List.map (delta e) v).sum]
  rw [add_comm (gap _ _),mul_assoc]
  refine le_trans (triangle _ (CenteredWords.read e U x a *
    (run e U (x+delta e a) v * run e U (x+delta e a+lengthVec e v) w)) _) ?_
  rw [left]
  unfold lengthVec
  rw [add_right_comm x (delta e a) (List.map (delta e) v).sum,← mul_assoc,← mul_assoc,right]

def curve (e : Axis → X) (U : Field X SU2) (x : X) (a b : Letter) :=
  gap (face e U x a b) 1

theorem unit_rect (e : Axis → X) (U : Field X SU2) (x : X) (a b : Letter) :
    rect e U x [a] [b] = curve e U x a b := by
  simp only [rect,curve,face,run,lengthVec,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
    add_zero,mul_one]
  rw [← right _ 1 (CenteredWords.read e U x b),one_mul,inv_mul_cancel_right,
    ← right _ (CenteredWords.read e U x b) (CenteredWords.read e U (x+delta e b) a),
    inv_mul_cancel_right]

theorem repeated (e : Axis → X) (U : Field X SU2) (x : X) (n : ℕ) (a : Letter) (v : Word) :
    rect e U x (List.replicate n a) v ≤
      ∑ i ∈ range n, rect e U (x+i • delta e a) [a] v := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,sum_range_succ',zero_smul,add_zero,add_comm]
    refine (split_rect _ _ _ _ _ _).trans (add_le_add le_rfl ?_)
    refine (ih (x+delta e a)).trans_eq (sum_congr rfl fun j _ => ?_)
    rw [succ_nsmul,← add_assoc,add_right_comm x]

theorem tiles (e : Axis → X) (U : Field X SU2) (x : X) (k : ℕ) (a b : Letter) :
    rect e U x (cross k a) (cross k b) ≤
      ∑ i ∈ range (2*k+1), ∑ j ∈ range (2*k+1),
        curve e U (x+i • delta e a+j • delta e b) a b := by
  refine (repeated e U x _ _ _).trans (sum_le_sum fun i _ => ?_)
  rw [swap]
  refine (repeated e U _ _ _ _).trans (sum_le_sum fun j _ => ?_)
  rw [swap,unit_rect]

theorem coupled (e : Axis → X) (U : Field X SU2) (x : X) (k : ℕ) (a b : Letter)
    (p : Choice) :
    gap (path e k U x a p * path e k U (x+vector e k a) b p)
        (path e k U x b p * path e k U (x+vector e k b) a p) =
      rect e U (x+lengthVec e (connector p)) (cross k a) (cross k b) := by
  have he (c : Letter) : lengthVec e (cross k c) = vector e k c := by
    simp [lengthVec,cross,CenteredWords.vector]
  simp only [path,rect,he,add_right_comm x (vector e k a) (lengthVec e (connector p)),
    add_right_comm x (vector e k b) (lengthVec e (connector p)),
    add_right_comm x (vector e k b) (vector e k a),mul_assoc,inv_mul_cancel_left]
  rw [left,← mul_assoc,← mul_assoc,right]

theorem reference (e : Axis → X) (U : Field X SU2) (x : X) (k : ℕ) (a : Letter)
    (p : Choice) :
    gap (path e k U x a p) (run e U x (cross k a)) =
      rect e U x (connector p) (cross k a) := by
  have he : lengthVec e (cross k a) = vector e k a := by
    simp [lengthVec,cross,CenteredWords.vector]
  rw [rect,he,path,← right _ (run _ _ _ (cross k a)) (run e U (x+vector e k a) (connector p)),
    inv_mul_cancel_right]

theorem paths_available (k : ℕ) : (paths k).Nonempty := by
  rw [← card_pos,paths_card]
  positivity

theorem mid_path (e : Axis → X) (U : Field X SU2) (x : X) (k : ℕ) (a : Letter) :
    mid (paths k) (path e k U x a) = mean e k U x a := by
  rw [mid,avg]
  rfl

def tileSum (e : Axis → X) (k : ℕ) (u : X → ℝ) (x : X) (a b : Letter) :=
  𝔼 p ∈ paths k, ∑ i ∈ range (2*k+1), ∑ j ∈ range (2*k+1),
     u (x+lengthVec e (connector p)+i • delta e a+j • delta e b)

/-- A bound for the chord of the actual coarse plaquette without any
restriction on either field. The first term has exactly the linear
coefficients of the sum of translated tiles. -/
theorem one_face (B : Block X Y) (U : Field Y SU2) (V : Field X SU2) (x : X) (i j : Axis) :
    curve B.coarse V x (i,false) (j,false) ≤
      tileSum B.fine B.k (fun y => curve B.fine U y (i,false) (j,false)) (B.anchor x)
        (i,false) (j,false) +
      (cost (V (x,i)) (B.center U (x,i)) +
        cost (V (x+B.coarse i,j)) (B.center U (x+B.coarse i,j)) +
        (cost (V (x,j)) (B.center U (x,j)) +
          cost (V (x+B.coarse j,i)) (B.center U (x+B.coarse j,i)))) := by
  rw [← unit_rect]
  simp only [rect,lengthVec,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,
    run,mul_one,CenteredWords.read,delta,Bool.false_eq_true,↓reduceIte]
  let P (y : Y) (d : Axis) := path B.fine B.k U y (d,false)
  refine (compare (paths_available B.k) (P (B.anchor x) i) (P (B.anchor (x+B.coarse i)) j)
    (P (B.anchor x) j) (P (B.anchor (x+B.coarse j)) i) _ _ _ _).trans ?_
  unfold P Block.center
  simp only [mid_path]
  refine add_le_add (expect_le_expect fun p _ => ?_) le_rfl
  rw [B.step, B.step, coupled]
  exact tiles _ _ _ _ _ _

def near (e : Axis → X) (x : X) (r : ℕ) (y : X) : Prop :=
  ∃ w : Word, w.length ≤ r ∧ x + lengthVec e w = y

theorem strip (e : Axis → X) (U : Field X SU2) (x : X) (a : Letter)
    (w : Word) (n : ℕ) {d : ℝ} (hd : ∀ y, near e x (w.length+n) y →
      ∀ b, curve e U y a b ≤ d) :
    rect e U x w (List.replicate n a) ≤ w.length * (n:ℝ) * d := by
  induction w generalizing x with
  | nil => simp
  | cons b w ih =>
    have hu := ih (x+delta e b) (by
      rintro y ⟨v,hv,rfl⟩ c
      exact hd _ ⟨b::v,by simp; omega, by simp [lengthVec,add_assoc]⟩ c)
    have hh : rect e U x [b] (List.replicate n a) ≤ n*d := by
      rw [swap]
      refine (repeated e U _ _ _ _).trans (le_trans
        (sum_le_sum (g := fun _ => d) fun j hj => ?_) ?_)
      · rw [unit_rect]
        exact hd _ ⟨List.replicate j a, by simp; have := mem_range.mp hj; omega,
          by simp [lengthVec]⟩ _
      · simp
    refine (split_rect _ _ _ _ _ _).trans ((add_le_add hh hu).trans_eq ?_)
    rw [List.length_cons,Nat.cast_succ]
    ring

theorem length_connector {k : ℕ} {p : Choice} (hp : p ∈ paths k) :
    (connector p).length ≤ 4*k := by
  have he (l : List Axis) : (l.flatMap fun i => segment i (p.1 i)).length ≤ l.length*k := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have hi := mem_tile.mp (mem_product.mp hp).1 i
      rw [List.flatMap_cons,List.length_append, List.length_cons,add_mul,one_mul]
      simp only [CenteredWords.segment,List.length_replicate] at *
      omega
  simpa [connector,Axis] using he (List.ofFn p.2.symm)

theorem edge (e : Axis → X) (U : Field X SU2) (x : X) (k : ℕ) (a : Letter)
    (u : SU2) {d : ℝ} (hd : 0 ≤ d)
    (hu : ∀ y, near e x (4*k+(2*k+1)) y → ∀ b, curve e U y a b ≤ d) :
    cost u (mean e k U x a) ≤ Real.sqrt (square (mean e k U x a) u) +
      (4*(k:ℝ)*(2*k+1)*d)^2 := by
  rw [← mid_path]
  refine (cost_bound (paths_available k) _ u (run e U x (cross k a))).trans
    (add_le_add le_rfl (expect_le (paths_available k) fun p hp => ?_))
  rw [reference]
  refine pow_le_pow_left₀ (show 0 ≤ rect e U x (connector p) (cross k a) from norm_nonneg _) ?_ 2
  have hc := length_connector hp
  refine (strip _ _ _ a (connector p) (2*k+1) (d := d) ?_).trans ?_
  · rintro y ⟨w, hw, rfl⟩
    exact hu _ ⟨w,by omega,rfl⟩
  · have hh := Nat.cast_le (α := ℝ) |>.mpr hc
    push_cast at hh ⊢
    gcongr

def noise (B : Block X Y) (U : Field Y SU2) (V : Field X SU2) (x : X) (i : Axis) :=
  Real.sqrt (square (B.center U (x,i)) (V (x,i)))

def err (k : ℕ) (d : ℝ) := 4 * (4*(k:ℝ)*(2*k+1)*d)^2

def localBound (e : Axis → X) (x : X) (k : ℕ) (U : Field X SU2) (d : ℝ) : Prop :=
  ∀ y, near e x (4*k+2*(2*k+1)) y → ∀ i j, curve e U y (i,false) j ≤ d

theorem bound (B : Block X Y) (U : Field Y SU2) (V : Field X SU2) (x : X) (i j : Axis)
    {d : ℝ} (hd : 0 ≤ d) (hu : localBound B.fine (B.anchor x) B.k U d) :
    curve B.coarse V x (i,false) (j,false) ≤
      tileSum B.fine B.k (fun y => curve B.fine U y (i,false) (j,false)) (B.anchor x)
        (i,false) (j,false) +
      (noise B U V x i + noise B U V (x+B.coarse i) j +
        (noise B U V x j + noise B U V (x+B.coarse j) i)) + err B.k d := by
  let c := (4*(B.k:ℝ)*(2*B.k+1)*d)^2
  have hh (y : X) (a : Axis) (hy : near B.fine (B.anchor x) (2*B.k+1) (B.anchor y)) :
      cost (V (y,a)) (B.center U (y,a)) ≤ noise B U V y a + c := by
    refine edge _ _ _ _ _ _ hd ?_
    obtain ⟨w,hw,he⟩ := hy
    rintro z ⟨v,hv,rfl⟩
    exact hu _ ⟨w ++ v,by rw [List.length_append]; omega,by simp [← he,lengthVec,add_assoc]⟩ a
  have h0 : near B.fine (B.anchor x) (2*B.k+1) (B.anchor x) :=
    ⟨[],by simp,by simp [lengthVec]⟩
  have hs (a : Axis) : near B.fine (B.anchor x) (2*B.k+1) (B.anchor (x+B.coarse a)) :=
    ⟨cross B.k (a,false),by simp [cross],by simp [B.step,cross,lengthVec,CenteredWords.vector]⟩
  refine (one_face B U V x i j).trans ((add_le_add le_rfl
    (add_le_add (add_le_add (hh _ i h0) (hh _ j (hs i)))
      (add_le_add (hh _ j h0) (hh _ i (hs j))))).trans_eq ?_)
  unfold c err
  ring

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound
