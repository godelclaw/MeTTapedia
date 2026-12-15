import Mettapedia.QuantumTheory.YangMills.WilsonExterior

/-!
# Opposite corners of an SU(2) square

Two unitary link assignments give a real orthogonal transport by left
and right multiplication. Pairing opposite corners of a square reduces
their contribution to a norm involving the two holonomies. The marked
estimate permits arbitrary deviation from the antipode. The unmarked
estimate pays for the actual curvature of the second assignment.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset Real
open scoped Quaternion InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonCubeCompetition

open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAveragedKernel WilsonAntipodalEnergy WilsonExterior

/-- The two links leave the same vertex. -/
def corner (p v q w : SU2) : ℝ :=
  pairing (p*v⁻¹) (quaternion (q*w⁻¹))

lemma corner_diagonal (p v q w : SU2) :
    corner p v q w = pairing 1 (quaternion ((p⁻¹*q)*(v⁻¹*w)⁻¹)) := by
  have h := pairing_frame p⁻¹ v⁻¹ (p*v⁻¹) (quaternion (q*w⁻¹))
  rw [frame_quaternion] at h
  unfold corner
  simpa only [inv_inv, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left, inv_mul_cancel] using h.symm

lemma weighted_norm_sq (a b : ℝ) (P V : SU2) :
    ‖a • quaternion P + b • quaternion V‖^2 =
      a^2 + 2*a*b*pairing P (quaternion V) + b^2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, norm_quaternion, norm_quaternion,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, pairing]
  ring

lemma weighted_swap (a b : ℝ) (P V : SU2) :
    ‖a • quaternion P + b • quaternion V‖ = ‖b • quaternion P + a • quaternion V‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), weighted_norm_sq, weighted_norm_sq]
  ring

/-- The two diagonals, in order from one common endpoint to the other.
The square products start at the second endpoint. -/
theorem opposite_corners (a b : ℝ) (p v q w p' v' q' w' : SU2) :
    a * corner p v q w + b * corner p' v' q' w' ≤
    ‖a • quaternion ((p'⁻¹*q')⁻¹*(p⁻¹*q)) + b • quaternion ((v'⁻¹*w')⁻¹*(v⁻¹*w))‖ := by
  rw [corner_diagonal,corner_diagonal]
  generalize p⁻¹*q = A
  generalize v⁻¹*w = B
  generalize p'⁻¹*q' = C
  generalize v'⁻¹*w' = D
  have h := (le_abs_self _).trans (abs_pairing_le 1
    (a • quaternion (A*B⁻¹) + b • quaternion (C*D⁻¹)))
  simp only [pairing,inner_add_right,real_inner_smul_right] at h
  refine h.trans_eq ?_
  have h₁ := pairing_frame C⁻¹ D⁻¹ (A*B⁻¹) (quaternion (C*D⁻¹))
  have h₂ := pairing_frame 1 (D⁻¹*B) (C⁻¹*A) (quaternion (D⁻¹*B))
  rw [frame_quaternion] at h₁ h₂
  rw [one_mul, one_mul, mul_inv_cancel] at h₂
  rw [inv_inv, inv_mul_cancel_left, inv_mul_cancel] at h₁
  simp only [mul_assoc, mul_inv_rev, inv_inv] at h₁ h₂
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), weighted_norm_sq, weighted_norm_sq,
    ← h₁, h₂]

lemma arc_antipode_chord (V : SU2) : ‖quaternion V + 1‖ ≤ π - arc V 1 := by
  have h := one_sub_sq_div_two_le_cos (x := π - arc V 1)
  rw [cos_pi_sub, arc_cos, quaternion_one, pairing] at h
  rw [← sq_le_sq₀ (norm_nonneg _) (sub_nonneg.mpr (arc_mem V 1).2),
    norm_add_sq_real, norm_quaternion, norm_one]
  linarith

lemma marked_raw {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (P V : SU2) :
    ‖a • quaternion P + b • quaternion V‖ ≤
      √((a-b)^2 + 2*a*b*potential P) + min a b * (π - arc V 1) := by
  have aux (c d : ℝ) (hd : 0 ≤ d) :
      ‖c • quaternion P + d • quaternion V‖ ≤
        √((c-d)^2 + 2*c*d*potential P) + d * (π - arc V 1) := by
    have hh := norm_add_le (c • quaternion P - d • (1 : ℍ)) (d • (quaternion V + 1))
    have ht : ‖c • quaternion P - d • (1 : ℍ)‖^2 =
        (c-d)^2 + 2*c*d*potential P := by
      rw [← quaternion_one,sub_eq_add_neg, ← neg_smul,weighted_norm_sq, arc_potential,arc_cos]
      ring
    rw [← ht,sqrt_sq (norm_nonneg _)]
    rw [norm_smul d (quaternion V + 1), Real.norm_eq_abs, abs_of_nonneg hd,
      smul_add, sub_add_add_cancel] at hh
    exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (arc_antipode_chord V) hd))
  rcases le_total b a with h|h
  · rw [min_eq_right h]
    exact aux a b hb
  · rw [min_eq_left h, weighted_swap, sub_sq_comm a b, mul_right_comm 2 a b]
    exact aux b a ha


/-- Exact maximum of the square-root expression after subtracting twice
the plaquette potential, for positive weights in the range of the cube test. -/
def loss (a b : ℝ) : ℝ :=
  if a*b ≤ 2*|a-b| then |a-b| else a*b/4 + (a-b)^2/(a*b)

lemma loss_bound {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 ≤ y) :
    √((a-b)^2 + 2*a*b*y) ≤ loss a b + 2*y := by
  unfold loss
  split_ifs with h
  · rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith only [sq_abs (a-b), mul_le_mul_of_nonneg_right h hy, sq_nonneg y]
  · have hab := mul_pos ha hb
    let x := √((a-b)^2 + 2*a*b*y)
    have hx : x^2 = (a-b)^2 + 2*a*b*y := sq_sqrt (by positivity)
    have he : x ≤ a*b/4 + (a-b)^2/(a*b) + 2*y := by
      apply (mul_le_mul_iff_right₀ hab).mp
      have hh := div_mul_cancel₀ ((a-b)^2) hab.ne'
      nlinarith only [sq_nonneg (x - a*b/2), hx, hh]
    exact he

theorem marked_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (P V : SU2) :
    ‖a • quaternion P + b • quaternion V‖ ≤
    loss a b + 2 * potential P + min a b * (π - arc V 1) :=
  (marked_raw ha.le hb.le P V).trans (add_le_add (loss_bound ha hb (by rw [arc_potential]; exact sub_nonneg.mpr (cos_le_one _))) le_rfl)

theorem marked_flat {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (V : SU2) :
    ‖a • quaternion (1:SU2) + b • quaternion V‖ ≤ |a-b| + min a b * (π - arc V 1) := by
  have hh : potential 1 = 0 := by
    rw [Thermal.potential_eq,scalar_eq_quaternion_re,quaternion_one]
    simp
  simpa only [hh, mul_zero, add_zero, sqrt_sq_eq_abs] using marked_raw ha.le hb.le 1 V

def harmonic (a b : ℝ) : ℝ := a*b/(a+b)

theorem unmarked_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (P V : SU2) :
    ‖a • quaternion P + b • quaternion V‖ +
      harmonic a b * (1 - pairing P (quaternion V)) ≤ a+b := by
  have hs : 0 < a+b := by positivity
  have hm := div_mul_cancel₀ (a*b) hs.ne'
  unfold harmonic
  apply (mul_le_mul_iff_left₀ hs).mp
  have hw := weighted_norm_sq a b P V
  nlinarith only [hm, congrArg (· * pairing P (quaternion V)) hm, hw,
    sq_nonneg (a+b - ‖a • quaternion P + b • quaternion V‖)]

theorem unmarked_cost {k : ℝ} (hk : 0 < k) (P V : SU2) :
    4*k/(4+k) * potential V ≤
    4*potential P + k * (1-pairing P (quaternion V)) := by
  let x := ‖quaternion P - 1‖
  let y := ‖quaternion P - quaternion V‖
  have ht : ‖quaternion V - 1‖ ≤ x+y := by
    have H := dist_triangle (quaternion V) (quaternion P) 1
    simp only [dist_eq_norm] at H
    rwa [norm_sub_rev (quaternion V) (quaternion P), add_comm] at H
  have h₁ : x^2 = 2*potential P := norm_quaternion_sub_one_sq P
  have h₂ : y^2 = 2*(1-pairing P (quaternion V)) := by
    unfold y
    rw [norm_sub_sq_real, norm_quaternion, norm_quaternion, pairing]
    ring
  have h₃ : 2*potential V ≤ (x+y)^2 := by
    rw [← norm_quaternion_sub_one_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) ht 2
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 4+k)]
  have he : 4*k*(x+y)^2 ≤ (4*x^2+k*y^2)*(4+k) := by
    nlinarith only [sq_nonneg (4*x-k*y)]
  rw [h₁,h₂] at he
  nlinarith only [he,mul_le_mul_of_nonneg_left h₃ hk.le]


/-- Expand the square of a weighted sum of the four adjacent transports. -/
theorem vertex (p v : Fin 4 → SU2) (d : Fin 4 → ℝ) {r : ℝ} (hr : 0 < r) :
    (∑ i, d i * pairing (p i) (quaternion (v i))) ≤
      (r + (∑ i, d i ^ 2)/r)/2 +
      ((d 0*d 1*corner (p 0) (v 0) (p 1) (v 1) +
        d 0*d 2*corner (p 0) (v 0) (p 2) (v 2) +
        d 0*d 3*corner (p 0) (v 0) (p 3) (v 3) +
        d 1*d 2*corner (p 1) (v 1) (p 2) (v 2) +
        d 1*d 3*corner (p 1) (v 1) (p 3) (v 3) +
        d 2*d 3*corner (p 2) (v 2) (p 3) (v 3))/r) := by
  let s := ∑ i, d i • quaternion (p i * (v i)⁻¹)
  have he (i : Fin 4) : pairing (p i) (quaternion (v i)) =
      pairing 1 (quaternion (p i * (v i)⁻¹)) := by
    have H := pairing_frame 1 (v i) (p i) (quaternion (v i))
    rw [frame_quaternion, one_mul, one_mul, mul_inv_cancel, pairing, pairing,
      real_inner_comm] at H
    exact H.symm
  have ha : (∑ i, d i * pairing (p i) (quaternion (v i))) ≤ ‖s‖ := by
    have hh := (le_abs_self _).trans (abs_pairing_le 1 s)
    simp_rw [he, pairing]
    simpa only [s, pairing, inner_sum,real_inner_smul_right] using hh
  refine ha.trans ?_
  have h : ‖s‖ ≤ (r + ‖s‖^2/r)/2 := by
    field_simp
    nlinarith only [sq_nonneg (‖s‖-r)]
  refine h.trans_eq ?_
  simp only [s, Fin.sum_univ_four, norm_add_sq_real, norm_smul, norm_quaternion,
    Real.norm_eq_abs, mul_one, sq_abs, inner_add_left, real_inner_smul_left,
    real_inner_smul_right,corner,pairing]
  ring

/-- Scalar minimization for a staggered field with one distinguished axis. -/
def starCost (s : ℝ) : ℝ := 8*s^2 + 4/3*(4-√(10+6*s))

def rootEq (r : ℝ) := 2*r^3-20*r-3

theorem star_root : ∃ r ∈ Set.Icc (32347661/10000000 : ℝ) (32347662/10000000),
    rootEq r = 0 := by
  apply intermediate_value_Icc (by norm_num) (show ContinuousOn rootEq _ by
    unfold rootEq; fun_prop)
  norm_num [Set.mem_Icc, rootEq]

lemma star_at_root {r : ℝ} (hr : 0 < r) (he : rootEq r = 0) :
    √(10+6*(1/(4*r))) = r := by
  rw [sqrt_eq_iff_eq_sq (by positivity) hr.le]
  unfold rootEq at he
  field_simp
  linarith

theorem star_minimal {r : ℝ} (hr : 0 < r) (he : rootEq r = 0)
    (s : ℝ) (hs : 0 ≤ 10+6*s) :
    starCost (1/(4*r)) + 8*(s-1/(4*r))^2 ≤ starCost s := by
  unfold starCost
  rw [star_at_root hr he]
  have hm := sq_sqrt hs
  have ht := sq_nonneg (√(10+6*s) - r)
  unfold rootEq at he
  field_simp
  rw [mul_comm s 6]
  nlinarith only [he,congrArg (· * r) hm, mul_nonneg ht hr.le]


lemma star_bounds {r : ℝ} (hr : r ∈ Set.Icc (32347661/10000000 : ℝ) (32347662/10000000))
    (he : rootEq r = 0) :
    1068095/1000000 ≤ starCost (1/(4*r)) ∧ starCost (1/(4*r)) ≤ 1068097/1000000 := by
  have hp : 0 < r := by linarith only [hr.1]
  have h₁ := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4*(32347661/10000000))
    (mul_le_mul_of_nonneg_left hr.1 (by norm_num : (0:ℝ) ≤ 4))
  have h₂ := one_div_le_one_div_of_le (by positivity : 0 < 4*r)
    (mul_le_mul_of_nonneg_left hr.2 (by norm_num : (0:ℝ) ≤ 4))
  rw [starCost, star_at_root hp he]
  exact ⟨by linarith only [hr.2,pow_le_pow_left₀ (by norm_num) h₂ 2],
         by linarith only [hr.1,pow_le_pow_left₀ (by positivity) h₁ 2]⟩

/-- At least twelve marked faces. The uniform weights are exact at
twelve, with a nonnegative surplus for every additional face. -/
theorem uniform_price {r w m : ℝ} (hr : 0 < r)
    (he : 2*r^3-20*r-3*w = 0) (hm : 12 ≤ m) :
    m * (w/(2*r^2) + 4/3*(4-r)) ≤
      64 - 8*(r+4/r) - (24-m)*4/r - m*w/(2*r^2) := by
  have hu : 64 - 8*(r+4/r) - (24-m)*4/r - m*w/(2*r^2) -
      m * (w/(2*r^2) + 4/3*(4-r)) = 2/3*(m-12)*(r-4)^2/r := by
    field_simp
    linarith only [congrArg (· * m) he]
  exact sub_nonneg.mp (hu.symm ▸ (by
    have := sub_nonneg.mpr hm
    positivity : 0 ≤ 2/3*(m-12)*(r-4)^2/r))

theorem uniform_star {r m : ℝ} (hr : 0 < r) (he : rootEq r = 0) (hm : 12 ≤ m) :
    m * starCost (1/(4*r)) ≤ 64 - 8*(r+4/r) - (24-m)*4/r - m/(2*r^2) := by
  have hh := uniform_price (w:=1) hr (by simpa only [rootEq,mul_one] using he) hm
  rw [starCost,star_at_root hr he]
  convert hh using 1 <;> ring

theorem uniform_flat {m : ℝ} (hm : 12 ≤ m) :
    m * (4/3*(4-√10)) ≤ 64 - 8*(√10+4/√10) - (24-m)*4/√10 := by
  have hh := uniform_price (r:=√10) (w:=0) (by positivity) (by
    nlinarith [congrArg (· * √10) (sq_sqrt (by norm_num : (0:ℝ) ≤ 10))]) hm
  simpa using hh


lemma dual_parity : dual (7/18) ≤ 7/90 := by
  have ha : arcsin (7/18) ≤ 2/5 := by
    have hh : (7:ℝ)/18 ≤ sin (2/5) := by
      linarith [sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 2/5)]
    simpa only [arcsin_sin (by linarith [pi_pos] : -(π/2) ≤ 2/5)
      (by linarith [pi_gt_d2] : (2:ℝ)/5 ≤ π/2)] using arcsin_le_arcsin hh
  have hh : √(1-((7:ℝ)/18)^2) ≤ 922/1000 := by
    rw [sqrt_le_iff]
    norm_num
  unfold dual
  exact max_le (by linarith) (by linarith [pi_lt_d2])

lemma product_arc {n : ℕ} (a b : Fin n → SU2) :
    arc (List.ofFn a).prod (List.ofFn b).prod ≤ ∑ i, arc (a i) (b i) := by
  induction n with
  | zero =>
    simp [arc_inner,quaternion_one,InnerProductGeometry.angle_self]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons,Fin.sum_univ_succ]
    exact (arc_mul _ _ _ _).trans (add_le_add le_rfl (ih _ _))

/-- The actual ordered product is trivial. The reference product is
antipodal, as for an odd number of marked faces of a three-cube. -/
theorem parity_reserve (q c : Fin 6 → SU2)
    (hq : (List.ofFn q).prod = 1) (hc : arc (List.ofFn c).prod 1 = π)
    (good : Finset (Fin 6)) (hg : good.card ≤ 5) (h1 : ∀ i ∈ good, c i = 1) :
    148/1000 ≤ ∑ i, if i ∈ good then 18/100 * potential (q i)
                            else 7/100 * arc (c i) (q i) := by
  have ht := product_arc c q
  rw [hq,hc] at ht
  have hw (i : Fin 6) :
      7/100 * arc (c i) (q i) - (if i ∈ good then (14:ℝ)/1000 else 0) ≤
      if i ∈ good then 18/100 * potential (q i) else 7/100 * arc (c i) (q i) := by
    split_ifs with h
    · have hq' := angular_dual (r:=7/18) (by constructor <;> norm_num) (arc_mem (q i) 1)
      have hsym : arc 1 (q i) = arc (q i) 1 := by rw [arc_inner,arc_inner,InnerProductGeometry.angle_comm]
      rw [h1 i h,arc_potential,hsym]
      linarith only [hq',dual_parity]
    · simp
  have hu := sum_le_sum (s:=univ) (fun i _ => hw i)
  rw [sum_sub_distrib,← mul_sum, ← sum_filter,show univ.filter (· ∈ good) = good by ext; simp,
    sum_const,nsmul_eq_mul] at hu
  have hs : (good.card:ℝ) ≤ 5 := by exact_mod_cast hg
  linarith only [hs,hu,ht,pi_gt_d2]


section SingleLayer

/-- Two consecutive temporal squares and their common side. Product
order is fixed on each side, even when the transverse rotations differ. -/
theorem layer_angles (g h j x y u v : SU2) :
    arc (g*y) (x*h) ≤ arc (g*y*v) (x*u*j) + arc (h*v) (u*j) := by
  have he := arc_frame 1 v⁻¹ (g*y) (x*h)
  simp only [one_mul,inv_inv] at he
  have hs := arc_frame x 1 (u*j) (h*v)
  have hc : arc (u*j) (h*v) = arc (h*v) (u*j) := by
    rw [arc_inner,arc_inner,InnerProductGeometry.angle_comm]
  simp only [inv_one,mul_one,hc] at hs
  rw [← he]
  simpa only [mul_assoc, ← hs] using arc_triangle (g*y*v) (x*u*j) (x*h*v)

/-- A large outgoing mean restricts the two-step angle. -/
theorem layer_chord (p q : SU2)
    (h : 651/1000 ≤ ‖quaternion p + quaternion q‖ / 2)
    (hc : cos (173/100) < 2*(651/1000)^2-1) :
    arc p q < 173/100 := by
  by_contra! hle
  have he := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (arc_mem p q).2 hle
  have hn : (2*(651/1000))^2 ≤ ‖quaternion p + quaternion q‖^2 :=
    (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr (by linarith only [h])
  rw [norm_add_sq_real,norm_quaternion,norm_quaternion] at hn
  rw [arc_cos,pairing] at he
  linarith only [hc,he,hn]

/-- Cost per unit of area of the trial with three moving temporal
layers. Here c and s are the real and imaginary parts of the rotation. -/
def layerCost (c s : ℝ) :=
  8 * (2*s^2+(2*s*c)^2) + 8*c*(1-(8*c^4-8*c^2+1)) +
  4/3 * (1-(7*s-56*s^3+112*s^5-64*s^7))

theorem layer_trial :
    (2499/2501:ℝ)^2 + (100/2501:ℝ)^2 = 1 ∧
    layerCost (2499/2501) (100/2501) < 114364/100000 ∧
    (1-(4*(2499/2501:ℝ)^3-3*(2499/2501)))/2 < (6/100)^2 := by
  norm_num [layerCost]

theorem layer_trial_gain {a P : ℝ} (ha : 377/100 ≤ a)
    (hp : P ≤ 259281/100000) :
    layerCost (2499/2501) (100/2501) < 972/1000*(a-P) := by
  linarith only [layer_trial.2.1,ha,hp]

/-- The angular dual price for a second square is needed only near
the antipode. Here b is the angle of that second square. -/
theorem layer_gap {a b E Y : ℝ} (h : a ≤ 173/100+b)
    (hl : 62/100*a+3/10*b-1078/1000 ≤ E)
    (hy : 4*Y+402/100*(π-a) ≤ 5158/1000) (ha : a ≤ π) :
    Y+3/1000 ≤ E := by
  linarith only [h,hl,hy,ha,Real.pi_gt_d6]

end SingleLayer


section SixFaces

open MaxwellAveragedBlock StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedPaths

/-- Only one link at the origin differs from the identity. -/
def oneDefect {n : ℕ} (a : SU2) (e : Link 4 n) : SU2 :=
  if e = (0,1) then a else 1

private lemma notAtRoot {n : ℕ} (j : Fin 4) : (step (n:=n) j : Site 4 n) ≠ 0 := by
  intro h
  have hc := congrFun h j
  simp [step] at hc
  have : Fact (1 < n+3) := ⟨by omega⟩
  exact one_ne_zero hc

/-- An outgoing time path sees the exceptional link exactly when
the first spatial bit is zero and the second is one. -/
theorem oneDefect_path {n : ℕ} (a : SU2) (x : Cell 4) :
    path (oneDefect a) ((0,3) : Link 4 n) x =
      if x 0 = 0 ∧ x 1 = 1 then a else 1 := by
  have h₀ : doubleSite (0 : Site 4 n) = 0 := by
    funext j
    simp [doubleSite]
  have h : doubleSite (step (3:Fin 4) : Site 4 n) ≠ 0 := by
    rw [← h₀]
    exact fun e => notAtRoot _ (doubleSite_injective e)
  have hk : doubleSite (step (3:Fin 4) : Site 4 n) + step 0 ≠ 0 := by
    intro he
    have hc := congrFun he 0
    simp [step] at hc
    have : Fact (1 < doubleIndex n+3) := ⟨by omega⟩
    exact one_ne_zero hc
  have hh : x 0 = 0 ∨ x 0 = 1 := by omega
  unfold path connector
  simp only [zero_add]
  rcases hh with hh|hh <;> by_cases hj : x 1 = 1 <;> by_cases hl : x 2 = 1 <;>
    by_cases hm : x 3 = 1 <;>
    simp [-doubleSite_step,directions,hh,hj,hl,hm,walk,oneDefect,h₀,notAtRoot,h,hk]

/-- At the antipodal defect the actual last temporal mean at the
origin is one half. This calculation uses the ordered connectors. -/
theorem oneDefect_mean {n : ℕ} (a : SU2) (ha : quaternion a = -1) :
    mean (oneDefect a) ((0,3) : Link 4 n) = (1/2:ℝ) • (1:ℍ) := by
  have hh : (univ.filter (fun x : Cell 4 => x 0 = 0 ∧ x 1 = 1)).card = 4 := by
    decide
  have hq (x : Cell 4) : quaternion (path (oneDefect a) ((0,3) : Link 4 n) x) =
      (1:ℍ) - (if x 0 = 0 ∧ x 1 = 1 then 2 else 0) := by
    rw [oneDefect_path]
    split <;> simp [ha,quaternion_one]
    norm_num
  rw [mean]
  simp_rw [hq]
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,hh,card_univ,
    show Fintype.card (Cell 4) = 16 by simp [Cell]]
  rw [show (2:ℍ) = 1 + 1 by norm_num]
  module

/-- Six incident plaquettes suffice for strict competition at .989.
Here the energy bound is furnished by an integer upper certificate. -/
theorem six_gain (y : Fin 6 → ℝ)
    (hy : ∀ i, 377/100-259281/100000 ≤ y i)
    {E : ℝ} (he : E ≤ 6982/1000) :
    E + 3/1000 < 989/1000*∑ i, y i := by
  have hs := sum_le_sum (s:=univ) (fun i _ => hy i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  push_cast at hs
  linarith only [hs,he]

end SixFaces

end Mettapedia.QuantumTheory.YangMills.WilsonCubeCompetition
