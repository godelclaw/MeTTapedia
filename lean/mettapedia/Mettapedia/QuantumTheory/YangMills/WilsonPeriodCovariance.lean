import Mettapedia.QuantumTheory.YangMills.SU2WilsonCoordinates
import Mettapedia.ProbabilityTheory.Moments.Gaussian
import Mathlib.Analysis.PSeries

/-!
# Shifted curvature squares and the common four-dimensional direction

The first calculation allows arbitrary correlations between colors.
The second uses probability Haar on the unit quaternions for the spatial
direction in the normal coordinates of the period integral. This direction
is distinct from the color axis. The passage to the limiting normal
coordinates is an analytic estimate.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonPeriodCovariance

open _root_.ProbabilityTheory GaussianMoments

section Shifted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]
    {ι κ : Type*} [Fintype ι] [Fintype κ]

def square (P : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (x : E) :=
  (1 / 2 : ℝ) * ∑ i, (P i x + b i)^2

/-- Two arbitrary vector tests on the same Gaussian, with shifts. -/
theorem square_covariance (P : ι → E →L[ℝ] ℝ) (Q : κ → E →L[ℝ] ℝ)
    (b : ι → ℝ) (d : κ → ℝ) (hp : ∀ i, ∫ x, P i x ∂μ = 0)
    (hq : ∀ j, ∫ x, Q j x ∂μ = 0) :
    covariance (square P b) (square Q d) μ =
      (1 / 2 : ℝ) * ∑ i, ∑ j, covariance (P i) (Q j) μ ^ 2 +
      ∑ i, ∑ j, b i * d j * covariance (P i) (Q j) μ := by
  unfold square
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_fun_sum_fun_sum (fun i => memLp_shift_sq (μ := μ) (P i) (b i))
      (fun j => memLp_shift_sq (Q j) (d j))]
  simp_rw [fun i j => covariance_shift_sq (P i) (Q j) (b i) (d j) (hp i) (hq j)]
  simp only [sum_add_distrib, ← mul_sum, mul_assoc]
  ring

end Shifted

open SU2WilsonBlockPilot SU2WilsonCoordinates

/-- Coordinates of a uniform spatial direction in four dimensions. -/
def coord (i : Fin 4) (q : SU2) : ℝ :=
  ![(quaternion q).re, (quaternion q).imI, (quaternion q).imJ, (quaternion q).imK] i

@[fun_prop] lemma continuous_coord (i : Fin 4) : Continuous (coord i) := by
  let L : ℍ →ₗ[ℝ] ℝ :=
    { toFun := fun q => ![q.re, q.imI, q.imJ, q.imK] i
      map_add' := by
        intro a b
        fin_cases i <;> simp [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add]
      map_smul' := by
        intro a b
        fin_cases i <;> simp [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul] }
  exact L.continuous_of_finiteDimensional.comp continuous_quaternion

theorem unit (q : SU2) : ∑ i, coord i q ^ 2 = 1 := by
  have he := normSq_quaternion q
  rw [Quaternion.normSq_def'] at he
  simp [Fin.sum_univ_four, coord]
  nlinarith

def axis (i : Fin 4) : ℍ :=
  ![⟨1,0,0,0⟩, ⟨0,-1,0,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,0,-1⟩] i

lemma axis_proj (i : Fin 4) (q : SU2) :
    (axis i * quaternion q).re = coord i q := by
  rw [Quaternion.re_mul]
  fin_cases i <;> simp [axis, coord]

lemma axis_normSq (i : Fin 4) : Quaternion.normSq (axis i) = 1 := by
  rw [Quaternion.normSq_def']
  fin_cases i <;> simp [axis]

lemma sum_normSq (i j : Fin 4) (h : i ≠ j) :
    Quaternion.normSq (axis i + axis j) = 2 ∧ Quaternion.normSq (axis i - axis j) = 2 := by
  rw [Quaternion.normSq_def', Quaternion.normSq_def', Quaternion.re_add,
    Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_sub,
    Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub]
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | (simp [axis]; norm_num)

def radialMoment (m : ℕ) : ℝ := ∫ q : SU2, (quaternion q).re^(2*m)

/-- Even moments of all projections by invariance of the Haar law. -/
theorem projected (a : ℍ) (ha : Quaternion.normSq a ≠ 0) (m : ℕ) :
    (∫ q, (a * quaternion q).re^(2*m)) = (Quaternion.normSq a)^m * radialMoment m := by
  have hn : ‖a‖ ≠ 0 := by
    intro he
    exact ha (by rw [Quaternion.normSq_eq_norm_mul_self, he, zero_mul])
  let b := ‖a‖⁻¹ • a
  have hb : ‖b‖ = 1 := by unfold b; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  let r : SU2 := ⟨matrix b, matrix_mem b hb⟩
  have hr : quaternion r = b := matrix_injective (matrix_quaternion r)
  have he (q : SU2) : (a * quaternion q).re = ‖a‖ * (quaternion (r * q)).re := by
    rw [quaternion_mul, hr]
    change _ = ‖a‖ * ((‖a‖⁻¹ • a) * quaternion q).re
    rw [smul_mul_assoc, Quaternion.re_smul, smul_eq_mul, mul_inv_cancel_left₀ hn]
  simp_rw [he, mul_pow]
  rw [integral_const_mul,
    integral_mul_left_eq_self (fun q : SU2 => (quaternion q).re^(2*m)),
    pow_mul, sq ‖a‖, ← Quaternion.normSq_eq_norm_mul_self]
  rfl

theorem axial (i : Fin 4) (m : ℕ) :
    (∫ q, coord i q ^ (2*m)) = radialMoment m := by
  have ht := projected (axis i) (by simp [axis_normSq]) m
  simpa only [axis_proj, axis_normSq, one_pow, one_mul] using ht

private lemma integrable_cont {f : SU2 → ℝ} (hf : Continuous f) :
    Integrable f volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma polarization (i j : Fin 4) (h : i ≠ j) :
    (∫ q, coord i q ^ 2 * coord j q ^ 2) = radialMoment 2 / 3 := by
  have hn := sum_normSq i j h
  have hp := projected (axis i + axis j) (by rw [hn.1]; norm_num) 2
  have hm := projected (axis i - axis j) (by rw [hn.2]; norm_num) 2
  simp only [add_mul, Quaternion.re_add, axis_proj, hn.1] at hp
  simp only [sub_mul, Quaternion.re_sub, axis_proj, hn.2] at hm
  have he (q : SU2) :
      coord i q ^ 2 * coord j q ^ 2 =
        (((coord i q + coord j q)^4 + (coord i q - coord j q)^4) -
         2 * (coord i q ^ 4 + coord j q ^ 4)) / 12 := by ring
  have hi : (∫ q, coord i q ^ 4) = radialMoment 2 := axial i 2
  have hj : (∫ q, coord j q ^ 4) = radialMoment 2 := axial j 2
  change (∫ q, (coord i q + coord j q)^4) = (2:ℝ)^2 * radialMoment 2 at hp
  change (∫ q, (coord i q - coord j q)^4) = (2:ℝ)^2 * radialMoment 2 at hm
  simp_rw [he]
  rw [integral_div, integral_sub (integrable_cont (by fun_prop)) (integrable_cont (by fun_prop)),
    integral_add (integrable_cont (by fun_prop)) (integrable_cont (by fun_prop)), hp, hm,
    integral_const_mul, integral_add (integrable_cont (by fun_prop)) (integrable_cont (by fun_prop)),
    hi, hj]
  ring

theorem coord_second (i : Fin 4) : (∫ q, coord i q ^ 2) = 1 / 4 := by
  have he : (∫ q : SU2, ∑ j, coord j q ^ 2) = 1 := by simp [unit]
  have hs (j : Fin 4) : (∫ q, coord j q ^ 2) = radialMoment 1 := axial j 1
  rw [integral_finsetSum _ (fun j _ => integrable_cont (by fun_prop))] at he
  simp only [hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at he
  rw [hs]
  linarith

theorem coord_fourth (i j : Fin 4) :
    (∫ q, coord i q ^ 2 * coord j q ^ 2) = if i = j then 1 / 8 else 1 / 24 := by
  have he : (∫ q, ∑ k, coord i q ^ 2 * coord k q ^ 2) = 1 / 4 := by
    simpa only [← mul_sum, unit, mul_one] using coord_second i
  have hs (k : Fin 4) : (∫ q, coord i q ^ 2 * coord k q ^ 2) =
      (if k = i then 2 * radialMoment 2 / 3 else 0) + radialMoment 2 / 3 := by
    by_cases h : i = k
    · subst k
      have h4 (x : ℝ) : x^2 * x^2 = x^(2*2) := by ring
      simp_rw [h4, axial i 2, ite_true]
      ring
    · simp [polarization i k h, Ne.symm h]
  rw [integral_finsetSum _ (fun k _ => integrable_cont (by fun_prop))] at he
  simp [hs, sum_add_distrib] at he
  rw [hs, show radialMoment 2 = 1 / 8 by linarith]
  by_cases h : i = j
  · subst i; norm_num
  · norm_num [h, Ne.symm h]

theorem mixed_second (i j : Fin 4) (h : i ≠ j) :
    (∫ q, coord i q * coord j q) = 0 := by
  have hn := sum_normSq i j h
  have hp := projected (axis i + axis j) (by rw [hn.1]; norm_num) 1
  have hm := projected (axis i - axis j) (by rw [hn.2]; norm_num) 1
  simp only [add_mul, Quaternion.re_add, axis_proj, hn.1] at hp
  simp only [sub_mul, Quaternion.re_sub, axis_proj, hn.2] at hm
  have he (q : SU2) : coord i q * coord j q =
      ((coord i q + coord j q)^(2*1) - (coord i q - coord j q)^(2*1)) / 4 := by ring
  simp_rw [he]
  rw [integral_div, integral_sub (integrable_cont (by fun_prop)) (integrable_cont (by fun_prop)),
    hp, hm, sub_self, zero_div]

/-- Squared length of the spatial vector paired with each normal row. -/
def width (i j : Fin 4) (q : SU2) := coord i q ^ 2 + coord j q ^ 2

/-- Scalar product of the two vectors vᵢ eⱼ - vⱼ eᵢ. -/
def overlap (i j k l : Fin 4) (q : SU2) : ℝ :=
  (if j = l then coord i q * coord k q else 0) -
  (if j = k then coord i q * coord l q else 0) -
  (if i = l then coord j q * coord k q else 0) +
  (if i = k then coord j q * coord l q else 0)

theorem mean_width (i j : Fin 4) : (∫ q, width i j q) = 1 / 2 := by
  unfold width
  rw [integral_add (integrable_cont (by fun_prop)) (integrable_cont (by fun_prop)),
    coord_second, coord_second]
  norm_num

theorem width_product (i j k l : Fin 4) :
    (∫ q, width i j q * width k l q) =
      (if i = k then (1:ℝ)/8 else 1/24) + (if i = l then 1/8 else 1/24) +
      ((if j = k then 1/8 else 1/24) + (if j = l then 1/8 else 1/24)) := by
  unfold width
  simp only [add_mul, mul_add]
  rw [integral_add (integrable_cont (by fun_prop)) (integrable_cont (by fun_prop)),
    integral_add (integrable_cont (by fun_prop)) (integrable_cont (by fun_prop)),
    integral_add (integrable_cont (by fun_prop)) (integrable_cont (by fun_prop))]
  simp only [coord_fourth]
  ring

/-- After integration of the two Gaussian normal rows. The first
integral is the conditional covariance and the remaining difference
is the covariance of their conditional means. -/
def period (i j k l : Fin 4) :=
  (∫ q, overlap i j k l q ^ 2) + (∫ q, width i j q * width k l q) -
    (∫ q, width i j q) * (∫ q, width k l q)

/-- Same planes, one common axis and disjoint planes are represented
in a common order of their axes. Reversing a plane negates the overlap. -/
theorem period_same (i j : Fin 4) (h : i ≠ j) :
    period i j i j = 5 / 12 ∧ 2 * (∫ q, overlap i j i j q) = 1 := by
  have he (q : SU2) : overlap i j i j q = width i j q := by
    simp [overlap, width, h, Ne.symm h, sq]
  unfold period
  simp_rw [he, sq (width i j _), width_product, mean_width]
  norm_num [h, Ne.symm h]

theorem period_adjacent (i j k : Fin 4) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    period i j i k = 1 / 24 ∧ 2 * (∫ q, overlap i j i k q) = 0 := by
  have he (q : SU2) : overlap i j i k q = coord j q * coord k q := by
    simp [overlap, Ne.symm a, b, c]
  unfold period
  simp_rw [he, mul_pow, coord_fourth, width_product, mean_width, mixed_second j k c]
  norm_num [Ne.symm a, b, c]

theorem period_disjoint (i j k l : Fin 4) (a : i ≠ k) (b : i ≠ l)
    (c : j ≠ k) (d : j ≠ l) :
    period i j k l = -1 / 12 ∧ 2 * (∫ q, overlap i j k l q) = 0 := by
  have he (q : SU2) : overlap i j k l q = 0 := by simp [overlap, a, b, c, d]
  unfold period
  simp_rw [he, width_product, mean_width]
  norm_num [a, b, c, d]

section Spatial

open StrongCouplingCrossing

def powerSum (a : ℝ) := ∑' k : ℤ, ((k.natAbs : ℝ) + 1)^a

lemma sum_coordinate (n : ℕ) {a : ℝ} (ha : a < -1) (x : ZMod (n+3)) :
    ∑ y : ZMod (n+3), (‖coordinateCircle n (y-x)‖ + 1)^a ≤ powerSum a := by
  let f (z : ℤ) := ((z.natAbs : ℝ) + 1)^a
  have hn := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr ha)
  have h₁ : Summable (fun k : ℕ => f k) := by simpa [f] using hn
  have h₂ : Summable (fun k : ℕ => f (-(k : ℤ))) := by simpa [f] using hn
  have ht := h₁.of_nat_of_neg (f := f) h₂
  have hu : ∑ z : ZMod (n+3), f z.valMinAbs ≤ powerSum a := by
    rw [← sum_image (fun _ _ _ _ h => ZMod.injective_valMinAbs h)]
    exact ht.sum_le_tsum _ (fun _ _ => by unfold f; positivity)
  have he := (Equiv.subRight x).sum_comp (fun z : ZMod (n+3) => (‖coordinateCircle n z‖ + 1)^a)
  change (∑ z : ZMod (n+3), (‖coordinateCircle n (z-x)‖ + 1)^a) = _ at he
  rw [he]
  simpa only [f, norm_coordinateCircle_eq] using hu

variable {n : ℕ}

def radius (p q : Plaquette 4 n) := dist (linkAt p 0) (linkAt q 0) + 1

lemma radius_pos (p q : Plaquette 4 n) : 0 < radius p q := by
  unfold radius
  positivity

lemma factor_radius (p q : Plaquette 4 n) {a : ℝ} (ha : a < -1) :
    radius p q ^ (a * 4) ≤
      ∏ i, (‖coordinateCircle n (q.1 i - p.1 i)‖ + 1)^a := by
  have hr := radius_pos p q
  calc
    _ = ∏ _i : Fin 4, radius p q ^ a := by
      rw [prod_const, card_univ, Fintype.card_fin, ← Real.rpow_mul_natCast hr.le]
      norm_num
    _ ≤ _ := by
      apply prod_le_prod
      · intro _ _; positivity
      intro i _
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
      have hd := dist_le_pi_dist (position (linkAt q 0)) (position (linkAt p 0)) i
      rw [dist_comm (position _), dist_eq_norm] at hd
      unfold radius
      apply add_le_add_left
      rw [dist_link_eq, map_sub]
      exact hd

def rowConstant (s : ℝ) := 6 * powerSum ((s-8)/4) ^ 4

/-- All six planes and all periodic separations, including contacts.
The constant is independent of the output side. -/
theorem weighted_row (p : Plaquette 4 n) {s C : ℝ} (hs : s < 4) (hC : 0 ≤ C)
    (f : Plaquette 4 n → ℝ) (hf : ∀ q, |f q| ≤ C / radius p q ^ 8) :
    ∑ q, radius p q ^ s * |f q| ≤ C * rowConstant s := by
  let a := (s-8)/4
  have ha : a < -1 := by unfold a; linarith
  let w (i : Fin 4) (y : ZMod (n+3)) := (‖coordinateCircle n (y - p.1 i)‖ + 1)^a
  have hw (i : Fin 4) (y : ZMod (n+3)) : 0 ≤ w i y := by unfold w; positivity
  calc
    _ ≤ ∑ q : Plaquette 4 n, C * ∏ i, w i (q.1 i) := by
      apply sum_le_sum
      intro q _
      have hr := radius_pos p q
      calc
        _ ≤ radius p q ^ s * (C / radius p q ^ 8) :=
          mul_le_mul_of_nonneg_left (hf q) (by positivity)
        _ = C * radius p q ^ (a*4) := by
          rw [show a*4 = s-((8:ℕ):ℝ) by unfold a; norm_num,
            Real.rpow_sub_natCast hr.ne']
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (factor_radius p q ha) hC
    _ ≤ _ := by
      rw [← mul_sum, Fintype.sum_prod_type]
      have hcard : Fintype.card (Plane 4) = 6 := by decide
      simp only [sum_const, card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat]
      rw [← mul_sum, ← Fintype.prod_sum w]
      apply mul_le_mul_of_nonneg_left _ hC
      unfold rowConstant
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      change (∏ i : Fin 4, ∑ z, w i z) ≤ powerSum a ^ 4
      rw [show powerSum a ^ 4 = ∏ _ : Fin 4, powerSum a by simp]
      exact prod_le_prod (fun i _ => sum_nonneg (fun z _ => hw i z))
        (fun i _ => sum_coordinate n ha (p.1 i))

/-- If the joint-to-product ratios stay above a common floor, the
difference of log remainders gains a second small factor. -/
theorem log_difference {x y m : ℝ} (hm : 0 < m) (hx : m ≤ 1 + x) (hy : m ≤ 1 + y) :
    |(Real.log (1+x) - x) - (Real.log (1+y) - y)| ≤
      |x-y| * (|x|+|y|) / m := by
  have up {u v : ℝ} (hu : m ≤ 1 + u) (hv : m ≤ 1 + v) :
      Real.log (1+u) - u - (Real.log (1+v) - v) ≤ |u-v| * (|u|+|v|) / m := by
    have hu' := hm.trans_le hu
    have hv' := hm.trans_le hv
    have hl := Real.log_le_sub_one_of_pos (div_pos hu' hv')
    rw [Real.log_div hu'.ne' hv'.ne'] at hl
    calc
      _ ≤ (1+u)/(1+v) - 1 - (u-v) := by linarith
      _ = -((u-v)*v) / (1+v) := by field_simp; ring
      _ ≤ _ := by
        apply div_le_div₀ (by positivity) _ hm hv
        calc
          _ ≤ |(u-v)*v| := neg_le_abs _
          _ = |u-v| * |v| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)
  apply abs_le.mpr
  refine ⟨?_, up hx hy⟩
  have h := up hy hx
  rw [abs_sub_comm y x, add_comm |y| |x|] at h
  linarith

/-- Linear predictions a and b are subtracted before comparing the
logarithms. The two density ratios are 1+x and 1+y. -/
theorem extracted_log {x y a b r m B δ : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hx : m ≤ 1 + x) (hy : m ≤ 1 + y) (hsize : |x| + |y| ≤ B / r^4)
    (hfirst : |x-y| ≤ δ / r^4)
    (hsecond : |(x-a)-(y-b)| ≤ δ / r^8) :
    |(Real.log (1+x)-a) - (Real.log (1+y)-b)| ≤ (δ * (1+B/m)) / r^8 := by
  calc
    _ = |((Real.log (1+x)-x) - (Real.log (1+y)-y)) + ((x-a)-(y-b))| := by
      congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ (δ / r^4) * (B / r^4) / m + δ / r^8 := by
      apply add_le_add _ hsecond
      apply (log_difference hm hx hy).trans
      exact div_le_div_of_nonneg_right
        (mul_le_mul hfirst hsize (by positivity) ((abs_nonneg _).trans hfirst)) hm.le
    _ = _ := by field_simp; ring

theorem extracted_row (p : Plaquette 4 n) {s m B δ : ℝ} (hs : s < 4)
    (hm : 0 < m) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (x y a b : Plaquette 4 n → ℝ)
    (hx : ∀ q, m ≤ 1 + x q) (hy : ∀ q, m ≤ 1 + y q)
    (hsize : ∀ q, |x q| + |y q| ≤ B / radius p q ^ 4)
    (hfirst : ∀ q, |x q - y q| ≤ δ / radius p q ^ 4)
    (hsecond : ∀ q, |(x q - a q) - (y q - b q)| ≤ δ / radius p q ^ 8) :
    ∑ q, radius p q ^ s * |(Real.log (1+x q)-a q) - (Real.log (1+y q)-b q)| ≤
      δ * (1+B/m) * rowConstant s :=
  weighted_row p hs (by positivity) _ (fun q =>
    extracted_log (radius_pos p q) hm (hx q) (hy q) (hsize q) (hfirst q) (hsecond q))

end Spatial

end Mettapedia.QuantumTheory.YangMills.WilsonPeriodCovariance
