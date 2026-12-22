import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLinearization
import Mettapedia.QuantumTheory.YangMills.SU2WilsonRadialSupport

/-!
# Paired rotations in an averaged Wilson row

The output rotates through an angle x and the chosen summand through
an angle y in the same frame. Keeping the difference of the two angles
before taking absolute values retains the gain in the precision. The
loss due to incomplete alignment absorbs the change of radial slope.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped Real

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAngularPrice

open SU2WilsonAveragedHessian (radialMean radialMean_le_one)
open SU2WilsonAveragedNormalizer (radialMean_scale)
open SU2WilsonAveragedThermalResponse (radialMean_nonneg)
open SU2WilsonCouplingOrder (coefficient_le_three_halves)

variable {s p r x y : ℝ}

def cost (x : ℝ) := 1 - Real.cos x

lemma nonneg (x : ℝ) : 0 ≤ cost x := sub_nonneg.mpr (Real.cos_le_one _)

lemma upper (x : ℝ) : cost x ≤ x^2/2 := by
  unfold cost
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

private lemma lower (hx : 0 ≤ x) (hu : x ≤ π) : x^2/8 ≤ cost x := by
  have hp := Real.pi_pos
  have h4 := Real.pi_le_four
  have h : (1:ℝ)/8 ≤ 2/π^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  unfold cost
  linarith [Real.cos_le_one_sub_mul_cos_sq (show |x| ≤ π by rwa [abs_of_nonneg hx]),
    mul_le_mul_of_nonneg_right h (sq_nonneg x)]

private lemma residual (hy : 0 ≤ y) (hu : y ≤ x) :
    y^2/2 - cost y ≤ x^2/2 - cost x := by
  let f (z : ℝ) := z^2/2 - cost z
  have hd (z : ℝ) : HasDerivAt f (z-Real.sin z) z := by
    convert! (((hasDerivAt_id' z).pow 2).div_const 2).sub
      ((Real.hasDerivAt_cos z).const_sub 1) using 1
    norm_num
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun z _ => (hd z).continuousAt.continuousWithinAt)
    (fun z _ => (hd z).differentiableAt.differentiableWithinAt) ?_
    (mem_Ici.mpr hy) (mem_Ici.mpr (hy.trans hu)) hu
  intro z hz
  rw [(hd z).deriv]
  exact sub_nonneg.mpr (Real.sin_le (interior_subset hz))

lemma rotation_price (hp : 0 ≤ p) (hu : p ≤ 1) (hy : 0 ≤ y) (h : y ≤ x) :
    2 * ((1-p)*cost x + p*cost (x-y) - p*(1-p)*cost y) ≤ (x-p*y)^2 := by
  have ha := mul_le_mul_of_nonneg_left (upper (x-y)) hp
  have hb := mul_le_mul_of_nonneg_left (residual hy h) (sub_nonneg.mpr hu)
  have hc := mul_nonneg (sq_nonneg (1-p)) (sub_nonneg.mpr (upper y))
  linarith only [ha,hb,hc]

lemma losses (hx : x ≤ π) (hy : 0 ≤ y) (h : 4*y ≤ x) :
    cost (x-y) ≤ cost x ∧ 2*cost y ≤ cost (x-y) := by
  have hz : 0 ≤ x-y := by linarith
  have hzx : x-y ≤ x := sub_le_self _ hy
  refine ⟨sub_le_sub_left (Real.cos_le_cos_of_nonneg_of_le_pi hz hx hzx) _, ?_⟩
  nlinarith [upper y,lower hz (hzx.trans hx),mul_nonneg (show 0 ≤ x-4*y by linarith)
    (show 0 ≤ x+2*y by linarith)]

lemma radial_price (hs : 0 ≤ s) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hr : 3/4 ≤ r) (ht : r ≤ 1) {z : ℝ} (hz : p*(1-p)-(1-r^2)/2 ≤ z) :
    -(s * radialMean s r / r) * z ≤ s*((1-r^2)-p*(1-p)) + 2*p := by
  have hr0 : 0 < r := by linarith
  have hA := radialMean_nonneg hs hr0.le
  have hA1 := radialMean_le_one s r
  have he := coefficient_le_three_halves (mul_nonneg hs hr0.le)
  change s*r*(1-radialMean (s*r) 1) ≤ _ at he
  rw [← radialMean_scale] at he
  have h1 : s*(1-radialMean s r) ≤ 2 := by
    apply le_of_mul_le_mul_left _ hr0
    linarith
  have h2 : s*radialMean s r ≤ s*radialMean s r / r := by
    rw [le_div_iff₀ hr0]
    exact mul_le_of_le_one_right (mul_nonneg hs hA) ht
  have h3 : s*radialMean s r / r ≤ 2*s := by
    rw [div_le_iff₀ hr0]
    nlinarith
  have h4 : 0 ≤ 1-r^2 := by nlinarith
  have ha := mul_le_mul_of_nonneg_left hz (div_nonneg (mul_nonneg hs hA) hr0.le)
  have hb := mul_le_mul_of_nonneg_right h3 h4
  have hc := mul_le_mul_of_nonneg_right
    (show s-s*radialMean s r / r ≤ 2 by linarith) (mul_nonneg hp (sub_nonneg.mpr hu))
  linarith only [ha,hb,hc,sq_nonneg p]

lemma paired_price {a b c : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hx : x ≤ π) (hy : 0 ≤ y) (h : 4*y ≤ x) (ht : 0 ≤ r) (hr : r ≤ 1)
    (ha : a ≤ 1-p) (hb : a+b ≤ r) (hc : c ≤ s*((1-r^2)-p*(1-p))+2*p) :
    2*s*(cost x*a+cost (x-y)*b) + 2*cost y*c ≤
      s*(x-p*y)^2 + 2*p*y^2 := by
  obtain ⟨hl,hm⟩ := losses hx hy h
  have hd : 0 ≤ 1-r^2 := by nlinarith
  have he : a+b ≤ 1-(1-r^2)/2 := by nlinarith [sq_nonneg (r-1)]
  have he' : cost x*a + cost (x-y)*b + cost y*(1-r^2) ≤ (1-p)*cost x+p*cost (x-y) := by
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_left he (nonneg (x-y)),mul_le_mul_of_nonneg_right hm hd]
  have hq := rotation_price hp hu hy (show y ≤ x by linarith)
  have ht' := mul_le_mul_of_nonneg_left hc (nonneg y)
  linarith only [mul_le_mul_of_nonneg_left he' hs,
    mul_le_mul_of_nonneg_left hq hs,ht',mul_le_mul_of_nonneg_left (upper y) hp]

open SU2WilsonBlockPilot (SU2)
open SU2WilsonAveragedKernel SU2WilsonCoordinates
open SU2WilsonAveragedLinearization (quaternion_inv_star)
open scoped Quaternion RealInnerProductSpace

theorem exp_add (A : Vector) (x y : ℝ) :
    expChart (x • A) * expChart (y • A) = expChart ((x+y) • A) := by
  let : NormedAlgebra ℚ ℍ := NormedAlgebra.restrictScalars ℚ ℝ ℍ
  apply quaternion_injective
  simp only [quaternion_mul, quaternion_expChart, add_smul, map_add, map_smul]
  have hc : Commute (x • imaginary A) (y • imaginary A) := by
    unfold Commute SemiconjBy
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm x y]
  exact (NormedSpace.exp_add_of_commute hc).symm

lemma relative (A : Vector) (a : ℝ) :
    (expChart (a • A))⁻¹ * expChart A = expChart ((1-a) • A) ∧
    expChart (a • A) * (expChart A)⁻¹ = (expChart ((1-a) • A))⁻¹ := by
  constructor
  · rw [inv_mul_eq_iff_eq_mul,exp_add,add_sub_cancel,one_smul]
  · apply inv_injective
    rw [mul_inv_rev,inv_inv,inv_inv,mul_inv_eq_iff_eq_mul,exp_add,sub_add_cancel,one_smul]

private lemma together (g v : SU2) :
    quaternion (g*v) + quaternion (g⁻¹*v) =
      (2 * SU2WilsonBlockIntegration.Thermal.scalar g) • quaternion v := by
  have he : quaternion g + quaternion g⁻¹ = (2 * (quaternion g).re) • (1 : ℍ) := by
    rw [quaternion_inv_star]
    ext <;> simp [two_mul]
  rw [scalar_eq_quaternion_re,quaternion_mul,quaternion_mul,← add_mul,he,smul_mul_assoc,one_mul]

private lemma together_pairing (A : Vector) (v : SU2) (q : ℍ) :
    pairing (expChart A*v) q + pairing ((expChart A)⁻¹*v) q =
      2 * Real.cos ‖A‖ * pairing v q := by
  rw [pairing,pairing,pairing,← inner_add_left,together,scalar_expChart,real_inner_smul_left]

private lemma move (v u h : SU2) :
    pairing v (quaternion (h*u)) = pairing (h⁻¹*v) (quaternion u) := by
  simpa only [frame_quaternion,inv_one,mul_one,mul_inv_cancel_left] using
    pairing_frame h 1 (h⁻¹*v) (quaternion u)

def mean (q : ℍ) (p : ℝ) (u : SU2) := q + p • quaternion u

private lemma mean_norm (q : ℍ) (hp : 0 ≤ p) (u : SU2) :
    ‖mean q p u‖^2 = ‖q‖^2 + p^2 + 2*p*pairing u q := by
  simp only [mean,norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp,
    norm_quaternion,mul_one,real_inner_smul_right,real_inner_comm q (quaternion u),pairing]
  ring

private lemma mean_pairing (q : ℍ) (u v : SU2) :
    pairing v (mean q p u) = pairing v q + p*pairing v (quaternion u) := by
  rw [pairing,mean,inner_add_right,real_inner_smul_right]
  rfl

private lemma angle_pairing (q : ℍ) (u v : SU2) (A : Vector) {a : ℝ} (ha : a ≤ 1) :
    let g := expChart A
    let h := expChart (a • A)
    2*pairing v (mean q p u) - pairing (g*v) (mean q p (h*u)) -
        pairing (g⁻¹*v) (mean q p (h⁻¹*u)) =
      2*(cost ‖A‖*pairing v q + cost (‖A‖-a*‖A‖)*(p*pairing v (quaternion u))) := by
  dsimp only
  have hm := together_pairing ((1-a) • A) v (quaternion u)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ha),sub_mul,one_mul] at hm
  obtain ⟨hb,hc⟩ := relative A a
  rw [mean_pairing,mean_pairing,mean_pairing,move (expChart A*v),move ((expChart A)⁻¹*v),
    inv_inv,← mul_assoc,← mul_assoc,hb,hc]
  unfold cost
  linear_combination -(together_pairing A v q) - p * hm

private lemma normalizer (hs : 0 ≤ s) (hp : 0 ≤ p) (q : ℍ) (u : SU2)
    (hr : 0 < ‖mean q p u‖) (A : Vector) :
    let r := ‖mean q p u‖
    let h := expChart A
    Real.log (Z s (mean q p (h*u))) + Real.log (Z s (mean q p (h⁻¹*u))) -
        2*Real.log (Z s (mean q p u)) ≤
      2*cost ‖A‖*(-(s*radialMean s r / r)*(p*pairing u q)) := by
  dsimp only
  have he :
      ‖mean q p (expChart A*u)‖^2 + ‖mean q p ((expChart A)⁻¹*u)‖^2 -
      2*‖mean q p u‖^2 = -(4*p*cost ‖A‖*pairing u q) := by
    rw [mean_norm q hp,mean_norm q hp,mean_norm q hp]
    unfold cost
    linear_combination 2*p*together_pairing A u q
  have h1 := SU2WilsonRadialSupport.support hs hr (mean q p (expChart A*u))
  have h2 := SU2WilsonRadialSupport.support hs hr (mean q p ((expChart A)⁻¹*u))
  convert! (add_le_add h1 h2) using 1
  · ring
  · rw [← mul_add, show ∀ a b r : ℝ, a-r+(b-r) = a+b-2*r by intros;ring,he]
    ring

private lemma log_kernel (s : ℝ) (q : ℍ) (v : SU2) :
    Real.log (rho s q v) = s * pairing v q - Real.log (Z s q) := by
  rw [rho,Real.log_div (weight_pos ..).ne' (Z_pos ..).ne',weight,ContinuousMap.coe_mk,Real.log_exp]

private lemma radius (hp : 0 ≤ p) (q : ℍ) (u : SU2) :
    ‖q‖ - p ≤ ‖mean q p u‖ ∧ ‖mean q p u‖ ≤ ‖q‖ + p := by
  have he : ‖p • quaternion u‖ = p := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hp,norm_quaternion,mul_one]
  unfold mean
  have ht := norm_sub_le (q+p • quaternion u) (p • quaternion u)
  rw [add_sub_cancel_right,he] at ht
  exact ⟨by linarith, by linarith [norm_add_le q (p • quaternion u)]⟩

private lemma strong (hs : 0 ≤ s) (hp : 0 ≤ p) (hu : p ≤ 1/12)
    {q : ℍ} (hq : ‖q‖ ≤ 1-p) (u v : SU2) (hr : 3/4 ≤ ‖mean q p u‖)
    {A : Vector} (hA : ‖A‖ ≤ π) {a : ℝ} (ha : 0 ≤ a) (hap : a ≤ p) :
    let g := expChart A
    let h := expChart (a • A)
    2*Real.log (rho s (mean q p u) v) -
        Real.log (rho s (mean q p (h*u)) (g*v)) -
        Real.log (rho s (mean q p (h⁻¹*u)) (g⁻¹*v)) ≤
      (s*(1-p*a)^2 + 2*p*a^2)*‖A‖^2 := by
  have ht : ‖mean q p u‖ ≤ 1 := by linarith [(radius hp q u).2]
  have hz : p*(1-p)-(1-‖mean q p u‖^2)/2 ≤ p*pairing u q := by
    rw [mean_norm q hp]
    nlinarith [norm_nonneg q]
  have hc := radial_price hs hp (by linarith) hr ht hz
  have hb : pairing v q + p*pairing v (quaternion u) ≤ ‖mean q p u‖ := by
    rw [← mean_pairing]
    exact (le_abs_self _).trans (abs_pairing_le ..)
  have he := paired_price hs hp (by linarith) hA (mul_nonneg ha (norm_nonneg A))
    (by nlinarith [norm_nonneg A]) (norm_nonneg _) ht
    ((le_abs_self _).trans ((abs_pairing_le v _).trans hq)) hb hc
  have hn := normalizer hs hp q u (by linarith) (a • A)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha] at hn
  dsimp only
  rw [log_kernel,log_kernel,log_kernel]
  have hm := angle_pairing (p := p) q u v A (show a ≤ 1 by linarith)
  dsimp only at hm
  linarith only [he,hn,congrArg (s * ·) hm]

def lift (p a : ℝ) (A : Vector) (q : ℍ) : SU2 :=
  if ‖q‖ ≤ 1-2*p then 1 else expChart (a • A)

/-- A finite symmetric variation at arbitrary incoming and outgoing
values. The multiplier on the summand depends only on the complementary
mean. The bound includes the complete kernel normalization. -/
theorem row (hs : 0 ≤ s) (hp : 0 ≤ p) (hu : p ≤ 1/12)
    {q : ℍ} (hq : ‖q‖ ≤ 1-p) (u v : SU2)
    {A : Vector} (hA : ‖A‖ ≤ π) {a : ℝ} (ha : 0 ≤ a) (hap : a ≤ p) :
    let g := expChart A
    let h := lift p a A q
    2*Real.log (rho s (mean q p u) v) -
        Real.log (rho s (mean q p (h*u)) (g*v)) -
        Real.log (rho s (mean q p (h⁻¹*u)) (g⁻¹*v)) ≤
      (s*(1-p*a)^2 + 2*p*a^2)*‖A‖^2 := by
  by_cases hb : ‖q‖ ≤ 1-2*p
  · have hm := together_pairing A v (mean q p u)
    have hc : pairing v (mean q p u) ≤ 1-p :=
      (le_abs_self _).trans ((abs_pairing_le ..).trans (by linarith [(radius hp q u).2]))
    have hl : 1-p ≤ (1-p*a)^2 := by
      nlinarith [sq_nonneg (p*a)]
    have he : 2*s*cost ‖A‖*pairing v (mean q p u) ≤ s*(1-p*a)^2 * ‖A‖^2 := by
      linarith only [mul_le_mul_of_nonneg_left (hc.trans hl) (mul_nonneg hs (nonneg ‖A‖)),
        mul_le_mul_of_nonneg_left (upper ‖A‖) (mul_nonneg hs (sq_nonneg (1-p*a)))]
    unfold cost at he
    simp only [lift,hb,↓reduceIte,inv_one,one_mul,log_kernel]
    linarith only [he,congrArg (s * ·) hm, mul_nonneg (mul_nonneg hp (sq_nonneg a))
      (sq_nonneg ‖A‖)]
  · simp only [lift,hb,↓reduceIte]
    exact strong hs hp hu hq u v (by linarith [(radius hp q u).1]) hA ha hap

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAngularPrice
