import Mettapedia.QuantumTheory.YangMills.SU2WilsonForwardNoise

/-!
# Variational bounds for Wilson sources

Shifting the quaternion center integrates an affine source exactly.
A trial direction for each link gives a lower bound with the true radial
response on every occurrence of the link. In the reverse direction a
fraction of the original precision pays for integration. Only the active
links enter the price. Zero and unaligned centers are allowed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical Quaternion InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonSourceEnvelope

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonAveragedClassical (Z_eq_radial kernelCorrection kernelCorrection_nonneg)
open SU2WilsonAveragedHessian SU2WilsonAveragedNormalizerHessian
open SU2WilsonAveragedThermalResponse (radialMean_nonneg)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open WilsonPinnedIntegral (pin average)
open SU2WilsonForwardNoise (one_link square)

variable {s : ℝ}

/-- The Haar denominator responds to a shift of the center. -/
theorem affine_integral (s : ℝ) (q h : ℍ) (a : ℝ) :
    (∫ v, rho s q v * Real.exp (s * (a + pairing v h))) =
      Real.exp (s*a) * Z s (q+h) / Z s q := by
  unfold Z
  rw [← integral_const_mul, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [rho, Z, weight, ContinuousMap.coe_mk, div_mul_eq_mul_div,
    ← Real.exp_add, pairing, inner_add_right]
  congr 2
  ring

lemma response_mono (hs : 0 ≤ s) : Monotone (radialMean s) := by
  refine monotone_of_deriv_nonneg
    (fun x => (hasDerivAt_radialMean_variance s x).differentiableAt) (fun x => ?_)
  rw [(hasDerivAt_radialMean_variance s x).deriv]
  exact mul_nonneg hs (radialVariance_nonneg _)

lemma support (hs : 0 ≤ s) (x y : ℝ) :
    s * radialMean s x * (y-x) ≤ Real.log (radialZ s y) - Real.log (radialZ s x) := by
  let f (z : ℝ) := Real.log (radialZ s z) - s * radialMean s x * z
  have hd (z : ℝ) : HasDerivAt f (s * radialMean s z - s * radialMean s x) z :=
    by
      simpa only [mul_one] using! (hasDerivAt_log_radialZ s z).sub
        ((hasDerivAt_id' z).const_mul (s*radialMean s x))
  have he : f x ≤ f y := by
    rcases le_total x y with h|h
    · refine monotoneOn_of_deriv_nonneg (convex_Ici x)
        (fun z _ => (hd z).continuousAt.continuousWithinAt)
        (fun z _ => (hd z).differentiableAt.differentiableWithinAt) ?_
        (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
      intro z hz
      rw [(hd z).deriv]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (response_mono hs (interior_subset hz)) hs)
    · refine antitoneOn_of_deriv_nonpos (convex_Iic x)
        (fun z _ => (hd z).continuousAt.continuousWithinAt)
        (fun z _ => (hd z).differentiableAt.differentiableWithinAt) ?_
        (Set.mem_Iic.mpr h) (Set.mem_Iic.mpr le_rfl) h
      intro z hz
      rw [(hd z).deriv]
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (response_mono hs (Set.mem_Iic.mp (interior_subset hz))) hs)
  dsimp only [f] at he
  linarith

/-- The trial precision is at least t even when the center vanishes. -/
def response (s t : ℝ) (q : ℍ) := radialMean 1 (max t (s * ‖q‖))

def trial (s t : ℝ) (q : ℍ) (w : SU2) : ℍ := response s t q • quaternion w

theorem response_bounds (hs : 0 ≤ s) (t : ℝ) (q : ℍ) :
    0 ≤ response s t q ∧ response s t q ≤ 1 ∧ t * (1-response s t q) ≤ 3/2 := by
  let u := max t (s*‖q‖)
  have hu : 0 ≤ u := le_trans (mul_nonneg hs (norm_nonneg q)) (le_max_right ..)
  have hh : response s t q = radialMean u 1 := by
    rw [response,SU2WilsonAveragedNormalizer.radialMean_scale,one_mul]
  rw [hh]
  refine ⟨radialMean_nonneg hu (by norm_num),radialMean_le_one _ _,?_⟩
  exact (mul_le_mul_of_nonneg_right (le_max_left t (s*‖q‖))
    (sub_nonneg.mpr (radialMean_le_one u 1))).trans (SU2WilsonCouplingOrder.coefficient_le_three_halves hu)

private lemma radial (s : ℝ) (q : ℍ) :
    Real.log (Z s q) = s * ‖q‖ - kernelCorrection (s * ‖q‖) := by
  have he : Z s q = Z (s*‖q‖) 1 := by
    rw [Z_eq_radial s q]
    simpa only [radialZ,one_smul] using radialZ_scale s ‖q‖
  rw [he,kernelCorrection, sub_sub_cancel]

theorem affine_lower (hs : 0 ≤ s) {t : ℝ} (ht : 0 ≤ t) (q h : ℍ) (a : ℝ) (w : SU2) :
    Real.exp (s * (a + ⟪trial s t q w,h⟫_ℝ - (‖q‖ - pairing w q)) - kernelCorrection t) ≤
      ∫ v, rho s q v * Real.exp (s * (a + pairing v h)) := by
  rw [affine_integral, ← Real.le_log_iff_exp_le (div_pos
    (mul_pos (Real.exp_pos _) (Z_pos s (q+h))) (Z_pos s q)),
    Real.log_div (mul_pos (Real.exp_pos _) (Z_pos _ _)).ne' (Z_pos _ _).ne',
    Real.log_mul (Real.exp_ne_zero _) (Z_pos _ _).ne',Real.log_exp,radial s q]
  let r := max t (s*‖q‖)
  have hb : kernelCorrection r ≤ kernelCorrection t + kernelCorrection (s*‖q‖) := by
    rcases max_choice t (s*‖q‖) with he|he <;> unfold r <;> rw [he]
    · exact le_add_of_nonneg_right (kernelCorrection_nonneg (by positivity))
    · exact le_add_of_nonneg_left (kernelCorrection_nonneg ht)
  have hr := support (s := 1) zero_le_one r (s*‖q+h‖)
  have hz (x : ℝ) : Real.log (radialZ 1 x) = x - kernelCorrection x := by
    rw [radialZ_scale,one_mul,kernelCorrection]
    simp [radialZ]
  rw [hz,hz,one_mul,← radial s (q+h)] at hr
  have hl := (abs_le.mp (abs_pairing_le w (q+h))).2
  rw [show pairing w (q+h) = pairing w q + pairing w h by simp [pairing,inner_add_right]] at hl
  have hq : s * pairing w q ≤ r := le_trans (mul_le_mul_of_nonneg_left
    (abs_le.mp (abs_pairing_le w q)).2 hs) (le_max_right ..)
  have hc := mul_le_mul_of_nonneg_left hl
    (mul_nonneg hs (response_bounds hs t q).1)
  have hu := mul_nonneg (sub_nonneg.mpr (response_bounds hs t q).2.1) (sub_nonneg.mpr hq)
  rw [trial,real_inner_smul_left]
  change s * (a + response s t q * pairing w h - _) - _ ≤ _
  change response s t q * _ ≤ _ at hr
  linarith only [hr,hc,hu,hb]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Every single-variable section is affine, even at off-sphere values
of the other variables. -/
def Separate (F : (ι → ℍ) → ℝ) : Prop :=
  ∀ (i : ι) (x : ι → ℍ), ∃ (a : ℝ) (h : ℍ), ∀ z : ℍ,
    F (Function.update x i z) = a + ⟪z,h⟫_ℝ

def price (q : ι → ℍ) (S : Finset ι) (w : ι → SU2) :=
  ∑ i ∈ S, (‖q i‖ - pairing (w i) (q i))

private lemma refresh (i : ι) (F : C(ι → SU2,ℝ)) (V : ι → SU2) :
    average volume ({i}ᶜ : Finset ι) F V = ∫ v : SU2, F (Function.update V i v) := by
  have he (U : ι → SU2) :
      pin ({i}ᶜ : Finset ι) V U = Function.update V i (U i) := by
    funext j
    by_cases h : j = i
    · subst j; simp [pin]
    · simp [pin,h]
  rw [WilsonPinnedIntegral.average_apply]
  simp_rw [he]
  refine integral_comp_eval (μ := fun _ : ι => (volume : Measure SU2))
    (i := i) (f := fun u => F (Function.update V i u)) ?_
  exact (F.continuous.comp (by fun_prop : Continuous (Function.update V i))).aestronglyMeasurable

def source (s : ℝ) (q : ι → ℍ) (S : Finset ι) (F : (ι → ℍ) → ℝ)
    (x : ι → ℍ) (V : ι → SU2) :=
  (∏ i ∈ S, rho s (q i) (V i)) * Real.exp (s * F (pin S (quaternion ∘ V) x))

omit [Fintype ι] in
@[fun_prop] theorem continuous_source (s : ℝ) (q : ι → ℍ) (S : Finset ι)
    {F : (ι → ℍ) → ℝ} (hc : Continuous F) (x : ι → ℍ) :
    Continuous (source s q S F x) := by
  have hp : Continuous (fun V : ι → SU2 => pin S (quaternion ∘ V) x) := by
    apply continuous_pi
    intro i
    by_cases h : i ∈ S
    · simp only [pin,h,↓reduceIte,Function.comp_apply]; fun_prop
    · simp only [pin,h,↓reduceIte]; fun_prop
  unfold source
  have hw : Continuous (fun V : ι → SU2 => ∏ i ∈ S, rho s (q i) (V i)) := by
    exact continuous_finsetProd S fun j _ =>
      (show Continuous (rho s (q j)) from (weight s (q j)).continuous.div_const (Z s (q j))).comp
        (continuous_apply j)
  exact hw.mul (continuous_const.mul (hc.comp hp)).rexp

omit [Fintype ι] in
private lemma one_lower (hs : 0 ≤ s) {t : ℝ} (ht : 0 ≤ t) (q : ι → ℍ) (S : Finset ι) {i : ι} (hi : i ∉ S)
    {F : (ι → ℍ) → ℝ} (ha : Separate F) (x : ι → ℍ) (w : SU2) (V : ι → SU2) :
    Real.exp (-(s * (‖q i‖ - pairing w (q i))) - kernelCorrection t) *
      source s q S F (Function.update x i (trial s t (q i) w)) V ≤
    ∫ v : SU2, source s q (insert i S) F x (Function.update V i v) := by
  let y := pin S (quaternion ∘ V) x
  obtain ⟨a,h,he⟩ := ha i y
  have h1 (z : ℍ) : pin S (quaternion ∘ V) (Function.update x i z) = Function.update y i z := by
    funext j
    by_cases hj : j = i
    · subst j; simp [pin,hi]
    · simp [pin,hj,y]
  have h2 (v : SU2) :
      pin (insert i S) (quaternion ∘ Function.update V i v) x = Function.update y i (quaternion v) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [pin]
    · simp [pin,hj,y]
  let p := ∏ j ∈ S, rho s (q j) (V j)
  have heq (v : SU2) : source s q (insert i S) F x (Function.update V i v) =
      p * (rho s (q i) v * Real.exp (s * (a + pairing v h))) := by
    have hu : ∏ j ∈ S, rho s (q j) (Function.update V i v j) = p := by
      exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    rw [source,prod_insert hi,hu,Function.update_self,h2,he,mul_comm (rho ..),mul_assoc]
    rfl
  simp_rw [heq]
  rw [integral_const_mul,source,h1,he,mul_left_comm,← Real.exp_add,
      show -(s * (‖q i‖ - pairing w (q i))) - kernelCorrection t + s * (a + ⟪trial s t (q i) w,h⟫_ℝ) =
        s * (a + ⟪trial s t (q i) w,h⟫_ℝ - (‖q i‖ - pairing w (q i))) - kernelCorrection t by ring]
  exact mul_le_mul_of_nonneg_left (affine_lower hs ht _ _ _ _)
    (prod_nonneg fun _ _ => (rho_pos ..).le)

theorem lower (hs : 0 ≤ s) {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (q : ι → ℍ) (S : Finset ι)
    {F : (ι → ℍ) → ℝ} (hc : Continuous F) (ha : Separate F) (x : ι → ℍ) (w : ι → SU2) :
    Real.exp (s * (F (pin S (fun i => trial s (t i) (q i) (w i)) x) - price q S w) -
      ∑ i ∈ S, kernelCorrection (t i)) ≤
      ∫ V, source s q S F x V := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    have he (y : ι → ℍ) : pin ∅ y x = x := by ext1; simp [pin]
    simp [source,price,he]
  | @insert i S hi ih =>
    let z := trial s (t i) (q i) (w i)
    let T := Function.update x i z
    let B : C(ι → SU2,ℝ) :=
      ⟨source s q (insert i S) F x,continuous_source s q (insert i S) hc x⟩
    let b := Real.exp (-(s * (‖q i‖ - pairing (w i) (q i))) - kernelCorrection (t i))
    have he : pin (insert i S) (fun j => trial s (t j) (q j) (w j)) x =
        pin S (fun j => trial s (t j) (q j) (w j)) T := by
      funext j
      by_cases hj : j = i
      · subst j; simp [pin,hi,T,z]
      · simp [pin,hj,T]
    have hp : price q (insert i S) w = (‖q i‖ - pairing (w i) (q i)) + price q S w :=
      sum_insert hi
    rw [he,hp,sum_insert hi]
    let y := pin S (fun j => trial s (t j) (q j) (w j)) T
    rw [show s * (F y - (‖q i‖ - pairing (w i) (q i) + price q S w)) -
      (kernelCorrection (t i) + ∑ j ∈ S, kernelCorrection (t j)) =
      (-(s * (‖q i‖ - pairing (w i) (q i))) - kernelCorrection (t i)) +
      (s * (F y - price q S w) - ∑ j ∈ S, kernelCorrection (t j)) by ring,Real.exp_add]
    refine (mul_le_mul_of_nonneg_left (ih T) (Real.exp_pos _).le).trans ?_
    have hb : (∫ V, average volume ({i}ᶜ : Finset ι) B V) = ∫ V, B V := by
      rw [volume_pi]
      exact WilsonPinnedIntegral.integral_average _ _ _
    change b * _ ≤ ∫ V, B V
    rw [← hb, ← integral_const_mul]
    refine integral_mono (integrable_continuous_fun _ ((continuous_source s q S hc T).const_mul b))
      (integrable_continuous_fun _ (average volume ({i}ᶜ : Finset ι) B).continuous) (fun V => ?_)
    rw [refresh]
    exact one_lower hs (ht i) q S hi ha x (w i) V

/-- Upper bound using only the links in S. The payoff can depend on all
outgoing variables. Each tested direction retains a positive fraction
of its precision. -/
theorem upper (hs : 0 ≤ s) (q : ι → ℍ) (S : Finset ι) {a : ℝ} (ha : 0 < a) (hu : a ≤ 1)
    {F : (ι → SU2) → ℝ} (hc : Continuous F) {A : ℝ}
    (h : ∀ V, F V - (1-a) * price q S V ≤ A) :
    (∫ V, (∏ i, rho s (q i) (V i)) * Real.exp (s * F V)) ≤
      Real.exp (s * A - #S * (3/2 * Real.log a)) := by
  let t (i : ι) := if i ∈ S then a*s else s
  let k := Real.exp (s * A - #S * (3/2 * Real.log a))
  have hi (u : ι → ℝ) : Continuous (fun V : ι → SU2 => ∏ i, rho (u i) (q i) (V i)) :=
    continuous_finsetProd Finset.univ fun j _ =>
      (show Continuous (rho (u j) (q j)) from
        (weight (u j) (q j)).continuous.div_const (Z (u j) (q j))).comp (continuous_apply j)
  have hm : (∫ V : ι → SU2, (∏ i, rho (t i) (q i) (V i)) * k) = k := by
    rw [integral_mul_const,volume_pi,
        integral_fintype_prod_eq_prod (μ := fun _ => (volume : Measure SU2))]
    simp [integral_rho]
  refine le_trans ?_ hm.le
  refine integral_mono (integrable_continuous_fun _
    ((hi (fun _ => s)).mul (continuous_const.mul hc).rexp))
    (integrable_continuous_fun _ ((hi t).mul continuous_const)) (fun V => ?_)
  have hp (u : ι → ℝ) : 0 < ∏ i, rho (u i) (q i) (V i) := prod_pos fun _ _ => rho_pos ..
  have he (u : ι → ℝ) : Real.log (∏ i, rho (u i) (q i) (V i)) =
      ∑ i, Real.log (rho (u i) (q i) (V i)) := Real.log_prod (fun _ _ => (rho_pos ..).ne')
  apply (Real.log_le_log_iff (mul_pos (hp (fun _ => s)) (Real.exp_pos _))
    (mul_pos (hp t) (Real.exp_pos _))).mp
  rw [Real.log_mul (hp (fun _ => s)).ne' (Real.exp_ne_zero _),
    Real.log_mul (hp t).ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp, he, he]
  have hl (i : ι) :
      Real.log (rho s (q i) (V i)) +
       (if i ∈ S then s * (1-a) * (‖q i‖ - pairing (V i) (q i)) + 3/2*Real.log a else 0)
      ≤ Real.log (rho (t i) (q i) (V i)) := by
    by_cases hi : i ∈ S
    · simp only [t, hi, ↓reduceIte]
      have hh := one_link ha hu hs (q i) (V i)
      unfold square at hh
      linarith
    · simp [t,hi]
  have hsum := sum_le_sum (s := univ) (fun i _ => hl i)
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hsum
  have hh := mul_le_mul_of_nonneg_left (h V) hs
  unfold price at hh
  linarith only [hh,hsum]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonSourceEnvelope
