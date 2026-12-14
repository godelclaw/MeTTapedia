import Mettapedia.QuantumTheory.YangMills.WilsonAntipodalEnergy
import Mettapedia.QuantumTheory.YangMills.WilsonBianchi

/-!
# Exterior estimates for a competing Wilson configuration

An elementary face has four independent five-face fillings in dimension
four. The angular bound rules out the antipodal ambiguity in passing
from a stationary equation for imaginary parts to a chord estimate.
The layer estimates give an exact vanishing criterion for a tail
which decays faster than the indicated geometric rate.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset Filter Real
open scoped Quaternion Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonExterior

open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAveragedKernel WilsonAntipodalEnergy WilsonBianchi

lemma arc_potential (q : SU2) : potential q = 1 - cos (arc q 1) := by
  rw [arc_cos, Thermal.potential_eq, scalar_eq_quaternion_re, pairing, quaternion_one,
    Quaternion.inner_def, star_one, mul_one]

lemma arc_product (qs : List SU2) :
    arc qs.prod 1 ≤ (qs.map (fun q => arc q 1)).sum := by
  induction qs with
  | nil =>
    rw [List.prod_nil, List.map_nil, List.sum_nil, arc_inner]
    simp [quaternion_one,InnerProductGeometry.angle_self]
  | cons q qs ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    have h := arc_mul q qs.prod 1 1
    rw [one_mul] at h
    linarith

lemma dual_half : dual (1/2) ≤ 13/100 := by
  have he : arcsin (1/2) = π/6 := by
    rw [← sin_pi_div_six,arcsin_sin] <;> linarith [pi_pos]
  have hs : √(1 - (1/2:ℝ)^2) ≤ 867/1000 := by
    rw [sqrt_le_iff]
    norm_num
  unfold dual
  rw [he]
  exact max_le (by linarith [pi_lt_d2]) (by linarith [pi_lt_d2])

lemma five_face_price (q : SU2) (f : Fin 5 → SU2)
    (h : q * (List.ofFn f).prod = 1) :
    arc q 1/2 - 65/100 ≤ ∑ i, potential (f i) := by
  have ht := arc_product (List.ofFn f)
  rw [show (List.ofFn f).prod = q⁻¹ from eq_inv_of_mul_eq_one_right h,
      List.map_ofFn,List.sum_ofFn,Function.comp_def] at ht
  have hq := arc_inv q 1
  rw [inv_one] at hq
  rw [hq] at ht
  have hu := sum_le_sum (s := univ) (fun i _ =>
    angular_dual (show (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
      (arc_mem (f i) 1))
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  push_cast at hu
  simp_rw [arc_potential]
  linarith only [ht,hu,dual_half]

/-- Every filling uses actual group products. No assumption on the
color directions of the five other faces is made. -/
theorem four_cube_clearance (q : SU2) (f : Fin 4 → Fin 5 → SU2)
    (h : ∀ j, q * (List.ofFn (f j)).prod = 1)
    (cost : potential q + ∑ j, ∑ i, potential (f j i) ≤ 516/100) :
    potential q < 199/100 := by
  by_contra! hbig
  have hu := sum_le_sum (s := univ) (fun j _ => five_face_price q (f j) (h j))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  push_cast at hu
  have ha := arc_mem q 1
  have ht : arc q 1 ≤ 29/10 := by linarith only [hbig, hu, cost]
  have hs := mul_le_sin (show 0 ≤ (π-arc q 1)/2 by linarith [ha.2])
      (show (π-arc q 1)/2 ≤ π/2 by linarith [ha.1])
  have he : 3/40 < sin ((π-arc q 1)/2) := by
    apply lt_of_lt_of_le _ hs
    rw [div_mul_eq_mul_div,lt_div_iff₀ pi_pos]
    linarith only [ht, pi_gt_d2]
  have hc := cos_two_mul' ((π-arc q 1)/2)
  rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num),cos_pi_sub] at hc
  rw [arc_potential] at hbig
  nlinarith only [hc,he,hbig,sin_sq_add_cos_sq ((π-arc q 1)/2)]


lemma skew_le_chord (q : SU2) : ‖skew (quaternion q)‖ ≤ ‖quaternion q-1‖ := by
  simpa only [skew_sub_one] using norm_skew_le (quaternion q-1)

lemma chord_le_skew (q : SU2) (c : ℝ) (hc : 0 ≤ c)
    (hu : 2 ≤ c^2*(2-potential q)) :
    ‖quaternion q-1‖ ≤ c*‖skew (quaternion q)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    norm_quaternion_sub_one_sq,norm_skew_potential]
  have hy : 0 ≤ potential q := by
    linarith only [norm_quaternion_sub_one_sq q, sq_nonneg ‖quaternion q-1‖]
  linarith only [mul_le_mul_of_nonneg_right hu hy]

/-- At the outer link, only one of the six incident plaquettes crosses
back to the preceding layer. The imaginary parts are in one frame,
with orientations chosen to include the signs in the Euler equation. -/
theorem crossing_face (q : SU2) (g : Fin 5 → SU2)
    (he : skew (quaternion q) + ∑ i, skew (quaternion (g i)) = 0)
    {c H : ℝ} (hc : 0 ≤ c) (hu : 2 ≤ c^2*(2-potential q))
    (hf : ∀ i, ‖quaternion (g i)-1‖ ≤ H) :
    ‖quaternion q-1‖ ≤ 5*c*H := by
  have ha := norm_sum_le (univ : Finset (Fin 5)) (fun i => skew (quaternion (g i)))
  have hb := sum_le_card_nsmul (univ : Finset (Fin 5)) _ H (fun i _ =>
    (skew_le_chord (g i)).trans (hf i))
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  push_cast at hb
  have hw : ‖skew (quaternion q)‖ ≤ 5*H := by
    rw [eq_neg_of_add_eq_zero_left he,norm_neg]
    exact ha.trans hb
  exact (chord_le_skew q c hc hu).trans ((mul_le_mul_of_nonneg_left hw hc).trans_eq (by ring))

/-- The opposite face is one layer farther out. Each of the four walls
uses a separate crossing estimate. -/
theorem tangential_face (q opposite : SU2) (wall : Fin 4 → SU2)
    (h : q*(opposite*(List.ofFn wall).prod) = 1)
    {c H : ℝ} (ht : ‖quaternion opposite-1‖ ≤ H)
    (hw : ∀ i, ‖quaternion (wall i)-1‖ ≤ 5*c*H) :
    ‖quaternion q-1‖ ≤ (1+20*c)*H := by
  have hv := norm_product_sub_one_le (opposite :: List.ofFn wall)
  rw [List.prod_cons,eq_inv_of_mul_eq_one_right h,List.map_cons,List.sum_cons,
    List.map_ofFn,List.sum_ofFn,Function.comp_def] at hv
  have hh : ‖quaternion q⁻¹-1‖ = ‖quaternion q-1‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_quaternion_sub_one_sq,norm_quaternion_sub_one_sq,potential_inverse]
  have hu := sum_le_card_nsmul (univ : Finset (Fin 4)) _ _ (fun i _ => hw i)
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  push_cast at hu
  linarith only [hh,hv,ht,hu]

/-- In a small exterior one may take c=2, hence a factor of 41.
The hypothesis on the rate is supplied analytically by Fourier division. -/
theorem zero_tail (H : ℕ → ℝ) (k : ℕ) {factor : ℝ} (hp : 0 < factor)
    (hn : ∀ j, 0 ≤ H j) (hs : ∀ j ≥ k, H j ≤ factor*H (j+1))
    (hdec : Tendsto (fun j => factor^j * H j) atTop (𝓝 0)) :
    ∀ j ≥ k, H j = 0 := by
  intro j hj
  have h : ∀ m ≥ j, factor^j * H j ≤ factor^m * H m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      rw [pow_succ,mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left (hs m (hj.trans hm)) (by positivity))
  have he := ge_of_tendsto hdec (eventually_atTop.2 ⟨j,h⟩)
  exact le_antisymm (nonpos_of_mul_nonpos_right he (pow_pos hp _)) (hn j)



section Terminal

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A common upper bound on the positive exponential moments forces
a pointwise upper bound almost everywhere. -/
theorem nonpos_of_exponential_bounds (f : Ω → ℝ)
    (F : ℕ → Ω → ℝ)
    (hF : ∀ (n : ℕ) x, Real.exp (n*f x) ≤ F n x)
    (hi : ∀ n, Integrable (F n) μ) (hc : ∀ n, ∫ x, F n x ∂μ ≤ 1) :
    ∀ᵐ x ∂μ, f x ≤ 0 := by
  have he (r : ℝ) (hr : 0 < r) : μ {x | r ≤ f x} = 0 := by
    let B := {x | r ≤ f x}
    suffices h : μ.real B = 0 from (measureReal_eq_zero_iff (by finiteness : μ B ≠ ⊤)).mp h
    by_contra hn
    have hu : 0 < μ.real B := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
    obtain ⟨n,h⟩ := exists_nat_gt (1/(r*(μ.real B)))
    have hm := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le.trans (hF n x)))
      (hi n) (Real.exp (n*r))
    have hsub : B ⊆ {x | Real.exp (n*r) ≤ F n x} := by
      intro x hx
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx
        (Nat.cast_nonneg n))).trans (hF n x)
    have hle := (mul_le_mul_of_nonneg_left (measureReal_mono hsub)
      (Real.exp_pos _).le).trans (hm.trans (hc n))
    have hl := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (n*r)) hu.le
    rw [div_lt_iff₀ (by positivity)] at h
    linarith only [hu,h,hle,hl]
  have hall : ∀ᵐ x ∂μ, ∀ q : ℚ, 0 < (q:ℝ) → ¬ (q:ℝ) ≤ f x := by
    rw [ae_all_iff]
    intro q
    by_cases h : 0 < (q:ℝ)
    · rw [ae_iff]
      simpa only [h,true_implies,not_not] using he q h
    · exact Filter.Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [hall] with x hx
  by_contra! h
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
  exact hx q hq hq'.le

/-- Consequence of the continued symmetric terminal transform. Only
the parameters t = sqrt(n) are needed once the identity is extended. -/
theorem terminal_support (D X : Ω → ℝ) (κ : ℝ)
    (hi : ∀ n : ℕ, Integrable
      (fun x => Real.exp (n*(κ-2*D x)) * Real.cosh (4*√n*X x)) μ)
    (hc : ∀ n : ℕ, ∫ x, Real.exp (n*(κ-2*D x)) * Real.cosh (4*√n*X x) ∂μ = 1) :
    ∀ᵐ x ∂μ, κ/2 ≤ D x := by
  have hf (n : ℕ) (x : Ω) : Real.exp (n*(κ-2*D x)) ≤
      Real.exp (n*(κ-2*D x)) * Real.cosh (4*√n*X x) := by
    apply le_mul_of_one_le_right (Real.exp_pos _).le
    rw [Real.cosh_eq]
    linarith only [Real.add_one_le_exp (4*√n*X x),Real.add_one_le_exp (-(4*√n*X x))]
  filter_upwards [nonpos_of_exponential_bounds (fun x => κ-2*D x) _ hf hi
    (fun n => (hc n).le)] with x hx
  linarith

end Terminal



/-- Count both zero means and antiparallel links. The loss of mean
length and the price of antiparallel alignment pay jointly. -/
theorem exceptional_count {ι : Type*} (edges : Finset ι) (r m : ι → ℝ)
    {S T : ℝ} (ht : 0 ≤ T) (he : S+T ≤ 516/100)
    (hr : ∀ i ∈ edges, r i ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ i ∈ edges, m i = 2*r i)
    (hd : ∑ i ∈ edges, (1-(r i)^2) ≤ 228/100*S)
    (hm : 4*∑ i ∈ edges, m i ≤ T) : edges.card ≤ 11 := by
  have hc := sum_le_sum (s := edges) (f := fun _ => (1:ℝ))
      (g := fun i => 1-(r i)^2+4*m i) fun i hi => by
    rw [ha i hi]
    nlinarith only [(hr i hi).1,(hr i hi).2]
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at hc
  have : (edges.card : ℝ) < 12 := by linarith only [hc,ht,he,hd,hm]
  exact Nat.le_of_lt_succ (by exact_mod_cast this)

/-- A cut-and-paste estimate for the fractional energy beyond a box.
Summable link control bounds the new energy by the annulus cost. -/
theorem cut_decay (F : ℕ → ℝ) {k : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hcut : ∀ j ≥ k, F (j+12) ≤ a * (F j-F (j+12))) (n : ℕ) :
    F (k+12*n) ≤ (a/(1+a))^n*F k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show k+12*(n+1)=k+12*n+12 by omega,pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hcut (k+12*n) (by omega)]



/-- The order-four budget cannot pay for three independent exceptional
means. Here S is the fine action in the two cells incident to the link. -/
theorem local_exception {S r m : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (hm : m = 2*r)
    (hd : 1-r^2 ≤ 58/100*S) : 50/29 ≤ S + 4*m := by
  nlinarith only [hr.1,hr.2,hm,hd]

theorem exception_overlap {M E B S r m : ℝ}
    (hM : M ≤ 129/100) (hc : E ≤ 4*M) (hb : 3*M ≤ B)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hm : m = 2*r)
    (hd : 1-r^2 ≤ 58/100*S) : E < B + (S + 4*m) := by
  linarith only [hM,hc,hb,local_exception hr hm hd]

end Mettapedia.QuantumTheory.YangMills.WilsonExterior
