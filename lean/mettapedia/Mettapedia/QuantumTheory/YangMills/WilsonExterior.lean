import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mettapedia.ProbabilityTheory.GeometricMomentRigidity
import Mettapedia.QuantumTheory.YangMills.WilsonAntipodalEnergy
import Mettapedia.QuantumTheory.YangMills.WilsonHolonomyMarginal
import Mettapedia.QuantumTheory.YangMills.WilsonBianchi

/-!
# Exterior estimates for a competing Wilson configuration

An elementary face has four independent five-face fillings in dimension
four. The angular bound rules out the antipodal ambiguity in passing
from a stationary equation for imaginary parts to a chord estimate.
The layer estimates give an exact vanishing criterion for a tail
which decays faster than the indicated geometric rate.
The sheet estimates use a three-dimensional Dirichlet bound as input.
The color estimates bound the effect of replacing quaternion links by
their circle projections while keeping the order of every product.

The readout test relates small connected third derivatives to equality
of weak limits of tilted Wilson score laws. It uses a finite grid of
angles fixed by the support bounds and allows a varying kinetic term.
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

section Visibility

open MeasureTheory ProbabilityTheory.GeometricMomentRigidity

/-- Eliminate a common kinetic response without assuming a limit or
a bound for its coefficient. The index zero gives the vacuum term. -/
theorem remove_kinetic_limit (m : ℕ → ℕ → ℝ) (L : ℕ → ℝ) (B g : ℕ → ℝ)
    (hg : Tendsto g atTop (𝓝[≠] 0)) {t : ℝ} (ht : 0 < t)
    {N : ℕ} (hN : 0 < N)
    (hm : ∀ k ≤ N, Tendsto (fun n => m n k) atTop (𝓝 (L k)))
    (hr : ∀ k ≤ N, Tendsto (fun n => m n k - m n 0 -
        B n * ((1 - cos (g n * (t * √(k / (N:ℝ))))) / g n ^ 2)) atTop (𝓝 0)) :
    ∀ k ≤ N, L k = L 0 + k * ((L N - L 0) / N) := by
  let c (n k : ℕ) := (1 - cos (g n * (t * √(k / (N:ℝ))))) / g n ^ 2
  have hc (k : ℕ) : Tendsto (fun n => c n k) atTop (𝓝 (t^2 * (k / (N:ℝ)) / 2)) := by
    have h := (SU2WilsonSmallField.tendsto_one_sub_cos_mul_div_square
      (t * √(k / (N:ℝ)))).comp hg
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h
    exact h
  have hb (k : ℕ) (hk : k ≤ N) : Tendsto (fun n => B n * c n k) atTop (𝓝 (L k - L 0)) := by
    have h := ((hm k hk).sub (hm 0 (Nat.zero_le _))).sub (hr k hk)
    rw [sub_zero] at h
    exact h.congr (fun n => by unfold c; ring)
  intro k hk
  have he : (L k-L 0) * (t^2 * (N / (N:ℝ)) / 2) =
      (L N-L 0) * (t^2 * (k / (N:ℝ)) / 2) := by
    apply tendsto_nhds_unique ((hb k hk).mul (hc N))
    exact ((hb N le_rfl).mul (hc k)).congr (fun n => by ring)
  have hn : (N:ℝ) ≠ 0 := by positivity
  rw [div_self hn, mul_one] at he
  apply mul_left_cancel₀ (show t^2/2 ≠ 0 by positivity)
  calc
    _ = (L k-L 0) * (t^2/2) + L 0 * (t^2/2) := by ring
    _ = _ := by rw [he]; ring

/-- At coexistence the zero-readout law has an atom at zero and the
activated part has a fixed gap to that atom. For a finite grid of
readouts along any ray, vanishing of the projected log-Laplace
responses forces exact equality of the limiting laws. The grid length
is fixed using just the support bound and the gap. -/
theorem readout_rigidity {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (μ : ℕ → Measure ℝ) [∀ k, IsProbabilityMeasure (μ k)]
        (t : ℝ) (_ : 0 < t) (g : ℕ → ℝ) (_ : Tendsto g atTop (𝓝[≠] 0))
        (m : ℕ → ℕ → ℝ → ℝ) (B : ℕ → ℝ → ℝ),
      (∀ k ≤ N, ∀ᵐ y ∂μ k, y = 0 ∨ y ∈ Set.Icc δ K) →
      0 < (μ 0).real {0} →
      (∀ k ≤ N, ∀ s : ℝ, s ≤ 0 → Tendsto (fun n => m n k s) atTop
        (𝓝 (Real.log (∫ y, Real.exp (s*y) ∂μ k)))) →
      (∀ k ≤ N, ∀ s : ℝ, s ≤ 0 → Tendsto (fun n => m n k s - m n 0 s -
        B n s * ((1 - cos (g n * (t * √(k / (N:ℝ))))) / g n ^ 2)) atTop (𝓝 0)) →
      ∀ k ≤ N, μ k = μ 0 := by
  let h := 1 / (16*K)
  have hh : 0 < h := by unfold h; positivity
  have hhK : h*K ≤ 1/16 := by
    unfold h
    exact le_of_eq (by field_simp)
  obtain ⟨N,hpow⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/16)
    (show Real.exp (-h*δ) < 1 from exp_lt_one_iff.mpr (by nlinarith))
  have hN : 0 < N := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, pow_zero] at hpow
    norm_num at hpow
  refine ⟨N, hN, ?_⟩
  intro μ inst t ht g hg m B support atom hm hr
  let L (s : ℝ) (k : ℕ) := Real.log (∫ y, Real.exp (s*y) ∂μ k)
  apply affine_log_laplace μ hδ hh hhK hN hpow.le support atom
    (fun s => (L s N - L s 0) / N)
  intro k hk s hs
  exact remove_kinetic_limit (fun n i => m n i s) (L s) (fun n => B n s) g hg ht hN
    (fun i hi => hm i hi s hs) (fun i hi => hr i hi s hs) k hk

end Visibility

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

section Sheet

/-- In a layer of width one, a tangential two-step product on the
other boundary is the quotient of two normal spins. -/
theorem sheet_mean_norm (a b : SU2) :
    ‖(1/2:ℝ) • ((1:Quaternion ℝ)+quaternion (a*b⁻¹))‖ =
    ‖(1/2:ℝ) • (quaternion a+quaternion b)‖ := by
  let u := (1/2:ℝ) • ((1:Quaternion ℝ)+quaternion (a*b⁻¹))
  have h : u * quaternion b = (1/2:ℝ) • (quaternion a+quaternion b) := by
    unfold u
    rw [smul_mul_assoc,add_mul,one_mul,← quaternion_mul,inv_mul_cancel_right,add_comm]
  rw [← h,norm_mul,norm_quaternion,mul_one]

/-- Scalar bound for the directions orthogonal to the mean in the
four Walsh components. The sign of the inner product s is arbitrary. -/
theorem sheet_direction {h s B : ℝ} (hh : 68/100 ≤ h)
    (hb : 0 ≤ B) (hs : -B ≤ 2*s) :
    4/10*h^2*(1-B+2*s) ≤ (h^2+s)^2 := by
  have ht : 46/100 ≤ h^2 := by nlinarith
  rcases le_total 0 s with hp | hn
  · nlinarith only [sq_nonneg s, mul_nonneg (sq_nonneg h) hb,
      mul_nonneg (sq_nonneg h) hp, mul_le_mul_of_nonneg_right ht (sq_nonneg h)]
  · nlinarith only [sq_nonneg (s+h^2/5), mul_le_mul_of_nonneg_left hs (sq_nonneg h),
      mul_le_mul_of_nonneg_right ht (sq_nonneg h)]

/-- Bound on path-length loss from the three-dimensional Dirichlet
comparison in the case where the normal bit comes first. -/
theorem sheet_first {S D h B : ℝ} (hS : S ≤ 516/100)
    (hh : h ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ B) (hb' : B ≤ 1-h^2)
    (he : 2*((1-h)^2/(42/100)+B/(226/1000)+(1-h^2-B)/(1955/10000)) ≤ S)
    (hd : 68/100 ≤ h → D ≤ 4*(1-h)-4/10*B) :
    D ≤ 214/1000*S := by
  have hl : 68/100 ≤ h := by
    by_contra! hsmall
    have hu := mul_le_mul_of_nonneg_right hsmall.le hh.1
    nlinarith only [hsmall,hu,hb',he,hS]
  have hq := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hh.2)
  nlinarith only [he,hd hl,hq,hh.2,hb]

/-- Two possible orientations when the normal bit comes second.
The simultaneous estimate uses the disagreement of the two translations. -/
theorem sheet_second {S D A B : ℝ} (hS : 0 ≤ S) (hd : D ≤ A)
    (hv : (1+32/100)*D ≤ A+B)
    (h : A+B/4 ≤ 225/1000*S ∨ A+B/2 ≤ 237/1000*S) : D ≤ 214/1000*S := by
  rcases h with h | h <;> linarith only [hS,hd,hv,h]

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock SU2WilsonAveragedPaths

/-- Removing the dispersion term in the angular calibration on a sheet.
The price sum and the Green function comparison are finite checks. -/
theorem sheet_budget {n : ℕ} (p : Plaquette 4 n) (V : Field n) (U : Field (doubleIndex n))
    (k : Fin 4 → ℝ) {S : ℝ} (hS : 0 ≤ S) (hk : ∀ i, k i ∈ Set.Icc (4:ℝ) (465/100))
    (hp : 518/100 ≤ 289/100*π - ∑ i, k i * dual (289/100/k i))
    (hf : ∀ x, translatedAngle p U x = 0)
    (hd : ∑ i, (1-‖mean U (linkAt p i)‖) ≤ 214/1000*S) :
    518/100 - 289/100*(π - arc (holonomy fun i => V (linkAt p i)) 1) ≤
    S + ∑ i, k i * (‖mean U (linkAt p i)‖ -
      pairing (V (linkAt p i)) (mean U (linkAt p i))) := by
  have h := calibrated_budget p V U k (r := 289/100) (loss := 0) (S := 0) (by norm_num)
    (fun i => by linarith [(hk i).1]) (fun i => by linarith [(hk i).1]) (by simp [hf])
  have hd' := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_right (hk i).2 (sub_nonneg.mpr (norm_mean_le U (linkAt p i))))
  rw [← mul_sum] at hd'
  linarith only [hS,hp,h,hd,hd']

lemma quarter_dual {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (π/4)) :
    dual (sin t) = sin t*t + cos t - 1 := by
  have hc : arcsin (sin t) = t :=
    arcsin_sin (by linarith [ht.1,pi_pos]) (by linarith [ht.2,pi_pos])
  have he : sin t * (π-t) - cos t ≤ 1 := by
    let f := fun u => sin u * (π-u) - cos u
    have hd (u : ℝ) : HasDerivAt f (cos u * (π-u)) u := by
      simpa [f, sub_eq_add_neg, add_assoc, Pi.mul_def, Pi.add_def, Pi.neg_def] using! (((Real.hasDerivAt_sin u).mul
        ((hasDerivAt_id' u).const_sub π)).sub (Real.hasDerivAt_cos u))
    have hm : MonotoneOn f (Set.Icc 0 (π/4)) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (π/4))
        (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt) |>.continuousOn)
        (fun u _ => (hd u).hasDerivWithinAt)
      intro u hu
      have hh := interior_subset hu
      exact mul_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le
        (by linarith [hh.1,pi_pos]) (by linarith [hh.2,pi_pos])) (by linarith [hh.2,pi_pos])
    have hf := hm ht (Set.right_mem_Icc.mpr (by positivity)) ht.2
    refine hf.trans ?_
    unfold f
    rw [sin_pi_div_four,cos_pi_div_four]
    have h : √(2:ℝ) ≤ 142/100 := by rw [sqrt_le_iff]; norm_num
    nlinarith only [h, mul_le_mul_of_nonneg_left pi_lt_d2.le (sqrt_nonneg 2)]
  unfold dual
  rw [← cos_arcsin,hc,max_eq_left]
  linarith only [he]

/-- At every angle, flat translated squares and the sheet bound leave
a strict fine-action reserve over the cost of four equal rotations. -/
theorem sheet_single {n : ℕ} (p : Plaquette 4 n) (V : Field n) (U : Field (doubleIndex n))
    {S : ℝ} (hf : ∀ x, translatedAngle p U x = 0)
    (hd : ∑ i, (1-‖mean U (linkAt p i)‖) ≤ 214/1000*S) :
    16*(1-cos (arc (holonomy fun i => V (linkAt p i)) 1/4)) + 144/1000*S ≤
    S + ∑ i, 4 * (‖mean U (linkAt p i)‖ -
      pairing (V (linkAt p i)) (mean U (linkAt p i))) := by
  set θ := arc (holonomy fun i => V (linkAt p i)) 1
  have ha : θ ∈ Set.Icc (0:ℝ) π := arc_mem _ _
  have ht : θ/4 ∈ Set.Icc (0:ℝ) (π/4) :=
    ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have h := calibrated_budget p V U (fun _ => 4) (r := 4*sin (θ/4)) (loss := 0) (S := 0)
    (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ha.2,pi_pos])))
    (by norm_num) (fun _ => by linarith [sin_le_one (θ/4)]) (by simp [hf])
  rw [mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0),quarter_dual ht,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at h
  push_cast at h
  linarith only [hd,h]

end Sheet

section Color

open scoped InnerProductSpace

/-- Two ordered lifts exchanged by conjugation through the chosen
axis, and their common circle comparison. The midpoint discrepancy
is quadratic even though each of the two discrepancies is linear. -/
structure AxisPair (a b c : Quaternion ℝ) (r : ℝ) : Prop where
  left : ‖a‖ = 1
  right : ‖b‖ = 1
  center : ‖c‖ = 1
  da : ‖a-c‖ ≤ r
  db : ‖b-c‖ ≤ r
  even : ‖a+b-c-c‖ ≤ r^2

lemma AxisPair.mul {a b c x y z : Quaternion ℝ} {r s : ℝ}
    (h : AxisPair a b c r) (k : AxisPair x y z s) :
    AxisPair (a*x) (b*y) (c*z) (r+s) := by
  have hr : 0 ≤ r := (norm_nonneg _).trans h.da
  refine ⟨by rw [norm_mul,h.left,k.left,one_mul],
    by rw [norm_mul,h.right,k.right,one_mul],by rw [norm_mul,h.center,k.center,one_mul],?_,?_,?_⟩
  · rw [show a*x-c*z=(a-c)*x+c*(x-z) by noncomm_ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,k.left,h.center,mul_one,one_mul]
    exact add_le_add h.da k.da
  · rw [show b*y-c*z=(b-c)*y+c*(y-z) by noncomm_ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,k.right,h.center,mul_one,one_mul]
    exact add_le_add h.db k.db
  · rw [show a*x+b*y-c*z-c*z=(a+b-c-c)*z+c*(x+y-z-z)+(a-c)*(x-z)+(b-c)*(y-z)
        by noncomm_ring]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
    simp only [norm_mul,h.center,k.center,mul_one,one_mul]
    nlinarith only [h.even,k.even,mul_le_mul h.da k.da (norm_nonneg _) hr,
      mul_le_mul h.db k.db (norm_nonneg _) hr]

/-- Reflection of the orthogonal component of a unit quaternion.
The scalar coefficient is the norm of its circle projection. -/
theorem axisPair_of_projection (a c : Quaternion ℝ) (s : ℝ) (ha : ‖a‖ = 1)
    (hc : ‖c‖ = 1) (hs : s ≤ 1) (h : inner ℝ a c = s) :
    AxisPair a ((2*s) • c-a) c ‖a-c‖ := by
  have hh : ‖a-c‖^2 = 2-2*s := by
    rw [norm_sub_sq_real,ha,hc,h]
    ring
  have hh' : ‖(2*s) • c-a‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,hc,ha,mul_one,sq_abs,
      real_inner_smul_left,real_inner_comm a,h]
    ring
  refine ⟨ha,hh',hc,le_rfl,?_,?_⟩
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real,hh',hc,inner_sub_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,hc,h,hh]
    exact le_of_eq (by ring)
  · rw [show a+((2*s) • c-a)-c-c=(2*s-2) • c by module,norm_smul,hc,mul_one,
      Real.norm_eq_abs,abs_of_nonpos (by linarith),hh]
    linarith

/-- The arithmetic means of the original and reflected paths agree
when the mean is framed in the selected complex plane. -/
theorem axis_mean_loss {ι : Type*} [Fintype ι] (a b c : ι → Quaternion ℝ)
    (r : ι → ℝ) (hp : ∀ i, AxisPair (a i) (b i) (c i) (r i))
    (hf : ∑ i, b i = ∑ i, a i) :
    2*‖(∑ i, a i)-(∑ i, c i)‖ ≤ ∑ i, (r i)^2 := by
  have he := (norm_sum_le univ (fun i => a i+b i-c i-c i)).trans
    (sum_le_sum (fun i _ => (hp i).even))
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,hf,
    show (∑ i, a i)+(∑ i, a i)-(∑ i, c i)-(∑ i, c i) =
      (2:ℝ) • ((∑ i, a i)-(∑ i, c i)) by module, norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  exact he

theorem axis_kernel_loss (v : SU2) (a c : Quaternion ℝ) :
    ‖c‖ - pairing v c ≤ ‖a‖ - pairing v a + 2*‖a-c‖ := by
  have he := (abs_le.mp (abs_pairing_le v (a-c))).2
  simp only [pairing,inner_sub_right] at he ⊢
  linarith only [he,(abs_le.mp (abs_norm_sub_norm_le a c)).1]

theorem axis_single_gap {R S B : ℝ} (hc : 378/100 ≤ R)
    (hs : R ≤ S+2484/100*B) (ht : B ≤ (25/1000:ℝ)^2) :
    37644/10000 < S := by
  linarith only [hc,hs,ht]

theorem axis_four_gap {R E B t y : ℝ} (ht : 0 ≤ t)
    (htr : 4*y ≤ 5158/1000-402/100*t)
    (hc : 533/100-27/10*t ≤ R)
    (hs : R ≤ E+6336/100*B) (hb : B ≤ (51/1000:ℝ)^2) :
    4*y+7/1000 < E := by
  linarith only [ht,htr,hc,hs,hb]

end Color


section Boundary

/-- Cost of the twelve normal plaquettes meeting a tangential coarse
edge, plus the first kernel cost of the edge. Here the last connector
bit is normal to the exposed layer. The four central links have common
real part c and imaginary part (Im B - Im V)/2, the mean is r B,
a = Re B, x = Re V, and d is the dot product of the imaginary parts. -/
def boundaryCost (r a c x d : ℝ) :=
  12+4*c-16*r*(a*c+(1-a^2-d)/2)+4*r*(1-a*x-d)

private lemma boundary_cross {a b y d : ℝ}
    (ha : 1/2 ≤ a) (ha' : a ≤ 1) (hd : d^2 ≤ b^2 * y^2) :
    (3/2+3*(1-a))*b^2 + (1+4*a-4*a^2)*d + y^2/2 ≥ 0 := by
  let k := 1+4*a-4*a^2
  have ha0 : 0 ≤ a := by linarith
  have hp : 0 ≤ k := by unfold k; nlinarith
  have hk : k^2 ≤ (5/4 + 2*(1-a))^2 := by
    apply pow_le_pow_left₀ hp _ 2
    unfold k
    nlinarith [sq_nonneg (2*(1-a)-1/2)]
  have he : k^2 ≤ 3+6*(1-a) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr ha)]
  by_cases h : k*d ≥ 0
  · have hh : 0 ≤ 3/2+3*(1-a) := by linarith
    exact add_nonneg (add_nonneg (mul_nonneg hh (sq_nonneg _)) h) (by positivity)
  have hc : (-(k*d))^2 ≤ ((3/2+3*(1-a))*b^2 + y^2/2)^2 := by
    have hh := mul_le_mul_of_nonneg_left hd (sq_nonneg k)
    have ht := mul_le_mul_of_nonneg_right he (mul_nonneg (sq_nonneg b) (sq_nonneg y))
    linarith only [hh,ht,sq_nonneg ((3/2+3*(1-a))*b^2-y^2/2)]
  have hl : 0 ≤ (3/2+3*(1-a))*b^2 + y^2/2 := by
    have : 0 ≤ 3/2+3*(1-a) := by linarith
    positivity
  change (3/2+3*(1-a))*b^2 + k*d + y^2/2 ≥ 0
  nlinarith only [hc,hl]

private lemma boundary_endpoint {a b c x y d : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hc : 0 ≤ c)
    (hx : x ∈ Set.Icc (-1:ℝ) 1) (hd : d^2 ≤ b^2*y^2)
    (hb : b^2 = 1-a^2) (hy : y^2 = 1-x^2)
    (hs : 4*(1-c^2) = 1-a^2+y^2-2*d) :
    4*(1-x)+y^2 ≤ boundaryCost a a c x d := by
  obtain ⟨hl,hu⟩ := hx
  by_cases ha2 : a ≤ 1/2
  · have h0 : -1 ≤ d := by
      have hy1 : y^2 ≤ 1 := by nlinarith
      nlinarith only [hd, mul_le_mul_of_nonneg_left hy1 (sq_nonneg b), hb, sq_nonneg a]
    have h1 : 0 ≤ 4-16*a^2 := by nlinarith
    have h2 : 0 ≤ (1-2*a)*(1-4*a^2) := mul_nonneg (by linarith) (by linarith)
    have h3 : 8 ≤ boundaryCost a a c x d := by
      unfold boundaryCost
      linarith only [ha2,h2,mul_nonneg h1 hc,mul_le_mul_of_nonneg_left h0 ha,
        mul_le_mul_of_nonneg_left hu (sq_nonneg a)]
    nlinarith [sq_nonneg (x+1)]
  have h1 : 0 ≤ 16*a^2-4 := by nlinarith
  have h2 : c ≤ 1-(1-a^2+y^2-2*d)/8 := by nlinarith only [hs,sq_nonneg (1-c)]
  have h3 := mul_le_mul_of_nonneg_left h2 h1
  have h4 : 0 ≤ (1-a)^3*(1+2*a) := by
    have : 0 ≤ 1-a := by linarith
    positivity
  have h5 := mul_nonneg (show 0 ≤ 1-a^2 by linarith [sq_nonneg b])
    (show 0 ≤ 1-y^2 by nlinarith)
  have h6 := mul_nonneg (show 0 ≤ 1-a^2 by linarith [sq_nonneg b])
    (show 0 ≤ 1+x by linarith)
  have h7 := boundary_cross (by linarith : 1/2 ≤ a) ha' hd
  rw [hb] at h7
  unfold boundaryCost
  linarith only [h3,h4,h5,h6,h7]

/-- At the exposed lower boundary the sign of the Euler equation pays
an additional squared sine. The estimate includes the full color dot
product, including negative values. -/
theorem boundary_bonus {r a b c x y d : ℝ}
    (hr : 0 ≤ r) (ha : r ≤ a) (ha' : a ≤ 1) (hc : 0 ≤ c)
    (hx : x ∈ Set.Icc (-1:ℝ) 1) (hd : d^2 ≤ b^2*y^2)
    (hb : b^2 = 1-a^2) (hy : y^2 = 1-x^2)
    (hs : 4*(1-c^2) = 1-a^2+y^2-2*d) :
    4*(1-x)+y^2 ≤ boundaryCost r a c x d := by
  have h := boundary_endpoint (hr.trans ha) ha' hc hx hd hb hy hs
  have h0 : 4*(1-x)+y^2 ≤ 12+4*c := by nlinarith [hx.1, sq_nonneg (x+1)]
  by_cases hpos : 0 ≤ -16*(a*c+(1-a^2-d)/2)+4*(1-a*x-d)
  · unfold boundaryCost
    linarith only [h0,mul_nonneg hr hpos]
  unfold boundaryCost at h ⊢
  linarith only [h,mul_le_mul_of_nonpos_right ha (le_of_not_ge hpos)]

end Boundary



/-- Use the eight outward comparisons and two sign changes to exclude
the branch with one negative real part. Rates are per actual square. -/
theorem one_negative_price {S a c A B D H : ℝ}
    (hc : 77/100*a-(1-c) ≤ H)
    (hs : 4-2*c+6*(22/100*a-4*A)+2*(54/100*(π-a)-4*B)+
      2*(445/1000*(π-2*a)-3*D) ≤ S)
    (hp : 5174/1000 < 2+2*(54/100*π-4*B)+2*(445/1000*π-3*D)-24*A-2*H) :
    5174/1000 < S := by
  linarith only [hc,hs,hp]

/-- At four marks a tangential face on the exposed lower layer has
small price, and each of the other three must have a large one. -/
theorem exposed_price {E R t : ℝ} (p : Fin 3 → ℝ)
    (hs : E ≤ R + ∑ j, p j)
    (h1 : ∀ j, p j ≤ 129/100) (h2 : ∀ j, 2*p j ≤ E-129/100)
    (hb : 27/10*t-256/100 ≤ E)
    (hcut : (t < 249/100 ∧ R ≤ 282/1000) ∨
      (387/100+R < 27/10*t-256/100)) :
    t < 249/100 ∧ R ≤ 282/1000 ∧ ∀ j, 1 < p j := by
  have hp := sum_le_sum (s := univ) (fun i _ => h1 i)
  norm_num at hp
  rcases hcut with ⟨hl,hr⟩|hh
  · refine ⟨hl,hr,fun j => ?_⟩
    rw [Fin.sum_univ_three] at hs
    fin_cases j <;> linarith! only [hs,h2 0,h2 1,h2 2,hr]
  · linarith only [hs,hp,hb,hh]



section Ridge

/-- A common imaginary part leaves only the reflection of the real
coordinate. That branch pays twice the real part of the mean. -/
lemma ridge_reflection (B V : SU2)
    (hi : (quaternion V).im = (quaternion B).im) (h : V ≠ B) :
    1 - pairing V (quaternion B) = 2 * (quaternion B).re ^ 2 := by
  have he := congrArg QuaternionAlgebra.imI hi
  have hj := congrArg QuaternionAlgebra.imJ hi
  have hk := congrArg QuaternionAlgebra.imK hi
  simp only [Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im] at he hj hk
  have hne : (quaternion V).re ≠ (quaternion B).re := by
    intro hr
    apply h
    apply quaternion_injective
    ext <;> assumption
  have hu := normSq_quaternion V
  have hv := normSq_quaternion B
  simp only [Quaternion.normSq_def', he, hj, hk] at hu hv
  have hm : ((quaternion V).re - (quaternion B).re) *
      ((quaternion V).re + (quaternion B).re) = 0 := by linarith only [hu,hv]
  have hr := (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hne)
  simp only [pairing, Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, he, hj, hk]
  linarith only [hv,congrArg (fun x : ℝ => x*(quaternion B).re) hr]

/-- At the intersection of two flat boundaries three quarters of the
paths are one. With the residual four paths charged at 8/5, the
reflection branch exceeds the four-face action budget. -/
theorem ridge_alignment (B V : SU2) {r S : ℝ}
    (hi : (quaternion V).im = (quaternion B).im)
    (hr : 0 ≤ r) (hu : ‖(4*r) • quaternion B - (3:ℝ) • (1:Quaternion ℝ)‖ ≤ 1)
    (hs : 4-4*r*(quaternion B).re ≤ 8/5*S)
    (hcost : S + 4*r*(1-pairing V (quaternion B)) ≤ 516/100) :
    V = B ∧ 0 < (quaternion B).re ∧ 8/9 ≤ (quaternion B).re^2 := by
  have hn := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [norm_sub_sq_real, norm_smul, norm_smul, norm_quaternion, norm_one,
      Real.norm_of_nonneg (by positivity : 0 ≤ 4*r),
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3),
      real_inner_smul_left, real_inner_smul_right] at hn
  simp only [Quaternion.inner_def, star_one, mul_one] at hn
  have hl : 0 < (quaternion B).re := by
    by_contra! h
    nlinarith only [hn, mul_nonpos_of_nonneg_of_nonpos hr h, sq_nonneg r]
  have ha : 8/9 ≤ (quaternion B).re^2 := by
    linarith only [hn, sq_nonneg (4*r-3*(quaternion B).re)]
  refine ⟨?_, hl, ha⟩
  have h0 : 1/2 ≤ r * (quaternion B).re := by
    have hc : (quaternion B).re ≤ 1 := by
      have hb := normSq_quaternion B
      simp only [Quaternion.normSq_def'] at hb
      nlinarith [sq_nonneg (quaternion B).imI, sq_nonneg (quaternion B).imJ,
        sq_nonneg (quaternion B).imK]
    have h1 : 1/2 ≤ r := by
      by_contra! hlow
      nlinarith only [hn,mul_le_mul_of_nonneg_left hc hr,hlow]
    nlinarith only [hn, h1]
  by_contra h
  rw [ridge_reflection B V hi h] at hcost
  have hr0 : 0 < r := by
    by_contra! hle
    nlinarith only [h0,mul_nonpos_of_nonpos_of_nonneg hle hl.le]
  have hr1 : r ≤ 3/2*(r*(quaternion B).re)-1/4 := by
    linarith only [hn, sq_nonneg (r-1/2)]
  have he : 1+2*r*(quaternion B).re ≤ 4*r*(quaternion B).re^2 := by
    apply le_of_mul_le_mul_left _ hr0
    linarith only [mul_le_mul_of_nonneg_right hr1
      (show 0 ≤ 1+2*r*(quaternion B).re by linarith only [h0]),
      sq_nonneg (r*(quaternion B).re-1/2)]
  linarith only [hs,hcost,h0,he]

end Ridge



/-- One angle at most 1.55 in a four-mark family. The largest of the
other three is charged only three times, so its independent trial
gap pays even for the fourth change. -/
theorem four_small_angle {E R : ℝ} (p : Fin 3 → ℝ)
    (h : ∀ i, 3*p i + 73/10000 ≤ E) (hr : R ≤ 7/1000) :
    R + ∑ j, p j + 3/10000 ≤ E := by
  rw [Fin.sum_univ_three]
  linarith only [h 0,h 1,h 2,hr]


section Diagonal

variable {X : Type*}

/-- Locations are spatial links, distance is twice the taxicab
distance of their midpoints. Time t in the nontriviality predicate
represents the field one layer after the source at time t. -/
theorem finite_speed (d : X → X → ℕ) (self : ∀ a, d a a = 0)
    (tri : ∀ a b c, d a c ≤ d a b + d b c)
    (source live : ℕ → X → Prop)
    (step : ∀ t a, live t a → source t a ∨
      ∃ u < t, ∃ b, live u b ∧ d b a ≤ 2*(t-u)) :
    ∀ t a, live t a → ∃ k ≤ t, ∃ b, source k b ∧ d b a ≤ 2*(t-k) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro a ha
    rcases step t a ha with h|⟨u,hu,b,hb,hd⟩
    · exact ⟨t,le_rfl,a,h,by rw [self]; omega⟩
    obtain ⟨k,hk,c,hc,hkc⟩ := ih u hu b hb
    exact ⟨k,hk.trans hu.le,c,hc,by have := tri c b a; omega⟩

/-- At the tip of a cone an isolated source leaves only the previous
parallel link in the Wilson equation. The equation there alternates
the imaginary part, which cannot vanish in finite time unless the
source was zero. The step and balance hypotheses separate the two
uses of the local equation from the geometry of the cone. -/
theorem isolated_ray (d : X → X → ℕ) (self : ∀ a, d a a = 0)
    (tri : ∀ a b c, d a c ≤ d a b + d b c)
    (adj : X → X → Prop) (near : ∀ a b, adj a b → d b a ≤ 2)
    (ray : ℕ → X) (far : ∀ t b, adj (ray (t+1)) b → b ≠ ray t →
      2*t < d (ray 0) b)
    (speed : ∀ t, d (ray 0) (ray t) = 2*t)
    (U : ℕ → X → SU2) (source : ℕ → X → Prop)
    (step : ∀ t a, U t a ≠ 1 → source t a ∨
      ∃ u < t, ∃ b, U u b ≠ 1 ∧ d b a ≤ 2*(t-u))
    (alone : ∀ t k, k ≤ t → ∀ b, source k b → d b (ray t) ≤ 2*(t-k) →
      k = 0 ∧ b = ray 0)
    (balance : ∀ t, ¬source (t+1) (ray (t+1)) →
      (∀ u ≤ t, ∀ b, adj (ray (t+1)) b → U u b ≠ 1 → u = t ∧ b = ray t) →
      (quaternion (U (t+1) (ray (t+1)))).im = -(quaternion (U t (ray t))).im)
    (N : ℕ) (terminal : U N (ray N) = 1) :
    (quaternion (U 0 (ray 0))).im = 0 := by
  have he (t : ℕ) : (quaternion (U (t+1) (ray (t+1)))).im =
      -(quaternion (U t (ray t))).im := by
    apply balance t
    · intro hs
      have := (alone (t+1) (t+1) le_rfl _ hs (by rw [self]; omega)).1
      omega
    intro u hu b hb hn
    obtain ⟨k,hk,c,hc,hd⟩ :=
      finite_speed d self tri source (fun j a => U j a ≠ 1) step u b hn
    have hdist := tri c b (ray (t+1))
    have hnear := near _ _ hb
    obtain ⟨rfl,rfl⟩ := alone (t+1) k (by omega) c hc (by omega)
    rw [speed] at hdist
    refine ⟨by omega,?_⟩
    by_contra h
    have := far t b hb h
    omega
  have hz : (quaternion (U N (ray N))).im = 0 := by
    rw [terminal,quaternion_one]
    simp
  clear terminal
  induction N with
  | zero => exact hz
  | succ n ih =>
    rw [he,neg_eq_zero] at hz
    exact ih hz

/-- In a flat lower layer normal to the last connector direction,
zero imaginary current fixes the central links to one. The remaining
eight costs are those of distinct normal plaquettes. Hence changing
the sign of the real part would cost at least eight. -/
theorem flat_alignment (B V : SU2) {r S : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hi : (quaternion V).im = (quaternion B).im)
    (hs : 16 * (1-r*(quaternion B).re) ≤ S)
    (hcost : S + 4*r*(1-pairing V (quaternion B)) < 8) : V = B := by
  by_contra h
  rw [ridge_reflection B V hi h] at hcost
  linarith only [hcost,hs,hr.2,mul_nonneg hr.1 (sq_nonneg (1-(quaternion B).re))]

/-- A divergence-free current has no vertex incident with a single
nonzero edge, including when incoming terms use transported frames. -/
theorem no_leaf {ι G : Type*} [AddCommGroup G] {s : Finset ι}
    (J : ι → G) (h : ∑ i ∈ s, J i = 0) {e : ι} (he : e ∈ s)
    (hne : J e ≠ 0) : ∃ f ∈ s, f ≠ e ∧ J f ≠ 0 := by
  by_contra! h0
  exact hne ((sum_eq_single_of_mem e he h0).symm.trans h)

/-- A source lying on or ahead of the ray. Coordinates of link
midpoints have been doubled. The inequalities retain the half-unit
offset of the central crossing in its own direction. -/
theorem ray_bounds {p h u width b l delay gap : ℤ}
    (hb : 0 ≤ b ∧ b ≤ 1) (hh : 0 ≤ h)
    (lo : 4*u ≤ l) (hi : l ≤ 4*(u+width)+2)
    (past : |l-2*b| + gap ≤ 4*p - delay) (ht : 0 ≤ delay)
    (off : 0 < gap ∨ (gap = 0 ∧ (h ≠ 0 ∨ p ≠ 0))) :
    1-h ≤ p ∧ u ≤ p ∧ -u-width ≤ p ∧
      (0 < gap → 1 ≤ p ∧ u+1-b ≤ p ∧ -u-width+b ≤ p) := by
  have h₀ := abs_nonneg (l - 2*b)
  have h₁ := le_abs_self (l - 2*b)
  have h₂ := neg_le_abs (l - 2*b)
  omega

/-- Zero imaginary part at the first link excludes active transport. The last-axis
current equation is used only at the first crossing of the ray. -/
theorem no_isolated_crossing (B V C : SU2) {r S : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hC : (quaternion C).im = 0)
    (hcurrent : (quaternion B).im - (quaternion V).im = (2:ℝ) • (quaternion C).im)
    (hs : (quaternion V).im = (quaternion B).im → 16*(1-r*(quaternion B).re) ≤ S)
    (hcost : S + 4*r*(1-pairing V (quaternion B)) < 8) : V = B := by
  rw [hC,smul_zero] at hcurrent
  have he := (sub_eq_zero.mp hcurrent).symm
  exact flat_alignment B V hr he (hs he) hcost

end Diagonal


section TerminalGauge

open MeasureTheory

/-- A dual current for twice the thermal energy. Put the curl and
the two mismatches (scaled by two) in the three components of x.
The finite tests supply the current and its squared norm. -/
theorem kinetic_dual {ι : Type*} [Fintype ι] (x u : ι → ℝ)
    (he : ∑ i, u i * x i = 2102682)
    (hu : ∑ i, u i ^ 2 ≤ 135282201378368076 / 65536) :
    10709 / 10000 < (∑ i, x i ^ 2) / 2 := by
  have hh := sum_mul_sq_le_sq_mul_sq univ u x
  rw [he] at hh
  have hm := hh.trans (mul_le_mul_of_nonneg_right hu
    (sum_nonneg (s := univ) (fun i _ => sq_nonneg (x i))))
  linarith only [hm]

/-- Apply the symmetric transform after a gauge change supported at
finitely many final sites. Only the displayed edge and the total squared
gradient on the remaining edges enter the scalar comparison. -/
theorem terminal_gauge {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (e : ι) (D : Ω → ι → ℝ) (X : Ω → ℝ) (v : ι → ℝ) {κ : ℝ}
    (hk : 10709/10000 ≤ κ) (he : v e = 41/50)
    (ho : ∑ i ∈ univ.erase e, v i^2 ≤ (9/50:ℝ)^2 * (3009/1000))
    (hd : ∀ᵐ w ∂μ, ∀ i, D w i ≤ 1)
    (hi : ∀ n : ℕ, Integrable (fun w =>
      Real.exp (n*(κ - 2*∑ i, D w i * v i^2)) * Real.cosh (4*√n*X w)) μ)
    (hc : ∀ n : ℕ, ∫ w, Real.exp (n*(κ - 2*∑ i, D w i * v i^2)) *
        Real.cosh (4*√n*X w) ∂μ = 1) :
    ∀ᵐ w ∂μ, 651/1000 < D w e := by
  filter_upwards [hd,terminal_support (fun w => ∑ i, D w i * v i^2) X κ hi hc]
    with w hw h
  have hp := sum_le_sum (s := univ.erase e) (fun i _ =>
    mul_le_of_le_one_left (sq_nonneg (v i)) (hw i))
  rw [← add_sum_erase _ _ (mem_univ e),he] at h
  linarith only [h,hp,ho,hk]

end TerminalGauge


section Unmarked

/-- A region of fixed positive conditional mass cannot give a cheaper
exponent than the limiting readout. The lower estimate is obtained by
taking both signs of a change of variables on this region. -/
theorem conditional_reserve {p κ Q : ℝ} (hp : 0 < p)
    (h : ∀ t : ℝ, 0 < t → p * Real.exp (-2*t^2*Q) ≤ Real.exp (-κ*t^2)) :
    κ/2 ≤ Q := by
  by_contra! hq
  obtain ⟨t,ht,ht'⟩ : ∃ t : ℝ, 0 < t ∧ -Real.log p / (κ-2*Q) < t^2 := by
    obtain ⟨t,ht⟩ := exists_gt (max 1 (-Real.log p / (κ-2*Q)))
    exact ⟨t,by linarith only [(le_max_left _ _).trans_lt ht],
      lt_of_lt_of_le ((le_max_right _ _).trans_lt ht)
        (by nlinarith only [(le_max_left _ _).trans_lt ht])⟩
  have hh := Real.log_le_log (mul_pos hp (Real.exp_pos _)) (h t ht)
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp] at hh
  rw [div_lt_iff₀ (by linarith only [hq] : 0 < κ-2*Q)] at ht'
  linarith only [ht',hh]

/-- An unmarked crossing in a pair of identical paths. A rotation
in a tangent direction orthogonal to the imaginary part of the word
has readout speed 1/8. -/
theorem free_crossing {R D : ℝ} (hd : D ∈ Set.Icc (651/1000:ℝ) 1)
    (h : ∀ x : ℝ, 651/1000 < R*x^2 + (D-x/8)^2/D) :
    29/1000 < R := by
  by_contra! hr
  have hp : 0 < D := by linarith only [hd.1]
  have hx := h (14/5)
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ hp] at hx
  nlinarith only [hx,hd.1,hd.2,mul_nonneg (sub_nonneg.mpr hr) hp.le,
    mul_nonneg (sub_nonneg.mpr hd.1) (sub_nonneg.mpr hd.2)]

/-- Evaluating the variation on a singular direction of the crossing
map. Here w is the adjoint applied to the unit readout direction u. -/
theorem crossing_response {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : F →ₗ[ℝ] G) (w : F) (u : G)
    {D v κ Λ : ℝ} (hd : 0 < D) (hw : ‖w‖^2 = Λ) (hu : ‖u‖ = 1)
    (hb : B w = Λ • u)
    (h : ∀ x : F, κ ≤ ‖x‖^2 + ‖(D*v) • u - B x‖^2 / D) :
    κ ≤ v^2 * D^2 / (D+Λ) := by
  have hl : 0 ≤ Λ := hw ▸ sq_nonneg _
  have hp : 0 < D+Λ := by linarith only [hd,hl]
  refine (h ((D*v/(D+Λ)) • w)).trans ?_
  rw [map_smul,hb,smul_smul,← sub_smul,norm_smul,norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs,hu,mul_one,mul_pow,hw,sq_abs,sq_abs]
  exact le_of_eq (by field_simp; ring)

/-- N free path pairs, with the path deficits charged to the
arithmetic mean. The bound is uniform over the readout direction. -/
theorem neighbor_weight {D N Λ : ℝ} (hd : D ∈ Set.Icc (651/1000:ℝ) 1)
    (hn : 0 ≤ N) (hl : 0 ≤ Λ) (hb : N-16*(1-D) ≤ 64*Λ) :
    D^2/(D+Λ) ≤ 64/(64+N) := by
  rw [div_le_div_iff₀ (by linarith only [hd.1,hl]) (by linarith only [hn])]
  nlinarith only [hb,mul_nonneg (sub_nonneg.mpr hd.2)
    (show 0 ≤ D-1/4 by linarith only [hd.1]),
    mul_nonneg hn (show 0 ≤ 1-D^2 by nlinarith only [hd.1,hd.2])]

/-- Eight free pairs on the selected temporal link. The maximum
eigenvalue is bounded below using one third of the trace. -/
theorem six_pressure {D Λ : ℝ} (hd : 651/1000 ≤ D)
    (hl : 2 + D^2 ≤ 24*Λ)
    (h : 10709/20000 < (41/50)^2 * D^2 / (D+Λ) + (9/50)^2 * (2885/1000)) :
    7505/10000 < D := by
  by_contra! hu
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ (by nlinarith only [hd,hl,sq_nonneg D] :
    0 < D+Λ)] at h
  nlinarith only [h,hd,hu,hl,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hd)]

end Unmarked

namespace Readout

open MeasureTheory WilsonDyadicGeometry SU2WilsonAveragedBlock WilsonSignedPatch
open WilsonBlockElimination (normalizedLaw integral_normalizedLaw isProbabilityMeasure_normalizedLaw)
open WilsonExtractionResponse (tilt tilt_pos)
open WilsonKernelOutputResponse (Frame)
open StrongCouplingCrossing (Link)
open WilsonConnectedResponse (connected reassemble)
open WilsonCollectiveResponse.LocalRetention (value)

variable {n : ℕ}

def weight (β z : ℝ) (V : Field n) (H : C(Field (doubleIndex n),ℝ)) :=
  tilt (posterior β V) H (1-z)

lemma weight_pos (β z : ℝ) (V : Field n) (H : C(Field (doubleIndex n),ℝ)) :
    ∀ U, 0 < weight β z V H U :=
  tilt_pos _ _ (WilsonRadialResponse.positive β V) _

def logChange (β z : ℝ) (V : Field n) (H : C(Field (doubleIndex n),ℝ)) : ℝ :=
  -Real.log ((∫ U, weight β z V H U) / ∫ U, posterior β V U)

def tilted (β z : ℝ) (V : Field n) (H : C(Field (doubleIndex n),ℝ)) :=
  normalizedLaw volume (weight β z V H)

instance tilted_probability (β z : ℝ) (V : Field n) (H : C(Field (doubleIndex n),ℝ)) :
    IsProbabilityMeasure (tilted β z V H) :=
  isProbabilityMeasure_normalizedLaw volume _ (weight_pos β z V H)

/-- Law of the intensive score under the normalized, tilted second posterior. -/
def law (β z : ℝ) (V : Field n) (H : C(Field (doubleIndex n),ℝ)) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map
    (⟨tilted β z V H, tilted_probability β z V H⟩ :
      ProbabilityMeasure (Field (doubleIndex n)))
    (f := fun U => H U / β) (by fun_prop)

theorem log_laplace (β z s : ℝ) (V : Field n) (H : C(Field (doubleIndex n),ℝ)) :
    Real.log (∫ y, Real.exp (s*y) ∂(law β z V H : Measure ℝ)) =
      logChange β z V H - logChange β (z+s/β) V H := by
  let W := weight β z V H
  let F : C(Field (doubleIndex n),ℝ) := ⟨fun U => Real.exp (s*(H U/β)), by fun_prop⟩
  have he (U) : W U * F U = weight β (z+s/β) V H U := by
    change posterior β V U * Real.exp ((1-(1-z))*H U) * Real.exp (s*(H U/β)) =
      posterior β V U * Real.exp ((1-(1-(z+s/β)))*H U)
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  change Real.log (∫ y, Real.exp (s*y) ∂(normalizedLaw volume W).map (fun U => H U / β)) = _
  rw [integral_map (by fun_prop) (by fun_prop)]
  change Real.log (∫ U, F U ∂normalizedLaw volume W) = _
  rw [integral_normalizedLaw volume W (weight_pos β z V H), WilsonBlockElimination.expectation]
  simp only [he]
  have hw (r) := (WilsonBlockElimination.partition_pos volume _ (weight_pos β r V H)).ne'
  have hp := (WilsonBlockElimination.partition_pos volume _
    (WilsonRadialResponse.positive β V)).ne'
  unfold logChange
  dsimp only [W]
  rw [Real.log_div (hw _) (hw _), Real.log_div (hw _) hp, Real.log_div (hw _) hp]
  ring

/-- Distinct-face inclusion-exclusion reconstructs the log change with
the same two normalizations as in the score law. -/
theorem connected_change (β z : ℝ) (V : Field n) (F : Face n → C(ℝ,ℝ)) (A : Finset (Face n)) :
    ∑ B ∈ A.powerset, connected (fun C =>
      -Real.log (WilsonConnectedResponse.partition β z V F C)) B =
      logChange β z V (value β F A) := by
  rw [reassemble, logChange, WilsonConnectedResponse.partition, WilsonBlockElimination.expectation]
  simp only [weight,tilt,ContinuousMap.coe_mk,show 1 - (1-z) = z by ring]
  rfl

theorem law_lower (β z : ℝ) (V : Field n) (H : C(Field (doubleIndex n),ℝ))
    {K : ℝ} (h : ∀ U, -K ≤ H U / β) :
    ∀ᵐ y ∂(law β z V H : Measure ℝ), -K ≤ y := by
  change ∀ᵐ y ∂(normalizedLaw volume (weight β z V H)).map (fun U => H U / β), -K ≤ y
  rw [ae_map_iff (by fun_prop) measurableSet_Ici]
  exact Eventually.of_forall h

theorem weak_log_laplace {K s : ℝ} (hs : s ≤ 0) {μ : ProbabilityMeasure ℝ}
    {ν : ℕ → ProbabilityMeasure ℝ} (hν : Tendsto ν atTop (𝓝 μ))
    (hseq : ∀ᶠ j in atTop, ∀ᵐ y ∂(ν j : Measure ℝ), -K ≤ y)
    (hlim : ∀ᵐ y ∂(μ : Measure ℝ), -K ≤ y) :
    Tendsto (fun j => Real.log (∫ y, Real.exp (s*y) ∂(ν j : Measure ℝ))) atTop
      (𝓝 (Real.log (∫ y, Real.exp (s*y) ∂(μ : Measure ℝ)))) := by
  let f := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y : ℝ => Real.exp (s*max y (-K))) (by fun_prop) (Real.exp (s*(-K))) (by
      intro y
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
      exact mul_le_mul_of_nonpos_left (le_max_right _ _) hs)
  have he (ρ : ProbabilityMeasure ℝ) (hρ : ∀ᵐ y ∂(ρ : Measure ℝ), -K ≤ y) :
      (∫ y, f y ∂(ρ : Measure ℝ)) = ∫ y, Real.exp (s*y) ∂(ρ : Measure ℝ) := by
    refine integral_congr_ae (hρ.mono fun y hy => ?_)
    change Real.exp (s*max y (-K)) = _
    rw [max_eq_left hy]
  have hp : 0 < ∫ y, f y ∂(μ : Measure ℝ) := by
    have hpos (y : ℝ) : 0 < f y := exp_pos _
    apply (integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun y => (hpos y).le) (f.integrable (μ : Measure ℝ))).mpr
    rw [show Function.support f = Set.univ from
      Set.eq_univ_of_forall (fun y => (hpos y).ne'), measure_univ]
    exact zero_lt_one
  rw [← he μ hlim]
  exact ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν f).log hp.ne').congr'
    (hseq.mono (fun j hj => congrArg Real.log (he (ν j) hj)))

/-- On one axial ray the kinetic mode is subtracted at the actual
lattice spacing. Its coefficient is allowed to be arbitrarily large. -/
def residual (f : ℝ → ℝ) (g b : ℝ) (t : ℝ) :=
  f t - f 0 - b * ((1 - cos (g*t)) / g^2)

def SmallThird (f : ℝ → ℝ) (g ε : ℝ) : Prop :=
  ∃ (b : ℝ) (d e j : ℝ → ℝ), d 0 = 0 ∧ e 0 = 0 ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
    HasDerivAt (residual f g b) (d t) t ∧ HasDerivAt d (e t) t ∧
    HasDerivAt e (j t) t ∧ |j t| ≤ ε

private theorem integrate_bound {f d : ℝ → ℝ} {ε : ℝ} (h0 : f 0 = 0)
    (hf : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Set.Icc (0:ℝ) 1, |d t| ≤ ε) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, |f t| ≤ ε := by
  intro t ht
  have hz : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hf u hu).differentiableAt)
    (fun u hu => by rw [(hf u hu).deriv,Real.norm_eq_abs]; exact hd u hu)
    (convex_Icc 0 1) hz ht
  rw [h0, sub_zero,sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg ht.1] at h
  exact h.trans (mul_le_of_le_one_right ((abs_nonneg _).trans (hd 0 hz)) ht.2)

theorem SmallThird.bound {f : ℝ → ℝ} {g ε : ℝ} (h : SmallThird f g ε) :
    ∃ b, ∀ t ∈ Set.Icc (0:ℝ) 1, |residual f g b t| ≤ ε := by
  obtain ⟨b,d,e,j,hd,he,h⟩ := h
  refine ⟨b,integrate_bound (by simp [residual]) (fun t ht => (h t ht).1) ?_⟩
  exact integrate_bound hd (fun t ht => (h t ht).2.1)
    (integrate_bound he (fun t ht => (h t ht).2.2.1) (fun t ht => (h t ht).2.2.2))

/-- A budget for all connected changes within a finite marked set.
The family may include a non-additive, gauge-invariant correction. -/
def ThirdBudget {ι : Type*} (A : Finset ι) (G : ℝ → Finset ι → ℝ) (g ε : ℝ) : Prop :=
  ∃ price : Finset ι → ℝ, (∑ B ∈ A.powerset, price B) ≤ ε ∧
    ∀ B ∈ A.powerset, SmallThird (fun t => connected (G t) B) g (price B)

theorem ThirdBudget.bound {ι : Type*} {A : Finset ι} {G : ℝ → Finset ι → ℝ} {g ε : ℝ}
    (h : ThirdBudget A G g ε) :
    ∃ b, ∀ t ∈ Set.Icc (0:ℝ) 1, |residual (fun u => G u A) g b t| ≤ ε := by
  obtain ⟨price,hprice,h⟩ := h
  choose! b hb using fun B hB => (h B hB).bound
  refine ⟨∑ B ∈ A.powerset, b B, fun t ht => ?_⟩
  have he : residual (fun u => G u A) g (∑ B ∈ A.powerset, b B) t =
      ∑ B ∈ A.powerset, residual (fun u => connected (G u) B) g (b B) t := by
    simp only [residual, sum_sub_distrib, reassemble, sum_mul]
  rw [he]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun B hB => hb B hB t ht)).trans hprice)

def axis (l : Link 4 n) (a : Frame) (g u : ℝ) : Field n :=
  WilsonOrderedLie.rotateLink l a (g*u) 1

def changes (l : Link 4 n) (a : Frame) (g β z : ℝ)
    (H : Finset (Face n) → C(Field (doubleIndex n),ℝ)) (u : ℝ) (A : Finset (Face n)) :=
  logChange β z (axis l a g u) (H A)

def probe (l : Link 4 n) (a : Frame) (g β z : ℝ)
    (H : C(Field (doubleIndex n),ℝ)) (u : ℝ) :=
  law β z (axis l a g u) H

def transform (ν : ProbabilityMeasure ℝ) (s : ℝ) :=
  Real.log (∫ y, Real.exp (s*y) ∂(ν : Measure ℝ))

theorem laplace_budget {l : Link 4 n} {a : Frame} {g β z s ε ε' : ℝ}
    {H : Finset (Face n) → C(Field (doubleIndex n),ℝ)} {A : Finset (Face n)}
    (h : ThirdBudget A (changes l a g β z H) g ε)
    (h' : ThirdBudget A (changes l a g β (z+s/β) H) g ε') :
    ∃ b, ∀ t ∈ Set.Icc (0:ℝ) 1,
      |residual (fun u => transform (probe l a g β z (H A) u) s) g b t| ≤ ε + ε' := by
  obtain ⟨b,hb⟩ := h.bound
  obtain ⟨c,hc⟩ := h'.bound
  refine ⟨b-c,fun t ht => ?_⟩
  have h := (abs_sub _ _).trans (add_le_add (hb t ht) (hc t ht))
  simp only [residual, changes, transform, probe, log_laplace] at h ⊢
  refine le_trans (le_of_eq ?_) h
  exact congrArg abs (by ring)

private theorem extract_coefficient {f : ℕ → ℝ → ℝ} {g ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ᶠ j in atTop, ∃ b, ∀ t ∈ Set.Icc (0:ℝ) 1, |residual (f j) (g j) b t| ≤ ε j) :
    ∃ b : ℕ → ℝ, ∀ t ∈ Set.Icc (0:ℝ) 1,
      Tendsto (fun j => residual (f j) (g j) (b j) t) atTop (𝓝 0) := by
  classical
  let P (j : ℕ) (b : ℝ) := ∀ t ∈ Set.Icc (0:ℝ) 1, |residual (f j) (g j) b t| ≤ ε j
  choose! b hb using fun (j : ℕ) (h : ∃ c, P j c) => h
  refine ⟨b,fun t ht => ?_⟩
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε
    (Eventually.of_forall (fun _ => abs_nonneg _)) (h.mono fun j hj => hb j hj t ht)

private lemma grid_mem {k N : ℕ} {t : ℝ} (hN : 0 < N) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hk : k ≤ N) : t * √(k / (N:ℝ)) ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨mul_nonneg ht.1 (sqrt_nonneg _), mul_le_one₀ ht.2 (sqrt_nonneg _) ?_⟩
  rw [sqrt_le_iff]
  exact ⟨zero_le_one,(div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr (by
    simpa using (show (k:ℝ) ≤ N by exact_mod_cast hk))⟩

/-- A finite family of thermal probes suffices. The input is a bound
on projected third derivatives of the connected changes at the
original and displaced tilts. The conclusion concerns the full laws
of the intensive score, even if the kinetic coefficients diverge.
Weak limits, their support gap and the vacuum atom are hypotheses. -/
theorem law_rigidity {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧
    ∀ (n : ℕ → ℕ) (β g z : ℕ → ℝ) (l : ∀ j, Link 4 (n j)) (a : ℕ → Frame)
      (A : ∀ j, Finset (Face (n j)))
      (H : ∀ j, Finset (Face (n j)) → C(Field (doubleIndex (n j)),ℝ))
      (t : ℝ) (_ : 0 < t) (_ : t ≤ 1) (μ : ℕ → ProbabilityMeasure ℝ),
    Tendsto g atTop (𝓝[≠] 0) →
    (∀ᶠ j in atTop, ∀ U, -K ≤ H j (A j) U / β j) →
    (∀ s : ℝ, s ≤ 0 → ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ThirdBudget (A j)
        (changes (l j) (a j) (g j) (β j) (z j+s/β j) (H j)) (g j) (ε j)) →
    (∀ k ≤ N, Tendsto (fun j => probe (l j) (a j) (g j) (β j) (z j) (H j (A j))
      (t * √(k / (N:ℝ)))) atTop (𝓝 (μ k))) →
    (∀ k ≤ N, ∀ᵐ y ∂(μ k : Measure ℝ), y = 0 ∨ y ∈ Set.Icc δ K) →
    0 < (μ 0 : Measure ℝ).real {0} →
    ∀ k ≤ N, μ k = μ 0 := by
  obtain ⟨N,hN,rigid⟩ := readout_rigidity hK hδ
  refine ⟨N,hN,?_⟩
  intro n β g z l a A H t ht ht' μ hg hscore hprice hlim hsupp hatom
  let ray (j : ℕ) := probe (l j) (a j) (g j) (β j) (z j) (H j (A j))
  let u (k : ℕ) := t * √(k / (N:ℝ))
  have hu (k : ℕ) (hk : k ≤ N) : u k ∈ Set.Icc (0:ℝ) 1 := grid_mem hN ⟨ht.le,ht'⟩ hk
  have residual_limit (s : ℝ) (hs : s ≤ 0) :
      ∃ b : ℕ → ℝ, ∀ v ∈ Set.Icc (0:ℝ) 1, Tendsto (fun j =>
        residual (fun w => transform (ray j w) s) (g j) (b j) v) atTop (𝓝 0) := by
    obtain ⟨ε,hε,he⟩ := hprice 0 le_rfl
    obtain ⟨η,hη,hh⟩ := hprice s hs
    simp only [zero_div,add_zero] at he
    apply extract_coefficient (ε := fun j => ε j + η j) (by simpa using hε.add hη)
    exact (he.and hh).mono (fun j hj => laplace_budget hj.1 hj.2)
  choose! b hb using residual_limit
  refine fun k hk => Subtype.ext (rigid (fun i => (μ i : Measure ℝ)) t ht g hg
    (fun j i => transform (ray j (u i))) (fun j s => b s j) hsupp hatom ?_ ?_ k hk)
  · intro i hi s hs
    exact weak_log_laplace hs (hlim i hi)
      (hscore.mono fun j hj => law_lower _ _ _ _ hj)
      ((hsupp i hi).mono fun y hy => by
        rcases hy with rfl | hy
        · linarith
        · linarith [hy.1])
  · intro i hi s hs
    have hu0 : u 0 = 0 := by simp [u]
    change Tendsto (fun j => transform (ray j (u i)) s - transform (ray j (u 0)) s -
      b s j * ((1 - cos (g j * u i)) / g j ^ 2)) atTop (𝓝 0)
    rw [hu0]
    exact hb s hs (u i) (hu i hi)

/-- Uniform boundedness of the scores gives one compact family of
probability laws for every retained probe and every tilt. -/
theorem compact_laws (K : ℝ) :
    ∃ C : Set (ProbabilityMeasure ℝ), IsCompact C ∧
      ∀ {n : ℕ} (β z : ℝ) (V : Field n) (H : C(Field (doubleIndex n),ℝ)),
      (∀ U, |H U / β| ≤ K) → law β z V H ∈ C := by
  let S := {μ : ProbabilityMeasure ℝ | (μ : Measure ℝ) (Set.Icc (-K) K)ᶜ = 0}
  refine ⟨closure S, isCompact_closure_of_isTightMeasureSet ?_, ?_⟩
  · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    refine ⟨_, isCompact_Icc (a := -K) (b := K), ?_⟩
    rintro _ ⟨μ,hμ,rfl⟩
    exact (show (μ : Measure ℝ) _ = 0 from hμ).le.trans hε.le
  · intro n β z V H h
    apply subset_closure
    change (normalizedLaw volume (weight β z V H)).map (fun U => H U / β)
      (Set.Icc (-K) K)ᶜ = 0
    rw [Measure.map_apply (by fun_prop) measurableSet_Icc.compl]
    rw [show (fun U => H U / β) ⁻¹' (Set.Icc (-K) K)ᶜ = ∅ from
      Set.eq_empty_of_forall_notMem fun U hu => hu (abs_le.mp (h U)), measure_empty]

/-- The gap assumption is a probability estimate at finite volume.
In particular no support restriction on the finite-volume law is required. -/
def Concentrates (K δ : ℝ) (ν : ℕ → ProbabilityMeasure ℝ) : Prop :=
  ∀ ε > (0:ℝ), Tendsto (fun j => (ν j : Measure ℝ)
    (Set.Icc (-ε) ε ∪ Set.Icc δ K)ᶜ) atTop (𝓝 0)

lemma Concentrates.support {K δ : ℝ} {ν : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (h : Concentrates K δ ν) (ht : Tendsto ν atTop (𝓝 μ)) :
    ∀ᵐ y ∂(μ : Measure ℝ), y = 0 ∨ y ∈ Set.Icc δ K := by
  have ha (ε : ℝ) (he : 0 < ε) : ∀ᵐ y ∂(μ : Measure ℝ),
      y ∈ Set.Icc (-ε) ε ∪ Set.Icc δ K := by
    rw [ae_iff]
    exact le_antisymm ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht
      (isClosed_Icc.union isClosed_Icc).isOpen_compl).trans (h ε he).liminf_eq.le) (by simp)
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => ha (1/(n+1)) (by positivity))] with y hy
  by_cases h0 : y = 0
  · exact Or.inl h0
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (abs_pos.mpr h0)
  exact Or.inr ((hy n).resolve_left (fun hm => hn.not_ge (abs_le.mpr hm)))

lemma vacuum_probability {K δ : ℝ} (hd : 0 < δ)
    {ν : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (ht : Tendsto ν atTop (𝓝 μ))
    (h : ∀ᵐ y ∂(μ : Measure ℝ), y = 0 ∨ y ∈ Set.Icc δ K) :
    Tendsto (fun j => (ν j : Measure ℝ) (Set.Iic (δ/2))) atTop
      (𝓝 ((μ : Measure ℝ) {0})) := by
  have he : Set.Iic (δ/2) =ᵐ[(μ : Measure ℝ)] ({0} : Set ℝ) := by
    filter_upwards [h] with y hy
    change (y ≤ δ/2) = (y = 0)
    rcases hy with rfl | hy
    · simp
      positivity
    · exact propext (iff_of_false (by linarith [hy.1]) (by linarith [hy.1]))
  rw [← measure_congr he]
  apply ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht
  rw [frontier_Iic]
  suffices hh : ∀ᵐ y ∂(μ : Measure ℝ), y ≠ δ/2 by
    simpa [ae_iff] using hh
  filter_upwards [h] with y hy
  rcases hy with rfl | hy
  · linarith
  · linarith [hy.1]

/-- If the finite-volume probability in the gap tends to zero and
the vacuum fraction stays positive, every fixed axial readout has the
same limit as the identity. Only the identity-law convergence must be
provided. The final conclusion also gives the limiting vacuum fraction. -/
theorem law_stability {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    (n : ℕ → ℕ) (β g z : ℕ → ℝ) (l : ∀ j, Link 4 (n j)) (a : ℕ → Frame)
    (A : ∀ j, Finset (Face (n j)))
    (H : ∀ j, Finset (Face (n j)) → C(Field (doubleIndex (n j)),ℝ))
    (μ : ProbabilityMeasure ℝ)
    (hg : Tendsto g atTop (𝓝[≠] 0))
    (hscore : ∀ j U, |H j (A j) U / β j| ≤ K)
    (hprice : ∀ s : ℝ, s ≤ 0 → ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ThirdBudget (A j)
        (changes (l j) (a j) (g j) (β j) (z j+s/β j) (H j)) (g j) (ε j)) :
    let ν (u : ℝ) (j : ℕ) := probe (l j) (a j) (g j) (β j) (z j) (H j (A j)) u
    (∀ u ∈ Set.Icc (0:ℝ) 1, Concentrates K δ (ν u)) →
    (∃ p : ENNReal, 0 < p ∧ ∀ᶠ j in atTop, p ≤ (ν 0 j : Measure ℝ) (Set.Iic (δ/2))) →
    Tendsto (ν 0) atTop (𝓝 μ) →
    ∀ t ∈ Set.Icc (0:ℝ) 1, Tendsto (ν t) atTop (𝓝 μ) ∧
      Tendsto (fun j => (ν t j : Measure ℝ) (Set.Iic (δ/2))) atTop (𝓝 ((μ : Measure ℝ) {0})) := by
  intro ν hgap hmass h0 t ht
  have hs := (hgap 0 ⟨le_rfl,zero_le_one⟩).support h0
  suffices hv : Tendsto (ν t) atTop (𝓝 μ) from ⟨hv,vacuum_probability hδ hv hs⟩
  rcases ht.1.eq_or_lt with he | hpos
  · rwa [← he]
  obtain ⟨p,hp,hp'⟩ := hmass
  have hatom : 0 < (μ : Measure ℝ).real {0} :=
    ENNReal.toReal_pos (hp.trans_le (ge_of_tendsto (vacuum_probability hδ h0 hs) hp')).ne'
      (measure_ne_top _ _)
  obtain ⟨N,hN,rigid⟩ := law_rigidity hK hδ
  let u (k : ℕ) := t * √(k / (N:ℝ))
  have hu0 : u 0 = 0 := by simp [u]
  have huN : u N = t := by
    simp only [u,div_self (by positivity : (N:ℝ) ≠ 0),sqrt_one,mul_one]
  have hu (k : ℕ) (hk : k ≤ N) : u k ∈ Set.Icc (0:ℝ) 1 := grid_mem hN ht hk
  obtain ⟨C,hC,hmem⟩ := compact_laws K
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  let row (j k : ℕ) := ν (u k) (ψ j)
  obtain ⟨ρ,_,φ,hφ,hρ⟩ := (isCompact_pi_infinite (s := fun _ : ℕ => C) (fun _ => hC)).tendsto_subseq
    (x := row) (fun j k => hmem _ _ _ _ (hscore (ψ j)))
  let σ := ψ ∘ φ
  have hσ : Tendsto σ atTop atTop := hψ.comp hφ.tendsto_atTop
  have hr (k : ℕ) : Tendsto (fun j => ν (u k) (σ j)) atTop (𝓝 (ρ k)) :=
    tendsto_pi_nhds.mp hρ k
  have hz : ρ 0 = μ := tendsto_nhds_unique (by simpa only [hu0,Function.comp_def] using hr 0)
    (h0.comp hσ)
  have he : ρ N = ρ 0 := by
    refine rigid (n ∘ σ) (β ∘ σ) (g ∘ σ) (z ∘ σ) (fun j => l (σ j)) (a ∘ σ)
      (fun j => A (σ j)) (fun j => H (σ j)) t hpos ht.2 ρ (hg.comp hσ)
      (Eventually.of_forall fun j U => (abs_le.mp (hscore (σ j) U)).1) ?_
      (fun k _ => hr k) ?_ (by rwa [hz]) N le_rfl
    · intro s h
      obtain ⟨ε,hε,hb⟩ := hprice s h
      exact ⟨ε ∘ σ,hε.comp hσ,hσ.eventually hb⟩
    · intro k hk
      have hh : Concentrates K δ (fun j => ν (u k) (σ j)) :=
        fun e he => (hgap _ (hu k hk) e he).comp hσ
      exact hh.support (hr k)
  exact ⟨φ,by simpa only [huN,he,hz,σ,Function.comp_def] using hr N⟩

open WilsonCollectiveResponse (peaks generatedCost_lower kernel_peak coupled_pos)
open SU2WilsonAveragedClassical (classicalAction)

/-- Logarithmic cost of the normalizer relative to the reference
kernel peaks. No independence of the two blocking steps is assumed. -/
def overhead (β z : ℝ) (V : Field n) (H : C(Field (doubleIndex n),ℝ)) :=
  peaks (doubleIndex n) β + peaks n β - Real.log (∫ U, weight β z V H U)

/-- Transfer a deterministic price on every fine lift of a bad
event to a probability under the actual tilted conditional law. -/
theorem event_bound {β z c : ℝ} (hβ : 0 ≤ β) (V : Field n) (H : C(Field (doubleIndex n),ℝ))
    {S : Set (Field (doubleIndex n))} (hS : MeasurableSet S)
    (h : ∀ U ∈ S, ∀ W, β*c + z*H U ≤ β * classicalAction 4 U W) :
    tilted β z V H S ≤ ENNReal.ofReal (Real.exp (overhead β z V H - β*c)) := by
  let L := Real.exp (overhead β z V H - β*c)
  rw [tilted,normalizedLaw,withDensity_apply _ hS]
  refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal L) hS ?_).trans ?_
  case refine_2 =>
    rw [setLIntegral_const]
    exact mul_le_of_le_one_right' prob_le_one
  intro U hU
  have hc := generatedCost_lower hβ U (h U hU)
  change β*c + z*H U ≤ peaks (doubleIndex n) β - Real.log (coupledDensity _ 4 β U) at hc
  have hp := kernel_peak hβ V U
  rw [← Real.log_le_log_iff (density_pos _ _ _) (exp_pos _),Real.log_exp] at hp
  have hn := WilsonBlockElimination.partition_pos volume _ (weight_pos β z V H)
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.log_le_log_iff (div_pos (weight_pos β z V H U) hn) (exp_pos _),
    Real.log_exp, Real.log_div (weight_pos β z V H U).ne' hn.ne']
  change Real.log (coupledDensity _ 4 β U * density n (4*β) (V,U) *
    Real.exp ((1-(1-z))*H U)) - _ ≤ _
  rw [Real.log_mul (mul_pos (coupled_pos β U) (density_pos _ _ _)).ne' (exp_pos _).ne',
    Real.log_mul (coupled_pos β U).ne' (density_pos _ _ _).ne',Real.log_exp]
  unfold overhead
  linarith only [hc,hp]

/-- At threshold 1.3 the joint factor 24 gives energy at least
13/240. On the complement the soft cap costs at most 3/5 of the
classical energy. The square bound is only needed there. -/
structure Separation (β C : ℝ) (H : C(Field (doubleIndex n),ℝ))
    (B : Set (Field (doubleIndex n))) : Prop where
  large : ∀ U ∈ B, ∀ W, 13/240 ≤ classicalAction 4 U W
  small : ∀ U ∉ B, ∀ W, H U / β ≤ 3/5 * classicalAction 4 U W
  square : ∀ U ∉ B, ∀ W, (H U / β)^2 ≤ C * classicalAction 4 U W

open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_apply)

def activated (A : Finset (Face n)) :=
  {U : Field (doubleIndex n) | ∃ p ∈ A, 13/10 < plaquetteAction p U}

lemma activated_measurable (A : Finset (Face n)) : MeasurableSet (activated A) := by
  simp only [activated,Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun p => MeasurableSet.inter
    (by by_cases hp : p ∈ A <;> simp [hp])
    (measurableSet_lt measurable_const (plaquetteAction p).continuous.measurable)

/-- A facewise square envelope and the regular-chart upper bound
suffice for the actual simultaneous score. Only one joint energy
estimate is charged, including when several marks share a link. -/
theorem separation_of_face_bounds {β L m : ℝ} (hL : 0 ≤ L)
    (F : Face n → C(ℝ,ℝ)) (A : Finset (Face n)) (hm : (A.card : ℝ) ≤ m)
    (hf : ∀ p ∈ A, ∀ y ∈ Set.Icc (0:ℝ) (13/10),
      F p (β*y) / β ≤ y/40 ∧ (F p (β*y) / β)^2 ≤ L * y) :
    Separation β (m * L * 24) (value β F A) (activated A) := by
  have hcost := WilsonAntipodalEnergy.PairCharge.marked_le A
  have hn (U : Field (doubleIndex n)) (p : Face n) : 0 ≤ plaquetteAction p U := by
    rw [plaquetteAction_apply]
    exact (potential_bounds _).1
  have he (U : Field (doubleIndex n)) (hu : U ∉ activated A) (p : Face n) (hp : p ∈ A) :=
    hf p hp _ ⟨hn U p,le_of_not_gt fun h => hu ⟨p,hp,h⟩⟩
  have hsum (U : Field (doubleIndex n)) :
      value β F A U / β = ∑ p ∈ A, F p (β*plaquetteAction p U) / β :=
    sum_div A _ β
  constructor
  · intro U hu W
    obtain ⟨p,hp,h⟩ := hu
    have h' := (single_le_sum (f := fun q => plaquetteAction q U)
      (fun q _ => hn U q) hp).trans (hcost U W)
    linarith only [h,h']
  · intro U hu W
    rw [hsum]
    have h := sum_le_sum (s := A) (fun p hp => (he U hu p hp).1)
    rw [← sum_div A _ (40:ℝ)] at h
    linarith only [h,hcost U W]
  · intro U hu W
    rw [hsum]
    have h := sum_le_sum (s := A) (fun p hp => (he U hu p hp).2)
    rw [← mul_sum] at h
    refine (sq_sum_le_card_mul_sum_sq (s:=A) (f:=fun p => F p (β*plaquetteAction p U)/β)).trans ?_
    have hm' := (Nat.cast_nonneg A.card).trans hm
    calc
      _ ≤ m * (L * (24 * classicalAction 4 U W)) := mul_le_mul hm
        (h.trans (mul_le_mul_of_nonneg_left (hcost U W) hL))
        (sum_nonneg fun _ _ => sq_nonneg _) hm'
      _ = _ := by ring

def clearance (C ε : ℝ) := min (13/480) (2/5 * (ε^2 / C))

theorem clearance_pos {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) : 0 < clearance C ε :=
  lt_min (by norm_num) (by positivity)

theorem Separation.energy {β C z ε : ℝ} {H : C(Field (doubleIndex n),ℝ)}
    {B : Set (Field (doubleIndex n))} (h : Separation β C H B)
    (hβ : 0 < β) (hC : 0 < C) (hz : z ∈ Set.Icc (0:ℝ) 1) (hε : 0 < ε)
    (U : Field (doubleIndex n))
    (hu : (U ∈ B → H U / β ≤ 13/480) ∧ (U ∉ B → ε ≤ |H U / β|))
    (W : Field (doubleIndex (doubleIndex n))) :
    β * clearance C ε + z * H U ≤ β * classicalAction 4 U W := by
  rw [show β * clearance C ε + z * H U = β * (clearance C ε + z * (H U / β)) from
    by field_simp]
  apply mul_le_mul_of_nonneg_left _ hβ.le
  by_cases hb : U ∈ B
  · have hl := (mul_le_mul_of_nonneg_left (hu.1 hb) hz.1).trans
      (mul_le_of_le_one_left (by norm_num : (0:ℝ) ≤ 13/480) hz.2)
    exact (add_le_add (min_le_left _ _) hl).trans (by linarith only [h.large U hb W])
  · have hc : ε^2 / C ≤ classicalAction 4 U W := by
      rw [div_le_iff₀ hC,mul_comm]
      have hq := pow_le_pow_left₀ hε.le (hu.2 hb) 2
      rw [sq_abs] at hq
      exact hq.trans (h.square U hb W)
    have h0 := le_trans (by positivity : 0 ≤ ε^2 / C) hc
    have hl := (mul_le_mul_of_nonneg_left (h.small U hb W) hz.1).trans
      (mul_le_of_le_one_left (by positivity : 0 ≤ 3/5*classicalAction 4 U W) hz.2)
    exact (add_le_add (min_le_right _ _) hl).trans (by linarith only [hc])

theorem Separation.gap {β z C K ε : ℝ} {H : C(Field (doubleIndex n),ℝ)}
    {B : Set (Field (doubleIndex n))} (h : Separation β C H B)
    (hβ : 0 < β) (hC : 0 < C) (hz : z ∈ Set.Icc (0:ℝ) 1) (hε : 0 < ε)
    (hk : ∀ U, H U / β ≤ K) (V : Field n) :
    (law β z V H : Measure ℝ) (Set.Icc (-ε) ε ∪ Set.Icc (13/480) K)ᶜ ≤
      ENNReal.ofReal (Real.exp (overhead β z V H - β * clearance C ε)) := by
  let S := (Set.Icc (-ε) ε ∪ Set.Icc (13/480) K)ᶜ
  have hs : MeasurableSet S := (measurableSet_Icc.union measurableSet_Icc).compl
  have hm : Measurable (fun U => H U / β) := by fun_prop
  change (tilted β z V H).map (fun U => H U / β) S ≤ _
  rw [Measure.map_apply hm hs]
  apply event_bound hβ.le V H (hm hs)
  intro U hu
  have ho : H U / β ∉ Set.Icc (-ε) ε ∪ Set.Icc (13/480) K := hu
  exact h.energy hβ hC hz hε U
    ⟨fun _ => le_of_not_gt fun h' => ho (Or.inr ⟨h'.le,hk U⟩),
     fun _ => le_of_not_gt fun h' => ho (Or.inl (abs_le.mp h'.le))⟩

theorem Separation.mismatch {β z C : ℝ} {H : C(Field (doubleIndex n),ℝ)}
    {B : Set (Field (doubleIndex n))} (h : Separation β C H B)
    (hβ : 0 < β) (hC : 0 < C) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hB : MeasurableSet B) (V : Field n) :
    tilted β z V H (symmDiff B {U | 13/960 < H U / β}) ≤
      ENNReal.ofReal (Real.exp (overhead β z V H - β * clearance C (13/960))) := by
  have hs : MeasurableSet {U | 13/960 < H U / β} := measurableSet_lt (by fun_prop) (by fun_prop)
  rw [Set.symmDiff_def]
  apply event_bound hβ.le V H ((hB.diff hs).union (hs.diff hB))
  intro U hu
  apply h.energy hβ hC hz (by norm_num) U
  rcases hu with hu | hu
  · have hl : H U / β ≤ 13/960 := not_lt.mp hu.2
    exact ⟨fun _ => by linarith only [hl],fun hm => (hm hu.1).elim⟩
  · exact ⟨fun hm => (hu.2 hm).elim,fun _ => le_trans
      (show 13/960 ≤ H U / β from le_of_lt hu.1) (le_abs_self _)⟩

private lemma exp_limit {β a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hβ : Tendsto β atTop atTop)
    (ha : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, a j ≤ ε * β j) :
    Tendsto (fun j => ENNReal.ofReal (Real.exp (a j - β j*c))) atTop (𝓝 0) := by
  have h : Tendsto (fun j => a j - β j*c) atTop atBot := by
    refine tendsto_atBot_mono' _ ?_ (tendsto_neg_atTop_atBot.comp
      (hβ.const_mul_atTop (half_pos hc)))
    filter_upwards [ha (c/2) (half_pos hc)] with j hj
    change a j - β j*c ≤ -(c/2 * β j)
    linarith only [hj]
  simpa only [ENNReal.ofReal_zero,Function.comp_def] using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp h)

/-- The only volume-dependent estimate needed here is that the
logarithmic overhead is sublinear in the inverse temperature.
The event can vary with the volume. -/
theorem concentration {n : ℕ → ℕ} {β z : ℕ → ℝ} {C K : ℝ}
    (V : ∀ j, Field (n j)) (H : ∀ j, C(Field (doubleIndex (n j)),ℝ))
    (B : ∀ j, Set (Field (doubleIndex (n j)))) (hC : 0 < C)
    (hβ : Tendsto β atTop atTop)
    (hz : ∀ᶠ j in atTop, z j ∈ Set.Icc (0:ℝ) 1)
    (hk : ∀ᶠ j in atTop, ∀ U, H j U / β j ≤ K)
    (h : ∀ᶠ j in atTop, Separation (β j) C (H j) (B j))
    (hB : ∀ j, MeasurableSet (B j))
    (ha : ∀ ε > (0:ℝ), ∀ᶠ j in atTop,
      overhead (β j) (z j) (V j) (H j) ≤ ε * β j) :
    Concentrates K (13/480) (fun j => law (β j) (z j) (V j) (H j)) ∧
    Tendsto (fun j => tilted (β j) (z j) (V j) (H j)
      (symmDiff (B j) {U | 13/960 < H j U / β j})) atTop (𝓝 0) := by
  constructor
  · intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (exp_limit (clearance_pos hC hε) hβ ha) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hz,h,hk,hβ.eventually (eventually_gt_atTop 0)] with j hj he hs hp
    exact he.gap hp hC hj hε hs (V j)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (exp_limit (clearance_pos hC (by norm_num : (0:ℝ) < 13/960)) hβ ha)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hz,h,hβ.eventually (eventually_gt_atTop 0)] with j hj he hp
    exact he.mismatch hp hC hj (hB j) (V j)


open SU2WilsonAveragedClassical (softPenalty kernelCorrection kernelCorrection_le_log
  sum_relativeKernelCost_eq_log_density relativeKernelCost_le relativeKernelCost_ge)
open SU2WilsonAveragedFiniteEnergy (log_density_difference_le fieldChordDistance
  fieldChordDistance_nonneg fieldChordDistance_self)
open WilsonHolonomyMarginal (finePrice generatedCost_upper evaluation price price_le
  log_coupled_le chord_symm PriceBound)

/-- Exact classical energy of a two-step history with readout V. -/
def energy (V : Field n) (U : Field (doubleIndex n))
    (W : Field (doubleIndex (doubleIndex n))) :=
  classicalAction 4 U W + 4*softPenalty V U

def lastPrice (n : ℕ) (β : ℝ) :=
  (Fintype.card (Link 4 n):ℝ)*kernelCorrection (4*β)

def readoutPrice (n : ℕ) (β : ℝ) :=
  finePrice (doubleIndex n) β + lastPrice n β + WilsonHolonomyMarginal.price (doubleIndex n) (117*β)

lemma kernel_interval {β : ℝ} (hβ : 0 ≤ β) (V : Field n) (U : Field (doubleIndex n)) :
    peaks n β - log (density n (4*β) (V,U)) - (4*β)*softPenalty V U ∈
      Set.Icc (0:ℝ) (lastPrice n β) := by
  have hs : 0 ≤ 4*β := by positivity
  have hl := sum_le_sum (s := univ) (fun l _ =>
    relativeKernelCost_ge hs (SU2WilsonAveragedPaths.norm_mean_le U l) (V l))
  have hu := sum_le_sum (s := univ) (fun l _ =>
    relativeKernelCost_le hs (SU2WilsonAveragedPaths.mean U l) (V l))
  rw [← mul_sum,sum_relativeKernelCost_eq_log_density] at hl
  rw [sum_relativeKernelCost_eq_log_density,sum_add_distrib,← mul_sum,sum_const,card_univ,
    nsmul_eq_mul] at hu
  unfold peaks lastPrice softPenalty
  constructor <;> linarith only [hl,hu]

lemma log_weight (β z : ℝ) (V : Field n) (H : C(Field (doubleIndex n),ℝ))
    (U : Field (doubleIndex n)) :
    log (weight β z V H U) = log (coupledDensity (doubleIndex n) 4 β U) +
      log (density n (4*β) (V,U)) + z*H U := by
  change log (coupledDensity _ 4 β U * density n (4*β) (V,U) *
    Real.exp ((1-(1-z))*H U)) = _
  rw [Real.log_mul (mul_pos (coupled_pos β U) (density_pos _ _ _)).ne' (Real.exp_pos _).ne',
    Real.log_mul (coupled_pos β U).ne' (density_pos _ _ _).ne',Real.log_exp,sub_sub_cancel]

/-- Trial histories may have any concentration of the middle score.
Only the downwards variation from that particular history is used. -/
theorem trial_price {β z : ℝ} (hβ : 0 ≤ β) (V : Field n)
    (H : C(Field (doubleIndex n),ℝ)) (U : Field (doubleIndex n))
    (W : Field (doubleIndex (doubleIndex n)))
    (hs : ∀ X, z*H U - z*H X ≤ 48*β * fieldChordDistance X U) :
    overhead β z V H ≤ β * energy V U W - z*H U + readoutPrice n β := by
  have he := evaluation U (117*β) (weight β z V H).continuous (weight_pos β z V H) (by
    intro X
    have hc := log_coupled_le hβ U X
    rw [chord_symm U X] at hc
    have hd := log_density_difference_le (show 0 ≤ 4*β by positivity) V V U X
    rw [fieldChordDistance_self,mul_zero,add_zero,chord_symm U X] at hd
    rw [log_weight,log_weight]
    linarith only [hc,(abs_le.mp hd).2,hs X])
  rw [log_weight] at he
  have hu := generatedCost_upper hβ U W
  change peaks (doubleIndex n) β - log (coupledDensity _ 4 β U) ≤ _ at hu
  unfold overhead energy readoutPrice
  linarith only [hu,(kernel_interval hβ V U).2,he]

theorem overhead_lower {β z c : ℝ} (hβ : 0 ≤ β) (V : Field n)
    (H : C(Field (doubleIndex n),ℝ))
    (hl : ∀ U W, c ≤ β * energy V U W - z*H U) : c ≤ overhead β z V H := by
  have hu : (∫ U, weight β z V H U) ≤ Real.exp (peaks (doubleIndex n) β + peaks n β - c) := by
    refine (integral_mono (CompactTransferGap.IntegralKernel.integrable_continuous_fun
      volume (weight β z V H).continuous) (integrable_const (Real.exp (peaks (doubleIndex n) β + peaks n β - c))) ?_).trans ?_
    case refine_2 => simp
    intro U
    have he := generatedCost_lower hβ U (L := c + z * H U - 4*β*softPenalty V U) (by
      intro W
      have h := hl U W
      unfold energy at h
      linarith only [h])
    change c + z*H U - 4*β*softPenalty V U ≤
      peaks (doubleIndex n) β - log (coupledDensity _ 4 β U) at he
    rw [← log_le_log_iff (weight_pos β z V H U) (Real.exp_pos _),Real.log_exp,log_weight]
    linarith only [he,(kernel_interval hβ V U).1]
  rw [← log_le_log_iff (WilsonBlockElimination.partition_pos volume _ (weight_pos β z V H))
    (Real.exp_pos _),Real.log_exp] at hu
  unfold overhead
  linarith only [hu]


theorem readoutPrice_le (n : ℕ) {β : ℝ} (hβ : 1 ≤ β) :
    readoutPrice n β ≤ (357/32 + 561/8*log (117*β)) * ((doubleIndex (doubleIndex n):ℝ)+3)^4 := by
  have ha := WilsonHolonomyMarginal.price_le (doubleIndex (doubleIndex n))
    (show 1 ≤ 71*β by linarith)
  have hc := WilsonHolonomyMarginal.price_le (doubleIndex n) (show 1 ≤ 117*β by linarith)
  have hk := kernelCorrection_le_log (show 1 ≤ 4*β by linarith)
  have h₁ := Real.log_le_log (show 0 < 71*β by linarith) (show 71*β ≤ 117*β by linarith)
  have h₂ := Real.log_le_log (show 0 < 4*β by linarith) (show 4*β ≤ 117*β by linarith)
  have hx (m : ℕ) := mul_le_mul_of_nonneg_left (hk.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left h₂ (by norm_num)) _))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Link 4 m)))
  have ht := ha.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left h₁ (by norm_num)) _) (by positivity))
  refine (add_le_add (add_le_add (add_le_add ht (hx (doubleIndex n))) (hx n)) hc).trans_eq ?_
  simp only [WilsonHolonomyMarginal.link_count,doubleIndex]
  push_cast
  ring

theorem readoutPrice_window {r β : ℝ} (hr : 1 ≤ r)
    (hn : (doubleIndex (doubleIndex n):ℝ)+3 ≤ r^4) (hβ : r^18 ≤ β) :
    readoutPrice n β ≤ 1280/r * β := by
  have hr' : 0 < r := by linarith
  have h₁ : 1 ≤ β := (one_le_pow₀ hr).trans hβ
  have hp : 0 < β := by linarith
  refine (readoutPrice_le n h₁).trans ?_
  have hv : 1 ≤ β/r^18 := (one_le_div (by positivity)).mpr hβ
  have hu : 1 ≤ r * (β/r^18) := one_le_mul_of_one_le_of_one_le hr hv
  have hw := WilsonHolonomyMarginal.log_window (a := 117) (by norm_num) (by norm_num) hr hβ
  calc
    _ ≤ 1280*r*(β/r^18) * (r^4)^4 := mul_le_mul
      (by linarith only [hu,hw]) (pow_le_pow_left₀ (by positivity) hn _)
      (by positivity) (by positivity)
    _ = _ := by field_simp


lemma axis_energy (l : Link 4 n) (a : Frame) (g t : ℝ) :
    energy (axis l a g t) 1 1 ≤ 2*(g*t)^2 := by
  have he : classicalAction 4 (1 : Field (doubleIndex n)) 1 = 0 := by
    simp [classicalAction,SU2WilsonAveragedLimit.softPenalty_one,SU2WilsonAveragedLimit.action_one]
  rw [energy,he,zero_add,softPenalty,sum_eq_single l]
  · rw [SU2WilsonAveragedLimit.mean_one,SU2WilsonAveragedClassical.pairing_one,norm_one]
    simp only [axis,WilsonOrderedLie.rotateLink,ite_true,Pi.one_apply,mul_one,
      WilsonKernelOutputResponse.quaternion_flow,Quaternion.re_add,Quaternion.re_smul,
      WilsonKernelOutputResponse.generator_re,Quaternion.re_one,smul_eq_mul,mul_zero,add_zero]
    linarith only [Real.one_sub_sq_div_two_le_cos (x := g*t)]
  · intro j _ hj
    rw [SU2WilsonAveragedLimit.mean_one,SU2WilsonAveragedClassical.pairing_one,norm_one]
    simp [axis,WilsonOrderedLie.rotateLink,hj,quaternion_one]
  · simp

theorem overhead_axis {β z g t : ℝ} (hβ : 0 ≤ β) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (l : Link 4 n) (a : Frame) (H : C(Field (doubleIndex n),ℝ))
    (hf : ∀ X, -(48*β*fieldChordDistance X 1) ≤ H X) (h0 : H 1 = 0) :
    overhead β z (axis l a g t) H ≤ 2*β*(g*t)^2 + readoutPrice n β := by
  refine (trial_price hβ _ _ 1 1 ?_).trans ?_
  · intro X
    rw [h0,mul_zero,zero_sub,← mul_neg]
    have hm : -H X ≤ 48*β*fieldChordDistance X 1 := neg_le.mp (hf X)
    refine (mul_le_mul_of_nonneg_left hm hz.1).trans ?_
    · exact mul_le_of_le_one_left
        (mul_nonneg (by positivity) (fieldChordDistance_nonneg _ _)) hz.2
  · rw [h0,mul_zero,sub_zero]
    linarith only [mul_le_mul_of_nonneg_left (axis_energy l a g t) hβ]

def scores (β : ℝ) (P : Face n → C(ℝ,ℝ)) (A : Finset (Face n)) :=
  value β (fun p => WilsonHolonomyMarginal.remainder β p (P p)) A

theorem scores_overhead {β z g t : ℝ} (hβ : 0 < β) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (l : Link 4 n) (a : Frame) (P : Face n → C(ℝ,ℝ)) (A : Finset (Face n))
    (hP : ∀ p ∈ A, PriceBound β (P p)) :
    overhead β z (axis l a g t) (scores β P A) ≤ 2*β*(g*t)^2 + readoutPrice n β := by
  have hh (X : Field (doubleIndex n)) := WilsonHolonomyMarginal.value_abs hβ P A hP X
  refine overhead_axis hβ.le hz l a _ (fun X => (abs_le.mp (hh X)).1) ?_
  have h := hh 1
  rw [fieldChordDistance_self,mul_zero,abs_nonpos_iff] at h
  exact h


/-- The subtracted polynomial and the one-face small-angle comparison
are the only score inputs. -/
structure RegularScores (β : ℝ) (P : Face n → C(ℝ,ℝ)) (A : Finset (Face n)) : Prop where
  bounded : ∀ p ∈ A, PriceBound β (P p)
  regular : ∀ p ∈ A, ∀ y ∈ Set.Icc (0:ℝ) (13/10),
    WilsonHolonomyMarginal.remainder β p (P p) (β*y) / β ≤ y/40

theorem RegularScores.separation {β m : ℝ} (hβ : 0 < β) {P : Face n → C(ℝ,ℝ)}
    {A : Finset (Face n)} (h : RegularScores β P A) (hm : (A.card:ℝ) ≤ m) :
    Separation β (m*128*24) (scores β P A) (activated A) := by
  refine separation_of_face_bounds (by norm_num : (0:ℝ) ≤ 128) _ _ hm ?_
  intro p hp y hy
  have he := WilsonHolonomyMarginal.square_bound hβ p (P p)
    (show y ∈ Set.Icc (0:ℝ) 2 from ⟨hy.1,by linarith only [hy.2]⟩) (h.bounded p hp y
      ⟨hy.1,by linarith only [hy.2]⟩)
  exact ⟨h.regular p hp y hy,by linarith only [he]⟩

theorem RegularScores.absolute {β m : ℝ} (hβ : 0 < β) {P : Face n → C(ℝ,ℝ)}
    {A : Finset (Face n)} (h : RegularScores β P A) (hm : (A.card:ℝ) ≤ m)
    (U : Field (doubleIndex n)) : |scores β P A U / β| ≤ 16*m := by
  change |(∑ p ∈ A, WilsonHolonomyMarginal.remainder β p (P p) (β*plaquetteAction p U)) / β| ≤ _
  rw [sum_div]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ A, (16:ℝ) := by
      refine sum_le_sum (fun p hp => ?_)
      have hy : plaquetteAction p U ∈ Set.Icc (0:ℝ) 2 := by
        rw [plaquetteAction_apply]
        exact potential_bounds _
      have he := WilsonHolonomyMarginal.square_bound hβ p (P p) hy (h.bounded p hp _ hy)
      rw [abs_le]
      apply abs_le_of_sq_le_sq' <;> linarith only [he,hy.2]
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; linarith only [hm]

/-- Every thermal readout in the growing window has a limiting score
support gap. All signs of the large-angle residual are allowed. -/
theorem scores_concentration {n : ℕ → ℕ} {r β z g : ℕ → ℝ} {m : ℝ}
    (l : ∀ j, Link 4 (n j)) (a : ℕ → Frame)
    (A : ∀ j, Finset (Face (n j))) (P : ∀ j, Face (n j) → C(ℝ,ℝ))
    (hm : 0 < m) (hr : Tendsto r atTop atTop) (hg : Tendsto g atTop (𝓝 0))
    (hβ : Tendsto β atTop atTop) (hw : ∀ᶠ j in atTop,
      (doubleIndex (doubleIndex (n j)):ℝ)+3 ≤ (r j)^4 ∧ (r j)^18 ≤ β j)
    (hz : ∀ᶠ j in atTop, z j ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ᶠ j in atTop, RegularScores (β j) (P j) (A j) ∧ ((A j).card:ℝ) ≤ m) (t : ℝ) :
    let H j := scores (β j) (P j) (A j)
    Concentrates (16*m) (13/480) (fun j => probe (l j) (a j) (g j) (β j) (z j) (H j) t) ∧
    Tendsto (fun j => tilted (β j) (z j) (axis (l j) (a j) (g j) t) (H j)
      (symmDiff (activated (A j)) {U | 13/960 < H j U / β j})) atTop (𝓝 0) := by
  let H j := scores (β j) (P j) (A j)
  refine concentration (C := m*128*24) (fun j => axis (l j) (a j) (g j) t) H
    (fun j => activated (A j)) (by positivity) hβ hz ?_ ?_ (fun _ => activated_measurable _) ?_
  · filter_upwards [hp,hβ.eventually (eventually_gt_atTop 0)] with j hj hb U
    exact (le_abs_self _).trans (hj.1.absolute hb hj.2 U)
  · filter_upwards [hp,hβ.eventually (eventually_gt_atTop 0)] with j hj hb
    exact hj.1.separation hb hj.2
  intro ε hε
  have he : Tendsto (fun j => 2*(g j*t)^2 + 1280/r j) atTop (𝓝 0) := by
    simpa using (((hg.mul_const t).pow 2).const_mul 2).add
      (tendsto_const_nhds.div_atTop hr (a := (1280:ℝ)))
  filter_upwards [hp,hw,hβ.eventually (eventually_gt_atTop 0),hr.eventually
    (eventually_ge_atTop 1),hz,he.eventually (gt_mem_nhds hε)] with j hj hw' hb hr' hz' he'
  have hu := scores_overhead (g := g j) (t := t) hb hz' (l j) (a j) _ _ hj.1.bounded
  exact hu.trans (by linarith only [readoutPrice_window hr' hw'.1 hw'.2,
    mul_le_mul_of_nonneg_right he'.le hb.le])


/-- The order-four subtraction can be anisotropic. Only its Lipschitz
cost on the physical interval is used for trial fields. -/
def Subtraction (β : ℝ) (P : C(ℝ,ℝ)) :=
  ∀ x ∈ Set.Icc (0:ℝ) 2, ∀ y ∈ Set.Icc (0:ℝ) 2, |P (β*x) - P (β*y)| ≤ 4*β*|x-y|

private theorem score_upper {β : ℝ} (hβ : 0 < β) (p : Face n) (P : C(ℝ,ℝ))
    (hP : Subtraction β P) (U X : Field (doubleIndex n)) :
    WilsonHolonomyMarginal.remainder β p P (β*plaquetteAction p U) -
      WilsonHolonomyMarginal.remainder β p P (β*plaquetteAction p X) ≤
      8*β*∑ i, SU2WilsonAveragedFiniteEnergy.fieldChord X U (StrongCouplingCrossing.linkAt p i) := by
  let f := WilsonHolonomyMarginal.loop p
  have ha := WilsonHolonomyMarginal.log_mass_le hβ.le p (f X) (f U)
  have hc := SU2WilsonAveragedFiniteEnergy.potential_difference_le (f X) (f U)
  have hd := SU2WilsonAveragedFiniteEnergy.norm_holonomy_difference_le
    (fun i => X (StrongCouplingCrossing.linkAt p i)) (fun i => U (StrongCouplingCrossing.linkAt p i))
  have he := (abs_le.mp (hP _ (potential_bounds (f X)) _ (potential_bounds (f U)))).2
  have h₁ : ‖quaternion (f X)-quaternion (f U)‖ ≤
      ∑ i, SU2WilsonAveragedFiniteEnergy.fieldChord X U (StrongCouplingCrossing.linkAt p i) := hd
  simp only [WilsonHolonomyMarginal.remainder,ContinuousMap.sub_apply,
    WilsonHolonomyMarginal.radial_loop hβ.ne']
  rw [plaquetteAction_apply,plaquetteAction_apply]
  change (WilsonHolonomyMarginal.action β p (f U) - P (β*potential (f U))) -
    (WilsonHolonomyMarginal.action β p (f X) - P (β*potential (f X))) ≤ _
  unfold WilsonHolonomyMarginal.action
  linarith only [ha,he,mul_le_mul_of_nonneg_left hc hβ.le,mul_le_mul_of_nonneg_left h₁ hβ.le]

theorem scores_trial {β z : ℝ} (hβ : 0 < β) (hz : z ∈ Set.Icc (0:ℝ) 1) (V : Field n)
    (P : Face n → C(ℝ,ℝ)) (A : Finset (Face n)) (hP : ∀ p ∈ A, Subtraction β (P p))
    (U : Field (doubleIndex n)) (W : Field (doubleIndex (doubleIndex n))) :
    overhead β z V (scores β P A) ≤
      β * energy V U W - z * scores β P A U + readoutPrice n β := by
  apply trial_price hβ.le
  intro X
  have hs := sum_le_sum (s := A) (fun p hp => score_upper hβ p (P p) (hP p hp) U X)
  rw [sum_sub_distrib,← mul_sum] at hs
  have hc := sum_le_sum_of_subset_of_nonneg (f := fun p : Face n =>
    ∑ i, SU2WilsonAveragedFiniteEnergy.fieldChord X U (StrongCouplingCrossing.linkAt p i))
    (subset_univ A) (fun _ _ _ => sum_nonneg fun _ _ =>
      SU2WilsonAveragedFiniteEnergy.fieldChord_nonneg _ _ _)
  rw [SU2WilsonAveragedCurvature.sum_linkAt_total] at hc
  change _ ≤ 6 * fieldChordDistance X U at hc
  rw [← mul_sub]
  have hw : scores β P A U - scores β P A X ≤ 48*β*fieldChordDistance X U :=
    hs.trans (by linarith only [mul_le_mul_of_nonneg_left hc hβ.le])
  exact (mul_le_mul_of_nonneg_left hw hz.1).trans (mul_le_of_le_one_left
    (mul_nonneg (by positivity) (fieldChordDistance_nonneg _ _)) hz.2)


lemma continuous_tilted (β : ℝ) (V : Field n) (H : C(Field (doubleIndex n),ℝ))
    {B : Set (Field (doubleIndex n))} (hB : MeasurableSet B) :
    Continuous (fun z => (tilted β z V H).real B) := by
  let f (z : ℝ) U := weight β z V H U
  have hc : Continuous (Function.uncurry f) := by
    change Continuous (fun p : ℝ × Field (doubleIndex n) =>
      posterior β V p.2 * Real.exp ((1-(1-p.1)) * H p.2))
    fun_prop
  have hg (μ : Measure (Field (doubleIndex n))) [IsFiniteMeasure μ] :
      Continuous (fun z => ∫ U, f z U ∂μ) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := μ) (f := f) hc isCompact_univ
  refine ((hg (volume.restrict B)).div (hg volume)
    (fun z => (WilsonBlockElimination.partition_pos volume _ (weight_pos β z V H)).ne')).congr ?_
  intro z
  have hp := WilsonBlockElimination.partition_pos volume _ (weight_pos β z V H)
  have he : Continuous (fun U => f z U) := (weight β z V H).continuous
  have hi : Integrable (fun U => f z U / (∫ X, f z X)) (volume.restrict B) :=
    (he.div_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn : 0 ≤ᵐ[volume.restrict B] fun U => f z U / (∫ X, f z X) :=
    Eventually.of_forall fun U => (div_pos (weight_pos β z V H U) hp).le
  rw [Measure.real,tilted,normalizedLaw,withDensity_apply _ hB]
  change ((∫ U in B, f z U)/(∫ U, f z U)) =
    (∫⁻ U in B, ENNReal.ofReal (f z U/(∫ U, f z U))).toReal
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ENNReal.toReal_ofReal (integral_nonneg_of_ae hn),
    integral_div]

private theorem less_half {μ : Measure (Field (doubleIndex n))} {B : Set (Field (doubleIndex n))}
    {a : ℝ} (h : μ B ≤ ENNReal.ofReal (Real.exp a)) (ha : a ≤ -1) :
    μ.real B < 1/2 := by
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hh
  refine hh.trans_lt ((Real.exp_le_exp.mpr ha).trans_lt ?_)
  rw [Real.exp_neg,← one_div,div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith only [Real.exp_one_gt_d9]

/-- Crossing a probability level is a finite-volume statement. The
subtracted vacuum and kinetic terms play no role in this criterion. -/
theorem coexistence {β z₀ z₁ c : ℝ} (hβ : 0 ≤ β) (hz : z₀ ≤ z₁)
    (V : Field n) (H : C(Field (doubleIndex n),ℝ))
    {B : Set (Field (doubleIndex n))} (hB : MeasurableSet B)
    (h₀ : overhead β z₀ V H ≤ β*c-1)
    (h₁ : overhead β z₁ V H ≤ -1)
    (hbig : ∀ U ∈ B, ∀ W, β*c + z₀*H U ≤ β * classicalAction 4 U W)
    (hsmall : ∀ U ∉ B, ∀ W, z₁*H U ≤ β * classicalAction 4 U W) :
    ∃ z ∈ Set.Ioo z₀ z₁, (tilted β z V H).real B = 1/2 := by
  have hL := less_half (event_bound hβ V H hB hbig) (by linarith only [h₀])
  have hR := less_half (event_bound (z := z₁) (c := 0) hβ V H hB.compl
    (fun U hu W => by simpa only [mul_zero,zero_add] using hsmall U hu W)) (by
      simpa only [mul_zero,sub_zero] using h₁)
  rw [probReal_compl_eq_one_sub hB] at hR
  exact intermediate_value_Ioo hz (continuous_tilted β V H hB).continuousOn
    (show (1/2:ℝ) ∈ Set.Ioo ((tilted β z₀ V H).real B) ((tilted β z₁ V H).real B)
      from ⟨hL,by linarith only [hR]⟩)


/-- The window has slack at both ends. The hypotheses on the isolated
trial concern only its classical energy and the measured scores.
The global price bound is used solely at the low tilt. -/
theorem six_transition {β : ℝ} (hβ : 0 < β) (P : Face n → C(ℝ,ℝ)) (A : Finset (Face n))
    (hP : RegularScores β P A) (hlip : ∀ p ∈ A, Subtraction β (P p))
    (hsize : readoutPrice n β + 1 ≤ β/10000)
    (hjoint : ∀ X Y, scores β P A X ≤ 127/10 * β * classicalAction 4 X Y)
    (U : Field (doubleIndex n)) (W : Field (doubleIndex (doubleIndex n)))
    (htrial : energy 1 U W ≤ 6981586/1000000)
    (hh : 6*(1177/1000)*β ≤ scores β P A U) :
    ∃ z ∈ Set.Ioo (785/10000:ℝ) (9888/10000),
      (tilted β z 1 (scores β P A)).real (activated A) = 1/2 := by
  have hs := hP.separation hβ (m := (A.card:ℝ)) le_rfl
  have ho : overhead β (785/10000) 1 (scores β P A) ≤ readoutPrice n β := by
    refine (trial_price hβ.le _ _ 1 1 ?_).trans ?_
    · intro X
      have hw := WilsonHolonomyMarginal.value_abs hβ P A hP.bounded X
      have hx := WilsonHolonomyMarginal.value_abs hβ P A hP.bounded 1
      rw [fieldChordDistance_self,mul_zero,abs_nonpos_iff] at hx
      change scores β P A 1 = 0 at hx
      change |scores β P A X| ≤ _ at hw
      linarith only [hx,(abs_le.mp hw).1,(abs_le.mp hw).2]
    · have h₀ : energy (1 : Field n) 1 1 = 0 := by
        simp [energy,classicalAction,SU2WilsonAveragedLimit.softPenalty_one,
          SU2WilsonAveragedLimit.action_one]
      have hx := WilsonHolonomyMarginal.value_abs hβ P A hP.bounded 1
      rw [fieldChordDistance_self,mul_zero,abs_nonpos_iff] at hx
      change scores β P A 1 = 0 at hx
      rw [h₀,hx,mul_zero,mul_zero,sub_zero,zero_add]
  refine coexistence (c := 1/10000) hβ.le (by norm_num) _ _ (activated_measurable A)
    (by linarith only [ho,hsize]) ?_ ?_ ?_
  · have hu := scores_trial hβ (by norm_num : (9888/10000:ℝ) ∈ Set.Icc (0:ℝ) 1)
      1 P A hlip U W
    linarith only [hu,hsize,hβ,hh,mul_le_mul_of_nonneg_left htrial hβ.le]
  · intro X hX Y
    linarith only [hβ,hjoint X Y,mul_le_mul_of_nonneg_left (hs.large X hX Y) hβ.le]
  · intro X hX Y
    have hc := (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ _).trans
      (SU2WilsonAveragedClassical.action_le_classicalAction (by norm_num : (0:ℝ) ≤ 4) X Y)
    have ht := (div_le_iff₀ hβ).mp (hs.small X hX Y)
    linarith only [ht,mul_nonneg hβ.le hc]


lemma event_vacuum_le (β z : ℝ) (V : Field n) (H : C(Field (doubleIndex n),ℝ))
    {B : Set (Field (doubleIndex n))} (hB : MeasurableSet B) :
    |(tilted β z V H).real B + (law β z V H : Measure ℝ).real (Set.Iic (13/960)) - 1| ≤
      (tilted β z V H).real (symmDiff B {U | 13/960 < H U / β}) := by
  let S := {U | 13/960 < H U / β}
  have hs : MeasurableSet S := measurableSet_lt (by fun_prop) (by fun_prop)
  have he : (law β z V H : Measure ℝ).real (Set.Iic (13/960)) = (tilted β z V H).real Sᶜ := by
    change ((tilted β z V H).map (fun U => H U / β)).real _ = _
    rw [Measure.real,Measure.map_apply (by fun_prop) measurableSet_Iic,Measure.real]
    congr 2
    ext U
    simp [S]
  rw [he,probReal_compl_eq_one_sub hs,show ∀ x y : ℝ, x + (1-y) - 1 = x-y by intros;ring]
  exact abs_measureReal_sub_le_measureReal_symmDiff hB.nullMeasurableSet hs.nullMeasurableSet

/-- Eliminate the need to choose a limiting law. A nonzero vacuum
fraction at zero readout forces the same fraction at every readout. -/
theorem vacuum_stability {K δ q : ℝ} (hK : 0 < K) (hδ : 0 < δ) (hq : 0 < q)
    (n : ℕ → ℕ) (β g z : ℕ → ℝ) (l : ∀ j, Link 4 (n j)) (a : ℕ → Frame)
    (A : ∀ j, Finset (Face (n j)))
    (H : ∀ j, Finset (Face (n j)) → C(Field (doubleIndex (n j)),ℝ))
    (hg : Tendsto g atTop (𝓝[≠] 0))
    (hscore : ∀ j U, |H j (A j) U / β j| ≤ K)
    (hprice : ∀ s : ℝ, s ≤ 0 → ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ThirdBudget (A j)
        (changes (l j) (a j) (g j) (β j) (z j+s/β j) (H j)) (g j) (ε j)) :
    let ν (u : ℝ) (j : ℕ) := probe (l j) (a j) (g j) (β j) (z j) (H j (A j)) u
    (∀ u ∈ Set.Icc (0:ℝ) 1, Concentrates K δ (ν u)) →
    Tendsto (fun j => (ν 0 j : Measure ℝ).real (Set.Iic (δ/2))) atTop (𝓝 q) →
    ∀ t ∈ Set.Icc (0:ℝ) 1, Tendsto (fun j => (ν t j : Measure ℝ).real (Set.Iic (δ/2))) atTop (𝓝 q) := by
  intro ν hgap h0 t ht
  obtain ⟨C,hC,hmem⟩ := compact_laws K
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨μ,_,ψ,hψ,hμ⟩ := hC.tendsto_subseq (x := ν 0 ∘ φ)
    (fun j => hmem _ _ _ _ (hscore (φ j)))
  let σ := φ ∘ ψ
  have hσ : Tendsto σ atTop atTop := hφ.comp hψ.tendsto_atTop
  have hv := law_stability hK hδ (n ∘ σ) (β ∘ σ) (g ∘ σ) (z ∘ σ)
    (fun j => l (σ j)) (a ∘ σ) (fun j => A (σ j)) (fun j => H (σ j)) μ (hg.comp hσ)
    (fun j => hscore (σ j))
    (fun s hs => by
      obtain ⟨ε,he,hb⟩ := hprice s hs
      exact ⟨ε ∘ σ,he.comp hσ,hσ.eventually hb⟩)
    (fun u hu ε he => (hgap u hu ε he).comp hσ)
    (by
      refine ⟨ENNReal.ofReal (q/2),ENNReal.ofReal_pos.mpr (by positivity),?_⟩
      filter_upwards [(h0.comp hσ).eventually (lt_mem_nhds (half_lt_self hq))] with j hj
      have hh := ENNReal.ofReal_le_ofReal hj.le
      simp only [Function.comp_def,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
      exact hh)
    hμ
  have hv' (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
      Tendsto (fun j => (ν u (σ j) : Measure ℝ).real (Set.Iic (δ/2))) atTop
        (𝓝 ((μ : Measure ℝ).real {0})) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (hv u hu).2
  have he := tendsto_nhds_unique (h0.comp hσ) (hv' 0 ⟨le_rfl,zero_le_one⟩)
  rw [he]
  exact ⟨ψ,hv' t ht⟩


/-- The probability consequence of projected smallness at an interior
transition. Uniformity is needed only at tilts z + s/β, s nonpositive.
No volume limit for the kinetic coefficient is assumed. -/
theorem activation_stability {n : ℕ → ℕ} {r β z g : ℕ → ℝ} {m q : ℝ}
    (l : ∀ j, Link 4 (n j)) (a : ℕ → Frame)
    (A : ∀ j, Finset (Face (n j))) (P : ∀ j, Face (n j) → C(ℝ,ℝ))
    (hm : 0 < m) (hr : Tendsto r atTop atTop) (hg : Tendsto g atTop (𝓝[≠] 0))
    (hβ : Tendsto β atTop atTop) (hw : ∀ᶠ j in atTop,
      (doubleIndex (doubleIndex (n j)):ℝ)+3 ≤ (r j)^4 ∧ (r j)^18 ≤ β j)
    (hz : ∀ᶠ j in atTop, z j ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ j, RegularScores (β j) (P j) (A j) ∧ ((A j).card:ℝ) ≤ m ∧ 0 < β j)
    (hprice : ∀ s : ℝ, s ≤ 0 → ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ThirdBudget (A j)
        (changes (l j) (a j) (g j) (β j) (z j+s/β j) (scores (β j) (P j))) (g j) (ε j))
    (hq : q < 1)
    (h₀ : Tendsto (fun j => (tilted (β j) (z j) 1 (scores (β j) (P j) (A j))).real
      (activated (A j))) atTop (𝓝 q)) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun j => (tilted (β j) (z j) (axis (l j) (a j) (g j) t)
      (scores (β j) (P j) (A j))).real (activated (A j))) atTop (𝓝 q) := by
  let H j := scores (β j) (P j)
  let V (u : ℝ) j := axis (l j) (a j) (g j) u
  let ν (u : ℝ) j := law (β j) (z j) (V u j) (H j (A j))
  let p (u : ℝ) j := (tilted (β j) (z j) (V u j) (H j (A j))).real (activated (A j))
  let w (u : ℝ) j := (ν u j : Measure ℝ).real (Set.Iic (13/960))
  have hs := scores_concentration l a A P hm hr (tendsto_nhdsWithin_iff.mp hg).1
    hβ hw hz (Eventually.of_forall fun j => ⟨(hp j).1,(hp j).2.1⟩)
  have he (u : ℝ) : Tendsto (fun j => p u j + w u j) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hs u).2
    rw [ENNReal.toReal_zero] at h
    exact squeeze_zero (fun _ => norm_nonneg _) (fun j => by
      rw [Real.norm_eq_abs]
      exact event_vacuum_le (β j) (z j) (V u j) (H j (A j)) (activated_measurable _)) h
  have hp0 : Tendsto (p 0) atTop (𝓝 q) := by
    simpa only [p,V,H,axis,mul_zero,WilsonOrderedLie.rotateLink_zero] using h₀
  have hw0 : Tendsto (w 0) atTop (𝓝 (1-q)) := by
    simpa only [add_sub_cancel_left] using (he 0).sub hp0
  have hw' : Tendsto (w t) atTop (𝓝 (1-q)) := by
    have hh := vacuum_stability (K := 16*m) (δ := 13/480) (by positivity) (by norm_num)
      (sub_pos.mpr hq) n β g z l a A H hg
      (fun j => (hp j).1.absolute (hp j).2.2 (hp j).2.1) hprice
      (fun u _ => (hs u).1)
    unfold w at hw0 ⊢
    rw [show (13/960:ℝ) = 13/480/2 by norm_num] at hw0 ⊢
    exact hh hw0 t ht
  have h := (he t).sub hw'
  simp only [add_sub_cancel_right,sub_sub_cancel] at h
  exact h

end Readout

end Mettapedia.QuantumTheory.YangMills.WilsonExterior
