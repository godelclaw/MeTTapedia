import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mettapedia.Analysis.ExteriorDifference
import Mettapedia.ProbabilityTheory.GeometricMomentRigidity
import Mettapedia.QuantumTheory.YangMills.FreeMaxwellNonClustering
import Mettapedia.QuantumTheory.YangMills.WilsonAntipodalEnergy
import Mettapedia.QuantumTheory.YangMills.WilsonCoherentConcentration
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
The gauge test then bounds the probability of low stiffness via
finite differences at the exact thermal rotations. Its Gaussian
ratio hypothesis concerns only the complement of activation.
The finite transition band is obtained directly from the signed
score and a bound on the two exceptional events. A separate variance
estimate gives a full interval of simultaneous value and slope
bounds from a single signed change on a six-face set. A vanishing
average on the inverse-coupling scale suffices for the law test.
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
The theorem exterior_flat below supplies this rate for a localized perturbation. -/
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

open Mettapedia.Analysis.ExteriorDifference in
/-- The layer bound, including the Fourier improvement. The transverse
coordinates run through ℤ³. F can contain all color and plaquette
components. H controls the entire half space in the small exterior. -/
theorem exterior_flat {κ : Type*} (F : κ → ℕ → (Fin 3 → ℤ) → ℂ) (H : ℕ → ℝ)
    {c A K : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hu : ∀ i n v, ‖F i n v‖ ≤ A * Real.exp (-c * (n + ∑ j, |(v j : ℝ)|)))
    (hi : ∀ n b, 0 ≤ b → (∀ i m v, n ≤ m → ‖F i m v‖ ≤ b) → H n ≤ K*b)
    (l : ℕ) (he : ∀ i n v, ‖laplacian (F i) n v‖ ≤
      A * Real.exp (-c * (n + ∑ j, |(v j : ℝ)|)) * H (n-l))
    (hn : ∀ n, 0 ≤ H n) (k : ℕ) (hs : ∀ j ≥ k, H j ≤ 41*H (j+1)) :
    ∀ j ≥ k, H j = 0 := by
  let W (v : Fin 3 → ℤ) := A * Real.exp (-c * ∑ j, |(v j : ℝ)|)
  have hw (v) : 0 ≤ W v := mul_nonneg hA (Real.exp_pos _).le
  have hd : 1 < Real.exp (c/2) := Real.one_lt_exp_iff.mpr (by linarith)
  have ha : 0 < c/2/π := by positivity
  have ht : Summable fun v => Mettapedia.Analysis.ExteriorDifference.weight (c/2/π) v * W v := by
    refine ((FreeMaxwellNonClustering.summable_prod_pi
      (a := fun z : ℤ => Real.exp (-(c/2) * |(z : ℝ)|))
      (fun z => (Real.exp_pos _).le)
      (FreeMaxwellNonClustering.summable_exp_neg_abs (by positivity : 0 < c/2)) 3).mul_left A).congr ?_
    intro v
    unfold W Mettapedia.Analysis.ExteriorDifference.weight
    rw [mul_left_comm _ A,← Real.exp_add,div_mul_cancel₀ _ Real.pi_ne_zero,
      ← Real.exp_sum,← mul_sum]
    congr 2
    ring
  have hf (n : ℕ) (v : Fin 3 → ℤ) :
      A * Real.exp (-c * (n + ∑ j, |(v j : ℝ)|)) = W v * ((Real.exp (c/2))⁻¹)^(2*n) := by
    unfold W
    rw [← Real.exp_neg,← Real.exp_nat_mul,mul_assoc,← Real.exp_add]
    push_cast
    congr 2
    ring
  apply zero_tail H k (by norm_num : (0:ℝ) < 41) hn hs
  refine localized_rate F H l hd ha hK W hw ht ?_ hi ?_ hn (by norm_num)
  · intro i n v
    refine (hu i n v).trans ?_
    rw [hf]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ hd.le) (by omega)) (hw v)
  · intro i n v
    exact ⟨n-l,by omega,by rw [← hf]; exact he _ _ _⟩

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

private lemma analytic_transform (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {δ K : ℝ} (hd : 0 < δ) (hK : 0 < K)
    (hs : ∀ᵐ y ∂ν, y = 0 ∨ y ∈ Set.Icc δ K) :
    AnalyticOnNhd ℝ (fun s : ℝ => Real.log (∫ y, Real.exp (s*y) ∂ν)) Set.univ := by
  have he : _root_.ProbabilityTheory.integrableExpSet (fun y : ℝ => y) ν = Set.univ := by
    refine Set.eq_univ_of_forall fun s => ?_
    change Integrable (fun y => Real.exp (s*y)) ν
    refine (integrable_const (μ := ν) (Real.exp (|s| * K))).mono' (by fun_prop) ?_
    filter_upwards [hs] with y hy
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases hy with rfl | ⟨hl,hu⟩
    · simpa only [abs_zero] using hK.le
    · rwa [abs_of_pos (hd.trans_le hl)]
  have h := _root_.ProbabilityTheory.analyticOnNhd_cgf (X := fun y : ℝ => y) (μ := ν)
  rw [he,interior_univ] at h
  exact h

/-- At coexistence the zero-readout law has an atom at zero and the
activated part has a fixed gap to that atom. For a finite grid of
readouts along any ray, vanishing of the projected log-Laplace
responses forces exact equality of the limiting laws. The grid length
is fixed using just the support bound and the gap. -/
theorem readout_rigidity {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (μ : ℕ → Measure ℝ) [∀ k, IsProbabilityMeasure (μ k)]
        (t : ℝ) (_ : 0 < t) (g : ℕ → ℝ) (_ : Tendsto g atTop (𝓝[≠] 0))
        (m : ℕ → ℕ → ℝ → ℝ),
      (∀ k ≤ N, ∀ᵐ y ∂μ k, y = 0 ∨ y ∈ Set.Icc δ K) →
      0 < (μ 0).real {0} →
      (∀ k ≤ N, ∀ s : ℝ, s ≤ 0 → Tendsto (fun n => m n k s) atTop
        (𝓝 (Real.log (∫ y, Real.exp (s*y) ∂μ k)))) →
      (∃ᶠ s in 𝓝[≠] (0:ℝ), s ≤ 0 ∧ ∃ B : ℕ → ℝ, ∀ k ≤ N, Tendsto (fun n => m n k s - m n 0 s -
        B n * ((1 - cos (g n * (t * √(k / (N:ℝ))))) / g n ^ 2)) atTop (𝓝 0)) →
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
  intro μ inst t ht g hg m support atom hm hr
  let L (s : ℝ) (k : ℕ) := Real.log (∫ y, Real.exp (s*y) ∂μ k)
  apply affine_log_laplace μ hδ hh hhK hN hpow.le support atom
    (fun s => (L s N - L s 0) / N)
  intro k hk s _
  have analytic (i : ℕ) (hi : i ≤ N) : AnalyticOnNhd ℝ (fun a => L a i) Set.univ :=
    analytic_transform _ hδ hK (support i hi)
  have hc : AnalyticOnNhd ℝ
      (fun a => L a 0 + k*((L a N - L a 0)/N)) Set.univ := by
    have h₀ := analytic 0 (Nat.zero_le _)
    simpa only [div_eq_mul_inv] using! h₀.add (analyticOnNhd_const.mul
      (((analytic N le_rfl).sub h₀).mul analyticOnNhd_const))
  suffices he : (fun a => L a k) = (fun a => L a 0 + k*((L a N - L a 0)/N)) from
    congrFun he s
  apply (analytic k hk).eq_of_frequently_eq hc (z₀ := 0)
  refine hr.mono fun a ha => ?_
  obtain ⟨ha,B,hb⟩ := ha
  exact remove_kinetic_limit (fun n i => m n i a) (L a) B g hg ht hN
    (fun i hi => hm i hi a ha) hb k hk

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
  induction t using Nat.strongRecOn with
  | ind t ih =>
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

/-- An unmarked crossing in two identical words admits a tangential
variation of speed 1/8 orthogonal to the imaginary part of the word.
A positive stiffness already suffices to rule out a zero or
reversed mean on an unused crossing. No gauge redistribution or
numerical dual current is needed here. -/
theorem crossing_floor {a R D : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hd : D ∈ Set.Ioc (0:ℝ) 1) (h : ∀ x : ℝ, a ≤ R*x^2 + (D-x/8)^2/D) :
    a/(64*(1-a)) ≤ R := by
  have hp := sub_pos.mpr ha.2
  have hD := hd.1
  have hx := h (8*D*(1-a))
  rw [show (D-8*D*(1-a)/8)^2/D = D*a^2 by field_simp; ring] at hx
  have hv : a*(1-a) ≤ R*(8*D*(1-a))^2 := by
    linarith only [hx,mul_le_mul_of_nonneg_right hd.2 (sq_nonneg a)]
  have hr : 0 < R := pos_of_mul_pos_left ((mul_pos ha.1 hp).trans_le hv) (sq_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hp
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity : 0 ≤ 8*D*(1-a))
    (mul_le_mul_of_nonneg_right (by linarith only [hd.2] : 8*D ≤ 8) hp.le) 2) hr.le
  linarith only [hu,hv]

/-- At the sharpened gauge threshold the alignment exceeds 0.029. -/
theorem free_crossing {R D : ℝ} (hd : D ∈ Set.Icc (651/1000:ℝ) 1)
    (h : ∀ x : ℝ, 651/1000 < R*x^2 + (D-x/8)^2/D) :
    29/1000 < R :=
  lt_of_lt_of_le (by norm_num)
    (crossing_floor (D := D) (by norm_num : (651:ℝ)/1000 ∈ Set.Ioo (0:ℝ) 1)
      ⟨by linarith only [hd.1],hd.2⟩ (fun x => (h x).le))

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
    (fun U => H U / β)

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

private lemma ray_upper {f φ d v : ℝ → ℝ} (hf : f 0 = 0) (hφ : φ 0 = 0)
    (hd : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (d t) t)
    (hv : ∀ t, HasDerivAt φ (v t) t)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, d t ≤ v t)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : f t ≤ φ t := by
  have he x hx := (hv x).fun_sub (hd x hx)
  have hc : MonotoneOn (fun x => φ x - f x) (Set.Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x hx => (he x hx).continuousAt.continuousWithinAt)
      (fun x hx => (he x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(he x (interior_subset hx)).deriv]
    exact sub_nonneg.mpr (hb _ (interior_subset hx))
  have hi := hc (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩) ht ht.1
  simpa only [hφ,hf,sub_zero,sub_nonneg] using hi

private lemma ray_majorant {f φ d v : ℝ → ℝ} (hf : f 0 = 0) (hφ : φ 0 = 0)
    (hd : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (d t) t)
    (hv : ∀ t, HasDerivAt φ (v t) t)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, |d t| ≤ v t)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : |f t| ≤ φ t := by
  refine abs_le.mpr ⟨neg_le.mp ?_,ray_upper hf hφ hd hv
    (fun x hx => (le_abs_self _).trans (hb x hx)) ht⟩
  exact ray_upper (f := fun x => -f x) (d := fun x => -d x) (by simp [hf]) hφ
    (fun x hx => (hd x hx).fun_neg) hv (fun x hx => (neg_le_abs _).trans (hb x hx)) ht

/-- Sharp cubic Taylor envelope when the vacuum, first and second
derivatives have been removed on the actual thermal ray. -/
theorem SmallThird.cubic {f : ℝ → ℝ} {g ε : ℝ} (h : SmallThird f g ε) :
    ∃ b, ∀ t ∈ Set.Icc (0:ℝ) 1, |residual f g b t| ≤ ε*t^3/6 := by
  obtain ⟨b,d,e,j,hd,he,h⟩ := h
  have he' : ∀ t ∈ Set.Icc (0:ℝ) 1, |e t| ≤ ε*t := by
    exact ray_majorant (φ := fun t => ε*t) (v := fun _ => ε) he (by simp)
      (fun t ht => (h t ht).2.2.1)
      (fun t => by simpa using (hasDerivAt_id' t).const_mul ε) (fun t ht => (h t ht).2.2.2)
  have hd' : ∀ t ∈ Set.Icc (0:ℝ) 1, |d t| ≤ ε*t^2/2 := by
    refine ray_majorant (φ := fun t => ε*t^2/2) hd (by simp)
      (fun t ht => (h t ht).2.1) ?_ he'
    intro t
    convert! (((hasDerivAt_id' t).fun_pow 2).const_mul ε).div_const 2 using 1
    norm_num
    ring
  refine ⟨b,ray_majorant (φ := fun t => ε*t^3/6) (by simp [residual]) (by simp)
    (fun t ht => (h t ht).1) ?_ hd'⟩
  intro t
  convert! (((hasDerivAt_id' t).fun_pow 3).const_mul ε).div_const 6 using 1
  norm_num
  ring

theorem SmallThird.sixth {f : ℝ → ℝ} {g ε : ℝ} (h : SmallThird f g ε) :
    ∃ b, ∀ t ∈ Set.Icc (0:ℝ) 1, |residual f g b t| ≤ ε/6 := by
  obtain ⟨b,hb⟩ := h.cubic
  have hh := hb 1 ⟨zero_le_one,le_rfl⟩
  have hε : 0 ≤ ε := by
    have := (abs_nonneg _).trans hh
    simp only [one_pow,mul_one] at this
    linarith only [this]
  exact ⟨b,fun t ht => (hb _ ht).trans (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right hε (pow_le_one₀ ht.1 ht.2)) (by norm_num))⟩

theorem SmallThird.bound {f : ℝ → ℝ} {g ε : ℝ} (h : SmallThird f g ε) :
    ∃ b, ∀ t ∈ Set.Icc (0:ℝ) 1, |residual f g b t| ≤ ε := by
  obtain ⟨b,hb⟩ := h.sixth
  refine ⟨b,fun t ht => ?_⟩
  linarith only [hb t ht,abs_nonneg (residual f g b t)]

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

/-- Read the values at 0, t and 1 and remove both the vacuum and the
lattice kinetic term. All differences are taken before absolute values. -/
def contrast (g : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  residual f g ((f 1 - f 0) / ((1-cos g)/g^2)) t

lemma contrast_eq (g : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    contrast g f t =
      f t - f 0 - (1-cos (g*t))/(1-cos g)*(f 1 - f 0) := by
  by_cases hg : g = 0
  · simp [contrast,residual,hg]
  simp only [contrast,residual,div_div_eq_mul_div]
  field_simp

lemma contrast_coefficient {g t : ℝ} (hg : |g| ≤ π) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1-cos (g*t))/(1-cos g) ∈ Set.Icc (0:ℝ) 1 := by
  by_cases h : g = 0
  · simp [h]
  have hp : cos g < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hg (abs_pos.mpr h)
  refine ⟨div_nonneg (sub_nonneg.mpr (cos_le_one _)) (sub_nonneg.mpr hp.le),
    (div_le_one (sub_pos.mpr hp)).mpr (sub_le_sub_left ?_ _)⟩
  have hw : |g*t| ≤ |g| := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (abs_nonneg _) ht.2
  simpa only [Real.cos_abs] using Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hg hw

lemma contrast_bound {f : ℝ → ℝ} {g b t ε : ℝ}
    (hg : |g| ≤ π) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ u ∈ Set.Icc (0:ℝ) 1, |residual f g b u| ≤ ε) :
    |contrast g f t| ≤ 2*ε := by
  by_cases h : g = 0
  · have ht' := hf t ht
    simp only [h,contrast,residual,mul_zero,zero_mul,cos_zero,sub_self,zero_div] at ht' ⊢
    linarith only [ht',abs_nonneg (f t-f 0-0)]
  have hp : cos g < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hg (abs_pos.mpr h)
  let a := (1-cos (g*t))/(1-cos g)
  have ha : a ∈ Set.Icc (0:ℝ) 1 := contrast_coefficient hg ht
  have he : contrast g f t = residual f g b t - a*residual f g b 1 := by
    rw [contrast_eq]
    unfold residual a
    rw [mul_one]
    have hn := sub_pos.mpr hp
    field_simp
    ring
  rw [he,two_mul]
  refine (abs_sub _ _).trans (add_le_add (hf _ ht) ?_)
  rw [abs_mul,abs_of_nonneg ha.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans (hf 1 ⟨zero_le_one,le_rfl⟩)

theorem SmallThird.contrast_bound {f : ℝ → ℝ} {g ε : ℝ} (h : SmallThird f g ε)
    (hg : |g| ≤ π) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |contrast g f t| ≤ 2*ε := by
  obtain ⟨b,hb⟩ := h.bound
  exact Readout.contrast_bound hg ht hb

/-- Only probes at a set of nonpositive displacements accumulating at
zero are needed. Both the signs and the normalization of the change
are fixed by the log Laplace identity. -/
def VanishingContrast (g : ℕ → ℝ) (ν : ℕ → ℝ → ProbabilityMeasure ℝ) : Prop :=
  ∃ᶠ s in 𝓝[≠] (0:ℝ), s ≤ 0 ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
    Tendsto (fun j => contrast (g j) (fun u => transform (ν j u) s) t) atTop (𝓝 0)

lemma VanishingContrast.comp {g : ℕ → ℝ} {ν : ℕ → ℝ → ProbabilityMeasure ℝ}
    (h : VanishingContrast g ν) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    VanishingContrast (g ∘ σ) (ν ∘ σ) :=
  h.mono fun _ hs => ⟨hs.1,fun t ht => (hs.2 t ht).comp hσ⟩

/-- The stronger connected absolute-sum hypothesis implies the value test. -/
theorem VanishingContrast.of_budgets {n : ℕ → ℕ} {β g z : ℕ → ℝ}
    {l : ∀ j, Link 4 (n j)} {a : ℕ → Frame} {A : ∀ j, Finset (Face (n j))}
    {H : ∀ j, Finset (Face (n j)) → C(Field (doubleIndex (n j)),ℝ)}
    (hg : Tendsto g atTop (𝓝 0))
    (hprice : ∀ s : ℝ, s ≤ 0 → ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ThirdBudget (A j)
        (changes (l j) (a j) (g j) (β j) (z j+s/β j) (H j)) (g j) (ε j)) :
    VanishingContrast g (fun j => probe (l j) (a j) (g j) (β j) (z j) (H j (A j))) := by
  have hl : ∀ᶠ s in 𝓝[<] (0:ℝ), s ≤ 0 :=
    (eventually_mem_nhdsWithin (s := Set.Iio (0:ℝ))).mono fun _ h => le_of_lt h
  have hf := hl.frequently.filter_mono (nhdsLT_le_nhdsNE 0)
  refine hf.mono fun s hs => ⟨hs,fun t ht => ?_⟩
  obtain ⟨ε,hε,he⟩ := hprice 0 le_rfl
  obtain ⟨η,hη,hh⟩ := hprice s hs
  simp only [zero_div,add_zero] at he
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hw := (hε.add hη).const_mul 2
  rw [zero_add,mul_zero] at hw
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hw
  filter_upwards [he,hh,hg.abs.eventually (gt_mem_nhds (by simpa using pi_pos :
    |(0:ℝ)| < π))] with j hj hj' h
  obtain ⟨b,hb⟩ := laplace_budget hj hj'
  exact contrast_bound h.le ht hb

private lemma grid_mem {k N : ℕ} {t : ℝ} (hN : 0 < N) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hk : k ≤ N) : t * √(k / (N:ℝ)) ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨mul_nonneg ht.1 (sqrt_nonneg _), mul_le_one₀ ht.2 (sqrt_nonneg _) ?_⟩
  rw [sqrt_le_iff]
  exact ⟨zero_le_one,(div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr (by
    simpa using (show (k:ℝ) ≤ N by exact_mod_cast hk))⟩

/-- A finite family of thermal probes suffices. The input concerns
only signed contrasts of the full log changes at an accumulating
set of tilt displacements. The conclusion concerns the full laws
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
    (VanishingContrast g
      (fun j => probe (l j) (a j) (g j) (β j) (z j) (H j (A j)))) →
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
  refine fun k hk => Subtype.ext (rigid (fun i => (μ i : Measure ℝ)) t ht g hg
    (fun j i => transform (ray j (u i))) hsupp hatom ?_ ?_ k hk)
  · intro i hi s hs
    exact weak_log_laplace hs (hlim i hi)
      (hscore.mono fun j hj => law_lower _ _ _ _ hj)
      ((hsupp i hi).mono fun y hy => by
        rcases hy with rfl | hy
        · linarith
        · linarith [hy.1])
  · refine hprice.mono fun s hs => ⟨hs.1,fun j =>
        (transform (ray j 1) s - transform (ray j 0) s)/((1-cos (g j))/g j^2),?_⟩
    intro i hi
    have hu0 : u 0 = 0 := by simp [u]
    rw [hu0]
    exact hs.2 (u i) (hu i hi)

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
    change y ≤ δ/2 ↔ y = 0
    rcases hy with rfl | hy
    · simp
      positivity
    · exact iff_of_false (by linarith [hy.1]) (by linarith [hy.1])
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
    (hprice : VanishingContrast g
      (fun j => probe (l j) (a j) (g j) (β j) (z j) (H j (A j)))) :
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
    · exact hprice.comp hσ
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

theorem scores_overhead_window {n : ℕ → ℕ} {r β z g : ℕ → ℝ}
    (l : ∀ j, Link 4 (n j)) (a : ℕ → Frame)
    (A : ∀ j, Finset (Face (n j))) (P : ∀ j, Face (n j) → C(ℝ,ℝ))
    (hr : Tendsto r atTop atTop) (hg : Tendsto g atTop (𝓝 0))
    (hβ : Tendsto β atTop atTop) (hw : ∀ᶠ j in atTop,
      (doubleIndex (doubleIndex (n j)):ℝ)+3 ≤ (r j)^4 ∧ (r j)^18 ≤ β j)
    (hz : ∀ᶠ j in atTop, z j ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ᶠ j in atTop, RegularScores (β j) (P j) (A j)) (t : ℝ) :
    ∀ ε > (0:ℝ), ∀ᶠ j in atTop,
      overhead (β j) (z j) (axis (l j) (a j) (g j) t)
        (scores (β j) (P j) (A j)) ≤ ε * β j := by
  intro ε hε
  have he : Tendsto (fun j => 2*(g j*t)^2 + 1280/r j) atTop (𝓝 0) := by
    simpa using (((hg.mul_const t).pow 2).const_mul 2).add
      (tendsto_const_nhds.div_atTop hr (a := (1280:ℝ)))
  filter_upwards [hp,hw,hβ.eventually (eventually_gt_atTop 0),hr.eventually
    (eventually_ge_atTop 1),hz,he.eventually (gt_mem_nhds hε)] with j hj hw' hb hr' hz' he'
  have hu := scores_overhead (g := g j) (t := t) hb hz' (l j) (a j) _ _ hj.bounded
  exact hu.trans (by linarith only [readoutPrice_window hr' hw'.1 hw'.2,
    mul_le_mul_of_nonneg_right he'.le hb.le])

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
  exact scores_overhead_window l a A P hr hg hβ hw hz (hp.mono fun _ h => h.1) t

/-- A fixed fractional reserve in the classical action forces every
nonpositive log Laplace test of the intensive score to vanish. -/
theorem transform_zero {n : ℕ → ℕ} {r β z g : ℕ → ℝ} {m d s : ℝ}
    (l : ∀ j, Link 4 (n j)) (a : ℕ → Frame)
    (A : ∀ j, Finset (Face (n j))) (P : ∀ j, Face (n j) → C(ℝ,ℝ))
    (hm : 0 < m) (hr : Tendsto r atTop atTop) (hg : Tendsto g atTop (𝓝 0))
    (hβ : Tendsto β atTop atTop) (hw : ∀ᶠ j in atTop,
      (doubleIndex (doubleIndex (n j)):ℝ)+3 ≤ (r j)^4 ∧ (r j)^18 ≤ β j)
    (hz : ∀ᶠ j in atTop, z j ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ j, RegularScores (β j) (P j) (A j) ∧ ((A j).card:ℝ) ≤ m ∧ 0 < β j)
    (hd : 0 < d) (he : ∀ᶠ j in atTop, ∀ U ∈ activated (A j), ∀ W,
      β j*d + z j*scores (β j) (P j) (A j) U ≤ β j * classicalAction 4 U W)
    (t : ℝ) (hs : s ≤ 0) :
    Tendsto (fun j => transform (probe (l j) (a j) (g j) (β j) (z j)
      (scores (β j) (P j) (A j)) t) s) atTop (𝓝 0) := by
  let V j := axis (l j) (a j) (g j) t
  let H j := scores (β j) (P j) (A j)
  let ν j := law (β j) (z j) (V j) (H j)
  have ho := scores_overhead_window l a A P hr hg hβ hw hz
    (Eventually.of_forall fun j => (hp j).1) t
  have ha (j) (U) : |H j U / β j| ≤ 16*m :=
    (hp j).1.absolute (hp j).2.2 (hp j).2.1 U
  have hc : Concentrates 0 1 ν := by
    intro ε hε
    let c := min d (clearance (m*128*24) ε)
    have hc : 0 < c := lt_min hd (clearance_pos (by positivity) hε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (exp_limit hc hβ ho) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hz,he] with j hj hj'
    let S := (Set.Icc (-ε) ε ∪ Set.Icc (1:ℝ) 0)ᶜ
    have hu : MeasurableSet S := (measurableSet_Icc.union measurableSet_Icc).compl
    have hb := (hp j).2.2
    have hv : Measurable (fun U => H j U / β j) := by fun_prop
    change (tilted (β j) (z j) (V j) (H j)).map (fun U => H j U / β j) S ≤ _
    rw [Measure.map_apply hv hu]
    refine event_bound hb.le (V j) (H j) (hv hu) ?_
    intro U hU W
    by_cases h : U ∈ activated (A j)
    · exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hb.le) _)
        (hj' U h W)
    · have hε' : ε ≤ |H j U / β j| := le_of_not_gt fun hu' => hU (Or.inl (abs_le.mp hu'.le))
      have ht := ((hp j).1.separation hb (hp j).2.1).energy hb (by positivity) hj hε U
        ⟨fun h' => (h h').elim,fun _ => hε'⟩ W
      exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le) _) ht
  obtain ⟨C,hC,hmem⟩ := compact_laws (16*m)
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨μ,_,φ,hφ,hμ⟩ := hC.tendsto_subseq
    (x := ν ∘ ψ) (fun j => hmem _ _ _ _ (ha (ψ j)))
  have ht : Tendsto (ψ ∘ φ) atTop atTop := hψ.comp hφ.tendsto_atTop
  have hu : ∀ᵐ y ∂(μ : Measure ℝ), y = 0 := by
    have h' : Concentrates 0 1 (ν ∘ (ψ ∘ φ)) := fun e he => (hc e he).comp ht
    simpa using h'.support hμ
  have hL : (∫ y, Real.exp (s*y) ∂(μ : Measure ℝ)) = 1 := by
    calc
      _ = ∫ _y, (1:ℝ) ∂(μ : Measure ℝ) :=
        integral_congr_ae (hu.mono fun y hy => by rw [hy,mul_zero,Real.exp_zero])
      _ = 1 := by simp
  have hv := weak_log_laplace (K := 16*m) hs hμ
    (Eventually.of_forall fun j => law_lower _ _ _ _ (fun U => (abs_le.mp (ha _ U)).1))
    (hu.mono fun y hy => by linarith only [hm,hy])
  rw [hL,Real.log_one] at hv
  exact ⟨φ,hv⟩

/-- Connected coefficients are summed with their signs before testing
the readout. The cutoff is a cardinality of distinct faces. -/
def above {ι : Type*} (k : ℕ) (A : Finset ι) (G : Finset ι → ℝ) :=
  ∑ B ∈ A.powerset with k < B.card, connected G B

private lemma above_error {ι : Type*} {k m : ℕ} {A : Finset ι}
    (hA : A.card ≤ m) (F G : Finset ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ B ⊆ A, B.card ≤ k → |F B - G B| ≤ ε) :
    |F A - G A - (above k A F - above k A G)| ≤ 2^m * (2^k * ε) := by
  let S := A.powerset.filter fun B => ¬ k < B.card
  have he (L : Finset ι → ℝ) : above k A L + ∑ B ∈ S, connected L B = L A :=
    (sum_filter_add_sum_filter_not A.powerset (fun B => k < B.card) _).trans (reassemble A L)
  rw [show F A - G A - (above k A F - above k A G) =
      ∑ B ∈ S, (connected F B - connected G B) by
        rw [sum_sub_distrib]; linarith only [he F,he G]]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hcard : S.card ≤ 2^m := (card_filter_le _ _).trans (by
    rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) hA)
  calc
    _ ≤ ∑ _B ∈ S, (2:ℝ)^k * ε := by
      refine sum_le_sum fun B hB => ?_
      obtain ⟨hb,hk⟩ := mem_filter.mp hB
      have hk' := le_of_not_gt hk
      unfold connected
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _C ∈ B.powerset, ε := by
          refine sum_le_sum fun C hC => ?_
          rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
          exact h C ((mem_powerset.mp hC).trans (mem_powerset.mp hb))
            ((card_le_card (mem_powerset.mp hC)).trans hk')
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,card_powerset]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast
            (Nat.pow_le_pow_right (by decide : 0 < 2) hk')) hε
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

private lemma above_tendsto {ι : ℕ → Type*} (k m : ℕ)
    (A : ∀ j, Finset (ι j)) (F G : ∀ j, Finset (ι j) → ℝ) (ha : ∀ j, (A j).card ≤ m)
    (h : ∀ B : ∀ j, Finset (ι j), (∀ j, B j ⊆ A j ∧ (B j).card ≤ k) →
      Tendsto (fun j => F j (B j) - G j (B j)) atTop (𝓝 0)) :
    Tendsto (fun j => F j (A j) - G j (A j) -
      (above k (A j) (F j) - above k (A j) (G j))) atTop (𝓝 0) := by
  let S (j) := (A j).powerset.filter (fun B => B.card ≤ k)
  have he (j) : (S j).Nonempty := ⟨∅,by simp [S]⟩
  choose B hB hb using fun j => (S j).exists_max_image (fun b => |F j b - G j b|) (he j)
  have hf := (h B (fun j => by simpa [S] using hB j)).abs
  rw [abs_zero] at hf
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hg := (hf.const_mul (2^k)).const_mul (2^m)
  simp only [mul_zero] at hg
  exact squeeze_zero (fun _ => abs_nonneg _) (fun j => above_error (ha j) _ _ (abs_nonneg _)
    (fun b h₁ h₂ => hb j b (mem_filter.mpr ⟨mem_powerset.mpr h₁,h₂⟩))) hg

/-- A signed change on the connected orders strictly above the cutoff. -/
def swing (k : ℕ) (l : Link 4 n) (a : Frame) (g β z s : ℝ)
    (P : Face n → C(ℝ,ℝ)) (A : Finset (Face n)) (u : ℝ) :=
  above k A (changes l a g β z (scores β P) u) -
    above k A (changes l a g β (z+s/β) (scores β P) u)

private lemma contrast_tendsto {g : ℕ → ℝ} {F G : ℕ → ℝ → ℝ}
    (hg : Tendsto g atTop (𝓝[≠] 0)) {t : ℝ}
    (h : ∀ u, Tendsto (fun j => F j u - G j u) atTop (𝓝 0)) :
    Tendsto (fun j => contrast (g j) (F j) t - contrast (g j) (G j) t)
      atTop (𝓝 0) := by
  have hc := ((SU2WilsonSmallField.tendsto_one_sub_cos_mul_div_square t).comp hg).div
    ((SU2WilsonSmallField.tendsto_one_sub_cos_mul_div_square 1).comp hg) (by norm_num)
  simp only [Function.comp_def,mul_one] at hc
  have ht := ((h t).sub (h 0)).sub (hc.mul ((h 1).sub (h 0)))
  simp only [sub_zero,mul_zero] at ht
  apply ht.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hg).2] with j hj
  have he : g j ≠ 0 := hj
  simp only [Pi.div_apply,contrast_eq,div_div_div_cancel_right₀ (pow_ne_zero 2 he)]
  ring

/-- For a fixed number of marks only the signed tail of the connected
expansion has to be tested. The discarded lower orders require an energy
reserve on activated histories alone. This is a sufficient hypothesis
for the probability and motion theorems, without any individual bounds
on the upper connected coefficients or their derivatives. -/
theorem VanishingContrast.of_signed_tail {n : ℕ → ℕ} {r β z g : ℕ → ℝ} {m k : ℕ} {d : ℝ}
    {l : ∀ j, Link 4 (n j)} {a : ℕ → Frame}
    {A : ∀ j, Finset (Face (n j))} {P : ∀ j, Face (n j) → C(ℝ,ℝ)}
    (hm : 0 < m) (hr : Tendsto r atTop atTop) (hg : Tendsto g atTop (𝓝[≠] 0))
    (hβ : Tendsto β atTop atTop) (hw : ∀ᶠ j in atTop,
      (doubleIndex (doubleIndex (n j)):ℝ)+3 ≤ (r j)^4 ∧ (r j)^18 ≤ β j)
    (hz : ∀ᶠ j in atTop, z j ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ j, RegularScores (β j) (P j) (A j) ∧ (A j).card ≤ m ∧ 0 < β j)
    (hd : 0 < d) (he : ∀ᶠ j in atTop, ∀ B ⊆ A j, B.card ≤ k →
      ∀ U ∈ activated B, ∀ W, β j*d + z j*scores (β j) (P j) B U ≤ β j * classicalAction 4 U W)
    (h : ∃ᶠ s in 𝓝[≠] (0:ℝ), s ≤ 0 ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, Tendsto
      (fun j => contrast (g j) (swing k (l j) (a j) (g j) (β j) (z j) s (P j) (A j)) t)
        atTop (𝓝 0)) :
    VanishingContrast g (fun j =>
      probe (l j) (a j) (g j) (β j) (z j) (scores (β j) (P j) (A j))) := by
  refine h.mono fun s hs => ⟨hs.1,fun t ht => ?_⟩
  let F (j : ℕ) (u : ℝ) :=
    transform (probe (l j) (a j) (g j) (β j) (z j) (scores (β j) (P j) (A j)) u) s
  let G (j : ℕ) := swing k (l j) (a j) (g j) (β j) (z j) s (P j) (A j)
  have he' (u : ℝ) : Tendsto (fun j => F j u - G j u) atTop (𝓝 0) := by
    simp only [F,G,transform,probe,log_laplace,swing]
    refine above_tendsto k m A
      (fun j => changes (l j) (a j) (g j) (β j) (z j) (scores (β j) (P j)) u)
      (fun j => changes (l j) (a j) (g j) (β j) (z j + s / β j) (scores (β j) (P j)) u)
      (fun j => (hp j).2.1) ?_
    intro B hB
    have hu (j) : RegularScores (β j) (P j) (B j) ∧ ((B j).card:ℝ) ≤ m ∧ 0 < β j := by
      exact ⟨⟨fun p h => (hp j).1.bounded p ((hB j).1 h),
         fun p h => (hp j).1.regular p ((hB j).1 h)⟩,
         by exact_mod_cast (card_le_card (hB j).1).trans (hp j).2.1,(hp j).2.2⟩
    simpa only [changes,transform,probe,log_laplace] using transform_zero l a B P
      (by exact_mod_cast hm : 0 < (m:ℝ)) hr (tendsto_nhdsWithin_iff.mp hg).1 hβ hw hz hu hd
      (he.mono fun j hj => hj (B j) (hB j).1 (hB j).2) u hs.1
  simpa only [sub_add_cancel,add_zero] using
    (contrast_tendsto hg (t := t) he').add (show
      Tendsto (fun j => contrast (g j) (G j) t) atTop (𝓝 0) from hs.2 _ ht)

/-- If the derivative is bounded away from zero on four lengths,
either the first or the last length also has a value bound. -/
private lemma edge_interval {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {b u r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (h : ∀ t ∈ Set.Icc u (u+4*r), b ≤ |deriv f t|) :
    ∃ v, u ≤ v ∧ v+r ≤ u+4*r ∧ ∀ t ∈ Set.Icc v (v+r),
      b*r ≤ |f t| ∧ b ≤ |deriv f t| := by
  by_cases he : ∀ t ∈ Set.Icc u (u+r), b*r ≤ |f t|
  · exact ⟨u,le_rfl,by linarith only [hr],fun t ht =>
      ⟨he _ ht,h _ ⟨ht.1,by linarith only [ht.2,hr]⟩⟩⟩
  push Not at he
  obtain ⟨x,hx,hfx⟩ := he
  refine ⟨u+3*r,by linarith only [hr],by linarith,fun y hy => ?_⟩
  have hh : y ≤ u+4*r := by linarith only [hy.2]
  refine ⟨?_,h _ ⟨by linarith only [hy.1,hr],hh⟩⟩
  have hd : 2*r ≤ y-x := by linarith only [hx.2,hy.1]
  have hxy : x < y := by linarith only [hd,hr]
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f hxy hf.continuous.continuousOn hf.differentiableOn
  have hv := h t ⟨hx.1.trans ht.1.le,ht.2.le.trans hh⟩
  rw [he,abs_div,abs_of_pos (sub_pos.mpr hxy),le_div_iff₀ (sub_pos.mpr hxy)] at hv
  linarith only [mul_le_mul_of_nonneg_left hd hb.le,hv,abs_sub (f y) (f x),hfx]

/-- A signed value difference gives a full interval where both the
value and the slope are large. The scale of the interval is determined
by an upper Lipschitz bound on the derivative. -/
theorem persistent_signal {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {M a b x y r : ℝ} (hM : 0 ≤ M)
    (h : ∀ t u, |deriv f t - deriv f u| ≤ M*|t-u|)
    (hxy : y ∈ Set.Ico (x-a) x) (hb : 0 < b)
    (hr : 0 < r) (ha : 4*r ≤ a) (hc : M*(4*r) ≤ b)
    (hs : 2*b*a ≤ |f x - f y|) :
    ∃ v, x-a ≤ v ∧ v+r ≤ x ∧ ∀ t ∈ Set.Icc v (v+r),
      b*r ≤ |f t| ∧ b ≤ |deriv f t| := by
  obtain ⟨p,hp,he⟩ := exists_deriv_eq_slope f hxy.2 hf.continuous.continuousOn hf.differentiableOn
  have hd : 2*b ≤ |deriv f p| := by
    rw [he,abs_div,abs_of_pos (sub_pos.mpr hxy.2),le_div_iff₀ (sub_pos.mpr hxy.2)]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hxy.1] : x-y ≤ a) (by positivity)).trans hs
  let u := max (x-a) (p-4*r)
  have hl : x-a ≤ u := le_max_left _ _
  have hu : u+4*r ≤ x := by
    rw [← le_sub_iff_add_le]
    exact max_le (by linarith only [ha]) (by linarith only [hp.2])
  have hp' : p ∈ Set.Icc u (u+4*r) :=
    ⟨max_le (hxy.1.trans hp.1.le) (by linarith only [hr]),
      by linarith only [show p-4*r ≤ u from le_max_right _ _]⟩
  have hh (t) (ht : t ∈ Set.Icc u (u+4*r)) : b ≤ |deriv f t| := by
    have hh' : |p-t| ≤ 4*r := abs_le.mpr ⟨by linarith only [hp'.1,ht.2],
      by linarith only [hp'.2,ht.1]⟩
    linarith only [hd,((h p t).trans (mul_le_mul_of_nonneg_left hh' hM)).trans hc,
      abs_sub_abs_le_abs_sub (deriv f p) (deriv f t)]
  obtain ⟨v,hv,hv',hv''⟩ := edge_interval hf hb hr hh
  exact ⟨v,hl.trans hv,hv'.trans hu,hv''⟩

section Persistence

open WilsonCoherentConcentration

private structure SlopeBound (f : ℝ → ℝ) (M : ℝ) : Prop where
  diff : Differentiable ℝ f
  bound : ∀ t u, |deriv f t - deriv f u| ≤ M*|t-u|

private lemma SlopeBound.sum {ι : Type*} {S : Finset ι}
    {f : ι → ℝ → ℝ} {M : ι → ℝ} (hf : ∀ i ∈ S, SlopeBound (f i) (M i)) :
    SlopeBound (fun z => ∑ i ∈ S, f i z) (∑ i ∈ S, M i) := by
  refine ⟨fun z => (HasDerivAt.fun_sum (A := f) (A' := fun i => deriv (f i) z)
    (fun i hi => ((hf i hi).diff z).hasDerivAt)).differentiableAt,fun t u => ?_⟩
  rw [deriv_fun_sum (fun i hi => (hf i hi).diff t),
    deriv_fun_sum (fun i hi => (hf i hi).diff u), ← sum_sub_distrib,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => (hf i hi).bound t u)

private lemma SlopeBound.scale {f : ℝ → ℝ} {M : ℝ} (h : SlopeBound f M) (c : ℝ) :
    SlopeBound (fun z => c*f z) (|c| * M) := by
  have hd z := (h.diff z).hasDerivAt.const_mul c
  refine ⟨fun z => (hd z).differentiableAt,fun t u => ?_⟩
  rw [(hd t).deriv,(hd u).deriv, ← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.bound t u) (abs_nonneg _)

private lemma SlopeBound.sub {f g : ℝ → ℝ} {M N : ℝ} (hf : SlopeBound f M)
    (hg : SlopeBound g N) :
    SlopeBound (fun z => f z-g z) (M+N) := by
  have hd z := (hf.diff z).hasDerivAt.fun_sub (hg.diff z).hasDerivAt
  refine ⟨fun z => (hd z).differentiableAt,fun t u => ?_⟩
  rw [(hd t).deriv,(hd u).deriv,sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf.bound t u) (hg.bound t u))

private lemma change_bound {β M : ℝ} (V : Field n) {H : C(Field (doubleIndex n),ℝ)}
    (hM : 0 ≤ M) (hH : ∀ U, |H U| ≤ M) :
    SlopeBound (fun z => logChange β z V H) (M^2) := by
  let W := posterior β V
  have hW : ∀ U, 0 < W U := WilsonRadialResponse.positive β V
  have he : (fun z => logChange β z V H) = fun z => -tiltLogMoment volume W H z := by
    funext z
    have hw : weight β z V H = tiltWeight W H z := by
      ext U
      change W U * Real.exp ((1-(1-z))*H U) = W U * Real.exp (z*H U)
      rw [sub_sub_cancel]
    rw [logChange, Real.log_div
      (WilsonBlockElimination.partition_pos volume _ (weight_pos β z V H)).ne'
      (WilsonBlockElimination.partition_pos volume W hW).ne',hw]
    rfl
  rw [he]
  have hd z := (hasDerivAt_tiltLogMoment volume W H hW z).fun_neg
  refine ⟨fun z => (hd z).differentiableAt,fun t u => ?_⟩
  have hm z := hasDerivAt_tiltMean volume W H hW z
  have hb (z : ℝ) (_ : z ∈ Set.univ) :
      ‖deriv (fun s => WilsonBlockElimination.expectation volume (tiltWeight W H s) H) z‖ ≤ M^2 := by
    have hp := tiltWeight_pos W H hW z
    rw [(hm z).deriv,Real.norm_eq_abs,
      abs_of_nonneg (WilsonBlockElimination.covariance_self_nonneg volume _ H hp)]
    exact WilsonBlockElimination.covariance_self_le_sq volume _ H hp hM hH
  rw [(hd t).deriv,(hd u).deriv,neg_sub_neg,abs_sub_comm]
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hm z).differentiableAt) hb (convex_univ)
    (Set.mem_univ u) (Set.mem_univ t)

private lemma six_count {ι : Type*} {A : Finset ι} (hA : A.card = 6) (M : ℝ) :
    (∑ B ∈ A.powerset with 4 < B.card, ∑ _C ∈ B.powerset, M) = 256*M := by
  classical
  have he : A.powerset.filter (fun B => 4 < B.card) =
      A.powersetCard 5 ∪ A.powersetCard 6 := by
    ext B
    simp only [mem_filter,mem_powerset,mem_union,mem_powersetCard]
    constructor
    · rintro ⟨hb,hk⟩
      have := card_le_card hb
      rcases (by omega : B.card = 5 ∨ B.card = 6) with h|h
      · exact Or.inl ⟨hb,h⟩
      · exact Or.inr ⟨hb,h⟩
    · rintro (⟨hb,hk⟩|⟨hb,hk⟩) <;> exact ⟨hb,by omega⟩
  have hd : Disjoint (A.powersetCard 5) (A.powersetCard 6) := by
    refine disjoint_left.mpr fun B h₁ h₂ => ?_
    have := (mem_powersetCard.mp h₁).2.symm.trans (mem_powersetCard.mp h₂).2
    contradiction
  have hc k : (∑ B ∈ A.powersetCard k, ∑ _C ∈ B.powerset, M) =
      (Nat.choose 6 k:ℝ)*(2^k*M) := by
    trans ∑ _B ∈ A.powersetCard k, (2:ℝ)^k*M
    · refine sum_congr rfl fun B hB => ?_
      rw [sum_const,nsmul_eq_mul,card_powerset,(mem_powersetCard.mp hB).2]
      push_cast
      rfl
    rw [sum_const,nsmul_eq_mul,card_powersetCard,hA]
  rw [he,sum_union hd,hc,hc]
  norm_num [Nat.choose]
  ring

private lemma six_above {β : ℝ} (hβ : 0 < β) (V : Field n)
    {A : Finset (Face n)} {P : Face n → C(ℝ,ℝ)} (hA : A.card = 6) (hP : RegularScores β P A) :
    SlopeBound (fun z => above 4 A (fun B => logChange β z V (scores β P B)))
      (256*((96*β)^2)) := by
  rw [← six_count hA]
  refine SlopeBound.sum (f := fun B z =>
    WilsonConnectedResponse.connected (fun C => logChange β z V (scores β P C)) B)
    (fun B hb => ?_)
  refine SlopeBound.sum (f := fun C z =>
    (-1:ℝ)^(B.card-C.card)*logChange β z V (scores β P C)) (fun C hc => ?_)
  have hca := (mem_powerset.mp hc).trans (mem_powerset.mp (mem_filter.mp hb).1)
  have hpcs : RegularScores β P C :=
    ⟨fun p hp => hP.bounded p (hca hp),fun p hp => hP.regular p (hca hp)⟩
  have hp (U) : |scores β P C U| ≤ 96*β := by
    have hh := RegularScores.absolute hβ hpcs (m := 6)
      (by exact_mod_cast ((card_le_card hca).trans hA.le)) U
    rw [abs_div,abs_of_pos hβ,div_le_iff₀ hβ] at hh
    norm_num at hh
    exact hh
  simpa only [abs_pow,abs_neg,abs_one,one_pow,one_mul] using
    (change_bound V (by positivity : 0 ≤ 96*β) hp).scale ((-1:ℝ)^(B.card-C.card))

/-- The three-value contrast of the signed sum, as a function of the
tilt. On a six-face set it contains all seven changes of orders 5 and 6. -/
def signedTest (k : ℕ) (l : Link 4 n) (a : Frame) (g β t : ℝ)
    (P : Face n → C(ℝ,ℝ)) (A : Finset (Face n)) (z : ℝ) :=
  contrast g (fun u => above k A (changes l a g β z (scores β P) u)) t

lemma swing_eq (k : ℕ) (l : Link 4 n) (a : Frame) (g β t z s : ℝ)
    (P : Face n → C(ℝ,ℝ)) (A : Finset (Face n)) :
    contrast g (swing k l a g β z s P A) t =
    signedTest k l a g β t P A z - signedTest k l a g β t P A (z+s/β) := by
  simp only [signedTest,contrast_eq,swing]
  ring

/-- Curvature bound on the actual signed tilt test. Each log term
costs one variance. The readout has absolute coefficient sum two. -/
theorem six_deriv_bound {β g t : ℝ} (hβ : 0 < β) (hg : |g| ≤ π)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (l : Link 4 n) (a : Frame)
    {A : Finset (Face n)} {P : Face n → C(ℝ,ℝ)} (hA : A.card = 6) (hP : RegularScores β P A) :
    let f := signedTest 4 l a g β t P A
    Differentiable ℝ f ∧ ∀ z w, |deriv f z - deriv f w| ≤ 512*(96*β)^2*|z-w| := by
  let q := (1-cos (g*t))/(1-cos g)
  have hq : q ∈ Set.Icc (0:ℝ) 1 := contrast_coefficient hg ht
  let F (u z : ℝ) := above 4 A (changes l a g β z (scores β P) u)
  have hf u : SlopeBound (F u) (256*((96*β)^2)) :=
    six_above hβ (axis l a g u) hA hP
  have hh := ((hf t).sub ((hf 0).scale (1-q))).sub ((hf 1).scale q)
  rw [abs_of_nonneg (sub_nonneg.mpr hq.2),abs_of_nonneg hq.1,
    show (256*((96*β)^2)+(1-q)*(256*((96*β)^2)))+q*(256*((96*β)^2)) =
      512*(96*β)^2 by ring] at hh
  have he : signedTest 4 l a g β t P A = fun z => F t z-(1-q)*F 0 z-q*F 1 z := by
    funext z
    rw [signedTest,contrast_eq]
    dsimp only [F,q]
    ring
  rw [he]
  exact ⟨hh.diff,hh.bound⟩

/-- The nonzero signed contrast persists with both magnitudes bounded below on a
subinterval of length r/β. The hypothesis is a single difference of
values. No information about the tilt derivatives is required. -/
theorem six_persistence {β g t : ℝ} (hβ : 0 < β) (hg : |g| ≤ π)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (l : Link 4 n) (a : Frame)
    {A : Finset (Face n)} {P : Face n → C(ℝ,ℝ)} (hA : A.card = 6) (hP : RegularScores β P A)
    {z s d b r : ℝ} (hs : s ∈ Set.Ico (-d) 0) (hb : 0 < b) (hr : 0 < r)
    (hd : 4*r ≤ d) (hk : (512*96^2)*(4*r) ≤ b)
    (hv : 2*b*d ≤ |contrast g (swing 4 l a g β z s P A) t|) :
    let f := signedTest 4 l a g β t P A
    ∃ v, z-d/β ≤ v ∧ v+r/β ≤ z ∧ ∀ w ∈ Set.Icc v (v+r/β),
      b*r ≤ |f w| ∧ b*β ≤ |deriv f w| := by
  obtain ⟨hf,hu⟩ := six_deriv_bound hβ hg ht l a hA hP
  rw [swing_eq] at hv
  have hw : z+s/β ∈ Set.Ico (z-d/β) z := by
    refine ⟨?_,add_lt_of_neg_right _ (div_neg_of_neg_of_pos hs.2 hβ)⟩
    rw [sub_eq_add_neg, ← neg_div]
    exact add_le_add_right (div_le_div_of_nonneg_right hs.1 hβ.le) _
  have hs' := persistent_signal hf (by positivity) hu hw
    (mul_pos hb hβ) (div_pos hr hβ)
    (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hd hβ.le)
    (by convert! mul_le_mul_of_nonneg_right hk hβ.le using 1
        field_simp)
    (by convert! hv using 1; field_simp)
  rwa [show b*β*(r/β) = b*r by field_simp] at hs'

/-- Differentiation commutes with the three-value test. In particular
the unknown vacuum and kinetic coefficients need no uniform bound. -/
theorem contrast_deriv {F : ℝ → ℝ → ℝ} {G : ℝ → ℝ} {z : ℝ}
    (h : ∀ t, HasDerivAt (fun w => F w t) (G t) z) (g t : ℝ) :
    deriv (fun w => contrast g (F w) t) z = contrast g G t := by
  simp only [contrast_eq]
  exact (((h t).fun_sub (h 0)).fun_sub
    (((h 1).fun_sub (h 0)).const_mul ((1-cos (g*t))/(1-cos g)))).deriv

/-- The factor 24 incorporates the thermal weight 8 on the third
derivative, the Taylor denominator 6 and the two residual values. -/
theorem SmallThird.price {f : ℝ → ℝ} {g F t : ℝ} (h : SmallThird f g (F/8))
    (hg : |g| ≤ π) (ht : t ∈ Set.Icc (0:ℝ) 1) : 24*|contrast g f t| ≤ F := by
  obtain ⟨b,hb⟩ := h.sixth
  linarith only [Readout.contrast_bound hg ht hb]

/-- A sum of any family of projected prices pays for the same
three-value test of their signed sum. -/
theorem contrast_sum_price {ι : Type*} {S : Finset ι}
    {f : ι → ℝ → ℝ} {F : ι → ℝ} {g t : ℝ}
    (h : ∀ i ∈ S, SmallThird (f i) g (F i/8))
    (hg : |g| ≤ π) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    24*|contrast g (fun u => ∑ i ∈ S, f i u) t| ≤ ∑ i ∈ S, F i := by
  have he : contrast g (fun u => ∑ i ∈ S, f i u) t =
      ∑ i ∈ S, contrast g (f i) t := by simp only [contrast_eq,sum_sub_distrib,← mul_sum]
  rw [he]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 24)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i hi => (h i hi).price hg ht

private lemma price_on_subinterval {F : ℝ → ℝ} {x y v r c : ℝ}
    (hi : IntegrableOn F (Set.Icc x y))
    (hn : ∀ z ∈ Set.Icc x y, 0 ≤ F z)
    (hv : x ≤ v) (hw : v+r ≤ y) (hr : 0 ≤ r)
    (hc : ∀ z ∈ Set.Icc v (v+r), c ≤ F z) :
    c*r ≤ ∫ z in Set.Icc x y, F z := by
  have hs : Set.Icc v (v+r) ⊆ Set.Icc x y := Set.Icc_subset_Icc hv hw
  have ha : 0 ≤ᵐ[volume.restrict (Set.Icc x y)] F :=
    (ae_restrict_mem measurableSet_Icc).mono fun u hu => hn u hu
  refine le_trans ?_ (setIntegral_mono_set hi ha (Filter.Eventually.of_forall hs))
  have hi' : IntegrableOn (fun _ => c) (Set.Icc v (v+r)) := continuous_const.integrableOn_Icc
  have hb := setIntegral_mono_on hi' (hi.mono_set hs) measurableSet_Icc hc
  rw [setIntegral_const,Real.volume_real_Icc,add_sub_cancel_left,max_eq_left hr,smul_eq_mul,
    mul_comm] at hb
  exact hb

/-- Simultaneous integrated lower bounds for the value and tilt
derivative prices. A majorant of the three-value test suffices, even
if the seven connected terms are added with signs before projection. -/
theorem six_integrated {β g t : ℝ} (hβ : 0 < β) (hg : |g| ≤ π)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (l : Link 4 n) (a : Frame)
    {A : Finset (Face n)} {P : Face n → C(ℝ,ℝ)} (hA : A.card = 6) (hP : RegularScores β P A)
    {z s d b r : ℝ} (hs : s ∈ Set.Ico (-d) 0) (hb : 0 < b) (hr : 0 < r)
    (hd : 4*r ≤ d) (hk : (512*96^2)*(4*r) ≤ b)
    (hv : 2*b*d ≤ |contrast g (swing 4 l a g β z s P A) t|)
    {x y : ℝ} (hx : x ≤ z-d/β) (hy : z ≤ y) :
    (∀ F : ℝ → ℝ, IntegrableOn F (Set.Icc x y) →
      (∀ u ∈ Set.Icc x y, 24*|signedTest 4 l a g β t P A u| ≤ F u) →
      24*b*r^2 ≤ β*(∫ u in Set.Icc x y, F u)) ∧
    (∀ G : ℝ → ℝ, IntegrableOn G (Set.Icc x y) →
      (∀ u ∈ Set.Icc x y, 24*|deriv (signedTest 4 l a g β t P A) u| ≤ G u) →
      24*b*r ≤ ∫ u in Set.Icc x y, G u) := by
  obtain ⟨v,hv,hv',hv''⟩ := six_persistence hβ hg ht l a hA hP hs hb hr hd hk hv
  have hw := (hx.trans hv)
  have he := hv'.trans hy
  have hsub := Set.Icc_subset_Icc hw he
  constructor
  · intro F hi hf
    have hh := price_on_subinterval hi (fun u h => le_trans (by positivity) (hf u h))
      hw he (div_pos hr hβ).le (c := 24*(b*r)) fun u h =>
        (mul_le_mul_of_nonneg_left (hv'' u h).1 (by norm_num : (0:ℝ) ≤ 24)).trans (hf u (hsub h))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh hβ.le)
    field_simp
  · intro G hj hu
    have hh := price_on_subinterval hj (fun u h => le_trans (by positivity) (hu u h))
      hw he (div_pos hr hβ).le (c := 24*(b*β)) fun u h =>
        (mul_le_mul_of_nonneg_left (hv'' u h).2 (by norm_num : (0:ℝ) ≤ 24)).trans (hu u (hsub h))
    refine le_trans (le_of_eq ?_) hh
    field_simp

/-- An integrated price tending to zero at scale 1/β already implies the
hypothesis on all tilted score laws used in the unmarked-link test.
Only the seven terms above order four are priced, with one common sign
convention. The activation reserve is confined to the lower orders. -/
theorem VanishingContrast.of_averaged_six {n : ℕ → ℕ} {r β z g : ℕ → ℝ} {d w : ℝ}
    {l : ∀ j, Link 4 (n j)} {a : ℕ → Frame}
    {A : ∀ j, Finset (Face (n j))} {P : ∀ j, Face (n j) → C(ℝ,ℝ)}
    (hr : Tendsto r atTop atTop) (hg : Tendsto g atTop (𝓝[≠] 0))
    (hβ : Tendsto β atTop atTop) (hw : ∀ᶠ j in atTop,
      (doubleIndex (doubleIndex (n j)):ℝ)+3 ≤ (r j)^4 ∧ (r j)^18 ≤ β j)
    (hz : ∀ᶠ j in atTop, z j ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ j, RegularScores (β j) (P j) (A j) ∧ (A j).card = 6 ∧ 0 < β j)
    (hd : 0 < d) (he : ∀ᶠ j in atTop, ∀ B ⊆ A j, B.card ≤ 4 →
      ∀ U ∈ activated B, ∀ W, β j*d + z j*scores (β j) (P j) B U ≤ β j * classicalAction 4 U W)
    (hw' : 0 < w) {x y : ℕ → ℝ} (hb : ∀ᶠ j in atTop, x j ≤ z j-w/β j ∧ z j ≤ y j)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ F : ℕ → ℝ → ℝ,
      Tendsto (fun j => β j*(∫ u in Set.Icc (x j) (y j), F j u)) atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, IntegrableOn (F j) (Set.Icc (x j) (y j)) ∧
        ∀ u ∈ Set.Icc (x j) (y j),
          24*|signedTest 4 (l j) (a j) (g j) (β j) t (P j) (A j) u| ≤ F j u) :
    VanishingContrast g (fun j =>
      probe (l j) (a j) (g j) (β j) (z j) (scores (β j) (P j) (A j))) := by
  refine VanishingContrast.of_signed_tail (m := 6) (by decide) hr hg hβ hw hz
    (fun j => ⟨(hp j).1,(hp j).2.1.le,(hp j).2.2⟩) hd he ?_
  have hi : ∀ᶠ s in 𝓝[<] (0:ℝ), s ∈ Set.Ico (-w) 0 :=
    (eventually_mem_nhdsWithin (s := Set.Iio (0:ℝ))).and
      (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (neg_neg_of_pos hw'))) |>.mono
      fun _ hh => ⟨le_of_lt hh.2,hh.1⟩
  refine (hi.frequently.filter_mono (nhdsLT_le_nhdsNE 0)).mono
    fun s hs => ⟨hs.2.le,fun t ht => ?_⟩
  obtain ⟨F,hF,hF'⟩ := h t ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  let b := ε/(2*w)
  have hp' : 0 < b := by unfold b; positivity
  let R := min (w/4) (b/(4*(512*96^2)))
  have hR : 0 < R := by unfold R; positivity
  have ha : 4*R ≤ w := by linarith only [show R ≤ w/4 from min_le_left _ _]
  have hc : (512*96^2)*(4*R) ≤ b := by
    linarith only [show R ≤ b/(4*(512*96^2)) from min_le_right _ _]
  have hk : ∀ᶠ j in atTop, |g j| < π :=
    (tendsto_nhdsWithin_iff.mp hg).1.abs.eventually (gt_mem_nhds (by simpa using pi_pos :
      |(0:ℝ)| < π))
  filter_upwards [hb,hF',hk,hF.eventually (gt_mem_nhds
    (by positivity : 0 < 24*b*R^2))] with j hj hq hk' hv
  rw [Real.dist_eq,sub_zero]
  by_contra! hbad
  rw [show ε = 2*b*w by unfold b; field_simp] at hbad
  exact not_lt.mpr ((six_integrated (hp j).2.2 hk'.le ht (l j) (a j) (hp j).2.1
    (hp j).1 hs hp' hR ha hc hbad hj.1 hj.2).1 _ hq.1 hq.2) hv

end Persistence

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

lemma tilted_real (β z : ℝ) (H : C(Field (doubleIndex n),ℝ)) (V : Field n)
    {B : Set (Field (doubleIndex n))} (hB : MeasurableSet B) :
    (tilted β z V H).real B = (∫ U in B, weight β z V H U) / (∫ U, weight β z V H U) := by
  let f := weight β z V H
  have hp := WilsonBlockElimination.partition_pos volume f (weight_pos β z V H)
  have he : Continuous (fun U => f U) := f.continuous
  have hi : Integrable (fun U => f U / (∫ X, f X)) (volume.restrict B) :=
    (he.div_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn : 0 ≤ᵐ[volume.restrict B] fun U => f U / (∫ X, f X) :=
    Eventually.of_forall fun U => (div_pos (weight_pos β z V H U) hp).le
  rw [Measure.real,tilted,normalizedLaw,withDensity_apply _ hB]
  change (∫⁻ U in B, ENNReal.ofReal (f U/(∫ U, f U))).toReal =
    ((∫ U in B, f U)/(∫ U, f U))
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ENNReal.toReal_ofReal (integral_nonneg_of_ae hn),
    integral_div]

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
  exact (tilted_real β z H V hB).symm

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

theorem RegularScores.identity_overhead {β z : ℝ} (hβ : 0 < β) (hz : z ∈ Set.Icc (0:ℝ) 1)
    {P : Face n → C(ℝ,ℝ)} {A : Finset (Face n)} (hP : RegularScores β P A) :
    overhead β z 1 (scores β P A) ≤ readoutPrice n β := by
  have hx := WilsonHolonomyMarginal.value_abs hβ P A hP.bounded 1
  rw [fieldChordDistance_self,mul_zero,abs_nonpos_iff] at hx
  change scores β P A 1 = 0 at hx
  refine (trial_price hβ.le _ _ 1 1 ?_).trans ?_
  · intro X
    have hw := WilsonHolonomyMarginal.value_abs hβ P A hP.bounded X
    change |scores β P A X| ≤ _ at hw
    rw [hx,mul_zero,zero_sub,← mul_neg]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs _ |>.trans hw) hz.1).trans
      (mul_le_of_le_one_left ((abs_nonneg _).trans hw) hz.2)
  · have h₀ : energy (1 : Field n) 1 1 = 0 := by
      simp [energy,classicalAction,SU2WilsonAveragedLimit.softPenalty_one,
        SU2WilsonAveragedLimit.action_one]
    rw [h₀,hx,mul_zero,mul_zero,sub_zero,zero_add]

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
    exact hP.identity_overhead hβ (by norm_num)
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

/-- Derivative of the actual posterior mass of a fixed event. The two
terms use unnormalized restrictions of the *same* probability law. -/
theorem hasDerivAt_tilted (β z : ℝ) (V : Field n) (H : C(Field (doubleIndex n),ℝ))
    {B : Set (Field (doubleIndex n))} (hB : MeasurableSet B) :
    HasDerivAt (fun t => (tilted β t V H).real B)
      ((1-(tilted β z V H).real B) * (∫ U in B, H U ∂tilted β z V H) -
        (tilted β z V H).real B * (∫ U in Bᶜ, H U ∂tilted β z V H)) z := by
  let W (t : ℝ) U := weight β t V H U
  have hc : Continuous (Function.uncurry W) := by
    change Continuous (fun p : ℝ × Field (doubleIndex n) =>
      posterior β V p.2 * Real.exp ((1-(1-p.1)) * H p.2))
    fun_prop
  have hd (μ : Measure (Field (doubleIndex n))) [IsFiniteMeasure μ] :
      HasDerivAt (fun t => ∫ U, W t U ∂μ) (∫ U, W z U * H U ∂μ) z := by
    apply Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous μ
      W (fun t U => W t U * H U) hc (hc.mul (H.continuous.comp continuous_snd)) _ z
    intro t U
    change HasDerivAt (fun x : ℝ => posterior β V U * Real.exp ((1-(1-x))*H U))
      (posterior β V U * Real.exp ((1-(1-t))*H U) * H U) t
    simp only [sub_sub_cancel]
    simpa [mul_assoc] using (((hasDerivAt_id' t).mul_const (H U)).exp.const_mul (posterior β V U))
  have hp := WilsonBlockElimination.partition_pos volume _ (weight_pos β z V H)
  have he (S) (hs : MeasurableSet S) :
      (∫ U in S, H U ∂tilted β z V H) = (∫ U in S, W z U * H U) / (∫ U, W z U) := by
    rw [tilted,normalizedLaw,setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hs]
    simp only [ENNReal.toReal_ofReal (div_nonneg (weight_pos β z V H _).le hp.le),
      smul_eq_mul,div_mul_eq_mul_div,integral_div,W]
  have hi : Integrable (fun U => W z U * H U) :=
    ((weight β z V H).continuous.mul H.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [he _ hB, he _ hB.compl,tilted_real _ _ _ _ hB]
  convert! (hd (volume.restrict B)).div (hd volume) hp.ne' using 1
  rw [← integral_add_compl hB hi]
  dsimp only [W]
  field_simp
  ring

private lemma event_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set Ω} (hs : MeasurableSet S)
    {F : Ω → ℝ} (hmF : Measurable F) (hi : Integrable F μ) (ha : ∀ x, |F x| ≤ 96)
    {a : ℝ} (ht : a ≤ 1) (he : μ.real (S ∩ {x | F x ≤ a}) ≤ 1/10000000) :
    μ.real S*a-1/100000 ≤ (∫ x in S, F x ∂μ) ∧ (∫ x in S, F x ∂μ) ≤ μ.real S * 96 := by
  let T := S ∩ {x | F x ≤ a}
  have hm : MeasurableSet T := hs.inter (measurableSet_le hmF
    measurable_const)
  constructor
  · have hb : (∫ x in S, a - T.indicator (fun _ => (97:ℝ)) x ∂μ) ≤ ∫ x in S, F x ∂μ := by
      refine setIntegral_mono_on ((integrable_const _).sub
        ((integrable_const _).indicator hm)) hi.integrableOn hs ?_
      intro x hx
      by_cases h : F x ≤ a
      · rw [Set.indicator_of_mem (show x ∈ T from ⟨hx,h⟩)]
        linarith only [ht,(abs_le.mp (ha x)).1]
      · rw [Set.indicator_of_notMem (show x ∉ T from fun h' => h h'.2)]
        linarith only [h]
    rw [integral_sub (integrable_const _) ((integrable_const _).indicator hm),
      setIntegral_indicator hm,Set.inter_eq_self_of_subset_right (Set.inter_subset_left :
        T ⊆ S),setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at hb
    change μ.real T ≤ _ at he
    linarith only [hb,he]
  · simpa only [setIntegral_const,smul_eq_mul] using
      (setIntegral_mono_on hi.integrableOn (integrable_const (96:ℝ)) hs
        (fun x _ => (abs_le.mp (ha x)).2))

private lemma slope_range {p a b : ℝ} (hp : p ∈ Set.Icc (1/4:ℝ) (3/4))
    (ha : p*(13/480)-1/100000 ≤ a ∧ a ≤ p*96)
    (hb : (1-p)*(-(1/2000))-1/100000 ≤ b ∧ b ≤ (1-p)*96) :
    (1-p)*a+p*b ∈ Set.Ioc (1/256:ℝ) 48 := by
  have h₀ : 0 ≤ p := by linarith only [hp.1]
  have h₁ : 0 ≤ 1 - p := by linarith only [hp.2]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha.1 h₁,mul_le_mul_of_nonneg_left hb.1 h₀,
      mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)]
  · linarith only [mul_le_mul_of_nonneg_left ha.2 h₁,mul_le_mul_of_nonneg_left hb.2 h₀,
      sq_nonneg (p-1/2)]

private lemma exp_small {x : ℝ} (hx : x ≤ -24) : Real.exp x ≤ 1/10000000 := by
  refine (Real.exp_le_exp.mpr hx).trans ?_
  rw [Real.exp_neg,inv_eq_one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have he : (2:ℝ)^24 ≤ Real.exp 1 ^ 24 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
  rw [← Real.exp_nat_mul] at he
  norm_num at he ⊢
  linarith only [he]

/-- Probability of at least one large marked holonomy under the
normalized two-step law at the identity output. -/
def activation (β : ℝ) (P : Face n → C(ℝ,ℝ)) (A : Finset (Face n)) (z : ℝ) :=
  (tilted β z 1 (scores β P A)).real (activated A)

/-- A finite-volume slope estimate. The score need not be nonnegative
or ordered by the activation event. The two exceptional sets are
paid by the original energy and the finite evaluation price. -/
theorem transition_slope {β z : ℝ} (hβ : 0 < β) (hz : z ∈ Set.Icc (0:ℝ) 1)
    {P : Face n → C(ℝ,ℝ)} {A : Finset (Face n)} (hP : RegularScores β P A)
    (ha : A.card ≤ 6) (hs : readoutPrice n β + 24 ≤ β/10^12)
    (hp : activation β P A z ∈ Set.Icc (1/4:ℝ) (3/4)) :
    deriv (activation β P A) z ∈ Set.Ioc (β/256) (48*β) := by
  have hc : (A.card:ℝ) ≤ 6 := by exact_mod_cast ha
  have hsep := hP.separation hβ hc
  let H := scores β P A
  let B := activated A
  let μ := tilted β z 1 H
  let F (U : Field (doubleIndex n)) := H U / β
  have hi : Integrable F μ := (H.continuous.div_const β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hm : Measurable F := (H.continuous.div_const β).measurable
  have hf (U) : |F U| ≤ 96 := by exact (hP.absolute hβ hc U).trans (by norm_num)
  have ho : overhead β z 1 H ≤ readoutPrice n β := hP.identity_overhead hβ hz
  have he (S) (hS : MeasurableSet S)
      (hx : ∀ U ∈ S, (U ∈ B → F U ≤ 13/480) ∧ (U ∉ B → 1/2000 ≤ |F U|)) :
      μ.real S ≤ 1/10000000 := by
    have hu := event_bound hβ.le 1 H hS (fun U hU => hsep.energy hβ (by norm_num) hz
      (by norm_num : (0:ℝ) < 1/2000) U (hx U hU))
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at ht
    refine ht.trans (exp_small ?_)
    norm_num [clearance]
    linarith only [ho,hs,hβ]
  have hb : MeasurableSet B := activated_measurable A
  have h₁ := event_mean hb hm hi hf (by norm_num : (13:ℝ)/480 ≤ 1)
    (he _ (hb.inter (measurableSet_le hm measurable_const))
      fun U hu => ⟨fun _ => hu.2,fun hn => (hn hu.1).elim⟩)
  have h₂ := event_mean hb.compl hm.neg hi.neg (fun U => by simpa using hf U)
    (by norm_num : -((1:ℝ)/2000) ≤ 1) (he _ (hb.compl.inter
      (measurableSet_le hm.neg measurable_const)) fun U hu =>
        ⟨fun hy => (hu.1 hy).elim,fun _ => by
          have h : -(F U) ≤ -((1:ℝ)/2000) := hu.2
          exact (neg_le_neg_iff.mp h).trans (le_abs_self _)⟩)
  simp only [Pi.neg_apply] at h₂
  rw [measureReal_compl hb,probReal_univ,integral_neg] at h₂
  have h := slope_range hp h₁ h₂
  dsimp only [F] at h
  rw [integral_div,integral_div] at h
  rw [show deriv (activation β P A) z = _ from (hasDerivAt_tilted β z 1 H hb).deriv]
  change ((1-activation β P A z) * (∫ U in B, H U ∂μ) -
      activation β P A z * (∫ U in Bᶜ, H U ∂μ)) ∈ _
  rw [Set.mem_Ioc] at h ⊢
  constructor
  · have hl := mul_lt_mul_of_pos_right h.1 hβ
    field_simp at hl
    linarith only [hl]
  · have hh := mul_le_mul_of_nonneg_right h.2 hβ.le
    field_simp at hh
    linarith only [hh]

/-- The derivative hypothesis is imposed only on the level set. -/
private lemma level_order {f : ℝ → ℝ} (hf : Continuous f) {a x y : ℝ}
    (hd : ∀ t ∈ Set.Icc (0:ℝ) 1, f t = a → 0 < deriv f t)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hfx : a ≤ f x) (hfy : f y ≤ a) : y ≤ x := by
  by_contra! h
  have up (t) (ht : t ∈ Set.Icc (0:ℝ) 1) (he : f t = a) :
      ∀ᶠ u in 𝓝[≠] t, 0 < slope f t u := by
    have hu := hd t ht he
    have hh := differentiableAt_of_deriv_ne_zero hu.ne'
    exact (hasDerivAt_iff_tendsto_slope.mp hh.hasDerivAt).eventually (lt_mem_nhds hu)
  obtain ⟨b,hb,hb',hfb⟩ : ∃ b, x ≤ b ∧ b < y ∧ a < f b := by
    rcases hfx.eq_or_lt with he|hl
    · have h₁ : ∀ᶠ u in 𝓝[>] x, u < y := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)
      have h₂ : ∀ᶠ u in 𝓝[>] x, x < u := self_mem_nhdsWithin
      obtain ⟨u,hu,hu',hv⟩ := (h₁.and (h₂.and
        ((up x hx he.symm).filter_mono (nhdsGT_le_nhdsNE x)))).exists
      exact ⟨u,hu'.le,hu,he ▸ (slope_pos_iff hu').mp hv⟩
    · exact ⟨x,le_rfl,h,hl⟩
  let S := Set.Icc b y ∩ {t | f t ≤ a}
  have hs : IsCompact S := isCompact_Icc.inter_right (isClosed_le hf continuous_const)
  obtain ⟨c,⟨hc,hfc⟩,hmin⟩ := hs.exists_isLeast ⟨y,⟨hb'.le,le_rfl⟩,hfy⟩
  have hbc : b < c := lt_of_le_of_ne hc.1 fun e => hfb.not_ge (e.symm ▸ hfc)
  have he : f c = a := by
    refine le_antisymm hfc (le_of_not_gt fun hlt => ?_)
    obtain ⟨d,hdr,hdv⟩ := intermediate_value_Ioo' hbc.le hf.continuousOn
      (show a ∈ Set.Ioo (f c) (f b) from ⟨hlt,hfb⟩)
    exact hdr.2.not_ge (hmin ⟨⟨hdr.1.le,hdr.2.le.trans hc.2⟩,hdv.le⟩)
  have h₁ : ∀ᶠ u in 𝓝[<] c, b < u := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hbc)
  have h₂ : ∀ᶠ u in 𝓝[<] c, u < c := self_mem_nhdsWithin
  obtain ⟨u,hu,hu',hv⟩ := (h₁.and (h₂.and ((up c
    ⟨hx.1.trans (hb.trans hc.1),hc.2.trans hy.2⟩ he).filter_mono (nhdsLT_le_nhdsNE c)))).exists
  rw [slope_comm] at hv
  exact hu'.not_ge (hmin ⟨⟨hu.le,hu'.le.trans hc.2⟩,((slope_pos_iff hu').mp hv).le.trans he.le⟩)

/-- The probability transition is a single interval even if the
probability is not monotone outside the interval. -/
theorem transition_band {β a b : ℝ} (hβ : 0 < β)
    {P : Face n → C(ℝ,ℝ)} {A : Finset (Face n)} (hP : RegularScores β P A)
    (ha : A.card ≤ 6) (hs : readoutPrice n β + 24 ≤ β/10^12)
    (h₀ : 0 ≤ a) (h₁ : b ≤ 1) (hab : a ≤ b)
    (hl : activation β P A a < 1/4) (hr : 3/4 < activation β P A b) :
    (∃! z, z ∈ Set.Icc (0:ℝ) 1 ∧ activation β P A z = 1/2) ∧
    ∃ u v, a < u ∧ v < b ∧ 1/(96*β) ≤ v-u ∧ v-u < 128/β ∧
      {z ∈ Set.Icc (0:ℝ) 1 | activation β P A z ∈ Set.Icc (1/4) (3/4)} = Set.Icc u v := by
  let f := activation β P A
  have hf : Continuous f := continuous_tilted β 1 (scores β P A) (activated_measurable A)
  have ex (p) (hp : p ∈ Set.Icc (1/4:ℝ) (3/4)) : ∃ t ∈ Set.Ioo a b, f t = p :=
    intermediate_value_Ioo hab hf.continuousOn ⟨hl.trans_le hp.1,hp.2.trans_lt hr⟩
  have mem {x} (hx : x ∈ Set.Ioo a b) : x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨h₀.trans hx.1.le,hx.2.le.trans h₁⟩
  have ord (p) (hp : p ∈ Set.Icc (1/4:ℝ) (3/4)) {x y}
      (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
      (hfx : p ≤ f x) (hfy : f y ≤ p) : y ≤ x :=
    level_order (a := p) hf (fun t ht he => lt_trans (by positivity)
      (transition_slope hβ ht hP ha hs (show f t ∈ Set.Icc (1/4:ℝ) (3/4) from he.symm ▸ hp)).1) hx hy hfx hfy
  constructor
  · have hh : (1/2:ℝ) ∈ Set.Icc (1/4:ℝ) (3/4) := by norm_num
    obtain ⟨t,ht,he⟩ := ex _ hh
    refine ⟨t,⟨mem ht,he⟩,fun y hy => le_antisymm ?_ ?_⟩
    · exact ord _ hh (mem ht) hy.1 he.ge hy.2.le
    · exact ord _ hh hy.1 (mem ht) hy.2.ge he.le
  have hl' : (1/4:ℝ) ∈ Set.Icc (1/4:ℝ) (3/4) := by norm_num
  have hr' : (3/4:ℝ) ∈ Set.Icc (1/4:ℝ) (3/4) := by norm_num
  obtain ⟨u,hu,eu⟩ := ex _ hl'
  obtain ⟨v,hv,ev⟩ := ex _ hr'
  have huv : u < v := by
    refine lt_of_le_of_ne (ord _ hl' (mem hv) (mem hu) (by linarith only [ev]) eu.le) ?_
    rintro rfl
    linarith only [eu,ev]
  have sub : Set.Icc u v ⊆ Set.Icc (0:ℝ) 1 :=
    Set.Icc_subset_Icc (mem hu).1 (mem hv).2
  have band (t) (ht : t ∈ Set.Icc u v) : f t ∈ Set.Icc (1/4:ℝ) (3/4) := by
    constructor
    · by_contra! h
      have he := (ord _ hl' (mem hu) (sub ht) eu.ge h.le).antisymm ht.1
      exact h.ne (he ▸ eu)
    · by_contra! h
      have he := (ord _ hr' (sub ht) (mem hv) h.le ev.le).antisymm ht.2
      exact h.ne (he ▸ ev).symm
  have hd : Differentiable ℝ f := fun t =>
    (hasDerivAt_tilted β t 1 (scores β P A) (activated_measurable A)).differentiableAt
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f huv hf.continuousOn hd.differentiableOn
  have ht' := Set.Ioo_subset_Icc_self ht
  have hm := transition_slope hβ (sub ht') hP ha hs (band _ ht')
  change deriv f t ∈ _ at hm
  rw [he,eu,ev,Set.mem_Ioc] at hm
  refine ⟨u,v,hu.1,hv.2,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ (sub_pos.mpr huv)).mp hm.2]
  · rw [lt_div_iff₀ hβ]
    linarith only [(lt_div_iff₀ (sub_pos.mpr huv)).mp hm.1]
  · exact Set.Subset.antisymm (fun t ht => ⟨ord _ hl' ht.1 (mem hu) ht.2.1 eu.le,
      ord _ hr' (mem hv) ht.1 ev.ge ht.2.2⟩) (fun t ht => ⟨sub ht,band _ ht⟩)

/-- Three four-element tests suffice to charge each marked face twice. -/
theorem six_of_four {ι : Type*} {A : Finset ι} (ha : A.card = 6)
    (F : ι → ℝ) {r : ℝ} (h : ∀ B ⊆ A, B.card = 4 → ∑ p ∈ B, F p ≤ r) :
    ∑ p ∈ A, F p ≤ 3/2*r := by
  classical
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq (show 2 ≤ A.card by omega)
  have he : (A \ B).card = 4 := by rw [card_sdiff_of_subset hB,ha,hb]
  obtain ⟨C,hC,hc⟩ := exists_subset_card_eq (show 2 ≤ (A \ B).card by omega)
  have hd : C ⊆ A := hC.trans sdiff_subset
  have hh : Disjoint B C :=
    disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp (hC hq)).2 hp
  have h₁ := h _ sdiff_subset he
  have h₂ := h (A \ C) sdiff_subset (by rw [card_sdiff_of_subset hd,ha,hc])
  have h₃ := h (B ∪ C) (union_subset hB hd) (by rw [card_union_of_disjoint hh,hb,hc])
  rw [sum_union hh] at h₃
  linarith only [h₁,h₂,h₃,sum_sdiff (f := F) hB,sum_sdiff (f := F) hd]

private lemma less_quarter {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : Set Ω} {r : ℝ} (h : μ B ≤ ENNReal.ofReal (Real.exp r)) (hr : r ≤ -24) :
    μ.real B < 1/4 := by
  have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hm
  exact hm.trans_lt ((exp_small hr).trans_lt (by norm_num))

/-- The measured four-face reserve and a single strict six-face trial
locate the entire central band and bound its width on both sides. -/
theorem six_transition_band {β : ℝ} (hβ : 0 < β) (P : Face n → C(ℝ,ℝ)) (A : Finset (Face n))
    (hP : RegularScores β P A) (hlip : ∀ p ∈ A, Subtraction β (P p))
    (ha : A.card = 6) (hs : readoutPrice n β + 24 ≤ β/10^12)
    (hfour : ∀ B ⊆ A, B.card = 4 → ∀ X Y,
      scores β P B X ≤ 49999/50000 * β * classicalAction 4 X Y)
    (U : Field (doubleIndex n)) (W : Field (doubleIndex (doubleIndex n)))
    (htrial : energy 1 U W ≤ 6981586/1000000)
    (hh : 6*(1177189/1000000)*β ≤ scores β P A U) :
    (∃! z, z ∈ Set.Icc (0:ℝ) 1 ∧ activation β P A z = 1/2) ∧
    ∃ u v, 66668/100000 < u ∧ v < 98846/100000 ∧ 1/(96*β) ≤ v-u ∧ v-u < 128/β ∧
      {z ∈ Set.Icc (0:ℝ) 1 | activation β P A z ∈ Set.Icc (1/4) (3/4)} = Set.Icc u v := by
  have hsep := hP.separation hβ (m := (A.card:ℝ)) le_rfl
  let a : ℝ := 66668/100000
  let b : ℝ := 98846/100000
  have ho : overhead β a 1 (scores β P A) ≤ readoutPrice n β := by
    exact hP.identity_overhead hβ (by norm_num [a])
  have ht := scores_trial hβ (show b ∈ Set.Icc (0:ℝ) 1 by norm_num [b]) 1 P A hlip U W
  refine transition_band hβ hP ha.le hs (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · apply less_quarter (event_bound (z := a) (c := 1/10^12) hβ.le 1 (scores β P A)
      (activated_measurable A) ?_) (by
        rw [← mul_div_assoc,mul_one,sub_le_iff_le_add,add_comm,← sub_eq_add_neg]
        exact ho.trans (le_sub_iff_add_le.mpr hs))
    intro X hX Y
    have hu : scores β P A X ≤ 3/2*(49999/50000*β*classicalAction 4 X Y) :=
      six_of_four ha (fun p => WilsonHolonomyMarginal.remainder β p (P p)
        (β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p X)) (fun B hB hn => hfour B hB hn X Y)
    dsimp only [a]
    linarith only [hu,hβ,mul_le_mul_of_nonneg_left (hsep.large X hX Y) hβ.le]
  · have hh' : overhead β b 1 (scores β P A) ≤ -24 := by
      dsimp only [b] at ht ⊢
      linarith only [hβ,ht,hs,hh,mul_le_mul_of_nonneg_left htrial hβ.le]
    have hn := less_quarter (event_bound (z := b) (c := 0) hβ.le 1 (scores β P A)
      (activated_measurable A).compl (fun X hX Y => by
        have hc := (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ _).trans
          (SU2WilsonAveragedClassical.action_le_classicalAction (by norm_num : (0:ℝ) ≤ 4) X Y)
        dsimp only [b]
        linarith only [(div_le_iff₀ hβ).mp (hsep.small X hX Y),mul_nonneg hβ.le hc]))
      (by simpa only [mul_zero,sub_zero] using hh')
    rw [probReal_compl_eq_one_sub (activated_measurable A)] at hn
    change 3/4 < (tilted β b 1 (scores β P A)).real (activated A)
    linarith only [hn]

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
    (hprice : VanishingContrast g
      (fun j => probe (l j) (a j) (g j) (β j) (z j) (H j (A j)))) :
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
    (hprice.comp hσ)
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
    (hprice : VanishingContrast g
      (fun j => probe (l j) (a j) (g j) (β j) (z j) (scores (β j) (P j) (A j))))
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

open WilsonKernelOutputResponse (tangentPair pairing_flow flow continuous_flow generator)
open SU2WilsonAveragedFiniteEnergy (log_density_eq_sum)
open SU2WilsonAveragedPaths (mean norm_mean_le)

private lemma sin_error (s : ℝ) : |sin s - s| ≤ |s|^3 / 6 := by
  have hh (t : ℝ) (ht : 0 ≤ t) : |sin t - t| ≤ t^3/6 := by
    exact abs_le.mpr ⟨by linarith only [Real.sin_ge_sub_cube ht],
      (sub_nonpos.mpr (Real.sin_le ht)).trans (by positivity)⟩
  rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hs]; exact hh _ hs
  · rw [abs_of_nonpos hs, ← abs_neg (sin s - s),neg_sub,
      show s-sin s = sin (-s)-(-s) by rw [Real.sin_neg]; ring]
    exact hh _ (neg_nonneg.mpr hs)

private lemma cos_error (s : ℝ) : |cos s - 1 + s^2/2| ≤ |s|^4 / 24 := by
  have he : cos s - 1 + s^2/2 = -2 * ((sin (s/2) - s/2) * (sin (s/2) + s/2)) := by
    have hc := Real.cos_two_mul' (s/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hc
    linarith only [hc,Real.sin_sq_add_cos_sq (s/2)]
  rw [he,abs_mul,abs_mul]
  have ht := (abs_add_le (sin (s/2)) (s/2)).trans (add_le_add Real.abs_sin_le_abs le_rfl)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (sin_error _) ht
    (abs_nonneg _) (by positivity)) (abs_nonneg (-2:ℝ))).trans_eq ?_
  rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

/-- A simultaneous readout, allowing a finitely supported redistribution
by a gauge rotation along the same axis. -/
def rotated (v : Link 4 n → ℝ) (a : Frame) (g t : ℝ) : Field n :=
  fun l => flow a (g*(t*v l))

def stiffness (v : Link 4 n → ℝ) (U : Field (doubleIndex n)) :=
  ∑ l, 2 * v l ^ 2 * pairing 1 (mean U l)

def current (v : Link 4 n → ℝ) (a : Frame) (g : ℝ) (U : Field (doubleIndex n)) :=
  ∑ l, 4 / g * v l * tangentPair a (mean U l) 1

def rotationBound (v : Link 4 n → ℝ) :=
  ∑ l, (2 * v l ^ 2 + |v l|^3 + |v l|^4)

lemma stiffness_le (v : Link 4 n → ℝ) (U : Field (doubleIndex n)) :
    stiffness v U ≤ rotationBound v := by
  refine sum_le_sum (fun l _ => ?_)
  have h := (abs_le.mp ((abs_pairing_le 1 _).trans (norm_mean_le U l))).2
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*v l ^ 2 by positivity)
  rw [mul_one] at h'
  exact h'.trans ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

lemma continuous_stiffness (v : Link 4 n → ℝ) : Continuous (stiffness v) := by
  unfold stiffness pairing
  apply continuous_finsetSum
  intro l _
  have hp := (continuous_const (y := SU2WilsonCoordinates.quaternion 1)).inner
    (SU2WilsonAveragedPaths.continuous_mean l) (𝕜 := ℝ)
  exact hp.const_mul (2 * v l ^ 2)

lemma continuous_current (v : Link 4 n → ℝ) (a : Frame) (g : ℝ) :
    Continuous (current v a g) := by
  unfold current tangentPair
  apply continuous_finsetSum
  intro l _
  have hp := (continuous_const (y := WilsonKernelOutputResponse.generator a *
    SU2WilsonCoordinates.quaternion 1)).inner (SU2WilsonAveragedPaths.continuous_mean l) (𝕜 := ℝ)
  exact hp.const_mul (4 / g * v l)

private lemma rotation_ratio (s : ℝ) (q : ℍ) (a : Frame) (u : ℝ) :
    log (rho s q (flow a u)) - log (rho s q 1) =
      s*((cos u-1)*pairing 1 q + sin u * tangentPair a q 1) := by
  have he (v : SU2) : -log (rho s q v) = -s*pairing v q+log (Z s q) :=
    SU2WilsonAveragedHessian.negLogRho_eq s v q
  have h := he (flow a u * 1)
  rw [pairing_flow,mul_one] at h
  linarith only [h,he 1]

lemma rotation_local (a : Frame) {q : ℍ} (hq : ‖q‖ ≤ 1) (v : ℝ)
    {g t β : ℝ} (hb : β*g^2=1) (hg : |g| ≤ 1) (ht : |t| ≤ 1) :
    |-t^2*(2*v^2*pairing 1 q) + t*(4/g*v*tangentPair a q 1) -
      (log (rho (4*β) q (flow a (g*(t*v)))) - log (rho (4*β) q 1))| ≤
      |g| * (2*v^2 + |v|^3 + |v|^4) := by
  have hn : g ≠ 0 := by intro h; simp [h] at hb
  have hp : β = (g^2)⁻¹ := eq_inv_of_mul_eq_one_left hb
  have hm : |tangentPair a q 1| ≤ 1 := by
    have hu := (abs_pairing_le a.1 q).trans hq
    simpa only [pairing,tangentPair,generator,quaternion_one,mul_one] using hu
  let u := g*(t*v)
  let D := pairing 1 q
  let X := tangentPair a q 1
  have hd : |D| ≤ 1 := (abs_pairing_le _ _).trans hq
  have h₁ := (abs_add_le ((cos u - 1 + u^2/2)*D) ((sin u-u)*X))
  rw [abs_mul,abs_mul] at h₁
  have h₂ := h₁.trans (add_le_add
    (mul_le_mul (cos_error u) hd (abs_nonneg _) (by positivity))
    (mul_le_mul (sin_error u) hm (abs_nonneg _) (by positivity)))
  have hu : |u| ≤ |g| * |v| := by
    rw [show u=g*(t*v) from rfl,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) ht) (abs_nonneg _)
  rw [rotation_ratio,hp, show -t^2*(2*v^2*pairing 1 q)+t*(4/g*v*tangentPair a q 1)-
      4*(g^2)⁻¹*((cos u-1)*D+sin u*X) =
      -(4*(g^2)⁻¹)*((cos u - 1 + u^2/2)*D + (sin u-u)*X) by
        unfold u D X; field_simp; ring,abs_mul,abs_neg]
  have hv : 0 < |g| := abs_pos.mpr hn
  rw [abs_of_pos (by positivity : 0 < 4*(g^2)⁻¹), ← sq_abs g]
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_
  calc
    _ ≤ 4*(|g|^2)⁻¹*((|g| * |v|)^4/24*1+(|g| * |v|)^3/6*1) := by gcongr
    _ = |g| * (|g| * |v|^4/6 + 2*|v|^3/3) := by field_simp;ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hv.le
      linarith only [mul_le_of_le_one_left (show 0 ≤ |v|^4 by positivity) hg,
        sq_nonneg v,show 0 ≤ |v|^3 by positivity,show 0 ≤ |v|^4 by positivity]

def logRatio (β z : ℝ) (H : C(Field (doubleIndex n),ℝ)) (V : Field n)
    (U : Field (doubleIndex n)) :=
  log (weight β z V H U) - log (weight β z 1 H U)

lemma continuous_logRatio (β z : ℝ) (H : C(Field (doubleIndex n),ℝ)) (V : Field n) :
    Continuous (logRatio β z H V) :=
  ((weight β z V H).continuous.log (fun U => (weight_pos β z V H U).ne')).sub
    ((weight β z 1 H).continuous.log (fun U => (weight_pos β z 1 H U).ne'))

/-- Uniform in the fine and middle fields, the tilt and the mark set.
The error is small at fixed spatial support and fixed amplitudes. -/
theorem rotation_error (z : ℝ) (H : C(Field (doubleIndex n),ℝ)) (a : Frame)
    (v : Link 4 n → ℝ) {g t β : ℝ} (hb : β*g^2=1) (hg : |g| ≤ 1) (ht : |t| ≤ 1)
    (U : Field (doubleIndex n)) :
    |-t^2*stiffness v U + t*current v a g U - logRatio β z H (rotated v a g t) U| ≤
      |g| * rotationBound v := by
  unfold logRatio stiffness current rotationBound
  rw [log_weight,log_weight,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub,
    log_density_eq_sum,log_density_eq_sum,← sum_sub_distrib,
    mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib,mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum
    (fun l _ => rotation_local a (norm_mean_le U l) (v l) hb hg ht))

open _root_.ProbabilityTheory (cond cond_isProbabilityMeasure)
open ProbabilityTheory.ConditionalMoments (integral_cond_mul)

/-- Ratio of the two unnormalized integrals over the same event. -/
def ratio (β z : ℝ) (H : C(Field (doubleIndex n),ℝ)) (B : Set (Field (doubleIndex n)))
    (V : Field n) :=
  (∫ U in B, weight β z V H U) / (∫ U in B, weight β z 1 H U)

theorem conditional_ratio (β z : ℝ) (H : C(Field (doubleIndex n),ℝ)) (V : Field n)
    {B : Set (Field (doubleIndex n))} (hB : MeasurableSet B) (h : volume B ≠ 0) :
    (∫ U, Real.exp (logRatio β z H V U) ∂cond (tilted β z 1 H) B) = ratio β z H B V := by
  let F : C(Field (doubleIndex n),ℝ) :=
    ⟨fun U => Real.exp (logRatio β z H V U), (continuous_logRatio β z H V).rexp⟩
  have he (U) : weight β z 1 H U * F U = weight β z V H U := by
    change _ * Real.exp (_-_) = _
    rw [exp_sub,exp_log (weight_pos _ _ _ _ _),exp_log (weight_pos _ _ _ _ _),
      mul_div_cancel₀ _ (weight_pos _ _ _ _ _).ne']
  have := cond_isProbabilityMeasure h
  rw [tilted,WilsonBlockElimination.cond_normalizedLaw volume _ (weight_pos β z 1 H) hB]
  change (∫ U, F U ∂normalizedLaw (cond volume B) (weight β z 1 H)) = _
  rw [integral_normalizedLaw _ _ (weight_pos _ _ _ _),WilsonBlockElimination.expectation]
  simp only [he]
  have hp : 0 < volume.real B := ENNReal.toReal_pos h (measure_ne_top volume B)
  unfold ratio
  rw [←integral_cond_mul hB,←integral_cond_mul hB,mul_div_mul_left _ _ hp.ne']

lemma ratio_probability (β z : ℝ) (H : C(Field (doubleIndex n),ℝ)) (V : Field n)
    {B : Set (Field (doubleIndex n))} (hB : MeasurableSet B)
    (hp : (tilted β z 1 H).real B ≠ 0) :
    ratio β z H B V * (tilted β z 1 H).real B =
      (tilted β z V H).real B * ratio β z H Set.univ V := by
  rw [tilted_real _ _ _ _ hB] at hp
  have hn := left_ne_zero_of_mul (by simpa only [div_eq_mul_inv] using hp)
  have he := (WilsonBlockElimination.partition_pos volume _ (weight_pos β z V H)).ne'
  simp only [ratio,tilted_real _ _ _ _ hB,Measure.restrict_univ]
  rw [div_mul_div_cancel₀ hn,div_mul_div_cancel₀ he]

/-- Passing between a phase and its complement by taking the odds. -/
theorem match_ratio (n : ℕ → ℕ) (β z : ℕ → ℝ)
    (H : ∀ j, C(Field (doubleIndex (n j)),ℝ)) (V : ∀ j, Field (n j))
    (B : ∀ j, Set (Field (doubleIndex (n j)))) (hB : ∀ j, MeasurableSet (B j))
    {p r : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (h₀ : Tendsto (fun j => (tilted (β j) (z j) 1 (H j)).real (B j)) atTop (𝓝 p))
    (h₁ : Tendsto (fun j => (tilted (β j) (z j) (V j) (H j)).real (B j)) atTop (𝓝 p))
    (hr : Tendsto (fun j => ratio (β j) (z j) (H j) (B j)ᶜ (V j)) atTop (𝓝 r)) :
    Tendsto (fun j => ratio (β j) (z j) (H j) (B j) (V j)) atTop (𝓝 r) := by
  have h := (hr.mul ((tendsto_const_nhds (x := (1:ℝ))).sub h₀)).div
    ((tendsto_const_nhds (x := (1:ℝ))).sub h₁) (sub_pos.mpr hp.2).ne'
  rw [mul_div_cancel_right₀ _ (sub_pos.mpr hp.2).ne'] at h
  have hm := (h₁.mul h).div h₀ hp.1.ne'
  rw [mul_div_cancel_left₀ _ hp.1.ne'] at hm
  refine hm.congr' ?_
  filter_upwards [h₀.eventually (Ioo_mem_nhds hp.1 hp.2),
    h₁.eventually (Ioo_mem_nhds hp.1 hp.2)] with j h₀j h₁j
  have hu := ratio_probability (β j) (z j) (H j) (V j) (hB j) h₀j.1.ne'
  have hv := ratio_probability (β j) (z j) (H j) (V j) (hB j).compl
    (by rw [probReal_compl_eq_one_sub (hB j)]; exact (sub_pos.mpr h₀j.2).ne')
  rw [probReal_compl_eq_one_sub (hB j),probReal_compl_eq_one_sub (hB j)] at hv
  simp only [Pi.div_apply]
  rw [hv,mul_div_cancel_left₀ _ (sub_pos.mpr h₁j.2).ne',← hu,mul_div_cancel_right₀ _ h₀j.1.ne']

/-- The measured large-field law cannot lose stiffness on a set of
positive limiting probability if both probabilities match and the
complement has Gaussian ratios. The amplitudes and the volume can
vary. No bound on the transverse current is assumed. -/
theorem conditional_stiffness (n : ℕ → ℕ) (β g z : ℕ → ℝ)
    (H : ∀ j, C(Field (doubleIndex (n j)),ℝ)) (B : ∀ j, Set (Field (doubleIndex (n j))))
    (a : ℕ → Frame) (v : ∀ j, Link 4 (n j) → ℝ)
    {p κ γ C : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hk : γ < κ)
    (hg : Tendsto g atTop (𝓝 0)) (hb : ∀ j, β j * g j^2 = 1)
    (hc : ∀ j, rotationBound (v j) ≤ C)
    (hB : ∀ j, MeasurableSet (B j))
    (h₀ : Tendsto (fun j => (tilted (β j) (z j) 1 (H j)).real (B j)) atTop (𝓝 p))
    (h₁ : ∀ t ∈ Set.Icc (-1:ℝ) 1, Tendsto (fun j =>
      (tilted (β j) (z j) (rotated (v j) (a j) (g j) t) (H j)).real (B j)) atTop (𝓝 p))
    (hr : ∀ t ∈ Set.Icc (-1:ℝ) 1, Tendsto (fun j =>
      ratio (β j) (z j) (H j) (B j)ᶜ (rotated (v j) (a j) (g j) t))
      atTop (𝓝 (Real.exp (-t^2*κ)))) :
    Tendsto (fun j => (cond (tilted (β j) (z j) 1 (H j)) (B j)).real
      {U | stiffness (v j) U ≤ γ}) atTop (𝓝 0) := by
  let V (t : ℝ) (j : ℕ) := rotated (v j) (a j) (g j) t
  let ν j := cond (tilted (β j) (z j) 1 (H j)) (B j)
  have hν (j : ℕ) : IsFiniteMeasure (ν j) := by
    by_cases h : tilted (β j) (z j) 1 (H j) (B j) = 0
    · unfold ν
      rw [_root_.ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h]
      infer_instance
    · have h' : IsProbabilityMeasure (ν j) := cond_isProbabilityMeasure h
      infer_instance
  refine ProbabilityTheory.GeometricMomentRigidity.Symmetric.gaussian_tail ν
    (fun j => stiffness (v j)) (fun j => current (v j) (a j) (g j))
    (fun t j => logRatio (β j) (z j) (H j) (V t j))
    (fun j => (continuous_stiffness _).measurable)
    (fun j => Eventually.of_forall fun U => (stiffness_le (v j) U).trans (hc j)) hk
    ?_ ?_ ?_ ?_
  · intro t _ j
    exact (continuous_logRatio _ _ _ _).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · intro t _ j
    exact ((continuous_const.mul (continuous_stiffness (v j))).add
      (continuous_const.mul (continuous_current (v j) (a j) (g j)))).rexp.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · intro t ht
    refine ⟨fun j => |g j| * C,by simpa using hg.abs.mul_const C,?_⟩
    filter_upwards [hg.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))] with j hj
    exact Eventually.of_forall fun U => by
      exact (rotation_error _ _ _ _ (hb j) hj.le (abs_le.mpr ht) U).trans
        (mul_le_mul_of_nonneg_left (hc j) (abs_nonneg _))
  · intro t ht
    refine (match_ratio n β z H (V t) B hB hp h₀ (h₁ t ht) (hr t ht)).congr' ?_
    filter_upwards [h₀.eventually (lt_mem_nhds hp.1)] with j hj
    refine (conditional_ratio _ _ _ _ (hB j) ?_).symm
    intro he
    have hu : tilted (β j) (z j) 1 (H j) (B j) = 0 :=
      withDensity_absolutelyContinuous volume _ he
    simp [Measure.real,hu] at hj

open StrongCouplingCrossing (Site step)
open SU2WilsonAssembly.ScaleTwo (plaquetteAction_gauge)

/-- Adding a lattice gradient to one thermal probe. -/
def redistribute (l : Link 4 n) (f : Site 4 n → ℝ) (i : Link 4 n) :=
  f i.1 + (if i=l then 1 else 0) - f (i.1 + step i.2)

lemma rotated_redistribute (l : Link 4 n) (f : Site 4 n → ℝ) (a : Frame) (g t : ℝ) :
    rotated (redistribute l f) a g t =
      WilsonDyadicGeometry.gaugeAct (fun x => flow a (g*(t*f x))) (axis l a g t) := by
  have hn (s : ℝ) : flow a (-s) = (flow a s)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← WilsonKernelOutputResponse.flow_add,neg_add_cancel,WilsonKernelOutputResponse.flow_zero]
  funext i
  simp only [redistribute,rotated,WilsonDyadicGeometry.gaugeAct,axis,WilsonOrderedLie.rotateLink,Pi.one_apply,
    sub_eq_add_neg,mul_add,mul_neg,WilsonKernelOutputResponse.flow_add,hn]
  by_cases hi : i=l <;> simp [hi]

lemma rotated_weight (β z : ℝ) (A : Finset (Face n)) (P : Face n → C(ℝ,ℝ))
    (V : Field n) (G : Site 4 (doubleIndex n) → SU2) (U : Field (doubleIndex n)) :
    weight β z (WilsonDyadicGeometry.gaugeAct (fun x => G (doubleSite x)) V) (scores β P A) (WilsonDyadicGeometry.gaugeAct G U) =
      weight β z V (scores β P A) U := by
  have hs : scores β P A (WilsonDyadicGeometry.gaugeAct G U) = scores β P A U := by
    simp only [scores,value,ContinuousMap.coe_mk,plaquetteAction_gauge]
  have hw : coupledDensity (doubleIndex n) 4 β (WilsonDyadicGeometry.gaugeAct G U) =
      coupledDensity (doubleIndex n) 4 β U :=
    SU2WilsonAveragedGauge.coarseDensity_gauge _ (4*β) _
      (SU2WilsonAssembly.ScaleTwo.fineDensity_gauge _ β) G U
  change coupledDensity _ 4 β (WilsonDyadicGeometry.gaugeAct G U) *
      density n (4*β) (WilsonDyadicGeometry.gaugeAct (fun x => G (doubleSite x)) V,WilsonDyadicGeometry.gaugeAct G U) *
      Real.exp ((1-(1-z))*scores β P A (WilsonDyadicGeometry.gaugeAct G U)) = _
  rw [hs,hw,density_gauge]
  rfl

theorem setIntegral_weight_gauge (β z : ℝ) (A : Finset (Face n)) (P : Face n → C(ℝ,ℝ))
    (V : Field n) (G : Site 4 n → SU2) {B : Set (Field (doubleIndex n))} (hB : MeasurableSet B)
    (hi : ∀ (F : Site 4 (doubleIndex n) → SU2) (U : Field (doubleIndex n)), WilsonDyadicGeometry.gaugeAct F U ∈ B ↔ U ∈ B) :
    (∫ U in B, weight β z (WilsonDyadicGeometry.gaugeAct G V) (scores β P A) U) =
      ∫ U in B, weight β z V (scores β P A) U := by
  let G' : Site 4 (doubleIndex n) → SU2 :=
    Function.extend (doubleSite (d := 4) (n := n)) G (fun _ => 1)
  have he : (fun x => G' (doubleSite x)) = G :=
    funext fun x => doubleSite_injective.extend_apply G (fun _ => 1) x
  have hm := SU2WilsonAveragedGauge.measurePreserving_gaugeAct G'
  have hu := integral_map_of_stronglyMeasurable (μ := (volume : Measure (Field (doubleIndex n))))
    hm.measurable ((weight β z (WilsonDyadicGeometry.gaugeAct G V) (scores β P A)).continuous.stronglyMeasurable.indicator hB)
  rw [hm.map_eq] at hu
  rw [← integral_indicator hB,← integral_indicator hB,hu]
  apply integral_congr_ae
  filter_upwards [] with U
  by_cases h : U ∈ B
  · rw [Set.indicator_of_mem ((hi _ _).mpr h),Set.indicator_of_mem h,← he,rotated_weight]
  · rw [Set.indicator_of_notMem (mt (hi _ _).mp h),Set.indicator_of_notMem h]

lemma gauge_readout (β z : ℝ) (A : Finset (Face n)) (P : Face n → C(ℝ,ℝ))
    (l : Link 4 n) (f : Site 4 n → ℝ) (a : Frame) (g t : ℝ) :
    let V := rotated (redistribute l f) a g t
    let H := scores β P A
    (tilted β z V H).real (activated A) = (tilted β z (axis l a g t) H).real (activated A) ∧
    ratio β z H (activated A)ᶜ V = ratio β z H (activated A)ᶜ (axis l a g t) := by
  dsimp only
  rw [rotated_redistribute]
  have h {B : Set (Field (doubleIndex n))} := setIntegral_weight_gauge β z A P (axis l a g t) (fun x => flow a (g*(t*f x))) (B := B)
  have he (F : Site 4 (doubleIndex n) → SU2) (U : Field (doubleIndex n)) :
      WilsonDyadicGeometry.gaugeAct F U ∈ activated A ↔ U ∈ activated A := by
    simp only [activated,Set.mem_ofPred_eq,plaquetteAction_gauge]
  have ha := activated_measurable A
  have hw := h MeasurableSet.univ (fun _ _ => iff_of_true (Set.mem_univ _) (Set.mem_univ _))
  simp only [Measure.restrict_univ] at hw
  rw [tilted_real _ _ _ _ ha,tilted_real _ _ _ _ ha,h ha he,hw]
  exact ⟨rfl, by unfold ratio; rw [h ha.compl (fun F U => not_congr (he F U))]⟩

/-- Redistributed readouts preserve the activated fraction when
the connected projection is small through the activation layer. -/
theorem gauge_activation {n : ℕ → ℕ} {r β z g : ℕ → ℝ} {m q : ℝ}
    (l : ∀ j, Link 4 (n j)) (a : ℕ → Frame) (f : ∀ j, Site 4 (n j) → ℝ)
    (A : ∀ j, Finset (Face (n j))) (P : ∀ j, Face (n j) → C(ℝ,ℝ))
    (hm : 0 < m) (hr : Tendsto r atTop atTop) (hg : Tendsto g atTop (𝓝 0))
    (hβ : Tendsto β atTop atTop) (hb : ∀ j, β j * g j^2 = 1)
    (hw : ∀ᶠ j in atTop,
      (doubleIndex (doubleIndex (n j)):ℝ)+3 ≤ (r j)^4 ∧ (r j)^18 ≤ β j)
    (hz : ∀ᶠ j in atTop, z j ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ j, RegularScores (β j) (P j) (A j) ∧ ((A j).card:ℝ) ≤ m ∧ 0 < β j)
    (hprice : ∀ σ : ℝ, |σ| = 1 → VanishingContrast (fun j => σ*g j)
      (fun j => probe (l j) (a j) (σ*g j) (β j) (z j) (scores (β j) (P j) (A j))))
    (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (h₀ : Tendsto (fun j => (tilted (β j) (z j) 1 (scores (β j) (P j) (A j))).real
      (activated (A j))) atTop (𝓝 q)) :
    ∀ t ∈ Set.Icc (-1:ℝ) 1, Tendsto (fun j => (tilted (β j) (z j)
      (rotated (redistribute (l j) (f j)) (a j) (g j) t)
      (scores (β j) (P j) (A j))).real (activated (A j))) atTop (𝓝 q) := by
  intro t ht
  obtain ⟨σ,hσ,he⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * |t| = t := by
    rcases le_total 0 t with h|h
    · exact ⟨1,abs_one,by simp [abs_of_nonneg h]⟩
    · exact ⟨-1,by norm_num,by simp [abs_of_nonpos h]⟩
  have hu : Tendsto (fun j => σ*g j) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hg.const_mul σ,?_⟩
    exact Eventually.of_forall fun j => mul_ne_zero (by intro h; simp [h] at hσ)
      (by intro h; have h' := hb j; simp [h] at h')
  refine (activation_stability l a A P hm hr hu hβ hw hz hp (hprice σ hσ) hq.2 h₀
    |t| ⟨abs_nonneg _,abs_le.mpr ht⟩).congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [(gauge_readout (β j) (z j) (A j) (P j) (l j) (f j) (a j) (g j) t).1]
  unfold axis
  rw [mul_right_comm σ,he,mul_comm t]

/-- The gauge support test for the normalized Wilson law with its actual
one-plaquette remainders. The Gaussian comparison is used only on the
complement of activation, and only at the original single-link readout.
Both signs of the readout are used. -/
theorem gauge_stiffness {n : ℕ → ℕ} {r β z g : ℕ → ℝ} {m q κ γ C : ℝ}
    (l : ∀ j, Link 4 (n j)) (a : ℕ → Frame) (f : ∀ j, Site 4 (n j) → ℝ)
    (A : ∀ j, Finset (Face (n j))) (P : ∀ j, Face (n j) → C(ℝ,ℝ))
    (hm : 0 < m) (hr : Tendsto r atTop atTop) (hg : Tendsto g atTop (𝓝 0))
    (hβ : Tendsto β atTop atTop) (hb : ∀ j, β j * g j^2 = 1)
    (hw : ∀ᶠ j in atTop,
      (doubleIndex (doubleIndex (n j)):ℝ)+3 ≤ (r j)^4 ∧ (r j)^18 ≤ β j)
    (hz : ∀ᶠ j in atTop, z j ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ j, RegularScores (β j) (P j) (A j) ∧ ((A j).card:ℝ) ≤ m ∧ 0 < β j)
    (hc : ∀ j, rotationBound (redistribute (l j) (f j)) ≤ C)
    (hprice : ∀ σ : ℝ, |σ| = 1 → VanishingContrast (fun j => σ*g j)
      (fun j => probe (l j) (a j) (σ*g j) (β j) (z j) (scores (β j) (P j) (A j))))
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hk : γ < κ)
    (h₀ : Tendsto (fun j => (tilted (β j) (z j) 1 (scores (β j) (P j) (A j))).real
      (activated (A j))) atTop (𝓝 q))
    (hcomp : ∀ t ∈ Set.Icc (-1:ℝ) 1, Tendsto (fun j =>
      ratio (β j) (z j) (scores (β j) (P j) (A j)) (activated (A j))ᶜ
        (axis (l j) (a j) (g j) t)) atTop (𝓝 (Real.exp (-t^2*κ)))) :
    Tendsto (fun j => (cond (tilted (β j) (z j) 1 (scores (β j) (P j) (A j)))
      (activated (A j))).real {U | stiffness (redistribute (l j) (f j)) U ≤ γ})
      atTop (𝓝 0) := by
  refine conditional_stiffness n β g z (fun j => scores (β j) (P j) (A j))
    (fun j => activated (A j)) a (fun j => redistribute (l j) (f j)) hq hk hg hb hc
    (fun j => activated_measurable (A j)) h₀ ?_ ?_
  · exact gauge_activation l a f A P hm hr hg hβ hb hw hz hp hprice hq h₀
  · intro t ht
    exact (hcomp t ht).congr' (Eventually.of_forall fun j =>
      (gauge_readout (β j) (z j) (A j) (P j) (l j) (f j) (a j) (g j) t).2.symm)

end Readout

end Mettapedia.QuantumTheory.YangMills.WilsonExterior
