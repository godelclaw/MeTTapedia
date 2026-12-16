import Mettapedia.QuantumTheory.YangMills.WilsonStationaryExtraction
import Mathlib.Analysis.Complex.Liouville

/-!
# Propagation of finite-volume errors in the centered Wilson response

The input to the analytic estimate is a disk error for a fifth-order
insertion. Its contribution from uniform fluctuations is of tenth
order in the inverse angular radius. The label sum is taken before the
scale recursion. A tolerance in the recursion need only hold while
all earlier weighted errors lie inside the bootstrap interval.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset Filter Real
open scoped Classical Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonGrowingDepth

open WilsonStationaryExtraction StrongCouplingCrossing
namespace Pin

open MeasureTheory ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace E] [CompleteSpace F] (B : E →L[ℝ] F)

/-- Solve only in the pin space. The eliminated link has covariance I/4. -/
theorem normal_equation [FiniteDimensional ℝ F] (u : F) :
    ∃ r : F, r + B ((4:ℝ) • adjoint B r) = u := by
  let T : F →ₗ[ℝ] F :=
    LinearMap.id + (4:ℝ) • B.toLinearMap.comp (adjoint B).toLinearMap
  have ht (r : F) : T r = r + B ((4:ℝ) • adjoint B r) := by
    rw [map_smul]; rfl
  have hk : T.ker = ⊥ := by
    rw [eq_bot_iff]
    intro r hr
    change T r = 0 at hr
    have h := congrArg (fun w => inner ℝ r w) hr
    simp only [ht,inner_add_right,map_smul,real_inner_smul_right,
      ← B.adjoint_inner_left,real_inner_self_eq_norm_sq,inner_zero_right] at h
    change r = 0
    exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖adjoint B r‖])
  obtain ⟨r,hr⟩ := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk) u
  exact ⟨r,(ht r).symm.trans hr⟩

omit [CompleteSpace E] [CompleteSpace F] in
def action (u : F) (z : E) : ℝ := ‖z‖^2 / 2 + 2 * ‖u - B z‖^2

theorem translate_action {u r : F} (h : r + B ((4:ℝ) • adjoint B r) = u) (z : E) :
    action B u ((4:ℝ) • adjoint B r + z) =
    action B u ((4:ℝ) • adjoint B r) + action B 0 z := by
  subst u
  unfold action
  rw [map_add,sub_add_eq_sub_sub,add_sub_cancel_right,zero_sub,norm_neg,
    norm_add_sq_real,norm_sub_sq_real,real_inner_smul_left,B.adjoint_inner_left]
  ring

/-- The same zero-pin integral works for every insertion after one
translation. Only the stationary value depends exponentially on the pin. -/
theorem translate_integral [MeasurableSpace E] [MeasurableAdd E]
    (μ : Measure E) [μ.IsAddLeftInvariant]
    {u r : F} (h : r + B ((4:ℝ) • adjoint B r) = u) (f : E → ℝ) :
    let a := (4:ℝ) • adjoint B r
    (∫ z, Real.exp (-action B u z) * f z ∂μ) =
      Real.exp (-action B u a) * ∫ z, Real.exp (-action B 0 z) * f (a + z) ∂μ := by
  intro a
  rw [← integral_add_left_eq_self (μ := μ) (fun z => Real.exp (-action B u z) * f z) a,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [show action B u (a + z) = _ from translate_action B h z,neg_add,exp_add,mul_assoc]

/-- A second-moment bound suffices for the pin denominator. There is
no power of a small-ball probability indexed by the number of links. -/
theorem pin_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {a : Ω → ℝ} (ha : Integrable a μ) (hn : ∀ ω, 0 ≤ a ω)
    {C : ℝ} (hc : ∫ ω, a ω ∂μ ≤ C) :
    Real.exp (-2*C) ≤ ∫ ω, Real.exp (-2*a ω) ∂μ := by
  have hi : Integrable (fun ω => Real.exp (-2*a ω)) μ := by
    refine (integrable_const (1:ℝ)).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (ha.aestronglyMeasurable.const_mul (-2))) ?_
    filter_upwards [] with ω
    rw [norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (by linarith [hn ω])
  have hl := (((ha.const_mul (-2)).add (integrable_const (2*C+1))).const_mul (Real.exp (-2*C)))
  have hb : (∫ ω, Real.exp (-2*C) * (-2*a ω + (2*C+1)) ∂μ) ≤
      ∫ ω, Real.exp (-2*a ω) ∂μ := by
    apply integral_mono hl hi
    intro ω
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-2*a ω + 2*C))
      (exp_pos (-2*C)).le
    rw [← exp_add,show -2*C + (-2*a ω + 2*C) = -2*a ω by ring,add_assoc] at h
    exact h
  rw [integral_const_mul,integral_add (ha.const_mul (-2)) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul] at hb
  exact (le_mul_of_one_le_right (exp_pos _).le (by linarith only [hc])).trans hb

end Pin



section Insertion

/-- Two cases suffice for the mixed monomials of a tenth power. -/
theorem tenth_error {a b d : ℝ} (hb : |b| ≤ 1) (hd : |a - b| ≤ d) :
    |a^10 - b^10| ≤ 5120 * (b^2 * d + d^10) := by
  have hd' := (abs_nonneg _).trans hd
  have ha : |a| ≤ 2 * max |b| d := by
    linarith only [abs_sub_abs_le_abs_sub a b,hd,le_max_left |b| d,le_max_right |b| d]
  have hm : |b| ≤ 2 * max |b| d := by
    linarith [le_max_left |b| d,abs_nonneg b]
  have h : |a^10-b^10| ≤ d * 10 * (2 * max |b| d)^9 := by
    refine (abs_pow_sub_pow_le a b 10).trans ?_
    norm_num
    exact mul_le_mul (mul_le_mul_of_nonneg_right hd (by norm_num))
      (pow_le_pow_left₀ (by positivity) (max_le ha hm) _) (by positivity) (by positivity)
  have hk : (max |b| d)^9 * d ≤ b^2 * d + d^10 := by
    rcases le_total |b| d with he|he
    · rw [max_eq_right he,← pow_succ]
      exact le_add_of_nonneg_left (by positivity)
    rw [max_eq_left he]
    have h₁ := pow_le_pow_of_le_one (abs_nonneg b) hb (by decide : 2 ≤ 9)
    rw [sq_abs] at h₁
    exact (mul_le_mul_of_nonneg_right h₁ hd').trans (le_add_of_nonneg_right (by positivity))
  norm_num [mul_pow] at h
  linarith only [h,hk]

/-- A radius in the energy variable. The factor R^5 in each disk
estimate cancels before the label count is charged. -/
theorem fifth_insertion {ι : Type*} (P : Finset ι) (w b : ι → ℝ)
    (F : ι → ℂ → ℂ) {R C d : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hw : ∀ i ∈ P, 0 ≤ w i) (hs : ∑ i ∈ P, w i * b i ^ 2 ≤ 4)
    (hf : ∀ i ∈ P, DiffContOnCl ℂ (F i) (Metric.ball 0 R))
    (h : ∀ i ∈ P, ∀ z ∈ Metric.sphere (0:ℂ) R,
      ‖F i z‖ ≤ C * (b i ^ 2 * d + d^10) * R^5) :
    ∑ i ∈ P, w i * (‖iteratedDeriv 5 (F i) 0‖ / 120) ≤
      C * (4 * d + (∑ i ∈ P, w i) * d^10) := by
  calc
    _ ≤ ∑ i ∈ P, w i * (C * (b i ^ 2 * d + d^10)) := by
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
        5 hR (hf i hi) (h i hi)
      rw [← mul_assoc, mul_div_cancel_right₀ _ (by positivity)] at hh
      norm_num [Nat.factorial] at hh
      linarith
    _ = C * ((∑ i ∈ P, w i * b i^2) * d + (∑ i ∈ P, w i) * d^10) := by
      rw [sum_mul,sum_mul,← sum_add_distrib,mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_right hs hd) _) hC

end Insertion

/-- The factor 48 already includes the shrinking per-level allowance. -/
def row (k : ℕ) : ℝ := (24/65536) * (1/65536)^k

theorem scaled_row (n : ℕ) :
    ∑ i ∈ range n, 48^(n-i) * row (n-1-i) ≤ 72/4093 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    have he : (∑ i ∈ range n, 48^(n+1-i)*row (n+1-1-i)) =
        (48/65536) * ∑ i ∈ range n, 48^(n-i)*row (n-1-i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      replace hi := mem_range.mp hi
      rw [show n+1-i=n-i+1 by omega,show n+1-1-i=n-1-i+1 by omega]
      unfold row
      rw [pow_succ,pow_succ]
      ring
    rw [he,show n+1-n=1 by omega,show n+1-1-n=0 by omega]
    norm_num [row] at ih ⊢
    linarith only [ih]

/-- At time n the physical level is n+2. The support may depend on
time. The extra label in the weighted sum can also be the value
itself, with weight one. -/
structure HistoryRows (ι : ℕ → Type*) (Λ : Type*) where
  sites : ∀ i, Finset (ι i)
  labels : Finset Λ
  weight : ∀ j, ι j → Λ → ℝ
  distance : ∀ j, ι j → ∀ i, ι i → ℝ
  kernel : ∀ j, ι j → ∀ i, ι i → ℝ
  positive : ∀ j p a, 0 ≤ weight j p a
  dist_nonneg : ∀ j p i q, 0 ≤ distance j p i q
  nonneg : ∀ j p i q, 0 ≤ kernel j p i q
  triangle : ∀ j p i, i < j → ∀ q a, weight j p a ≤ distance j p i q * weight i q a
  direct : ∀ j, ∀ p ∈ sites j, ∀ i, i < j →
    ∑ q ∈ sites i, distance j p i q * kernel j p i q ≤ row (j-1-i)

namespace HistoryRows

variable {ι : ℕ → Type*} {Λ : Type*} (H : HistoryRows ι Λ)
  (E : ∀ i, ι i → Λ → ℝ)

def error (j : ℕ) (p : ι j) : ℝ :=
  48^j * ∑ a ∈ H.labels, H.weight j p a * E j p a

def transfer (j : ℕ) (p : ι j) : ℝ :=
  ∑ i ∈ range j, ∑ q ∈ H.sites i, H.kernel j p i q *
    ∑ a ∈ H.labels, H.weight j p a * E i q a

theorem transfer_le {j : ℕ} {p : ι j} (hp : p ∈ H.sites j)
    (he : ∀ i q a, 0 ≤ E i q a)
    {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ i, i < j → ∀ q ∈ H.sites i, H.error E i q ≤ M) :
    48^j * H.transfer E j p ≤ 72/4093*M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (scaled_row j) hm)
  rw [transfer,mul_sum,sum_mul]
  apply sum_le_sum
  intro i hi
  replace hi := mem_range.mp hi
  have hn := H.direct j p hp i hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (48:ℝ)^(j-i))) hm)
  rw [mul_sum,mul_sum,sum_mul]
  apply sum_le_sum
  intro q hq
  have ht : (∑ a ∈ H.labels, H.weight j p a * E i q a) ≤
      H.distance j p i q * ∑ a ∈ H.labels, H.weight i q a * E i q a := by
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (H.triangle j p i hi q a) (he i q a)
  have hk := H.nonneg j p i q
  have hd := H.dist_nonneg j p i q
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hk)
    (by positivity : 0 ≤ (48:ℝ)^j)).trans ?_
  have hji : (48:ℝ)^j = 48^(j-i)*48^i := by rw [← pow_add,Nat.sub_add_cancel hi.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i hi q hq) (by positivity :
    0 ≤ (48:ℝ)^(j-i) * (H.distance j p i q * H.kernel j p i q)))
  rw [error,hji]
  exact le_of_eq (by ring)

/-- All direct and indirect changes are allowed. The local comparison
is required only while the previously computed errors are at most one. -/
theorem uniform {J : ℕ} (he : ∀ i q a, 0 ≤ E i q a)
    {δ : ℝ} (hd : δ ∈ Set.Icc (0:ℝ) (4021/4093))
    (step : ∀ j ≤ J, (∀ i, i < j → ∀ q ∈ H.sites i, H.error E i q ≤ 1) →
      ∀ p ∈ H.sites j, H.error E j p ≤ δ + 48^j * H.transfer E j p) :
    ∀ j ≤ J, ∀ p ∈ H.sites j, H.error E j p ≤ 4093/4021 * δ := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hJ p hp
    have hu := hd.1
    have h₀ (i : ℕ) (hi : i < j) := ih i hi (hi.le.trans hJ)
    have h₁ := step j hJ (fun i hi q hq =>
      (h₀ i hi q hq).trans (by linarith only [hd.2])) p hp
    have h₂ := H.transfer_le E hp he (M := 4093/4021*δ) (by positivity) h₀
    linarith only [h₁,h₂]

end HistoryRows

/-- All dyadic depths with 2^j at most L^(1/16). This bound does
not require the given side to be a power of two. -/
theorem depth_cost {L : ℝ} {j : ℕ} (hj : ((2:ℝ)^j)^16 ≤ L) :
    (48:ℝ)^j ≤ L^(7/20:ℝ) := by
  have hp := Real.rpow_le_rpow (by positivity : 0 ≤ ((2:ℝ)^j)^16)
    hj (by norm_num : (0:ℝ) ≤ 7/20)
  refine le_trans ?_ hp
  apply le_of_not_gt
  intro h
  have hh := pow_lt_pow_left₀ h (by positivity) (by decide : (5:ℕ) ≠ 0)
  rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_natCast_mul (by positivity),
    show (↑(16:ℕ):ℝ) * (7/20 * ↑(5:ℕ)) = ↑(28:ℕ) by norm_num,
    Real.rpow_natCast,← pow_mul,Nat.mul_comm j,pow_mul,← pow_mul 48,Nat.mul_comm j,pow_mul] at hh
  exact hh.not_ge (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

theorem weighted_loss {L : ℝ} (hL : 1 ≤ L) {j : ℕ} (hj : ((2:ℝ)^j)^16 ≤ L)
    {c : ℝ} (hc : 0 ≤ c) :
    48^j * (c / L^(3/8:ℝ)) ≤ c / L^(1/40:ℝ) := by
  have h : 0 < L := by linarith
  refine (mul_le_mul_of_nonneg_right (depth_cost hj) (by positivity :
    0 ≤ c / L^(3/8:ℝ))).trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ c,mul_assoc,
    ← Real.rpow_add h]
  norm_num

theorem vanishing_loss (c k : ℝ) :
    Tendsto (fun L : ℝ => c * log L ^ k / L^(1/40:ℝ)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop k
    (by norm_num : (0:ℝ) < 1/40)).tendsto_div_nhds_zero
  simpa only [mul_zero,mul_div_assoc] using h.const_mul c

/-- The constant in front of the per-step error can contain logarithmic
factors. The bound only uses the current scale and the earlier labels. -/
theorem HistoryRows.growing {ι : ℕ → Type*} {Λ : Type*} (H : HistoryRows ι Λ)
    (E : ∀ i, ι i → Λ → ℝ) (he : ∀ i q a, 0 ≤ E i q a)
    {J : ℕ} {L c : ℝ} (hL : 1 ≤ L) (hJ : ((2:ℝ)^(J+2))^16 ≤ L)
    (hc : 0 ≤ c) (hδ : c / L^(1/40:ℝ) ≤ 4021/4093)
    (step : ∀ j ≤ J, (∀ i, i < j → ∀ q ∈ H.sites i, H.error E i q ≤ 1) →
      ∀ p ∈ H.sites j, ∑ a ∈ H.labels, H.weight j p a * E j p a ≤
        c / L^(3/8:ℝ) + H.transfer E j p) :
    ∀ j ≤ J, ∀ p ∈ H.sites j, H.error E j p ≤ 4093/4021 * (c / L^(1/40:ℝ)) := by
  apply H.uniform E he ⟨by have : 0 < L := by linarith
                           positivity,hδ⟩
  intro j hj ih p hp
  have hb : ((2:ℝ)^j)^16 ≤ L := le_trans
    (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega : j ≤ J+2)) 16) hJ
  unfold error
  refine (mul_le_mul_of_nonneg_left (step j hj ih p hp) (by positivity : 0 ≤ (48:ℝ)^j)).trans ?_
  rw [mul_add]
  exact add_le_add_left (weighted_loss hL hb hc) _

/-- The counting price of the uniform fluctuation is L^(33/8).
The radius is chosen in the thermal angle. -/
theorem insertion_rate {L : ℝ} (h : 0 < L) :
    L^(33/8:ℝ) * ((L^(29/64:ℝ))⁻¹)^10 = 1 / L^(13/32:ℝ) := by
  rw [inv_pow,← Real.rpow_mul_natCast h.le,← Real.rpow_neg h.le,← Real.rpow_add h]
  norm_num
  rw [Real.rpow_neg h.le]

/-- Comparison of the tilt with the frequency shift from the periods. -/
theorem translation_rate {L N : ℝ} (h : 0 < L) (hn : N ≤ L^(1/16:ℝ)) :
    N * (L^(29/64:ℝ))^2 / L ≤ 1 / L^(1/32:ℝ) := by
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn (sq_nonneg _)) h.le).trans ?_
  rw [← Real.rpow_mul_natCast h.le,← Real.rpow_add h,div_le_div_iff₀ h (by positivity),
    ← Real.rpow_add h]
  norm_num

/-- A local fourth-power bound pays for the second powers on a
stencil of side at most N/h. This saves a factor N/h on translations. -/
theorem stencil_loss {ι : Type*} (s : Finset ι) (a : ι → ℝ) {h N D : ℝ}
    (hc : (s.card : ℝ) * h^4 ≤ N^4) (ha : ∑ i ∈ s, a i^4 ≤ D^4) :
    h^2 * ∑ i ∈ s, a i^2 ≤ N^2 * D^2 := by
  have hs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => a i^2)
  simp only [← pow_mul] at hs
  have hb := mul_le_mul hc ha (by positivity) (by positivity)
  have hk : (h^2 * ∑ i ∈ s, a i^2)^2 ≤ (N^2 * D^2)^2 := by
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul]
    exact (mul_le_mul_of_nonneg_left hs (by rw [pow_mul]; exact sq_nonneg _ : 0 ≤ h^(2*2))).trans
      (by rw [← mul_assoc, mul_comm (h^(2*2))]; exact hb)
  exact le_of_not_gt fun h' => hk.not_gt (pow_lt_pow_left₀ h' (by positivity) (by decide))

/-- The linear cap is inactive on the whole half-line, including x>H.
The H cutoff itself stays in the insertion. -/
theorem clip_uncapped {i : ℕ} {β a : ℝ} (h : |a| * cutoff β ^ 4 ≤ allowance i)
    {x : ℝ} (hx : 0 ≤ x) :
    clip i β a x = a * min x (cutoff β) ^ 5 := by
  have hc : 0 ≤ cutoff β := by unfold cutoff; positivity
  have hm := le_min hx hc
  have hb : |a * min x (cutoff β)^5| ≤ allowance i * |x| := by
    rw [abs_mul,abs_pow,abs_of_nonneg hm,pow_succ,← mul_assoc,abs_of_nonneg hx]
    refine mul_le_mul ?_ (min_le_left _ _) hm (allowance_pos _).le
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hm (min_le_right _ _) _) (abs_nonneg _)).trans h
  rw [clip,ContinuousMap.coe_mk,min_eq_right (abs_le.mp hb).2,max_eq_right (abs_le.mp hb).1]

/-- Pass the scaled coefficient estimate to a measured pair of compact
laws. The input bound on the leading term allows either sign. -/
theorem measured_clip {n j : ℕ} (W : Pair n) (p : Plaquette 4 n)
    {β g d : ℝ} (hg : 0 < g) (ht : 2 * 48^2 * g^8 * cutoff β ^ 4 ≤ 1/10^6)
    (hd : 48^j * |d| ≤ 1)
    (he : 48^j * |W.difference β p / g^8 - d| ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) :
    clip (j+2) β (W.difference β p) x =
      W.difference β p * min x (cutoff β)^5 := by
  apply clip_uncapped _ hx
  have hh := abs_sub_abs_le_abs_sub (W.difference β p / g^8) d
  have hb : 48^j * |W.difference β p / g^8| ≤ 2 := by
    linarith only [hd,he,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (48:ℝ)^j)]
  rw [abs_div,abs_of_pos (by positivity : 0 < g^8),← mul_div_assoc,
    div_le_iff₀ (by positivity)] at hb
  rw [allowance,le_div_iff₀ (by positivity),pow_add]
  linarith only [ht,mul_le_mul_of_nonneg_right hb
    (by positivity : 0 ≤ (48:ℝ)^2 * cutoff β ^ 4)]

end Mettapedia.QuantumTheory.YangMills.WilsonGrowingDepth
