import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Rigidity of geometric interpolation of moments

For a family of bounded random variables with a gap below an atom at
one, sufficiently many steps of geometric interpolation of every
moment force all moments to agree. The proof uses real finite
differences of the measures and the identity x + (1 - x) = 1.

The symmetric test bounds the mass of high quadratic coefficients
from finitely many noisy measurements of an exponential transform.
It permits arbitrary linear coefficients, even on varying spaces.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Finset Filter
open scoped Topology

namespace Mettapedia.ProbabilityTheory.GeometricMomentRigidity

/-- A signed moment array supported near one cannot have its moments
on the horizontal axis decay at this rate unless the array vanishes. -/
theorem rectangle_zero (F : ℕ → ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (step : ∀ a b, F a b = F (a+1) b + F a (b+1))
    (edge : ∀ a, |F a 0| ≤ C * (1/16:ℝ)^a)
    (bound : ∀ a b, |F a b| ≤ C * (1/16:ℝ)^b) :
    ∀ a b, F a b = 0 := by
  have far (b a : ℕ) : |F a b| ≤ C * (1/16:ℝ)^a * 2^b := by
    induction b generalizing a with
    | zero => simpa using edge a
    | succ b ih =>
      have he : F a (b+1) = F a b - F (a+1) b := by linarith only [step a b]
      rw [he]
      refine (abs_sub _ _).trans ((add_le_add (ih a) (ih (a+1))).trans ?_)
      rw [pow_succ,pow_succ]
      linarith only [show 0 ≤ C*(1/16:ℝ)^a*2^b by positivity]
  have sq (a b : ℕ) : F a b ^ 2 ≤ C^2 * (1/8:ℝ)^(a+b) := by
    have h := mul_le_mul (far b a) (bound a b) (abs_nonneg _) (by positivity)
    rw [← sq, sq_abs] at h
    refine h.trans ?_
    rw [pow_add]
    calc
      _ = C^2 * ((1/16:ℝ)^a * (2*(1/16:ℝ))^b) := by rw [mul_pow]; ring
      _ ≤ C^2 * ((1/8:ℝ)^a * (1/8:ℝ)^b) := by
        norm_num
        gcongr
        norm_num
  have shrink (n a b : ℕ) :
      F a b ^ 2 ≤ C^2 * (1/8:ℝ)^(a+b) * (1/2:ℝ)^n := by
    induction n generalizing a b with
    | zero => simpa using sq a b
    | succ n ih =>
      have h := ih (a+1) b
      have k := ih a (b+1)
      rw [show a+1+b = a+b+1 by omega, pow_succ (1/8:ℝ) (a+b)] at h
      rw [← Nat.add_assoc, pow_succ (1/8:ℝ) (a+b)] at k
      rw [step a b, pow_succ (1/2:ℝ) n]
      linarith only [h,k,sq_nonneg (F (a+1) b-F a (b+1))]
  intro a b
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul
      (C^2 * (1/8:ℝ)^(a+b))
  rw [mul_zero] at hl
  have he := ge_of_tendsto hl (Eventually.of_forall (fun n => shrink n a b))
  exact sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))

/-- If the moment sequence on the horizontal edge is a geometric
progression in the law index, a binomial difference of the laws has
horizontal decay of order `u^N`. The two separated supports give a
second decay estimate in the vertical direction. -/
theorem geometric_grid (M : ℕ → ℕ → ℕ → ℝ) (R : ℕ → ℝ)
    {p q u : ℝ} {N : ℕ} (hN : 0 < N) (hp : 0 < p) (hq : 0 ≤ q)
    (hu : 0 ≤ u) (hpow : u^N ≤ 1/16)
    (step : ∀ k ≤ N, ∀ a b, M k a b = M k (a+1) b + M k a (b+1))
    (bound : ∀ k ≤ N, ∀ a b, |M k a b| ≤ (1/16:ℝ)^b)
    (norm : ∀ k ≤ N, M k 0 0 = 1)
    (edge₀ : ∀ a, p ≤ M 0 a 0 ∧ M 0 a 0 ≤ p + u^a)
    (edge₁ : ∀ a, q ≤ M 1 a 0 ∧ M 1 a 0 ≤ q + u^a)
    (geom : ∀ k ≤ N, ∀ a, M k a 0 = M 0 a 0 * R a ^ k) :
    ∀ a, R a = 1 := by
  let c (k : ℕ) := p^k * (-q)^(N-k) * N.choose k
  let F (a b : ℕ) := ∑ k ∈ range (N+1), c k * M k a b
  let C := (1 + 1/p)^N + ∑ k ∈ range (N+1), |c k|
  have one_le : 1 ≤ N := hN
  have pos (a : ℕ) : 0 < M 0 a 0 := hp.trans_le (edge₀ a).1
  have unit (k : ℕ) (hk : k ≤ N) (a : ℕ) : |M k a 0| ≤ 1 := by
    simpa using bound k hk a 0
  have diff (a : ℕ) : |p * R a - q| ≤ (1 + 1/p) * u^a := by
    have hg : M 1 a 0 = M 0 a 0 * R a := by simpa using geom 1 one_le a
    have hn : 0 ≤ R a := nonneg_of_mul_nonneg_right
      (hg ▸ hq.trans (edge₁ a).1 : 0 ≤ M 0 a 0 * R a) (pos a)
    have hm : R a ≤ 1/p := by
      rw [le_div_iff₀ hp, mul_comm]
      calc
        _ ≤ M 0 a 0 * R a := mul_le_mul_of_nonneg_right (edge₀ a).1 hn
        _ ≤ 1 := hg ▸ (le_abs_self _).trans (unit 1 one_le a)
    rw [abs_le]
    constructor
    · linarith only [hg, (edge₁ a).1, mul_le_mul_of_nonneg_right (edge₀ a).2 hn,
        mul_le_mul_of_nonneg_right hm (pow_nonneg hu a), pow_nonneg hu a]
    · linarith only [hg, (edge₁ a).2, mul_le_mul_of_nonneg_right (edge₀ a).1 hn,
        show 0 ≤ 1/p * u^a by positivity]
  have axis (a : ℕ) : F a 0 = M 0 a 0 * (p * R a - q)^N := by
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [geom k (Nat.le_of_lt_succ (mem_range.mp hk)) a, mul_pow]
    unfold c
    ring
  have hsum : 0 ≤ ∑ k ∈ range (N+1), |c k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc : 0 ≤ C := add_nonneg (by positivity) hsum
  have zero : ∀ a b, F a b = 0 := by
    apply rectangle_zero F hc
    · intro a b
      unfold F
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [step k (Nat.le_of_lt_succ (mem_range.mp hk)) a b, mul_add]
    · intro a
      rw [axis, abs_mul, abs_pow]
      calc
        _ ≤ 1 * ((1 + 1/p) * u^a)^N := by gcongr; exact unit 0 (Nat.zero_le _) a; exact diff a
        _ = (1 + 1/p)^N * (u^N)^a := by rw [one_mul, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
        _ ≤ C * (1/16:ℝ)^a := by
          have h : (1 + 1/p)^N ≤ C := le_add_of_nonneg_right hsum
          gcongr
    · intro a b
      refine (abs_sum_le_sum_abs _ _).trans ?_
      unfold C
      rw [add_mul, Finset.sum_mul]
      refine le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum fun k hk => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (bound k (Nat.le_of_lt_succ (mem_range.mp hk)) a b) (abs_nonneg _)
  have he (a : ℕ) : p * R a = q := by
    have h := zero a 0
    rw [axis, mul_eq_zero, pow_eq_zero_iff hN.ne'] at h
    exact sub_eq_zero.mp (h.resolve_left (pos a).ne')
  have hr := geom 1 one_le 0
  rw [norm 1 one_le, norm 0 (Nat.zero_le _), pow_one, one_mul] at hr
  intro a
  exact mul_left_cancel₀ hp.ne' <| by rw [he a, ← he 0, ← hr]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Geometric interpolation of power moments across a finite set of
probability laws forces equality of the moments and the mass at one.
Only the initial law is required to charge the isolated point. -/
theorem geometric_moments (μ : ℕ → Measure Ω) [∀ k, IsProbabilityMeasure (μ k)]
    (X : Ω → ℝ) (hX : Measurable X) (R : ℕ → ℝ)
    {u : ℝ} {N : ℕ} (hN : 0 < N) (hu : 0 ≤ u) (hu₁ : u < 1)
    (hpow : u^N ≤ 1/16)
    (support : ∀ k ≤ N, ∀ᵐ x ∂μ k, 15/16 ≤ X x ∧ (X x = 1 ∨ X x ≤ u))
    (atom : 0 < (μ 0).real {x | X x = 1})
    (geom : ∀ k ≤ N, ∀ a : ℕ,
      (∫ x, X x ^ a ∂μ k) = (∫ x, X x ^ a ∂μ 0) * R a ^ k) :
    (∀ a, R a = 1) ∧ ∀ k ≤ N, (μ k).real {x | X x = 1} = (μ 0).real {x | X x = 1} := by
  let f (a b : ℕ) (x : Ω) := X x ^ a * (1-X x)^b
  let M (k a b : ℕ) := ∫ x, f a b x ∂μ k
  let p (k : ℕ) := (μ k).real {x | X x = 1}
  have hb (k : ℕ) (hk : k ≤ N) (a b : ℕ) :
      ∀ᵐ x ∂μ k, ‖f a b x‖ ≤ (1/16:ℝ)^b := by
    filter_upwards [support k hk] with x hx
    have low : 0 ≤ X x := by linarith only [hx.1]
    have high : X x ≤ 1 := hx.2.elim (fun h => h.le) fun h => h.trans hu₁.le
    have sub : 0 ≤ 1-X x := sub_nonneg.mpr high
    unfold f
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ 1 * (1/16:ℝ)^b := mul_le_mul (pow_le_one₀ low high)
        (pow_le_pow_left₀ sub (by linarith only [hx.1]) b) (by positivity) zero_le_one
      _ = _ := one_mul _
  have hi (k : ℕ) (hk : k ≤ N) (a b : ℕ) : Integrable (f a b) (μ k) := by
    refine (integrable_const _).mono' ?_ (hb k hk a b)
    exact ((hX.pow_const a).mul ((measurable_const.sub hX).pow_const b)).aestronglyMeasurable
  have step (k : ℕ) (hk : k ≤ N) (a b : ℕ) :
      M k a b = M k (a+1) b + M k a (b+1) := by
    unfold M
    rw [← integral_add (hi k hk _ _) (hi k hk _ _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [f, pow_succ]
    ring
  have bound (k : ℕ) (hk : k ≤ N) (a b : ℕ) : |M k a b| ≤ (1/16:ℝ)^b := by
    simpa [M, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (hb k hk a b)
  have moments (k a : ℕ) : M k a 0 = ∫ x, X x ^ a ∂μ k := by simp [M, f]
  have norm (k : ℕ) (_ : k ≤ N) : M k 0 0 = 1 := by simp [moments]
  have edge (k : ℕ) (hk : k ≤ N) (a : ℕ) :
      p k ≤ M k a 0 ∧ M k a 0 ≤ p k + u^a := by
    let B := {x | X x = 1}
    have hB : MeasurableSet B := hX (measurableSet_singleton (1:ℝ))
    have hind : Integrable (B.indicator (1 : Ω → ℝ)) (μ k) :=
      (integrable_const (1:ℝ)).indicator hB
    have hmass : (∫ x, B.indicator (1 : Ω → ℝ) x ∂μ k) = p k := integral_indicator_one hB
    rw [← hmass]
    constructor
    · refine integral_mono_ae hind (hi k hk _ _) ?_
      filter_upwards [support k hk] with x hx
      by_cases h : x ∈ B
      · simp [Set.indicator_of_mem h, f, show X x = 1 from h]
      · have : 0 ≤ X x := by linarith only [hx.1]
        simpa [Set.indicator_of_notMem h, f] using pow_nonneg this a
    · have hconst : (∫ _ : Ω, u^a ∂μ k) = u^a := by simp
      nth_rw 1 [← hconst]
      rw [← integral_add hind (integrable_const _)]
      refine integral_mono_ae (hi k hk _ _) (hind.add (integrable_const _)) ?_
      filter_upwards [support k hk] with x hx
      by_cases h : x ∈ B
      · simpa [Set.indicator_of_mem h, f, show X x = 1 from h] using pow_nonneg hu a
      · simpa [Set.indicator_of_notMem h, f] using
          pow_le_pow_left₀ (by linarith only [hx.1] : 0 ≤ X x) (hx.2.resolve_left h) a
  have progression (k : ℕ) (hk : k ≤ N) (a : ℕ) : M k a 0 = M 0 a 0 * R a ^ k := by
    rw [moments, moments, geom k hk]
  have hr := geometric_grid M R hN atom measureReal_nonneg hu hpow step bound norm
    (edge 0 (Nat.zero_le _)) (edge 1 hN) progression
  refine ⟨hr, ?_⟩
  have lim (k : ℕ) (hk : k ≤ N) : Tendsto (fun a => M k a 0) atTop (𝓝 (p k)) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hu hu₁).const_add (p k)
    rw [add_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun a => (edge k hk a).1) (fun a => (edge k hk a).2)
  intro k hk
  exact tendsto_nhds_unique (lim k hk) ((lim 0 (Nat.zero_le _)).congr'
    (Eventually.of_forall fun a => by simp [progression k hk a, hr a]))

/-- Power moments of a bounded coordinate determine the law if the
coordinate admits a continuous inverse on the support. -/
theorem law_of_moments (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} (X Y : ℝ → ℝ) (hX : Measurable X) (hY : ContinuousOn Y (Set.Icc a b))
    (inverse : ∀ x, Y (X x) = x)
    (hμ : ∀ᵐ x ∂μ, X x ∈ Set.Icc a b)
    (hν : ∀ᵐ x ∂ν, X x ∈ Set.Icc a b)
    (moments : ∀ a : ℕ, (∫ x, X x ^ a ∂μ) = ∫ x, X x ^ a ∂ν) : μ = ν := by
  have intPow (η : Measure ℝ) [IsProbabilityMeasure η]
      (hη : ∀ᵐ x ∂η, X x ∈ Set.Icc a b) (n : ℕ) :
      Integrable (fun x => X x ^ n) η := by
    refine (integrable_const ((max |a| |b|)^n)).mono' (hX.pow_const n).aestronglyMeasurable ?_
    filter_upwards [hη] with x hx
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨?_,?_⟩) n
    · exact (neg_le.mpr ((neg_le_abs _).trans (le_max_left _ _))).trans hx.1
    · exact hx.2.trans ((le_abs_self _).trans (le_max_right _ _))
  have poly (p : Polynomial ℝ) :
      Integrable (fun x => p.eval (X x)) μ ∧ Integrable (fun x => p.eval (X x)) ν ∧
        (∫ x, p.eval (X x) ∂μ) = ∫ x, p.eval (X x) ∂ν := by
    induction p using Polynomial.induction_on' with
    | monomial n c =>
      simp_rw [Polynomial.eval_monomial]
      refine ⟨(intPow μ hμ n).const_mul c, (intPow ν hν n).const_mul c, ?_⟩
      rw [integral_const_mul, integral_const_mul, moments]
    | add p q hp hq =>
      simp_rw [Polynomial.eval_add]
      refine ⟨hp.1.add hq.1, hp.2.1.add hq.2.1, ?_⟩
      rw [integral_add hp.1 hq.1, integral_add hp.2.1 hq.2.1, hp.2.2, hq.2.2]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add ?_) (abs_nonneg _)
  intro ε hε
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn _ _ (fun x => f (Y x))
    (f.continuous.comp_continuousOn hY) (ε/2) (by positivity)
  have near (η : Measure ℝ) [IsProbabilityMeasure η]
      (hη : ∀ᵐ x ∂η, X x ∈ Set.Icc a b)
      (hi : Integrable (fun x => p.eval (X x)) η) :
      |(∫ x, p.eval (X x) ∂η) - ∫ x, f x ∂η| ≤ ε/2 := by
    rw [← integral_sub hi (f.integrable η), ← Real.norm_eq_abs]
    have hb : ∀ᵐ x ∂η, ‖p.eval (X x) - f x‖ ≤ ε/2 := by
      filter_upwards [hη] with x hx
      simpa only [Real.norm_eq_abs, inverse] using (hp _ hx).le
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hb
  have l := near μ hμ (poly p).1
  have r := near ν hν (poly p).2.1
  rw [(poly p).2.2] at l
  rw [abs_le] at l r ⊢
  constructor <;> linarith

open Real

/-- A finite family of laws on `{0} ∪ [δ,K]` with log Laplace
transforms affine in the law index must be constant as soon as the
grid has sufficiently many points. The atom assumption concerns
only index zero. The test parameters are nonpositive. -/
theorem affine_log_laplace (μ : ℕ → Measure ℝ) [∀ k, IsProbabilityMeasure (μ k)]
    {K δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hhK : h*K ≤ 1/16)
    {N : ℕ} (hN : 0 < N) (hpow : exp (-h*δ) ^ N ≤ 1/16)
    (support : ∀ k ≤ N, ∀ᵐ y ∂μ k, y = 0 ∨ y ∈ Set.Icc δ K)
    (atom : 0 < (μ 0).real {0}) (A : ℝ → ℝ)
    (affine : ∀ k ≤ N, ∀ s : ℝ, s ≤ 0 →
      log (∫ y, exp (s*y) ∂μ k) = log (∫ y, exp (s*y) ∂μ 0) + k * A s) :
    ∀ k ≤ N, μ k = μ 0 := by
  let X (y : ℝ) := exp (-h*y)
  have hX : Measurable X := (measurable_const.mul measurable_id).exp
  have hu : exp (-h*δ) < 1 := exp_lt_one_iff.mpr (by nlinarith)
  have hx (k : ℕ) (hk : k ≤ N) :
      ∀ᵐ y ∂μ k, 15/16 ≤ X y ∧ (X y = 1 ∨ X y ≤ exp (-h*δ)) := by
    filter_upwards [support k hk] with y hy
    rcases hy with rfl|hy
    · norm_num [X]
    · refine ⟨le_trans ?_ (add_one_le_exp _), Or.inr (exp_le_exp.mpr ?_)⟩
      · nlinarith only [hhK,mul_le_mul_of_nonneg_left hy.2 hh.le]
      · nlinarith only [mul_le_mul_of_nonneg_left hy.1 hh.le]
  have hxc (k : ℕ) (hk : k ≤ N) : ∀ᵐ y ∂μ k, X y ∈ Set.Icc (15/16:ℝ) 1 := by
    filter_upwards [hx k hk] with y hy
    exact ⟨hy.1, hy.2.elim (fun h => h.le) fun h => h.trans hu.le⟩
  have hatom : 0 < (μ 0).real {y | X y = 1} := by
    have : {y | X y = 1} = {0} := by
      ext y
      simp [X, exp_eq_one_iff, hh.ne']
    rwa [this]
  have pos (k : ℕ) (hk : k ≤ N) (a : ℕ) : 0 < ∫ y, X y ^ a ∂μ k := by
    have hi : Integrable (fun y => X y ^ a) (μ k) := by
      refine (integrable_const (1:ℝ)).mono' (hX.pow_const a).aestronglyMeasurable ?_
      filter_upwards [hxc k hk] with y hy
      have hxy : 0 ≤ X y := (exp_pos _).le
      simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hxy a)] using
        (pow_le_one₀ hxy hy.2 : X y ^ a ≤ 1)
    have hlow : (∫ _ : ℝ, (15/16:ℝ)^a ∂μ k) ≤ ∫ y, X y ^ a ∂μ k := by
      refine integral_mono_ae (integrable_const _) hi ?_
      filter_upwards [hxc k hk] with y hy
      exact pow_le_pow_left₀ (by norm_num) hy.1 a
    refine lt_of_lt_of_le ?_ hlow
    simp only [integral_const,probReal_univ,one_smul]
    positivity
  let R (a : ℕ) := exp (A (↑a * -h))
  have geom (k : ℕ) (hk : k ≤ N) (a : ℕ) :
      (∫ y, X y ^ a ∂μ k) = (∫ y, X y ^ a ∂μ 0) * R a ^ k := by
    have he (y : ℝ) : exp (↑a * -h * y) = X y ^ a := by
      rw [mul_assoc, exp_nat_mul]
    have ha := affine k hk (↑a * -h)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr hh.le))
    simp_rw [he] at ha
    apply_fun exp at ha
    rw [exp_log (pos k hk a), exp_add, exp_log (pos 0 (Nat.zero_le _) a), exp_nat_mul] at ha
    exact ha
  have hr := (geometric_moments μ X hX R hN (exp_pos _).le hu hpow hx hatom geom).1
  let Y (x : ℝ) := log x / -h
  have hY : ContinuousOn Y (Set.Icc (15/16) 1) := by
    have hl := continuousOn_id.log (s := Set.Icc (15/16:ℝ) 1)
      (fun x hx => ((by norm_num : (0:ℝ) < 15/16).trans_le hx.1).ne')
    exact hl.div_const _
  have inverse (y : ℝ) : Y (X y) = y := by
    unfold Y X
    rw [log_exp, mul_div_cancel_left₀ _ (neg_ne_zero.mpr hh.ne')]
  intro k hk
  apply law_of_moments _ _ X Y hX hY inverse (hxc k hk) (hxc 0 (Nat.zero_le _))
  intro a
  rw [geom k hk a, hr a, one_pow, mul_one]

namespace Symmetric
open Real

/-- Forward differences at a nonnegative integer argument. -/
def diff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f => f
  | k+1, f => fun i => diff k f (i+1) - diff k f i

def Positive (f : ℕ → ℝ) : Prop := ∀ k i, 0 ≤ diff k f i

variable {f g : ℕ → ℝ}

lemma diff_add (f g : ℕ → ℝ) (k i : ℕ) :
    diff k (fun j => f j + g j) i = diff k f i + diff k g i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [diff,ih]; ring

lemma diff_sub (f g : ℕ → ℝ) (k i : ℕ) :
    diff k (fun j => f j - g j) i = diff k f i - diff k g i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [diff,ih]; ring

lemma diff_shift (f : ℕ → ℝ) (k i : ℕ) :
    diff k (fun j => f (j+1)) i = diff k f (i+1) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [diff,ih]

lemma diff_step (f : ℕ → ℝ) (k i : ℕ) :
    diff k (fun j => f (j+1) - f j) i = diff (k+1) f i := by
  rw [diff_sub,diff_shift,diff]

lemma diff_const (c : ℝ) (k i j : ℕ) :
    diff k (fun _ => c) i = diff k (fun _ => c) j := by
  induction k generalizing i j with
  | zero => rfl
  | succ k ih => simp only [diff]; rw [ih (i+1) (j+1),ih i j]

lemma Positive.add (hf : Positive f) (hg : Positive g) :
    Positive (fun i => f i + g i) := fun k i => by
  rw [diff_add]
  exact add_nonneg (hf k i) (hg k i)

lemma Positive.const {c : ℝ} (hc : 0 ≤ c) : Positive (fun _ => c) := by
  rintro (_|k) i
  · exact hc
  · simp only [diff]; rw [diff_const c k (i+1) i,sub_self]

lemma Positive.shift (hf : Positive f) : Positive (fun i => f (i+1)) :=
  fun k i => by rw [diff_shift]; exact hf _ _

lemma Positive.step (hf : Positive f) : Positive (fun i => f (i+1) - f i) :=
  fun k i => by rw [diff_step]; exact hf _ _

lemma Positive.mul (hf : Positive f) (hg : Positive g) :
    Positive (fun i => f i * g i) := by
  intro k i
  induction k generalizing i f g with
  | zero => exact mul_nonneg (hf 0 i) (hg 0 i)
  | succ k ih =>
    rw [← diff_step, show (fun j : ℕ => f (j+1) * g (j+1) - f j * g j) =
       (fun j => f (j+1) * (g (j+1) - g j) + (f (j+1) - f j)*g j)
       from funext fun _ => by ring, diff_add]
    exact add_nonneg (ih hf.shift hg.step i) (ih hf.step hg i)

lemma Positive.pow (hf : Positive f) (n : ℕ) : Positive (fun i => f i ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (Positive.const (show (0:ℝ) ≤ 1 by norm_num))
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

lemma Positive.nat : Positive (fun i => (i:ℝ)) := by
  rintro (_|k) i
  · exact Nat.cast_nonneg _
  · rw [← diff_step]
    simp only [Nat.cast_add_one, add_sub_cancel_left]
    exact Positive.const zero_le_one k i

lemma grid_limit {F : ℕ → ℕ → ℝ} (k i : ℕ)
    (h : ∀ j ≤ i+k, Tendsto (fun m => F m j) atTop (𝓝 (f j))) :
    Tendsto (fun m => diff k (F m) i) atTop (𝓝 (diff k f i)) := by
  induction k generalizing i with
  | zero => exact h i (by omega)
  | succ k ih =>
    exact (ih (i+1) (fun j hj => h j (by omega))).sub
      (ih i (fun j hj => h j (by omega)))

lemma Positive.limit {F : ℕ → ℕ → ℝ} (hp : ∀ m, Positive (F m))
    (h : ∀ i, Tendsto (fun m => F m i) atTop (𝓝 (f i))) : Positive f :=
  fun k i => ge_of_tendsto (grid_limit k i (fun j _ => h j)) (Eventually.of_forall fun m => hp m k i)

lemma Positive.sum {F : ℕ → ℕ → ℝ} (hp : ∀ m, Positive (F m)) (s : Finset ℕ) :
    Positive (fun i => ∑ m ∈ s, F m i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Positive.const le_rfl
  | @insert a s ha ih => simp only [sum_insert ha]; exact (hp a).add ih

lemma positive_cosh (x : ℝ) :
    Positive (fun i => cosh (x * √(i:ℝ)) - 1) := by
  let F (m i : ℕ) := (x * √(i:ℝ)) ^ (2 * (m+1)) / ((2*(m+1)).factorial:ℝ)
  have hp (m : ℕ) : Positive (F m) := by
    have h := ((Positive.const (sq_nonneg x)).mul Positive.nat).pow (m+1)
    have h' := h.mul (Positive.const (show 0 ≤ (((2*(m+1)).factorial:ℝ))⁻¹ by positivity))
    simpa only [F,pow_mul,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),div_eq_mul_inv] using h'
  refine Positive.limit (fun m => Positive.sum hp (range m)) ?_
  intro i
  have hh := ((hasSum_nat_add_iff' 1).mpr (Real.hasSum_cosh (x * √(i:ℝ)))).tendsto_sum_nat
  simpa [F] using hh

lemma diff_exp (c : ℝ) (k i : ℕ) :
    diff k (fun j => exp (j*c)) i = exp (i*c) * (exp c - 1)^k := by
  induction k generalizing i with
  | zero => simp [diff]
  | succ k ih =>
    simp only [diff,ih,Nat.cast_add_one,add_mul,one_mul,exp_add,pow_succ]
    ring

lemma positive_exp {c : ℝ} (hc : 0 ≤ c) : Positive (fun i => exp (i*c)) := by
  intro k i
  rw [diff_exp]
  exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (sub_nonneg.mpr (Real.one_le_exp hc)) _)

lemma diff_cosh {c : ℝ} (hc : 0 ≤ c) (x : ℝ) (k : ℕ) :
    (exp c - 1)^k ≤ diff k (fun j => exp (j*c)*cosh (x*√(j:ℝ))) 0 := by
  have h := (positive_exp hc).mul (positive_cosh x) k 0
  simp only [mul_sub,mul_one,diff_sub,diff_exp,Nat.cast_zero,zero_mul,Real.exp_zero,one_mul] at h
  exact sub_nonneg.mp h

variable {μ : Measure Ω} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
lemma diff_integral {F : ℕ → Ω → ℝ} (k i : ℕ) (h : ∀ j ≤ i+k, Integrable (F j) μ) :
    Integrable (fun w => diff k (fun j => F j w) i) μ ∧
    (∫ w, diff k (fun j => F j w) i ∂μ) = diff k (fun j => ∫ w, F j w ∂μ) i := by
  induction k generalizing i with
  | zero => exact ⟨h i (by omega),rfl⟩
  | succ k ih =>
    obtain ⟨hs,he⟩ := ih (i+1) (fun j hj => h j (by omega))
    obtain ⟨ht,hf⟩ := ih i (fun j hj => h j (by omega))
    exact ⟨hs.sub ht,(integral_sub hs ht).trans (congrArg₂ (· - ·) he hf)⟩

/-- Symmetrization of the exponential of a random linear and
quadratic polynomial. The argument is the squared displacement. -/
def kernel (a x t : ℝ) : ℝ := exp (t*a) * cosh (x * √t)

lemma kernel_grid (a x h : ℝ) (i : ℕ) :
    kernel a x (i*h) = exp (i*(h*a))*cosh (x*√h*√(i:ℝ)) := by
  rw [kernel,Real.sqrt_mul (Nat.cast_nonneg _),mul_assoc]
  congr 2
  ring

/-- A finite test for mass above a threshold, without bounds on the
linear coefficient. Only integrability on the finite grid is used. -/
theorem mass_le_diff (a x : Ω → ℝ) (ha : Measurable a) (hn : ∀ᵐ w ∂μ, 0 ≤ a w)
    {d h : ℝ} (hd0 : 0 ≤ d) (hh : 0 ≤ h) (k : ℕ)
    (hi : ∀ i ≤ k, Integrable (fun w => kernel (a w) (x w) (i*h)) μ) :
    μ.real {w | d ≤ a w} * (exp (h*d) - 1)^k ≤
      diff k (fun i => ∫ w, kernel (a w) (x w) (i*h) ∂μ) 0 := by
  let S := {w | d ≤ a w}
  have hs : MeasurableSet S := measurableSet_le measurable_const ha
  have hh' := diff_integral (μ := μ) (F := fun i w => kernel (a w) (x w) (i*h)) k 0
    (by simpa using hi)
  rw [← hh'.2]
  let c := (exp (h*d)-1)^k
  rw [show μ.real S*c = ∫ w, S.indicator (fun _ => c) w ∂μ by
    rw [integral_indicator hs,setIntegral_const,smul_eq_mul]]
  apply integral_mono_ae ((integrable_const c).indicator hs) hh'.1
  filter_upwards [hn] with w hw
  simp only [kernel_grid]
  refine le_trans ?_ (diff_cosh (mul_nonneg hh hw) (x w * √h) k)
  by_cases hd : w ∈ S
  · rw [Set.indicator_of_mem hd]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (one_le_exp (mul_nonneg hh hd0)))
      (sub_le_sub (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hh)) le_rfl) _
  · rw [Set.indicator_of_notMem hd]
    exact pow_nonneg (sub_nonneg.mpr (one_le_exp (mul_nonneg hh hw))) _

lemma diff_error {ε : ℝ} (k i : ℕ) (h : ∀ j ≤ i+k, |f j - g j| ≤ ε) :
    |diff k f i - diff k g i| ≤ 2^k * ε := by
  induction k generalizing i with
  | zero => simpa [diff] using h i (by omega)
  | succ k ih =>
    have h₁ := ih (i+1) (fun j hj => h j (by omega))
    have h₂ := ih i (fun j hj => h j (by omega))
    simp only [diff]
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- The measured values may have an absolute error ε at every node. -/
theorem mass_bound (a x : Ω → ℝ) (ha : Measurable a) (hn : ∀ᵐ w ∂μ, 0 ≤ a w)
    {b d h ε : ℝ} (hd : 0 ≤ d) (hh : 0 ≤ h) (k : ℕ)
    (hi : ∀ i ≤ k, Integrable (fun w => kernel (a w) (x w) (i*h)) μ)
    (he : ∀ i : ℕ, i ≤ k →
      |(∫ w, kernel (a w) (x w) (i*h) ∂μ) - exp (i*h*b)| ≤ ε) :
    μ.real {w | d ≤ a w} * (exp (h*d) - 1)^k ≤ (exp (h*b)-1)^k + 2^k*ε := by
  refine (mass_le_diff a x ha hn hd hh k hi).trans ?_
  have h := (abs_le.mp (diff_error (f := fun i => ∫ w, kernel (a w) (x w) (i*h) ∂μ)
    (g := fun i => exp (i*(h*b))) k 0 (by simpa only [zero_add, mul_assoc] using he))).2
  rw [diff_exp,Nat.cast_zero,zero_mul,exp_zero,one_mul] at h
  linarith only [h]

lemma geometric {b d h : ℝ} (hb : 0 ≤ b) (hd : b < d) (hh : 0 ≤ h) (k : ℕ) :
    (exp (h*b)-1)^k ≤ (b/d)^k * (exp (h*d)-1)^k := by
  have hp := hb.trans_lt hd
  have h₀ : 0 ≤ b/d := by positivity
  have h₁ : b/d ≤ 1 := (div_le_one hp).mpr hd.le
  rw [← mul_pow]
  apply pow_le_pow_left₀ (sub_nonneg.mpr (one_le_exp (mul_nonneg hh hb)))
  have hv := convexOn_exp.2 (Set.mem_univ (h*d)) (Set.mem_univ 0) h₀
    (sub_nonneg.mpr h₁) (show b/d + (1-b/d) = 1 by ring)
  rw [smul_eq_mul,smul_eq_mul,mul_zero,add_zero,exp_zero,smul_eq_mul,smul_eq_mul,
    show b/d*(h*d)=h*b by field_simp] at hv
  linarith only [hv]

/-- If the symmetric transforms converge on any fixed interval at zero
to an exponential, then the quadratic coefficient cannot exceed the
limiting exponent by a fixed amount on a set of positive limiting mass.
The underlying spaces, laws and linear coefficients may vary. -/
theorem mass_tendsto_zero {W : ℕ → Type*} [∀ j, MeasurableSpace (W j)]
    (ν : ∀ j, Measure (W j)) [∀ j, IsFiniteMeasure (ν j)] (a x : ∀ j, W j → ℝ)
    (ha : ∀ j, Measurable (a j)) (hn : ∀ j, ∀ᵐ w ∂(ν j), 0 ≤ a j w)
    {b d δ : ℝ} (hb : 0 ≤ b) (hd : b < d) (hδ : 0 < δ)
    (hi : ∀ t ∈ Set.Icc (0:ℝ) δ, ∀ j, Integrable (fun w => kernel (a j w) (x j w) t) (ν j))
    (hl : ∀ t ∈ Set.Icc (0:ℝ) δ,
      Tendsto (fun j => ∫ w, kernel (a j w) (x j w) t ∂(ν j)) atTop (𝓝 (exp (t*b)))) :
    Tendsto (fun j => (ν j).real {w | d ≤ a j w}) atTop (𝓝 0) := by
  have hp := hb.trans_lt hd
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun _ =>
    h.trans_le measureReal_nonneg, ?_⟩
  intro ε hε
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ b/d by positivity)
    ((div_lt_one hp).mpr hd)).eventually (gt_mem_nhds hε)).exists
  let h := δ/((k:ℝ)+1)
  have hh : 0 < h := by unfold h; positivity
  have ht (i : ℕ) (h' : i ≤ k) : i*h ∈ Set.Icc (0:ℝ) δ := by
    refine ⟨by positivity,?_⟩
    rw [show (i:ℝ)*h = (i:ℝ)*δ/(k+1) by unfold h;ring]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm δ]
    gcongr
    exact (Nat.cast_le.mpr h').trans (by linarith)
  have hc : 0 < (exp (h*d)-1)^k := pow_pos
    (sub_pos.mpr (show 1 < exp (h*d) by simpa using Real.exp_strictMono (mul_pos hh hp))) _
  have hx := (geometric hb hd hh.le k).trans_lt (mul_lt_mul_of_pos_right hk hc)
  let F (j i : ℕ) := ∫ w, kernel (a j w) (x j w) (i*h) ∂(ν j)
  have hm := grid_limit (F := F) (f := fun i => exp (i*(h*b))) k 0
    (fun i h' => by
      rw [← mul_assoc]
      exact hl _ (ht i (by simpa using h')))
  rw [diff_exp,Nat.cast_zero,zero_mul,exp_zero,one_mul] at hm
  filter_upwards [hm.eventually (gt_mem_nhds hx)] with j hj
  exact lt_of_mul_lt_mul_right ((mass_le_diff (a j) (x j) (ha j) (hn j)
    hp.le hh.le k (fun i h' => hi _ (ht i h') j)).trans_lt hj) hc.le

/-- Uniform errors in the exponent preserve the limiting integral. The
individual exponential moments need not be uniformly bounded a priori. -/
theorem move_limit {W : ℕ → Type*} [∀ j, MeasurableSpace (W j)]
    (ν : ∀ j, Measure (W j)) (F G : ∀ j, W j → ℝ)
    (hf : ∀ j, Integrable (fun w => exp (F j w)) (ν j))
    (hg : ∀ j, Integrable (fun w => exp (G j w)) (ν j))
    (herr : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∀ᵐ w ∂(ν j), |G j w - F j w| ≤ ε j)
    {r : ℝ} (h : Tendsto (fun j => ∫ w, exp (F j w) ∂(ν j)) atTop (𝓝 r)) :
    Tendsto (fun j => ∫ w, exp (G j w) ∂(ν j)) atTop (𝓝 r) := by
  obtain ⟨ε,hε,he⟩ := herr
  have hh := hε.neg.rexp.mul h
  have hu := hε.rexp.mul h
  simp only [neg_zero,exp_zero,one_mul] at hh hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh hu ?_ ?_
  · filter_upwards [he] with j hj
    rw [← integral_const_mul]
    refine integral_mono_ae ((hf j).const_mul _) (hg j) ?_
    filter_upwards [hj] with w hw
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith only [(abs_le.mp hw).1])
  · filter_upwards [he] with j hj
    rw [← integral_const_mul]
    refine integral_mono_ae (hg j) ((hf j).const_mul _) ?_
    filter_upwards [hj] with w hw
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith only [(abs_le.mp hw).2])

lemma kernel_eq (a x C : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    kernel (C-a) x t = exp (t*C)/2 *
      (exp (-(√t)^2*a+√t*x) + exp (-(-√t)^2*a+(-√t)*x)) := by
  rw [kernel,Real.cosh_eq, Real.sq_sqrt ht,neg_sq,Real.sq_sqrt ht,
    mul_sub,sub_eq_add_neg,exp_add,exp_add,exp_add]
  ring_nf

/-- A Gaussian limit on both sides of zero forces a one-sided support
bound, even when the linear coefficient is unbounded in the sequence. -/
theorem gaussian_tail {W : ℕ → Type*} [∀ j, MeasurableSpace (W j)]
    (ν : ∀ j, Measure (W j)) [∀ j, IsFiniteMeasure (ν j)] (q x : ∀ j, W j → ℝ)
    (F : ℝ → ∀ j, W j → ℝ) {C κ γ : ℝ}
    (hq : ∀ j, Measurable (q j)) (hc : ∀ j, ∀ᵐ w ∂(ν j), q j w ≤ C)
    (hg : γ < κ)
    (hf : ∀ t ∈ Set.Icc (-1:ℝ) 1, ∀ j, Integrable (fun w => exp (F t j w)) (ν j))
    (hi : ∀ t ∈ Set.Icc (-1:ℝ) 1, ∀ j,
      Integrable (fun w => exp (-t^2*q j w + t*x j w)) (ν j))
    (herr : ∀ t ∈ Set.Icc (-1:ℝ) 1, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∀ᵐ w ∂(ν j), |-t^2*q j w + t*x j w - F t j w| ≤ ε j)
    (hl : ∀ t ∈ Set.Icc (-1:ℝ) 1,
      Tendsto (fun j => ∫ w, exp (F t j w) ∂(ν j)) atTop (𝓝 (exp (-t^2*κ)))) :
    Tendsto (fun j => (ν j).real {w | q j w ≤ γ}) atTop (𝓝 0) := by
  let c := max C κ
  let G (t : ℝ) (j : ℕ) (w : W j) := -t^2*q j w + t*x j w
  have hh (t) (ht : t ∈ Set.Icc (-1:ℝ) 1) :=
    move_limit ν (F t) (G t) (hf t ht) (hi t ht) (herr t ht) (hl t ht)
  let a (j : ℕ) (w : W j) := c - q j w
  have he (j) : {w | q j w ≤ γ} = {w | c-γ ≤ a j w} := by
    ext w
    change q j w ≤ γ ↔ c - γ ≤ c - q j w
    exact (sub_le_sub_iff_left c).symm
  have hs (s : ℝ) (h : s ∈ Set.Icc (0:ℝ) 1) :
      √s ∈ Set.Icc (-1:ℝ) 1 ∧ -√s ∈ Set.Icc (-1:ℝ) 1 := by
    have hu : √s ≤ 1 := by simpa using Real.sqrt_le_sqrt h.2
    have hd := Real.sqrt_nonneg s
    exact ⟨⟨by linarith,hu⟩,⟨by linarith,by linarith⟩⟩
  simp_rw [he]
  refine mass_tendsto_zero ν a x (fun j => measurable_const.sub (hq j)) ?_
    (sub_nonneg.mpr (show κ ≤ c from le_max_right _ _)) (sub_lt_sub_left hg c)
    zero_lt_one ?_ ?_
  · intro j
    filter_upwards [hc j] with w hw
    exact sub_nonneg.mpr (hw.trans (le_max_left _ _))
  · intro s h j
    obtain ⟨hp,hn⟩ := hs s h
    simp only [a,kernel_eq _ _ _ h.1]
    exact ((hi _ hp j).add (hi _ hn j)).const_mul _
  · intro s h
    obtain ⟨hp,hn⟩ := hs s h
    have H := ((hh _ hp).add (hh _ hn)).const_mul (exp (s*c)/2)
    simp only [a,kernel_eq _ _ _ h.1,integral_const_mul,integral_add (hi _ hp _) (hi _ hn _)]
    simp only [neg_sq,Real.sq_sqrt h.1] at H
    rw [show exp (s*(c-κ)) = exp (s*c)/2 * (exp (-s*κ) + exp (-s*κ)) by
      rw [show s*(c-κ)=s*c+ -s*κ by ring,exp_add]; ring]
    exact H

/-- The probability of a discarded event controls the error at the
half amplitude using only the ordinary full-amplitude transform. -/
theorem event_square {W : Type*} [MeasurableSpace W] {ν : Measure W} [IsFiniteMeasure ν]
    (E : Set W) (f g : W → ℝ) {C : ℝ} (hf : Integrable (fun w => exp (f w)) ν)
    (hg : Integrable (fun w => exp (g w)) ν)
    (h : ∀ w, 2*f w ≤ C + g w) :
    (∫ w in E, exp (f w) ∂ν)^2 ≤ ν.real E * (exp C * ∫ w, exp (g w) ∂ν) := by
  let a := ∫ w in E, exp (f w) ∂ν
  have hm := setIntegral_le_integral (s := E) hg
    (Eventually.of_forall fun w => (exp_pos (g w)).le)
  have he (r : ℝ) : 2*r*a ≤ ν.real E*r^2 + exp C*(∫ w, exp (g w) ∂ν) := by
    have hh := integral_mono (μ := ν.restrict E)
      ((hf.integrableOn (s := E)).const_mul (2*r))
      ((integrable_const (r^2)).add ((hg.integrableOn (s := E)).const_mul (exp C)))
      (fun w => by
        have hx := exp_le_exp.mpr (h w)
        rw [two_mul,exp_add,exp_add] at hx
        change 2*r*exp (f w) ≤ r^2+exp C*exp (g w)
        nlinarith only [sq_nonneg (r-exp (f w)),hx])
    simp only [Pi.add_apply] at hh
    rw [integral_const_mul,integral_add (integrable_const (r^2))
      ((hg.integrableOn (s := E)).const_mul (exp C)),integral_const_mul,
      setIntegral_const,smul_eq_mul] at hh
    exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (exp_pos _).le))
  by_cases hs : ν E = 0
  · rw [Measure.restrict_eq_zero.mpr hs,integral_zero_measure,Measure.real,hs,
      ENNReal.toReal_zero,zero_mul]
    norm_num
  have hp := ENNReal.toReal_pos hs (measure_ne_top ν E)
  change 0 < ν.real E at hp
  have hx := he (a/ν.real E)
  field_simp at hx
  change a^2 ≤ _
  linarith only [hx]

variable {W : ℕ → Type*} [∀ j, MeasurableSpace (W j)]

/-- A change of variables may fail to have a uniform expansion on
a rare set. If its image is still rare, discard that part before
testing the quadratic cost. The two original readouts use amplitudes
t and 2t. All integrals are with respect to the same reference law
at each index. -/
theorem shifted_limit (ν : ∀ j, Measure (W j)) [∀ j, IsFiniteMeasure (ν j)]
    (B E : ∀ j, Set (W j)) (f F G : ∀ j, W j → ℝ)
    {r R C : ℝ} (hb : ∀ j, MeasurableSet (B j))
    (hf : ∀ j, Integrable (fun w => exp (f j w)) (ν j))
    (hF : ∀ j, Integrable (fun w => exp (F j w)) (ν j))
    (hG : ∀ j, Integrable (fun w => exp (G j w)) (ν j))
    (hE : Tendsto (fun j => (ν j).real (E j)) atTop (𝓝 0))
    (hC : ∀ᶠ j in atTop, ∀ w, 2*F j w ≤ C + G j w)
    (hchange : ∀ᶠ j in atTop,
      (∫ w, exp (f j w) ∂(ν j)) = ∫ w, exp (F j w) ∂(ν j))
    (himage : ∀ᶠ j in atTop,
      (∫ w in (B j)ᶜ, exp (f j w) ∂(ν j)) ≤ ∫ w in E j, exp (F j w) ∂(ν j))
    (hr : Tendsto (fun j => ∫ w, exp (F j w) ∂(ν j)) atTop (𝓝 r))
    (hR : Tendsto (fun j => ∫ w, exp (G j w) ∂(ν j)) atTop (𝓝 R)) :
    Tendsto (fun j => ∫ w in B j, exp (f j w) ∂(ν j)) atTop (𝓝 r) := by
  have hh := (hE.mul (hR.const_mul (exp C))).sqrt
  rw [zero_mul,Real.sqrt_zero] at hh
  have hz : Tendsto (fun j => ∫ w in (B j)ᶜ, exp (f j w) ∂(ν j)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun j => integral_nonneg (fun _ => (exp_pos _).le)) ?_
    filter_upwards [hC,himage] with j hj hm
    exact hm.trans (Real.le_sqrt_of_sq_le (event_square _ _ _ (hF j) (hG j) hj))
  have hs := hr.sub hz
  rw [sub_zero] at hs
  refine hs.congr' ?_
  filter_upwards [hchange] with j hj
  rw [← hj,← integral_add_compl (hb j) (hf j),add_sub_cancel_right]

/-- The support test survives a local change of variables. The full
readout is tested on [-1,1]. On the good set B only the expansion at
half amplitude is required. E can be any set covering the image of
the discarded part under the change. -/
theorem shifted_tail (ν : ∀ j, Measure (W j)) [∀ j, IsFiniteMeasure (ν j)]
    (B : ∀ j, Set (W j)) (E : ℝ → ∀ j, Set (W j))
    (q x : ∀ j, W j → ℝ) (f F : ℝ → ∀ j, W j → ℝ)
    {κ γ C A : ℝ} (hk : γ < κ)
    (hb : ∀ j, MeasurableSet (B j))
    (hq : ∀ j, Measurable (q j)) (hc : ∀ j, ∀ w ∈ B j, q j w ≤ C)
    (hB : Tendsto (fun j => (ν j).real (B j)ᶜ) atTop (𝓝 0))
    (hE : ∀ t ∈ Set.Icc (-1:ℝ) 1, Tendsto (fun j => (ν j).real (E t j)) atTop (𝓝 0))
    (hf : ∀ t ∈ Set.Icc (-1:ℝ) 1, ∀ j, Integrable (fun w => exp (f t j w)) (ν j))
    (hF : ∀ t ∈ Set.Icc (-1:ℝ) 1, ∀ j, Integrable (fun w => exp (F t j w)) (ν j))
    (hi : ∀ t ∈ Set.Icc (-1:ℝ) 1, ∀ j,
      IntegrableOn (fun w => exp (-t^2*q j w + t*x j w)) (B j) (ν j))
    (hA : ∀ t ∈ Set.Icc (-1:ℝ) 1, ∀ᶠ j in atTop, ∀ w, 2*F (t/2) j w ≤ A + F t j w)
    (hchange : ∀ t ∈ Set.Icc (-1:ℝ) 1, ∀ᶠ j in atTop,
      (∫ w, exp (f (t/2) j w) ∂(ν j)) = ∫ w, exp (F (t/2) j w) ∂(ν j))
    (himage : ∀ t ∈ Set.Icc (-1:ℝ) 1, ∀ᶠ j in atTop,
      (∫ w in (B j)ᶜ, exp (f (t/2) j w) ∂(ν j)) ≤ ∫ w in E t j, exp (F (t/2) j w) ∂(ν j))
    (herr : ∀ t ∈ Set.Icc (-1:ℝ) 1, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∀ w ∈ B j, |-(t/2)^2*q j w + t/2*x j w - f (t/2) j w| ≤ ε j)
    (hl : ∀ t ∈ Set.Icc (-1:ℝ) 1, Tendsto
      (fun j => ∫ w, exp (F t j w) ∂(ν j)) atTop (𝓝 (exp (-t^2*κ)))) :
    Tendsto (fun j => (ν j).real {w | q j w ≤ γ}) atTop (𝓝 0) := by
  have hh (t) (ht : t ∈ Set.Icc (-1:ℝ) 1) : t/2 ∈ Set.Icc (-1:ℝ) 1 :=
    ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have he (t : ℝ) (j : ℕ) (w : W j) :
      -t^2*(q j w/4)+t*(x j w/2) = -(t/2)^2*q j w + t/2*x j w := by ring
  have hs : Tendsto (fun j => ((ν j).restrict (B j)).real {w | q j w/4 ≤ γ/4})
      atTop (𝓝 0) := by
    refine gaussian_tail (fun j => (ν j).restrict (B j)) (fun j w => q j w/4)
      (fun j w => x j w/2) (fun t => f (t/2))
      (fun j => (hq j).div_const 4) (C := C/4) ?_
      (div_lt_div_of_pos_right hk (by norm_num : (0:ℝ) < 4)) ?_ ?_ ?_ ?_
    · intro j
      filter_upwards [ae_restrict_mem (hb j)] with w hw
      exact div_le_div_of_nonneg_right (hc j w hw) (by norm_num)
    · exact fun t ht j => (hf _ (hh t ht) j).integrableOn
    · intro t ht j
      simp only [he]
      exact hi _ (hh t ht) j
    · intro t ht
      obtain ⟨ε,hε,hu⟩ := herr t ht
      refine ⟨ε,hε,?_⟩
      filter_upwards [hu] with j hj
      filter_upwards [ae_restrict_mem (hb j)] with w hw
      rw [he]; exact hj w hw
    · intro t ht
      rw [show -t^2*(κ/4) = -(t/2)^2*κ by ring]
      exact shifted_limit ν B (E t) (f (t/2)) (F (t/2)) (F t) hb
        (hf _ (hh t ht)) (hF _ (hh t ht)) (hF t ht) (hE t ht) (hA t ht)
        (hchange t ht) (himage t ht) (hl _ (hh t ht)) (hl t ht)
  have hu := hs.add hB
  rw [zero_add] at hu
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) hu
  rw [measureReal_restrict_apply' (hb j)]
  simp only [div_le_div_iff_of_pos_right (show (0:ℝ)<4 by norm_num)]
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro w hw
  by_cases h : w ∈ B j
  · exact Or.inl ⟨hw,h⟩
  · exact Or.inr h

end Symmetric

end Mettapedia.ProbabilityTheory.GeometricMomentRigidity
