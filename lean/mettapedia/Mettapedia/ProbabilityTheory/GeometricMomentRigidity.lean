import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rigidity of geometric interpolation of moments

For a family of bounded random variables with a gap below an atom at
one, sufficiently many steps of geometric interpolation of every
moment force all moments to agree. The proof uses real finite
differences of the measures and the identity x + (1 - x) = 1.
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

end Mettapedia.ProbabilityTheory.GeometricMomentRigidity
