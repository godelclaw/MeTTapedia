import Mettapedia.QuantumTheory.YangMills.SU2CenteredEvolution
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedJets
import Mettapedia.Analysis.CompactMeanContinuousRate
import Mathlib.Analysis.Convex.Integral

/-!
# Thermal translations of a generated Wilson density

A tilt of the retained quaternion variables can be paid by translating
the output of the last normalized kernel. This gives bounds in the
total squared length of a rotation, including for a prior produced by
earlier integration. The means may vanish. All partition functions
are those of the original Haar integration.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Finset
open scoped Quaternion RealInnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonThermalScore

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonAveragedJets (polar quaternion_polar)
open WilsonKernelTransport WilsonBlockElimination
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

private lemma pay {a q : ℍ} {D : ℝ} (hd : ‖1+a‖^2 = 1+D) (hD : 0 ≤ D)
    (hq : ‖q‖ ≤ 1) (v : SU2) :
    ⟪a * quaternion v, q⟫ + pairing v q ≤ D/2 + pairing (polar (1+a) * v) q := by
  have hn : 1 ≤ ‖1+a‖ := by nlinarith [norm_nonneg (1+a)]
  have he : ‖1+a‖ • quaternion (polar (1+a)) = 1+a := by
    rw [quaternion_polar (norm_ne_zero_iff.mp (by linarith)), smul_inv_smul₀ (by linarith)]
  have hh : ⟪a * quaternion v, q⟫ + pairing v q =
      ‖1+a‖ * pairing (polar (1+a) * v) q := by
    unfold pairing
    rw [← inner_add_left, add_comm (a * quaternion v), ← one_add_mul,
      quaternion_mul, ← real_inner_smul_left, ← smul_mul_assoc, he]
  rw [hh]
  have hb := (le_abs_self _).trans ((abs_pairing_le (polar (1+a) * v) q).trans hq)
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hb), sq_nonneg (‖1+a‖ - 1)]

variable {ι : Type} [Fintype ι]

/-- Linear change of exponent in ambient quaternion coordinates. -/
def tilt (s : ℝ) (a : ι → ℍ) (V : ι → SU2) (M : ι → ℍ) : ℝ :=
  ∑ l, s * ⟪a l * quaternion (V l), M l⟫

theorem kernel_comparison {s : ℝ} (hs : 0 ≤ s) (a : ι → ℍ) (D : ι → ℝ)
    (hd : ∀ l, ‖1+a l‖^2 = 1+D l) (hD : ∀ l, 0 ≤ D l)
    (V : ι → SU2) (M : ι → ℍ) (hM : ∀ l, ‖M l‖ ≤ 1) :
    (∏ l, rho s (M l) (V l)) * Real.exp (tilt s a V M) ≤
      Real.exp (s * (∑ l, D l) / 2) * ∏ l, rho s (M l) (polar (1+a l) * V l) := by
  rw [tilt, Real.exp_sum, ← prod_mul_distrib, Finset.mul_sum, Finset.sum_div, Real.exp_sum,
    ← prod_mul_distrib]
  refine prod_le_prod₀ (fun l _ => mul_nonneg (rho_pos ..).le (Real.exp_pos _).le) ?_
  intro l _
  simp only [rho, weight, ContinuousMap.coe_mk, div_mul_eq_mul_div, ← mul_div_assoc,
    ← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (Z_pos ..).le
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left (pay (hd l) (hD l) (hM l) (V l)) hs]

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- A representation of an existing normalized kernel by its path means. -/
structure Centers (K : Kernel (X := X) (volume : Measure (ι → SU2))) (s : ℝ) where
  center : X → ι → ℍ
  cont : ∀ l, Continuous (fun U => center U l)
  bound : ∀ U l, ‖center U l‖ ≤ 1
  formula : ∀ V U, K.density (V,U) = ∏ l, rho s (center U l) (V l)

open SU2WilsonAveragedBlock in
def binary (n : ℕ) (s : ℝ) : Centers (kernel n s) s where
  center := SU2WilsonAveragedPaths.mean
  cont := SU2WilsonAveragedPaths.continuous_mean
  bound := SU2WilsonAveragedPaths.norm_mean_le
  formula _ _ := rfl

open SU2CenteredBlock in
def centered {Y Z : Type} [AddCommGroup Y] [AddCommGroup Z] [Fintype Y] [Fintype Z]
    (B : Block Y Z) (s : ℝ) : Centers (B.kernel s) s where
  center := B.center
  cont _ := continuous_mean ..
  bound _ _ := norm_mean_le ..
  formula _ _ := rfl

variable (μ : Measure X) [IsProbabilityMeasure μ]
  {K : Kernel (X := X) (volume : Measure (ι → SU2))} {s : ℝ}

namespace Centers

variable (M : Centers K s)

def source (a : ι → ℍ) : C((ι → SU2) × X, ℝ) :=
  ⟨fun p => tilt s a p.1 (M.center p.2), by
    apply continuous_finsetSum
    intro l _
    have ha : Continuous (fun p : (ι → SU2) × X => a l * quaternion (p.1 l)) := by fun_prop
    have hb : Continuous (fun p : (ι → SU2) × X => M.center p.2 l) := (M.cont l).comp continuous_snd
    exact continuous_const.mul (ha.inner hb)⟩

variable (W : C(X, ℝ)) (hW : ∀ x, 0 < W x)

def conditional (a : ι → ℍ) : C(ι → SU2, ℝ) :=
  project μ (joint volume K W) (joint_pos volume K W hW) (M.source a)

omit [SecondCountableTopology X] in
private lemma weighted_jensen (Q F : C(X, ℝ)) (hQ : ∀ x, 0 < Q x)
    {A : Set ℝ} (hA : IsClosed A) (hF : ∀ x, F x ∈ A)
    {g : ℝ → ℝ} (hg : Continuous g) (hc : ConvexOn ℝ A g) :
    (∫ U, Q U ∂μ) * g (expectation μ Q F) ≤ ∫ U, Q U * g (F U) ∂μ := by
  let G : C(X, ℝ) := ⟨_, hg.comp F.continuous⟩
  let := isProbabilityMeasure_normalizedLaw μ Q hQ
  have hh : g (∫ U, F U ∂normalizedLaw μ Q) ≤ ∫ U, G U ∂normalizedLaw μ Q :=
    hc.map_integral_le hg.continuousOn hA (ae_of_all _ hF)
      (integrable_continuous_fun _ F.continuous) (integrable_continuous_fun _ G.continuous)
  rw [integral_normalizedLaw μ Q hQ F, integral_normalizedLaw μ Q hQ G] at hh
  rw [mul_comm]
  exact (le_div_iff₀ (partition_pos μ Q hQ)).mp hh

def moment (a : ι → ℍ) : C(ι → SU2, ℝ) :=
  marginal μ (joint volume K W * ⟨_, (M.source a).continuous.rexp⟩)

omit [SecondCountableTopology X] in
theorem moment_apply (a : ι → ℍ) (V : ι → SU2) :
    M.moment μ W a V =
      ∫ U, W U * K.density (V,U) * Real.exp (tilt s a V (M.center U)) ∂μ := rfl

omit [SecondCountableTopology X] in
/-- Pointwise comparison to a translated generated density before
integrating over the retained field. -/
theorem moment_le (hs : 0 ≤ s) (a : ι → ℍ) (D : ι → ℝ)
    (hd : ∀ l, ‖1+a l‖^2 = 1+D l) (hD : ∀ l, 0 ≤ D l) (V : ι → SU2)
    (hw : ∀ x, 0 < W x) :
    M.moment μ W a V ≤ Real.exp (s * (∑ l, D l) / 2) *
      generated μ volume K W ((fun l => polar (1+a l)) * V) := by
  let P := (fun l => polar (1+a l)) * V
  change _ ≤ _ * ∫ U, joint volume K W (P,U) ∂μ
  rw [← integral_const_mul]
  refine integral_mono (integrable_continuous_fun μ
    (((joint volume K W).curry V).continuous.mul ((M.source a).curry V).continuous.rexp))
    ((integrable_continuous_fun μ ((joint volume K W).curry P).continuous).const_mul _) ?_
  intro U
  change W U * K.density (V,U) * Real.exp (tilt s a V (M.center U)) ≤
    _ * (W U * K.density (P,U))
  rw [M.formula, M.formula, mul_assoc, mul_left_comm _ (W U)]
  exact mul_le_mul_of_nonneg_left (kernel_comparison hs a D hd hD V _ (M.bound U)) (hw U).le

theorem integral_moment_le (hs : 0 ≤ s) (a : ι → ℍ) (D : ι → ℝ)
    (hd : ∀ l, ‖1+a l‖^2 = 1+D l) (hD : ∀ l, 0 ≤ D l) (hw : ∀ x, 0 < W x) :
    (∫ V, M.moment μ W a V) ≤ Real.exp (s * (∑ l, D l) / 2) * ∫ U, W U ∂μ := by
  let P := fun l => polar (1+a l)
  have hc : Continuous (fun V => generated μ volume K W (P*V)) := by fun_prop
  have h := integral_mono (integrable_continuous_fun volume (M.moment μ W a).continuous)
    ((integrable_continuous_fun volume hc).const_mul _) (fun V => M.moment_le μ W hs a D hd hD V hw)
  rwa [integral_const_mul, integral_mul_left_eq_self, partition_generated] at h

omit [SecondCountableTopology X] in
theorem score_exp_le (a : ι → ℍ) (V : ι → SU2) :
    generated μ volume K W V * Real.exp (M.conditional μ W hW a V) ≤ M.moment μ W a V :=
  weighted_jensen μ ((joint volume K W).curry V) ((M.source a).curry V)
    (fun U => joint_pos volume K W hW (V,U)) isClosed_univ (fun _ => Set.mem_univ _)
    Real.continuous_exp convexOn_exp

/-- The subgaussian parameter involves only the last concentration and
the sum of the squared lengths of the infinitesimal rotations. -/
theorem score_subgaussian (hs : 0 ≤ s) (a : ι → ℍ) (ha : ∀ l, (a l).re = 0) :
    (∫ V, generated μ volume K W V * Real.exp (M.conditional μ W hW a V)) ≤
      Real.exp (s * (∑ l, ‖a l‖^2) / 2) * ∫ U, W U ∂μ := by
  refine (integral_mono (integrable_continuous_fun volume ((generated μ volume K W).continuous.mul
    (M.conditional μ W hW a).continuous.rexp)) (integrable_continuous_fun volume
    (M.moment μ W a).continuous) (M.score_exp_le μ W hW a)).trans
    (M.integral_moment_le μ W hs a _ ?_ (fun _ => sq_nonneg _) hW)
  intro l
  rw [norm_add_sq_real, real_inner_comm]
  simp [Quaternion.inner_def, ha]

/-- Chordal displacement in the algebra, with left multiplication. -/
def chord (R : ι → SU2) (l : ι) := quaternion (R l) - 1

omit [SecondCountableTopology X] in
theorem moment_chord (R V : ι → SU2) :
    M.moment μ W (chord R) V = generated μ volume K W (R * V) := by
  rw [moment_apply]
  change _ = ∫ U, W U * K.density (R * V,U) ∂μ
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  rw [mul_assoc, M.formula, M.formula, tilt, Real.exp_sum, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun l _ => ?_
  simp only [rho, weight, ContinuousMap.coe_mk, div_mul_eq_mul_div, ← Real.exp_add, pairing,
    chord, sub_mul, one_mul, inner_sub_left, Pi.mul_apply, quaternion_mul]
  congr 2
  ring

omit [SecondCountableTopology X] in
include hW in
theorem renyi_le_moment {p : ℝ} (hp : 1 ≤ p) (R V : ι → SU2) :
    generated μ volume K W V *
      (generated μ volume K W (R*V) / generated μ volume K W V) ^ p ≤
        M.moment μ W (p • chord R) V := by
  let F : C(X, ℝ) := ⟨_, ((M.source (chord R)).curry V).continuous.rexp⟩
  let Q := (joint volume K W).curry V
  have he : expectation μ Q F =
      generated μ volume K W (R*V) / generated μ volume K W V := by
    rw [← M.moment_chord μ W R V]; rfl
  rw [← he]
  refine (weighted_jensen μ Q F (fun U => joint_pos volume K W hW (V,U))
    isClosed_Ici (fun U => (Real.exp_pos _).le) (Real.continuous_rpow_const
      (show 0 ≤ p by linarith)) (convexOn_rpow hp)).trans ?_
  apply le_of_eq
  rw [moment_apply]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  change W U * K.density (V,U) * Real.exp (tilt s (chord R) V (M.center U)) ^ p = _
  rw [← Real.exp_mul]
  simp only [tilt, sum_mul]
  congr 2
  apply sum_congr rfl
  intro l _
  rw [Pi.smul_apply, smul_mul_assoc, real_inner_smul_left]
  ring

private lemma chord_norm (v : SU2) (p : ℝ) :
    ‖1 + p • (quaternion v - 1)‖^2 = 1 + p * (p-1) * ‖quaternion v - 1‖^2 := by
  rw [norm_add_sq_real, real_inner_smul_right, inner_sub_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, norm_sub_sq_real, norm_quaternion, norm_one,
    real_inner_self_eq_norm_sq, norm_one, real_inner_comm]
  ring

include M hW in
/-- The order-p moment of the likelihood ratio under a translation.
No volume or depth enters the exponent other than the squared
displacement of the translated links. -/
theorem renyi (hs : 0 ≤ s) {p : ℝ} (hp : 1 ≤ p) (R : ι → SU2) :
    (∫ V, generated μ volume K W V *
      (generated μ volume K W (R*V) / generated μ volume K W V) ^ p) ≤
    Real.exp (s * p * (p-1) * (∑ l, ‖quaternion (R l) - 1‖^2) / 2) * ∫ U, W U ∂μ := by
  have hh := (generated μ volume K W).continuous
  have hc : Continuous (fun V => generated μ volume K W V *
      (generated μ volume K W (R*V) / generated μ volume K W V) ^ p) :=
    hh.mul (((hh.comp (continuous_const.mul continuous_id)).div hh
      (fun V => (generated_pos μ volume K W hW V).ne')).rpow_const (fun _ => Or.inr (by linarith)))
  have hb := M.integral_moment_le μ W hs (p • chord R)
    (fun l => p * (p-1) * ‖quaternion (R l) - 1‖^2) (fun l => chord_norm (R l) p)
    (fun _ => mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)) hW
  rw [← mul_sum, ← mul_assoc, ← mul_assoc] at hb
  exact (integral_mono (integrable_continuous_fun volume hc)
    (integrable_continuous_fun volume (M.moment μ W _).continuous)
    (M.renyi_le_moment μ W hW hp R)).trans hb

omit [SecondCountableTopology X] in
theorem log_moment_derivative (V : ι → SU2) (a b : ℝ → ι → ℍ) (ha : a 0 = 0)
    (hd : ∀ t l, HasDerivAt (fun u => a u l) (b t l) t)
    (hc : ∀ l, Continuous (fun t => b t l)) :
    HasDerivAt (fun t => Real.log (M.moment μ W (a t) V))
      (M.conditional μ W hW (b 0) V) 0 := by
  let L (c : ι → ℍ) (U : X) := tilt s c V (M.center U)
  have hl (c : ℝ → ι → ℍ) (h : ∀ l, Continuous (fun t => c t l)) :
      Continuous (fun z : ℝ × X => L (c z.1) z.2) := by
    refine continuous_finsetSum Finset.univ fun l _ => ?_
    have hq : Continuous (fun z : ℝ × X => c z.1 l * quaternion (V l)) :=
      ((h l).comp continuous_fst).mul continuous_const
    have ht : Continuous (fun z : ℝ × X => M.center z.2 l) := (M.cont l).comp continuous_snd
    exact continuous_const.mul (hq.inner ht)
  have hh (t) (U) : HasDerivAt (fun u => L (a u) U) (L (b t) U) t := by
    apply HasDerivAt.fun_sum
    intro l _
    have hi := HasDerivAt.inner ℝ ((hd t l).mul_const (quaternion (V l)))
      (hasDerivAt_const t (M.center U l))
    simpa only [inner_zero_right, zero_add] using hi.const_mul s
  let Q := (joint volume K W).curry V
  let F (t : ℝ) (U : X) := Q U * Real.exp (L (a t) U)
  have hf : Continuous (Function.uncurry F) :=
    (Q.continuous.comp continuous_snd).mul (hl a (fun l =>
      continuous_iff_continuousAt.mpr fun t => (hd t l).continuousAt)).rexp
  have := nonempty_of_isProbabilityMeasure μ
  have hdF := Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous μ F
    (fun t U => F t U * L (b t) U) hf (hf.mul (hl b hc))
    (fun t U => by
      simpa only [F, mul_assoc] using (hh t U).exp.const_mul (Q U)) 0
  have hz (U) : F 0 U = Q U := by simp [F, ha, L, tilt]
  have hw : ∀ U, 0 < Q U := fun U => joint_pos volume K W hW (V,U)
  have hp : (∫ U, F 0 U ∂μ) ≠ 0 := by
    simp_rw [hz]
    exact (partition_pos μ Q hw).ne'
  apply (hdF.log hp).congr_deriv
  simp_rw [hz]
  rfl

/-- Left multiplication by a simultaneous one-parameter subgroup. -/
def motion (a : ι → SU2WilsonCoordinates.Vector) (t : ℝ) (l : ι) : SU2 :=
  expChart (t • a l)

omit [SecondCountableTopology X] in
theorem log_derivative (V : ι → SU2) (a : ι → SU2WilsonCoordinates.Vector) :
    HasDerivAt (fun t => Real.log (generated μ volume K W (motion a t * V)))
      (M.conditional μ W hW (fun l => imaginary (a l)) V) 0 := by
  let b (t : ℝ) (l : ι) := NormedSpace.exp (t • imaginary (a l)) * imaginary (a l)
  have hd : ∀ t l, HasDerivAt (fun u => chord (motion a u) l) (b t l) t := by
    intro t l
    simpa only [chord, motion, quaternion_expChart, map_smul, b] using
      (hasDerivAt_exp_smul_const (imaginary (a l)) t).sub_const 1
  have hc : ∀ l, Continuous (fun t => b t l) := by
    intro l
    exact (contDiff_quaternion_exp.continuous.comp
      (continuous_id.smul continuous_const)).mul continuous_const
  have hb : b 0 = fun l => imaginary (a l) := by ext1 l; simp [b]
  have hh := M.log_moment_derivative μ W hW V (fun t => chord (motion a t)) b
    (by ext1 l; simp [chord, motion]) hd hc
  simp_rw [moment_chord, hb] at hh
  exact hh

include M hW in
theorem log_derivative_subgaussian (hs : 0 ≤ s) (a : ι → SU2WilsonCoordinates.Vector) :
    (∫ V, generated μ volume K W V *
      Real.exp (deriv (fun t => Real.log (generated μ volume K W (motion a t * V))) 0)) ≤
      Real.exp (s * (∑ l, ‖a l‖^2) / 2) * ∫ U, W U ∂μ := by
  simp_rw [(M.log_derivative μ W hW _ a).deriv]
  simpa only [norm_imaginary] using
    M.score_subgaussian μ W hW hs (fun l => imaginary (a l)) (fun l => imaginary_re _)

end Centers

open SU2CenteredBlock CenteredConnectors CenteredWords

variable (β : ℝ) (n : Axis → ℕ) [∀ i, NeZero (n i)]
  (r : Schedule) (k : ℕ)

/-- At every nonempty centered schedule, only the last concentration
enters the bound for log derivatives. -/
theorem evolve_score {s : ℝ} (hs : 0 ≤ s)
    (a : Box n × Axis → SU2WilsonCoordinates.Vector) :
    (∫ V, evolve β n ((k,s)::r) V *
      Real.exp (deriv (fun t => Real.log (evolve β n ((k,s)::r) (Centers.motion a t * V))) 0)) ≤
      Real.exp (s * (∑ l, ‖a l‖^2) / 2) * ∫ V, evolve β n ((k,s)::r) V := by
  have hh := (centered (rectangle k n) s).log_derivative_subgaussian volume
    (evolve β (dilate k n) r) (evolve_pos β _ r) hs a
  rw [← (rectangle k n).partition s] at hh
  exact hh

theorem evolve_renyi {s p : ℝ} (hs : 0 ≤ s) (hp : 1 ≤ p) (R : Field (Box n) SU2) :
    (∫ V, evolve β n ((k,s)::r) V *
      (evolve β n ((k,s)::r) (R*V) / evolve β n ((k,s)::r) V) ^ p) ≤
    Real.exp (s * p * (p-1) * (∑ l, ‖quaternion (R l) - 1‖^2) / 2) *
      ∫ V, evolve β n ((k,s)::r) V := by
  have hh := (centered (rectangle k n) s).renyi volume
    (evolve β (dilate k n) r) (evolve_pos β _ r) hs hp R
  rw [← (rectangle k n).partition s] at hh
  exact hh

end Mettapedia.QuantumTheory.YangMills.WilsonThermalScore
