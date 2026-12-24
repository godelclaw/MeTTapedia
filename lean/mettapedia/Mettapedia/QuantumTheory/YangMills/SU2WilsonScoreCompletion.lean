import Mettapedia.ProbabilityTheory.RelativisticNoise
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedBlock

/-!
# Completing the SU(2) tangent score

Given the center and the sampled link, add an independent normal inverse
Gaussian vector whose time is the radial deficit times the precision.
The conditional Laplace transform then reduces exactly to a translated
output density divided by the original density, times an explicit factor.
The auxiliary vector is part of the observable in this formula.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open MeasureTheory
open scoped Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonScoreCompletion

open Mettapedia.ProbabilityTheory.RelativisticNoise SU2WilsonAveragedKernel
open SU2WilsonCoordinates SU2WilsonBlockPilot

abbrev Test := Fin 3 → ℝ
abbrev Driver := ℝ × Test

def radial (g : ℝ) (h : Test) := Real.sqrt (1 - g^2 * ∑ i, (h i)^2)

private def liftTest (g : ℝ) (h : Test) : ℍ :=
  ⟨radial g h, g*h 2, g*h 1, g*h 0⟩

private theorem unit_lift {g : ℝ} {h : Test} (hh : g^2 * ∑ i, (h i)^2 ≤ 1) :
    ‖liftTest g h‖ = 1 := by
  have e : Quaternion.normSq (liftTest g h) = 1 := by
    have r : radial g h ^ 2 = 1 - g^2 * ∑ i, (h i)^2 :=
      Real.sq_sqrt (sub_nonneg.mpr hh)
    simp only [liftTest, Quaternion.normSq_def', Fin.sum_univ_three] at *
    nlinarith
  rw [Quaternion.normSq_eq_norm_mul_self] at e
  nlinarith [norm_nonneg (liftTest g h)]

/-- Left rotation with prescribed imaginary part in the nonnegative hemisphere. -/
def rotation (g : ℝ) (h : Test) (hh : g^2 * ∑ i, (h i)^2 ≤ 1) : SU2 :=
  sphereHomeomorph.symm ⟨liftTest g h, by simp [unit_lift hh]⟩

private theorem rotation_quaternion (g : ℝ) (h : Test) (hh : g^2 * ∑ i, (h i)^2 ≤ 1) :
    quaternion (rotation g h hh) = liftTest g h :=
  congrArg Subtype.val (sphereHomeomorph.apply_symm_apply _)

/-- Score under multiplication on the left, scaled by g. -/
def score (s g : ℝ) (q : ℍ) (v : SU2) (i : Fin 3) : ℝ :=
  s * g * vectorL (frame 1 v q) i

/-- Elapsed time of the auxiliary process. -/
def deficit (s : ℝ) (q : ℍ) (v : SU2) := s * (1 - pairing v q)

theorem deficit_nonneg {s : ℝ} (hs : 0 ≤ s) {q : ℍ} (hq : ‖q‖ ≤ 1) (v : SU2) :
    0 ≤ deficit s q v :=
  mul_nonneg hs (sub_nonneg.mpr ((le_abs_self _).trans ((abs_pairing_le v q).trans hq)))

def completed (s g : ℝ) (q : ℍ) (v : SU2) (p : Driver) (i : Fin 3) :=
  score s g q v i + noise g (deficit s q v) p i

theorem rotation_score (s g : ℝ) (q : ℍ) (v : SU2) (h : Test)
    (hh : g^2 * ∑ i, (h i)^2 ≤ 1) :
    s * pairing (rotation g h hh * v) q =
      radial g h * (s * pairing v q) + ∑ i, h i * score s g q v i := by
  have eq (w : SU2) : pairing (w * v) q = pairing w (frame 1 v q) := by
    simpa using (pairing_frame 1 v (w * v) q).symm
  have eq' : pairing v q = pairing 1 (frame 1 v q) := by simpa only [one_mul] using eq 1
  rw [eq, eq']
  unfold score
  generalize frame 1 v q = a
  simp only [pairing_eq_re, rotation_quaternion, quaternion_one, liftTest,
    Fin.sum_univ_three, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_one, Quaternion.imI_one,
    Quaternion.imJ_one, Quaternion.imK_one]
  change _ = _ + (h 0 * (s * g * a.imK) + h 1 * (s * g * a.imJ) + h 2 * (s * g * a.imI))
  ring

/-- The extra random vector trades the unobserved scalar component
of the incoming mean for a deterministic factor. -/
theorem link_laplace {s : ℝ} (hs : 0 ≤ s) (g : ℝ) {q : ℍ} (hq : ‖q‖ ≤ 1) (v : SU2)
    (h : Test) (hh : g^2 * ∑ i, (h i)^2 ≤ 1) :
    rho s q v * (∫ p, Real.exp (∑ i, h i * completed s g q v p i)
      ∂driver (Fin 3) (deficit s q v)) =
    Real.exp (s * (1 - radial g h)) * rho s q (rotation g h hh * v) := by
  simp only [completed, mul_add, Finset.sum_add_distrib, Real.exp_add, integral_const_mul]
  rw [noise_mgf h (deficit_nonneg hs hq v) hh]
  change Real.exp (s * pairing v q) / Z s q * (Real.exp _ *
    Real.exp (deficit s q v * (1 - radial g h))) =
    Real.exp _ * (Real.exp (s * pairing (rotation g h hh * v) q) / Z s q)
  rw [rotation_score, div_mul_eq_mul_div, ← mul_div_assoc, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add]
  unfold deficit
  congr 2
  ring

/-- At fixed input, averaging over the output makes the Laplace transform
independent of the input, even when the path mean vanishes. -/
theorem link_forward {s : ℝ} (hs : 0 ≤ s) (g : ℝ) {q : ℍ} (hq : ‖q‖ ≤ 1)
    (h : Test) (hh : g^2 * ∑ i, (h i)^2 ≤ 1) :
    (∫ v : SU2, rho s q v * (∫ p, Real.exp (∑ i, h i * completed s g q v p i)
      ∂driver (Fin 3) (deficit s q v))) = Real.exp (s * (1 - radial g h)) := by
  simp_rw [link_laplace hs g hq _ h hh]
  rw [integral_const_mul, integral_mul_left_eq_self (rho s q), integral_rho, mul_one]

variable {ι : Type*} [Fintype ι]

/-- Joint transform on any finite collection of output links. -/
def laplace (s g : ℝ) (q : ι → ℍ) (v : ι → SU2) (h : ι → Test) :=
  ∫ p : ι → Driver, Real.exp (∑ e, ∑ i, h e i * completed s g (q e) (v e) (p e) i)
    ∂Measure.pi (fun e ↦ driver (Fin 3) (deficit s (q e) (v e)))

def multiplier (s g : ℝ) (h : ι → Test) :=
  Real.exp (∑ e, s * (1 - radial g (h e)))

omit [Fintype ι] in
def translate (g : ℝ) (h : ι → Test) (hh : ∀ e, g^2 * ∑ i, (h e i)^2 ≤ 1)
    (v : ι → SU2) (e : ι) := rotation g (h e) (hh e) * v e

theorem product_laplace {s : ℝ} (hs : 0 ≤ s) (g : ℝ) {q : ι → ℍ}
    (hq : ∀ e, ‖q e‖ ≤ 1) (v : ι → SU2) (h : ι → Test)
    (hh : ∀ e, g^2 * ∑ i, (h e i)^2 ≤ 1) :
    (∏ e, rho s (q e) (v e)) * laplace s g q v h =
    multiplier s g h * ∏ e, rho s (q e) (translate g h hh v e) := by
  unfold laplace multiplier
  rw [Real.exp_sum]
  have er (p : ι → Driver) := Real.exp_sum Finset.univ (fun e ↦ ∑ i, h e i *
    completed s g (q e) (v e) (p e) i)
  simp_rw [er]
  rw [integral_fintype_prod_eq_prod (fun e (p : Driver) ↦
    Real.exp (∑ i, h e i * completed s g (q e) (v e) p i)),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ ↦ link_laplace hs g (hq e) (v e) (h e) (hh e)

theorem product_forward {s : ℝ} (hs : 0 ≤ s) (g : ℝ) {q : ι → ℍ}
    (hq : ∀ e, ‖q e‖ ≤ 1) (h : ι → Test) (hh : ∀ e, g^2 * ∑ i, (h e i)^2 ≤ 1) :
    (∫ v : ι → SU2, (∏ e, rho s (q e) (v e)) * laplace s g q v h) =
    multiplier s g h := by
  simp_rw [product_laplace hs g hq _ h hh]
  unfold translate
  rw [integral_const_mul, volume_pi, integral_fintype_prod_eq_prod
    (μ := fun _ : ι ↦ (volume : Measure SU2))
    (fun e u ↦ rho s (q e) (rotation g (h e) (hh e) * u))]
  simp only [integral_mul_left_eq_self, integral_rho, Finset.prod_const_one, mul_one]

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedPaths
open WilsonBlockElimination SU2WilsonAveragedBlock

/-- At every retained configuration the posterior transform of the completed
scores with a fine observable is determined by two generated densities.
The numerator is allowed to be signed. The formula
allows any strictly positive continuous input weight. -/
theorem marked_conditional_laplace (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (g : ℝ)
    (W : C(SU2WilsonAveragedBlock.Field (doubleIndex n), ℝ)) (hW : ∀ U, 0 < W U)
    (G : C(SU2WilsonAveragedBlock.Field (doubleIndex n), ℝ))
    (V : SU2WilsonAveragedBlock.Field n) (h : Link 4 n → Test)
    (hh : ∀ e, g^2 * ∑ i, (h e i)^2 ≤ 1) :
    (∫ U, laplace s g (mean U) V h * G U ∂conditionalLaw n s W V) =
    multiplier s g h * coarseDensity n s (W * G) (translate g h hh V) / coarseDensity n s W V := by
  let V' := translate g h hh V
  have e (U : SU2WilsonAveragedBlock.Field (doubleIndex n)) :
      density n s (V,U) * laplace s g (mean U) V h =
      multiplier s g h * density n s (V',U) :=
    product_laplace hs g (norm_mean_le U) V h hh
  let F : C(SU2WilsonAveragedBlock.Field (doubleIndex n), ℝ) :=
    ⟨fun U ↦ laplace s g (mean U) V h, by
      have he : (fun U ↦ laplace s g (mean U) V h) =
          fun U ↦ multiplier s g h * density n s (V',U) / density n s (V,U) := by
        funext U
        rw [eq_div_iff (density_pos _ _ _).ne', mul_comm]
        exact e U
      rw [he]
      exact (continuous_const.mul
        ((density n s).continuous.comp (continuous_const.prodMk continuous_id))).div
        ((density n s).continuous.comp (continuous_const.prodMk continuous_id))
        fun _ ↦ (density_pos _ _ _).ne'⟩
  change (∫ U, (F * G) U ∂conditionalLaw n s W V) = _
  rw [conditionalLaw, integral_normalizedLaw _ _
    (fun U ↦ WilsonKernelTransport.joint_pos volume (kernel n s) W hW (V,U))]
  change (∫ U, W U * density n s (V,U) * (laplace s g (mean U) V h * G U)) /
      coarseDensity n s W V =
    multiplier s g h * (∫ U, W U * G U * density n s (V',U)) / _
  rw [← integral_const_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [← mul_assoc, mul_assoc (W U) (density n s (V,U)), e]
  ring

/-- No earlier law is needed to reconstruct the unmarked transform. -/
theorem conditional_laplace (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (g : ℝ)
    (W : C(SU2WilsonAveragedBlock.Field (doubleIndex n), ℝ)) (hW : ∀ U, 0 < W U)
    (V : SU2WilsonAveragedBlock.Field n) (h : Link 4 n → Test)
    (hh : ∀ e, g^2 * ∑ i, (h e i)^2 ≤ 1) :
    (∫ U, laplace s g (mean U) V h ∂conditionalLaw n s W V) =
    multiplier s g h * coarseDensity n s W (translate g h hh V) / coarseDensity n s W V := by
  simpa only [ContinuousMap.one_apply, mul_one] using
    marked_conditional_laplace n hs g W hW 1 V h hh

end Mettapedia.QuantumTheory.YangMills.SU2WilsonScoreCompletion
