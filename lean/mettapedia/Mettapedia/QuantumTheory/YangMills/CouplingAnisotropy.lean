import Mettapedia.QuantumTheory.YangMills.CouplingStability
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Module

/-!
# Response of six plaquette coefficients under a decreasing schedule

The complementary pairs of planes in dimension four give an isometry of
the six-component space. We use it to bound the linearized kinetic drift
and the accumulation of errors in its scalar and centered parts. The
calculation of the coefficients from the Wilson determinant is separate.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.QuantumTheory.YangMills.CouplingDrift

open Finset

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (σ : Equiv.Perm ι)

/-- Divide by six on the set of unordered coordinate planes. -/
def scalarPart (f : ι → E) : E := (1 / 6 : ℝ) • ∑ i, f i

def anisotropy (f : ι → E) (i : ι) : E := f i - scalarPart f

/-- The diagonal entry is 23/22, the complementary plane has 1/22 and
the four planes sharing an axis each have -3/11. -/
def planeResponse (f : ι → E) (i : ι) : E :=
  (29 / 22 : ℝ) • f i + (7 / 22 : ℝ) • f (σ i) - (3 / 11 : ℝ) • ∑ j, f j

lemma planeResponse_eq (f : ι → E) (i : ι) :
    planeResponse σ f i = (29 / 22 : ℝ) • anisotropy f i +
        (7 / 22 : ℝ) • anisotropy f (σ i) := by
  unfold planeResponse anisotropy scalarPart
  module

lemma response_of_even (f : ι → E) (hs : ∀ i, anisotropy f (σ i) = anisotropy f i) :
    planeResponse σ f = (18 / 11 : ℝ) • anisotropy f := by
  ext i
  rw [planeResponse_eq, hs, Pi.smul_apply]
  module

lemma response_of_odd (f : ι → E) (hs : ∀ i, anisotropy f (σ i) = -anisotropy f i) :
    planeResponse σ f = anisotropy f := by
  ext i
  rw [planeResponse_eq, hs]
  module

variable (hι : Fintype.card ι = 6)
include hι

lemma scalarPart_le (f : ι → E) : ‖scalarPart f‖ ≤ ‖f‖ := by
  rw [scalarPart, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
  have he := (norm_sum_le (univ : Finset ι) f).trans <|
    sum_le_sum (fun i _ => norm_le_pi_norm f i)
  rw [sum_const, card_univ, hι, nsmul_eq_mul] at he
  norm_num at he
  linarith

lemma planeResponse_sum (f : ι → E) : ∑ i, planeResponse σ f i = 0 := by
  simp only [planeResponse, sum_sub_distrib, sum_add_distrib, ← smul_sum,
    Equiv.sum_comp σ f, sum_const, card_univ, hι]
  rw [show (6 : ℕ) • (∑ j, f j) =
    (6 : ℝ) • (∑ j, f j) by norm_cast]
  module

lemma scalarPart_step (f g : ι → E) (t : ℝ) (s : E) :
    scalarPart (fun i => f i - t • planeResponse σ f i + s + g i) =
      scalarPart f + s + scalarPart g := by
  simp only [scalarPart, sum_add_distrib, sum_sub_distrib, ← smul_sum,
    planeResponse_sum σ hι, smul_zero, sub_zero, sum_const, card_univ, hι]
  rw [show (6 : ℕ) • s = (6 : ℝ) • s by norm_cast]
  module

lemma anisotropy_step (f g : ι → E) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (s : E) :
    ‖anisotropy (fun i => f i - t • planeResponse σ f i + s + g i)‖ ≤
      (1-t) * ‖anisotropy f‖ + 2 * ‖g‖ := by
  have ht0 : 0 ≤ 1 - t := by linarith
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  have he : anisotropy (fun i => f i - t • planeResponse σ f i + s + g i) i =
      (1 - 29 / 22 * t) • anisotropy f i - (7 / 22 * t) • anisotropy f (σ i) +
        (g i - scalarPart g) := by
    rw [anisotropy, scalarPart_step σ hι, planeResponse_eq]
    unfold anisotropy
    module
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (show 0 ≤ 1 - 29 / 22 * t by linarith),
    Real.norm_of_nonneg (show 0 ≤ 7 / 22 * t by linarith)]
  have h₀ := mul_le_mul_of_nonneg_left (norm_le_pi_norm (anisotropy f) i)
    (show 0 ≤ 1 - 29 / 22 * t by linarith)
  have h₁ := mul_le_mul_of_nonneg_left (norm_le_pi_norm (anisotropy f) (σ i))
    (show 0 ≤ 7 / 22 * t by linarith)
  linarith [norm_le_pi_norm g i, scalarPart_le hι g]

omit hι in
theorem sqrt_schedule {x y d : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hd : 0 ≤ d) (hu : 2 * d ≤ x) (h : x-y ≤ 3 * d / 2) :
    (1 - d / x) * Real.sqrt x ≤ Real.sqrt y := by
  have ht := (div_le_iff₀ hx).mpr (show d ≤ 1 / 2 * x by linarith)
  have he : (1 - d / x) ^ 2 ≤ 1 - 3 / 2 * (d / x) := by
    nlinarith [mul_nonneg (div_nonneg hd hx.le) (sub_nonneg.mpr ht)]
  have he' : ((1 - d / x) * Real.sqrt x) ^ 2 ≤ y := by
    rw [mul_pow, Real.sq_sqrt hx.le]
    refine (mul_le_mul_of_nonneg_right he hx.le).trans ?_
    rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hx.ne']
    linarith
  nlinarith [Real.sqrt_nonneg y, Real.sq_sqrt hy.le]

/-- At each step the drift is applied to the full input, with a common shift
and an arbitrary six-component error. The scalar shift may vary with the step.
The estimate uses the maximum over planes and allows complex components. -/
theorem plane_iteration {n : ℕ} (f g : ℕ → ι → E) (s : ℕ → E)
    {B : ℕ → ℝ} {d : ℝ} (hd : 0 ≤ d) (hb : ∀ i ≤ n, 0 < B i)
    (hu : ∀ i < n, 2 * d ≤ B i) (h : ∀ i < n, B i - B (i+1) ≤ 3 * d / 2)
    (hs : ∀ i < n, ∀ j, f (i+1) j =
      f i j - (d / B i) • planeResponse σ (f i) j + s i + g i j) :
    scalarPart (f n) = scalarPart (f 0) + ∑ i ∈ range n, (s i + scalarPart (g i)) ∧
    ‖anisotropy (f n)‖ ≤
      Real.sqrt (B n) / Real.sqrt (B 0) * ‖anisotropy (f 0)‖ +
      2 * ∑ i ∈ range n, ‖g i‖ := by
  induction n with
  | zero =>
    rw [div_self (Real.sqrt_pos.mpr (hb _ le_rfl)).ne']
    simp
  | succ n ih =>
    obtain ⟨hl, hr⟩ := ih (fun i hi => hb i (by omega))
      (fun i hi => hu i (by omega)) (fun i hi => h i (by omega))
      (fun i hi => hs i (by omega))
    have hx := hb n (by omega)
    have hy := hb (n+1) le_rfl
    have hu' := hu n (by omega)
    have ht : 0 ≤ d / B n := div_nonneg hd hx.le
    have ht' : d / B n ≤ 1/2 := (div_le_iff₀ hx).mpr (by linarith)
    have ht₀ : 0 ≤ 1 - d / B n := by linarith
    have he := sqrt_schedule hx hy hd hu' (h n (by omega))
    have he' : (1 - d / B n) * (Real.sqrt (B n) / Real.sqrt (B 0)) ≤
        Real.sqrt (B (n+1)) / Real.sqrt (B 0) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right he (Real.sqrt_nonneg _)
    rw [show f (n+1) = fun j =>
        f n j - (d / B n) • planeResponse σ (f n) j + s n + g n j from
        funext (hs n (by omega)), sum_range_succ, sum_range_succ]
    constructor
    · rw [scalarPart_step σ hι, hl]
      abel
    · refine (anisotropy_step σ hι (f n) (g n) ht ht' (s n)).trans ?_
      refine (add_le_add_left (mul_le_mul_of_nonneg_left hr ht₀) _).trans ?_
      rw [mul_add, ← mul_assoc, mul_add (2 : ℝ), add_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right he' (norm_nonneg _))
        (add_le_add_left (mul_le_of_le_one_left (by positivity) (by linarith : 1 - d / B n ≤ 1)) _)

end Mettapedia.QuantumTheory.YangMills.CouplingDrift
