import Mettapedia.QuantumTheory.YangMills.CenteredStarComparison
import Mettapedia.QuantumTheory.YangMills.SU2HaarCap

/-!
# Posterior estimates by replacement in a Haar patch

Normalize the Wilson density with eight actual link kernels.
For any prescribed observation one may orient a different comparison
field at every point of the event. Only the local cost and the eight
means in its neighborhood enter the hypothesis.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical Quaternion RealInnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths.Lift

open CenteredConnectors CenteredWords
open WilsonPathDispersion (Letter)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates

open MeasureTheory
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open SU2WilsonAveragedKernel (continuous_rho)
open CenteredTileBound (gap)

variable {ι : Type} [Fintype ι] {z B g : ℝ} {k : ℕ}

def ball (z : ℝ) (x y : ι → SU2) := ∀ i, gap (y i) (x i) ≤ z

theorem point_to_integral (hz : 0 < z) (hu : z ≤ 1) {F : (ι → SU2) → ℝ}
    (hi : Integrable F volume) (hF : ∀ u, 0 ≤ F u)
    {x w : ι → SU2} {c : ℝ} (hc : ∀ y, ball z w y → F x ≤ Real.exp c * F y) :
    F x ≤ Real.exp (c + Fintype.card ι * Real.log (96/z^3)) * ∫ u, F u := by
  have hh (y : ι → SU2) (hy : ∀ i, gap (y i) (w i) ≤ z) :
      F x / Real.exp c ≤ F y := by
    rw [div_le_iff₀ (Real.exp_pos _),mul_comm]
    exact hc y hy
  have he := SU2HaarCap.integral_lower hz hu w hi hF
    (div_nonneg (hF x) (Real.exp_pos c).le) hh
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by positivity),mul_assoc,
    ← div_le_iff₀' (Real.exp_pos c),← div_le_iff₀' (by positivity)]
  simpa only [div_eq_mul_inv,← inv_pow,mul_inv_rev,inv_inv,mul_comm] using he

variable (B : ℝ) (v : Letter → SU2)
    (S : (ι → SU2) → ℝ) (M : (ι → SU2) → Letter → ℍ)

def joint (x : ι → SU2) := density B (S x) v (M x)

omit [Fintype ι] in
theorem joint_pos (x : ι → SU2) : 0 < joint B v S M x := density_pos ..

omit [Fintype ι] in
theorem joint_continuous (hs : Continuous S) (hm : Continuous M) :
    Continuous (joint B v S M) := by
  unfold joint density
  apply Continuous.mul (continuous_const.mul hs).rexp
  apply continuous_finsetProd
  intro l _
  exact continuous_rho.comp (f := fun x => ((4*B,M x l),v l))
    ((continuous_const.prodMk ((continuous_apply l).comp hm)).prodMk continuous_const)

def allowance (m : ℕ) (z g : ℝ) := penalty B - B*g + m * Real.log (96/z^3)

def posterior (f : (ι → SU2) → ℝ) :=
  (∫ x, joint B v S M x * f x) / ∫ x, joint B v S M x

variable {B v S M}

theorem tested (hz : 0 < z) (hu : z ≤ 1) (hs : Continuous S) (hm : Continuous M)
    {f : (ι → SU2) → ℝ} (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1)
    (hc : ∀ x, 0 < f x → ∃ w, ∀ y, ball z w y →
      joint B v S M x ≤ Real.exp (penalty B - B*g) * joint B v S M y) :
    posterior B v S M f ≤ Real.exp (allowance B (Fintype.card ι) z g) := by
  have hi := integrable_continuous_fun volume (joint_continuous B v S M hs hm)
  have he : 0 < ∫ x, joint B v S M x :=
    integral_pos_of_integrable_nonneg_nonzero (x := 1) (joint_continuous B v S M hs hm)
      hi (fun x => (joint_pos ..).le) (joint_pos ..).ne'
  rw [posterior,div_le_iff₀ he]
  have ht : Integrable (fun x => joint B v S M x * f x) volume := by
    refine hi.mono (((joint_continuous B v S M hs hm).measurable.mul hf).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    dsimp
    rw [abs_mul,abs_of_nonneg (h₀ x)]
    exact mul_le_of_le_one_right (abs_nonneg _) (h₁ x)
  refine le_trans (integral_mono ht
    (integrable_const (Real.exp (allowance B (Fintype.card ι) z g) * ∫ x, joint B v S M x))
      (fun x => ?_)) (by simp)
  rcases le_or_gt (f x) 0 with hx|hx
  · exact (mul_nonpos_of_nonneg_of_nonpos (joint_pos ..).le hx).trans (by positivity)
  obtain ⟨w,hw⟩ := hc x hx
  exact (mul_le_of_le_one_right (joint_pos ..).le (h₁ x)).trans
    (point_to_integral hz hu hi (fun x => (joint_pos ..).le) hw)


variable {f : (ι → SU2) → ℝ} {e e' α σ P : ℝ}

/-- The comparator geometry is specified before the observation.
The choice of orientation inside that geometry can depend on the observation. -/
theorem aligned_test (hk : 1 ≤ k) (hb : 0 ≤ B) (hz : 0 < z) (hu : z ≤ 1)
    (hs : Continuous S) (hm : Continuous M) (hM : ∀ x l, ‖M x l‖ ≤ 1)
    (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1)
    (hn : ∀ x, 0 < f x → 24-α ≤ S x ∧
      ∃ u, ∀ l, ‖radial u (amp k)⁻¹ l - M x l‖ ≤ e)
    (hc : ∀ a, Orthogonal a → ∃ w, ∀ y, ball z w y →
      S y ≤ liftEnergy+σ ∧ ∀ l, ‖M y l - radial a (liftRadius k) l‖ ≤ e')
    (v : Letter → SU2) :
    posterior B v S M f ≤ Real.exp (allowance B (Fintype.card ι) z
      (24-(liftEnergy+16*liftRadius k)-(α+σ)-64*(e+e'))) := by
  obtain ⟨a,ha,ho⟩ := orientation v
  obtain ⟨w,hw⟩ := hc a ha
  apply tested hz hu hs hm hf h₀ h₁
  intro x hx
  obtain ⟨hx',u,ht⟩ := hn x hx
  refine ⟨w,fun y hy => ?_⟩
  obtain ⟨hy',hh⟩ := hw y hy
  exact aligned hk hb ho (hM x) ht hh (by linarith)

theorem high_test (hb : 0 ≤ B) (hz : 0 < z) (hu : z ≤ 1)
    (hs : Continuous S) (hm : Continuous M) (hM : ∀ x l, ‖M x l‖ ≤ 1)
    (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1)
    (hn : ∀ x, 0 < f x → P ≤ S x)
    (hc : ∀ a, Orthogonal a → ∃ w, ∀ y, ball z w y →
      S y ≤ liftEnergy+σ ∧ ∀ l, ‖M y l - radial a (liftRadius k) l‖ ≤ e')
    (v : Letter → SU2) :
    posterior B v S M f ≤ Real.exp (allowance B (Fintype.card ι) z
      (P-σ-(liftEnergy+32*liftRadius k)-64*e')) := by
  obtain ⟨a,ha,ho⟩ := orientation v
  obtain ⟨w,hw⟩ := hc a ha
  apply tested hz hu hs hm hf h₀ h₁
  intro x hx
  refine ⟨w,fun y hy => ?_⟩
  obtain ⟨hy',hh⟩ := hw y hy
  exact arbitrary k hb ho (hM x) hh (by linarith [hn x hx])

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths.Lift
