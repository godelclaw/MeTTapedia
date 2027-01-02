import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedKernel
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizerExtraction

/-!
# Gauge-invariant completion of cycle quadratic forms

A quadratic form in based cycle tangents has a globally smooth completion
using the quaternion chords of the ordered cycle holonomies. The completion
is a finite linear combination of actual Wilson loop potentials, including
the ordered relative loops. It reproduces the prescribed quadratic form at
the identity. Its diagonal entries give the Wilson potential exactly, at
every group field.

General cross terms use loops based at the same vertex. The centering
matrix also permits open paths with common endpoints, and includes the
leading interaction of the actual sixteen-path Haar normalizer. No
smallness or preservation by integration is inferred for generated kinetic
coefficients. Such properties must be proved for the actual coefficients.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Finset
open scoped Quaternion InnerProductSpace ContDiff

namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticCompletion
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonBlockIntegration

variable {ι : Type*} [Fintype ι]

def chord (u : SU2) : ℍ := quaternion u - 1

@[simp] lemma chord_one : chord 1 = 0 := by simp [chord]

@[fun_prop] lemma continuous_chord : Continuous chord := by
  exact continuous_quaternion.sub continuous_const

/-- The exact ordered relative loop is `u * v⁻¹`. -/
lemma inner_chord (u v : SU2) :
    ⟪chord u, chord v⟫_ℝ = potential u + potential v - potential (u * v⁻¹) := by
  have hv : star (quaternion v) = quaternion v⁻¹ := by
    rw [quaternion_inv, Quaternion.inv_def, normSq_quaternion]
    simp
  have hvr : (quaternion v⁻¹).re = (quaternion v).re := by
    rw [←hv, Quaternion.re_star]
  simp only [chord, inner_sub_left, inner_sub_right, Quaternion.inner_def,
    star_one, mul_one, one_mul, Quaternion.re_one]
  rw [hv, ← quaternion_mul]
  simp only [Thermal.potential_eq, scalar_eq_quaternion_re, hvr]
  ring

def quadratic (C : ι → ι → ℝ) (v : ι → ℍ) : ℝ :=
  (1/2 : ℝ) * ∑ i, ∑ j, C i j * ⟪v i, v j⟫_ℝ

@[fun_prop] lemma contDiff_quadratic (C : ι → ι → ℝ) : ContDiff ℝ ω (quadratic C) := by
  unfold quadratic
  apply ContDiff.mul contDiff_const
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact contDiff_const.mul (ContDiff.inner ℝ (contDiff_apply ℝ (fun _ => ℍ) i) (contDiff_apply ℝ (fun _ => ℍ) j))

/-- No logarithm or polar projection is used in the nonlinear completion. -/
def completion (C : ι → ι → ℝ) (u : ι → SU2) : ℝ := quadratic C (fun i => chord (u i))

@[simp] lemma completion_one (C : ι → ι → ℝ) : completion C (fun _ => 1) = 0 := by
  simp [completion, quadratic]

lemma completion_eq_wilson_loops (C : ι → ι → ℝ) (u : ι → SU2) :
    completion C u = (1/2 : ℝ) * ∑ i, ∑ j,
      C i j * (potential (u i) + potential (u j) - potential (u i * (u j)⁻¹)) := by
  simp only [completion, quadratic, inner_chord]

lemma conjugate_chord (g u : SU2) :
    chord (g * u * g⁻¹) = frame g g (chord u) := by
  have hg : quaternion g * quaternion g⁻¹ = 1 := by
    rw [← quaternion_mul, mul_inv_cancel, quaternion_one]
  rw [chord, frame_apply, chord, mul_sub, sub_mul]
  simp only [mul_one, quaternion_mul, hg]

lemma completion_conjugate (C : ι → ι → ℝ) (g : SU2) (u : ι → SU2) :
    completion C (fun i => g * u i * g⁻¹) = completion C u := by
  simp only [completion, quadratic, conjugate_chord, (frame g g).inner_map_map]

/-- Gauge covariance of based loops is the precise hypothesis for cross terms. -/
lemma completion_gauge {X G : Type*} (act : G → X → X) (base : G → SU2)
    (h : ι → X → SU2)
    (hh : ∀ g x i, h i (act g x) = base g * h i x * (base g)⁻¹)
    (C : ι → ι → ℝ) (g : G) (x : X) :
    completion C (fun i => h i (act g x)) = completion C (fun i => h i x) := by
  simp only [hh]
  exact completion_conjugate C (base g) (fun i => h i x)

@[fun_prop] lemma continuous_completion (C : ι → ι → ℝ) : Continuous (completion C) := by
  unfold completion quadratic
  fun_prop

lemma completion_diagonal [DecidableEq ι] (a : ι → ℝ) (u : ι → SU2) :
    completion (fun i j => if i=j then a i else 0) u = ∑ i, a i * potential (u i) := by
  rw [completion_eq_wilson_loops]
  have hi (i : ι) : (∑ j, (if i=j then a i else 0) *
      (potential (u i)+potential (u j)-potential (u i*(u j)⁻¹))) =
        a i * (2*potential (u i)) := by
    simp [Thermal.potential_eq, scalar_one, two_mul]
  simp_rw [hi]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

lemma completion_sub (C D : ι → ι → ℝ) (u : ι → SU2) :
    completion (fun i j => C i j-D i j) u = completion C u-completion D u := by
  unfold completion quadratic
  simp_rw [sub_mul, sum_sub_distrib]
  ring

/-- A centering matrix annihilates the constant path direction. -/
def centeringCoefficient [DecidableEq ι] (b : ℝ) (i j : ι) : ℝ :=
  (if i=j then (Fintype.card ι:ℝ)*b else 0)-b

lemma completion_centering [DecidableEq ι] (b : ℝ) (u : ι → SU2) :
    completion (centeringCoefficient b) u =
      (b/2) * ∑ i, ∑ j, potential (u i*(u j)⁻¹) := by
  have hc : completion (fun _ _ : ι => b) u =
      (Fintype.card ι:ℝ)*b*(∑ i, potential (u i))-
        (b/2)*(∑ i,∑ j,potential (u i*(u j)⁻¹)) := by
    rw [completion_eq_wilson_loops]
    simp_rw [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    simp_rw [←mul_sum, ←mul_assoc]
    ring
  change completion (fun i j => (if i=j then (Fintype.card ι:ℝ)*b else 0)-b) u=_
  rw [completion_sub, completion_diagonal, hc, ←mul_sum]
  ring

lemma completion_centering_nonneg [DecidableEq ι] {b : ℝ} (hb : 0≤b) (u : ι → SU2) :
    0≤completion (centeringCoefficient b) u := by
  rw [completion_centering]
  exact mul_nonneg (div_nonneg hb (by norm_num))
    (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => (potential_bounds _).1)))

/-- Centered cross terms permit the two independent endpoint gauge frames
of actual common-endpoint open paths. -/
lemma completion_centering_frame [DecidableEq ι] (b : ℝ) (g h : SU2) (u : ι → SU2) :
    completion (centeringCoefficient b) (fun i => g*u i*h⁻¹)=
      completion (centeringCoefficient b) u := by
  rw [completion_centering, completion_centering]
  refine congrArg (fun x : ℝ => b/2 * x) ?_
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have he : (g*u i*h⁻¹)*(g*u j*h⁻¹)⁻¹=g*(u i*(u j)⁻¹)*g⁻¹ := by group
  rw [he]
  exact (specialUnitaryWilsonPotential (Fin 2)).conjugation_invariant _ _

/-- The leading interaction of the actual sixteen-path normalizer is
exactly a member of this completed kinetic sector, at every fine field. -/
lemma completion_actual_normalizer {n : ℕ}
    (U : SU2WilsonAveragedBlock.Field (WilsonDyadicGeometry.doubleIndex n))
    (l : StrongCouplingCrossing.Link 4 n) :
    completion (centeringCoefficient (ι:=MaxwellAveragedBlock.Cell 4) (3/512:ℝ))
      (fun b => SU2WilsonAveragedPaths.path U l b) =
        SU2WilsonAveragedNormalizerExtraction.leading (SU2WilsonAveragedPaths.mean U l) := by
  rw [completion_centering, SU2WilsonAveragedNormalizerExtraction.leading_mean_eq_loop_sum]
  norm_num

lemma abs_completion_le (C : ι → ι → ℝ) (u : ι → SU2) :
    |completion C u| ≤ (1/2 : ℝ) * ∑ i, ∑ j, |C i j| * ‖chord (u i)‖ * ‖chord (u j)‖ := by
  unfold completion quadratic
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)

lemma abs_inner_chord_le (u v : SU2) :
    |⟪chord u, chord v⟫_ℝ| ≤ potential u + potential v := by
  apply (abs_real_inner_le_norm _ _).trans
  have hu := norm_quaternion_sub_one_sq u
  have hv := norm_quaternion_sub_one_sq v
  change ‖chord u‖^2=2*potential u at hu
  change ‖chord v‖^2=2*potential v at hv
  nlinarith [sq_nonneg (‖chord u‖-‖chord v‖)]

/-- A global action majorant, valid beyond any small-field chart. -/
lemma abs_completion_le_action (C : ι → ι → ℝ) (u : ι → SU2) :
    |completion C u| ≤ (1/2 : ℝ) * ∑ i, ∑ j,
      |C i j| * (potential (u i)+potential (u j)) := by
  unfold completion quadratic
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_inner_chord_le _ _) (abs_nonneg _)

private lemma inner_components (q r : ℍ) :
    ⟪q,r⟫_ℝ=q.re*r.re+q.imI*r.imI+q.imJ*r.imJ+q.imK*r.imK := by
  simp [Quaternion.inner_def, Quaternion.re_mul]

/-- Positivity of the whole cycle coefficient matrix gives a nonnegative
nonlinear completion. Positivity of individual entries is not required. -/
lemma quadratic_nonneg (C : ι → ι → ℝ)
    (hC : ∀ a : ι → ℝ, 0 ≤ ∑ i, ∑ j, C i j * (a i*a j)) (v : ι → ℍ) :
    0 ≤ quadratic C v := by
  have h0 := hC (fun i => (v i).re)
  have h1 := hC (fun i => (v i).imI)
  have h2 := hC (fun i => (v i).imJ)
  have h3 := hC (fun i => (v i).imK)
  unfold quadratic
  apply mul_nonneg (by norm_num)
  simp_rw [inner_components, mul_add, sum_add_distrib]
  exact add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h3

lemma completion_nonneg (C : ι → ι → ℝ)
    (hC : ∀ a : ι → ℝ, 0 ≤ ∑ i, ∑ j, C i j * (a i*a j)) (u : ι → SU2) :
    0 ≤ completion C u := quadratic_nonneg C hC _

/-- The completion does not require fields beyond the supplied loop supports. -/
lemma completion_dependsOn {X E : Type*} [DecidableEq X]
    (S : ι → Finset X) (h : ι → (X → E) → SU2)
    (hh : ∀ i U V, (∀ x∈S i, U x=V x) → h i U=h i V)
    (C : ι → ι → ℝ) :
    WilsonLocalResponse.DependsOn (univ.biUnion S) (fun U => completion C (fun i => h i U)) := by
  intro U V hUV
  apply congrArg (completion C)
  funext i
  exact hh i U V (fun x hx => hUV x (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩))

/-- Actual Wilson starting data, with its original quadratic normalization.
Different plaquettes can have different base vertices because this matrix is diagonal. -/
lemma completion_wilson (n : ℕ) (β : ℝ)
    (U : StrongCouplingCrossing.Link 4 n → SU2) :
    completion (fun p q : StrongCouplingCrossing.Plaquette 4 n => if p=q then β else 0)
      (fun p => StrongCouplingCrossing.holonomy (fun i => U (StrongCouplingCrossing.linkAt p i))) =
        β * SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  rw [completion_diagonal, SU2WilsonAssembly.ScaleTwo.totalAction_apply, mul_sum]

section Curves
variable (C : ι → ι → ℝ) (q : ι → ℝ → ℍ)

def profile (t : ℝ) : ℝ := quadratic C (fun i => q i t - 1)

/-- The full first response retains both ordered factors. -/
lemma hasDerivAt_profile (hq : ∀ i, Differentiable ℝ (q i)) (t : ℝ) :
    HasDerivAt (profile C q)
      ((1/2 : ℝ) * ∑ i, ∑ j, C i j *
        (⟪q i t-1, deriv (q j) t⟫_ℝ + ⟪deriv (q i) t, q j t-1⟫_ℝ)) t := by
  unfold profile quadratic
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  exact (HasDerivAt.inner ℝ ((hq i t).hasDerivAt.sub_const 1)
    ((hq j t).hasDerivAt.sub_const 1)).const_mul _

lemma hasDerivAt_deriv_profile (hq : ∀ i, Differentiable ℝ (q i))
    (a : ι → ℍ) (hqq : ∀ i, HasDerivAt (deriv (q i)) (a i) 0) :
    HasDerivAt (deriv (profile C q))
      ((1/2 : ℝ) * ∑ i, ∑ j, C i j *
        ((⟪q i 0-1, a j⟫_ℝ + ⟪deriv (q i) 0, deriv (q j) 0⟫_ℝ) +
          (⟪deriv (q i) 0, deriv (q j) 0⟫_ℝ + ⟪a i, q j 0-1⟫_ℝ))) 0 := by
  have he := funext (fun t => (hasDerivAt_profile C q hq t).deriv)
  rw [he]
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  exact ((HasDerivAt.inner ℝ ((hq i 0).hasDerivAt.sub_const 1) (hqq j)).add
    (HasDerivAt.inner ℝ (hqq i) ((hq j 0).hasDerivAt.sub_const 1))).const_mul _

lemma hasDerivAt_profile_flat (hq : ∀ i, Differentiable ℝ (q i))
    (h0 : ∀ i, q i 0=1) : HasDerivAt (profile C q) 0 0 := by
  simpa only [h0, sub_self, inner_zero_right, inner_zero_left, add_zero,
    mul_zero, sum_const_zero] using hasDerivAt_profile C q hq 0

/-- The second tangent depends only on first cycle tangents. All cycle
acceleration contacts vanish at identity because both chords vanish. -/
lemma hasDerivAt_deriv_profile_flat (hq : ∀ i, Differentiable ℝ (q i))
    (h0 : ∀ i, q i 0=1) (a : ι → ℍ)
    (hqq : ∀ i, HasDerivAt (deriv (q i)) (a i) 0) :
    HasDerivAt (deriv (profile C q))
      (∑ i, ∑ j, C i j * ⟪deriv (q i) 0, deriv (q j) 0⟫_ℝ) 0 := by
  convert hasDerivAt_deriv_profile C q hq a hqq using 1
  simp only [h0, sub_self, inner_zero_right, inner_zero_left, zero_add, add_zero]
  simp_rw [mul_add, sum_add_distrib]
  ring

end Curves

section Extraction
variable (C : ι → ι → ℝ) (q : ι → ℝ → ℍ)

/-- Subtracting the completed kinetic interaction removes the matched
quadratic response as a genuine second derivative. It supplies no estimate
on higher responses or on the integrated remainder. -/
lemma hasDerivAt_deriv_remainder (hq : ∀ i, Differentiable ℝ (q i))
    (h0 : ∀ i, q i 0=1) (a : ι → ℍ)
    (hqq : ∀ i, HasDerivAt (deriv (q i)) (a i) 0)
    (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hff : HasDerivAt (deriv f)
      (∑ i, ∑ j, C i j * ⟪deriv (q i) 0, deriv (q j) 0⟫_ℝ) 0) :
    HasDerivAt (deriv (fun t => f t-f 0-profile C q t)) 0 0 := by
  have he : deriv (fun t => f t-f 0-profile C q t)=
      (fun t => deriv f t-deriv (profile C q) t) := by
    funext t
    exact (((hf t).hasDerivAt.sub_const (f 0)).sub
      (hasDerivAt_profile C q hq t).differentiableAt.hasDerivAt).deriv
  rw [he]
  convert! hff.sub (hasDerivAt_deriv_profile_flat C q hq h0 a hqq) using 1
  simp only [sub_self]

end Extraction

/-- Actual SU(2) exponential curves reproduce the original Pauli-tangent
quadratic form. The Taylor coefficient is one half of this second derivative. -/
lemma hasDerivAt_deriv_completion_exp (C : ι → ι → ℝ) (A : ι → Vector) :
    HasDerivAt (deriv (fun t : ℝ => completion C (fun i => expChart (t • A i))))
      (∑ i, ∑ j, C i j * ⟪imaginary (A i), imaginary (A j)⟫_ℝ) 0 := by
  let q : ι → ℝ → ℍ := fun i t => NormedSpace.exp (t • imaginary (A i))
  have hq (i : ι) : Differentiable ℝ (q i) :=
    fun t => (hasDerivAt_exp_smul_const (imaginary (A i)) t).differentiableAt
  have h0 (i : ι) : q i 0=1 := by simp [q]
  have hd (i : ι) : deriv (q i) 0=imaginary (A i) := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      (hasDerivAt_exp_smul_const (imaginary (A i)) (0:ℝ)).deriv
  have hqq (i : ι) : HasDerivAt (deriv (q i)) (imaginary (A i)*imaginary (A i)) 0 := by
    have he : deriv (q i)=(fun t => q i t*imaginary (A i)) :=
      funext (fun t => (hasDerivAt_exp_smul_const (imaginary (A i)) t).deriv)
    rw [he]
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      (hasDerivAt_exp_smul_const (imaginary (A i)) (0:ℝ)).mul_const (imaginary (A i))
  have he : (fun t : ℝ => completion C (fun i => expChart (t • A i)))=profile C q := by
    funext t
    simp only [completion, chord, profile, quaternion_expChart, map_smul, q]
  rw [he]
  simpa only [hd] using hasDerivAt_deriv_profile_flat C q hq h0 _ hqq

/-- The retained one-cycle interaction is nontrivial, with exactly the
Wilson second derivative rather than an adjustable observable scaling. -/
lemma completion_single_second (β : ℝ) (A : Vector) :
    deriv (deriv (fun t : ℝ => completion (fun _ _ : Unit => β)
      (fun _ => expChart (t • A)))) 0 = β * ‖A‖^2 := by
  simpa only [univ_unique, sum_singleton, real_inner_self_eq_norm_sq, norm_imaginary] using
    (hasDerivAt_deriv_completion_exp (fun _ _ : Unit => β) (fun _ => A)).deriv

lemma completion_single_second_pos {β : ℝ} (hβ : 0<β) {A : Vector} (hA : A≠0) :
    0 < deriv (deriv (fun t : ℝ => completion (fun _ _ : Unit => β)
      (fun _ => expChart (t • A)))) 0 := by
  rw [completion_single_second]
  exact mul_pos hβ (sq_pos_of_pos (norm_pos_iff.mpr hA))

end Mettapedia.QuantumTheory.YangMills.WilsonKineticCompletion
