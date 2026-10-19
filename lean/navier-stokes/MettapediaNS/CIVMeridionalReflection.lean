import MettapediaNS.CIVCompactDivCurl
import MettapediaNS.CIVWeightedAngularTensor
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The actual plane reflection used to remove swirl

The velocity and both indices of its derivative use the same reflection
in the meridian plane. Curl acquires the orientation sign. Averaging
with this reflected field is smooth through the axis and preserves
solenoidality; it does not define a separate fluid evolution.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVMeridionalReflection

open Set Filter Function MeasureTheory Metric
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularCurl CIVAngularTensor
open EulerSmoothLimit EulerMeanVectorIdentities
open _root_.NavierStokes.ProblemStatement (coordinateVector)
open scoped Topology ContDiff InnerProductSpace

/-- Reflection in the first--third coordinate plane. -/
def reflect (x : Space) : Space := !₂[x 0, -x 1, x 2]

def reflectCLM : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := reflect
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp [reflect]
        ring
      map_smul' := by intro c x; ext i; fin_cases i <;> simp [reflect] }

@[simp] theorem reflectCLM_apply (x : Space) : reflectCLM x = reflect x := rfl

@[simp] theorem reflect_reflect (x : Space) : reflect (reflect x) = x := by
  ext i
  fin_cases i <;> simp [reflect]

theorem norm_reflect (x : Space) : ‖reflect x‖ = ‖x‖ := by
  have hh : ‖reflect x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp [reflect]
  nlinarith [norm_nonneg (reflect x), norm_nonneg x]

theorem reflect_e (i : Fin 3) : reflect (e i) = (if i = 1 then -1 else 1 : ℝ) • e i := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [reflect, e_apply]

theorem reflect_rot (θ : ℝ) (x : Space) :
    reflect (rot θ x) = rot (-θ) (reflect x) := by
  ext i
  fin_cases i <;> simp [reflect, rot]
  ring

/-- The same field, transformed on both its input and vector output. -/
def reflected (U : Space → Space) (x : Space) : Space := reflect (U (reflect x))

/-- For an axisymmetric velocity this is its meridional component. -/
def meridional (U : Space → Space) (x : Space) : Space := (1 / 2 : ℝ) • (U x + reflected U x)

/-- The complementary component retains the swirl of that same field. -/
def swirl (U : Space → Space) (x : Space) : Space := (1 / 2 : ℝ) • (U x - reflected U x)

theorem reflected_contDiff {n : ℕ∞} {U : Space → Space} (hU : ContDiff ℝ n U) :
    ContDiff ℝ n (reflected U) :=
  reflectCLM.contDiff.comp (hU.comp reflectCLM.contDiff)

theorem meridional_contDiff {n : ℕ∞} {U : Space → Space} (hU : ContDiff ℝ n U) :
    ContDiff ℝ n (meridional U) := (hU.add (reflected_contDiff hU)).const_smul _

theorem swirl_contDiff {n : ℕ∞} {U : Space → Space} (hU : ContDiff ℝ n U) :
    ContDiff ℝ n (swirl U) := (hU.sub (reflected_contDiff hU)).const_smul _

/-- Both actual derivative indices reflect. -/
theorem fderiv_reflected {U : Space → Space} (hU : Differentiable ℝ U) (x a : Space) :
    fderiv ℝ (reflected U) x a = reflect (fderiv ℝ U (reflect x) (reflect a)) := by
  have hh := (reflectCLM.hasFDerivAt.comp x
    ((hU (reflect x)).hasFDerivAt.comp x reflectCLM.hasFDerivAt)).fderiv
  exact congrArg (fun A : Space →L[ℝ] Space => A a) hh

/-- The orientation sign is negative for this plane reflection. -/
theorem curlLinear_reflected (A : Space →L[ℝ] Space) :
    curlLinear (reflectCLM.comp (A.comp reflectCLM)) = -reflect (curlLinear A) := by
  simp only [curlLinear_apply, ContinuousLinearMap.comp_apply, reflectCLM_apply]
  rw [reflect_e 0, reflect_e 1, reflect_e 2]
  simp only [Fin.zero_eq_one_iff, Fin.reduceEq, ite_false, ite_true, one_smul,
    neg_one_smul, map_neg]
  ext i
  fin_cases i <;> simp [reflect] <;> ring

theorem curlField_reflected {U : Space → Space} (hU : Differentiable ℝ U) (x : Space) :
    curlField (reflected U) x = -reflected (curlField U) x := by
  have he : fderiv ℝ (reflected U) x =
      reflectCLM.comp ((fderiv ℝ U (reflect x)).comp reflectCLM) := by
    ext a : 1
    exact fderiv_reflected hU x a
  rw [← curlLinear_fderiv, he, curlLinear_reflected, curlLinear_fderiv]
  rfl

theorem divergence_reflected {U : Space → Space} (hU : Differentiable ℝ U) (x : Space) :
    divergence (reflected U) x = divergence U (reflect x) := by
  rw [divergence_eq_coordinate_sum, divergence_eq_coordinate_sum]
  change (∑ i : Fin 3, (fderiv ℝ (reflected U) x (e i)) i) =
    ∑ i : Fin 3, (fderiv ℝ U (reflect x) (e i)) i
  simp only [Fin.sum_univ_three, fderiv_reflected hU, reflect_e]
  simp [reflect]

theorem fderiv_meridional {U : Space → Space} (hU : ContDiff ℝ 1 U) (x : Space) :
    fderiv ℝ (meridional U) x =
      (1 / 2 : ℝ) • (fderiv ℝ U x + fderiv ℝ (reflected U) x) := by
  exact (((hU.differentiable (by simp) x).hasFDerivAt.add
    ((reflected_contDiff hU).differentiable (by simp) x).hasFDerivAt).const_smul
    (1 / 2 : ℝ)).fderiv

theorem fderiv_swirl {U : Space → Space} (hU : ContDiff ℝ 1 U) (x : Space) :
    fderiv ℝ (swirl U) x =
      (1 / 2 : ℝ) • (fderiv ℝ U x - fderiv ℝ (reflected U) x) := by
  exact (((hU.differentiable (by simp) x).hasFDerivAt.sub
    ((reflected_contDiff hU).differentiable (by simp) x).hasFDerivAt).const_smul
    (1 / 2 : ℝ)).fderiv

theorem curlField_meridional {U : Space → Space} (hU : ContDiff ℝ 1 U) (x : Space) :
    curlField (meridional U) x = swirl (curlField U) x := by
  rw [← curlLinear_fderiv, fderiv_meridional hU, map_smul, map_add, curlLinear_fderiv,
    curlLinear_fderiv, curlField_reflected (hU.differentiable (by simp))]
  rfl

theorem curlField_swirl {U : Space → Space} (hU : ContDiff ℝ 1 U) (x : Space) :
    curlField (swirl U) x = meridional (curlField U) x := by
  rw [← curlLinear_fderiv, fderiv_swirl hU, map_smul, map_sub, curlLinear_fderiv,
    curlLinear_fderiv, curlField_reflected (hU.differentiable (by simp))]
  simp [meridional, sub_neg_eq_add]

theorem divergence_meridional {U : Space → Space} (hU : ContDiff ℝ 1 U) (x : Space) :
    divergence (meridional U) x =
      (divergence U x + divergence U (reflect x)) / 2 := by
  rw [← divergence_reflected (hU.differentiable (by simp)) x]
  simp only [divergence_eq_coordinate_sum, fderiv_meridional hU]
  simp only [Fin.sum_univ_three, smul_apply,
    add_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

/-- The same reflected velocity remains axisymmetric. -/
theorem reflected_equivariant {U : Space → Space}
    (hU : ∀ θ x, U (rot θ x) = rot θ (U x)) (θ : ℝ) (x : Space) :
    reflected U (rot θ x) = rot θ (reflected U x) := by
  simp only [reflected, reflect_rot, hU, neg_neg]

theorem meridional_equivariant {U : Space → Space}
    (hU : ∀ θ x, U (rot θ x) = rot θ (U x)) (θ : ℝ) (x : Space) :
    meridional U (rot θ x) = rot θ (meridional U x) := by
  simp only [meridional, hU, reflected_equivariant hU, rot_add, rot_smul]

/-- On the meridian the actual swirl component is removed, including
at zero radius. Equivariance transports this identity to every orbit. -/
theorem meridional_on_plane (U : Space → Space) (x : Space) (hx : x 1 = 0) :
    meridional U x = !₂[(U x) 0, 0, (U x) 2] := by
  have he : reflect x = x := by ext i; fin_cases i <;> simp [reflect, hx]
  unfold meridional reflected
  rw [he]
  ext i
  fin_cases i <;> simp [reflect, PiLp.smul_apply, PiLp.add_apply] <;> ring

/-- Every physical point is on an actual rotation orbit of the
nonnegative-radius meridian, including the axis itself. -/
theorem exists_meridian_orbit (x : Space) :
    ∃ R θ : ℝ, 0 ≤ R ∧ x = rot θ !₂[R, 0, x 2] := by
  let c : ℂ := ⟨x 0, x 1⟩
  refine ⟨‖c‖, c.arg, norm_nonneg _, ?_⟩
  ext i
  fin_cases i
  · simp [rot, c, mul_comm]
  · simp [rot, c, mul_comm]
  · simp [rot]

/-- The chosen angular invariance already supplies the reflection
invariance needed by the physical energy contraction. -/
theorem cutoff_reflect {χ : Space → ℝ} (hχ : ∀ θ x, χ (rot θ x) = χ x) (x : Space) :
    χ (reflect x) = χ x := by
  obtain ⟨R, θ, _, hx⟩ := exists_meridian_orbit x
  have he : reflect !₂[R, 0, x 2] = !₂[R, 0, x 2] := by
    ext i
    fin_cases i <;> simp [reflect]
  conv_lhs => rw [hx, reflect_rot, he, hχ]
  conv_rhs => rw [hx, hχ]

/-- This identifies the actual projected field on every orbit, rather
than only matching its component labels on a single plane. -/
theorem meridional_on_orbit {U : Space → Space}
    (hU : ∀ θ x, U (rot θ x) = rot θ (U x)) (R θ Z : ℝ) :
    meridional U (rot θ !₂[R, 0, Z]) =
      rot θ !₂[(U !₂[R, 0, Z]) 0, 0, (U !₂[R, 0, Z]) 2] := by
  rw [meridional_equivariant hU, meridional_on_plane U _ (by simp)]

end Mettapedia.FluidDynamics.NavierStokes.CIVMeridionalReflection
