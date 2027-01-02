import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedKernel
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedPaths
import Mettapedia.QuantumTheory.YangMills.WilsonKernelTransport
import Mettapedia.QuantumTheory.YangMills.SU2BoundaryResponse
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Exact stochastic full-cell SU(2) blocking

The kernel is the product of the normalized quaternion-center densities of
the actual common-endpoint paths. The generated reference interaction is
retained explicitly. The covariance identity concerns the original fine
Wilson law and its actual stochastic coarse marginal.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedBlock
open SU2WilsonBlockPilot StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAveragedKernel SU2WilsonAveragedPaths WilsonBlockElimination CompactTransferGap

abbrev Field (n : ℕ) := Link 4 n → SU2

def density (n : ℕ) (s : ℝ) : C(Field n × Field (doubleIndex n), ℝ) :=
  ⟨fun p => ∏ l : Link 4 n, rho s (mean p.2 l) (p.1 l), by
    have hc (l : Link 4 n) : Continuous (fun p : Field n × Field (doubleIndex n) =>
        rho s (mean p.2 l) (p.1 l)) := by
      have hm : Continuous (fun p : Field n × Field (doubleIndex n) => mean p.2 l) :=
        (continuous_mean l).comp continuous_snd
      have hu : Continuous (fun p : Field n × Field (doubleIndex n) => p.1 l) :=
        (continuous_apply l).comp continuous_fst
      have h := continuous_rho.comp (((continuous_const (y := s)).prodMk hm).prodMk hu)
      exact h
    have h := continuous_finsetProd (Finset.univ : Finset (Link 4 n)) fun l _ => hc l
    exact h⟩

theorem density_pos (n : ℕ) (s : ℝ) (p : Field n × Field (doubleIndex n)) :
    0 < density n s p := Finset.prod_pos fun _ _ => rho_pos _ _ _

/-- Normalization is proved for the product Haar law, at each fine field. -/
theorem integral_density (n : ℕ) (s : ℝ) (U : Field (doubleIndex n)) :
    (∫ V : Field n, density n s (V,U)) = 1 := by
  change (∫ V : Field n, ∏ l : Link 4 n, rho s (mean U l) (V l)) = 1
  rw [volume_pi, integral_fintype_prod_eq_prod (μ := fun _ : Link 4 n => (volume : Measure SU2))]
  simp only [integral_rho, Finset.prod_const_one]

theorem density_gauge (n : ℕ) (s : ℝ) (g : Site 4 (doubleIndex n) → SU2)
    (U : Field (doubleIndex n)) (V : Field n) :
    density n s (WilsonDyadicGeometry.gaugeAct (fun x => g (doubleSite x)) V,
      WilsonDyadicGeometry.gaugeAct g U) = density n s (V,U) := by
  apply Finset.prod_congr rfl
  intro l _
  change rho s (mean (WilsonDyadicGeometry.gaugeAct g U) l)
    (g (doubleSite l.1) * V l * (g (doubleSite (l.1+step l.2)))⁻¹) = _
  rw [mean_gauge]
  exact rho_frame s (g (doubleSite l.1)) (g (doubleSite (l.1+step l.2))) (V l) (mean U l)

/-- The actual lattice kernel discharges all normalized-kernel obligations. -/
def kernel (n : ℕ) (s : ℝ) :
    WilsonKernelTransport.Kernel (X := Field (doubleIndex n)) (volume : Measure (Field n)) where
  density := density n s
  positive := density_pos n s
  normalized := integral_density n s

def coarseDensity (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n), ℝ)) : C(Field n, ℝ) :=
  WilsonKernelTransport.generated volume volume (kernel n s) W

theorem coarseDensity_pos (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n), ℝ))
    (hW : ∀ U, 0 < W U) : ∀ V, 0 < coarseDensity n s W V :=
  WilsonKernelTransport.generated_pos volume volume (kernel n s) W hW

def project (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n), ℝ)) (hW : ∀ U, 0 < W U) :
    C(Field (doubleIndex n), ℝ) →ₗ[ℝ] C(Field n, ℝ) :=
  WilsonKernelTransport.projectLinear volume volume (kernel n s) W hW

def conditionalCovariance (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n), ℝ))
    (hW : ∀ U, 0 < W U) (F G : C(Field (doubleIndex n), ℝ)) : C(Field n, ℝ) :=
  project n s W hW (F*G) - project n s W hW F * project n s W hW G

theorem partition_coarse (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n), ℝ)) :
    (∫ V, coarseDensity n s W V) = ∫ U, W U :=
  WilsonKernelTransport.partition_generated volume volume (kernel n s) W

theorem expectation_project (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n), ℝ))
    (hW : ∀ U, 0 < W U) (F : C(Field (doubleIndex n), ℝ)) :
    expectation volume (coarseDensity n s W) (project n s W hW F) = expectation volume W F :=
  WilsonKernelTransport.expectation_project volume volume (kernel n s) W hW F

theorem covariance_tower (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n), ℝ))
    (hW : ∀ U, 0 < W U) (F G : C(Field (doubleIndex n), ℝ)) :
    covariance volume W F G =
      covariance volume (coarseDensity n s W) (project n s W hW F) (project n s W hW G) +
        expectation volume (coarseDensity n s W) (conditionalCovariance n s W hW F G) :=
  WilsonKernelTransport.covariance_tower volume volume (kernel n s) W hW F G

def fineLaw (n : ℕ) (W : C(Field (doubleIndex n), ℝ)) : Measure (Field (doubleIndex n)) :=
  normalizedLaw volume W

def coarseLaw (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n), ℝ)) : Measure (Field n) :=
  normalizedLaw volume (coarseDensity n s W)

def jointLaw (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n), ℝ)) :
    Measure (Field n × Field (doubleIndex n)) :=
  normalizedLaw (volume.prod volume) (WilsonKernelTransport.joint volume (kernel n s) W)

def conditionalLaw (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n), ℝ)) (V : Field n) :
    Measure (Field (doubleIndex n)) :=
  normalizedLaw volume ((WilsonKernelTransport.joint volume (kernel n s) W).curry V)

theorem jointLaw_probability (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n), ℝ))
    (hW : ∀ U, 0 < W U) : IsProbabilityMeasure (jointLaw n s W) :=
  isProbabilityMeasure_normalizedLaw _ _ (WilsonKernelTransport.joint_pos volume (kernel n s) W hW)

theorem coarseLaw_probability (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n), ℝ))
    (hW : ∀ U, 0 < W U) : IsProbabilityMeasure (coarseLaw n s W) :=
  isProbabilityMeasure_normalizedLaw _ _ (coarseDensity_pos n s W hW)

theorem integral_joint_fine (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n), ℝ))
    (hW : ∀ U, 0 < W U) (F : C(Field (doubleIndex n), ℝ)) :
    (∫ p, F p.2 ∂jointLaw n s W) = ∫ U, F U ∂fineLaw n W := by
  change (∫ p, (WilsonKernelTransport.fineMark F) p ∂jointLaw n s W) = _
  rw [jointLaw,integral_normalizedLaw _ _ (WilsonKernelTransport.joint_pos volume (kernel n s) W hW),
    WilsonKernelTransport.expectation_joint,fineLaw,integral_normalizedLaw _ _ hW]

/-- The original fine probability measure is the exact second marginal. -/
theorem map_snd_jointLaw (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n), ℝ))
    (hW : ∀ U, 0 < W U) : (jointLaw n s W).map Prod.snd = fineLaw n W := by
  let _ := jointLaw_probability n s W hW
  let _ : IsProbabilityMeasure (fineLaw n W) := isProbabilityMeasure_normalizedLaw _ _ hW
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map_of_stronglyMeasurable measurable_snd F.continuous.stronglyMeasurable]
  exact integral_joint_fine n s W hW ⟨F,F.continuous⟩

theorem integral_joint_coarse (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n), ℝ))
    (hW : ∀ U, 0 < W U) (F : C(Field n, ℝ)) :
    (∫ p, F p.1 ∂jointLaw n s W) = ∫ V, F V ∂coarseLaw n s W := by
  change (∫ p, (lift F) p ∂jointLaw n s W) = _
  rw [jointLaw,integral_normalizedLaw _ _ (WilsonKernelTransport.joint_pos volume (kernel n s) W hW),
    coarseLaw,integral_normalizedLaw _ _ (coarseDensity_pos n s W hW)]
  exact expectation_boundary volume volume _ (WilsonKernelTransport.joint_pos volume (kernel n s) W hW) F

theorem map_fst_jointLaw (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n), ℝ))
    (hW : ∀ U, 0 < W U) : (jointLaw n s W).map Prod.fst = coarseLaw n s W := by
  let _ := jointLaw_probability n s W hW
  let _ := coarseLaw_probability n s W hW
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map_of_stronglyMeasurable measurable_fst F.continuous.stronglyMeasurable]
  exact integral_joint_coarse n s W hW ⟨F,F.continuous⟩

theorem integral_conditionalLaw (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n), ℝ))
    (hW : ∀ U, 0 < W U) (F : C(Field (doubleIndex n), ℝ)) (V : Field n) :
    (∫ U, F U ∂conditionalLaw n s W V) = project n s W hW F V := by
  rw [conditionalLaw,integral_normalizedLaw _ _
    (fun U => WilsonKernelTransport.joint_pos volume (kernel n s) W hW (V,U))]
  rfl

theorem covariance_laws (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n), ℝ))
    (hW : ∀ U, 0 < W U) (F G : C(Field (doubleIndex n), ℝ)) :
    _root_.ProbabilityTheory.covariance F G (fineLaw n W) =
      _root_.ProbabilityTheory.covariance (project n s W hW F) (project n s W hW G) (coarseLaw n s W) +
        ∫ V, conditionalCovariance n s W hW F G V ∂coarseLaw n s W := by
  rw [fineLaw,coarseLaw,covariance_normalizedLaw _ _ hW,
    covariance_normalizedLaw _ _ (coarseDensity_pos n s W hW),
    integral_normalizedLaw _ _ (coarseDensity_pos n s W hW)]
  exact covariance_tower n s W hW F G

def wilsonDensity (n : ℕ) (β : ℝ) : C(Field (doubleIndex n), ℝ) :=
  WilsonLocalResponse.realDensity (SU2BoundaryResponse.model (doubleIndex n) univ)
    (SU2BoundaryResponse.model_continuous (doubleIndex n) univ) β

theorem wilsonDensity_pos (n : ℕ) (β : ℝ) (U : Field (doubleIndex n)) :
    0 < wilsonDensity n β U := WilsonLocalResponse.realDensity_pos _ _ _ _

/-- The noise precision is tied to the original inverse coupling. -/
def coupledDensity (n : ℕ) (α β : ℝ) : C(Field n, ℝ) :=
  coarseDensity n (α*β) (wilsonDensity n β)

theorem wilson_covariance_tower (n : ℕ) (α β : ℝ) (F G : C(Field (doubleIndex n), ℝ)) :
    covariance volume (wilsonDensity n β) F G =
      covariance volume (coupledDensity n α β)
        (project n (α*β) _ (wilsonDensity_pos n β) F)
        (project n (α*β) _ (wilsonDensity_pos n β) G) +
      expectation volume (coupledDensity n α β)
        (conditionalCovariance n (α*β) _ (wilsonDensity_pos n β) F G) :=
  covariance_tower n (α*β) _ (wilsonDensity_pos n β) F G

/-- The reverse Haar normalization is kept as an actual interaction. -/
def referenceDensity (n : ℕ) (s : ℝ) : C(Field n, ℝ) := coarseDensity n s 1

def referenceInteraction (n : ℕ) (s : ℝ) : C(Field n, ℝ) :=
  WilsonKernelTransport.referenceInteraction volume volume (kernel n s)

theorem density_bounds (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (p : Field n × Field (doubleIndex n)) :
    (Real.exp (-2*s))^(Fintype.card (Link 4 n)) ≤ density n s p ∧
      density n s p ≤ (Real.exp (2*s))^(Fintype.card (Link 4 n)) := by
  have hb (l : Link 4 n) := rho_bounds hs (norm_mean_le p.2 l) (p.1 l)
  constructor
  · simpa only [density, ContinuousMap.coe_mk, Finset.prod_const, Finset.card_univ] using
      Finset.prod_le_prod₀ (fun l (_ : l ∈ (univ : Finset (Link 4 n))) => (Real.exp_pos (-2*s)).le)
        (fun l _ => (hb l).1)
  · simpa only [density, ContinuousMap.coe_mk, Finset.prod_const, Finset.card_univ] using
      Finset.prod_le_prod₀ (fun l (_ : l ∈ (univ : Finset (Link 4 n))) => (rho_pos s (mean p.2 l) (p.1 l)).le)
        (fun l _ => (hb l).2)

theorem referenceDensity_bounds (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (V : Field n) :
    (Real.exp (-2*s))^(Fintype.card (Link 4 n)) ≤ referenceDensity n s V ∧
      referenceDensity n s V ≤ (Real.exp (2*s))^(Fintype.card (Link 4 n)) := by
  have hi : Integrable (fun U : Field (doubleIndex n) => density n s (V,U)) volume :=
    IntegralKernel.integrable_continuous_fun volume (by fun_prop)
  have he : referenceDensity n s V = ∫ U : Field (doubleIndex n), density n s (V,U) := by
    simp only [referenceDensity,coarseDensity,WilsonKernelTransport.generated,marginal,
      WilsonKernelTransport.joint,WilsonKernelTransport.fineMark,kernel,
      ContinuousMap.mul_apply,ContinuousMap.coe_mk,ContinuousMap.one_apply,one_mul,
      ProductMeasure.partialIntegral]
  rw [he]
  constructor
  · simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using
      integral_mono (integrable_const _) hi (fun U => (density_bounds n hs (V,U)).1)
  · simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using
      integral_mono hi (integrable_const _) (fun U => (density_bounds n hs (V,U)).2)

theorem abs_referenceInteraction_le (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (V : Field n) :
    |referenceInteraction n s V| ≤ 2*s*(Fintype.card (Link 4 n)) := by
  have hb := referenceDensity_bounds n hs V
  have hp : 0 < referenceDensity n s V := coarseDensity_pos n s 1 (fun _ => by simp) V
  have hlo := Real.log_le_log (pow_pos (Real.exp_pos _) _) hb.1
  have hhi := Real.log_le_log hp hb.2
  simp only [Real.log_pow,Real.log_exp] at hlo hhi
  change |-Real.log (referenceDensity n s V)| ≤ _
  rw [abs_neg,abs_le]
  constructor <;> nlinarith

@[simp] theorem referenceDensity_zero (n : ℕ) : referenceDensity n 0 = 1 := by
  ext V
  change (∫ U : Field (doubleIndex n), (1:ℝ) * ∏ l : Link 4 n, rho 0 (mean U l) (V l)) = 1
  simp

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedBlock
