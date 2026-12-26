import Mettapedia.QuantumTheory.YangMills.SU2TemporalOrder
import Mettapedia.QuantumTheory.YangMills.SU2ElectricTransfer
import Mettapedia.QuantumTheory.YangMills.SU2WilsonForwardNoise

/-!
# Exponential moments of temporal Wilson plaquettes

The loss for each tested plaquette is the exact ratio of one-link
partition functions. The SU(2) radial estimate bounds that loss
uniformly in the inverse coupling, including at weak coupling.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace

open SU2WilsonBlockPilot (SU2)
open SU2CenteredBlock (wilson)
open SU2WilsonBlockIntegration (potential)
open SU2WilsonAveragedClassical (kernelCorrection pairing_one)
open SU2WilsonAveragedKernel (linkKernel rho)
open CompactTransferGap

variable {X : Type} [AddCommGroup X] (e : Fin 3 → X) [Fintype X] {T : ℕ} [NeZero T]

theorem log_rho (s : ℝ) (u : SU2) :
    Real.log (rho s 1 u) = kernelCorrection s - s * potential u := by
  rw [rho,Real.log_div (SU2WilsonAveragedKernel.weight_pos ..).ne'
    (SU2WilsonAveragedKernel.Z_pos ..).ne']
  simp only [SU2WilsonAveragedKernel.weight,ContinuousMap.coe_mk,pairing_one,Real.log_exp,
    kernelCorrection,SU2WilsonBlockIntegration.Thermal.potential_eq,
    SU2WilsonCoordinates.scalar_eq_quaternion_re]
  ring

theorem coupling_exp (s : X × Fin 3 → ℝ) (U V : Row X) (g : Times X) :
    coupling s U (turn e g V) =
    Real.exp (∑ l, (kernelCorrection (s l) - s l * potential (electric e U V g l.1 l.2))) := by
  rw [Real.exp_sum]
  refine prod_congr rfl fun l _ => ?_
  rw [← log_rho,Real.exp_log (SU2WilsonAveragedKernel.rho_pos ..)]
  rfl

def source (β : ℝ) (s : X × Fin 3 → ℝ) (U V : Row X) (g : Times X) : ℝ :=
  ∑ l, (β - s l) * potential (electric e U V g l.1 l.2)

theorem temporal_exp (β : ℝ) (s : X × Fin 3 → ℝ) (U V : Row X) (g : Times X) :
    temporalFactor e β s U V g = edge e β U V g *
      Real.exp (source e β s U V g + ∑ l, kernelCorrection (s l)) := by
  have hc : crossing e U V g = ∑ l : X × Fin 3, potential (electric e U V g l.1 l.2) := by
    rw [Fintype.sum_prod_type,sum_comm]
    rfl
  rw [temporalFactor, coupling_exp,half,half,edge,hc,source]
  simp only [←Real.exp_add,sum_sub_distrib,sub_mul,←mul_sum]
  congr 1
  ring

def tilt (β : ℝ) (s : ZMod T → X × Fin 3 → ℝ) (U : ZMod T → Row X)
    (g : ZMod T → Times X) : ℝ :=
  ∑ t, source e β (s t) (U t) (U (t+1)) (g t)

theorem temporal_product (β : ℝ) (s : ZMod T → X × Fin 3 → ℝ) (U : ZMod T → Row X)
    (g : ZMod T → Times X) :
    (∏ t, temporalFactor e β (s t) (U t) (U (t+1)) (g t)) =
      (wilson (frame e T) β (assemble U g) * Real.exp (tilt e β s U g)) *
        Real.exp (∑ t, ∑ l, kernelCorrection (s t l)) := by
  simp only [temporal_exp,prod_mul_distrib,←Real.exp_sum,sum_add_distrib,density_split,
    tilt]
  rw [Real.exp_add,mul_assoc]

def inserted (β : ℝ) (s : ZMod T → X × Fin 3 → ℝ) :=
  ∫ U : ZMod T → Row X, ∫ g : ZMod T → Times X,
    wilson (frame e T) β (assemble U g) * Real.exp (tilt e β s U g)

theorem transfer_product (β : ℝ) (s : ZMod T → X × Fin 3 → ℝ) :
    (∫ U : ZMod T → Row X, ∏ t, temporalKernel e β (s t) (U t,U (t+1))) =
      inserted e β s * Real.exp (∑ t, ∑ l, kernelCorrection (s t l)) := by
  have he (U : ZMod T → Row X) :
      ∏ t, temporalKernel e β (s t) (U t,U (t+1)) =
        ∫ g : ZMod T → Times X, ∏ t, temporalFactor e β (s t) (U t) (U (t+1)) (g t) :=
    (integral_fintype_prod_eq_prod
      (fun t => temporalFactor e β (s t) (U t) (U (t+1)))).symm
  simp_rw [he,temporal_product,integral_mul_const]
  rfl

@[simp] theorem inserted_same (β : ℝ) :
    inserted e β (fun _ : ZMod T => fun _ => β) = integral e T β := by
  simp only [inserted,tilt,source,sub_self,zero_mul,sum_const_zero,Real.exp_zero,mul_one,
    density_split,integral_product]
  exact integral_congr_ae (ae_of_all _ fun U =>
    integral_fintype_prod_eq_prod (fun t => edge e β (U t) (U (t+1))))

/-- Each temporal plaquette has its own new precision. The exact
price is the sum of logarithms of one-link Laplace ratios. -/
theorem temporal_moment (hT : Even T) {β : ℝ} {s : ZMod T → X × Fin 3 → ℝ}
    (hs : ∀ t l, 0 ≤ s t l) (hr : ∀ t l, s t l ≤ β) :
    inserted e β s ≤ integral e T β *
      Real.exp (∑ t, ∑ l, (kernelCorrection β - kernelCorrection (s t l))) := by
  let r (_ : ZMod T) (_ : X × Fin 3) := β
  have hh := IntegralKernel.integral_of_order (volume : Measure (Row X)) hT
    (fun t => temporalKernel e β (s t)) (temporalKernel e β (fun _ => β))
    (fun t => temporal_positive e β (hs t))
    (fun t => temporal_order e β (hs t) (hr t))
  rw [← volume_pi,transfer_product e β s,transfer_product e β r] at hh
  unfold r at hh
  rw [inserted_same] at hh
  simp only [sum_sub_distrib,Real.exp_sub]
  rw [← mul_div_assoc,le_div_iff₀ (Real.exp_pos _)]
  exact hh

theorem kernelCorrection_scaled {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 < a) (hu : a ≤ 1) :
    kernelCorrection β - kernelCorrection (a*β) ≤ -(3/2)*Real.log a := by
  have hh := SU2WilsonForwardNoise.one_link ha hu hβ (1:ℍ) 1
  have hz : potential 1 = 0 := by
    simp [SU2WilsonBlockIntegration.Thermal.potential_eq]
  have hw : SU2WilsonForwardNoise.square 1 1 = 0 := by
    simp [SU2WilsonForwardNoise.square,pairing_one]
  rw [log_rho,log_rho,hw,hz] at hh
  linarith only [hh]

theorem temporal_moment_bound (hT : Even T) {β : ℝ} (hβ : 0 ≤ β)
    {a : ZMod T → X × Fin 3 → ℝ}
    (ha : ∀ t l, 0 < a t l) (hu : ∀ t l, a t l ≤ 1) :
    inserted e β (fun t l => a t l * β) ≤ integral e T β *
      Real.exp (∑ t, ∑ l, -(3/2)*Real.log (a t l)) := by
  have hn : 0 ≤ integral e T β := integral_nonneg (fun _ => (Real.exp_pos _).le)
  refine (temporal_moment e hT (fun t l => mul_nonneg (ha t l).le hβ)
    (fun t l => mul_le_of_le_one_left hβ (hu t l))).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hn
  exact sum_le_sum fun t _ => sum_le_sum fun l _ => kernelCorrection_scaled hβ (ha t l) (hu t l)



open CenteredConnectors CenteredWords
open SU2CenteredBlock (face)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

section TimeSlice

variable {Y : Type} [AddCommGroup Y] [Fintype Y]

/-- Logarithm of a test with its one-link cost already subtracted.
Use a factor of one for any untested plaquette. -/
def axisTest (b : Axis → Y) (β : ℝ) (i : Axis) (a : Y → Axis → ℝ)
    (U : Field Y SU2) : ℝ :=
  ∑ x, ∑ j, ((β - a x j * β) * potential (face b U x (i,false) (j,false)) +
    3/2 * Real.log (a x j))

@[fun_prop] theorem continuous_axisTest (b : Axis → Y) (β : ℝ) (i : Axis)
    (a : Y → Axis → ℝ) : Continuous (axisTest b β i a) := by
  unfold axisTest
  simp only [face,CenteredWords.read,Bool.false_eq_true,ite_false]
  fun_prop

end TimeSlice

def temporalRates (a : ZMod T × X → Axis → ℝ) (t : ZMod T) (l : X × Fin 3) : ℝ :=
  a (t,l.1) l.2.succ

theorem axisTest_assemble (β : ℝ) (a : ZMod T × X → Axis → ℝ) (ha : ∀ x, a x 0 = 1)
    (U : ZMod T → Row X) (g : ZMod T → Times X) :
    axisTest (frame e T) β 0 a (assemble U g) =
      tilt e β (fun t l => temporalRates a t l * β) U g -
        ∑ t, ∑ l, -(3/2)*Real.log (temporalRates a t l) := by
  unfold axisTest tilt source
  rw [Fintype.sum_prod_type,←sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_succ]
  simp only [ha,one_mul,sub_self,zero_mul,Real.log_one,mul_zero,add_zero,zero_add,
    ←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [face,CenteredWords.read,delta,assemble,frame,electric,temporalRates]

theorem time_test (hT : Even T) {β : ℝ} (hβ : 0 ≤ β) {a : ZMod T × X → Axis → ℝ}
    (ha : ∀ x j, 0 < a x j) (hu : ∀ x j, a x j ≤ 1) (hz : ∀ x, a x 0 = 1) :
    (∫ U, wilson (frame e T) β U * Real.exp (axisTest (frame e T) β 0 a U)) ≤
      integral e T β := by
  let f (U) := wilson (frame e T) β U * Real.exp (axisTest (frame e T) β 0 a U)
  have hc : Continuous f := by unfold f; fun_prop
  have hh := temporal_moment_bound e hT hβ (a := temporalRates a)
    (fun t l => ha (t,l.1) l.2.succ) (fun t l => hu (t,l.1) l.2.succ)
  have hi := (split_preserving (T := T) (X := X)).integrable_comp_of_integrable
    (integrable_continuous_fun volume hc)
  change (∫ U, f U) ≤ _
  rw [← split_preserving.integral_comp', integral_prod (fun p => f (split T X p)) hi]
  simp only [f,split_apply,axisTest_assemble e β a hz,Real.exp_sub,←mul_div_assoc,
    integral_div]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr hh

end Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace
