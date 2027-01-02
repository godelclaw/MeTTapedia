import Mettapedia.QuantumTheory.YangMills.CenteredStarOperation
import Mettapedia.QuantumTheory.YangMills.WilsonCycleResponse
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLinearization

/-!
# Wilson cost of a randomly framed star

The same rotation acts on every outward multiplier. Averaging the
change in Wilson action over this single Haar variable costs at most
24 for any antipodal pattern and any input, including a nonflat
exterior. The correction is a nonnegative weighted sum of the 24
original plaquette energies.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths

open CenteredConnectors CenteredWords Exterior
open WilsonPathDispersion (Letter back)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential)
open SU2WilsonAveragedCenter (minusOne)
open StrongCouplingCrossing (Plane)
open SU2RectangularTrace (Square energy)
open WilsonBianchi (potential_inverse potential_conjugate)

variable {n : Axis → ℕ}

open SU2WilsonCoordinates
open SU2WilsonBlockIntegration (potential_bounds)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open SU2WilsonBlockIntegration.Thermal (potential_eq scalar)
open SU2WilsonAveragedLinearization (quaternion_inv_star)
open WilsonCycleResponse (axisGroup quaternion_axisGroup axisQuaternion_halfTurn)

private theorem half_turn_sum (x w : SU2) :
    potential (x*w) +
      (∑ i : Fin 3, potential (axisGroup i * x * (axisGroup i)⁻¹ * w)) =
        4 * (1 - scalar x * scalar w) := by
  simp only [potential_eq,scalar_eq_quaternion_re,quaternion_mul,quaternion_inv_star,
    quaternion_axisGroup,axisQuaternion_halfTurn]
  rw [Fin.sum_univ_three]
  norm_num [Quaternion.re_mul,axisSign,Fin.ext_iff]
  ring

private theorem continuous_test (x w : SU2) :
    Continuous (fun h : SU2 => potential (h * x * h⁻¹ * w)) :=
  potential.continuous.comp (((continuous_id.mul continuous_const).mul continuous_id.inv).mul
    continuous_const)

theorem conjugate_mean (x w : SU2) :
    (∫ h : SU2, potential (h * x * h⁻¹ * w)) = 1 - scalar x * scalar w := by
  let f (h : SU2) := potential (h * x * h⁻¹ * w)
  have hc : Continuous f := continuous_test _ _
  have hi (i : Fin 3) : Integrable (fun h => f (axisGroup i * h)) volume :=
    integrable_continuous_fun _ (hc.comp (continuous_const.mul continuous_id))
  have hh (h : SU2) :
      f h + ∑ i : Fin 3, f (axisGroup i * h) = 4 * (1 - scalar x * scalar w) := by
    have hg : scalar (h * x * h⁻¹) = scalar x := by
      have := potential_conjugate h x
      simp only [potential_eq] at this
      linarith
    have he := half_turn_sum (h * x * h⁻¹) w
    rw [hg] at he
    simpa only [f,mul_inv_rev,mul_assoc] using he
  have h := integral_congr_ae (μ := (volume : Measure SU2)) (ae_of_all _ hh)
  rw [integral_add (integrable_continuous_fun _ hc) (integrable_finsetSum _ (fun i _ => hi i)),
    integral_finsetSum _ (fun i _ => hi i)] at h
  simp only [integral_mul_left_eq_self,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  change (∫ h, f h) = _
  linarith

theorem pair_work (l m w : SU2) :
    (∫ h : SU2, (potential (h * l * h⁻¹ * w * (h * m * h⁻¹)⁻¹) - potential w)) =
      potential (m⁻¹*l) * (1 - potential w) := by
  have he (h : SU2) : potential (h * l * h⁻¹ * w * (h * m * h⁻¹)⁻¹) =
      potential (h * (m⁻¹*l) * h⁻¹ * w) := by
    rw [← potential_conjugate ((h*m*h⁻¹)⁻¹)]
    refine congrArg (fun z : SU2 => potential z) ?_
    group
  simp_rw [he]
  rw [integral_sub (integrable_continuous_fun _ (continuous_test _ _)) (integrable_const _),
    conjugate_mean,integral_const,probReal_univ,one_smul,potential_eq,potential_eq]
  ring

def price (q : Letter → SU2) (c : Corner) : ℝ :=
  potential ((q (sndDir c))⁻¹ * q (fstDir c))

theorem total_price (a : Pattern) : ∑ c, price (pair a) c = 24 := by
  have he (p : Plane 4) : ∑ t : Bool × Bool, price (pair a) (p,t) = 4 := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,price,fstDir,sndDir,pair,
      ite_true,Bool.false_eq_true,ite_false,potential_eq,scalar_eq_quaternion_re,
      quaternion_mul,quaternion_inv_star,SU2WilsonAveragedCenter.quaternion_minusOne]
    simp
    ring
  rw [Fintype.sum_prod_type]
  simp only [he,sum_const,card_univ,show Fintype.card (Plane 4) = 6 by decide,nsmul_eq_mul]
  norm_num


theorem price_inv (q : Letter → SU2) (c : Corner) : price q⁻¹ c = price q c := by
  unfold price
  rw [Pi.inv_apply,Pi.inv_apply,inv_inv,
    ← potential_inverse ((q (sndDir c))⁻¹ * q (fstDir c)),
    ← potential_conjugate (q (sndDir c)) (((q (sndDir c))⁻¹ * q (fstDir c))⁻¹)]
  congr 1
  group

variable [∀ i, NeZero (n i)]

def work (q : Letter → SU2) (U : Config n) (h : SU2) : ℝ :=
  action (unit n) (insertStar (frame h q) U) - action (unit n) U

variable (hn : ∀ i, 2 ≤ n i)
include hn

/-- All signed pairs use the same frame. The identity holds before
integrating any of the input links. -/
theorem mean_work (q : Letter → SU2) (U : Config n) :
    (∫ h, work q U h) = (∑ c, price q c) - ∑ c, price q c * potential (around U c) := by
  let f (c : Corner) (h : SU2) :=
    potential (frame h q (fstDir c) * around U c * (frame h q (sndDir c))⁻¹) -
    potential (around U c)
  have he (h : SU2) : work q U h = ∑ c, f c h := action_diff hn _ _
  have hf (l : Letter) : Continuous (fun h => frame h q l) := by
    have hc : Continuous (fun _ : SU2 => q l) := continuous_const
    have h := (continuous_id.mul hc).mul continuous_id.inv
    exact h
  have hi (c : Corner) : Integrable (f c) volume :=
    integrable_continuous_fun _ ((potential.continuous.comp (((hf (fstDir c)).mul
      continuous_const).mul (hf (sndDir c)).inv)).sub continuous_const)
  simp_rw [he]
  rw [integral_finsetSum _ (fun c _ => hi c),← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [show (∫ h, f c h) = price q c * (1 - potential (around U c)) from pair_work ..]
  ring

theorem mean_work_le (q : Letter → SU2) (U : Config n) :
    (∫ h, work q U h) ≤ ∑ c, price q c := by
  rw [mean_work hn]
  exact sub_le_self _ (sum_nonneg fun _ _ =>
    mul_nonneg (potential_bounds _).1 (potential_bounds _).1)

theorem mean_work_le_24 (a : Pattern) (U : Config n) :
    (∫ h, work (pair a) U h) ≤ 24 :=
  (mean_work_le hn _ U).trans_eq (total_price a)

theorem work_lower (q : Letter → SU2) (U : Config n) (h : SU2) :
    -48 ≤ work q U h := by
  rw [work,action_diff hn]
  calc
    -48 = ∑ _ : Corner, (-2:ℝ) := by rw [sum_const,card_univ,corner_count]; norm_num
    _ ≤ _ := sum_le_sum fun _ _ => by
      rw [← zero_sub (2:ℝ)]
      exact sub_le_sub (potential_bounds _).1 (potential_bounds _).2


omit hn in
@[fun_prop] theorem continuous_action :
    Continuous (action (unit n)) := by
  have he : action (unit n) = fun U : Config n => -Real.log (wilson (unit n) 1 U) := by
    funext U
    simp [wilson]
  rw [he]
  exact ((wilson (unit n) 1).continuous.log (fun _ => (Real.exp_pos _).ne')).neg

omit hn [∀ i, NeZero (n i)] in
theorem continuous_insert (q : Letter → SU2) :
    Continuous (fun z : Config n × SU2 => insertStar (frame z.2 q) z.1) := by
  apply continuous_pi
  intro l
  have hc : Continuous (fun z : Config n × SU2 => z.2) := continuous_snd
  have hf (b : Letter) : Continuous (fun z : Config n × SU2 => frame z.2 q b) := by
    have hq : Continuous (fun _ : Config n × SU2 => q b) := continuous_const
    have h := (hc.mul hq).mul hc.inv
    exact h
  have hl : Continuous (fun z : Config n × SU2 =>
      if l.1 = 0 then frame z.2 q (l.2,false) else 1) := by
    split_ifs
    · exact hf _
    · exact continuous_const
  have hr : Continuous (fun z : Config n × SU2 =>
      if l.1 + unit n l.2 = 0 then frame z.2 q (l.2,true) else 1) := by
    split_ifs
    · exact hf _
    · exact continuous_const
  have hv : Continuous (fun z : Config n × SU2 => z.1 l) :=
    (continuous_apply l).comp continuous_fst
  have h := (hl.mul hv).mul hr.inv
  exact h

omit hn in
theorem continuous_work (q : Letter → SU2) :
    Continuous (fun z : Config n × SU2 => work q z.1 z.2) :=
  (continuous_action.comp (continuous_insert q)).sub (continuous_action.comp continuous_fst)

theorem weight_lower {B : ℝ} (hB : 0 ≤ B) (q : Letter → SU2)
    (U : Config n) :
    Real.exp (-B * ∑ c, price q c) ≤ ∫ h, Real.exp (-B * work q U h) := by
  have hc : Continuous (fun h => -B * work q U h) :=
    continuous_const.mul ((continuous_work (n := n) q).comp (f := fun h : SU2 => (U,h))
      (continuous_const.prodMk continuous_id))
  have hi := integrable_continuous_fun volume hc
  have he := integrable_continuous_fun volume hc.rexp
  refine le_trans (Real.exp_le_exp.mpr ?_) (convexOn_exp.map_integral_le
    Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall (fun _ => Set.mem_univ _)) hi he)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonpos_left (mean_work_le hn q U) (by linarith)

theorem weight_upper {B : ℝ} (hB : 0 ≤ B) (q : Letter → SU2) (U : Config n) :
    (∫ h, Real.exp (-B * work q U h)) ≤ Real.exp (48*B) := by
  have hc : Continuous (fun h => -B * work q U h) :=
    continuous_const.mul ((continuous_work (n := n) q).comp (f := fun h : SU2 => (U,h))
      (continuous_const.prodMk continuous_id))
  refine le_trans (integral_mono (integrable_continuous_fun _ hc.rexp)
    (integrable_const (Real.exp (48*B))) ?_) (by simp)
  intro h
  exact Real.exp_le_exp.mpr (by nlinarith [work_lower hn q U h])

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths
