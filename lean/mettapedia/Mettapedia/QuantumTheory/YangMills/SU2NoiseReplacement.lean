import Mettapedia.QuantumTheory.YangMills.SU2TemporalMoment

/-!
# Replacing one intermediate draw at a prescribed observation

The incoming link has its normalized quaternion density and can be
anywhere on the sphere. The quantity controlling the price is the sum
of the squared sensitivities of the affected rows divided by their
mean lengths. A strict gap between the two exponents allows a price
to be transferred across consecutive layers.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical Quaternion RealInnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonForwardNoise

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates
open SU2WilsonAveragedKernel
open SU2WilsonAveragedClassical
open SU2WilsonAveragedNormalizer (relativeKernelCost_eq radialRemainder_nonneg)
open SU2WilsonAveragedNormalizerHessian (radialZ_scale)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

def cost (s : ℝ) (q : ℍ) (x : SU2) := s / 2 * square q x

lemma cost_nn {s : ℝ} (hs : 0 ≤ s) (q : ℍ) (x : SU2) : 0 ≤ cost s q x :=
  mul_nonneg (by positivity) (square_nonneg ..)

lemma cost_eq (s : ℝ) (q : ℍ) (x : SU2) :
    cost s q x = s * (‖q‖ - pairing x q) := by
  unfold cost square
  ring

@[fun_prop] lemma cost_continuous (s : ℝ) : Continuous (fun z : ℍ × SU2 => cost s z.1 z.2) := by
  simp_rw [cost_eq,pairing]
  fun_prop

theorem log_cost (s : ℝ) (q : ℍ) (x : SU2) :
    Real.log (rho s q x) + cost s q x = kernelCorrection (‖q‖*s) := by
  have he : Z s q = Z (‖q‖*s) 1 := by
    refine (Z_eq_radial ..).trans ?_
    have h := radialZ_scale s ‖q‖
    simpa only [SU2WilsonAveragedHessian.radialZ,one_smul,mul_comm s] using h
  rw [rho,Real.log_div (weight_pos ..).ne' (Z_pos ..).ne',he,kernelCorrection,cost_eq]
  simp only [weight,ContinuousMap.coe_mk,Real.log_exp]
  ring

theorem upper_cost {s : ℝ} (hs : 0 ≤ s) {q : ℍ} (hq : ‖q‖ ≤ 1) (x : SU2) :
    Real.log (rho s q x) + cost s q x ≤ kernelCorrection s := by
  have hh := relativeKernelCost_eq s q x
  rw [relativeKernelCost, SU2RectangularTrace.log_rho] at hh
  have hz : SU2WilsonBlockIntegration.potential 1 = 0 := by
    simp [SU2WilsonBlockIntegration.Thermal.potential_eq]
  rw [hz] at hh
  rw [cost_eq]
  linarith [radialRemainder_nonneg hs hq]

lemma lower_cost {s : ℝ} (hs : 0 ≤ s) {q : ℍ} (hq : ‖q‖ ≤ 1) (hl : 1/3 ≤ ‖q‖) (x : SU2) :
    kernelCorrection s ≤ Real.log (rho s q x) + cost s q x + 3/2*Real.log 3 := by
  rw [log_cost]
  have h := SU2RectangularTrace.kernelCorrection_scaled hs (by linarith : 0 < ‖q‖) hq
  have he := Real.log_le_log (by norm_num : (0:ℝ) < 1/3) hl
  rw [one_div,Real.log_inv] at he
  linarith

lemma triangle_price (a b c : ℍ) {d : ℝ} (hd : 0 < d) :
    ‖a-c‖^2 ≤ (1+d)*‖a-b‖^2 + (1+1/d)*‖b-c‖^2 := by
  have ht := show ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ by simpa only [dist_eq_norm] using dist_triangle a b c
  apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
  apply le_of_mul_le_mul_left _ hd
  field_simp
  nlinarith only [sq_nonneg (d*‖a-b‖-‖b-c‖)]

theorem move_input {q : ℍ} (hq : 0 < ‖q‖) (x y : SU2) :
    ‖q‖ * ‖quaternion x - quaternion y‖^2 ≤
      1.002 * square q x + 501 * square q y := by
  have ht := triangle_price (‖q‖ • quaternion x) q (‖q‖ • quaternion y)
    (show (0:ℝ) < 1/500 by norm_num)
  rw [chord,norm_sub_rev q,chord,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hq] at ht
  apply le_of_mul_le_mul_left _ hq
  linarith only [ht]

theorem move_row {q : ℍ} (hq : 0 < ‖q‖) (r : ℍ) (v : SU2) :
    square r v ≤ 1.414 * square q v + 3.416 * (‖q-r‖^2 / ‖q‖) := by
  have ht := triangle_price (‖q‖ • quaternion v) q r (show (0:ℝ) < 0.414 by norm_num)
  rw [chord,norm_sub_sq_real (‖q‖ • quaternion v),norm_smul,Real.norm_eq_abs,abs_of_pos hq,
    norm_quaternion,real_inner_smul_left] at ht
  apply le_of_mul_le_mul_left _ hq
  rw [mul_add,mul_left_comm ‖q‖ 3.416,mul_div_cancel₀ _ hq.ne',square,pairing]
  nlinarith only [ht,sq_nonneg (‖q‖-‖r‖),sq_nonneg ‖q-r‖]

variable {ι : Type*} [Fintype ι]

/-- The probability that a reduced word contains the changed link
is one possible sensitivity. Only its Lipschitz bound is needed. -/
structure Column (ι : Type*) [Fintype ι] where
  p : ι → ℝ
  M : SU2 → ι → ℍ
  nonneg : ∀ i, 0 ≤ p i
  small : ∀ i, p i ≤ 4/25
  sensitivity : ∑ i, p i ^ 2 / (1 - 2*p i) ≤ 0.17
  unit : ∀ x i, ‖M x i‖ ≤ 1
  move : ∀ x y i, ‖M x i - M y i‖ ≤ p i * ‖quaternion x - quaternion y‖

namespace Column

variable (C : Column ι)

def accepted (A : ℍ) (x : SU2) : Prop :=
  0.9999 ≤ ‖A‖ ∧ ∀ i, 1 - 2*C.p i - 0.0001 ≤ ‖C.M x i‖

def joint (t : ℝ) (v : ι → SU2) (x : SU2) : ℝ := ∏ i, rho t (C.M x i) (v i)

def bill (t : ℝ) (v : ι → SU2) (x : SU2) : ℝ := ∑ i, cost t (C.M x i) (v i)

variable {C} {A : ℍ} {x : SU2} {s t : ℝ}

theorem radius (hx : C.accepted A x) (y : SU2) (i : ι) : 1/3 ≤ ‖C.M y i‖ := by
  have ht := norm_sub_le (quaternion x) (quaternion y)
  rw [norm_quaternion,norm_quaternion] at ht
  have he := (C.move x y i).trans (mul_le_mul_of_nonneg_left ht (C.nonneg i))
  have hs := le_trans (le_abs_self _) ((abs_norm_sub_norm_le _ _).trans he)
  linarith [hx.2 i,C.small i]

theorem sum_price (hx : C.accepted A x) :
    ∑ i, C.p i ^ 2 / ‖C.M x i‖ ≤ 0.1704 * ‖A‖ := by
  calc
    _ ≤ ∑ i, (C.p i ^ 2 / (1 - 2*C.p i)) * 1.001 := by
      apply sum_le_sum
      intro i _
      have ht : 0 < 1 - 2*C.p i := by linarith [C.small i]
      have hp : 0 < ‖C.M x i‖ := by linarith [radius hx x i]
      rw [div_mul_eq_mul_div,div_le_div_iff₀ hp ht,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [C.small i,hx.2 i]) (sq_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      linarith [C.sensitivity,hx.1]

theorem displacement (hx : C.accepted A x) (y : SU2) :
    ∑ i, ‖C.M x i - C.M y i‖^2 / ‖C.M x i‖ ≤
      0.1704 * (1.002 * square A x + 501 * square A y) := by
  calc
    _ ≤ ∑ i, (C.p i ^ 2 / ‖C.M x i‖) * ‖quaternion x - quaternion y‖^2 := by
      apply sum_le_sum
      intro i _
      rw [div_mul_eq_mul_div,← mul_pow]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (C.move x y i) 2) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right (sum_price hx) (sq_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (move_input (by linarith [hx.1]) x y) (by norm_num)

theorem bill_replace (hx : C.accepted A x) (ht : 0 ≤ t) (hs : t ≤ s)
    (v : ι → SU2) (y : SU2) :
    C.bill t v y ≤ 1.414 * C.bill t v x + 0.584 * cost s A x + 292 * cost s A y := by
  have hh (i : ι) := move_row (q := C.M x i) (by linarith [radius hx x i]) (C.M y i) (v i)
  have he := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at he
  have hu : ∑ i, square (C.M y i) (v i) ≤ 1.414 * ∑ i, square (C.M x i) (v i) +
      (0.584 * square A x + 292 * square A y) := by
    linarith only [he,displacement hx y,square_nonneg A x,square_nonneg A y]
  simp only [bill,cost,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hu ht, mul_le_mul_of_nonneg_right hs
    (square_nonneg A x),mul_le_mul_of_nonneg_right hs (square_nonneg A y)]

theorem joint_pos (C : Column ι) (t : ℝ) (v : ι → SU2) (x : SU2) :
    0 < C.joint t v x := prod_pos fun _ _ => rho_pos ..

theorem log_joint (C : Column ι) (t : ℝ) (v : ι → SU2) (x : SU2) :
    Real.log (C.joint t v x) = ∑ i, Real.log (rho t (C.M x i) (v i)) :=
  Real.log_prod fun _ _ => (rho_pos ..).ne'

theorem log_replace (hx : C.accepted A x) (ht : 0 ≤ t) (hs : t ≤ s)
    (v : ι → SU2) (y : SU2) :
    Real.log (C.joint t v x) ≤ Real.log (C.joint t v y) +
      Fintype.card ι * (3/2*Real.log 3) + 0.414 * C.bill t v x +
        0.584 * cost s A x + 292 * cost s A y := by
  have hh (i : ι) :
      Real.log (rho t (C.M x i) (v i)) + cost t (C.M x i) (v i) ≤
        Real.log (rho t (C.M y i) (v i)) + cost t (C.M y i) (v i) + 3/2*Real.log 3 :=
    (upper_cost ht (C.unit x i) (v i)).trans (lower_cost ht (C.unit y i) (radius hx y i) (v i))
  have he := sum_le_sum (s := univ) (fun i _ => hh i)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at he
  rw [log_joint,log_joint]
  have hu := bill_replace hx ht hs v y
  unfold bill at hu ⊢
  linarith only [he,hu]

def logPrice (ι : Type*) [Fintype ι] :=
  Fintype.card ι * (3/2*Real.log 3) -
    3/2 * (Real.log (1/1000) + Real.log (1/293))

/-- The extra draw on the left has mass one in the replacement.
The lower precision on the right has mass one in the original link. -/
theorem replace (hx : C.accepted A x) (ht : 0 ≤ t) (hs : t ≤ s)
    (v : ι → SU2) (y : SU2) :
    (rho s A x * C.joint t v x * Real.exp (0.415*cost s A x - 0.414*C.bill t v x)) *
        rho (293*s) A y ≤
      Real.exp (logPrice ι) * rho (1/1000*s) A x * (rho s A y * C.joint t v y) := by
  have hp := ht.trans hs
  have h₁ := one_link (show (0:ℝ) < 1/1000 by norm_num) (by norm_num) hp A x
  have h₂ := one_link (show (0:ℝ) < 1/293 by norm_num) (by norm_num)
    (show 0 ≤ 293*s by positivity) A y
  rw [show (1:ℝ)/293*(293*s)=s by ring] at h₂
  rw [← Real.log_le_log_iff (mul_pos (mul_pos (mul_pos (rho_pos ..)
    (C.joint_pos ..)) (Real.exp_pos _)) (rho_pos ..))
    (mul_pos (mul_pos (Real.exp_pos _) (rho_pos ..))
      (mul_pos (rho_pos ..) (C.joint_pos ..)))]
  have he := log_replace hx ht hs v y
  have ha := rho_pos s A x
  have hb := rho_pos s A y
  have hc := C.joint_pos t v x
  have hd := C.joint_pos t v y
  rw [Real.log_mul (mul_pos (mul_pos ha hc) (Real.exp_pos _)).ne' (rho_pos ..).ne',
    Real.log_mul (mul_pos ha hc).ne' (Real.exp_pos _).ne',
    Real.log_mul ha.ne' hc.ne',Real.log_exp,
    Real.log_mul (mul_pos (Real.exp_pos _) (rho_pos ..)).ne' (mul_pos hb hd).ne',
    Real.log_mul (Real.exp_pos _).ne' (rho_pos ..).ne',
    Real.log_mul hb.ne' hd.ne',Real.log_exp,logPrice]
  unfold cost at he ⊢
  linarith only [he,h₁,h₂]
theorem continuous_row (C : Column ι) (i : ι) : Continuous (fun x => C.M x i) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [Metric.continuousAt_iff']
  intro ε hε
  apply (Metric.continuousAt_iff'.mp (continuous_quaternion.continuousAt (x := x)) ε hε).mono
  intro y hh
  rw [dist_eq_norm] at hh ⊢
  exact lt_of_le_of_lt ((C.move y x i).trans
    (mul_le_of_le_one_left (norm_nonneg _) (by linarith [C.small i]))) hh

theorem measurable_accepted (C : Column ι) (A : ℍ) : MeasurableSet {x | C.accepted A x} := by
  simp only [accepted,Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun i =>
    measurableSet_le measurable_const (C.continuous_row i).norm.measurable)

theorem continuous_joint (C : Column ι) (t : ℝ) (v : ι → SU2) :
    Continuous (C.joint t v) :=
  continuous_finsetProd _ fun i _ => by
    have hp : Continuous (fun x : SU2 => ((t, C.M x i), v i)) :=
      (continuous_const.prodMk (C.continuous_row i)).prodMk continuous_const
    have h := continuous_rho.comp hp
    exact h

theorem continuous_bill (C : Column ι) (t : ℝ) (v : ι → SU2) :
    Continuous (C.bill t v) :=
  continuous_finsetSum _ fun i _ => by
    have hp : Continuous (fun x : SU2 => (C.M x i, v i)) :=
      (C.continuous_row i).prodMk continuous_const
    have h := (cost_continuous t).comp hp
    exact h

lemma likelihood_cont (s : ℝ) (q : ℍ) : Continuous (rho s q) := by
  have hp : Continuous (fun x : SU2 => ((s, q), x)) := continuous_const.prodMk continuous_id
  have h := continuous_rho.comp hp
  exact h

/-- A bound for the actual conditional density at each accepted link.
The remaining observation is held fixed and can be arbitrarily rough. -/
theorem pointwise (hx : C.accepted A x) (ht : 0 ≤ t) (hs : t ≤ s) (v : ι → SU2) :
    rho s A x * C.joint t v x * Real.exp (0.415*cost s A x - 0.414*C.bill t v x) ≤
      Real.exp (logPrice ι) * rho (1/1000*s) A x * ∫ y, rho s A y * C.joint t v y := by
  have hm := integral_mono
    ((integrable_continuous_fun volume (likelihood_cont (293*s) A)).const_mul
      (rho s A x * C.joint t v x * Real.exp (0.415*cost s A x - 0.414*C.bill t v x)))
    ((integrable_continuous_fun volume ((likelihood_cont s A).mul (C.continuous_joint t v))).const_mul
      (Real.exp (logPrice ι) * rho (1/1000*s) A x)) (replace hx ht hs v)
  simpa only [integral_const_mul,integral_rho,mul_one,Pi.mul_apply] using hm

/-- At each observation the integrated charge on the selected set
costs a number independent of both precisions. -/
theorem posterior (C : Column ι) (A : ℍ) (ht : 0 ≤ t) (hs : t ≤ s) (v : ι → SU2) :
    (∫ x in {x | C.accepted A x},
      rho s A x * C.joint t v x * Real.exp (0.415*cost s A x - 0.414*C.bill t v x)) ≤
      Real.exp (logPrice ι) * ∫ y, rho s A y * C.joint t v y := by
  have hc : Continuous (cost s A) := by
    have hp : Continuous (fun x : SU2 => (A, x)) := continuous_const.prodMk continuous_id
    have h := (cost_continuous s).comp hp
    exact h
  have he : Continuous (fun x => Real.exp (0.415*cost s A x - 0.414*C.bill t v x)) :=
    (Continuous.sub (continuous_const.mul hc) (continuous_const.mul (C.continuous_bill t v))).rexp
  let L := ∫ y, rho s A y * C.joint t v y
  have hl : 0 ≤ L := integral_nonneg fun y => (mul_pos (rho_pos ..) (C.joint_pos ..)).le
  have hi := (integrable_continuous_fun volume
    (((likelihood_cont s A).mul (C.continuous_joint t v)).mul he)).indicator
      (C.measurable_accepted A)
  have hj := ((integrable_continuous_fun volume (likelihood_cont (1/1000*s) A)).const_mul
    (Real.exp (logPrice ι))).mul_const L
  rw [← integral_indicator (C.measurable_accepted A)]
  apply (integral_mono hi hj _).trans
  · simp only [integral_mul_const,integral_const_mul,integral_rho,mul_one,L,le_refl]
  · intro x
    by_cases h : C.accepted A x
    · rw [Set.indicator_of_mem (show x ∈ {x | C.accepted A x} from h)]
      exact pointwise h ht hs v
    · rw [Set.indicator_of_notMem (show x ∉ {x | C.accepted A x} from h)]
      exact mul_nonneg (mul_pos (Real.exp_pos _) (rho_pos ..)).le hl

end Column

end Mettapedia.QuantumTheory.YangMills.SU2WilsonForwardNoise
