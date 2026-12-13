import Mettapedia.QuantumTheory.YangMills.WilsonSignedPatch

/-!
# Ordered signed response on one retained cycle

Differentiate the exact density and the centered numerator before
dividing. This keeps the spatial covariance factor on the centered
numerator at every order, including all coincident-link contacts.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
open Finset MeasureTheory
open scoped Classical Topology Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonSignedPatch
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot
open SU2WilsonAveragedBlock SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonAveragedPaths SU2WilsonAveragedFixedRoot
open WilsonKernelOutputResponse (Frame flow flow_add mark)
open WilsonOrderedLie (rotateLink rotateLink_zero)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

variable {n k m : ℕ} {β r u θ b C D : ℝ} {V : Field n} {l : Link 4 n}

/-- Bounds at one field, with actual derivatives in all frames.
The derivatives are in units of one thermal angle. -/
def Jet (β : ℝ) (l : Link 4 n) (V : Field n) : ℕ → (Field n → ℝ) → ℝ → Prop
  | 0, F, C => |F V| ≤ C
  | k+1, F, C => |F V| ≤ C ∧ ∀ a : Frame, ∃ G : Field n → ℝ,
      (∀ U, HasDerivAt (fun t => F (rotateLink l a t U)) (Real.sqrt β * G U) 0) ∧
        Jet β l V k G C

namespace Jet
variable {F G : Field n → ℝ}

lemma bound (h : Jet β l V k F C) : |F V| ≤ C := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

lemma nonneg (h : Jet β l V k F C) : 0 ≤ C := (abs_nonneg _).trans h.bound

lemma mono (h : Jet β l V k F C) (hcd : C ≤ D) : Jet β l V k F D := by
  induction k generalizing F with
  | zero => exact h.bound.trans hcd
  | succ k ih =>
    refine ⟨h.bound.trans hcd, fun a => ?_⟩
    obtain ⟨F',hF',hf⟩ := h.2 a
    exact ⟨F',hF',ih hf⟩

lemma lower (h : Jet β l V (k+1) F C) : Jet β l V k F C := by
  induction k generalizing F with
  | zero => exact h.bound
  | succ k ih =>
    refine ⟨h.bound, fun a => ?_⟩
    obtain ⟨F',hF',hf⟩ := h.2 a
    exact ⟨F',hF',ih hf⟩

lemma add (h : Jet β l V k F C) (g : Jet β l V k G D) :
    Jet β l V k (F+G) (C+D) := by
  induction k generalizing F G with
  | zero => exact (abs_add_le _ _).trans (add_le_add h.bound g.bound)
  | succ k ih =>
    refine ⟨(abs_add_le _ _).trans (add_le_add h.bound g.bound), fun a => ?_⟩
    obtain ⟨F',hF',hf⟩ := h.2 a
    obtain ⟨G',hG',hg⟩ := g.2 a
    refine ⟨F'+G', fun U => ?_, ih hf hg⟩
    rw [Pi.add_apply, mul_add]
    exact (hF' U).add (hG' U)

lemma neg (h : Jet β l V k F C) : Jet β l V k (-F) C := by
  have hb : |(-F) V| ≤ C := by rw [Pi.neg_apply,abs_neg]; exact h.bound
  induction k generalizing F with
  | zero => exact hb
  | succ k ih =>
    refine ⟨hb, fun a => ?_⟩
    obtain ⟨F',hF',hf⟩ := h.2 a
    refine ⟨-F', fun U => ?_, ih hf (by simpa using hf.bound)⟩
    rw [Pi.neg_apply,mul_neg]
    exact (hF' U).neg

lemma mul (h : Jet β l V k F C) (g : Jet β l V k G D) :
    Jet β l V k (F*G) (2^k*C*D) := by
  induction k generalizing F G with
  | zero =>
    change |F V * G V| ≤ _
    rw [abs_mul,pow_zero,one_mul]
    exact mul_le_mul h.bound g.bound (abs_nonneg _) h.nonneg
  | succ k ih =>
    refine ⟨?_, fun a => ?_⟩
    · rw [Pi.mul_apply,abs_mul]
      exact mul_le_mul (h.bound.trans (le_mul_of_one_le_left h.nonneg
        (one_le_pow₀ (by norm_num)))) g.bound (abs_nonneg _) (by positivity [h.nonneg])
    obtain ⟨F',hF',hf⟩ := h.2 a
    obtain ⟨G',hG',hg⟩ := g.2 a
    refine ⟨F'*G + F*G', fun U => ?_,
      ((ih hf g.lower).add (ih h.lower hg)).mono (by rw [pow_succ]; linarith)⟩
    apply ((hF' U).mul (hG' U)).congr_deriv
    simp only [rotateLink_zero,Pi.add_apply,Pi.mul_apply]
    ring

def inverseCost (C : ℝ) : ℕ → ℝ
  | 0 => 2
  | k+1 => 2 + 2^k*C*(2^k*inverseCost C k*inverseCost C k)

lemma inverseCost_nonneg (hc : 0 ≤ C) (k : ℕ) : 0 ≤ inverseCost C k := by
  induction k with
  | zero => norm_num [inverseCost]
  | succ k ih => rw [inverseCost]; positivity

lemma inv (h : Jet β l V k F C) (hp : ∀ U, 0 < F U) (hv : 1/2 ≤ F V) :
    Jet β l V k F⁻¹ (inverseCost C k) := by
  have hb : |F⁻¹ V| ≤ 2 := by
    rw [Pi.inv_apply,abs_of_pos (inv_pos.mpr (hp V)), inv_le_iff_one_le_mul₀ (hp V)]
    linarith
  induction k with
  | zero => exact hb
  | succ k ih =>
    have hn := inverseCost_nonneg h.nonneg k
    rw [inverseCost]
    refine ⟨hb.trans (le_add_of_nonneg_right (by positivity [h.nonneg])), fun a => ?_⟩
    obtain ⟨F',hF',hf⟩ := h.2 a
    have hi := ih h.lower
    refine ⟨-(F' * (F⁻¹*F⁻¹)), fun U => ?_,
      (hf.mul (hi.mul hi)).neg.mono (le_add_of_nonneg_left (by norm_num))⟩
    apply ((hF' U).inv (by simpa only [rotateLink_zero] using (hp U).ne')).congr_deriv
    simp only [rotateLink_zero,Pi.neg_apply,Pi.mul_apply,Pi.inv_apply]
    rw [div_eq_mul_inv, sq, mul_inv]
    ring

end Jet

/-- The parameter d records how much of the available exponential
moment of the center a test and its derivatives may spend. -/
abbrev Test := SU2 → C(ℍ,ℝ)

def envelope (β d : ℝ) (v : SU2) (q : ℍ) := Real.exp (β * d * ‖q - quaternion v‖^2 / 32)

def Admissible (β d : ℝ) (v : SU2) (G : Test) (C : ℝ) : Prop :=
  Continuous (fun z : SU2 × ℍ => G z.1 z.2) ∧
  ∀ q : ℍ, ‖q‖ ≤ 1 → |G v q| ≤ C * envelope β d v q

def TestJet (β d : ℝ) (v : SU2) : ℕ → Test → ℝ → Prop
  | 0, G, C => Admissible β d v G C
  | k+1, G, C => Admissible β d v G C ∧ ∀ a : Frame, ∃ H : Test,
      (∀ w q, HasDerivAt (fun t => G (flow a t * w) q) (Real.sqrt β * H w q) 0) ∧
      TestJet β d v k H C

variable {v : SU2} {d e : ℝ} {G H : Test}
namespace TestJet

lemma val (h : TestJet β d v k G C) : Admissible β d v G C := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

lemma lower (h : TestJet β d v (k+1) G C) : TestJet β d v k G C := by
  induction k generalizing G with
  | zero => exact h.val
  | succ k ih =>
    refine ⟨h.val, fun a => ?_⟩
    obtain ⟨G',hG',hg⟩ := h.2 a
    exact ⟨G',hG',ih hg⟩

lemma add (h : TestJet β d v k G C) (g : TestJet β d v k H D) :
    TestJet β d v k (G+H) (C+D) := by
  have hv : Admissible β d v (G+H) (C+D) := by
    refine ⟨h.val.1.add g.val.1, fun q hq => ?_⟩
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.val.2 q hq) (g.val.2 q hq))
  induction k generalizing G H with
  | zero => exact hv
  | succ k ih =>
    refine ⟨hv, fun a => ?_⟩
    obtain ⟨G',hG',hg⟩ := h.2 a
    obtain ⟨H',hH',hh⟩ := g.2 a
    refine ⟨G'+H', fun w q => ?_, ih hg hh ?_⟩
    · rw [Pi.add_apply,ContinuousMap.add_apply,mul_add]
      exact (hG' w q).add (hH' w q)
    · refine ⟨hg.val.1.add hh.val.1, fun q hq => ?_⟩
      rw [add_mul]
      exact (abs_add_le _ _).trans (add_le_add (hg.val.2 q hq) (hh.val.2 q hq))

lemma mul (h : TestJet β d v k G C) (g : TestJet β e v k H D) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    TestJet β (d+e) v k (G*H) (2^k*C*D) := by
  induction k generalizing G H
  all_goals
    have hv (i : ℕ) : Admissible β (d+e) v (G*H) (2^i*C*D) := by
      refine ⟨h.val.1.mul g.val.1, fun q hq => ?_⟩
      rw [Pi.mul_apply,ContinuousMap.mul_apply,abs_mul]
      have ht : 0 < envelope β d v q := Real.exp_pos _
      refine (mul_le_mul (h.val.2 q hq) (g.val.2 q hq) (abs_nonneg _) (by positivity)).trans ?_
      rw [mul_mul_mul_comm C,show envelope β d v q * envelope β e v q = envelope β (d+e) v q by
        unfold envelope; rw [← Real.exp_add]; congr 1; ring]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  case zero => exact hv 0
  case succ k ih =>
    refine ⟨hv _, fun a => ?_⟩
    obtain ⟨G',hG',hg⟩ := h.2 a
    obtain ⟨H',hH',hh⟩ := g.2 a
    refine ⟨G'*H + G*H', fun w q => ?_, ?_⟩
    · apply ((hG' w q).mul (hH' w q)).congr_deriv
      simp only [WilsonKernelOutputResponse.flow_zero,one_mul,Pi.add_apply,Pi.mul_apply,
        ContinuousMap.mul_apply,ContinuousMap.add_apply]
      ring
    · rw [show (2:ℝ)^(k+1)*C*D = 2^k*C*D + 2^k*C*D by ring]
      exact (ih hg g.lower).add (ih h.lower hh)

end TestJet

def markTest (s : ℝ) (z : SU2) : Test :=
  fun w => ⟨fun q => mark s z q w, by unfold mark pairing; fun_prop⟩

def scoreBudget (δ : ℝ) := 4 * (1 + 32/δ)

lemma scoreBudget_pos (he : 0 < e) : 0 < scoreBudget e := by
  unfold scoreBudget
  positivity

lemma contact_test (hβ : 1 ≤ β) (he : 0 < e) (k : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ 4) (v z : SU2) :
    TestJet β e v k (markTest s z) (scoreBudget e) := by
  have ha (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 4) (z : SU2) :
      Admissible β e v (markTest s z) (scoreBudget e) := by
    refine ⟨by simp only [markTest,ContinuousMap.coe_mk,mark,pairing]; fun_prop,
      fun q hq => ?_⟩
    refine (WilsonKernelOutputResponse.mark_bound hs z q hq v).trans (hs'.trans ?_)
    have hl : 4 ≤ scoreBudget e := by
      unfold scoreBudget
      linarith [show 0 ≤ 32/e by positivity]
    exact hl.trans (le_mul_of_one_le_right (scoreBudget_pos he).le (Real.one_le_exp (by positivity)))
  induction k generalizing s z with
  | zero => exact ha _ hs hs' _
  | succ k ih =>
    refine ⟨ha _ hs hs' _, fun a => ?_⟩
    have hh : 1 ≤ Real.sqrt β := Real.one_le_sqrt.mpr hβ
    have hp : 0 < Real.sqrt β := by linarith
    refine ⟨markTest (s/Real.sqrt β) (z*a.1), fun w q => ?_,
      ih (by positivity) ((div_le_iff₀ hp).mpr (by linarith)) _⟩
    apply (WilsonKernelOutputResponse.hasDerivAt_mark_flow s z a q w).congr_deriv
    simp only [markTest,ContinuousMap.coe_mk,mark]
    rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']

lemma score_test (hβ : 1 ≤ β) (he : 0 < e) (k : ℕ) (v : SU2) (a : Frame) :
    TestJet β e v k (fun w => thermalScore β w a) (scoreBudget e) := by
  have ha : Admissible β e v (fun w => thermalScore β w a) (scoreBudget e) := by
    refine ⟨by simp only [thermalScore,ContinuousMap.coe_mk,pairing]; fun_prop,
      fun q _ => thermalScore_estimate he (by linarith) v a q⟩
  cases k with
  | zero => exact ha
  | succ k =>
    refine ⟨ha, fun c => ⟨markTest 4 (a.1*c.1), fun w q => ?_,
      contact_test hβ he k (by norm_num) (le_refl _) v _⟩⟩
    apply (WilsonKernelOutputResponse.hasDerivAt_mark_flow (4*Real.sqrt β) a.1 c q w).congr_deriv
    simp only [markTest,ContinuousMap.coe_mk,mark]
    ring

lemma one_test (β : ℝ) (v : SU2) (k : ℕ) : TestJet β 0 v k 1 1 := by
  have ht (k : ℕ) : TestJet β 0 v k 0 1 := by
    have hv : Admissible β 0 v 0 1 := ⟨continuous_const, by simp [envelope]⟩
    induction k with
    | zero => exact hv
    | succ k ih =>
      refine ⟨hv, fun _ => ⟨0,fun _ _ => ?_,ih⟩⟩
      simp only [Pi.zero_apply,ContinuousMap.zero_apply,mul_zero]
      exact hasDerivAt_const _ _
  have hv : Admissible β 0 v 1 1 := ⟨continuous_const, by simp [envelope]⟩
  cases k with
  | zero => exact hv
  | succ k =>
    refine ⟨hv, fun _ => ⟨0,fun _ _ => ?_,ht k⟩⟩
    simp only [Pi.zero_apply,ContinuousMap.zero_apply,mul_zero]
    exact hasDerivAt_const _ _

lemma TestJet.relax (h : TestJet β d v k G C) (hβ : 0 ≤ β) (hc : 0 ≤ C) (he : d ≤ e) :
    TestJet β e v k G C := by
  induction k generalizing G
  all_goals
    have hv : Admissible β e v G C := by
      refine ⟨h.val.1,fun q hq => (h.val.2 q hq).trans ?_⟩
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by gcongr)) hc
  case zero => exact hv
  case succ k ih =>
    refine ⟨hv,fun a => ?_⟩
    obtain ⟨H,hH,hh⟩ := h.2 a
    exact ⟨H,hH,ih hh⟩

abbrev Tag (n : ℕ) := C(Field (doubleIndex n),ℝ)

def mass (β : ℝ) (V : Field n) := ∫ Y, posterior β V Y

lemma mass_pos (β : ℝ) (V : Field n) : 0 < mass β V :=
  coarseDensity_pos _ _ _ (coarseDensity_pos _ _ _ (wilsonDensity_pos _ β)) V

/-- Only the numerator varies. The reference mass is at the base field. -/
def moment (β : ℝ) (l : Link 4 n) (V : Field n) (B : Tag n) (G : Test) (U : Field n) :=
  (∫ Y, posterior β U Y * (B Y * G (U l) (mean Y l))) / mass β V

open WilsonIncomingMixedResponse (continuous_posteriorWeight_rotate hasDerivAt_posteriorWeight_rotate)

private lemma mark_along {a : Frame}
    (h : ∀ w q, HasDerivAt (fun t => G (flow a t*w) q) (Real.sqrt β * H w q) 0)
    (w : SU2) (q : ℍ) (t : ℝ) :
    HasDerivAt (fun r => G (flow a r*w) q) (Real.sqrt β * H (flow a t*w) q) t := by
  have hh := (h (flow a t*w) q).comp_of_eq t ((hasDerivAt_id' t).sub_const t) ((sub_self t).symm)
  simp only [Function.comp_def,← mul_assoc,← flow_add,sub_add_cancel,mul_one] at hh
  exact hh

def nextTest (β : ℝ) (G H : Test) (a : Frame) : Test :=
  H + G * (fun w => thermalScore β w a)

/-- Product differentiation appends the score on the right and keeps
the direct response H of the old observable. -/
lemma moment_derivative (l : Link 4 n) (V : Field n) (B : Tag n) (hβ : 0 ≤ β)
    (hG : Continuous (fun z : SU2 × ℍ => G z.1 z.2))
    (hH : Continuous (fun z : SU2 × ℍ => H z.1 z.2))
    (a : Frame)
    (h : ∀ w q, HasDerivAt (fun t => G (flow a t*w) q) (Real.sqrt β * H w q) 0)
    (U : Field n) :
    HasDerivAt (fun t => moment β l V B G (rotateLink l a t U))
      (Real.sqrt β * moment β l V B (nextTest β G H a) U) 0 := by
  let I := fun (F : Test) (t : ℝ) (Y : Field (doubleIndex n)) =>
    posterior β (rotateLink l a t U) Y * (B Y * F (flow a t * U l) (mean Y l))
  let J := nextTest β G H a
  have hj : Continuous (fun z : SU2 × ℍ => J z.1 z.2) :=
    hH.add (hG.mul (show Continuous (fun z : SU2 × ℍ => thermalScore β z.1 a z.2) by
      simp only [thermalScore,ContinuousMap.coe_mk,pairing]; fun_prop))
  have hi (F : Test) (hf : Continuous (fun z : SU2 × ℍ => F z.1 z.2)) :
      Continuous (I F).uncurry :=
    (continuous_posteriorWeight_rotate (4*β) (coupledDensity (doubleIndex n) 4 β) U l a).mul
      ((B.continuous.comp continuous_snd).mul (hf.comp
        (((WilsonKernelOutputResponse.continuous_flow a).comp continuous_fst |>.mul_const (U l)).prodMk
          ((continuous_mean l).comp continuous_snd))))
  have hd (t : ℝ) (Y : Field (doubleIndex n)) :
      HasDerivAt (fun x => I G x Y) (Real.sqrt β * I J t Y) t := by
    have hw := hasDerivAt_posteriorWeight_rotate (4*β) (coupledDensity (doubleIndex n) 4 β) U l a t Y
    have hs : WilsonIncomingMixedResponse.outputScore (4*β) l a (rotateLink l a t U) Y =
        Real.sqrt β * thermalScore β (flow a t * U l) a (mean Y l) := by
      simp only [WilsonIncomingMixedResponse.outputScore,thermalScore,ContinuousMap.coe_mk,
        rotateLink,ite_true,mark]
      rw [← mul_assoc (Real.sqrt β) (4*Real.sqrt β), show Real.sqrt β * (4*Real.sqrt β) = 4*β by
        rw [mul_left_comm,← sq,Real.sq_sqrt hβ]]
    rw [hs] at hw
    apply (hw.mul ((mark_along h (U l) (mean Y l) t).const_mul (B Y))).congr_deriv
    simp only [I,J,nextTest,Pi.add_apply,Pi.mul_apply,ContinuousMap.mul_apply,
      ContinuousMap.add_apply,posterior]
    ring
  have ht := Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous
    volume (I G) (fun t Y => Real.sqrt β * I J t Y) (hi _ hG) ((hi _ hj).const_mul _) hd 0
  rw [integral_const_mul] at ht
  have ht' := ht.div_const (mass β V)
  rw [mul_div_assoc] at ht'
  unfold moment
  simp only [show ∀ t, rotateLink l a t U l = flow a t * U l by simp [rotateLink]]
  simp only [I, rotateLink_zero, WilsonKernelOutputResponse.flow_zero,one_mul] at ht'
  exact ht'

def amplification (δ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => (1 + 2^k * scoreBudget δ) * amplification δ k

lemma one_le_amplification (he : 0 < e) (k : ℕ) : 1 ≤ amplification e k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [amplification]
    exact one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (by positivity [scoreBudget_pos he])) ih

/-- All differentiated marks still fit the original single-link test.
The budget d + kδ controls the exponent, not the numerical constant. -/
theorem moment_jet {B : Tag n} {P : ℝ} (hβ : 1 ≤ β) (he : 0 < e) (hp : 0 ≤ P)
    (hbase : ∀ (g : C(ℍ,ℝ)), ProbeBound 1 β (V l) g →
      |moment β l V B (fun _ => g) V| ≤ P)
    (hg : TestJet β d (V l) k G C) (hc : 0 < C)
    (hd : d + k*e ≤ source 1) :
    Jet β l V k (moment β l V B G) (C * amplification e k * P) := by
  induction k generalizing G C d
  all_goals
    have hh : d ≤ source 1 := by
      exact (le_add_of_nonneg_right (by positivity)).trans hd
    have hm : |moment β l V B G V| ≤ C * P := by
      have hb : ProbeBound 1 β (V l) (C⁻¹ • G (V l)) := by
        intro q hq
        rw [ContinuousMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hc),
          inv_mul_le_iff₀ hc]
        exact ((hg.relax (by linarith) hc.le hh).val.2 q hq)
      have h := hbase _ hb
      have hi : moment β l V B (fun _ => C⁻¹ • G (V l)) V = C⁻¹ * moment β l V B G V := by
        simp only [moment,ContinuousMap.smul_apply,smul_eq_mul]
        simp_rw [mul_left_comm (B _) C⁻¹, mul_left_comm (posterior β V _) C⁻¹]
        rw [integral_const_mul,mul_div_assoc]
      rwa [hi,abs_mul,abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc] at h
  case zero =>
    rw [amplification,mul_one]
    exact hm
  case succ k ih =>
    refine ⟨hm.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hc.le (one_le_amplification he _)) hp),fun a => ?_⟩
    obtain ⟨H,hH,hh'⟩ := hg.2 a
    refine ⟨moment β l V B (nextTest β G H a),moment_derivative l V B (by linarith) hg.val.1 hh'.val.1 a hH,?_⟩
    have hn := (hh'.relax (by linarith) hc.le (le_add_of_nonneg_right he.le)).add
      (hg.lower.mul (score_test hβ he k _ a) hc.le (scoreBudget_pos he).le)
    refine (ih hn (by positivity [scoreBudget_pos he]) ?_).mono ?_
    · push_cast at hd
      linarith
    · rw [amplification]
      exact le_of_eq (by ring)

open WilsonBlockElimination (expectation expectation_sub expectation_const_mul expectation_one)
open WilsonIncomingMixedResponse (posteriorWeight_pos)

def center (β : ℝ) (V : Field n) (p : Face n) (f : C(ℝ,ℝ)) : Tag n :=
  faceTag p f - ContinuousMap.const _ (response β p f V)

lemma moment_center (β : ℝ) (l : Link 4 n) (V : Field n) (p : Face n) (f : C(ℝ,ℝ))
    (g : C(ℍ,ℝ)) :
    moment β l V (center β V p f) (fun _ => g) V =
      WilsonBlockElimination.covariance volume (posterior β V) (faceTag p f) (probe l g) := by
  change expectation volume (posterior β V) (center β V p f * probe l g) = _
  rw [center,sub_mul,expectation_sub,expectation_const_mul]
  rfl

lemma moment_one_le (h : Regular 1 β r u θ V) (l : Link 4 n)
    (g : C(ℍ,ℝ)) (hg : ProbeBound 1 β (V l) g) :
    |moment β l V 1 (fun _ => g) V| ≤ meanCost 1 u := by
  change |expectation volume (posterior β V) (1 * probe l g)| ≤ _
  rw [one_mul,posterior_rooted β V (probe l g)
    (fun Y => congrArg g (SU2WilsonAveragedGauge.mean_gaugeFix Y l))]
  exact mean_le_fourth _ ((probe l g).comp (current 1 V)) (probe_fourth h l hg)

lemma moment_one (β : ℝ) (l : Link 4 n) (V U : Field n) :
    moment β l V 1 1 U = mass β U / mass β V := by
  simp [moment,mass]

def contrast (β : ℝ) (V : Field n) (p : Face n) (f : C(ℝ,ℝ)) (U : Field n) :=
  response β p f U - response β p f V

lemma contrast_eq (β : ℝ) (l : Link 4 n) (V : Field n) (p : Face n) (f : C(ℝ,ℝ)) :
    contrast β V p f = moment β l V (center β V p f) 1 * (moment β l V 1 1)⁻¹ := by
  funext U
  have hp : ∀ Y, 0 < posterior β U Y := posteriorWeight_pos _ _
    (coarseDensity_pos _ _ _ (wilsonDensity_pos _ β)) _
  have hx : contrast β V p f U = expectation volume (posterior β U) (center β V p f) := by
    rw [center,expectation_sub]
    rw [show expectation volume (posterior β U) (ContinuousMap.const _ (response β p f V)) =
        response β p f V by
      simpa only [mul_one,expectation_one _ _ hp] using expectation_const_mul volume
        (posterior β U) 1 (response β p f V)]
    rfl
  rw [hx,Pi.mul_apply,Pi.inv_apply,moment_one]
  simp only [moment,Pi.one_apply,ContinuousMap.one_apply,mul_one]
  change (∫ Y, posterior β U Y * center β V p f Y) / mass β U = _
  field_simp [(mass_pos β V).ne',(mass_pos β U).ne']

def responseCost (δ u : ℝ) (k : ℕ) :=
  2^k * amplification δ k * Jet.inverseCost (amplification δ k * meanCost 1 u) k

/-- All orders through k, with a split δ of the probe exponent per slot.
The centered numerator retains the same exponential spatial rate for
every ordered derivative on this link. -/
theorem contrast_jet (h : Regular 1 β r u θ V) (hβ : 1 ≤ β)
    (he : 0 < e) (hk : k*e ≤ source 1) (p : Face n) {f : C(ℝ,ℝ)}
    (hf : Omitted 1 β b f) (l : Link 4 n) :
    Jet β l V k (contrast β V p f)
      (responseCost e u k * (price 1 r u b * Real.exp (-rate 1 * dist (anchor p) l))) := by
  have ht := one_test β (V l) k
  have hd : 0 + k*e ≤ source 1 := by simpa using hk
  have hM : 0 ≤ meanCost 1 u := by unfold meanCost; positivity
  have hn := moment_jet hβ he hM (moment_one_le h l) ht zero_lt_one hd
  rw [one_mul] at hn
  have hN := hn.inv (fun U => by
    rw [moment_one]; exact div_pos (mass_pos β U) (mass_pos β V)) (by
      rw [moment_one,div_self (mass_pos β V).ne']; norm_num)
  have hc : ∀ g, ProbeBound 1 β (V l) g →
      |moment β l V (center β V p f) (fun _ => g) V| ≤
        price 1 r u b * Real.exp (-rate 1 * dist (anchor p) l) := by
    intro g hg
    rw [moment_center]
    exact signed_wilson h p l hf hg
  have hD := moment_jet hβ he (by positivity [price_pos 1 r u b]) hc ht zero_lt_one hd
  rw [contrast_eq β l]
  exact (hD.mul hN).mono (by unfold responseCost; exact le_of_eq (by ring))

lemma Jet.const (β : ℝ) (l : Link 4 n) (V : Field n) (k : ℕ) {c : ℝ} (hc : |c| ≤ C) :
    Jet β l V k (fun _ => c) C := by
  induction k generalizing c with
  | zero => exact hc
  | succ k ih =>
    refine ⟨hc,fun _ => ⟨fun _ => 0,fun _ => ?_,
      ih (by rw [abs_zero]; exact (abs_nonneg _).trans hc)⟩⟩
    rw [mul_zero]
    exact hasDerivAt_const _ _

lemma ratio_pos (β : ℝ) (p : Face n) (f : C(ℝ,ℝ)) (hf : ∀ y, 0 ≤ y → y ≤ 2 → -1 < f y)
    (U : Field n) : 0 < ratio β p f U := by
  have hw : ∀ Y, 0 < coupledDensity (doubleIndex n) 4 β Y :=
    coarseDensity_pos _ _ _ (wilsonDensity_pos (doubleIndex n) β)
  refine div_pos (coarseDensity_pos _ _ _ (fun Y => mul_pos (hw Y) ?_) U) ?_
  · change 0 < 1 + f (SU2WilsonAssembly.ScaleTwo.plaquetteAction p Y)
    rw [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
    have hy := SU2WilsonBlockIntegration.potential_bounds (holonomy
      (fun i => Y (linkAt p i)))
    linarith only [hf _ hy.1 hy.2]
  · exact coarseDensity_pos _ _ _ hw U

lemma attenuation_le_one (hb : 4*u ≤ b) : attenuation 1 u b ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (source_pos 1).le (sub_nonpos.mpr hb)) (by norm_num))

lemma responseCost_nonneg (he : 0 < e) (u : ℝ) (k : ℕ) : 0 ≤ responseCost e u k := by
  have ha := zero_le_one.trans (one_le_amplification he k)
  have hc : 0 ≤ meanCost 1 u := by unfold meanCost; positivity
  exact mul_nonneg (by positivity) (Jet.inverseCost_nonneg (mul_nonneg ha hc) k)

def logCost (δ r u : ℝ) (k : ℕ) :=
  2^k * responseCost δ u k *
    Jet.inverseCost (2 + responseCost δ u k * prefactor 1 r u) k

def logContrast (β : ℝ) (V : Field n) (p : Face n) (f : C(ℝ,ℝ)) (U : Field n) :=
  logChange β p f U - logChange β p f V

lemma prefactor_pos (j : ℕ) (r u : ℝ) : 0 < prefactor j r u := by
  unfold prefactor
  positivity

lemma logCost_nonneg (he : 0 < e) (r u : ℝ) (k : ℕ) : 0 ≤ logCost e r u k := by
  have hc := responseCost_nonneg he u k
  exact mul_nonneg (by positivity) (Jet.inverseCost_nonneg (by positivity [prefactor_pos 1 r u]) k)

lemma inv_ratio_jet (h : Regular 1 β r u θ V) (hβ : 1 ≤ β)
    (he : 0 < e) (hk : k*e ≤ source 1) (p : Face n) {f : C(ℝ,ℝ)}
    (hf : Omitted 1 β b f) (hp : ∀ y, 0 ≤ y → y ≤ 2 → -1 < f y)
    (hb : 4*u ≤ b) (hb' : cutoff 1 u (meanCost 1 u) (1/2) ≤ b) (l : Link 4 n) :
    Jet β l V k (ratio β p f)⁻¹
      (Jet.inverseCost (2 + responseCost e u k * prefactor 1 r u) k) := by
  have hc := contrast_jet h hβ he hk p hf l
  have hh := ratio_half h p hf hb'
  have hu : |ratio β p f V| ≤ 2 := by
    have hs := (response_le h p hf).trans (spend 1 u _ (by norm_num) hb')
    rw [abs_of_pos (ratio_pos β p f hp V),ratio_eq]
    linarith only [(abs_le.mp hs).2]
  have hr : Jet β l V k (ratio β p f) (2 + responseCost e u k * prefactor 1 r u) := by
    have hid : ratio β p f = (fun _ => ratio β p f V) + contrast β V p f := by
      funext U
      rw [Pi.add_apply,ratio_eq,ratio_eq,contrast]
      ring
    rw [hid]
    apply ((Jet.const β l V k hu).add hc).mono
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (responseCost_nonneg he _ _)
    have hd := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (rate_pos 1).le) (dist_nonneg : 0 ≤ dist (anchor p) l))
    exact (mul_le_of_le_one_right (price_pos _ _ _ _).le hd).trans
      (mul_le_of_le_one_left (prefactor_pos _ _ _).le (attenuation_le_one hb))
  exact hr.inv (ratio_pos β p f hp) hh

/-- Transfer to the finite log change, including the derivative of
the new normalization. No smallness hypothesis on the negative part
of the log tilt is required. -/
theorem log_jet (h : Regular 1 β r u θ V) (hβ : 1 ≤ β)
    (he : 0 < e) (hk : k*e ≤ source 1) (p : Face n) {f : C(ℝ,ℝ)}
    (hf : Omitted 1 β b f) (hp : ∀ y, 0 ≤ y → y ≤ 2 → -1 < f y)
    (hb : 4*u ≤ b) (hb' : cutoff 1 u (meanCost 1 u) (1/2) ≤ b) (l : Link 4 n) :
    Jet β l V k (logContrast β V p f)
      (logCost e r u k * (price 1 r u b * Real.exp (-rate 1 * dist (anchor p) l))) := by
  have hc := contrast_jet h hβ he hk p hf l
  have hi := inv_ratio_jet h hβ he hk p hf hp hb hb' l
  have hx : |logContrast β V p f V| ≤
      logCost e r u k * (price 1 r u b * Real.exp (-rate 1 * dist (anchor p) l)) := by
    rw [logContrast,sub_self,abs_zero]
    exact mul_nonneg (logCost_nonneg he _ _ _) (by positivity [price_pos 1 r u b])
  cases k with
  | zero => exact hx
  | succ k =>
    refine ⟨hx,fun a => ?_⟩
    obtain ⟨F,hF,hf'⟩ := hc.2 a
    refine ⟨-(F*(ratio β p f)⁻¹), fun U => ?_, (hf'.mul hi.lower).neg.mono ?_⟩
    · have hd : HasDerivAt (fun t => ratio β p f (rotateLink l a t U)) (Real.sqrt β * F U) 0 := by
        have ht := (hF U).const_add (ratio β p f V)
        apply ht.congr_of_eventuallyEq
        exact Filter.Eventually.of_forall fun t => by
          simp only [ratio_eq,contrast]; ring
      apply ((hd.log (by simpa only [rotateLink_zero] using
        (ratio_pos β p f hp U).ne')).neg.sub_const (logChange β p f V)).congr_deriv
      simp only [Pi.neg_apply,Pi.mul_apply,Pi.inv_apply,rotateLink_zero,div_eq_mul_inv]
      ring
    · rw [logCost]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ k))
          hf'.nonneg) hi.lower.nonneg).trans_eq (by simp only [Nat.succ_eq_add_one]; ring)

lemma Jet.scale {F : Field n → ℝ} (h : Jet β l V k F C) {c : ℝ} (hc : |c| ≤ 1) :
    Jet β l V k (fun U => c * F U) C := by
  induction k generalizing F
  all_goals
    have hh : |c * F V| ≤ C := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans h.bound
  case zero => exact hh
  case succ k ih =>
    refine ⟨hh,fun a => ?_⟩
    obtain ⟨G,hd,hg⟩ := h.2 a
    refine ⟨fun U => c * G U,fun U => ?_,ih hg⟩
    exact ((hd U).const_mul c).congr_deriv (by ring)

/-- Numerator insertion g under the density ratio 1+P f. -/
def quotient (β : ℝ) (p : Face n) (f g : C(ℝ,ℝ)) (U : Field n) :=
  response β p g U / ratio β p f U

theorem quotient_jet (h : Regular 1 β r u θ V) (hβ : 1 ≤ β)
    (he : 0 < e) (hk : k*e ≤ source 1) (p : Face n) {f g : C(ℝ,ℝ)}
    (hf : Omitted 1 β b f) (hg : Omitted 1 β b g) (hp : ∀ y, 0 ≤ y → y ≤ 2 → -1 < f y)
    (hb : 4*u ≤ b) (hb' : cutoff 1 u (meanCost 1 u) (1/2) ≤ b) (l : Link 4 n) :
    Jet β l V k (fun U => quotient β p f g U - quotient β p f g V)
      (2 * logCost e r u k * (price 1 r u b * Real.exp (-rate 1 * dist (anchor p) l))) := by
  let c := quotient β p f g V
  have hc : |-c| ≤ 1 := by
    rw [abs_neg,show c = response β p g V / ratio β p f V from rfl,abs_div,
      abs_of_pos (ratio_pos β p f hp V),div_le_iff₀ (ratio_pos β p f hp V),one_mul]
    exact ((response_le h p hg).trans (spend 1 u _ (by norm_num) hb')).trans (ratio_half h p hf hb')
  have hj := (contrast_jet h hβ he hk p hg l).add ((contrast_jet h hβ he hk p hf l).scale hc)
  have hi := inv_ratio_jet h hβ he hk p hf hp hb hb' l
  have hid : (fun U => quotient β p f g U - quotient β p f g V) =
      (contrast β V p g + fun U => -c * contrast β V p f U) * (ratio β p f)⁻¹ := by
    funext U
    have hu : 0 < 1 + response β p f U := by rw [← ratio_eq]; exact ratio_pos _ _ _ hp _
    have hv : 0 < 1 + response β p f V := by rw [← ratio_eq]; exact ratio_pos _ _ _ hp _
    simp only [c,Pi.add_apply,Pi.mul_apply,Pi.inv_apply,contrast,quotient,ratio_eq]
    field_simp
    ring
  rw [hid]
  exact (hj.mul hi).mono (by rw [logCost]; exact le_of_eq (by ring))

/-- The first list element acts first. The order also fixes the
multiplication order of generators at a contact. -/
def ordered (β : ℝ) (l : Link 4 n) : List Frame → (Field n → ℝ) → Field n → ℝ
  | [], F => F
  | a::w, F => ordered β l w
      (fun U => deriv (fun t => F (rotateLink l a t U)) 0 / Real.sqrt β)

lemma ordered_step (hβ : 0 < β) (l : Link 4 n) (a : Frame) (w : List Frame)
    {F G : Field n → ℝ} (hd : ∀ U, HasDerivAt (fun t => F (rotateLink l a t U))
      (Real.sqrt β * G U) 0) :
    ordered β l (a::w) F = ordered β l w G := by
  rw [ordered]
  congr 1
  funext U
  rw [(hd U).deriv,mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hβ).ne']

lemma Jet.ordered_le {F : Field n → ℝ} (h : Jet β l V k F C) (hβ : 0 < β)
    (w : List Frame) (hw : w.length ≤ k) : |ordered β l w F V| ≤ C := by
  induction k generalizing F w with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (by omega : w.length = 0)]
    exact h.bound
  | succ k ih =>
    cases w with
    | nil => exact h.bound
    | cons a w =>
      obtain ⟨G,hd,hg⟩ := h.2 a
      rw [ordered_step hβ _ _ _ hd]
      exact ih hg w (Nat.le_of_succ_le_succ hw)

lemma Jet.ordered_add {F G : Field n → ℝ} (h : Jet β l V k F C) (g : Jet β l V k G D)
    (hβ : 0 < β) (w : List Frame) (hw : w.length ≤ k) :
    ordered β l w (F+G) V = ordered β l w F V + ordered β l w G V := by
  induction k generalizing F G w with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (by omega : w.length = 0)]
    rfl
  | succ k ih =>
    cases w with
    | nil => rfl
    | cons a w =>
      obtain ⟨F',hF',hf⟩ := h.2 a
      obtain ⟨G',hG',hg⟩ := g.2 a
      have hd (U : Field n) : HasDerivAt (fun t => (F+G) (rotateLink l a t U))
          (Real.sqrt β * (F'+G') U) 0 := by
        rw [Pi.add_apply, mul_add]
        exact (hF' U).add (hG' U)
      rw [ordered_step hβ _ _ _ hd,ordered_step hβ _ _ _ hF',ordered_step hβ _ _ _ hG']
      exact ih hf hg w (Nat.le_of_succ_le_succ hw)

lemma ordered_shift {β : ℝ} (l : Link 4 n) (w : List Frame) (hw : w ≠ [])
    (F : Field n → ℝ) (c : ℝ) :
    ordered β l w (fun U => F U - c) = ordered β l w F := by
  cases w with
  | nil => contradiction
  | cons a w =>
    rw [ordered,ordered]
    congr 1
    funext U
    rw [deriv_sub_const]

/-- The character used to complete the quadratic jet. -/
def character (l : Link 4 n) (z : SU2) (c : ℝ) (U : Field n) :=
  mark c z (1:ℍ) (U l)

lemma character_step (hβ : 0 < β) (l : Link 4 n) (z : SU2) (c : ℝ) (a : Frame)
    (U : Field n) :
    HasDerivAt (fun t => character l z c (rotateLink l a t U))
      (Real.sqrt β * character l (z*a.1) (c/Real.sqrt β) U) 0 := by
  simp only [character,rotateLink,ite_true]
  apply (WilsonKernelOutputResponse.hasDerivAt_mark_flow c z a 1 (U l)).congr_deriv
  unfold mark
  rw [← mul_assoc, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hβ).ne']

lemma character_jet (hβ : 1 ≤ β) (l : Link 4 n) (V : Field n) (k : ℕ) (z : SU2) (c : ℝ) :
    Jet β l V k (character l z c) |c| := by
  have hc (z : SU2) (c : ℝ) : |character l z c V| ≤ |c| := by
    have hh := abs_pairing_le (z*V l) 1
    rw [norm_one] at hh
    rw [character,mark,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hh
  induction k generalizing c z with
  | zero => exact hc _ _
  | succ k ih =>
    refine ⟨hc _ _,fun a => ⟨_,character_step (by linarith) l z c a, (ih _ _).mono ?_⟩⟩
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg β)]
    exact div_le_self (abs_nonneg _) (Real.one_le_sqrt.mpr hβ)

lemma ordered_character_le (hβ : 1 ≤ β) (l : Link 4 n) (V : Field n) (w : List Frame)
    (hw : 2 ≤ w.length) (c : ℝ) :
    |ordered β l w (character l 1 (β*c)) V| ≤ |c| := by
  have hb : 0 < β := by linarith
  obtain ⟨a,a',w,rfl⟩ : ∃ a a' w', w = a::a'::w' := by
    cases w with
    | nil => simp at hw
    | cons a w => cases w <;> simp_all
  rw [ordered_step hb _ _ _ (character_step hb l _ _ _),
    ordered_step hb _ _ _ (character_step hb l _ _ _),
    show β*c/Real.sqrt β/Real.sqrt β = c by
      rw [div_eq_iff (Real.sqrt_pos.mpr hb).ne',div_eq_iff (Real.sqrt_pos.mpr hb).ne',
        mul_assoc,← sq,Real.sq_sqrt hb.le,mul_comm]]
  exact (character_jet hβ l V w.length _ _).ordered_le hb w le_rfl

/-- The one-cycle test uses the identity exterior and the chosen chord
as cycle coordinate. The vacuum and the complete quadratic character
are removed. The coefficient uses thermal second derivatives. -/
def completed (β : ℝ) (l : Link 4 n) (a : Frame) (F : Field n → ℝ) (U : Field n) : ℝ :=
  let c := ordered β l [a,a] F 1
  F U - F 1 - (β*c - character l 1 (β*c) U)

lemma completed_le (hβ : 1 ≤ β) (l : Link 4 n) (V : Field n) (a : Frame)
    (F : Field n → ℝ)
    (h : Jet β l V k (fun U => F U - F V) C)
    (h₀ : Jet β l 1 k (fun U => F U - F 1) C)
    (w : List Frame) (hw : 2 ≤ w.length) (hk : w.length ≤ k) :
    |ordered β l w (completed β l a F) V| ≤ 2*C := by
  let c := ordered β l [a,a] F 1
  have hb : 0 < β := by linarith
  have hc : |c| ≤ C := by
    have hu := h₀.ordered_le hb [a,a] (hw.trans hk)
    rw [ordered_shift _ _ (by simp)] at hu
    exact hu
  have he : completed β l a F = fun U =>
      ((fun X => F X - F V) + character l 1 (β*c)) U - (F 1 - F V + β*c) := by
    funext U
    simp only [completed,Pi.add_apply,c]
    ring
  rw [he,ordered_shift _ _ (by intro he; simp [he] at hw),
    h.ordered_add (character_jet hβ l V k 1 (β*c)) hb w hk,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (h.ordered_le hb w hk)
    ((ordered_character_le hβ l V w hw c).trans hc))

/-- The same exponent is reserved for each of the four possible slots. -/
def share := source 1 / 4

lemma share_pos : 0 < share := by unfold share; positivity [source_pos 1]

lemma share_le : (4:ℕ)*share ≤ source 1 := by unfold share; push_cast; linarith

def cycleCost (r u : ℝ) :=
  (responseCost share u 4 + 2 * logCost share r u 4) * prefactor 1 r u

lemma cycleCost_nonneg (r u : ℝ) : 0 ≤ cycleCost r u :=
  mul_nonneg (add_nonneg (responseCost_nonneg share_pos u 4)
    (mul_nonneg (by norm_num) (logCost_nonneg share_pos r u 4)))
    (prefactor_pos _ _ _).le

/-- A linear response, a finite change, or a mark at a changed prior.
A finite change uses a positive factor 1+f. -/
inductive LocalChange (β b : ℝ) (p : Face n) : (Field n → ℝ) → Prop
  | linear (f : C(ℝ,ℝ)) (hf : Omitted 1 β b f) : LocalChange β b p (response β p f)
  | finite (f : C(ℝ,ℝ)) (hf : Omitted 1 β b f) (hp : ∀ y, 0 ≤ y → y ≤ 2 → -1 < f y) :
      LocalChange β b p (logChange β p f)
  | marked (f g : C(ℝ,ℝ)) (hf : Omitted 1 β b f) (hg : Omitted 1 β b g)
      (hp : ∀ y, 0 ≤ y → y ≤ 2 → -1 < f y) : LocalChange β b p (quotient β p f g)

lemma LocalChange.jet (h : Regular 1 β r u θ V) (hβ : 1 ≤ β) (hb : 4*u ≤ b)
    (hb' : cutoff 1 u (meanCost 1 u) (1/2) ≤ b) (p : Face n) {F : Field n → ℝ}
    (hf : LocalChange β b p F) (l : Link 4 n) :
    Jet β l V 4 (fun U => F U - F V)
      (attenuation 1 u b * cycleCost r u * Real.exp (-rate 1 * dist (anchor p) l)) := by
  rw [cycleCost,show ∀ x y z t : ℝ, x*(y*z)*t = y*(x*z*t) by intros;ring]
  have hl := logCost_nonneg share_pos r u 4
  have hc := responseCost_nonneg share_pos u 4
  cases hf with
  | linear f hf =>
    exact (contrast_jet h hβ share_pos share_le p hf l).mono
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (mul_nonneg (price_pos _ _ _ _).le (Real.exp_nonneg _)))
  | finite f hf hp =>
    apply (log_jet h hβ share_pos share_le p hf hp hb hb' l).mono
    exact mul_le_mul_of_nonneg_right (by linarith only [hl,hc])
      (mul_nonneg (price_pos _ _ _ _).le (Real.exp_nonneg _))
  | marked f g hf hg hp =>
    exact (quotient_jet h hβ share_pos share_le p hf hg hp hb hb' l).mono
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (responseCost_nonneg share_pos u 4))
        (mul_nonneg (price_pos _ _ _ _).le (Real.exp_nonneg _)))

lemma Regular.flat (h : Regular 1 β r u θ V) : Regular 1 β r u θ (1 : Field n) :=
  { h with field := fun _ => by simpa [holonomy] using h.nonneg }

variable {R A q : ℝ}

/-- The two orders can test different points, with independent
frames in every slot. A is the external spatial support weight.
R is the radius in thermal units. -/
def charge (β R A : ℝ) (l : Link 4 n) (p : Face n) (F : Field n → ℝ)
    (a : Frame) (U V : Field n) (s t : List Frame) :=
  A * Real.exp (rate 1/2 * dist (anchor p) l) *
    (R^3 * |ordered β l s (completed β l a F) U| +
     R^4 * |ordered β l t (completed β l a F) V|)

def unitCost (r u R A : ℝ) := A * (R^3 + R^4) * 2 * cycleCost r u

def facePrice (r u b R A : ℝ) (l : Link 4 n) (p : Face n) :=
  attenuation 1 u b * unitCost r u R A * Real.exp (-(rate 1/2) * dist (anchor p) l)

def totalCost (r u R A : ℝ) :=
  unitCost r u R A * (256 * exponentialVolumeBound 4 (rate 1/2))

def cycleCutoff (r u R A q : ℝ) :=
  max (4*u) (max (cutoff 1 u (meanCost 1 u) (1/2)) (cutoff 1 u (totalCost r u R A) q))

lemma unitCost_nonneg (r u : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A) : 0 ≤ unitCost r u R A := by
  unfold unitCost
  positivity [cycleCost_nonneg r u]

lemma facePrice_nonneg (r u b : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A) (l : Link 4 n) (p : Face n) :
    0 ≤ facePrice r u b R A l p := by
  unfold facePrice attenuation
  positivity [unitCost_nonneg r u hR hA]

theorem charge_le {U : Field n} (h : Regular 1 β r u θ V) (hu : Regular 1 β r u θ U)
    (hβ : 1 ≤ β) (hR : 0 ≤ R) (hA : 0 ≤ A) (hb : cycleCutoff r u R A q ≤ b)
    (l : Link 4 n) (p : Face n) {F : Field n → ℝ} (hf : LocalChange β b p F)
    (a : Frame) {s t : List Frame} (hs : s.length = 3) (ht : t.length = 4) :
    charge β R A l p F a U V s t ≤ facePrice r u b R A l p := by
  obtain ⟨hb₀,hb₁,_⟩ := (show 4*u ≤ b ∧ cutoff 1 u (meanCost 1 u) (1/2) ≤ b ∧
    cutoff 1 u (totalCost r u R A) q ≤ b by simpa only [cycleCutoff,max_le_iff] using hb)
  have hc := hf.jet h.flat hβ hb₀ hb₁ p l
  have h₃ := completed_le hβ l U a F (hf.jet hu hβ hb₀ hb₁ p l) hc s (by omega) (by omega)
  have h₄ := completed_le hβ l V a F (hf.jet h hβ hb₀ hb₁ p l) hc t (by omega) (by omega)
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ R^3))
    (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ R^4)))
    (by positivity : 0 ≤ A * Real.exp (rate 1/2 * dist (anchor p) l))).trans_eq ?_
  unfold facePrice unitCost
  rw [show -(rate 1/2) * dist (anchor p) l =
      rate 1/2 * dist (anchor p) l + -rate 1 * dist (anchor p) l by ring,Real.exp_add]
  ring

lemma sum_facePrice (hR : 0 ≤ R) (hA : 0 ≤ A) (hq : 0 < q)
    (hb : cycleCutoff r u R A q ≤ b) (l : Link 4 n) :
    ∑ p : Face n, facePrice r u b R A l p ≤ q := by
  have h := (max_le_iff.mp (max_le_iff.mp hb).2).2
  unfold facePrice
  rw [← mul_sum]
  refine le_trans ?_ (spend 1 u _ hq h)
  rw [totalCost,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum_face_le l (by positivity [rate_pos 1]))
    (mul_nonneg (Real.exp_nonneg _) (unitCost_nonneg r u hR hA))

/-- Prices depend only on geometry and constants. Every individual
input coefficient is charged to its first oriented link. -/
def linkPrice (r u b R A : ℝ) (l : Link 4 n) (i : Link 4 (doubleIndex n)) :=
  ∑ p : Face n, if linkAt p 0 = i then facePrice r u b R A l p else 0

/-- Dual covering for the omitted plaquette sector in one completed
cycle test. The price is chosen before the function, frames, thermal
points and coupling. No common choice of test data is needed. -/
theorem signed_cycle_cover (hR : 0 ≤ R) (hA : 0 ≤ A) (hq : 0 < q)
    (hb : cycleCutoff r u R A q ≤ b) (l : Link 4 n) :
    ∃ c : Link 4 (doubleIndex n) → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i) ≤ q ∧
    ∀ (β θ : ℝ) (U V : Field n), 1 ≤ β → Regular 1 β r u θ U → Regular 1 β r u θ V →
    ∀ (p : Face n) (F : Field n → ℝ), LocalChange β b p F →
    ∀ (a : Frame) (s t : List Frame), s.length = 3 → t.length = 4 →
      charge β R A l p F a U V s t ≤ ∑ i ∈ support p, c i := by
  have hp := facePrice_nonneg r u b hR hA l
  have hi (i : Link 4 (doubleIndex n)) : 0 ≤ linkPrice r u b R A l i :=
    sum_nonneg fun p _ => ite_nonneg (hp p) le_rfl
  refine ⟨linkPrice r u b R A l, hi, ?_, ?_⟩
  · unfold linkPrice
    rw [sum_comm]
    simpa only [sum_ite_eq, mem_univ, ite_true] using sum_facePrice hR hA hq hb l
  intro β θ U V hβ hu h p F hf a s t hs ht
  apply (charge_le h hu hβ hR hA hb l p hf a hs ht).trans
  apply le_trans _ (single_le_sum (f := linkPrice r u b R A l) (fun i _ => hi i)
    (show linkAt p 0 ∈ support p by simp [support]))
  unfold linkPrice
  exact (le_of_eq (ite_eq_left (rfl : linkAt p 0 = linkAt p 0)).symm).trans
    (single_le_sum (f := fun x : Face n =>
      if linkAt x 0 = linkAt p 0 then facePrice r u b R A l x else 0)
      (fun x _ => ite_nonneg (hp x) le_rfl) (mem_univ p))

open WilsonHistoryLocalConfinement (curvedRegularRadius curvedRegularRadius_pos curvedHessianRate
  curvedHessianRate_pos)
open WilsonReplicaExterior (curvedChartRate)
open WilsonReplicaPaths (connectionThreshold)
open WilsonReplicaChart (pathFlagBudget)

def testRadius := curvedRegularRadius 4 1/3

def fieldBudget (R : ℝ) := (4*R)^2/2

def testCutoff (R A q : ℝ) := cycleCutoff testRadius (fieldBudget R) R A q

def testFloor (R A q : ℝ) :=
  let γ := curvedHessianRate 4 1
  let a := curvedChartRate 4 1
  let u := fieldBudget R
  let r := testRadius
  max 1 (max (testCutoff R A q + 1)
    (max (4*(4194304 + 64 * Real.exp 2)/γ)
    (max (connectionThreshold 4 (a/32) (pathFlagBudget 4 1 a (r^2/2) u) u 0 r 1)
      ((4*R / (γ/1728))^2))))

/-- A whole retained ball, with no volume dependence in the floor.
The factor four allows all four boundary links to move. -/
lemma ball_regular (hR : 0 ≤ R) (hβ : testFloor R A q ≤ β)
    (hV : ∀ i, ‖quaternion (V i)-1‖ ≤ R/Real.sqrt β) :
    Regular 1 β testRadius (fieldBudget R) (4*R/Real.sqrt β) V := by
  simp only [testFloor,max_le_iff] at hβ
  obtain ⟨hb,_,ht,hc,hγ⟩ := hβ
  have hp : 0 < β := by linarith
  have hs := Real.sqrt_pos.mpr hp
  have hδ : 0 < curvedHessianRate 4 1/1728 :=
    div_pos (curvedHessianRate_pos (by norm_num) _) (by norm_num)
  refine ⟨hp,div_pos (curvedRegularRadius_pos (by norm_num) _) (by norm_num),
    by unfold testRadius; linarith, by unfold fieldBudget; positivity,ht,hc,
    by positivity, ?_, ?_, ?_⟩
  · have hh := Real.sqrt_le_sqrt hγ
    rw [Real.sqrt_sq (by positivity)] at hh
    rw [div_le_iff₀ hs,mul_comm (curvedHessianRate 4 1/1728)]
    exact (div_le_iff₀ hδ).mp hh
  · intro p
    have H := WilsonIncomingMixedResponse.plaquette_chord_le_of_link_chord V 1
      (fun i => by simpa using hV i : ∀ i, ‖quaternion (V i) - quaternion ((1:Field n) i)‖ ≤
        R/Real.sqrt β) p
    simpa [holonomy,mul_div_assoc] using H
  · rw [div_pow, Real.sq_sqrt hp.le, mul_div_cancel₀ _ hp.ne']
    exact le_rfl

/-- Uniform nonempty version of the covering certificate. The same
cutoff and floor work on every torus. -/
theorem thermal_cover (hR : 0 ≤ R) (hA : 0 ≤ A) (hq : 0 < q) (l : Link 4 n) :
    ∃ c : Link 4 (doubleIndex n) → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i) ≤ q ∧
    ∀ β, testFloor R A q ≤ β →
      Omitted 1 β (testCutoff R A q) (ramp β (testCutoff R A q)) ∧
      ramp β (testCutoff R A q) 2 = 1 ∧
      ∀ U V : Field n, (∀ i, ‖quaternion (U i)-1‖ ≤ R/Real.sqrt β) →
      (∀ i, ‖quaternion (V i)-1‖ ≤ R/Real.sqrt β) →
      ∀ (p : Face n) (F : Field n → ℝ), LocalChange β (testCutoff R A q) p F →
      ∀ (a : Frame) (s t : List Frame), s.length = 3 → t.length = 4 →
        charge β R A l p F a U V s t ≤ ∑ i ∈ support p, c i := by
  obtain ⟨c,hc,hs,h⟩ := signed_cycle_cover hR hA hq
    (le_refl (cycleCutoff testRadius (fieldBudget R) R A q)) l
  refine ⟨c,hc,hs,fun β hβ => ?_⟩
  have hh := hβ
  simp only [testFloor,max_le_iff] at hh
  have hb : 1 ≤ β := hh.1
  have ht := hh.2.1
  refine ⟨ramp_omitted _ (by linarith) _,ramp_at_two (by linarith),fun U V hu hv =>
    h β _ U V hb (ball_regular hR hβ hu) (ball_regular hR hβ hv)⟩

/-- This particular sufficient cutoff cannot handle matching input
and output balls. The comparison concerns this proof's constants. -/
theorem testCutoff_gap (R A q : ℝ) : 32 * R^2 ≤ testCutoff R A q := by
  apply le_trans _ (le_max_left _ _)
  unfold fieldBudget
  exact le_of_eq (by ring)

/-- For a linear response, even a large coefficient times βy is paid
in full sufficiently far out in the omitted region. -/
def linearCutoff (C : ℝ) := 4 * C * (256/source 1)^2

lemma linear_omitted (hβ : 0 ≤ β) {f : C(ℝ,ℝ)} (hb : linearCutoff C ≤ b)
    (hz : ∀ y, 0 ≤ y → y ≤ 2 → β*y < b → f y = 0)
    (hg : ∀ y, 0 ≤ y → y ≤ 2 → |f y| ≤ C * (β*y)) :
    Omitted 1 β b f := by
  refine ⟨hz,fun y hy hy' => ?_⟩
  by_cases hk : β*y < b
  · rw [hz y hy hy' hk,abs_zero]
    exact Real.exp_nonneg _
  let a := source 1 * (β*y)/256
  have ha : 0 ≤ a := by unfold a; positivity [source_pos 1]
  have hsq : C * (β*y) ≤ (a/2)^2 := by
    have hc := mul_le_mul_of_nonneg_right (hb.trans (not_lt.mp hk))
      (show 0 ≤ β*y by positivity)
    unfold linearCutoff at hc
    have hs := mul_le_mul_of_nonneg_right hc (sq_nonneg (source 1/512))
    convert! hs using 1
    · field_simp [(source_pos 1).ne']
      ring
    · unfold a; ring
  apply (hg y hy hy').trans (hsq.trans ?_)
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ a/2)
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (a/2))) 2
  rw [← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(a/2) = a by push_cast; ring] at he
  exact he

/-- A fixed positive fraction of a log tilt with F ≤ Cβy, with
no bound on the magnitude of the negative part needed here. -/
lemma fractional_change {F : C(ℝ,ℝ)} (p : Face n) (hβ : 0 ≤ β)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hs : (1-t)*C ≤ source 1/256)
    (hz : ∀ y, 0 ≤ y → y ≤ 2 → β*y < b → F y = 0)
    (hg : ∀ y, 0 ≤ y → y ≤ 2 → F y ≤ C * (β*y)) :
    LocalChange β b p (logChange β p (insertion F t)) := by
  apply LocalChange.finite
  · apply insertion_omitted hβ hz
    intro y hy hy'
    have ht' := mul_le_mul_of_nonneg_left (hg y hy hy') (sub_nonneg.mpr ht.2)
    have hl := mul_le_mul_of_nonneg_right hs (show 0 ≤ β*y by positivity)
    linarith only [ht',hl]
  · intro y _ _
    change -1 < Real.exp ((1-t)*F y)-1
    linarith only [Real.exp_pos ((1-t)*F y)]

/-- A common cutoff for both the unscaled linear response and a finite
fraction of the same action change. The constant C is chosen before
the plaquette and the volume. -/
theorem energy_changes {F : C(ℝ,ℝ)} (p : Face n) (hβ : 0 ≤ β) (hc : 0 < C)
    (hz : ∀ y, 0 ≤ y → y ≤ 2 → β*y < max b (linearCutoff C) → F y = 0)
    (hg : ∀ y, 0 ≤ y → y ≤ 2 → |F y| ≤ C * (β*y)) :
    LocalChange β b p (response β p F) ∧
    ∀ z, 0 ≤ z → z ≤ min 1 (source 1/(256*C)) →
      LocalChange β b p (logChange β p (insertion F (1-z))) := by
  have hh := linear_omitted hβ (le_max_right b (linearCutoff C)) hz hg
  have h₀ (y) (hy : 0 ≤ y) (hy' : y ≤ 2) (hk : β*y < b) :=
    hz y hy hy' (hk.trans_le (le_max_left _ _))
  refine ⟨.linear F ⟨h₀,hh.growth⟩,fun z hz' h => ?_⟩
  obtain ⟨hu,hd⟩ := le_min_iff.mp h
  refine fractional_change (C := C) p hβ ⟨by linarith,by linarith⟩ ?_ h₀
    (fun y hy hy' => (abs_le.mp (hg y hy hy')).2)
  have := (le_div_iff₀ (by positivity : 0 < 256*C)).mp hd
  linarith

open WilsonExtractionResponse (tilt tilt_pos)

/-- Conditional expectation of the same mark throughout the actual
interpolation, at t=1 for the original prior and t=0 for removal. -/
def moving (β : ℝ) (p : Face n) (F : C(ℝ,ℝ)) (t : ℝ) : C(Field n,ℝ) :=
  SU2WilsonAveragedBlock.project n (4*β)
    (tilt (coupledDensity (doubleIndex n) 4 β) (faceTag p F) t)
    (tilt_pos _ _ (coarseDensity_pos _ _ _ (wilsonDensity_pos _ β)) t)
    (faceTag p F)

def markedInsertion (F : C(ℝ,ℝ)) (t : ℝ) : C(ℝ,ℝ) :=
  ⟨fun y => F y * Real.exp ((1-t)*F y),by fun_prop⟩

theorem moving_eq (β : ℝ) (p : Face n) (F : C(ℝ,ℝ)) (t : ℝ) :
    ⇑(moving β p F t) = quotient β p (insertion F t) (markedInsertion F t) := by
  funext U
  let W := coupledDensity (doubleIndex n) 4 β
  let Z := WilsonIncomingMixedResponse.posteriorWeight (4*β) (tilt W (faceTag p F) t) U
  let G := faceTag p (markedInsertion F t)
  have he (Y) : Z Y * faceTag p F Y = posterior β U Y * G Y := by
    change W Y * Real.exp ((1-t)*faceTag p F Y) * density n (4*β) (U,Y) * faceTag p F Y =
      W Y * density n (4*β) (U,Y) * (faceTag p F Y * Real.exp ((1-t)*faceTag p F Y))
    ring
  rw [quotient,ratio_tilt]
  change ((∫ Y, Z Y * faceTag p F Y) / (∫ Y, Z Y)) =
    ((∫ Y, posterior β U Y * G Y) / mass β U) / ((∫ Y, Z Y) / mass β U)
  simp_rw [he]
  rw [div_div_div_cancel_right₀ (mass_pos β U).ne']

/-- For an insertion with one-sided height at most one half, the
entire interpolation is covered by the same link prices. The marked
numerator also uses the exponential envelope, at twice the energy
coefficient. -/
theorem whole_tilt {F : C(ℝ,ℝ)} (p : Face n) (hβ : 0 ≤ β) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hz : ∀ y, 0 ≤ y → y ≤ 2 → β*y < max b (linearCutoff (2*C)) → F y = 0)
    (hg : ∀ y, 0 ≤ y → y ≤ 2 → |F y| ≤ C * (β*y))
    (hu : ∀ y, 0 ≤ y → y ≤ 2 → F y ≤ 1/2) :
    LocalChange β b p (response β p F) ∧
    LocalChange β b p (logChange β p (insertion F t)) ∧
    LocalChange β b p (moving β p F t) := by
  have he (y) (hy : 0 ≤ y) (hy' : y ≤ 2) : Real.exp ((1-t)*F y) ≤ 2 := by
    have hh := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)
    apply le_trans _ (hh.trans (by norm_num))
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (hu y hy hy') (sub_nonneg.mpr ht.2)).trans
      (mul_le_of_le_one_left (by norm_num) (sub_le_self _ ht.1)))
  have hp (y : ℝ) (_ : 0 ≤ y) (_ : y ≤ 2) : -1 < insertion F t y := by
    change -1 < Real.exp ((1-t)*F y)-1
    linarith only [Real.exp_pos ((1-t)*F y)]
  have hi : Omitted 1 β b (insertion F t) := by
    refine ⟨fun y hy hy' hk => by
      simp [insertion,hz y hy hy' (hk.trans_le (le_max_left _ _))],fun y hy hy' => ?_⟩
    change |Real.exp ((1-t)*F y)-1| ≤ _
    have hl := Real.one_le_exp (by positivity [source_pos 1] : 0 ≤ source 1*(β*y)/256)
    exact abs_le.mpr ⟨by linarith only [hl,Real.exp_pos ((1-t)*F y)],by linarith only [hl,he y hy hy']⟩
  have ho {g : C(ℝ,ℝ)} (hzero : ∀ y, 0 ≤ y → y ≤ 2 → F y = 0 → g y = 0)
      (hg' : ∀ y, 0 ≤ y → y ≤ 2 → |g y| ≤ 2*|F y|) : Omitted 1 β b g := by
    have hm := linear_omitted (f := g) hβ (le_max_right b (linearCutoff (2*C)))
      (fun y hy hy' hk => hzero y hy hy' (hz y hy hy' hk)) (fun y hy hy' =>
        (hg' y hy hy').trans (by linarith only [hg y hy hy']))
    exact ⟨fun y hy hy' hk => hm.vanish y hy hy' (hk.trans_le (le_max_left _ _)),hm.growth⟩
  rw [moving_eq]
  refine ⟨.linear F (ho (fun _ _ _ h => h) (fun y _ _ => by linarith [abs_nonneg (F y)])),
    .finite _ hi hp, .marked _ _ hi (ho ?_ ?_) hp⟩
  · intro y _ _ hy
    simp [markedInsertion,hy]
  · intro y hy hy'
    simp only [markedInsertion,ContinuousMap.coe_mk,abs_mul,abs_of_pos (Real.exp_pos _)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (he y hy hy') (abs_nonneg _)

section Completion

/-- Retain the polynomial jet near zero and the supporting linear
upper bound in the tail. The argument x is the thermal energy βy. -/
def completion (P : C(ℝ,ℝ)) (c T : ℝ) : C(ℝ,ℝ) :=
  ⟨fun x => c*x + (P x - c*x)/(1+(x/T)^6), by
    have hh : ∀ x : ℝ, 1 + (x/T)^6 ≠ 0 := fun x => by positivity
    fun_prop⟩

lemma completion_defect (P : C(ℝ,ℝ)) (c T x : ℝ) :
    completion P c T x - P x = (c*x - P x) * (x/T)^6 / (1 + (x/T)^6) := by
  have hp : 0 < 1+(x/T)^6 := by positivity
  simp only [completion,ContinuousMap.coe_mk]
  field_simp
  ring

lemma completion_tail (P : C(ℝ,ℝ)) {c T x : ℝ} (hT : 1 ≤ T) (hx : T ≤ x)
    (hD : T * Real.sqrt (2*D) ≤ x) (hP : |P x - c*x| ≤ D * (x/T)^4) :
    |completion P c T x - c*x| ≤ 1/2 := by
  have ht : 0 < T := by linarith
  have hl : 0 ≤ x/T := div_nonneg (ht.le.trans hx) ht.le
  have he : 2*D ≤ (x/T)^2 := by
    have hd := (le_div_iff₀ ht).mpr (show Real.sqrt (2*D)*T ≤ x by linarith)
    by_cases h : 0 ≤ 2*D
    · exact (Real.sq_sqrt h).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hd 2)
    · exact (le_of_not_ge h).trans (sq_nonneg _)
  simp only [completion,ContinuousMap.coe_mk,add_sub_cancel_left,abs_div]
  rw [abs_of_pos (by positivity : 0 < 1 + (x/T)^6),div_le_iff₀ (by positivity)]
  linarith only [hP,mul_le_mul_of_nonneg_right he (pow_nonneg hl 4)]

def masked (β : ℝ) (a P χ : C(ℝ,ℝ)) (c T : ℝ) : C(ℝ,ℝ) :=
  ⟨fun y => χ (β*y) * (a (β*y) - completion P c T (β*y)),by fun_prop⟩

def tailCutoff (b T D L : ℝ) :=
  max (max b (linearCutoff (2*(17+L)))) (max T (T*Real.sqrt (2*D)))

/-- Apply the mask after the exact local subtraction.
Given the scalar action and polynomial bounds, both the finite log
change and the mark under every intervening law satisfy the same
one-cycle covering theorem. -/
theorem completion_changes (p : Face n) (hβ : 0 ≤ β) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (a P χ : C(ℝ,ℝ)) {c T L : ℝ} (hT : 1 ≤ T) (hL : 0 ≤ L) (hc : c ≤ 4)
    (ha : ∀ x, 0 ≤ x → x ≤ 2*β → -(12*x+L) ≤ a x ∧ a x ≤ c*x)
    (hP : ∀ x, T ≤ x → |P x - c*x| ≤ D * (x/T)^4)
    (hχ : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1)
    (hz : ∀ x, x < tailCutoff b T D L → χ x = 0) :
    let F := masked β a P χ c T
    LocalChange β b p (response β p F) ∧
    LocalChange β b p (logChange β p (insertion F t)) ∧
    LocalChange β b p (moving β p F t) := by
  let F := masked β a P χ c T
  have h (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 2) :
      |F y| ≤ (17+L)*(β*y) ∧ F y ≤ 1/2 := by
    let x := β*y
    have hx : 0 ≤ x := mul_nonneg hβ hy
    change |χ x * (a x - completion P c T x)| ≤ (17+L)*x ∧ χ x * (a x - completion P c T x) ≤ 1/2
    by_cases hcut : x < tailCutoff b T D L
    · rw [hz _ hcut,zero_mul,abs_zero]
      exact ⟨by positivity,by norm_num⟩
    have ⟨hxT,hxD⟩ := max_le_iff.mp (max_le_iff.mp (not_lt.mp hcut)).2
    have ⟨hlo,hup⟩ := abs_le.mp (completion_tail P hT hxT hxD (hP x hxT))
    obtain ⟨ha₀,ha₁⟩ := ha x hx (by unfold x; nlinarith)
    obtain ⟨h₀,h₁⟩ := hχ x
    have hu : a x - completion P c T x ≤ 1/2 := by linarith
    have hl : -(17+L)*x ≤ a x - completion P c T x := by
      linarith only [ha₀,hup,hT,hxT,mul_le_mul_of_nonneg_right hc hx,
        mul_le_mul_of_nonneg_left (hT.trans hxT) hL]
    constructor
    · rw [abs_mul,abs_of_nonneg h₀]
      apply (mul_le_of_le_one_left (abs_nonneg _) h₁).trans
      rw [abs_le]
      exact ⟨by linarith only [hl],by linarith [mul_nonneg hL hx]⟩
    · exact (mul_le_mul_of_nonneg_left hu h₀).trans (mul_le_of_le_one_left (by norm_num) h₁)
  apply whole_tilt (C := 17+L) p hβ ht _ (fun y hy hy' => (h y hy hy').1)
    (fun y hy hy' => (h y hy hy').2)
  intro y _ _ hy
  change χ (β*y) * _ = 0
  exact mul_eq_zero_of_left (hz _ (hy.trans_le (le_max_left _ _))) _

end Completion

end Mettapedia.QuantumTheory.YangMills.WilsonSignedPatch
