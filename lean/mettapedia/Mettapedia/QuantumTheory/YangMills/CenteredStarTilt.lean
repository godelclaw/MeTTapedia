import Mettapedia.QuantumTheory.YangMills.CenteredStarWork
import Mettapedia.ProbabilityTheory.ConditionalMoments

/-!
# Gauge-invariant local marks in the Wilson law

Insert an outward pattern in a common Haar frame. Its likelihood
ratio has mean one at each fixed exterior. Both the unrestricted
measure and its pinned versions obey the same exact substitution
against bounded measurable tests.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths

open CenteredConnectors CenteredWords Exterior
open WilsonPathDispersion (Letter)
open SU2WilsonBlockPilot (SU2)

variable {n : Axis → ℕ}

open Mettapedia.ProbabilityTheory.ConditionalMoments (continuous_integral_compact)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open WilsonPinnedIntegral (pin pinMap)

variable [∀ i, NeZero (n i)]

def tilt (B : ℝ) (q : Letter → SU2) : C(Config n,ℝ) :=
  ⟨fun U => ∫ h, Real.exp (-B * work q⁻¹ U h),
    by
      have hb : Continuous (fun _ : Config n × SU2 => -B) := continuous_const
      have hc := (hb.mul (continuous_work (n := n) q⁻¹)).rexp
      have h := continuous_integral_compact volume _ hc
      exact h⟩

theorem tilt_pos (B : ℝ) (q : Letter → SU2) (U : Config n) : 0 < tilt B q U := by
  have hc : Continuous (fun h => Real.exp (-B * work q⁻¹ U h)) :=
    (continuous_const.mul ((continuous_work (n := n) q⁻¹).comp (f := fun h : SU2 => (U,h))
      (continuous_const.prodMk continuous_id))).rexp
  exact integral_pos_of_integrable_nonneg_nonzero (x := 1) hc
    (integrable_continuous_fun _ hc) (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).ne'

theorem tilt_bounds (hn : ∀ i, 2 ≤ n i) {B : ℝ} (hb : 0 ≤ B) (a : Pattern) (U : Config n) :
    Real.exp (-24*B) ≤ tilt B (pair a) U ∧ tilt B (pair a) U ≤ Real.exp (48*B) := by
  refine ⟨?_,weight_upper hn hb _ _⟩
  have hh := weight_lower hn hb (pair a)⁻¹ U
  simp_rw [price_inv,total_price,show -B*24 = -24*B by ring] at hh
  exact hh

theorem frame_mul (g h : SU2) (q : Letter → SU2) :
    frame (g*h) q = frame g (frame h q) := by
  funext l
  simp [frame,mul_assoc]

theorem frame_inv (h : SU2) (q : Letter → SU2) :
    frame h q⁻¹ = (frame h q)⁻¹ := by
  funext l
  simp [frame,mul_assoc]

theorem tilt_gauge (B : ℝ) (q : Letter → SU2) (g : Box n → SU2) (V : Config n) :
    tilt B q (gauge (unit n) g V) = tilt B q V := by
  have hh := integral_mul_left_eq_self (μ := (volume : Measure SU2))
    (fun h => Real.exp (-B * work q⁻¹ (gauge (unit n) g V) h)) (g 0)
  rw [← show _ = tilt B q (gauge (unit n) g V) from hh]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  simp only [work,frame_mul,frame_gauge,action_gauge]

theorem likelihood (B : ℝ) (q : Letter → SU2) (U : Config n) (h : SU2) :
    wilson (unit n) B U * Real.exp (-B * work q U h) =
      wilson (unit n) B (insertStar (frame h q) U) := by
  simp only [wilson,ContinuousMap.coe_mk,work,← Real.exp_add]
  congr 1
  ring

theorem density_tilt (B : ℝ) (q : Letter → SU2) (U : Config n) :
    wilson (unit n) B U * tilt B q U =
      ∫ h, wilson (unit n) B (insertStar (frame h q⁻¹) U) := by
  simp_rw [← likelihood,integral_const_mul]
  rfl


/-- The auxiliary map may pin every nonincident link, or be the identity. -/
theorem insert_integral (B : ℝ) (q : Letter → SU2) (R : Config n → Config n)
    (hc : Continuous R) (hr : ∀ p U, insertStar p (R U) = R (insertStar p U))
    (f : Config n → ℝ) (hf : Measurable f) (hb : ∀ V, |f V| ≤ 1) :
    (∫ U, wilson (unit n) B (R U) * tilt B q (R U) * f (R U)) =
      ∫ h, ∫ U, wilson (unit n) B (R U) * f (insertStar (frame h q) (R U)) := by
  let W := wilson (unit n) B
  let G (z : Config n × SU2) := W (insertStar (frame z.2 q⁻¹) (R z.1))
  have hg : Continuous G :=
    W.continuous.comp ((continuous_insert (n := n) q⁻¹).comp
      (f := fun z : Config n × SU2 => (R z.1,z.2))
      ((hc.comp continuous_fst).prodMk continuous_snd))
  have hi : Integrable (fun z : Config n × SU2 => G z * f (R z.1))
      ((volume : Measure (Config n)).prod volume) := by
    apply (integrable_continuous_fun _ hg).mono
    · exact (hg.measurable.mul (hf.comp (hc.measurable.comp measurable_fst))).aestronglyMeasurable
    refine ae_of_all _ fun z => ?_
    dsimp
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb _)
  simp_rw [density_tilt,← integral_mul_const]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  let T (V : Config n) := G (V,h) * f (R V)
  have ht : Measurable T :=
    (hg.measurable.comp (measurable_id.prodMk measurable_const)).mul (hf.comp hc.measurable)
  have hm := insert_preserving (n := n) (frame h q)
  have he := integral_map_of_stronglyMeasurable (μ := volume) hm.measurable ht.stronglyMeasurable
  rw [hm.map_eq] at he
  refine he.trans (integral_congr_ae (ae_of_all _ fun V => ?_))
  simp only [T,G,W,← hr,frame_inv,undo]

theorem tilt_integral (B : ℝ) (q : Letter → SU2)
    (f : Config n → ℝ) (hf : Measurable f) (hb : ∀ V, |f V| ≤ 1) :
    (∫ U, wilson (unit n) B U * tilt B q U * f U) =
      ∫ h, ∫ U, wilson (unit n) B U * f (insertStar (frame h q) U) :=
  insert_integral B q id continuous_id (fun _ _ => rfl) f hf hb

theorem tilt_one (B : ℝ) (q : Letter → SU2) :
    (∫ U, wilson (unit n) B U * tilt B q U) = ∫ U, wilson (unit n) B U := by
  simpa using tilt_integral (n := n) B q (fun _ => 1) measurable_const (by simp)

theorem tilt_pinned (B : ℝ) (q : Letter → SU2) (v : Config n) :
    (∫ U, wilson (unit n) B (pin (kept {0}) v U) * tilt B q (pin (kept {0}) v U)) =
      ∫ U, wilson (unit n) B (pin (kept {0}) v U) := by
  have hc : Continuous (pin (kept {0}) v : Config n → Config n) :=
    (pinMap _).continuous.comp (continuous_const.prodMk continuous_id)
  simpa using insert_integral B q _ hc (fun p U => insert_pin p v U)
    (fun _ => 1) measurable_const (by simp)

theorem tilt_centered (B : ℝ) (p q : Letter → SU2) (v : Config n) :
    (∫ U, wilson (unit n) B (pin (kept {0}) v U) *
      (tilt B p (pin (kept {0}) v U) - tilt B q (pin (kept {0}) v U))) = 0 := by
  have hc : Continuous (pin (kept {0}) v : Config n → Config n) :=
    (pinMap _).continuous.comp (continuous_const.prodMk continuous_id)
  have hi (a : Letter → SU2) :
      Integrable (fun U => wilson (unit n) B (pin (kept {0}) v U) *
        tilt B a (pin (kept {0}) v U)) volume :=
    integrable_continuous_fun _ (((wilson (unit n) B).continuous.comp hc).mul
      ((tilt B a).continuous.comp hc))
  simp_rw [mul_sub]
  rw [integral_sub (hi p) (hi q),tilt_pinned,tilt_pinned,sub_self]


private theorem weighted_test (W : C(Config n,ℝ)) {f : Config n → ℝ}
    (hf : Measurable f) (hb : ∀ V, |f V| ≤ 1) :
    Integrable (fun V => W V * f V) volume := by
  apply (integrable_continuous_fun _ W.continuous).mono
  · exact (W.continuous.measurable.mul hf).aestronglyMeasurable
  refine ae_of_all _ fun V => ?_
  dsimp
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb _)

/-- Transfer a test valid in every frame to the original Wilson
measure. The entrance penalty is independent of the exterior and
does not involve the number of sites. -/
theorem insert_lower (hn : ∀ i, 2 ≤ n i) {B : ℝ} (hb : 0 ≤ B)
    (q : Letter → SU2) (R : Config n → Config n) (hc : Continuous R)
    (hr : ∀ p U, insertStar p (R U) = R (insertStar p U))
    (f g : Config n → ℝ) (hf : Measurable f) (hg : Measurable g)
    (h₀ : ∀ V, 0 ≤ g V) (h₁ : ∀ V, g V ≤ 1) (hu : ∀ V, |f V| ≤ 1)
    (he : ∀ V h, g V ≤ f (insertStar (frame h q) V)) :
    Real.exp (-B * ∑ c, price q c) * (∫ U, wilson (unit n) B (R U) * g (R U)) ≤
      ∫ U, wilson (unit n) B (R U) * f (R U) := by
  let W := (wilson (unit n) B).comp (⟨R,hc⟩ : C(Config n,Config n))
  have hw (V : Config n) : 0 ≤ wilson (unit n) B V := (Real.exp_pos _).le
  have ha (V : Config n) : |g V| ≤ 1 := (abs_of_nonneg (h₀ V)).trans_le (h₁ V)
  have hi := weighted_test W (hf.comp hc.measurable) (fun U => hu (R U))
  let G := fun h : SU2 => ∫ U, wilson (unit n) B (R U) * g (insertStar (frame h q⁻¹) (R U))
  calc
    _ ≤ ∫ U, wilson (unit n) B (R U) * tilt B q⁻¹ (R U) * g (R U) := by
      rw [← integral_const_mul]
      have ht := weighted_test (W * (tilt B q⁻¹).comp (⟨R,hc⟩ : C(Config n,Config n)))
        (hg.comp hc.measurable) (fun U => ha (R U))
      refine integral_mono_of_nonneg (ae_of_all _ (fun U => mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (hw _) (h₀ _)))) ht (ae_of_all _ fun U => ?_)
      change _ ≤ wilson _ B (R U) * tilt B q⁻¹ (R U) * g (R U)
      dsimp only
      rw [mul_left_comm,← mul_assoc]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hw _)) (h₀ _)
      change _ ≤ ∫ h, Real.exp (-B * work (q⁻¹)⁻¹ (R U) h)
      rw [inv_inv]
      exact weight_lower hn hb q (R U)
    _ = ∫ h, G h := insert_integral B q⁻¹ R hc hr g hg ha
    _ ≤ ∫ _ : SU2, ∫ U, wilson (unit n) B (R U) * f (R U) := by
      have hh (h : SU2) : 0 ≤ G h := integral_nonneg fun U => mul_nonneg (hw _) (h₀ _)
      refine integral_mono_of_nonneg (ae_of_all _ hh) (integrable_const _) (ae_of_all _ fun h => ?_)
      refine integral_mono_of_nonneg (ae_of_all _ fun U => mul_nonneg (hw _) (h₀ _))
        hi (ae_of_all _ fun U => mul_le_mul_of_nonneg_left ?_ (hw _))
      have ht := he (insertStar (frame h q⁻¹) (R U)) h
      have hq : (frame h q⁻¹)⁻¹ = frame h q := by rw [frame_inv,inv_inv]
      rwa [← hq,undo] at ht
    _ = _ := by simp


theorem insert_lower_24 (hn : ∀ i, 2 ≤ n i) {B : ℝ} (hb : 0 ≤ B)
    (a : Pattern) (f g : Config n → ℝ) (hf : Measurable f) (hg : Measurable g)
    (h₀ : ∀ V, 0 ≤ g V) (h₁ : ∀ V, g V ≤ 1) (hu : ∀ V, |f V| ≤ 1)
    (he : ∀ V h, g V ≤ f (insertStar (frame h (pair a)) V)) :
    Real.exp (-24*B) * (∫ U, wilson (unit n) B U * g U) ≤
      ∫ U, wilson (unit n) B U * f U := by
  have hh := insert_lower hn hb (pair a) id continuous_id (fun _ _ => rfl) f g hf hg h₀ h₁ hu he
  rwa [total_price,show -B*24 = -24*B by ring] at hh

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths
