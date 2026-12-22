import Mettapedia.QuantumTheory.YangMills.SU2WilsonSourceEnvelope
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCurvature

/-!
# A two-sided test on generated Wilson plaquettes

The input to the test is the actual preceding law. Link centers can
vanish. A plaquette must traverse four different links, but different
plaquettes may use the same link. The lower estimate uses one common
trial value for all occurrences of such a link.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical Quaternion InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonSourceEnvelope

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonAveragedCurvature (product4 oriented product4_oriented)
open SU2WilsonBlockIntegration (potential potential_bounds)
open StrongCouplingCrossing (holonomy)
open SU2WilsonAveragedHessian (radialMean radialMean_le_one)
open SU2WilsonAveragedThermalResponse (radialMean_nonneg)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open WilsonPinnedIntegral (pin)

variable {ι J : Type} {s : ℝ}

def loop (e : Fin 4 → ι) (V : ι → SU2) := holonomy (V ∘ e)

def cost (e : Fin 4 → ι) (x : ι → ℍ) := 1 - (product4 (oriented (x ∘ e))).re

@[fun_prop] theorem continuous_cost (e : Fin 4 → ι) : Continuous (cost e) := by
  have hc : Continuous (fun x : ι → ℍ => x (e 0)*x (e 1)*star (x (e 2))*star (x (e 3))) :=
    by fun_prop
  exact continuous_const.sub (Quaternion.continuous_re.comp hc)

theorem cost_eq (e : Fin 4 → ι) (V : ι → SU2) :
    cost e (quaternion ∘ V) = potential (loop e V) := by
  change 1 - (product4 (oriented (fun i => quaternion ((V ∘ e) i)))).re = _
  rw [product4_oriented,loop,SU2WilsonBlockIntegration.Thermal.potential_eq,
    scalar_eq_quaternion_re]

private lemma cyclic (a b : ℍ) : (a*b).re = (b*a).re := by
  simp only [Quaternion.re_mul]
  ring

private lemma rot (a b z : ℍ) : (a*z*b).re = ⟪z,star (b*a)⟫_ℝ := by
  rw [Quaternion.inner_def, star_star, mul_assoc a, cyclic a, mul_assoc]

private lemma invrot (a b z : ℍ) : (a * star z * b).re = ⟪z,b*a⟫_ℝ := by
  rw [real_inner_comm, Quaternion.inner_def, cyclic _ b, ← mul_assoc]

private lemma linear (x : Fin 4 → ℍ) (i : Fin 4) :
    ∃ h : ℍ, ∀ z, (product4 (oriented (Function.update x i z))).re = ⟪z,h⟫_ℝ := by
  fin_cases i
  · refine ⟨star (x 1 * star (x 2) * star (x 3)),?_⟩
    intro z
    simp [oriented,product4,Function.update, Quaternion.inner_def,mul_assoc]
  · refine ⟨star (star (x 2) * star (x 3) * x 0),?_⟩
    intro z
    simpa [oriented,product4,Function.update,mul_assoc] using
      rot (x 0) (star (x 2)*star (x 3)) z
  · refine ⟨star (x 3) * (x 0*x 1),?_⟩
    intro z
    simpa [oriented,product4,Function.update] using invrot (x 0*x 1) (star (x 3)) z
  · refine ⟨x 0*x 1*star (x 2),?_⟩
    intro z
    simpa [oriented,product4,Function.update] using invrot (x 0*x 1*star (x 2)) 1 z

variable [DecidableEq ι]

theorem cost_separate {e : Fin 4 → ι} (he : Function.Injective e) (c : ℝ) :
    Separate (fun x => c * cost e x) := by
  intro i x
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    have hu (z : ℍ) : Function.update x (e j) z ∘ e = Function.update (x ∘ e) j z := by
      funext a
      simp [Function.update,he.eq_iff]
    obtain ⟨h,hh⟩ := linear (x ∘ e) j
    refine ⟨c,(-c) • h,fun z => ?_⟩
    change c * cost e (Function.update x (e j) z) = _
    rw [cost,hu,hh,real_inner_smul_right]
    ring
  · refine ⟨c*cost e x,0,fun z => ?_⟩
    have hu : Function.update x i z ∘ e = x ∘ e := by
      funext j
      exact Function.update_of_ne (show e j ≠ i from fun h => hi ⟨j,h⟩) _ _
    simp [cost,hu]

def reward (P : Finset J) (e : J → Fin 4 → ι) (c : J → ℝ) (x : ι → ℍ) :=
  ∑ p ∈ P, c p * cost (e p) x

omit [DecidableEq ι] in
@[fun_prop] theorem continuous_reward (P : Finset J) (e : J → Fin 4 → ι) (c : J → ℝ) :
    Continuous (reward P e c) := by unfold reward; fun_prop

theorem reward_separate (P : Finset J) (e : J → Fin 4 → ι) (c : J → ℝ)
    (he : ∀ p ∈ P, Function.Injective (e p)) : Separate (reward P e c) := by
  induction P using Finset.induction_on with
  | empty => exact fun _ _ => ⟨0,0,fun _ => by simp [reward]⟩
  | @insert p P hi ih =>
    intro i x
    obtain ⟨a,h,ha⟩ := ih (fun q hq => he q (mem_insert_of_mem hq)) i x
    obtain ⟨b,k,hb⟩ := cost_separate (he p (mem_insert_self ..)) (c p) i x
    change ∀ z, c p * cost (e p) (Function.update x i z) = b + ⟪z,k⟫_ℝ at hb
    refine ⟨b+a,k+h,fun z => ?_⟩
    rw [show reward (insert p P) e c (Function.update x i z) =
      c p * cost (e p) (Function.update x i z) + reward P e c (Function.update x i z)
      from sum_insert hi,ha,hb,inner_add_right]
    ring

open SU2WilsonAveragedClassical (kernelCorrection)

omit [DecidableEq ι] in
lemma trial_cost (hs : 0 ≤ s) (q : ι → ℍ) (e : Fin 4 → ι) (V : ι → SU2)
    (t : ι → ℝ) {ε : ℝ} (hε : 0 < ε) (ht : ∀ i, 6/ε ≤ t (e i)) :
    (1-ε) * potential (loop e V) ≤ cost e (fun i => trial s (t i) (q i) (V i)) := by
  let r (i : Fin 4) := response s (t (e i)) (q (e i))
  have hr (i : Fin 4) : 0 ≤ r i ∧ r i ≤ 1 ∧ 1-r i ≤ ε/4 := by
    have hh := response_bounds hs (t (e i)) (q (e i))
    have hb := (mul_le_mul_of_nonneg_right (ht i) (sub_nonneg.mpr hh.2.1)).trans hh.2.2
    rw [div_mul_eq_mul_div,div_le_iff₀ hε] at hb
    exact ⟨hh.1,hh.2.1,by unfold r; linarith⟩
  have hd (S : Finset (Fin 4)) : 0 ≤ ∏ i ∈ S, r i ∧ ∏ i ∈ S, r i ≤ 1 ∧
      1 - ∏ i ∈ S, r i ≤ #S * (ε/4) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      refine ⟨mul_nonneg (hr i).1 ih.1,mul_le_one₀ (hr i).2.1 ih.1 ih.2.1,?_⟩
      linarith only [mul_nonneg (sub_nonneg.mpr (hr i).2.1) (sub_nonneg.mpr ih.2.1),
        (hr i).2.2,ih.2.2]
  let a := ∏ i, r i
  have hu : a ≤ 1 := (hd univ).2.1
  have ha : 1-ε ≤ a := by
    have hh := (hd univ).2.2
    rw [card_univ,Fintype.card_fin] at hh
    norm_num at hh
    unfold a
    linarith
  have h : cost e (fun i => trial s (t i) (q i) (V i)) =
      1 - a * (1 - potential (loop e V)) := by
    rw [← cost_eq]
    simp only [cost,trial,Function.comp_apply,oriented,product4,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Quaternion.star_smul,
      Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_succ,smul_mul_assoc,mul_smul_comm,Quaternion.re_smul,smul_eq_mul,sub_sub_cancel,
      a, Fin.prod_univ_four,r]
    ring
  rw [h]
  linarith only [hu,mul_le_mul_of_nonneg_right ha (potential_bounds (loop e V)).1]

def tested (P : Finset J) (e : J → Fin 4 → ι) (c : J → ℝ) (V : ι → SU2) :=
  ∑ p ∈ P, c p * potential (loop (e p) V)

omit [DecidableEq ι] in
@[fun_prop] theorem continuous_tested (P : Finset J) (e : J → Fin 4 → ι) (c : J → ℝ) :
    Continuous (tested P e c) := by
  unfold tested
  simp only [loop,holonomy,Function.comp_apply]
  fun_prop

lemma correction_zero : kernelCorrection 0 = 0 := by
  simp [kernelCorrection,Z,weight]

variable [Fintype ι]

theorem tested_lower (hs : 0 ≤ s) (q : ι → ℍ) (P : Finset J) (e : J → Fin 4 → ι) (c : J → ℝ)
    (he : ∀ p ∈ P, Function.Injective (e p)) (hc : ∀ p ∈ P, 0 ≤ c p)
    (S : Finset ι) (hS : ∀ p ∈ P, ∀ i, e p i ∈ S) {ε : ℝ} (hε : 0 < ε) (w : ι → SU2) :
    Real.exp (s * ((1-ε) * tested P e c w - price q univ w) - #S * kernelCorrection (6/ε)) ≤
      ∫ V, (∏ i, rho s (q i) (V i)) * Real.exp (s * tested P e c V) := by
  let t (i : ι) : ℝ := if i ∈ S then 6/ε else 0
  have ht (i : ι) : 0 ≤ t i := by unfold t; split <;> positivity
  have hh (x : ι → ℍ) : pin univ x 0 = x := by ext1; simp [pin]
  have hq (V : ι → SU2) : reward P e c (quaternion ∘ V) = tested P e c V := by
    simp only [reward,cost_eq,tested]
  have h := lower hs ht q univ (continuous_reward P e c) (reward_separate P e c he) 0 w
  have hk : ∑ i, kernelCorrection (t i) = #S * kernelCorrection (6/ε) := by
    simp only [t,apply_ite kernelCorrection,correction_zero,← sum_filter,
      filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  simp only [source,hh,hq,hk] at h
  refine le_trans (Real.exp_le_exp.mpr
    (sub_le_sub_right (mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) hs) _)) h
  rw [tested,mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (trial_cost hs q (e p) w t hε
    (fun i => by simp [t,hS p hp i])) (hc p hp)

private lemma align (q : ℍ) : pairing (SU2WilsonAveragedJets.polar q) q = ‖q‖ := by
  by_cases h : q = 0
  · simp [pairing,h]
  rw [pairing, SU2WilsonAveragedJets.quaternion_polar h, real_inner_smul_left,
    real_inner_self_eq_norm_sq, pow_two,← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h),one_mul]

theorem active_lower (hs : 0 ≤ s) (q : ι → ℍ) (P : Finset J) (e : J → Fin 4 → ι) (c : J → ℝ)
    (he : ∀ p ∈ P, Function.Injective (e p)) (hc : ∀ p ∈ P, 0 ≤ c p)
    (S : Finset ι) (hS : ∀ p ∈ P, ∀ i, e p i ∈ S) {ε : ℝ} (hε : 0 < ε) (w : ι → SU2) :
    Real.exp (s * ((1-ε) * tested P e c w - price q S w) - #S * kernelCorrection (6/ε)) ≤
      ∫ V, (∏ i, rho s (q i) (V i)) * Real.exp (s * tested P e c V) := by
  let v := pin S w (fun i => SU2WilsonAveragedJets.polar (q i))
  have hi : price q univ v = price q S w := by
    unfold price
    rw [← sum_add_sum_compl S]
    have hz : ∑ i ∈ Sᶜ, (‖q i‖ - pairing (v i) (q i)) = 0 := by
      exact sum_eq_zero fun i h => by simp [v,pin,mem_compl.mp h,align]
    rw [hz,add_zero]
    exact sum_congr rfl fun i h => by simp [v,pin,h]
  have hh : tested P e c v = tested P e c w := by
    refine sum_congr rfl fun p hp => ?_
    have hx : v ∘ e p = w ∘ e p := by
      ext1 i
      simp [v,pin,hS p hp i]
    rw [loop,loop,hx]
  simpa only [hh,hi] using tested_lower hs q P e c he hc S hS hε v

end Mettapedia.QuantumTheory.YangMills.SU2WilsonSourceEnvelope
