/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.SU2WilsonQuarticModes
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentWard
import Mettapedia.QuantumTheory.YangMills.WilsonBoundaryScoreForcing

/-!
# Curvature of the canonical reference history

Swapping the two color directions in a left-link variation of the constant
noncommuting Wilson field gives a negative plaquette contact. Repeated
reference lifting preserves the varied plaquette and amplifies its action.
The variation can start after the current rooted coordinates, so those
coordinates are held fixed during the test.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open Finset Filter
open scoped Classical Quaternion Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonCanonicalHistoryInstability

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge WilsonMaxwellBlock
open SU2WilsonBlockPilot SU2WilsonBlockIntegration SU2WilsonCoordinates SU2WilsonQuarticModes
open SU2WilsonAveragedBlock SU2WilsonAveragedLaplace SU2WilsonAveragedRooted
open SU2WilsonAveragedFixedRoot SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedHaarHistory SU2WilsonAveragedHaarFrames SU2WilsonAveragedRegional
open SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedClassical SU2WilsonAveragedPaths
open SU2WilsonAveragedNormalizer (relativeKernelCost_eq radialRemainder)
open SU2WilsonAveragedNormalizerHessian (deriv_deriv_add_of_contDiffAt)
open WilsonBoundaryScoreForcing (coarsestIndex)
open SU2WilsonAveragedLinearization (quaternion_inv_star)
open SU2WilsonAveragedJets (expChart_neg)

private lemma axis_smul (c : Fin 3) (t : ℝ) : t • colorAxis c 1 = colorAxis c t := by
  ext i
  by_cases hi : i = c
  · subst i
    simp [colorAxis]
  · simp [colorAxis, hi]

private lemma exp_axis_neg (c : Fin 3) (t : ℝ) :
    quaternion (expChart (colorAxis c (-t))) = star (quaternion (expChart (colorAxis c t))) := by
  have he : colorAxis c (-t) = -(colorAxis c t) := by
    rw [← axis_smul c (-t), ← axis_smul c t]
    exact neg_smul t (colorAxis c 1)
  rw [he, expChart_neg, quaternion_inv_star]

private lemma axis2 (t : ℝ) :
    quaternion (expChart (colorAxis 2 t)) = (⟨Real.cos t,Real.sin t,0,0⟩ : ℍ) := by
  by_cases h : 0≤t
  · exact quaternion_axis2 h
  · have ht : 0≤-t := by linarith
    rw [← neg_neg t, exp_axis_neg, quaternion_axis2 ht]
    apply Quaternion.ext <;> simp

private lemma axis1 (t : ℝ) :
    quaternion (expChart (colorAxis 1 t)) = (⟨Real.cos t,0,Real.sin t,0⟩ : ℍ) := by
  by_cases h : 0≤t
  · exact quaternion_axis1 h
  · have ht : 0≤-t := by linarith
    rw [← neg_neg t, exp_axis_neg, quaternion_axis1 ht]
    apply Quaternion.ext <;> simp

private def crossedA (a t : ℝ) : SU2 :=
  expChart (colorAxis 1 t) * expChart (colorAxis 2 a)

private def crossedB (a t : ℝ) : SU2 :=
  expChart (colorAxis 2 t) * expChart (colorAxis 1 a)

def crossedPlaquette (a t : ℝ) : ℝ :=
  potential (crossedA a t * crossedB a t * (crossedA a t)⁻¹ * (crossedB a t)⁻¹)

private def crossX (a t : ℝ) : ℝ :=
  Real.cos a * Real.sin a * (Real.sin t)^2 + (Real.sin a)^2 * Real.sin t * Real.cos t

private def crossZ (a t : ℝ) : ℝ :=
  (Real.sin a)^2 * (Real.cos t)^2 - (Real.cos a)^2 * (Real.sin t)^2

private lemma crossedPlaquette_formula (a t : ℝ) :
    crossedPlaquette a t = 2*(2*(crossX a t)^2+(crossZ a t)^2) := by
  unfold crossedPlaquette
  have h := commutator_potential_norm (crossedA a t) (crossedB a t)
  have he (q : ℍ) : ‖q‖^2=Quaternion.normSq q := by
    rw [pow_two,Quaternion.normSq_eq_norm_mul_self]
  rw [he, Quaternion.normSq_def'] at h
  simp only [crossedA, crossedB, quaternion_mul, axis1, axis2, crossX, crossZ,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at h ⊢
  linear_combination (1/2:ℝ)*h

private lemma crossX_deriv (a : ℝ) :
    deriv (crossX a) = fun t =>
      2*Real.cos a*Real.sin a*Real.sin t*Real.cos t+
        (Real.sin a)^2*((Real.cos t)^2-(Real.sin t)^2) := by
  funext t
  unfold crossX
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_mul, deriv_fun_pow,
    deriv_const, Real.deriv_sin, Real.deriv_cos]
  ring

private lemma crossZ_deriv (a : ℝ) :
    deriv (crossZ a) = fun t =>
      -(2*(Real.sin a)^2+2*(Real.cos a)^2)*Real.sin t*Real.cos t := by
  funext t
  unfold crossZ
  simp (disch := fun_prop) only [deriv_fun_sub, deriv_const_mul_field, deriv_fun_pow,
    Real.deriv_sin, Real.deriv_cos]
  ring

private lemma contDiff_crossedPlaquette (a : ℝ) :
    ContDiff ℝ 2 (crossedPlaquette a) := by
  rw [show crossedPlaquette a = fun t=>2*(2*(crossX a t)^2+(crossZ a t)^2)
    from funext (crossedPlaquette_formula a)]
  unfold crossX crossZ
  fun_prop

/-- The negative contact is linear in the plaquette chord near identity.
The base field and the variation use two distinct colors. -/
theorem crossedPlaquette_second (a : ℝ) :
    deriv (deriv (crossedPlaquette a)) 0 = -8*(Real.cos a)^2*(Real.sin a)^2 := by
  have hX : Differentiable ℝ (crossX a) := by unfold crossX; fun_prop
  have hZ : Differentiable ℝ (crossZ a) := by unfold crossZ; fun_prop
  have hf : deriv (crossedPlaquette a) = fun t =>
      8*crossX a t * deriv (crossX a) t + 4*crossZ a t * deriv (crossZ a) t := by
    funext t
    rw [show crossedPlaquette a = fun t=>2*(2*(crossX a t)^2+(crossZ a t)^2)
      from funext (crossedPlaquette_formula a)]
    simp (disch := fun_prop) only [deriv_const_mul_field, deriv_fun_add, deriv_fun_pow]
    ring
  have hx : Differentiable ℝ (deriv (crossX a)) := by rw [crossX_deriv]; fun_prop
  have hz : Differentiable ℝ (deriv (crossZ a)) := by rw [crossZ_deriv]; fun_prop
  have hz₂ : deriv (deriv (crossZ a)) 0 = -(2*(Real.sin a)^2+2*(Real.cos a)^2) := by
    rw [crossZ_deriv]
    simp (disch := fun_prop) only [deriv_fun_mul,
      Real.deriv_sin, Real.deriv_cos, Real.sin_zero, Real.cos_zero]
    ring
  rw [hf]
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_mul, hz₂]
  simp only [crossX_deriv, crossZ_deriv, crossX, crossZ, Real.sin_zero, Real.cos_zero]
  ring

private def crossedDirection (n : ℕ) : Link 4 n → Vector :=
  fun e => if e.2=0 then colorAxis 1 1 else if e.2=1 then colorAxis 2 1 else 0

private def constantField (n : ℕ) (a : ℝ) : Field n :=
  fun e => expChart (constantLogField n a e)

private def variation {n : ℕ} (V : Field n) (A : Link 4 n → Vector) (t : ℝ) : Field n :=
  fun e => expChart (t • A e)*V e

private def plane01 : Plane 4 := ⟨(0,1), by decide⟩

private lemma crossedAction_plaquette (n : ℕ) (a t : ℝ) (p : Plaquette 4 n) :
    potential (holonomy (fun i => variation (constantField n a)
      (crossedDirection n) t (linkAt p i))) =
      if p.2=plane01 then crossedPlaquette a t else 0 := by
  obtain ⟨y,⟨⟨μ,ν⟩,hμν⟩⟩ := p
  fin_cases μ <;> fin_cases ν <;> try contradiction
  all_goals
    simp [plane01, holonomy, linkAt, variation, constantField, constantLogField,
      crossedDirection, axis_smul, expChart_zero, crossedPlaquette, crossedA, crossedB,
      SU2WilsonAssembly.Periodic.potential_one]

private lemma crossedAction (n : ℕ) (a t : ℝ) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (variation (constantField n a)
      (crossedDirection n) t) = (Fintype.card (Site 4 n) : ℝ)*crossedPlaquette a t := by
  simp only [SU2WilsonAssembly.ScaleTwo.totalAction_apply, crossedAction_plaquette]
  rw [Fintype.sum_prod_type]
  simp

private lemma crossedPlaquette_at_zero (a : ℝ) :
    crossedPlaquette a 0=2*(Real.sin a)^4 := by
  rw [crossedPlaquette_formula]
  simp only [crossX,crossZ,Real.sin_zero,Real.cos_zero]
  ring

private lemma basePlaquette (n : ℕ) (a : ℝ) (p : Plaquette 4 n) :
    SU2WilsonAssembly.ScaleTwo.plaquetteAction p (constantField n a)=
      if p.2=plane01 then 2*(Real.sin a)^4 else 0 := by
  simpa only [variation, zero_smul, expChart_zero, one_mul, crossedPlaquette_at_zero,
    SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply] using crossedAction_plaquette n a 0 p

private lemma sum_crossed_sq (n : ℕ) :
    (∑ e : Link 4 n, ‖crossedDirection n e‖^2)=2*(Fintype.card (Site 4 n):ℝ) := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_four, crossedDirection, norm_colorAxis]
  ring

private lemma sum_crossed_potential (n : ℕ) (t : ℝ) :
    (∑ e : Link 4 n, potential (expChart (t • crossedDirection n e)))=
      2*(Fintype.card (Site 4 n):ℝ)*(1-Real.cos t) := by
  simp only [SU2WilsonBlockIntegration.Thermal.potential_eq, scalar_expChart, norm_smul,
    Real.norm_eq_abs]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_four, crossedDirection, norm_colorAxis]
  ring

private def liftTangent (n : ℕ) (A : Link 4 n → Vector) :
    (k : ℕ) → Link 4 (scaleIndex n k) → Vector
  | 0 => A
  | k+1 => fun e => (referenceLift
      (fun l => Multiplicative.ofAdd (liftTangent n A k l)) e).toAdd

private lemma exp_liftTangent (n : ℕ) (A : Link 4 n → Vector) (t : ℝ) (k : ℕ) :
    (fun e => expChart (t • liftTangent n A k e)) =
      referenceFamily n (fun e => expChart (t • A e)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext e
    change expChart (t • (referenceLift
      (fun l => Multiplicative.ofAdd (liftTangent n A k l)) e).toAdd) =
      referenceLift (referenceFamily n (fun e => expChart (t • A e)) k) e
    rw [← ih]
    unfold referenceLift
    split_ifs <;> simp [expChart_zero]

private lemma referenceFamily_mul_eq (n : ℕ) (V W : Field n) (k : ℕ) :
    referenceFamily n (V*W) k=referenceFamily n V k * referenceFamily n W k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [referenceFamily,ih,referenceLift_mul]

private lemma extendNoise_lift (n : ℕ) (W : Field n) :
    extendNoise n (fun i => referenceLift W (rootLink n i)) = referenceLift W := by
  funext e
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective e
  rw [extendNoise_index]
  rcases s with (l|l)|u
  · simp only [blockIndexEquiv_first,referenceLift_tree W _ (isTree_first l)]
  · rfl
  · dsimp only
    split_ifs with hu
    · exact (referenceLift_tree W _ hu).symm
    · rfl

/-- Vary the lifted field only at levels older than the current noisy links. -/
private def delayedTangent (n : ℕ) (A : Link 4 n → Vector) :
    (j : ℕ) → HistoryTangent n j
  | 0 => 0
  | j+1 => Sum.elim (delayedTangent n A j)
      (fun i => liftTangent n A (j+2) (rootLink (scaleIndex n (j+1)) i))

private lemma delayedTangent_current (n : ℕ) (A : Link 4 n → Vector)
    (j : ℕ) (i : RootIndex n) :
    delayedTangent n A j (coarsestIndex n j i)=0 := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

private lemma rootedSection_delayed (n : ℕ) (A : Link 4 n → Vector) (V : Field n)
    (t : ℝ) (j : ℕ) :
    rootedSection (scaleIndex n (j+1)) (referenceFamily n V (j+1))
      (fun i => expChart (t • delayedTangent n A (j+1) (.inr i))) =
      referenceFamily n (variation V A t) (j+2) := by
  change rootedSection (scaleIndex n (j+1)) (referenceFamily n V (j+1))
    (fun i => expChart (t • liftTangent n A (j+2) (rootLink (scaleIndex n (j+1)) i))) = _
  simp only [rootedSection_eq_extendNoise,
    congrFun (exp_liftTangent n A t (j+2))]
  rw [show (fun i => referenceFamily n (fun e => expChart (t • A e)) (j+2)
      (rootLink (scaleIndex n (j+1)) i)) =
    (fun i => referenceLift (referenceFamily n (fun e => expChart (t • A e)) (j+1))
      (rootLink (scaleIndex n (j+1)) i)) by rfl, extendNoise_lift]
  change referenceFamily n (fun e => expChart (t • A e)) (j+2) *
    referenceFamily n V (j+2) =
    referenceFamily n ((fun e => expChart (t • A e))*V) (j+2)
  rw [referenceFamily_mul_eq]

private lemma finest_delayed_zero (n : ℕ) (A : Link 4 n → Vector) (V : Field n) (t : ℝ) :
    finestField n 0 (fixedChart n 0 V (t • delayedTangent n A 0))=referenceLift V := by
  change rootedSection n V (fun i => expChart (t • (0 : HistoryTangent n 0) i))=_
  simp only [Pi.zero_apply,smul_zero,expChart_zero]
  exact rootedSection_one n V

private lemma finest_delayed_succ (n : ℕ) (A : Link 4 n → Vector) (V : Field n)
    (t : ℝ) (j : ℕ) :
    finestField n (j+1) (fixedChart n (j+1) V (t • delayedTangent n A (j+1))) =
      referenceFamily n (variation V A t) (j+2) :=
  rootedSection_delayed n A V t j

private lemma referenceFamily_action (n : ℕ) (V : Field n) (k : ℕ) :
    SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (referenceFamily n V k)=
      4^k*SU2WilsonAssembly.ScaleTwo.totalAction n V := by
  induction k with
  | zero => simp [scaleIndex,referenceFamily]
  | succ k ih =>
    change SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex (scaleIndex n k))
      (referenceLift (referenceFamily n V k))=_
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift,ih,pow_succ]
    ring

private lemma referenceFamily_plaquette_le (n : ℕ) (V : Field n) (β u : ℝ) (hu : 0≤u)
    (hV : ∀ p, β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p V≤u) (k : ℕ) :
    ∀ p, β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p (referenceFamily n V k)≤u := by
  induction k with
  | zero => exact hV
  | succ k ih =>
    intro p
    rw [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
    change β*potential (holonomy
      (fun i => referenceLift (referenceFamily n V k) (linkAt p i)))≤u
    rw [holonomy_referenceLift]
    split_ifs
    · rw [←SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
      exact ih _
    · simpa only [SU2WilsonAssembly.Periodic.potential_one,mul_zero]

private lemma kernel_quaternion (s : ℝ) (w v : SU2) :
    relativeKernelCost s (quaternion w) v=s*potential (w*v⁻¹) := by
  rw [relativeKernelCost_eq,norm_quaternion,pairing_quaternion,
    SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re]
  simp [radialRemainder]

private lemma kernel_aligned (s : ℝ) (v : SU2) :
    relativeKernelCost s (quaternion v) v=0 := by
  rw [kernel_quaternion,mul_inv_cancel,SU2WilsonAssembly.Periodic.potential_one,mul_zero]

private lemma delayed_kernel_zero (n : ℕ) (s : ℝ) (V : Field n)
    (A : Link 4 n → Vector) (t : ℝ) :
    (∑ k : KernelIndex n 0, kernelFactor n s 0 V k
      (fun i => expChart ((t • delayedTangent n A 0) i)))=0 := by
  have hnoise : (fun i => expChart ((t • delayedTangent n A 0) i)) =
      (1 : NoiseConfig n 0) := by
    funext i
    change expChart (t • (0 : Vector)) = _
    simp [expChart_zero]
  rw [hnoise]
  change (∑ l : Link 4 n, relativeKernelCost s (mean (rootedSection n V 1) l) (V l))=0
  simp only [rootedSection_one,mean_referenceLift,kernel_aligned,sum_const_zero]

private lemma delayed_kernel_split (n : ℕ) (s : ℝ) (V : Field n)
    (A : Link 4 n → Vector) (t : ℝ) (j : ℕ) :
    (∑ k : KernelIndex n (j+1), kernelFactor n s (j+1) V k
      (fun i => expChart ((t • delayedTangent n A (j+1)) i)))=
    (∑ k : KernelIndex n j, kernelFactor n s j V k
      (fun i => expChart ((t • delayedTangent n A j) i)))+
    ∑ l : Link 4 (scaleIndex n (j+1)), relativeKernelCost s
      (quaternion (referenceFamily n (variation V A t) (j+1) l))
      (finestField n j (fixedChart n j V (t • delayedTangent n A j)) l) := by
  rw [kernelFactor_sum_succ]
  change (∑ k : KernelIndex n j, kernelFactor n s j V k
      (fun i => expChart ((t • delayedTangent n A j) i)))+
    ∑ l : Link 4 (scaleIndex n (j+1)), relativeKernelCost s
      (mean (rootedSection (scaleIndex n (j+1)) (referenceFamily n V (j+1))
        (fun i => expChart (t • delayedTangent n A (j+1) (.inr i)))) l)
      (finestField n j (fixedChart n j V (t • delayedTangent n A j)) l) = _
  rw [rootedSection_delayed]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro l _
  rw [show referenceFamily n (variation V A t) (j+2)=
      referenceLift (referenceFamily n (variation V A t) (j+1)) by rfl,mean_referenceLift]

private lemma delayed_kernel_succ (n : ℕ) (s : ℝ) (V : Field n)
    (A : Link 4 n → Vector) (t : ℝ) (j : ℕ) :
    (∑ k : KernelIndex n (j+1), kernelFactor n s (j+1) V k
      (fun i => expChart ((t • delayedTangent n A (j+1)) i)))=
      s*8*∑ l : Link 4 n, potential (expChart (t • A l)) := by
  induction j with
  | zero =>
    rw [delayed_kernel_split,delayed_kernel_zero,zero_add,finest_delayed_zero]
    change (∑ l : Link 4 (doubleIndex n), relativeKernelCost s
      (quaternion (referenceLift (variation V A t) l)) (referenceLift V l))=_
    have h (l : Link 4 (doubleIndex n)) :
        referenceLift (variation V A t) l*(referenceLift V l)⁻¹ =
          referenceLift (fun e => expChart (t • A e)) l := by
      change referenceLift ((fun e => expChart (t • A e))*V) l*(referenceLift V l)⁻¹=_
      rw [referenceLift_mul,Pi.mul_apply,mul_inv_cancel_right]
    simp only [kernel_quaternion,h,←mul_sum,sum_referenceLift _ _
      SU2WilsonAssembly.Periodic.potential_one]
    ring
  | succ j ih =>
    rw [delayed_kernel_split,ih,finest_delayed_succ]
    simp only [kernel_aligned,sum_const_zero,add_zero]

private lemma delayed_cost (n j : ℕ) (β α a t : ℝ) :
    fixedChartCost n (j+1) β α (constantField n a) (t • delayedTangent n (crossedDirection n) (j+1)) =
      β*4^(j+2)*(Fintype.card (Site 4 n):ℝ)*crossedPlaquette a t+
        16*(α*β)*(Fintype.card (Site 4 n):ℝ)*(1-Real.cos t) := by
  let V := constantField n a
  let A := crossedDirection n
  change fixedCost n (j+1) β α V (fun i => expChart ((t • delayedTangent n A (j+1)) i))=_
  rw [fixedCost_eq_factors, delayed_kernel_succ, sum_crossed_potential]
  change β*SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+2))
    (finestField n (j+1) (fixedChart n (j+1) V (t • delayedTangent n A (j+1))))+_ = _
  rw [finest_delayed_succ,referenceFamily_action,crossedAction]
  ring

private lemma liftTangent_mass (n : ℕ) (A : Link 4 n → Vector) (k : ℕ) :
    (∑ e : Link 4 (scaleIndex n k), ‖liftTangent n A k e‖^2)=
      8^k*∑ e : Link 4 n, ‖A e‖^2 := by
  induction k with
  | zero => simp [liftTangent,scaleIndex]
  | succ k ih =>
    have h := sum_referenceLift (fun e => Multiplicative.ofAdd (liftTangent n A k e))
      (fun v : Multiplicative Vector => ‖v.toAdd‖^2) (by change ‖(0 : Vector)‖^2=0; simp)
    change (∑ e : Link 4 (scaleIndex n (k+1)), ‖liftTangent n A (k+1) e‖^2)=
      8*(∑ e : Link 4 (scaleIndex n k), ‖liftTangent n A k e‖^2) at h
    rw [h,ih,pow_succ]
    ring

private lemma delayedTangent_mass (n : ℕ) (A : Link 4 n → Vector) (j : ℕ) :
    (∑ i : NoiseIndex n j, ‖delayedTangent n A j i‖^2) ≤
      2*8^(j+1)*∑ e : Link 4 n, ‖A e‖^2 := by
  induction j with
  | zero => simp [delayedTangent]; positivity
  | succ j ih =>
    have h (f : Link 4 (doubleIndex (scaleIndex n (j+1))) → ℝ) (hf : ∀ e, 0≤f e) :
        (∑ i : RootIndex (scaleIndex n (j+1)),f (rootLink (scaleIndex n (j+1)) i)) ≤
          ∑ e,f e :=
      sum_le_sum_of_injOn _ (rootLink_injective (scaleIndex n (j+1))).injOn
        (subset_univ _) (fun _ _ => le_rfl) (fun e _ _ => hf e)
    have hm := h (fun e => ‖liftTangent n A (j+2) e‖^2) (fun _=>sq_nonneg _)
    change (∑ i : RootIndex (scaleIndex n (j+1)),
      ‖liftTangent n A (j+2) (rootLink (scaleIndex n (j+1)) i)‖^2) ≤
        ∑ e : Link 4 (scaleIndex n (j+2)), ‖liftTangent n A (j+2) e‖^2 at hm
    rw [liftTangent_mass] at hm
    change (∑ i : NoiseIndex n j ⊕ RootIndex (scaleIndex n (j+1)),
      ‖delayedTangent n A (j+1) i‖^2) ≤ _
    rw [Fintype.sum_sum_type]
    have hp : 0≤(8:ℝ)^(j+1)*(∑ e : Link 4 n, ‖A e‖^2) := by positivity
    rw [pow_succ (8:ℝ) (j+1)] at hm
    rw [pow_succ (8:ℝ) (j+1)]
    change (∑ i : NoiseIndex n j, ‖delayedTangent n A j i‖^2)+
      (∑ i : RootIndex (scaleIndex n (j+1)),
        ‖liftTangent n A (j+2) (rootLink (scaleIndex n (j+1)) i)‖^2) ≤ _
    linarith only [ih,hm,hp]

private lemma one_sub_cos_second :
    deriv (deriv (fun t : ℝ => 1-Real.cos t)) 0=1 := by
  rw [show deriv (fun t : ℝ => 1-Real.cos t)=Real.sin by
    funext t
    simp (disch := fun_prop) only [deriv_fun_sub,deriv_const,Real.deriv_cos,zero_sub,
      neg_neg]]
  rw [Real.deriv_sin,Real.cos_zero]

private lemma delayed_log_second (n j : ℕ) (β α a : ℝ) :
    deriv (deriv (fun t : ℝ => fixedLogHamiltonian n (j+1) β α (constantField n a)
      (t • delayedTangent n (crossedDirection n) (j+1)))) 0 =
      β*4^(j+2)*(Fintype.card (Site 4 n):ℝ)*(-8*(Real.cos a)^2*(Real.sin a)^2)+
      16*(α*β)*(Fintype.card (Site 4 n):ℝ)+
      (2/3:ℝ)*∑ i : NoiseIndex n (j+1), ‖delayedTangent n (crossedDirection n) (j+1) i‖^2 := by
  let B := delayedTangent n (crossedDirection n) (j+1)
  let action := fun t => β*4^(j+2)*(Fintype.card (Site 4 n):ℝ)*crossedPlaquette a t
  let mismatch := fun t : ℝ => 16*(α*β)*(Fintype.card (Site 4 n):ℝ)*(1-Real.cos t)
  let haar := fun t : ℝ => ∑ i : NoiseIndex n (j+1), haarPotential (t • B i)
  have h : (fun t : ℝ => fixedLogHamiltonian n (j+1) β α (constantField n a) (t • B)) =
      (fun t => (action t+mismatch t)+haar t) := by
    funext t
    unfold fixedLogHamiltonian
    change fixedChartCost n (j+1) β α (constantField n a) (t • B)+haar t=_
    rw [delayed_cost]
  have ha : ContDiffAt ℝ 2 action 0 :=
    contDiffAt_const.mul (contDiff_crossedPlaquette a).contDiffAt
  have hk : ContDiffAt ℝ 2 mismatch 0 := by dsimp [mismatch]; fun_prop
  have hh : ContDiffAt ℝ 2 haar 0 := by
    exact ContDiffAt.sum (fun i _ => WilsonCurrentWard.contDiffAt_haarPotential_line (B i))
  have haa : deriv (deriv action) 0 =
      β*4^(j+2)*(Fintype.card (Site 4 n):ℝ)*(-8*(Real.cos a)^2*(Real.sin a)^2) := by
    unfold action
    rw [deriv2_const_mul _ (crossedPlaquette a),crossedPlaquette_second]
  have hkk : deriv (deriv mismatch) 0=16*(α*β)*(Fintype.card (Site 4 n):ℝ) := by
    unfold mismatch
    rw [deriv2_const_mul _ (fun t => 1-Real.cos t),one_sub_cos_second,mul_one]
  change deriv (deriv (fun t : ℝ => fixedLogHamiltonian n (j+1) β α (constantField n a) (t • B))) 0=_
  rw [h,deriv_deriv_add_of_contDiffAt (ha.add hk) hh,
    deriv_deriv_add_of_contDiffAt ha hk,haa,hkk]
  rw [WilsonCurrentWard.selectedHaar_ray_second B]

/-- In every volume and after at least three eliminations, a retained field
with thermal plaquette curvature on all reference lifts makes the canonical
rooted log Hamiltonian strictly concave in a direction fixing every current root.
The Hamiltonian includes all normalized kernels and the Haar chart density. -/
theorem canonical_complement_negative (n j : ℕ) (hj : 2≤j) :
    let β : ℝ := (16:ℝ)^(j+1)
    ∃ V : Field n, ∃ B : HistoryTangent n j,
      (∀ k (p : Plaquette 4 (scaleIndex n k)),
        β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p (referenceFamily n V k)≤512) ∧
      (∀ i : RootIndex n, B (coarsestIndex n j i)=0) ∧
      deriv (deriv (fun t : ℝ => fixedLogHamiltonian n j β 4 V (t • B))) 0 ≤
        -24*β*(Fintype.card (Site 4 n):ℝ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  let u : ℝ := 4^(k+2)
  let β : ℝ := 16^(k+2)
  let N : ℝ := Fintype.card (Site 4 n)
  let q : ℝ := 16/u
  let a := Real.arcsin (Real.sqrt q)
  let B := delayedTangent n (crossedDirection n) (k+1)
  have hu : 64≤u := by
    have he : 3≤k+2 := by omega
    calc
      (64:ℝ) = 4^3 := by norm_num
      _ ≤ 4^(k+2) := pow_le_pow_right₀ (by norm_num) he
  have hu' : 0<u := by linarith
  have hβ : β=u^2 := by
    dsimp [β,u]
    rw [pow_two,←mul_pow]
    norm_num
  have hβ' : 0<β := by dsimp [β]; positivity
  have hN : 0≤N := by dsimp [N]; positivity
  have hq : 0≤q := by dsimp [q]; positivity
  have hq' : q≤1/4 := by
    dsimp [q]
    exact (div_le_iff₀ hu').2 (by linarith)
  have hsin : (Real.sin a)^2=q := by
    have hs : Real.sqrt q ≤ 1 := (Real.sqrt_le_iff.mpr ⟨by norm_num,hq'.trans (by norm_num)⟩)
    rw [show a=Real.arcsin (Real.sqrt q) by rfl,
      Real.sin_arcsin ((by norm_num : (-1:ℝ)≤0).trans (Real.sqrt_nonneg q)) hs,Real.sq_sqrt hq]
  have hcos : 3/4≤(Real.cos a)^2 := by linarith [Real.sin_sq_add_cos_sq a]
  have huq : u*q=16 := by dsimp [q]; field_simp
  have hquiet (p : Plaquette 4 n) :
      β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p (constantField n a)≤512 := by
    rw [basePlaquette]
    split_ifs
    · rw [show (Real.sin a)^4=((Real.sin a)^2)^2 by ring,hsin,hβ]
      linear_combination 2*(u*q+16)*huq
    · simp
  change ∃ V : Field n, ∃ L : HistoryTangent n (k+1), _
  refine ⟨constantField n a,B,?_,delayedTangent_current n (crossedDirection n) (k+1),?_⟩
  · exact referenceFamily_plaquette_le n _ β 512 (by norm_num) hquiet
  · rw [delayed_log_second,hsin]
    have hM := delayedTangent_mass n (crossedDirection n) (k+1)
    rw [sum_crossed_sq] at hM
    have h8 : (8:ℝ)^(k+2)≤β := by
      dsimp [β]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hMN : (∑ i : NoiseIndex n (k+1), ‖B i‖^2) ≤ 4*β*N :=
      hM.trans (by
        change 2*8^(k+1+1)*(2*N) ≤ 4*β*N
        rw [show k+1+1=k+2 by omega]
        linarith only [mul_le_mul_of_nonneg_right h8 hN])
    have hneg : β*u*N*(-8*(Real.cos a)^2*q) ≤ -96*β*N := by
      rw [show β*u*N*(-8*(Real.cos a)^2*q) = -8*(u*q)*((Real.cos a)^2*(β*N)) by ring,huq]
      linarith only [mul_le_mul_of_nonneg_right hcos (mul_nonneg hβ'.le hN)]
    change β*u*N*(-8*(Real.cos a)^2*q)+16*(4*β)*N+
      (2/3:ℝ)*∑ i : NoiseIndex n (k+1), ‖B i‖^2 ≤ -24*β*N
    linarith only [hneg,hMN,mul_nonneg hβ'.le hN]

end Mettapedia.QuantumTheory.YangMills.WilsonCanonicalHistoryInstability
