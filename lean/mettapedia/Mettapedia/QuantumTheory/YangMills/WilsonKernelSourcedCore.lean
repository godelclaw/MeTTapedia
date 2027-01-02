/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKernelBadPatterns
import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedPeak

/-!
# Source-centered estimates for the actual adjacent Wilson kernels

Fix the older entering field and the exterior of a core of independent
current roots. The complete winding source enters the stationarity
condition at the sourced maximum. A chord Taylor bound gives a
quadratic estimate relative to this actual maximum on the full core
product Haar domain.

The annular comparison includes the normalizers of both adjacent kernels.
The marked integral is bounded by an unmasked source in the same
Wilson prefix and exterior cutoff. An outgoing radius defect changes
the Haar precision only on the roots that touch that row. At an explicit
width threshold, a small curvature mark supported on the actual
outgoing plaquette neighborhoods pays the resulting entropy cost.
Pairing Haar reflections gives a denominator bound through any trial
of the actual integrated current law, including its winding sources.
At annular trials the positive completed-reference interpolation
has a common thermal width. For the conditional peak at a fixed older
field, the two width changes are paid by logarithmic coefficients on
the respective curvature neighborhoods under the same winding source.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Finset Set MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonKernelSourcedCore
open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedBlock SU2WilsonAveragedPaths
open SU2WilsonAveragedRooted SU2WilsonAveragedKernel SU2WilsonBlockIntegration
open SU2WilsonAveragedRegional (rootLink)
open Mettapedia.ProbabilityTheory.LocalConvexity (mass mass_smul)
open WilsonActionTaylor WilsonRegionalMinimum WilsonConditionalKinetic
open WilsonKernelConditionalCoercivity WilsonKineticWinding WilsonWindingHaarIncrement
open WilsonGeneratedPeak (distanceCost distanceCost_nonneg)
open WilsonConditionalReference (referenceHessianBudget referenceHessianBudget_pos referenceForceBudget_le)
open WilsonKernelSourceComparison (energy_at_zero ray ray_smooth ray_second_bound)

local instance rootFinsetCompl (n : ℕ) : Compl (Finset (RootIndex n)) :=
  ⟨fun D=>Finset.univ \ D⟩

def sourceValue (n j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (u : RootConfig n) : ℝ :=
  integerEnergy j T (rootedSection n V u)

def chordTangent {n : ℕ} (u w : RootConfig n) : Tangent n :=
  fun i => vectorL (relativeScore (u i) (w i))

private lemma chordDistance_sq (u w : SU2) :
    chordDistance u w^2=2*potential (u*w⁻¹) := by
  rw [chordDistance,←norm_relative_chord,norm_quaternion_sub_one_sq]

private lemma rootExp_chord (u w : SU2) (a : Vector) (ha : ‖a‖≤Real.pi)
    (he : expChart a=u*w⁻¹) : ‖a‖≤2*chordDistance u w := by
  have hl := SU2HaarLaplace.potential_expChart_lower ha
  have hh := mul_le_mul_of_nonneg_left hl (sq_nonneg Real.pi)
  have heq : Real.pi^2*(2/Real.pi^2*‖a‖^2)=2*‖a‖^2 := by field_simp
  rw [heq,he] at hh
  have hπ : Real.pi^2≤16 := by nlinarith only [Real.pi_le_four,Real.pi_pos]
  have hp := mul_le_mul_of_nonneg_right hπ (potential_bounds (u*w⁻¹)).1
  nlinarith only [hh,hp,chordDistance_sq u w,norm_nonneg a,show 0≤chordDistance u w from norm_nonneg _]

private lemma rootExp_chordTangent (u w : SU2) (a : Vector) (ha : ‖a‖≤Real.pi)
    (he : expChart a=u*w⁻¹) :
    ‖a-vectorL (relativeScore u w)‖≤8*potential (u*w⁻¹) := by
  have hc : vectorL (relativeScore u w)=Real.sinc ‖a‖ • a := by
    unfold relativeScore
    rw [←Quaternion.sub_re_self,map_sub,vectorL_real,sub_zero,←he]
    exact vector_expChart a
  rw [hc]
  by_cases hz : a=0
  · simp only [hz,smul_zero,sub_zero,norm_zero]
    exact mul_nonneg (by norm_num) (potential_bounds _).1
  · have ha₀ : 0<‖a‖ := norm_pos_iff.mpr hz
    have ht : ‖a-Real.sinc ‖a‖ • a‖=|‖a‖-Real.sin ‖a‖| := by
      have he := sub_smul (1:ℝ) (Real.sinc ‖a‖) a
      rw [one_smul] at he
      rw [←he,norm_smul,Real.norm_eq_abs,Real.sinc_of_ne_zero ha₀.ne']
      rw [show (1-Real.sin ‖a‖/‖a‖)=(‖a‖-Real.sin ‖a‖)/‖a‖ by field_simp,
        abs_div,abs_of_pos ha₀,div_mul_cancel₀ _ ha₀.ne']
    rw [ht]
    have hsin := Real.abs_sub_sin_le ‖a‖
    rw [abs_of_nonneg ha₀.le] at hsin
    have hθ : ‖a‖^3≤4*‖a‖^2 := by
      simpa only [pow_succ,mul_comm] using
        mul_le_mul_of_nonneg_left (ha.trans Real.pi_le_four) (sq_nonneg ‖a‖)
    have hd := mul_self_le_mul_self ha₀.le (rootExp_chord u w a ha he)
    calc
      _≤‖a‖^3/6 := hsin
      _≤‖a‖^2 := by nlinarith only [hθ,sq_nonneg ‖a‖]
      _≤_ := by nlinarith only [hd,chordDistance_sq u w]

private lemma exists_displacement (n : ℕ) (V : Field n) (u w : RootConfig n) :
    ∃a : Tangent n,
      field n (rootedSection n V w) a=rootedSection n V u ∧
      (∀i,‖a i‖≤Real.pi) ∧ (∀i,‖a i‖≤2*chordDistance (u i) (w i)) ∧
        ∀i,‖a i-chordTangent u w i‖≤8*potential (u i*(w i)⁻¹) := by
  let v : RootConfig n := fun i => u i*(w i)⁻¹
  obtain ⟨a,_,ha,he⟩ := exists_root_log n univ v (fun i hi=>False.elim (hi (mem_univ i)))
  have hfield : field n (rootedSection n V w) a=rootedSection n V u := by
    rw [field_eq_rootedSection]
    congr 1
    funext i
    simp only [rotateRoot,he,v,mul_assoc,inv_mul_cancel,mul_one]
  exact ⟨a,hfield,ha,fun i=>rootExp_chord (u i) (w i) (a i) (ha i) (he i),
    fun i=>rootExp_chordTangent (u i) (w i) (a i) (ha i) (he i)⟩

private lemma force_all (n j : ℕ) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (a : Tangent n) :
    |fderiv ℝ (energy n j U T) 0 a|≤2*referenceHessianBudget*(∑i,‖a i‖) := by
  have h := energy_force_bound n j U (by norm_num : (0:ℝ)≤2)
    (fun p=>WilsonWindingLocality.chordSize_le_two U p) T a
  exact h.trans (by
    have hm := mul_le_mul_of_nonneg_right referenceForceBudget_le
      (show 0≤∑i,‖a i‖ from sum_nonneg (fun i _=>norm_nonneg _))
    nlinarith only [hm])

private lemma ray_derivative_zero (n j : ℕ) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (a : Tangent n) :
    HasDerivAt (ray n j U T a) (fderiv ℝ (energy n j U T) 0 a) 0 := by
  have h := ((energy_at_zero n j U T).differentiableAt (by simp)).hasFDerivAt
  have ha : HasDerivAt (fun t : ℝ=>t • a) a 0 := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const a
  have hc : HasFDerivAt (energy n j U T) (fderiv ℝ (energy n j U T) 0) ((0:ℝ) • a) := by
    simpa only [zero_smul] using h
  unfold ray
  exact hc.comp_hasDerivAt 0 ha

private lemma real_taylor_remainder {f : ℝ→ℝ} (hf : ContDiff ℝ 2 f) {B : ℝ}
    (hB : ∀t,|iteratedDeriv 2 f t|≤B) :
    |f 1-f 0-deriv f 0|≤B/2 := by
  have hw (k : ℕ) (hk : k≤2) :
      iteratedDerivWithin k f (Set.Icc (0:ℝ) 1) 0=iteratedDeriv k f 0 := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc (by norm_num))
        (hf.of_le (by exact_mod_cast hk)).contDiffAt (by norm_num : (0:ℝ)∈Set.Icc 0 1)]
  obtain ⟨t,_,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f:=f) (n:=1)
    (x₀:=0) (x:=1) (by norm_num) hf.contDiffOn
  have hpoly : taylorWithinEval f 1 (Set.uIcc (0:ℝ) 1) 0 1=f 0+deriv f 0 := by
    rw [Set.uIcc_of_le zero_le_one]
    norm_num only [taylorWithinEval_succ,taylor_within_zero_eval,Nat.factorial_succ,
      Nat.factorial_zero,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,sub_zero,
      one_pow,one_mul,mul_one,inv_one,one_smul,smul_eq_mul]
    rw [hw 1 (by decide)]
    simp
  rw [hpoly] at he
  norm_num at he
  rw [show f 1-f 0-deriv f 0=f 1-(f 0+deriv f 0) by ring,he,abs_div]
  rw [abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  exact div_le_div_of_nonneg_right (hB t) (by norm_num : (0:ℝ)≤2)

private lemma energy_displacement_remainder (n j : ℕ) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (a : Tangent n) :
    |integerEnergy j T (field n U a)-integerEnergy j T U-fderiv ℝ (energy n j U T) 0 a|≤
      referenceHessianBudget*mass a/2 := by
  have h := real_taylor_remainder (ray_smooth n j U T a) (ray_second_bound n j U T a)
  rw [(ray_derivative_zero n j U T a).deriv] at h
  simpa only [ray,one_smul,zero_smul,energy,field_zero] using h

theorem source_chord_taylor (n j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (u w : RootConfig n) :
    |sourceValue n j V T u-sourceValue n j V T w-
      fderiv ℝ (energy n j (rootedSection n V w) T) 0 (chordTangent u w)|≤
      20*referenceHessianBudget*distanceCost u w := by
  obtain ⟨a,hfield,_,hchord,htan⟩ := exists_displacement n V u w
  let U := rootedSection n V w
  let D := fderiv ℝ (energy n j U T) 0
  let b := chordTangent u w
  have hm : mass a≤8*distanceCost u w := by
    unfold mass distanceCost
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have h := mul_self_le_mul_self (norm_nonneg _) (hchord i)
    nlinarith only [h,chordDistance_sq (u i) (w i)]
  have hR := energy_displacement_remainder n j U T a
  rw [hfield] at hR
  have hT : (∑i,‖(a-b) i‖)≤8*distanceCost u w := by
    simpa only [Pi.sub_apply,distanceCost,mul_sum] using sum_le_sum (fun i (_ : i∈Finset.univ)=>htan i)
  have hD := force_all n j U T (a-b)
  change |D (a-b)|≤_ at hD
  rw [map_sub] at hD
  have he : sourceValue n j V T u-sourceValue n j V T w-D b=
      (sourceValue n j V T u-sourceValue n j V T w-D a)+(D a-D b) := by ring
  change |sourceValue n j V T u-sourceValue n j V T w-D b|≤_
  rw [he]
  apply (abs_add_le _ _).trans
  change |sourceValue n j V T u-sourceValue n j V T w-D a|+|D a-D b|≤_
  change |sourceValue n j V T u-sourceValue n j V T w-D a|≤_ at hR
  nlinarith only [hR,hD,mul_le_mul_of_nonneg_left hm referenceHessianBudget_pos.le,
    mul_le_mul_of_nonneg_left hT (show 0≤2*referenceHessianBudget by positivity [referenceHessianBudget_pos])]

theorem source_chord_lipschitz (n j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (u w : RootConfig n) :
    |sourceValue n j V T u-sourceValue n j V T w|≤
      8*referenceHessianBudget*(∑i,chordDistance (u i) (w i)) := by
  obtain ⟨a,hfield,ha,hchord,_⟩ := exists_displacement n V u w
  let U := rootedSection n V w
  have h := energy_increment n j U (by norm_num : (0:ℝ)≤2)
    (fun p=>WilsonWindingLocality.chordSize_le_two U p) T a
  rw [hfield] at h
  have hM : mass a≤4*(∑i,‖a i‖) := by
    unfold mass
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    nlinarith only [ha i,Real.pi_le_four,norm_nonneg (a i)]
  have hd : (∑i,‖a i‖)≤2*(∑i,chordDistance (u i) (w i)) := by
    simpa only [mul_sum] using sum_le_sum (fun i (_ : i∈Finset.univ)=>hchord i)
  have ha₀ : 0≤∑i,‖a i‖ := sum_nonneg (fun i _=>norm_nonneg _)
  change |sourceValue n j V T u-sourceValue n j V T w|≤_ at h
  nlinarith only [h,mul_le_mul_of_nonneg_left hM referenceHessianBudget_pos.le,
    mul_le_mul_of_nonneg_right referenceForceBudget_le ha₀,
    mul_le_mul_of_nonneg_left hd referenceHessianBudget_pos.le]

def sourcedKernel (n j : ℕ) (s β t : ℝ) (X : Field (doubleIndex (doubleIndex n)))
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) : C(RootConfig n,ℝ) :=
  ⟨fun u=>twoKernel n s X V u*Real.exp (t*β*sourceValue n j V T u),by
    unfold sourceValue
    fun_prop⟩

lemma sourcedKernel_pos (n j : ℕ) (s β t : ℝ) (X : Field (doubleIndex (doubleIndex n)))
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (u : RootConfig n) :
    0<sourcedKernel n j s β t X V T u := mul_pos (twoKernel_pos n s X V u) (Real.exp_pos _)

private lemma log_sourcedKernel (n j : ℕ) (s β t : ℝ) (X : Field (doubleIndex (doubleIndex n)))
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (u : RootConfig n) :
    Real.log (sourcedKernel n j s β t X V T u)=Real.log (twoKernel n s X V u)+t*β*sourceValue n j V T u := by
  simp only [sourcedKernel,ContinuousMap.coe_mk,Real.log_mul (twoKernel_pos n s X V u).ne'
    (Real.exp_pos _).ne',Real.log_exp]

private lemma source_debit {s β t : ℝ} (hβ : 0≤β) (hwidth : 4*β≤s)
    (htmax : t≤WilsonKineticResponse.sourceRate) :
    t*β*referenceHessianBudget≤s/4000000000 := by
  have ht := (mul_le_mul_of_nonneg_right htmax referenceHessianBudget_pos.le).trans
    WilsonWindingRegionalPayment.frozen_rate_hessian_nanobudget
  nlinarith only [mul_le_mul_of_nonneg_right ht hβ,hwidth]

private lemma rootCurve_fixed {n : ℕ} (D : Finset (RootIndex n)) (u w : RootConfig n)
    (hu : ∀i∉D,u i=w i) (a : ℝ) (i : RootIndex n) (hi : i∉D) :
    rootCurve u w a i=w i := by
  simp only [rootCurve,hu i hi,relativeScore,mul_inv_cancel,quaternion_one,Quaternion.im_one,
    map_zero,smul_zero,expChart_zero,one_mul]

private lemma sourceValue_curve_derivative (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (u w : RootConfig n) :
    HasDerivAt (fun t=>sourceValue n j V T (rootCurve u w t))
      (fderiv ℝ (energy n j (rootedSection n V w) T) 0 (chordTangent u w)) 0 := by
  have he : (fun t=>sourceValue n j V T (rootCurve u w t))=
      ray n j (rootedSection n V w) T (chordTangent u w) := by
    funext t
    unfold sourceValue ray energy
    rw [field_eq_rootedSection]
    rfl
  rw [he]
  exact ray_derivative_zero n j _ T _

private lemma update_distance (n : ℕ) (w : RootConfig n) (i : RootIndex n) (R : SU2) :
    (∑j,chordDistance (Function.update w i R j) (w j))=chordDistance R (w i) := by
  rw [sum_eq_single i]
  · rw [Function.update_self]
  · intro j _ hj
    simp [Function.update_of_ne hj,chordDistance]
  · simp

private lemma source_maximum_alignment (n j : ℕ) {s β t : ℝ} (hs : 0<s)
    (hβ : 0≤β) (hwidth : 4*β≤s) (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate)
    (X : Field (doubleIndex (doubleIndex n))) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (w : RootConfig n)
    (hpeak : ∀u, (∀i∉D,u i=w i)→sourcedKernel n j s β t X V T u≤sourcedKernel n j s β t X V T w)
    (hX : ∀i∈D,(3/4:ℝ)≤‖mean X (rootLink n i)‖) (i : RootIndex n) (hi : i∈D) :
    (9/16:ℝ)≤pairing (w i) (incomingMean n X V i) := by
  let q := incomingMean n X V
  obtain ⟨r,R,hr,hq⟩ := annular_direction (q i) (by simpa only [q,norm_incomingMean] using hX i hi)
  let u := Function.update w i R
  have hu (k : RootIndex n) (hk : k∉D) : u k=w k := by
    have hki : k≠i := by intro h; subst k; exact hk hi
    exact Function.update_of_ne hki _ _
  have hm := Real.log_le_log (sourcedKernel_pos n j s β t X V T u) (hpeak u hu)
  rw [log_sourcedKernel,log_sourcedKernel] at hm
  have hmod := source_chord_lipschitz n j V T u w
  change _≤8*referenceHessianBudget*(∑k,chordDistance (Function.update w i R k) (w k)) at hmod
  rw [update_distance] at hmod
  have h₀ : 0≤chordDistance R (w i) := norm_nonneg _
  have hch := mul_le_mul_of_nonneg_left ((abs_le.mp hmod).1) (mul_nonneg ht hβ)
  have hde := mul_le_mul_of_nonneg_right (source_debit hβ hwidth htmax) h₀
  have hlog : Real.log (profile n s q V u)-Real.log (profile n s q V w)≤
      s*(1/96:ℝ)*chordDistance R (w i) := by
    rw [←twoKernel_log_difference n s X V u w]
    nlinarith only [hm,hch,hde,mul_nonneg hs.le h₀]
  have h := single_update_alignment n hs q V w i r R hr hq
    (ε:=1/96) (by norm_num) le_rfl hlog
  exact (by norm_num : (9/16:ℝ)≤(3/4)*(1-(32/9)*(1/4+1/96)^2)).trans h

/-- Full core Haar cap at the actual sourced maximizer. The old field
needs annular incoming means on the varied roots. -/
theorem sourcedKernel_growth (n j : ℕ) {s β t : ℝ} (hs : 0<s)
    (hβ : 0≤β) (hwidth : 4*β≤s) (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate)
    (X : Field (doubleIndex (doubleIndex n))) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (w : RootConfig n)
    (hpeak : ∀u, (∀i∉D,u i=w i)→sourcedKernel n j s β t X V T u≤sourcedKernel n j s β t X V T w)
    (hX : ∀i∈D,(3/4:ℝ)≤‖mean X (rootLink n i)‖)
    (u : RootConfig n) (hu : ∀i∉D,u i=w i) :
    (s/24)*distanceCost u w≤
      Real.log (sourcedKernel n j s β t X V T w)-Real.log (sourcedKernel n j s β t X V T u) := by
  let q := incomingMean n X V
  let b := fderiv ℝ (energy n j (rootedSection n V w) T) 0 (chordTangent u w)
  let F := sourceValue n j V T
  let G := sourcedKernel n j s β t X V T
  let C := profileCost n s q V
  have hC (v : RootConfig n) : C v-C w=
      -Real.log (twoKernel n s X V v)+Real.log (twoKernel n s X V w) := by
    unfold C
    rw [profileCost_log,profileCost_log]
    have h := twoKernel_log_difference n s X V v w
    linarith only [h]
  have hM : IsLocalMin (fun a : ℝ=>C (rootCurve u w a)-t*β*F (rootCurve u w a)) 0 := by
    apply Filter.Eventually.of_forall
    intro a
    change C (rootCurve u w 0)-t*β*F (rootCurve u w 0)≤C (rootCurve u w a)-t*β*F (rootCurve u w a)
    rw [rootCurve_zero]
    have h := Real.log_le_log (sourcedKernel_pos n j s β t X V T _)
      (hpeak _ (rootCurve_fixed D u w hu a))
    rw [log_sourcedKernel,log_sourcedKernel] at h
    have hh := hC (rootCurve u w a)
    change _+t*β*F (rootCurve u w a)≤_+t*β*F w at h
    linarith only [h,hh]
  have hd := (profileCost_hasDerivAt n s q V w u).sub
    ((sourceValue_curve_derivative n j V T u w).const_mul (t*β))
  have hslope : profileSlope n s q V w u-t*β*b=0 := hM.hasDerivAt_eq_zero hd
  have ha (i : RootIndex n) : (9/16:ℝ)*potential (u i*(w i)⁻¹)≤
      potential (u i*(w i)⁻¹)*pairing (w i) (q i) := by
    by_cases hi : i∈D
    · rw [mul_comm ((9/16:ℝ))]
      exact mul_le_mul_of_nonneg_left
        (source_maximum_alignment n j hs hβ hwidth ht htmax X V T D w hpeak hX i hi)
        (potential_bounds _).1
    · simp [hu i hi,SU2WilsonAssembly.Periodic.potential_one]
  have hcore := profileCost_supporting n hs q V w u (9/16) ha
  change profileSlope n s q V w u+s*((9/16:ℝ)-1/2)*distanceCost u w≤C u-C w at hcore
  have hSrc := (abs_le.mp (source_chord_taylor n j V T u w)).2
  change F u-F w-b≤20*referenceHessianBudget*distanceCost u w at hSrc
  have hSrc' := mul_le_mul_of_nonneg_left hSrc (mul_nonneg ht hβ)
  have hdeb := mul_le_mul_of_nonneg_right (source_debit hβ hwidth htmax) (distanceCost_nonneg u w)
  rw [log_sourcedKernel,log_sourcedKernel]
  change _≤_+t*β*F w-(_+t*β*F u)
  nlinarith only [hcore,hslope,hSrc',hdeb,hC u,mul_nonneg hs.le (distanceCost_nonneg u w)]

private lemma source_force_square (n j : ℕ) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 (doubleIndex n))) (a : Tangent n) :
    (fderiv ℝ (energy n j U T) 0 a)^2≤
      2*referenceHessianBudget*mass a*integerEnergy j T U := by
  let d := fderiv ℝ (energy n j U T) 0 a
  let k := referenceHessianBudget*mass a
  let f := integerEnergy j T U
  have hk : 0≤k := mul_nonneg referenceHessianBudget_pos.le
    (sum_nonneg (fun _ _=>sq_nonneg _))
  have h (r : ℝ) : 0≤f+r*d+(k*r^2)/2 := by
    have he := (abs_le.mp (energy_displacement_remainder n j U T (r • a))).2
    rw [mass_smul,map_smul,smul_eq_mul] at he
    have hp := integerEnergy_nonneg j T (field n U (r • a))
    change _-f-r*d≤referenceHessianBudget*(r^2*mass a)/2 at he
    unfold k
    linarith only [he,hp]
  rw [show 2*referenceHessianBudget*mass a*integerEnergy j T U=2*k*f by dsimp only [k,f]; ring]
  change d^2≤2*k*f
  rcases hk.eq_or_lt with hzero|hkpos
  · rw [←hzero,mul_zero,zero_mul]
    have h' := h (-(f+1)/d)
    by_contra! hd
    have hd' : d≠0 := by intro he; simp [he] at hd
    rw [div_mul_cancel₀ _ hd',←hzero,zero_mul,zero_div,add_zero] at h'
    linarith only [h']
  · have hh := h (-d/k)
    have heq : f+(-d/k)*d+(k*(-d/k)^2)/2=(2*k*f-d^2)/(2*k) := by
      field_simp [hkpos.ne']; ring
    rw [heq] at hh
    have hr := (le_div_iff₀ (by positivity : 0<2*k)).mp hh
    linarith only [hr]

private lemma mass_chordTangent {n : ℕ} (u w : RootConfig n) :
    mass (chordTangent u w)≤2*distanceCost u w := by
  unfold mass distanceCost
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hv : chordTangent u w i=vector (u i*(w i)⁻¹) := by
    unfold chordTangent relativeScore vector
    rw [←Quaternion.sub_re_self,map_sub,vectorL_real,sub_zero]
  rw [hv,norm_vector_sq,Thermal.potential_eq]
  nlinarith only [sq_nonneg (1-Thermal.scalar (u i*(w i)⁻¹))]

private lemma sourceValue_supporting_upper (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (u w : RootConfig n) :
    sourceValue n j V T w≤(3/2:ℝ)*sourceValue n j V T u+
      22*referenceHessianBudget*distanceCost w u := by
  let F := sourceValue n j V T
  let m := distanceCost w u
  let a := chordTangent w u
  let d := fderiv ℝ (energy n j (rootedSection n V u) T) 0 a
  let b := F u/2
  let c := 2*referenceHessianBudget*m
  have hF : 0≤F u := integerEnergy_nonneg j T _
  have hb : 0≤b := div_nonneg hF (by norm_num)
  have hc : 0≤c := mul_nonneg (by positivity [referenceHessianBudget_pos]) (distanceCost_nonneg w u)
  have hd : d^2≤4*b*c := by
    have h := source_force_square n j (rootedSection n V u) T a
    have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mass_chordTangent w u)
      (show 0≤2*referenceHessianBudget by positivity [referenceHessianBudget_pos])) hF
    change d^2≤2*referenceHessianBudget*mass a*F u at h
    change 2*referenceHessianBudget*mass a*F u≤2*referenceHessianBudget*(2*m)*F u at hM
    unfold b c
    nlinarith only [h,hM]
  have hD : d≤b+c := (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (add_nonneg hb hc)).mp (by
    rw [sq_abs]
    nlinarith only [hd,sq_nonneg (b-c)]))
  have h := (abs_le.mp (source_chord_taylor n j V T w u)).2
  change F w-F u-d≤20*referenceHessianBudget*m at h
  change F w≤(3/2:ℝ)*F u+22*referenceHessianBudget*m
  unfold b c at hD
  linarith only [h,hD]

/-- The unsourced core maximum already pays the first-order shift.
The additional change at the true sourced maximum is quadratic in the
tilt and proportional to the source at the unsourced field. -/
theorem source_peak_shift_le (n j : ℕ) {s β t : ℝ} (hs : 0<s)
    (hβ : 0≤β) (hwidth : 4*β≤s) (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate)
    (X : Field (doubleIndex (doubleIndex n))) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (w z : RootConfig n) (hz : ∀i∉D,z i=w i)
    (hw : ∀u, (∀i∉D,u i=w i)→twoKernel n s X V u≤twoKernel n s X V w)
    (htpeak : ∀u, (∀i∉D,u i=w i)→sourcedKernel n j s β t X V T u≤sourcedKernel n j s β t X V T z)
    (hX : ∀i∈D,(3/4:ℝ)≤‖mean X (rootLink n i)‖) :
    let f := sourceValue n j V T w
    let shift := Real.log (sourcedKernel n j s β t X V T z)-Real.log (twoKernel n s X V w)
    t*β*f≤shift ∧ shift≤(1+(4:ℝ)/1000000000)*(t*β)*f := by
  let F := sourceValue n j V T
  let a := t*β
  let m := distanceCost z w
  let d := fderiv ℝ (energy n j (rootedSection n V w) T) 0 (chordTangent z w)
  have ha : 0≤a := mul_nonneg ht hβ
  have hm : 0≤m := distanceCost_nonneg z w
  have hF : 0≤F w := integerEnergy_nonneg j T _
  have hwidth' := source_debit hβ hwidth htmax
  change a*referenceHessianBudget≤s/4000000000 at hwidth'
  let q := incomingMean n X V
  have hp (v : RootConfig n) (hv : ∀i∉D,v i=w i) : profile n s q V v≤profile n s q V w := by
    have hg := Real.log_le_log (twoKernel_pos n s X V v) (hw v hv)
    have he := twoKernel_log_difference n s X V v w
    apply (Real.log_le_log_iff (profile_pos n s q V v) (profile_pos n s q V w)).mp
    linarith only [hg,he]
  have hr := profile_fiber_growth hs n q V D w hp
    (fun i hi=>by simpa only [q,norm_incomingMean] using hX i hi) z hz
  have hdist : m=∑i∈D,potential (z i*(w i)⁻¹) := by
    unfold m distanceCost
    symm
    apply sum_subset (subset_univ D)
    intro i _ hi
    rw [hz i hi,mul_inv_cancel,SU2WilsonAssembly.Periodic.potential_one]
  rw [←hdist] at hr
  have he := twoKernel_log_difference n s X V z w
  have hrem := (abs_le.mp (source_chord_taylor n j V T z w)).2
  change F z-F w-d≤20*referenceHessianBudget*m at hrem
  have hsq : d^2≤4*referenceHessianBudget*m*F w := by
    have h := source_force_square n j (rootedSection n V w) T (chordTangent z w)
    have hmass := mass_chordTangent z w
    change d^2≤2*referenceHessianBudget*mass (chordTangent z w)*F w at h
    exact h.trans (by
      have hg := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass
        (show 0≤2*referenceHessianBudget by positivity [referenceHessianBudget_pos])) hF
      change _≤4*referenceHessianBudget*distanceCost z w*F w
      nlinarith only [hg])
  have hslack : 20*a*referenceHessianBudget*m≤(s/12-s/16)*m := by
    have h := mul_le_mul_of_nonneg_right hwidth' hm
    nlinarith only [h,mul_nonneg hs.le hm]
  let c := ((4:ℝ)/1000000000)*a*F w
  let b := (s/16)*m
  have hb : 0≤b := mul_nonneg (by positivity) hm
  have hc : 0≤c := by positivity
  have hsq' : (a*d)^2≤4*b*c := by
    have h₁ := mul_le_mul_of_nonneg_left hsq (sq_nonneg a)
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hwidth' hm) hF) (show 0≤4*a by positivity)
    change (a*d)^2≤4*((s/16)*m)*(((4:ℝ)/1000000000)*a*F w)
    nlinarith only [h₁,h₂]
  have hy : a*d≤b+c := by
    apply (le_abs_self _).trans
    apply (sq_le_sq₀ (abs_nonneg _) (add_nonneg hb hc)).mp
    rw [sq_abs]
    nlinarith only [hsq',sq_nonneg (b-c)]
  have hsource := mul_le_mul_of_nonneg_left hrem ha
  have hlo := Real.log_le_log (sourcedKernel_pos n j s β t X V T w) (htpeak w (fun _ _=>rfl))
  rw [log_sourcedKernel,log_sourcedKernel] at hlo
  change _+a*F w≤_+a*F z at hlo
  dsimp only
  rw [log_sourcedKernel]
  change a*F w≤Real.log (twoKernel n s X V z)+a*F z-Real.log (twoKernel n s X V w) ∧
    Real.log (twoKernel n s X V z)+a*F z-Real.log (twoKernel n s X V w)≤(1+(4:ℝ)/1000000000)*a*F w
  constructor
  · linarith only [hlo]
  · dsimp only [b,c] at hy
    nlinarith only [hr,he,hslack,hsource,hy]

open WilsonGeneratedPeak (reflect reflect_update rooted_reflection chord_mass_eq_distance
  rooted_distanceCost distanceCost_update jointPeakScale)
open WilsonKernelSourceComparison (coreFiber corePeak coreRatio corePeak_pos)

abbrev OldField (n : ℕ) := Field (doubleIndex (doubleIndex n))
abbrev Exterior (n : ℕ) := OldField n × RootConfig n

/-- The adjacent normalized kernels on their actual joint variables. -/
def jointKernel (n : ℕ) (s : ℝ) (V : Field n) : C(Exterior n,ℝ) :=
  ⟨fun p=>twoKernel n s p.1 V p.2,by
    change Continuous (fun p : Exterior n=>
      density (doubleIndex n) s (rootedSection n V p.2,p.1)*density n s (V,rootedSection n V p.2))
    fun_prop⟩

lemma jointKernel_pos (n : ℕ) (s : ℝ) (V : Field n) (p : Exterior n) :
    0<jointKernel n s V p := twoKernel_pos n s p.1 V p.2

def jointSource (n j : ℕ) (s β t : ℝ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) :
    C(Exterior n,ℝ) :=
  ⟨fun p=>sourcedKernel n j s β t p.1 V T p.2,by
    change Continuous (fun p : Exterior n=>jointKernel n s V p*
      Real.exp (t*β*integerEnergy j T (rootedSection n V p.2)))
    fun_prop⟩

lemma jointSource_pos (n j : ℕ) (s β t : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (p : Exterior n) :
    0<jointSource n j s β t V T p := sourcedKernel_pos n j s β t p.1 V T p.2

@[simp] lemma jointSource_zero (n j : ℕ) (s β : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    jointSource n j s β 0 V T=jointKernel n s V := by
  ext p
  simp [jointSource,jointKernel,sourcedKernel]

def outgoingAnnulus (n : ℕ) (V : Field n) (D : Finset (RootIndex n)) (ξ : RootConfig n)
    (w : D→SU2) : Prop :=
  ∀l,Sum.inr l∈SU2WilsonAveragedRegional.touching n 0 D →
    (3/4:ℝ)≤‖mean (rootedSection n V (Function.updateFinset ξ D w)) l‖

def annularCore (n : ℕ) (s : ℝ) (V : Field n) (D : Finset (RootIndex n)) (p : Exterior n) : Prop :=
  (∀i∈D,(3/4:ℝ)≤‖mean p.1 (rootLink n i)‖) ∧
    ∃w : D→SU2, (∀u,coreFiber n D (jointKernel n s V) p u≤coreFiber n D (jointKernel n s V) p w) ∧
      outgoingAnnulus n V D p.2 w

private lemma twoKernel_core_reflection (n : ℕ) {s : ℝ} (hs : 0≤s)
    (V : Field n) (D : Finset (RootIndex n)) (p : Exterior n) (u w : D→SU2)
    (hW : outgoingAnnulus n V D p.2 w) :
    let F := coreFiber n D (jointKernel n s V) p
    (F w)^2≤Real.exp (jointPeakScale s*distanceCost u w)*
      F u*F (fun i=>reflect (w i) (u i)) := by
  let U := rootedSection n V (Function.updateFinset p.2 D u)
  let W := rootedSection n V (Function.updateFinset p.2 D w)
  let u' := fun i=>reflect (w i) (u i)
  let U' := rootedSection n V (Function.updateFinset p.2 D u')
  let P (Z : Field (doubleIndex n)) := density (doubleIndex n) s (Z,p.1)
  let K (Z : Field (doubleIndex n)) := density n s (V,Z)
  have href : (fun e=>reflect (W e) (U e))=U' := by
    unfold W U U'
    rw [←rooted_reflection,reflect_update]
  have h₁ := WilsonGeneratedPeak.product_reflection hs (mean p.1) (norm_mean_le p.1) W U
  change (P W)^2≤Real.exp (2*s*distanceCost U W)*P U*P (fun e=>reflect (W e) (U e)) at h₁
  rw [href] at h₁
  have hdist : distanceCost U W=distanceCost u w := by
    unfold U W
    rw [rooted_distanceCost,distanceCost_update]
  rw [hdist] at h₁
  have h₂ := WilsonGeneratedPeak.next_kernel_regional_reflection_annular n hs V D p.2 u w hW
  change (K W)^2≤Real.exp ((2:ℝ)^89*(s+1)*
    (∑e,‖quaternion (U e)-quaternion (W e)‖^2))*K U*K (fun e=>reflect (W e) (U e)) at h₂
  rw [href,chord_mass_eq_distance,hdist] at h₂
  let d := distanceCost u w
  have hp := mul_le_mul h₁ h₂ (sq_nonneg (K W))
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (density_pos (doubleIndex n) s _).le)
      (density_pos (doubleIndex n) s _).le)
  have hcoef : 2*s+(2:ℝ)^90*(s+1)≤jointPeakScale s := by
    unfold jointPeakScale
    nlinarith only [hs]
  change (P W*K W)^2≤Real.exp (jointPeakScale s*d)*(P U*K U)*(P U'*K U')
  calc
    _≤(Real.exp (2*s*d)*P U*P U')*(Real.exp ((2:ℝ)^89*(s+1)*(2*d))*K U*K U') := by
      rw [mul_pow]
      exact hp
    _=Real.exp ((2*s+(2:ℝ)^90*(s+1))*d)*(P U*K U)*(P U'*K U') := by
      rw [show Real.exp ((2*s+(2:ℝ)^90*(s+1))*d)=
          Real.exp (2*s*d)*Real.exp ((2:ℝ)^89*(s+1)*(2*d)) by rw [←Real.exp_add]; refine congrArg Real.exp ?_; ring]
      ring
    _≤_ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcoef (distanceCost_nonneg u w)))
      (mul_nonneg (density_pos (doubleIndex n) s _).le (density_pos n s _).le))
      (mul_nonneg (density_pos (doubleIndex n) s _).le (density_pos n s _).le)

private lemma unsourced_core_envelope (n : ℕ) {s : ℝ} (hs : 0≤s)
    (V : Field n) (D : Finset (RootIndex n)) (p : Exterior n) (w : D→SU2)
    (hmax : ∀u,coreFiber n D (jointKernel n s V) p u≤coreFiber n D (jointKernel n s V) p w)
    (hW : outgoingAnnulus n V D p.2 w) :
    let F := coreFiber n D (jointKernel n s V) p
    ∀u : D→SU2,F w*Real.exp (-jointPeakScale s*distanceCost u w)≤F u := by
  intro F u
  have hF (u : D→SU2) : 0<F u := twoKernel_pos n s p.1 V _
  have h := twoKernel_core_reflection n hs V D p u w hW
  have hh : (F w)^2≤Real.exp (2*(jointPeakScale s*distanceCost u w/2))*
      F u*F (fun i=>reflect (w i) (u i)) := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
    exact h
  have hlow := WilsonGeneratedPeak.lower_of_reflection (hF w) (hF u).le (hmax _) hh
  rw [show (-2:ℝ)*(jointPeakScale s*distanceCost u w/2)=-jointPeakScale s*distanceCost u w by ring] at hlow
  exact hlow

private lemma unsourced_core_lower (n : ℕ) {s : ℝ} (hs : 0≤s)
    (V : Field n) (D : Finset (RootIndex n)) (p : Exterior n) (w : D→SU2)
    (hmax : ∀u,coreFiber n D (jointKernel n s V) p u≤coreFiber n D (jointKernel n s V) p w)
    (hW : outgoingAnnulus n V D p.2 w) :
    let F := coreFiber n D (jointKernel n s V) p
    F w*Thermal.laplace (jointPeakScale s)^D.card≤∫u : D→SU2,F u := by
  let F := coreFiber n D (jointKernel n s V) p
  change F w*Thermal.laplace (jointPeakScale s)^D.card≤∫u : D→SU2,F u
  rw [←Fintype.card_coe]
  exact WilsonGeneratedPeak.haar_peak_partition_lower _ F w
    (unsourced_core_envelope n hs V D p w hmax hW)

private lemma coreFiber_maximum_eq (n : ℕ) (D : Finset (RootIndex n)) (F : C(Exterior n,ℝ))
    (hF : ∀p,0<F p) (p : Exterior n) (w : D→SU2)
    (hmax : ∀u,coreFiber n D F p u≤coreFiber n D F p w) :
    corePeak n D F p=coreFiber n D F p w := by
  have hp (u : D→SU2) : 0<coreFiber n D F p u := hF (p.1,Function.updateFinset p.2 D u)
  apply le_antisymm
  · change ‖coreFiber n D F p‖≤_
    apply (ContinuousMap.norm_le _ (hp w).le).mpr
    intro u
    rw [Real.norm_eq_abs,abs_of_pos (hp u)]
    exact hmax u
  · simpa only [corePeak,ContinuousMap.coe_mk,Real.norm_eq_abs,abs_of_pos (hp w)] using
      (ContinuousMap.norm_coe_le_norm (coreFiber n D F p) w)

private lemma sourced_core_cap (n j : ℕ) {s β t : ℝ} (hs₀ : 0<s)
    (hβ : 0≤β) (hwidth : 4*β≤s) (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (p : Exterior n) (hX : ∀i∈D,(3/4:ℝ)≤‖mean p.1 (rootLink n i)‖) (z : D→SU2)
    (hz : ∀u,coreFiber n D (jointSource n j s β t V T) p u≤coreFiber n D (jointSource n j s β t V T) p z) :
    let g := coreFiber n D (jointSource n j s β t V T) p
    ∀u : D→SU2,g u≤g z*Real.exp (-(s/24)*distanceCost u z) := by
  let g := coreFiber n D (jointSource n j s β t V T) p
  have hgf (u : D→SU2) : 0<g u := sourcedKernel_pos n j s β t p.1 V T _
  have hgrowth (u : D→SU2) :
      (s/24)*distanceCost u z≤Real.log (g z)-Real.log (g u) := by
    let Z := Function.updateFinset p.2 D z
    let U := Function.updateFinset p.2 D u
    have hU (i : RootIndex n) (hi : i∉D) : U i=Z i := by
      simp only [U,Z,Function.updateFinset,dite_eq_right hi]
    have hZ (v : RootConfig n) (hv : ∀i∉D,v i=Z i) :
        sourcedKernel n j s β t p.1 V T v≤sourcedKernel n j s β t p.1 V T Z := by
      have he : Function.updateFinset p.2 D (fun i : D=>v i)=v := by
        funext i
        by_cases hi : i∈D
        · simp only [Function.updateFinset,dite_eq_left hi]
        · simp only [Function.updateFinset,dite_eq_right hi] at ⊢
          simpa only [Z,Function.updateFinset,dite_eq_right hi] using (hv i hi).symm
      have h := hz (fun i : D=>v i)
      change sourcedKernel n j s β t p.1 V T (Function.updateFinset p.2 D (fun i : D=>v i))≤_ at h
      rwa [he] at h
    have h := sourcedKernel_growth n j hs₀ hβ hwidth ht htmax p.1 V T D Z hZ hX U hU
    change (s/24)*distanceCost U Z≤Real.log (g z)-Real.log (g u) at h
    simpa only [U,Z,distanceCost_update] using h
  have hcap (u : D→SU2) : g u≤g z*Real.exp (-(s/24)*distanceCost u z) := by
    have h := Real.exp_le_exp.mpr (show Real.log (g u)≤Real.log (g z)+-(s/24)*distanceCost u z by
      linarith only [hgrowth u])
    simpa only [Real.exp_log (hgf u),Real.exp_log (hgf z),Real.exp_add] using h
  exact hcap

private lemma update_eq_of_exterior (n : ℕ) (D : Finset (RootIndex n)) (ξ v : RootConfig n)
    (h : ∀i∉D,v i=ξ i) : Function.updateFinset ξ D (fun i : D=>v i)=v := by
  funext i
  by_cases hi : i∈D
  · simp only [Function.updateFinset,dite_eq_left hi]
  · simpa only [Function.updateFinset,dite_eq_right hi] using (h i hi).symm

private lemma distanceCost_symm {ι : Type} [Fintype ι] (u w : ι→SU2) :
    distanceCost u w=distanceCost w u := by
  have h : (∑i,‖quaternion (u i)-quaternion (w i)‖^2)=
      ∑i,‖quaternion (w i)-quaternion (u i)‖^2 :=
    sum_congr rfl (fun i _=>congrArg (fun a : ℝ=>a^2) (norm_sub_rev _ _))
  linarith only [h,chord_mass_eq_distance u w,chord_mass_eq_distance w u]

private lemma core_maximum_update (n : ℕ) (D : Finset (RootIndex n))
    (p : Exterior n) (F : C(Exterior n,ℝ)) (w : D→SU2)
    (hw : ∀u,coreFiber n D F p u≤coreFiber n D F p w)
    (U : RootConfig n) (hU : ∀i∉D,U i=p.2 i) :
    F (p.1,U)≤coreFiber n D F p w := by
  have h := hw (fun i : D=>U i)
  change F (p.1,Function.updateFinset p.2 D (fun i : D=>U i))≤_ at h
  rwa [update_eq_of_exterior n D p.2 U hU] at h

private lemma core_update_outside (n : ℕ) (D : Finset (RootIndex n)) (ξ : RootConfig n)
    (u w : D→SU2) (i : RootIndex n) (hi : i∉D) :
    Function.updateFinset ξ D u i=Function.updateFinset ξ D w i := by
  simp only [Function.updateFinset,dite_eq_right hi]

private lemma core_peak_shift_at (n j : ℕ) {s β t : ℝ} (hs : 0<s)
    (hβ : 0≤β) (hwidth : 4*β≤s) (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (p : Exterior n) (hX : ∀i∈D,(3/4:ℝ)≤‖mean p.1 (rootLink n i)‖)
    (u w z : D→SU2)
    (hw : ∀v,coreFiber n D (jointKernel n s V) p v≤coreFiber n D (jointKernel n s V) p w)
    (hz : ∀v,coreFiber n D (jointSource n j s β t V T) p v≤
      coreFiber n D (jointSource n j s β t V T) p z) :
    Real.log (coreFiber n D (jointSource n j s β t V T) p z)-
      Real.log (coreFiber n D (jointKernel n s V) p w)≤
      (2*t)*β*sourceValue n j V T (Function.updateFinset p.2 D u)+s*distanceCost u w := by
  let W := Function.updateFinset p.2 D w
  let Z := Function.updateFinset p.2 D z
  let U := Function.updateFinset p.2 D u
  have hExt (v : RootConfig n) (hv : ∀i∉D,v i=W i) : ∀i∉D,v i=p.2 i := by
    intro i hi
    simp only [hv i hi,W,Function.updateFinset,dite_eq_right hi]
  have hW (v : RootConfig n) (hv : ∀i∉D,v i=W i) : twoKernel n s p.1 V v≤twoKernel n s p.1 V W :=
    core_maximum_update n D p (jointKernel n s V) w hw v (hExt v hv)
  have hZ (v : RootConfig n) (hv : ∀i∉D,v i=W i) :
      sourcedKernel n j s β t p.1 V T v≤sourcedKernel n j s β t p.1 V T Z :=
    core_maximum_update n D p (jointSource n j s β t V T) z hz v (hExt v hv)
  have hshift := (source_peak_shift_le n j hs hβ hwidth ht htmax p.1 V T D W Z
    (core_update_outside n D p.2 z w) hW hZ hX).2
  have hv := sourceValue_supporting_upper n j V T U W
  rw [distanceCost_symm W U,show distanceCost U W=distanceCost u w from distanceCost_update D p.2 u w] at hv
  have hcoeff : 0≤(1+(4:ℝ)/1000000000)*(t*β) := by positivity
  have hm := mul_le_mul_of_nonneg_left hv hcoeff
  have hD := mul_le_mul_of_nonneg_right (source_debit hβ hwidth htmax) (distanceCost_nonneg u w)
  have hF := mul_nonneg (mul_nonneg ht hβ) (integerEnergy_nonneg j T (rootedSection n V U))
  change _≤(2*t)*β*sourceValue n j V T U+s*distanceCost u w
  change Real.log (coreFiber n D (jointSource n j s β t V T) p z)-
    Real.log (coreFiber n D (jointKernel n s V) p w)≤_ at hshift
  change _≤(3/2:ℝ)*sourceValue n j V T U+_ at hv
  change 0≤(t*β)*sourceValue n j V T U at hF
  nlinarith only [hshift,hm,hD,hF,mul_nonneg hs.le (distanceCost_nonneg u w)]

set_option maxHeartbeats 1600000 in
private lemma continuous_coordinatePotential {ι : Type} (w : ι→SU2) (i : ι) :
    Continuous (fun u : ι→SU2 => potential (u i * (w i)⁻¹)) := by
  have hp : Continuous (fun u : ι→SU2 => u i * (w i)⁻¹) := (continuous_apply i).mul continuous_const
  exact potential.continuous.comp hp

private lemma continuous_distanceCost {ι : Type} [Fintype ι] (w : ι→SU2) :
    Continuous (fun u : ι→SU2 => distanceCost u w) :=
  continuous_finsetSum _ (fun i _ => continuous_coordinatePotential w i)

attribute [local irreducible] jointPeakScale

/-- The exterior peak ratio can be integrated at a larger mark in the
same core law. Both partitions retain the original kernel width. -/
theorem core_peak_le_double_source (n j : ℕ) {s β t : ℝ} (hs : 1≤s)
    (hβ : 0≤β) (hwidth : 4*β≤s) (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (p : Exterior n) (hgood : annularCore n s V D p) :
    let F := jointKernel n s V
    let G := jointSource n j s β t V T
    ((∫u : D→SU2,coreFiber n D F p u)*coreRatio n D F G (jointKernel_pos n s V) p)≤
      (2:ℝ)^(808*D.card)*(∫u : D→SU2,coreFiber n D (jointSource n j s β (2*t) V T) p u) := by
  obtain ⟨hX,w,hw,hW⟩ := hgood
  let F := jointKernel n s V
  let G := jointSource n j s β t V T
  let f := coreFiber n D F p
  let g := coreFiber n D G p
  let g₂ := coreFiber n D (jointSource n j s β (2*t) V T) p
  let R := coreRatio n D F G (jointKernel_pos n s V) p
  have hR : 0<R := div_pos (corePeak_pos n D G (jointSource_pos n j s β t V T) p.1 p.2)
    (corePeak_pos n D F (jointKernel_pos n s V) p.1 p.2)
  have hf (u : D→SU2) : 0<f u := twoKernel_pos n s p.1 V _
  have hs₀ : 0<s := zero_lt_one.trans_le hs
  have ht₀ : 0≤WilsonKineticResponse.sourceRate := ht.trans htmax
  obtain ⟨z,_,hz₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty g.continuous.continuousOn
  have hz (u : D→SU2) : g u≤g z := hz₀ (Set.mem_univ u)
  have hRvalue : R=g z/f w := by
    change corePeak n D G p/corePeak n D F p=_
    rw [coreFiber_maximum_eq n D F (jointKernel_pos n s V) p w hw,
      coreFiber_maximum_eq n D G (jointSource_pos n j s β t V T) p z hz]
  have hlow (u : D→SU2) : (f w*R)*Real.exp (-(jointPeakScale s+s)*distanceCost u w)≤g₂ u := by
    let U := Function.updateFinset p.2 D u
    let m := distanceCost u w
    have htail : Real.log R≤(2*t)*β*sourceValue n j V T U+s*m := by
      have hp : 0<g z := jointSource_pos n j s β t V T (p.1,Function.updateFinset p.2 D z)
      rw [hRvalue,Real.log_div hp.ne' (hf w).ne']
      exact core_peak_shift_at n j hs₀ hβ hwidth ht htmax V T D p hX u w z hw hz
    have hlower := unsourced_core_envelope n hs₀.le V D p w hw hW u
    have hfLog := Real.log_le_log (mul_pos (hf w) (Real.exp_pos _)) hlower
    rw [Real.log_mul (hf w).ne' (Real.exp_pos _).ne',Real.log_exp] at hfLog
    have hlog₂ : Real.log (g₂ u)=Real.log (f u)+(2*t)*β*sourceValue n j V T U :=
      log_sourcedKernel n j s β (2*t) p.1 V T U
    have hExp : Real.log (f w)+Real.log R+(-(jointPeakScale s+s)*m)≤Real.log (g₂ u) := by
      change Real.log (f w)+(-jointPeakScale s*m)≤Real.log (f u) at hfLog
      linarith only [hlog₂,hfLog,htail]
    have h := Real.exp_le_exp.mpr hExp
    have hg₂ : 0<g₂ u := sourcedKernel_pos n j s β (2*t) p.1 V T U
    simpa only [Real.exp_add,Real.exp_log (hf w),Real.exp_log hR,
      Real.exp_log hg₂,m] using h
  have hG : (f w*R)*Thermal.laplace (jointPeakScale s+s)^D.card≤∫u : D→SU2,g₂ u := by
    have h := integral_mono
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume
        (((continuous_distanceCost w).const_mul (-(jointPeakScale s+s))).rexp.const_mul (f w*R)))
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume g₂.continuous) hlow
    rwa [integral_const_mul,WilsonGeneratedPeak.integral_exp_distanceCost,Fintype.card_coe] at h
  have hcap := sourced_core_cap n j (t:=0) hs₀ hβ hwidth le_rfl ht₀ V T D p hX w (by simpa only [jointSource_zero] using hw)
  simp only [jointSource_zero] at hcap
  have hF := WilsonGeneratedPeak.haar_cap_upper f (s/24) (f w) w hcap
  rw [Fintype.card_coe] at hF
  have hspos : 0<s/24 := by positivity
  have hslarge : s/24≤jointPeakScale s+s := by
    linarith only [hs,WilsonGeneratedPeak.jointPeakScale_pos hs₀.le]
  have hratio : (jointPeakScale s+s)/(s/24)≤(2:ℝ)^101 := by
    apply (div_le_iff₀ hspos).mpr
    unfold jointPeakScale
    nlinarith only [hs]
  have hratio' := pow_le_pow_left₀
    (div_nonneg (hspos.le.trans hslarge) hspos.le) hratio 8
  have hL := (Thermal.laplace_le_ratio_pow_mul hspos hslarge).trans
    (mul_le_mul_of_nonneg_right hratio' (Thermal.laplace_pos _).le)
  have hPow := pow_le_pow_left₀ (Thermal.laplace_pos (s/24)).le hL D.card
  rw [mul_pow,←pow_mul,←pow_mul,show 101*(8*D.card)=808*D.card by omega] at hPow
  change (∫u : D→SU2,f u)*R≤(2:ℝ)^(808*D.card)*(∫u : D→SU2,g₂ u)
  calc
    _≤(f w*Thermal.laplace (s/24)^D.card)*R := mul_le_mul_of_nonneg_right hF hR.le
    _≤(f w*((2:ℝ)^(808*D.card)*Thermal.laplace (jointPeakScale s+s)^D.card))*R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (hf w).le) hR.le
    _=(2:ℝ)^(808*D.card)*((f w*R)*Thermal.laplace (jointPeakScale s+s)^D.card) := by ring
    _≤_ := mul_le_mul_of_nonneg_left hG (by positivity)

/-- The finite-core source entropy keeps the two literal peak values.
Both adjacent Haar normalizers occur in both partitions. -/
theorem conditional_source_partition_le (n j : ℕ) {s β t : ℝ} (hs : 1≤s)
    (hβ : 0≤β) (hwidth : 4*β≤s) (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (p : Exterior n) (hgood : annularCore n s V D p) :
    let F := jointKernel n s V
    let G := jointSource n j s β t V T
    (∫u : D→SU2,coreFiber n D G p u)≤(2:ℝ)^(800*D.card)*
      ((∫u : D→SU2,coreFiber n D F p u)*coreRatio n D F G (jointKernel_pos n s V) p) := by
  obtain ⟨hX,w,hw,hW⟩ := hgood
  let F := jointKernel n s V
  let G := jointSource n j s β t V T
  let f := coreFiber n D F p
  let g := coreFiber n D G p
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty g.continuous.continuousOn
  have hgf (u : D→SU2) : 0<g u := sourcedKernel_pos n j s β t p.1 V T _
  have hs₀ : 0<s := zero_lt_one.trans_le hs
  have hcap := sourced_core_cap n j hs₀ hβ hwidth ht htmax V T D p hX z (fun u=>hz (Set.mem_univ u))
  have hg := WilsonGeneratedPeak.haar_cap_upper g (s/24) (g z) z hcap
  rw [Fintype.card_coe] at hg
  have hf : f w*Thermal.laplace (jointPeakScale s)^D.card≤∫u : D→SU2,f u :=
    unsourced_core_lower n hs₀.le V D p w hw hW
  have hb : s/24≤jointPeakScale s := by unfold jointPeakScale; nlinarith only [hs]
  have hpos : 0<s/24 := by positivity
  have hratio : jointPeakScale s/(s/24)≤(2:ℝ)^100 := by
    apply (div_le_iff₀ hpos).mpr
    unfold jointPeakScale
    nlinarith only [hs]
  have hL := Thermal.laplace_le_ratio_pow_mul hpos hb
  have hbase : 0≤jointPeakScale s/(s/24) :=
    div_nonneg (WilsonGeneratedPeak.jointPeakScale_pos hs₀.le).le hpos.le
  have hLp : (jointPeakScale s/(s/24))^8≤((2:ℝ)^100)^8 := pow_le_pow_left₀ hbase hratio 8
  have hL' : Thermal.laplace (s/24)≤((2:ℝ)^100)^8*Thermal.laplace (jointPeakScale s) :=
    hL.trans (mul_le_mul_of_nonneg_right hLp (Thermal.laplace_pos _).le)
  have hPow := pow_le_pow_left₀ (Thermal.laplace_pos (s/24)).le hL' D.card
  rw [mul_pow,←pow_mul,←pow_mul] at hPow
  rw [show 100*(8*D.card)=800*D.card by omega] at hPow
  let R := coreRatio n D F G (jointKernel_pos n s V)
  have hRatio : f w*R p=g z := by
    change f w*(corePeak n D G p/corePeak n D F p)=g z
    rw [coreFiber_maximum_eq n D F (jointKernel_pos n s V) p w hw,
      coreFiber_maximum_eq n D G (jointSource_pos n j s β t V T) p z (fun u=>hz (Set.mem_univ u))]
    exact mul_div_cancel₀ _ (twoKernel_pos n s p.1 V _).ne'
  have hR : 0≤R p :=
    div_nonneg (corePeak_pos n D G (jointSource_pos n j s β t V T) p.1 p.2).le
      (corePeak_pos n D F (jointKernel_pos n s V) p.1 p.2).le
  change (∫u : D→SU2,g u)≤(2:ℝ)^(800*D.card)*((∫u : D→SU2,f u)*R p)
  calc
    _≤g z*Thermal.laplace (s/24)^D.card := hg
    _≤g z*((2:ℝ)^(800*D.card)*Thermal.laplace (jointPeakScale s)^D.card) :=
      mul_le_mul_of_nonneg_left hPow (hgf z).le
    _=(2:ℝ)^(800*D.card)*((f w*Thermal.laplace (jointPeakScale s)^D.card)*R p) := by
      rw [←hRatio]
      ring
    _≤_ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf hR) (by positivity)

/-- The logarithmic price after subtracting the exact sourced and
unsourced minima relative to the same product Haar base. -/
theorem conditional_source_entropy_le (n j : ℕ) {s β t : ℝ} (hs : 1≤s)
    (hβ : 0≤β) (hwidth : 4*β≤s) (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (p : Exterior n) (hgood : annularCore n s V D p) :
    let F := jointKernel n s V
    let G := jointSource n j s β t V T
    Real.log (∫u : D→SU2,coreFiber n D G p u)-Real.log (∫u : D→SU2,coreFiber n D F p u)-
      (Real.log (corePeak n D G p)-Real.log (corePeak n D F p))≤
      (800*Real.log 2)*(D.card:ℝ) := by
  let F := jointKernel n s V
  let G := jointSource n j s β t V T
  let f := coreFiber n D F p
  let g := coreFiber n D G p
  have hF := WilsonBlockElimination.partition_pos (volume : Measure (D→SU2)) f
    (fun _=>twoKernel_pos n s p.1 V _)
  have hG := WilsonBlockElimination.partition_pos (volume : Measure (D→SU2)) g
    (fun _=>sourcedKernel_pos n j s β t p.1 V T _)
  have hpF := corePeak_pos n D F (jointKernel_pos n s V) p.1 p.2
  have hpG := corePeak_pos n D G (jointSource_pos n j s β t V T) p.1 p.2
  have h := conditional_source_partition_le n j hs hβ hwidth ht htmax V T D p hgood
  change (∫u : D→SU2,g u)≤(2:ℝ)^(800*D.card)*
    ((∫u : D→SU2,f u)*(corePeak n D G p/corePeak n D F p)) at h
  have hlog := Real.log_le_log hG h
  have hpos : 0<(2:ℝ)^(800*D.card) := by positivity
  have hrat := div_pos hpG hpF
  rw [Real.log_mul hpos.ne' (mul_pos hF hrat).ne',Real.log_mul hF.ne' hrat.ne',
    Real.log_div hpG.ne' hpF.ne',Real.log_pow] at hlog
  push_cast at hlog
  change Real.log (∫u : D→SU2,g u)-Real.log (∫u : D→SU2,f u)-
    (Real.log (corePeak n D G p)-Real.log (corePeak n D F p))≤_
  linarith only [hlog]

open WilsonFieldPartition (badMask cellGood_bounds continuous_cellGood)
open WilsonKernelBadPatterns (selectedAction badMask_relativeMass)

private lemma marked_core_cap_integral (n j : ℕ) {s β t θ : ℝ} (hs₀ : 0<s)
    (hβ : 0≤β) (hwidth : 4*β≤s) (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate)
    (hθ : 0<θ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (D : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n)))
    (p : Exterior n) (hX : ∀i∈D,(3/4:ℝ)≤‖mean p.1 (rootLink n i)‖) (z : D→SU2)
    (hz : ∀u,coreFiber n D (jointSource n j s β t V T) p u≤coreFiber n D (jointSource n j s β t V T) p z) :
    let U (u : D→SU2) := rootedSection n V (Function.updateFinset p.2 D u)
    let g := coreFiber n D (jointSource n j s β t V T) p
    let r := θ^2/384*(B.card:ℝ)-selectedAction B (U z)/24
    (∫u : D→SU2,badMask θ B (U u)*g u)≤
      Real.exp (-(s/48)*r)*g z*Thermal.laplace (s/48)^D.card := by
  let G := jointSource n j s β t V T
  let g := coreFiber n D G p
  let U := fun u : D→SU2=>rootedSection n V (Function.updateFinset p.2 D u)
  let r := θ^2/384*(B.card:ℝ)-selectedAction B (U z)/24
  let M : C(D→SU2,ℝ) := ⟨fun u=>badMask θ B (U u),by
    unfold badMask
    apply continuous_finsetProd
    intro x _
    exact continuous_const.sub ((continuous_cellGood θ x).comp
      ((continuous_rootedSection n V).comp (WilsonPinnedIntegral.continuous_updateFinset p.2 D)))⟩
  have hpos (u : D→SU2) : 0<g u := sourcedKernel_pos n j s β t p.1 V T _
  have hcap := sourced_core_cap n j hs₀ hβ hwidth ht htmax V T D p hX z hz
  let L := Real.exp (-(s/48)*r)
  have hLm : 0<L := Real.exp_pos _
  have hmarked (u : D→SU2) : (M*g) u≤(L*g z)*Real.exp (-(s/48)*distanceCost u z) := by
    by_cases hu : M u=0
    · simp only [ContinuousMap.mul_apply,hu,zero_mul]
      exact mul_nonneg (mul_nonneg hLm.le (hpos z).le) (Real.exp_pos _).le
    · have hu' : badMask θ B (U u)≠0 := hu
      have hm := badMask_relativeMass hθ B V (Function.updateFinset p.2 D z)
        (Function.updateFinset p.2 D u) hu'
      change r≤distanceCost (Function.updateFinset p.2 D u) (Function.updateFinset p.2 D z) at hm
      rw [distanceCost_update] at hm
      have hM : M u≤1 := by
        change badMask θ B (U u)≤1
        exact prod_le_one₀ (fun x _=>sub_nonneg.mpr (cellGood_bounds θ x (U u)).2)
          (fun x _=>sub_le_self _ (cellGood_bounds θ x (U u)).1)
      have hE : Real.exp (-(s/24)*distanceCost u z)≤L*Real.exp (-(s/48)*distanceCost u z) := by
        unfold L
        rw [←Real.exp_add]
        exact Real.exp_le_exp.mpr (by
          nlinarith only [mul_le_mul_of_nonneg_left hm hs₀.le])
      calc
        _≤g u := by simpa only [ContinuousMap.mul_apply,one_mul] using
          mul_le_mul_of_nonneg_right hM (hpos u).le
        _≤g z*Real.exp (-(s/24)*distanceCost u z) := hcap u
        _≤g z*(L*Real.exp (-(s/48)*distanceCost u z)) :=
          mul_le_mul_of_nonneg_left hE (hpos z).le
        _=_ := by ring
  have hg := WilsonGeneratedPeak.haar_cap_upper (M*g) (s/48) (L*g z) z hmarked
  rw [Fintype.card_coe] at hg
  exact hg

/-- The same full-Haar comparison pays the actual physical mask above
the sourced center, with its literal local center action kept explicit. -/
theorem conditional_bad_partition_le (n j : ℕ) {s β t θ : ℝ} (hs : 1≤s)
    (hβ : 0≤β) (hwidth : 4*β≤s) (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate)
    (hθ : 0<θ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (D : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n)))
    (p : Exterior n) (hgood : annularCore n s V D p)
    (z : D→SU2)
    (hz : ∀u,coreFiber n D (jointSource n j s β t V T) p u≤coreFiber n D (jointSource n j s β t V T) p z) :
    let F := jointKernel n s V
    let G := jointSource n j s β t V T
    let R := coreRatio n D F G (jointKernel_pos n s V)
    let U := fun u : D→SU2=>rootedSection n V (Function.updateFinset p.2 D u)
    let r := θ^2/384*(B.card:ℝ)-selectedAction B (U z)/24
    (∫u : D→SU2,badMask θ B (U u)*coreFiber n D G p u)≤
      (2:ℝ)^(808*D.card)*Real.exp (-(s/48)*r)*
        ((∫u : D→SU2,coreFiber n D F p u)*R p) := by
  obtain ⟨hX,w,hw,hW⟩ := hgood
  let F := jointKernel n s V
  let G := jointSource n j s β t V T
  let R := coreRatio n D F G (jointKernel_pos n s V)
  let f := coreFiber n D F p
  let g := coreFiber n D G p
  let U := fun u : D→SU2=>rootedSection n V (Function.updateFinset p.2 D u)
  let r := θ^2/384*(B.card:ℝ)-selectedAction B (U z)/24
  have hs₀ : 0<s := zero_lt_one.trans_le hs
  let L := Real.exp (-(s/48)*r)
  have hLm : 0<L := Real.exp_pos _
  have hg := marked_core_cap_integral n j hs₀ hβ hwidth ht htmax hθ V T D B p hX z hz
  have hpos (u : D→SU2) : 0<g u := jointSource_pos n j s β t V T _
  change (∫u : D→SU2,badMask θ B (U u)*g u)≤(L*g z)*Thermal.laplace (s/48)^D.card at hg
  have hf : f w*Thermal.laplace (jointPeakScale s)^D.card≤∫u : D→SU2,f u :=
    unsourced_core_lower n hs₀.le V D p w hw hW
  have hb : s/48≤jointPeakScale s := by unfold jointPeakScale; nlinarith only [hs]
  have hsp : 0<s/48 := by positivity
  have hratio : jointPeakScale s/(s/48)≤(2:ℝ)^101 := by
    apply (div_le_iff₀ hsp).mpr
    unfold jointPeakScale
    nlinarith only [hs]
  have hbase : 0≤jointPeakScale s/(s/48) :=
    div_nonneg (WilsonGeneratedPeak.jointPeakScale_pos hs₀.le).le hsp.le
  have hLp := pow_le_pow_left₀ hbase hratio 8
  have hL' : Thermal.laplace (s/48)≤((2:ℝ)^101)^8*Thermal.laplace (jointPeakScale s) :=
    (Thermal.laplace_le_ratio_pow_mul hsp hb).trans
      (mul_le_mul_of_nonneg_right hLp (Thermal.laplace_pos _).le)
  have hPow := pow_le_pow_left₀ (Thermal.laplace_pos (s/48)).le hL' D.card
  rw [mul_pow,←pow_mul,←pow_mul,show 101*(8*D.card)=808*D.card by omega] at hPow
  have hRatio : f w*R p=g z := by
    change f w*(corePeak n D G p/corePeak n D F p)=g z
    rw [coreFiber_maximum_eq n D F (jointKernel_pos n s V) p w hw,
      coreFiber_maximum_eq n D G (jointSource_pos n j s β t V T) p z hz]
    exact mul_div_cancel₀ _ (twoKernel_pos n s p.1 V _).ne'
  have hR : 0≤R p :=
    div_nonneg (corePeak_pos n D G (jointSource_pos n j s β t V T) p.1 p.2).le
      (corePeak_pos n D F (jointKernel_pos n s V) p.1 p.2).le
  change (∫u : D→SU2,badMask θ B (U u)*g u)≤(2:ℝ)^(808*D.card)*L*((∫u : D→SU2,f u)*R p)
  calc
    _≤(L*g z)*Thermal.laplace (s/48)^D.card := hg
    _≤(L*g z)*((2:ℝ)^(808*D.card)*Thermal.laplace (jointPeakScale s)^D.card) :=
      mul_le_mul_of_nonneg_left hPow (mul_nonneg hLm.le (hpos z).le)
    _=(2:ℝ)^(808*D.card)*L*((f w*Thermal.laplace (jointPeakScale s)^D.card)*R p) := by
      rw [←hRatio]
      ring
    _≤_ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf hR) (by positivity)

private lemma density_le_reference (n : ℕ) {s : ℝ} (hs : 0≤s)
    (U : Field (doubleIndex n)) (V W : Field n) :
    density n s (V,U)≤density n s (W,WilsonBlockGauge.referenceLift W) := by
  change (∏l : Link 4 n,rho s (mean U l) (V l))≤
    ∏l : Link 4 n,rho s (mean (WilsonBlockGauge.referenceLift W) l) (W l)
  apply prod_le_prod₀ (fun l _=>(rho_pos s (mean U l) (V l)).le)
  intro l _
  rw [mean_referenceLift]
  have h := SU2WilsonAveragedClassical.relativeKernelCost_ge hs (norm_mean_le U l) (V l)
  have hn := mul_nonneg hs (sub_nonneg.mpr ((le_abs_self _).trans (abs_pairing_le (V l) (mean U l))))
  have hW := WilsonWindingRegionalPayment.relativeKernelCost_aligned s (W l)
  unfold SU2WilsonAveragedClassical.relativeKernelCost at h hW
  exact (Real.log_le_log_iff (rho_pos s _ _) (rho_pos s _ _)).mp
    (by linarith only [h,hn,hW])

/-- The exact reference lifts lie in the annular core sector for every
retained field and every core. -/
theorem annularCore_referenceLift (n : ℕ) {s : ℝ} (hs : 0≤s)
    (V : Field n) (D : Finset (RootIndex n)) :
    annularCore n s V D (WilsonBlockGauge.referenceLift (WilsonBlockGauge.referenceLift V),1) := by
  let X := WilsonBlockGauge.referenceLift (WilsonBlockGauge.referenceLift V)
  have hidentity : Function.updateFinset (1:RootConfig n) D (1:D→SU2)=1 := by
    funext i
    by_cases hi : i∈D <;> simp [Function.updateFinset,hi]
  refine ⟨?_,1,?_,?_⟩
  · intro i _
    change (3/4:ℝ)≤‖mean X (rootLink n i)‖
    unfold X
    rw [mean_referenceLift,norm_quaternion]
    norm_num
  · intro u
    let U := rootedSection n V (Function.updateFinset (1:RootConfig n) D u)
    change density (doubleIndex n) s (U,X)*density n s (V,U)≤
      twoKernel n s X V (Function.updateFinset (1:RootConfig n) D (1:D→SU2))
    rw [hidentity]
    change density (doubleIndex n) s (U,X)*density n s (V,U)≤
      density (doubleIndex n) s (rootedSection n V 1,X)*density n s (V,rootedSection n V 1)
    rw [rootedSection_one]
    exact mul_le_mul (density_le_reference _ hs X U (WilsonBlockGauge.referenceLift V))
      (density_le_reference n hs U V V) (density_pos n s _).le (density_pos _ s _).le
  · intro l _
    change (3/4:ℝ)≤‖mean (rootedSection n V (Function.updateFinset (1:RootConfig n) D (1:D→SU2))) l‖
    rw [hidentity,rootedSection_one,mean_referenceLift,norm_quaternion]
    norm_num

private lemma fixed_older_field_le_of_core_bound (n : ℕ) (D : Finset (RootIndex n))
    (F G Q : C(Exterior n,ℝ)) (c : ℝ) (X : OldField n)
    (B : C(RootConfig n,ℝ)) (hB : ∀ξ,0≤B ξ)
    (hlocal : WilsonLocalResponse.DependsOn Dᶜ B)
    (hlocalR : WilsonLocalResponse.DependsOn Dᶜ (Q.curry X))
    (hcore : ∀ξ,0<B ξ→(∫u : D→SU2,coreFiber n D G (X,ξ) u)≤
      c*((∫u : D→SU2,coreFiber n D F (X,ξ) u)*Q (X,ξ))) :
    (∫u,B u*G (X,u))≤c*(∫u,B u*F (X,u)*Q (X,u)) := by
  let ν : Measure SU2 := volume
  let R := Q.curry X
  let f := F.curry X
  let g := G.curry X
  let fD := WilsonPinnedIntegral.average ν Dᶜ f
  let gD := WilsonPinnedIntegral.average ν Dᶜ g
  have hBR : WilsonLocalResponse.DependsOn Dᶜ (B*R) := by
    intro u v h
    exact congrArg₂ (·*·) (hlocal u v h) (hlocalR u v h)
  have hcF := WilsonPinnedIntegral.integral_average ν Dᶜ (f*(B*R))
  rw [WilsonPinnedIntegral.average_mul_of_local ν Dᶜ f (B*R) hBR] at hcF
  have hcG := WilsonPinnedIntegral.integral_average ν Dᶜ (g*B)
  rw [WilsonPinnedIntegral.average_mul_of_local ν Dᶜ g B hlocal] at hcG
  have hF (u : RootConfig n) : fD u=∫b : D→SU2,coreFiber n D F (X,u) b :=
    WilsonPinnedIntegral.integral_pin_compl ν D u f
  have hG (u : RootConfig n) : gD u=∫b : D→SU2,coreFiber n D G (X,u) b :=
    WilsonPinnedIntegral.integral_pin_compl ν D u g
  have hpoint (ξ : RootConfig n) : gD ξ*B ξ≤c*(fD ξ*(B ξ*R ξ)) := by
    by_cases hzero : B ξ=0
    · simp [hzero]
    · have h := hcore ξ (lt_of_le_of_ne (hB ξ) (Ne.symm hzero))
      have hfr : gD ξ≤c*(fD ξ*R ξ) := by rw [hG,hF]; exact h
      calc
        _≤(c*(fD ξ*R ξ))*B ξ := mul_le_mul_of_nonneg_right hfr (hB ξ)
        _=_ := by ring
  have h := integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (gD.continuous.mul B.continuous))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume
      (continuous_const.mul (fD.continuous.mul (B.continuous.mul R.continuous)))) hpoint
  change (∫u,gD u*B u)≤∫u,c*(fD u*(B u*R u)) at h
  rw [integral_const_mul] at h
  change (∫u,(gD*B) u)≤c*(∫u,(fD*(B*R)) u) at h
  rw [volume_pi] at h
  change (∫u,(gD*B) u ∂Measure.pi (fun _=>ν))≤c*(∫u,(fD*(B*R)) u ∂Measure.pi (fun _=>ν)) at h
  rw [hcG,hcF] at h
  rw [volume_pi]
  change _≤c*_
  convert h using 1
  · apply integral_congr_ae
    exact ae_of_all _ (fun u=>by change B u*g u=g u*B u; ring)
  · congr 1
    apply integral_congr_ae
    exact ae_of_all _ (fun u=>by change B u*f u*R u=f u*(B u*R u); ring)

private theorem joint_source_le_of_core_bound (n : ℕ) (D : Finset (RootIndex n))
    (F G R : C(Exterior n,ℝ)) (c : ℝ)
    (A : C(OldField n,ℝ)) (hA : ∀X,0≤A X)
    (B : C(Exterior n,ℝ)) (hB : ∀p,0≤B p)
    (hlocal : ∀X,WilsonLocalResponse.DependsOn Dᶜ (B.curry X))
    (hlocalR : ∀X,WilsonLocalResponse.DependsOn Dᶜ (R.curry X))
    (hcore : ∀p,0<B p→(∫u : D→SU2,coreFiber n D G p u)≤
      c*((∫u : D→SU2,coreFiber n D F p u)*R p)) :
    (∫X,A X*(∫u,B (X,u)*G (X,u)))≤c*(∫X,A X*(∫u,B (X,u)*F (X,u)*R (X,u))) := by
  let f := A*WilsonBlockElimination.marginal (volume : Measure (RootConfig n)) (B*F*R)
  let g := A*WilsonBlockElimination.marginal (volume : Measure (RootConfig n)) (B*G)
  have hpoint (X : OldField n) : g X≤c*f X := by
    have h := fixed_older_field_le_of_core_bound n D F G R c X (B.curry X)
      (fun u=>hB (X,u)) (hlocal X) (hlocalR X) (fun u=>hcore (X,u))
    calc
      _≤A X*(c*(∫u,B (X,u)*F (X,u)*R (X,u))) := mul_le_mul_of_nonneg_left h (hA X)
      _=c*f X := by
        change A X*(c*(∫u,B (X,u)*F (X,u)*R (X,u)))=c*(A X*(∫u,B (X,u)*F (X,u)*R (X,u)))
        ring
  have h := integral_mono (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume g.continuous)
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (continuous_const.mul f.continuous)) hpoint
  change (∫X,g X)≤∫X,c*f X at h
  rw [integral_const_mul] at h
  exact h

/-- Integrate the annular core charge against the actual joint law of
the older field and current exterior. The peak ratio stays under the
unsourced law with the identical cutoff. -/
theorem joint_source_le (n j : ℕ) {s β t : ℝ} (hs : 1≤s)
    (hβ : 0≤β) (hwidth : 4*β≤s) (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (A : C(OldField n,ℝ)) (hA : ∀X,0≤A X)
    (B : C(Exterior n,ℝ)) (hB : ∀p,0≤B p)
    (hlocal : ∀X,WilsonLocalResponse.DependsOn Dᶜ (B.curry X))
    (hgood : ∀p,0<B p→annularCore n s V D p) :
    let F := jointKernel n s V
    let G := jointSource n j s β t V T
    let R := coreRatio n D F G (jointKernel_pos n s V)
    (∫X,A X*(∫u,B (X,u)*G (X,u)))≤(2:ℝ)^(800*D.card)*
      (∫X,A X*(∫u,B (X,u)*F (X,u)*R (X,u))) :=
  joint_source_le_of_core_bound n D (jointKernel n s V) (jointSource n j s β t V T)
    (coreRatio n D _ _ (jointKernel_pos n s V)) _ A hA B hB hlocal
    (WilsonKernelSourceComparison.coreRatio_local n D _ _ (jointKernel_pos n s V))
    (fun p hp=>conditional_source_partition_le n j hs hβ hwidth ht htmax V T D p (hgood p hp))

theorem joint_peak_le_double_source (n j : ℕ) {s β t : ℝ} (hs : 1≤s)
    (hβ : 0≤β) (hwidth : 4*β≤s) (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (A : C(OldField n,ℝ)) (hA : ∀X,0≤A X)
    (B : C(Exterior n,ℝ)) (hB : ∀p,0≤B p)
    (hlocal : ∀X,WilsonLocalResponse.DependsOn Dᶜ (B.curry X))
    (hgood : ∀p,0<B p→annularCore n s V D p) :
    let F := jointKernel n s V
    let G := jointSource n j s β t V T
    let G₂ := jointSource n j s β (2*t) V T
    let R := coreRatio n D F G (jointKernel_pos n s V)
    (∫X,A X*(∫u,B (X,u)*F (X,u)*R (X,u)))≤(2:ℝ)^(808*D.card)*
      (∫X,A X*(∫u,B (X,u)*G₂ (X,u))) := by
  let F := jointKernel n s V
  let G := jointSource n j s β t V T
  let G₂ := jointSource n j s β (2*t) V T
  let R := coreRatio n D F G (jointKernel_pos n s V)
  have hR := WilsonKernelSourceComparison.coreRatio_local n D F G (jointKernel_pos n s V)
  have hcompare (p : Exterior n) (hp : 0<B p) :
      (∫u : D→SU2,coreFiber n D (F*R) p u)≤(2:ℝ)^(808*D.card)*
        ((∫u : D→SU2,coreFiber n D G₂ p u)*(1:C(Exterior n,ℝ)) p) := by
    have hcore := core_peak_le_double_source n j hs hβ hwidth ht htmax V T D p (hgood p hp)
    have he (u : D→SU2) : coreFiber n D (F*R) p u=coreFiber n D F p u*R p := by
      let U := Function.updateFinset p.2 D u
      change F (p.1,U)*R (p.1,U)=F (p.1,U)*R p
      have hlocal' : ∀i∈Dᶜ,U i=p.2 i := by
        intro i hi
        have hi' : i∉D := by
          change i∈Finset.univ \ D at hi
          exact (Finset.mem_sdiff.mp hi).2
        simp only [U,Function.updateFinset,dite_eq_right hi']
      have h := hR p.1 U p.2 hlocal'
      change R (p.1,U)=R (p.1,p.2) at h
      rw [h]
    simp_rw [he,integral_mul_const]
    simpa only [ContinuousMap.one_apply,mul_one] using hcore
  simpa only [ContinuousMap.mul_apply,ContinuousMap.one_apply,mul_one,mul_assoc] using
    joint_source_le_of_core_bound n D G₂ (F*R) 1 ((2:ℝ)^(808*D.card)) A hA B hB hlocal
      (fun X u v _=>rfl) hcompare

/-- At the prescribed fixed width, the old factor is the actual Wilson
prefix. No selector of a maximizing old field is integrated. -/
theorem wilson_joint_source_le (n h j : ℕ) {β₀ β t : ℝ}
    (hβ₀ : 1≤4*β₀) (hβ : 0≤β) (hβmax : β≤β₀)
    (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (B : C(Exterior n,ℝ)) (hB : ∀p,0≤B p)
    (hlocal : ∀X,WilsonLocalResponse.DependsOn Dᶜ (B.curry X))
    (hgood : ∀p,0<B p→annularCore n (4*β₀) V D p) :
    let s := 4*β₀
    let A := wilsonPrefix n h β₀
    let F := jointKernel n s V
    let G := jointSource n j s β t V T
    let R := coreRatio n D F G (jointKernel_pos n s V)
    (∫X,A X*(∫u,B (X,u)*G (X,u)))≤(2:ℝ)^(800*D.card)*
      (∫X,A X*(∫u,B (X,u)*F (X,u)*R (X,u))) :=
  joint_source_le n j hβ₀ hβ (by linarith only [hβmax]) ht htmax V T D _
    (fun X=>(wilsonPrefix_pos n h β₀ X).le) B hB hlocal hgood

/-- Integrate the physical bad mask over the same current roots and
the complete older Wilson prefix. Only the exterior cutoff is common
to the two integrals, so the peak ratio uses the unmasked source. -/
theorem wilson_joint_bad_source_le (n h j : ℕ) {β₀ β t θ : ℝ}
    (hβ₀ : 1≤4*β₀) (hβ : 0≤β) (hβmax : β≤β₀)
    (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate) (hθ : 0<θ)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (B : Finset (Site 4 (doubleIndex n)))
    (cutoff : C(Exterior n,ℝ)) (hcutoff : ∀p,0≤cutoff p)
    (hlocal : ∀X,WilsonLocalResponse.DependsOn Dᶜ (cutoff.curry X))
    (hannular : ∀p,0<cutoff p→annularCore n (4*β₀) V D p)
    (hcenter : ∀p,0<cutoff p→
      ∃z : D→SU2,
        (∀u,coreFiber n D (jointSource n j (4*β₀) β t V T) p u≤
          coreFiber n D (jointSource n j (4*β₀) β t V T) p z) ∧
        selectedAction B (rootedSection n V (Function.updateFinset p.2 D z))≤θ^2/32*(B.card:ℝ)) :
    let s := 4*β₀
    let A := wilsonPrefix n h β₀
    let F := jointKernel n s V
    let G := jointSource n j s β t V T
    let R := coreRatio n D F G (jointKernel_pos n s V)
    (∫X,A X*(∫u,cutoff (X,u)*(badMask θ B (rootedSection n V u)*G (X,u))))≤
      (2:ℝ)^(808*D.card)*Real.exp (-(s*θ^2/36864)*(B.card:ℝ))*
        (∫X,A X*(∫u,cutoff (X,u)*F (X,u)*R (X,u))) := by
  let s := 4*β₀
  let A := wilsonPrefix n h β₀
  let F := jointKernel n s V
  let G := jointSource n j s β t V T
  let R := coreRatio n D F G (jointKernel_pos n s V)
  let C := (2:ℝ)^(808*D.card)*Real.exp (-(s*θ^2/36864)*(B.card:ℝ))
  let M : C(Exterior n,ℝ) := ⟨fun p=>badMask θ B (rootedSection n V p.2),by
    unfold badMask
    apply continuous_finsetProd
    intro x _
    exact continuous_const.sub ((continuous_cellGood θ x).comp
      ((continuous_rootedSection n V).comp continuous_snd))⟩
  have hwidth : 4*β≤s := by unfold s; linarith only [hβmax]
  have hs : 0≤s := by unfold s; linarith only [hβ₀]
  apply joint_source_le_of_core_bound n D F (M*G) R C A (fun X=>(wilsonPrefix_pos n h β₀ X).le)
    cutoff hcutoff hlocal (WilsonKernelSourceComparison.coreRatio_local n D F G (jointKernel_pos n s V))
  intro p hp
  obtain ⟨z,hz,ha⟩ := hcenter p hp
  let r := θ^2/384*(B.card:ℝ)-
    selectedAction B (rootedSection n V (Function.updateFinset p.2 D z))/24
  have hdelta : θ^2/768*(B.card:ℝ)≤r := by
    unfold r
    linarith only [ha]
  have hE : Real.exp (-(s/48)*r)≤Real.exp (-(s*θ^2/36864)*(B.card:ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hdelta hs
    nlinarith only [hh]
  have hr := conditional_bad_partition_le n j hβ₀ hβ hwidth ht htmax hθ V T D B p
    (hannular p hp) z hz
  let J := (∫u : D→SU2,coreFiber n D F p u)*R p
  have hJ : 0≤J := mul_nonneg (integral_nonneg
        (fun u : D→SU2=>(twoKernel_pos n s p.1 V (Function.updateFinset p.2 D u)).le))
    (WilsonKernelSourceComparison.coreRatio_nonneg n D F G (jointKernel_pos n s V) p.1 p.2)
  change (∫u : D→SU2,coreFiber n D (M*G) p u)≤(2:ℝ)^(808*D.card)*Real.exp (-(s/48)*r)*J at hr
  exact hr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by positivity)) hJ)

/-- The marked thermal bad-cell price under the same actual Wilson
history, against twice the source in precisely the same joint law. -/
theorem wilson_joint_bad_source_le_double_source (n h j : ℕ) {β₀ β t θ : ℝ}
    (hβ₀ : 1≤4*β₀) (hβ : 0≤β) (hβmax : β≤β₀)
    (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate) (hθ : 0<θ)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (B : Finset (Site 4 (doubleIndex n)))
    (cutoff : C(Exterior n,ℝ)) (hcutoff : ∀p,0≤cutoff p)
    (hlocal : ∀X,WilsonLocalResponse.DependsOn Dᶜ (cutoff.curry X))
    (hannular : ∀p,0<cutoff p→annularCore n (4*β₀) V D p)
    (hcenter : ∀p,0<cutoff p→
      ∃z : D→SU2,
        (∀u,coreFiber n D (jointSource n j (4*β₀) β t V T) p u≤
          coreFiber n D (jointSource n j (4*β₀) β t V T) p z) ∧
        selectedAction B (rootedSection n V (Function.updateFinset p.2 D z))≤θ^2/32*(B.card:ℝ)) :
    let s := 4*β₀
    let A := wilsonPrefix n h β₀
    let G := jointSource n j s β t V T
    let G₂ := jointSource n j s β (2*t) V T
    (∫X,A X*(∫u,cutoff (X,u)*(badMask θ B (rootedSection n V u)*G (X,u))))≤
      (2:ℝ)^(1616*D.card)*Real.exp (-(s*θ^2/36864)*(B.card:ℝ))*
        (∫X,A X*(∫u,cutoff (X,u)*G₂ (X,u))) := by
  let s := 4*β₀
  let A := wilsonPrefix n h β₀
  let F := jointKernel n s V
  let G := jointSource n j s β t V T
  let G₂ := jointSource n j s β (2*t) V T
  let R := coreRatio n D F G (jointKernel_pos n s V)
  let E := Real.exp (-(s*θ^2/36864)*(B.card:ℝ))
  let C := (2:ℝ)^(808*D.card)
  let P := ∫X,A X*(∫u,cutoff (X,u)*F (X,u)*R (X,u))
  let Q := ∫X,A X*(∫u,cutoff (X,u)*G₂ (X,u))
  have h₁ := wilson_joint_bad_source_le n h j hβ₀ hβ hβmax ht htmax hθ V T D B
    cutoff hcutoff hlocal hannular hcenter
  have h₂ : P≤C*Q := joint_peak_le_double_source n j hβ₀ hβ (by linarith only [hβmax])
    ht htmax V T D A (fun X=>(wilsonPrefix_pos n h β₀ X).le) cutoff hcutoff hlocal hannular
  change (∫X,A X*(∫u,cutoff (X,u)*(badMask θ B (rootedSection n V u)*G (X,u))))≤C*E*P at h₁
  calc
    _≤C*E*P := h₁
    _≤C*E*(C*Q) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _=(2:ℝ)^(1616*D.card)*E*Q := by
      have hpow : C*C=(2:ℝ)^(1616*D.card) := by
        unfold C
        rw [←pow_add,show 808*D.card+808*D.card=1616*D.card by omega]
      rw [←hpow]
      ring


/-! ## Local precision at an outgoing radius defect -/

open WilsonKernelSourceComparison (twoKernel_modulus)
open SU2WilsonAveragedRegional (meanSupport touching card_meanSupport_le)

private lemma mixed_core_mass {ι : Type} [Fintype ι] [DecidableEq ι] (D R : Finset ι)
    (u w : D→SU2) :
    (∑i : D,if i.1∈R then 0 else potential (u i*(w i)⁻¹))=
      distanceCost (fun i : {i // i∈D\R}=>u ⟨i.1,(mem_sdiff.mp i.2).1⟩)
        (fun i : {i // i∈D\R}=>w ⟨i.1,(mem_sdiff.mp i.2).1⟩) := by
  classical
  have h : (∑i : D,if i.1∈R then 0 else potential (u i*(w i)⁻¹))=
      ∑i ∈ (univ : Finset D).filter (fun i=>i.1∉R),potential (u i*(w i)⁻¹) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i.1∈R <;> simp [hi]
  rw [h]
  unfold distanceCost
  exact sum_bij (fun i hi=>⟨i.1,mem_sdiff.mpr ⟨i.2,(mem_filter.mp hi).2⟩⟩)
    (fun _ _=>mem_univ _) (fun i j _ _ h=>Subtype.ext (congrArg (fun k : {k // k∈D\R}=>k.1) h))
    (fun i _=>⟨⟨i.1,(mem_sdiff.mp i.2).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp i.2).2⟩,rfl⟩)
    (fun _ _=>rfl)

private lemma mixed_update_chords {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D R : Finset ι) (ξ : ι→SU2) (u w : D→SU2) :
    let W := Function.updateFinset ξ D w
    let M := Function.updateFinset W (D\R) (fun i : {i // i∈D\R}=>u ⟨i.1,(mem_sdiff.mp i.2).1⟩)
    (∑i,chordDistance (Function.updateFinset ξ D u i) (M i))=
      ∑i : D,if i.1∈R then chordDistance (u i) (w i) else 0 := by
  classical
  intro W M
  rw [←Finset.sum_subset (Finset.subset_univ D) (by
    intro i _ hi
    have hg : i∉D\R := fun h=>(hi (mem_sdiff.mp h).1)
    simp only [M,W,Function.updateFinset,dite_eq_right hi,dite_eq_right hg,chordDistance,sub_self,norm_zero]),←sum_coe_sort]
  apply sum_congr rfl
  intro i _
  by_cases hr : i.1∈R
  · have hg : i.1∉D\R := fun h=>(mem_sdiff.mp h).2 hr
    simp only [M,W,Function.updateFinset,dite_eq_right hg,dite_eq_left i.2,ite_eq_left hr]
  · have hg : i.1∈D\R := mem_sdiff.mpr ⟨i.2,hr⟩
    simp only [M,Function.updateFinset,dite_eq_left hg,dite_eq_left i.2,ite_eq_right hr,chordDistance,sub_self,norm_zero]

private lemma core_mask_sum (n : ℕ) (D R : Finset (RootIndex n)) (hR : R⊆D) (a : ℝ) :
    (∑i : D,if i.1∈R then a else 0)=a*(R.card:ℝ) := by
  let f (i : RootIndex n) : ℝ := if i∈R then a else 0
  change (∑i : D,f i.1)=_
  rw [sum_coe_sort]
  change (∑i∈D,if i∈R then a else 0)=_
  have h : D.filter (fun i=>i∈R)=R := by
    ext i
    simp only [mem_filter]
    exact ⟨And.right,fun hi=>⟨hR hi,hi⟩⟩
  calc
    _=(∑_i∈D.filter (fun i=>i∈R),a) := by
      rw [Finset.sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : i∈R <;> simp [hi]
    _=_ := by rw [h]; simp only [sum_const,nsmul_eq_mul,mul_comm]

private lemma mixed_core_log_shift_le (n : ℕ) (D R : Finset (RootIndex n)) (hR : R⊆D)
    (ξ : RootConfig n) (u w : D→SU2) (f : RootConfig n→ℝ) (c : ℝ)
    (hmod : ∀U W,|f U-f W|≤c*(∑i,chordDistance (U i) (W i)))
    : f (Function.updateFinset (Function.updateFinset ξ D w) (D\R)
        (fun i=>u ⟨i.1,(mem_sdiff.mp i.2).1⟩))-
        (R.card:ℝ)-(∑i : D,if i.1∈R then (c^2/2)*potential (u i*(w i)⁻¹) else 0)≤
          f (Function.updateFinset ξ D u) := by
  let U := Function.updateFinset ξ D u
  let W := Function.updateFinset ξ D w
  let M := Function.updateFinset W (D\R) (fun i=>u ⟨i.1,(mem_sdiff.mp i.2).1⟩)
  have h := (abs_le.mp (hmod U M)).1
  rw [show (∑i,chordDistance (U i) (M i))=
      ∑i : D,if i.1∈R then chordDistance (u i) (w i) else 0 from
      mixed_update_chords D R ξ u w] at h
  have hp : c*(∑i : D,if i.1∈R then chordDistance (u i) (w i) else 0)≤
      (R.card:ℝ)+∑i : D,if i.1∈R then (c^2/2)*potential (u i*(w i)⁻¹) else 0 := by
    rw [mul_sum]
    have hr : (∑i : D,if i.1∈R then (1:ℝ) else 0)=(R.card:ℝ) := by
      simpa only [one_mul] using core_mask_sum n D R hR 1
    rw [←hr,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    split_ifs
    · have hy := sq_nonneg (c*chordDistance (u i) (w i)-2)
      have hc := congrArg (fun x : ℝ=>c^2*x) (chordDistance_sq (u i) (w i))
      nlinarith only [hy,hc]
    · simp
  change f M-(R.card:ℝ)-_≤f U
  linarith only [h,hp]

private lemma mixed_core_log_bound (n : ℕ) (D R : Finset (RootIndex n)) (hR : R⊆D)
    (ξ : RootConfig n) (u w : D→SU2) (f : RootConfig n→ℝ) (a c : ℝ)
    (hmod : ∀U W,|f U-f W|≤c*(∑i,chordDistance (U i) (W i)))
    (hstable : f (Function.updateFinset ξ D w)-
        a*(∑i : D,if i.1∈R then 0 else potential (u i*(w i)⁻¹))≤
      f (Function.updateFinset (Function.updateFinset ξ D w) (D\R)
        (fun i=>u ⟨i.1,(mem_sdiff.mp i.2).1⟩))) :
    f (Function.updateFinset ξ D w)-(R.card:ℝ)-
      (∑i : D,(if i.1∈R then c^2/2 else a)*potential (u i*(w i)⁻¹))≤
      f (Function.updateFinset ξ D u) := by
  let U := Function.updateFinset ξ D u
  let W := Function.updateFinset ξ D w
  let M := Function.updateFinset W (D\R) (fun i=>u ⟨i.1,(mem_sdiff.mp i.2).1⟩)
  have hl := mixed_core_log_shift_le n D R hR ξ u w f c hmod
  have he : (∑i : D,(if i.1∈R then c^2/2 else a)*potential (u i*(w i)⁻¹))=
      (∑i : D,if i.1∈R then (c^2/2)*potential (u i*(w i)⁻¹) else 0)+
        a*(∑i : D,if i.1∈R then 0 else potential (u i*(w i)⁻¹)) := by
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split_ifs <;> simp
  change f W-(R.card:ℝ)-_≤f U
  change f W-_≤f M at hstable
  rw [he]
  linarith only [hl,hstable]

private lemma mixed_core_lower_log (n : ℕ) {s : ℝ} (hs : 0≤s) (V : Field n)
    (D R : Finset (RootIndex n)) (hR : R⊆D) (p : Exterior n) (u w : D→SU2)
    (hw : ∀v,coreFiber n D (jointKernel n s V) p v≤coreFiber n D (jointKernel n s V) p w)
    (hgood : ∀l,Sum.inr l∈touching n 0 (show Finset (RootIndex n) from D\R) →
      (3/4:ℝ)≤‖mean (rootedSection n V (Function.updateFinset p.2 D w)) l‖) :
    let F := coreFiber n D (jointKernel n s V) p
    Real.log (F w)-(R.card:ℝ)-
      (∑i : D,(if i.1∈R then 2*s^2 else jointPeakScale s)*potential (u i*(w i)⁻¹))≤Real.log (F u) := by
  let W := Function.updateFinset p.2 D w
  let G := D\R
  let wG : G→SU2 := fun i=>W i
  let uG : G→SU2 := fun i=>u ⟨i.1,(mem_sdiff.mp i.2).1⟩
  let M := Function.updateFinset W G uG
  let K := twoKernel n s p.1 V
  have hWW : Function.updateFinset W G wG=W := update_eq_of_exterior n G W W (fun _ _=>rfl)
  have hmaxG (v : G→SU2) :
      coreFiber n G (jointKernel n s V) (p.1,W) v≤
        coreFiber n G (jointKernel n s V) (p.1,W) wG := by
    have h := core_maximum_update n D p (jointKernel n s V) w hw
      (Function.updateFinset W G v) (by
        intro i hi
        have hg : i∉G := fun h=>(hi (mem_sdiff.mp h).1)
        simp [W,Function.updateFinset,dite_eq_right hi,dite_eq_right hg])
    change K (Function.updateFinset W G v)≤K (Function.updateFinset W G wG)
    rw [hWW]
    exact h
  have hgoodG : outgoingAnnulus n V G W wG := by
    intro l hl
    rw [hWW]
    exact hgood l (by simpa only [G] using hl)
  have h := unsourced_core_envelope n hs V G (p.1,W) wG hmaxG hgoodG uG
  change K (Function.updateFinset W G wG)*Real.exp (-jointPeakScale s*distanceCost uG wG)≤K M at h
  rw [hWW] at h
  have hK (v : RootConfig n) : 0<K v := twoKernel_pos n s p.1 V v
  have hh := Real.log_le_log (mul_pos (hK W) (Real.exp_pos _)) h
  rw [Real.log_mul (hK W).ne' (Real.exp_pos _).ne',Real.log_exp] at hh
  have hwG : wG=(fun i : G=>w ⟨i.1,(mem_sdiff.mp i.2).1⟩) := by
    funext i
    simp [wG,W,Function.updateFinset,dite_eq_left (mem_sdiff.mp i.2).1]
  rw [hwG,←mixed_core_mass D R u w] at hh
  have hbound := mixed_core_log_bound n D R hR p.2 u w (fun v=>Real.log (K v))
    (jointPeakScale s) (2*s) (twoKernel_modulus n hs p.1 V) (by linarith only [hh])
  change Real.log (K W)-(R.card:ℝ)-_≤Real.log (K (Function.updateFinset p.2 D u))
  simpa only [show (2*s)^2/2=2*s^2 by ring] using hbound

private lemma integral_weighted_core {ι : Type*} [Fintype ι] (a : ι→ℝ) (w : ι→SU2) :
    (∫u : ι→SU2,Real.exp (-(∑i,a i*potential (u i*(w i)⁻¹))))=
      ∏i,Thermal.laplace (a i) := by
  have he := WilsonRegionalMinimum.integral_root_translate w
    (fun u : ι→SU2=>Real.exp (-(∑i,a i*potential (u i*(w i)⁻¹))))
  have hx : (fun u : ι→SU2=>Real.exp (-(∑i,a i*potential (u i*w i*(w i)⁻¹))))=
      (fun u : ι→SU2=>∏i,Real.exp (-(a i*potential (u i)))) := by
    funext u
    simp only [mul_inv_cancel_right,←sum_neg_distrib,Real.exp_sum]
  rw [hx,volume_pi,integral_fintype_prod_eq_prod
    (fun i (u : SU2)=>Real.exp (-(a i*potential u))) (μ:=fun _ : ι=>(volume : Measure SU2))] at he
  change (∏i,∫u : SU2,Real.exp (-(a i*potential u)))=_ at he
  rw [volume_pi]
  simpa only [Thermal.laplace,Thermal.potential_eq,neg_mul] using he.symm

open SU2WilsonAveragedFiniteEnergy
  (meanCurvatureNeighborhood card_meanCurvatureUnion_le meanDefect_set_curvature_le)
open WilsonRegionalMinimum (mean_rooted_modulus)

/-- The exact outgoing rows touched by the varied rooted coordinates. -/
def outgoingRows (n : ℕ) (D : Finset (RootIndex n)) : Finset (Link 4 n) :=
  univ.filter (fun l=>∃i∈D,i∈meanSupport n l)

lemma mem_outgoingRows (n : ℕ) (D : Finset (RootIndex n)) (l : Link 4 n) :
    l∈outgoingRows n D ↔ Sum.inr l∈touching n 0 D := by
  rw [outgoingRows,mem_filter,touching,mem_filter]
  constructor
  · rintro ⟨_,i,hi,hd⟩
    exact ⟨mem_univ _,⟨i,mem_inter.mpr ⟨hd,hi⟩⟩⟩
  · rintro ⟨_,i,hi⟩
    exact ⟨mem_univ _,i,(mem_inter.mp hi).2,(mem_inter.mp hi).1⟩

lemma outgoingRows_card (n : ℕ) (D : Finset (RootIndex n)) :
    (outgoingRows n D).card≤2*D.card := by
  let F (i : RootIndex n) := (univ : Finset (Link 4 n)).filter (fun l=>i∈meanSupport n l)
  have h : outgoingRows n D⊆D.biUnion F := by
    intro l hl
    obtain ⟨i,hi,hli⟩ := (mem_filter.mp hl).2
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hli⟩⟩
  exact (Finset.card_le_card h).trans (by
    simpa only [Nat.mul_comm] using card_biUnion_le_card_mul D F 2
      (fun i _=>SU2WilsonAveragedRegional.mean_incidence_le n i))

/-- Only these fine plaquettes pay the entropy due to the outgoing rows. -/
def outgoingPlaquettes (n : ℕ) (D : Finset (RootIndex n)) : Finset (Plaquette 4 (doubleIndex n)) :=
  (outgoingRows n D).biUnion meanCurvatureNeighborhood

lemma outgoingPlaquettes_card (n : ℕ) (D : Finset (RootIndex n)) :
    (outgoingPlaquettes n D).card≤512*D.card := by
  have h := card_meanCurvatureUnion_le (outgoingRows n D)
  have hc := outgoingRows_card n D
  unfold outgoingPlaquettes
  omega

/-- Gauge-invariant curvature on the exact touched outgoing neighborhoods. -/
def outgoingCurvature (n : ℕ) (D : Finset (RootIndex n)) (U : Field (doubleIndex n)) : ℝ :=
  ∑q∈outgoingPlaquettes n D, potential (holonomy (fun i=>U (linkAt q i)))

lemma outgoingCurvature_nonneg (n : ℕ) (D : Finset (RootIndex n)) (U : Field (doubleIndex n)) :
    0≤outgoingCurvature n D U := sum_nonneg (fun _ _=>(potential_bounds _).1)

@[fun_prop] lemma continuous_outgoingCurvature (n : ℕ) (D : Finset (RootIndex n)) :
    Continuous (outgoingCurvature n D) := by
  unfold outgoingCurvature
  apply continuous_finsetSum
  intro q _
  exact potential.continuous.comp (by unfold holonomy;fun_prop)

/-- The roots that may see a degenerate outgoing mean at the given center. -/
def outgoingDefectRoots (n : ℕ) (D : Finset (RootIndex n)) (W : Field (doubleIndex n)) :
    Finset (RootIndex n) :=
  D ∩ ((outgoingRows n D).filter (fun l=>‖mean W l‖<(3/4:ℝ))).biUnion (meanSupport n)

lemma outgoingDefectRoots_subset (n : ℕ) (D : Finset (RootIndex n)) (W : Field (doubleIndex n)) :
    outgoingDefectRoots n D W⊆D := inter_subset_left

lemma outgoingDefectRoots_annular (n : ℕ) (D : Finset (RootIndex n)) (W : Field (doubleIndex n))
    (l : Link 4 n) (hl : Sum.inr l∈touching n 0 (show Finset (RootIndex n) from D\outgoingDefectRoots n D W)) :
    (3/4:ℝ)≤‖mean W l‖ := by
  by_contra! hk
  obtain ⟨i,hi,hiL⟩:= (mem_filter.mp ((mem_outgoingRows n _ l).mpr hl)).2
  obtain ⟨hiD,hiR⟩ := mem_sdiff.mp hi
  have hL : l∈outgoingRows n D := mem_filter.mpr ⟨mem_univ _,⟨i,hiD,hiL⟩⟩
  exact hiR (mem_inter.mpr ⟨hiD,mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨hL,hk⟩,hiL⟩⟩)

private lemma rooted_mean_square_budget (n : ℕ) (V : Field n) (u w : RootConfig n) :
    (∑l : Link 4 n,‖mean (rootedSection n V u) l-mean (rootedSection n V w) l‖^2)≤
      distanceCost u w/2 := by
  let C := MaxwellAveragedBlock.Cell 4
  let U := rootedSection n V u
  let W := rootedSection n V w
  let c (e : Link 4 (doubleIndex n)) := chordDistance (U e) (W e)
  let e (l : Link 4 n) (ε : C) : Link 4 (doubleIndex n) := (MaxwellAveragedBlock.cellPoint l.1 ε,l.2)
  let f (l : Link 4 n) (ε : C) : Link 4 (doubleIndex n) := (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2)
  have h (l : Link 4 n) : ‖mean U l-mean W l‖^2≤
      (1/8:ℝ)*(∑ε : C,(c (e l ε)^2+c (f l ε)^2)) := by
    let a (ε : C) := c (e l ε)+c (f l ε)
    have h₁ : ‖mean U l-mean W l‖≤(1/16:ℝ)*∑ε : C,a ε := mean_rooted_modulus n V u w l
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    have h₃ := sum_mul_sq_le_sq_mul_sq (univ : Finset C) a (fun _=> (1:ℝ))
    have hC : (Fintype.card C : ℝ)=16 := by norm_num [C,MaxwellAveragedBlock.Cell]
    simp only [mul_one,one_pow,sum_const,nsmul_eq_mul,card_univ,hC, mul_one] at h₃
    have h₄ : (∑ε : C,a ε^2)≤2*(∑ε : C,(c (e l ε)^2+c (f l ε)^2)) := by
      rw [mul_sum]
      apply sum_le_sum
      intro ε _
      dsimp only [a]
      nlinarith only [sq_nonneg (c (e l ε)-c (f l ε))]
    nlinarith only [h₂,h₃,h₄]
  have ht := sum_le_sum (s:=univ) (fun l _=>h l)
  change (∑l : Link 4 n,‖mean U l-mean W l‖^2)≤_ at ht
  rw [←mul_sum] at ht
  change _≤(1/8:ℝ)*(∑l : Link 4 n,∑ε : C,(c (e l ε)^2+c (f l ε)^2)) at ht
  rw [show (∑l : Link 4 n,∑ε : C,(c (e l ε)^2+c (f l ε)^2))=
      2*∑p,c p^2 from sum_cells_pair n (fun p=>c p^2)] at ht
  have hh : (∑p : Link 4 (doubleIndex n),c p^2)=2*distanceCost u w := by
    change (∑p,‖quaternion (U p)-quaternion (W p)‖^2)=_
    rw [chord_mass_eq_distance,rooted_distanceCost]
  rw [hh] at ht
  linarith only [ht]

/-- Count defects at the actual maximum using physical curvature at another
point of the same fiber and the squared displacement to the maximum. -/
theorem outgoingDefectRoots_card_le (n : ℕ) (D : Finset (RootIndex n)) (V : Field n)
    (u w : RootConfig n) :
    ((outgoingDefectRoots n D (rootedSection n V w)).card:ℝ)≤
      2^26*outgoingCurvature n D (rootedSection n V u)+1024*distanceCost u w := by
  let U := rootedSection n V u
  let W := rootedSection n V w
  let L := outgoingRows n D
  let D₀ := L.filter (fun l=>‖mean W l‖<(3/4:ℝ))
  let A (l : Link 4 n) := 1-‖mean U l‖
  let Q (l : Link 4 n) := ‖mean U l-mean W l‖^2
  have hA (l : Link 4 n) : 0≤A l := sub_nonneg.mpr (norm_mean_le U l)
  have hl (l : Link 4 n) (h : l∈D₀) : (1:ℝ)≤8*A l+64*Q l := by
    have hw := (mem_filter.mp h).2
    by_cases hu : ‖mean U l‖<7/8
    · dsimp only [A,Q]
      nlinarith only [hu,sq_nonneg ‖mean U l-mean W l‖]
    · have hΔ : (1/8:ℝ)≤‖mean U l-mean W l‖ := by
        have htri := norm_sub_le (mean U l) (mean W l)
        have hh := norm_add_le (mean U l-mean W l) (mean W l)
        rw [sub_add_cancel] at hh
        linarith only [le_of_not_gt hu,hw,hh]
      have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/8) hΔ 2
      dsimp only [Q]
      nlinarith only [hsq,hA l]
  have hd := sum_le_sum (s:=D₀) hl
  simp only [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←mul_sum] at hd
  have ha : (∑l∈D₀,A l)≤∑l∈L,A l := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun l _ _=>hA l)
  have hqa : (∑l∈D₀,Q l)≤∑l,Q l :=
    sum_le_sum_of_subset_of_nonneg (subset_univ D₀) (fun l _ _=>sq_nonneg _)
  have hQ : (∑l,Q l)≤distanceCost u w/2 := rooted_mean_square_budget n V u w
  have hCurv : (∑l∈L,A l)≤262144*outgoingCurvature n D U :=
    (sum_le_sum (fun l _=>SU2WilsonAveragedNormalizer.norm_defect_le_meanDefect U l)).trans
      (meanDefect_set_curvature_le U L)
  have hc : ((outgoingDefectRoots n D W).card:ℝ)≤32*(D₀.card:ℝ) := by
    have hs : outgoingDefectRoots n D W⊆D₀.biUnion (meanSupport n) := inter_subset_right
    have hb := card_biUnion_le_card_mul D₀ (meanSupport n) 32 (fun l _=>card_meanSupport_le n l)
    have h : (outgoingDefectRoots n D W).card≤32*D₀.card :=
      (Finset.card_le_card hs).trans (by simpa only [Nat.mul_comm] using hb)
    exact_mod_cast h
  change ((outgoingDefectRoots n D W).card:ℝ)≤_
  linarith only [hc,hd,ha,hqa,hQ,hCurv]

private lemma log_one_add_le_two_sqrt {s : ℝ} (hs : 0≤s) :
    Real.log (s+1)≤2*Real.sqrt s := by
  have hsq := Real.sq_sqrt hs
  have h : s+1≤(1+Real.sqrt s)^2 := by nlinarith only [hsq,Real.sqrt_nonneg s]
  have hlog := Real.log_le_log (by positivity : 0<s+1) h
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hh := Real.log_le_sub_one_of_pos (show 0<1+Real.sqrt s by positivity)
  linarith only [hh,hlog]

/-- Exact width threshold for turning the polynomial defect cost into an
arbitrarily small physical curvature source plus a chord debit. -/
theorem outgoingDefectRoots_thermal_charge (n : ℕ) (D : Finset (RootIndex n)) (V : Field n)
    (u w : RootConfig n) {s ε : ℝ} (hs : 1≤s) (hε : 0<ε) (hε₁ : ε≤1)
    (hwidth : ((2:ℝ)^30/ε)^2≤s) :
    8*Real.log (s+1)*((outgoingDefectRoots n D (rootedSection n V w)).card:ℝ)≤
      ε*s*outgoingCurvature n D (rootedSection n V u)+s*distanceCost u w := by
  have hc := outgoingDefectRoots_card_le n D V u w
  have hs₀ : 0≤s := by linarith only [hs]
  have hg : 0≤2^26*outgoingCurvature n D (rootedSection n V u)+1024*distanceCost u w :=
    (Nat.cast_nonneg _).trans hc
  have hlog := log_one_add_le_two_sqrt hs₀
  have hlog₀ : 0≤Real.log (s+1) := Real.log_nonneg (by linarith only [hs])
  have hsmall : (2:ℝ)^30≤ε*Real.sqrt s := by
    have hr := Real.sqrt_le_sqrt hwidth
    rw [Real.sqrt_sq (by positivity : 0≤(2:ℝ)^30/ε)] at hr
    exact (div_le_iff₀ hε).mp hr |>.trans_eq (mul_comm _ _)
  have hsq := Real.sq_sqrt hs₀
  have hC : 16*Real.sqrt s*2^26≤ε*s := by
    have h := mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg s)
    nlinarith only [h,hsq,mul_le_mul_of_nonneg_left hsq.le hε.le,mul_le_mul_of_nonneg_left hsq.ge hε.le]
  have hD : 16*Real.sqrt s*1024≤s := by
    have hh : (2:ℝ)^14≤Real.sqrt s := by nlinarith only [hsmall,mul_le_mul_of_nonneg_right hε₁ (Real.sqrt_nonneg s)]
    nlinarith only [mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg s),hsq]
  calc
    _≤(8*Real.log (s+1))*(2^26*outgoingCurvature n D (rootedSection n V u)+1024*distanceCost u w) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _≤(16*Real.sqrt s)*(2^26*outgoingCurvature n D (rootedSection n V u)+1024*distanceCost u w) :=
      mul_le_mul_of_nonneg_right (by linarith only [hlog]) hg
    _≤_ := by
      have h₁ := mul_le_mul_of_nonneg_right hC (outgoingCurvature_nonneg n D (rootedSection n V u))
      have h₂ := mul_le_mul_of_nonneg_right hD (distanceCost_nonneg u w)
      nlinarith only [h₁,h₂]

/-- A logarithmic coefficient suffices to pay the change in thermal
width on the physical neighborhoods of degenerate means. -/
def widthDefectCharge (s : ℝ) : ℝ := (2:ℝ)^29*Real.log (s+1)

lemma widthDefectCharge_nonneg {s : ℝ} (hs : 0≤s) : 0≤widthDefectCharge s :=
  mul_nonneg (by positivity) (Real.log_nonneg (by linarith))

private lemma outgoingDefectRoots_log_charge (n : ℕ) (D : Finset (RootIndex n)) (V : Field n)
    (u w : RootConfig n) {s : ℝ} (hs : (2:ℝ)^28≤s) :
    8*Real.log (s+1)*((outgoingDefectRoots n D (rootedSection n V w)).card:ℝ)≤
      widthDefectCharge s*outgoingCurvature n D (rootedSection n V u)+s*distanceCost u w := by
  have hs₀ : 0≤s := (by positivity : (0:ℝ)≤2^28).trans hs
  have hlog : 0≤Real.log (s+1) := Real.log_nonneg (by linarith)
  have hroot : (2:ℝ)^14≤Real.sqrt s := by
    have h := Real.sqrt_le_sqrt hs
    rw [show (2:ℝ)^28=((2:ℝ)^14)^2 by norm_num,Real.sqrt_sq (by positivity)] at h
    exact h
  have hsmall : 8*Real.log (s+1)*1024≤s := by
    have hm := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg s)
    rw [Real.mul_self_sqrt hs₀] at hm
    have hl := log_one_add_le_two_sqrt hs₀
    norm_num at hm
    linarith only [hm,hl]
  have h := mul_le_mul_of_nonneg_left (outgoingDefectRoots_card_le n D V u w)
    (show 0≤8*Real.log (s+1) by positivity)
  have hd := mul_le_mul_of_nonneg_right hsmall (distanceCost_nonneg u w)
  unfold widthDefectCharge
  nlinarith only [h,hd]

private def outgoingPrecision (s : ℝ) {n : ℕ} (R : Finset (RootIndex n)) (i : RootIndex n) : ℝ :=
  (if i∈R then 2*s^2 else jointPeakScale s)+2*s

private lemma weighted_laplace_ratio (n : ℕ) (D R : Finset (RootIndex n)) (hR : R⊆D)
    {a b C : ℝ} (ha : 0<a) (hb : 0<b) (J : D→ℝ)
    (hJ : ∀i,a≤J i) (hupper : ∀i,J i/a ≤ (if i.1∈R then C*b else C)) :
    Thermal.laplace a^D.card≤(C^8)^D.card*
      Real.exp (8*Real.log b*(R.card:ℝ))*∏i : D,Thermal.laplace (J i) := by
  let L (i : D) := if i.1∈R then C*b else C
  let P (i : D) := if i.1∈R then 8*Real.log b else 0
  have hpow (i : D) : (L i)^8=C^8*Real.exp (P i) := by
    unfold L P
    split_ifs
    · rw [mul_pow,←Real.exp_log hb,←Real.exp_nat_mul]
      rw [Real.log_exp]
      norm_num
    · rw [Real.exp_zero,mul_one]
  have h (i : D) : Thermal.laplace a≤C^8*Real.exp (P i)*Thermal.laplace (J i) := by
    have hh := Thermal.laplace_le_ratio_pow_mul ha (hJ i)
    have hx := pow_le_pow_left₀ (div_nonneg (ha.le.trans (hJ i)) ha.le) (hupper i) 8
    rw [←hpow]
    exact hh.trans (mul_le_mul_of_nonneg_right hx (Thermal.laplace_pos _).le)
  have hprod := prod_le_prod₀ (s:=(univ : Finset D))
    (fun _ _=>(Thermal.laplace_pos a).le) (fun i _=>h i)
  have hP : (∑i : D,P i)=8*Real.log b*(R.card:ℝ) := core_mask_sum n D R hR (8*Real.log b)
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,←Real.exp_sum,hP] at hprod
  exact hprod

private lemma weighted_laplace_comparison {s : ℝ} (hs : 1≤s) (n : ℕ)
    (D R : Finset (RootIndex n)) (hR : R⊆D) :
    Thermal.laplace (s/48)^D.card≤(2:ℝ)^(808*D.card)*
      Real.exp (8*Real.log (s+1)*(R.card:ℝ))*∏i : D,Thermal.laplace (outgoingPrecision s R i.1) := by
  have hp : 0<s/48 := by positivity
  have ha (i : D) : s/48≤outgoingPrecision s R i.1 := by
    unfold outgoingPrecision jointPeakScale
    split_ifs <;> nlinarith only [hs,sq_nonneg s]
  have hL (i : D) : outgoingPrecision s R i.1/(s/48) ≤
      (if i.1∈R then (2:ℝ)^101*(s+1) else (2:ℝ)^101) := by
    apply (div_le_iff₀ hp).mpr
    unfold outgoingPrecision jointPeakScale
    split_ifs <;> nlinarith only [hs,sq_nonneg s]
  simpa only [←pow_mul,show 101*8=808 by decide] using
    weighted_laplace_ratio n D R hR hp (by positivity) (fun i=>outgoingPrecision s R i.1) ha hL

/-! ## Normalizing a trial field in the generated current law -/

private lemma potential_reflection (w u : SU2) :
    potential (reflect w u*w⁻¹)=potential (u*w⁻¹) := by
  have h : reflect w u*w⁻¹=(u*w⁻¹)⁻¹ := by unfold reflect; group
  rw [h]
  exact WilsonBianchi.potential_inverse _

private lemma chordTangent_reflect (n : ℕ) (u w : RootConfig n) :
    chordTangent (fun i=>reflect (w i) (u i)) w= -chordTangent u w := by
  funext i
  have hv (v : RootConfig n) : chordTangent v w i=vector (v i*(w i)⁻¹) := by
    unfold chordTangent relativeScore vector
    rw [←Quaternion.sub_re_self,map_sub,vectorL_real,sub_zero]
  rw [Pi.neg_apply,hv,hv,show reflect (w i) (u i)*(w i)⁻¹=(u i*(w i)⁻¹)⁻¹ by unfold reflect; group]
  unfold vector
  rw [SU2WilsonAveragedLinearization.quaternion_inv_star]
  have he := congrArg vectorL (Quaternion.self_add_star' (quaternion (u i*(w i)⁻¹)))
  rw [map_add,vectorL_real] at he
  exact eq_neg_of_add_eq_zero_right he

private lemma distanceCost_reflect {ι : Type} [Fintype ι] (u w : ι→SU2) :
    distanceCost (fun i=>reflect (w i) (u i)) w=distanceCost u w := by
  simp only [distanceCost,potential_reflection]

/-- The complete selected source has a quadratic symmetric increment in rooted Haar coordinates. -/
lemma abs_source_reflection (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (u w : RootConfig n) :
    |sourceValue n j V T u+sourceValue n j V T (fun i=>reflect (w i) (u i))-
      2*sourceValue n j V T w|≤40*referenceHessianBudget*distanceCost u w := by
  have h := abs_le.mp (source_chord_taylor n j V T u w)
  have h' := source_chord_taylor n j V T (fun i=>reflect (w i) (u i)) w
  rw [chordTangent_reflect n,distanceCost_reflect,map_neg] at h'
  obtain ⟨hl,hu⟩ := abs_le.mp h'
  exact abs_le.mpr ⟨by linarith only [h.1,hl],by linarith only [h.2,hu]⟩

private lemma integral_root_reflection {ι : Type*} [Fintype ι]
    (w : ι→SU2) (F : (ι→SU2)→ℝ) :
    (∫u : ι→SU2,F (fun i=>reflect (w i) (u i)))=∫u : ι→SU2,F u := by
  let e := MeasurableEquiv.piCongrRight (fun i=>
    ((MeasurableEquiv.inv SU2).trans (MeasurableEquiv.mulLeft (w i))).trans
      (MeasurableEquiv.mulRight (w i)))
  have hinv : MeasurePreserving (Inv.inv : SU2→SU2) volume volume :=
    ⟨measurable_inv,SU2WilsonAssembly.ScaleTwo.TreeGauge.ReflectionSource.haar_map_inv⟩
  have hm : MeasurePreserving e volume volume :=
    measurePreserving_pi (fun _ : ι=>(volume : Measure SU2)) (fun _=>volume)
      (fun i=>(measurePreserving_mul_right volume (w i)).comp
        ((measurePreserving_mul_left volume (w i)).comp hinv))
  exact hm.integral_comp' F

private lemma integral_lower_of_log_reflection {ι : Type*} [Fintype ι]
    (w : ι→SU2) (F : C(ι→SU2,ℝ)) (hF : ∀u,0<F u) (L : ℝ) (hL : 0<L)
    (c : (ι→SU2)→ℝ) (hc : Continuous c)
    (hlog : ∀u : ι→SU2,
      Real.log L-c u≤(Real.log (F u)+Real.log (F (fun i=>reflect (w i) (u i))))/2) :
    L*(∫u : ι→SU2,Real.exp (-c u))≤∫u : ι→SU2,F u := by
  have hpoint (u : ι→SU2) :
      L*Real.exp (-c u)≤(F u+F (fun i=>reflect (w i) (u i)))/2 := by
    let u' : ι→SU2 := fun i=>reflect (w i) (u i)
    have hx : (L*Real.exp (-c u))^2≤F u*F u' := by
      rw [←Real.exp_log hL,←Real.exp_add,pow_two,←Real.exp_add,
        ←Real.exp_log (hF u),←Real.exp_log (hF u'),←Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hlog u])
    apply (sq_le_sq₀ (mul_pos hL (Real.exp_pos _)).le
      (div_nonneg (add_nonneg (hF u).le (hF u').le) (by norm_num))).mp
    exact hx.trans (by nlinarith only [sq_nonneg (F u-F u')])
  have hFt : Continuous (fun u : ι→SU2=>F (fun i=>reflect (w i) (u i))) := by
    have hp : Continuous (fun u : ι→SU2 => fun i => reflect (w i) (u i)) := by
      unfold reflect
      exact continuous_pi fun i => (continuous_const.mul (continuous_apply i).inv).mul continuous_const
    have h := F.continuous.comp hp
    exact h
  have h := integral_mono (μ:=(volume : Measure (ι→SU2)))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume
      (continuous_const.mul (Real.continuous_exp.comp hc.neg)))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume
      ((F.continuous.add hFt).div_const 2)) hpoint
  change (∫u : ι→SU2,L*Real.exp (-c u))≤
    ∫u : ι→SU2,(F u+F (fun i=>reflect (w i) (u i)))/2 at h
  rw [integral_const_mul,integral_div,
    integral_add (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume F.continuous)
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume hFt),
    integral_root_reflection w F] at h
  convert h using 1
  ring

private lemma trial_reflection_log (n : ℕ) {s : ℝ} (hs : 0≤s)
    (V : Field n) (K : RootConfig n→ℝ) (hK : ∀v,0<K v)
    (hmod : ∀v z,|Real.log (K v)-Real.log (K z)|≤2*s*(∑i,chordDistance (v i) (z i)))
    (hann : ∀ (S : Finset (RootIndex n)) (ζ : RootConfig n) (u w : S→SU2),
      outgoingAnnulus n V S ζ w →
      (K (Function.updateFinset ζ S w))^2≤Real.exp (jointPeakScale s*distanceCost u w)*
        K (Function.updateFinset ζ S u)*K (Function.updateFinset ζ S (fun i=>reflect (w i) (u i))))
    (D : Finset (RootIndex n)) (ξ : RootConfig n) (u w : D→SU2) :
    let W := Function.updateFinset ξ D w
    let R := outgoingDefectRoots n D (rootedSection n V W)
    let F (v : D→SU2) := Real.log (K (Function.updateFinset ξ D v))
    F w-(R.card:ℝ)-
      (∑i : D,(if i.1∈R then 2*s^2 else jointPeakScale s)*potential (u i*(w i)⁻¹))≤
      (F u+F (fun i=>reflect (w i) (u i)))/2 := by
  intro W R F
  let H := D\R
  let h (v : D→SU2) (i : H) : SU2 := v ⟨i.1,(mem_sdiff.mp i.2).1⟩
  let M (v : D→SU2) := Function.updateFinset W H (h v)
  let g (v : RootConfig n) := Real.log (K v)
  let u' : D→SU2 := fun i=>reflect (w i) (u i)
  have hMW : M w=W := by
    have he : (fun i : H=>W i)=h w := by
      funext i
      simp [W,h,Function.updateFinset,dite_eq_left (mem_sdiff.mp i.2).1]
    change Function.updateFinset W H (h w)=W
    rw [←he]
    exact update_eq_of_exterior n H W W (fun _ _=>rfl)
  have hAnn (l : Link 4 n) (hl : Sum.inr l∈touching n 0 H) :
      (3/4:ℝ)≤‖mean (rootedSection n V (M w)) l‖ := by
    rw [hMW]
    exact outgoingDefectRoots_annular n D (rootedSection n V W) l hl
  have hRf : (fun i : H=>reflect (h w i) (h u i))=h u' := rfl
  have hGood := hann H W (h u) (h w) hAnn
  rw [hRf] at hGood
  change (K (M w))^2≤Real.exp (jointPeakScale s*distanceCost (h u) (h w))*K (M u)*K (M u') at hGood
  have hLog := Real.log_le_log (pow_pos (hK _) 2) hGood
  rw [Real.log_pow,Real.log_mul (mul_pos (Real.exp_pos _) (hK _)).ne' (hK _).ne',
    Real.log_mul (Real.exp_ne_zero _) (hK _).ne',Real.log_exp,hMW] at hLog
  norm_num only [Nat.cast_ofNat] at hLog
  change 2*g W≤jointPeakScale s*distanceCost (h u) (h w)+g (M u)+g (M u') at hLog
  rw [←mixed_core_mass D R u w] at hLog
  have hR := outgoingDefectRoots_subset n D (rootedSection n V W)
  have hc (v : D→SU2) : g (M v)-(R.card:ℝ)-
      (∑i : D,if i.1∈R then 2*s^2*potential (v i*(w i)⁻¹) else 0)≤F v := by
    simpa only [show (2*s)^2/2=2*s^2 by ring] using
      mixed_core_log_shift_le n D R hR ξ v w g (2*s) hmod
  have hd := hc u'
  simp only [u',potential_reflection] at hd
  have hJ : jointPeakScale s/2*(∑i : D,if i.1∈R then 0 else potential (u i*(w i)⁻¹))+
      (∑i : D,if i.1∈R then 2*s^2*potential (u i*(w i)⁻¹) else 0)≤
      ∑i : D,(if i.1∈R then 2*s^2 else jointPeakScale s)*potential (u i*(w i)⁻¹) := by
    rw [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hp := (potential_bounds (u i*(w i)⁻¹)).1
    split_ifs
    · simp only [mul_zero,zero_add]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg s]) hp
    · simp only [add_zero]
      exact mul_le_mul_of_nonneg_right (by linarith only [WilsonGeneratedPeak.jointPeakScale_pos hs]) hp
  change g W-_ -_ ≤ _
  linarith only [hLog,hc u,hd,hJ]


private lemma current_trial_reflection_log (n : ℕ) {s : ℝ} (hs : 0≤s)
    (A : C(OldField n,ℝ)) (hA : ∀x,0<A x) (V : Field n)
    (D : Finset (RootIndex n)) (ξ : RootConfig n) (u w : D→SU2) :
    let W := Function.updateFinset ξ D w
    let R := outgoingDefectRoots n D (rootedSection n V W)
    let F (v : D→SU2) := Real.log (currentWeight n s A V (Function.updateFinset ξ D v))
    F w-(R.card:ℝ)-
      (∑i : D,(if i.1∈R then 2*s^2 else jointPeakScale s)*potential (u i*(w i)⁻¹))≤
      (F u+F (fun i=>reflect (w i) (u i)))/2 := by
  apply trial_reflection_log n hs V (currentWeight n s A V) (currentWeight_pos n s A hA V) _ _
    D ξ u w
  · intro v z
    have h := currentWeight_log_modulus n hs A hA V v z
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hs])
      (sum_nonneg (fun _ _=>norm_nonneg _)))
  · exact fun S ζ v z h => WilsonGeneratedPeak.current_reflection_annular n hs A hA V S ζ v z h

private lemma trial_partition_with (n : ℕ) {s : ℝ} (hs : 1≤s)
    (V : Field n)
    (D : Finset (RootIndex n)) (ξ : RootConfig n) (w : D→SU2) (F m : C(D→SU2,ℝ))
    (hFpos : ∀u,0<F u)
    (hreflection : ∀u : D→SU2,
      let R := outgoingDefectRoots n D (rootedSection n V (Function.updateFinset ξ D w))
      Real.log (F w)-(R.card:ℝ)-
        (∑i : D,(if i.1∈R then 2*s^2 else jointPeakScale s)*potential (u i*(w i)⁻¹))≤
        (Real.log (F u)+Real.log (F (fun i=>reflect (w i) (u i))))/2)
    (hprice : ∀u : D→SU2,
      8*Real.log (s+1)*((outgoingDefectRoots n D
        (rootedSection n V (Function.updateFinset ξ D w))).card:ℝ)≤
          (m u+m (fun i=>reflect (w i) (u i)))/2+2*s*distanceCost u w) :
    F w*Thermal.laplace (s/48)^D.card≤
      (2:ℝ)^(808*D.card)*Real.exp (D.card:ℝ)*(∫u : D→SU2,F u*Real.exp (m u)) := by
  let R := outgoingDefectRoots n D (rootedSection n V (Function.updateFinset ξ D w))
  let P := 8*Real.log (s+1)*(R.card:ℝ)
  let J (i : D) := outgoingPrecision s R i.1
  let c (u : D→SU2) := ∑i : D,J i*potential (u i*(w i)⁻¹)
  let G : C(D→SU2,ℝ) := ⟨fun u=>F u*Real.exp (m u),
    F.continuous.mul (Real.continuous_exp.comp m.continuous)⟩
  have hGpos (u : D→SU2) : 0<G u := mul_pos (hFpos u) (Real.exp_pos _)
  have hR := outgoingDefectRoots_subset n D (rootedSection n V (Function.updateFinset ξ D w))
  have hc (u : D→SU2) : c u =
      (∑i : D,(if i.1∈R then 2*s^2 else jointPeakScale s)*potential (u i*(w i)⁻¹))+
        2*s*distanceCost u w := by simp only [c,J,outgoingPrecision,add_mul,sum_add_distrib,distanceCost,mul_sum]
  let L := F w*Real.exp (P-(R.card:ℝ))
  have hL : 0<L := mul_pos (hFpos w) (Real.exp_pos _)
  have hpoint (u : D→SU2) :
      Real.log L-c u≤(Real.log (G u)+Real.log (G (fun i=>reflect (w i) (u i))))/2 := by
    let u' : D→SU2 := fun i=>reflect (w i) (u i)
    have h := hreflection u
    change Real.log (F w)-(R.card:ℝ)-_≤(Real.log (F u)+Real.log (F u'))/2 at h
    have hprice' := hprice u
    change P≤(m u+m u')/2+2*s*distanceCost u w at hprice'
    have hlog (v : D→SU2) : Real.log (G v)=Real.log (F v)+m v := by
      change Real.log (F v*Real.exp (m v))=_
      rw [Real.log_mul (hFpos v).ne' (Real.exp_ne_zero _),Real.log_exp]
    have hLlog : Real.log L=Real.log (F w)+(P-(R.card:ℝ)) := by
      unfold L
      rw [Real.log_mul (hFpos w).ne' (Real.exp_ne_zero _),Real.log_exp]
    change Real.log L-c u≤(Real.log (G u)+Real.log (G u'))/2
    rw [hLlog,hc,hlog,hlog]
    linarith only [h,hprice']
  have hct : Continuous c := by
    unfold c
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (potential.continuous.comp ((continuous_apply i).mul continuous_const))
  have hI := integral_lower_of_log_reflection w G hGpos L hL c hct hpoint
  rw [show (∫u : D→SU2,Real.exp (-c u))=∏i : D,Thermal.laplace (J i) from
    integral_weighted_core J w] at hI
  have hcomp := weighted_laplace_comparison hs n D R hR
  change _≤(2:ℝ)^(808*D.card)*Real.exp P*∏i : D,Thermal.laplace (J i) at hcomp
  have hsize : (R.card:ℝ)≤D.card := by exact_mod_cast Finset.card_le_card hR
  let C := (2:ℝ)^(808*D.card)
  change F w*Thermal.laplace (s/48)^D.card≤C*Real.exp (D.card:ℝ)*(∫u : D→SU2,G u)
  calc
    _≤F w*(C*Real.exp P*∏i : D,Thermal.laplace (J i)) := mul_le_mul_of_nonneg_left hcomp (hFpos w).le
    _=C*Real.exp (R.card:ℝ)*(L*∏i : D,Thermal.laplace (J i)) := by
      unfold L
      have hE : Real.exp (R.card:ℝ)*Real.exp (P-(R.card:ℝ))=Real.exp P := by
        rw [←Real.exp_add]
        congr 1
        ring
      rw [←hE]
      ring
    _≤C*Real.exp (R.card:ℝ)*(∫u : D→SU2,G u) := mul_le_mul_of_nonneg_left hI (by positivity)
    _≤_ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsize)
      (by positivity)) (integral_nonneg (fun u=>(hGpos u).le))

private lemma current_trial_partition_with (n : ℕ) {s : ℝ} (hs : 1≤s)
    (A : C(OldField n,ℝ)) (hA : ∀x,0<A x) (V : Field n)
    (D : Finset (RootIndex n)) (ξ : RootConfig n) (w : D→SU2) (m : C(D→SU2,ℝ))
    (hprice : ∀u : D→SU2,
      8*Real.log (s+1)*((outgoingDefectRoots n D
        (rootedSection n V (Function.updateFinset ξ D w))).card:ℝ)≤
          (m u+m (fun i=>reflect (w i) (u i)))/2+2*s*distanceCost u w) :
    let F (u : D→SU2) := currentWeight n s A V (Function.updateFinset ξ D u)
    F w*Thermal.laplace (s/48)^D.card≤
      (2:ℝ)^(808*D.card)*Real.exp (D.card:ℝ)*(∫u : D→SU2,F u*Real.exp (m u)) :=
  trial_partition_with n hs V D ξ w
    ((currentWeight n s A V).comp ⟨Function.updateFinset ξ D,WilsonPinnedIntegral.continuous_updateFinset ξ D⟩)
    m (fun _=>currentWeight_pos n s A hA V _) (fun u=>current_trial_reflection_log n
      (zero_le_one.trans hs) A hA V D ξ u w) hprice

private lemma current_sourced_trial_partition_with (n j : ℕ) {s β t : ℝ}
    (hs : 1≤s) (hβ : 0≤β) (hwidth : 4*β≤s) (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate)
    (A : C(OldField n,ℝ)) (hA : ∀x,0<A x) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n)) (ξ : RootConfig n)
    (w : D→SU2) (m : C(D→SU2,ℝ))
    (hprice : ∀u : D→SU2,
      8*Real.log (s+1)*((outgoingDefectRoots n D
        (rootedSection n V (Function.updateFinset ξ D w))).card:ℝ)≤
          (m u+m (fun i=>reflect (w i) (u i)))/2+s*distanceCost u w) :
    let F := regionalSource n j s β t A V T D ξ
    F w*Thermal.laplace (s/48)^D.card≤
      (2:ℝ)^(808*D.card)*Real.exp (D.card:ℝ)*(∫u : D→SU2,F u*Real.exp (m u)) := by
  intro F
  let g (u : D→SU2) := currentWeight n s A V (Function.updateFinset ξ D u)
  let U (u : D→SU2) := Function.updateFinset ξ D u
  let E (u : D→SU2) := t*β*sourceValue n j V T (U u)
  have hEt : Continuous E := continuous_const.mul ((continuous_integerEnergy j T).comp
    ((continuous_rootedSection n V).comp (WilsonPinnedIntegral.continuous_updateFinset ξ D)))
  let N : C(D→SU2,ℝ) := ⟨fun u=>m u+(E u-E w),m.continuous.add (hEt.sub continuous_const)⟩
  have hN (u : D→SU2) :
      -(s*distanceCost u w)≤(E u+E (fun i=>reflect (w i) (u i)))/2-E w := by
    let u' : D→SU2 := fun i=>reflect (w i) (u i)
    have hre : (fun i : RootIndex n=>reflect (U w i) (U u i))=U u' :=
      reflect_update D ξ u w
    have h := (abs_le.mp (abs_source_reflection n j V T (U u) (U w))).1
    rw [hre,distanceCost_update D ξ u w] at h
    have hcost := mul_le_mul_of_nonneg_left h (mul_nonneg ht hβ)
    have hcoef : 20*(t*β*referenceHessianBudget)≤s := by
      have hd := source_debit hβ hwidth htmax
      have h0 := zero_le_one.trans hs
      linarith only [hd,h0]
    have hbound := mul_le_mul_of_nonneg_right hcoef (distanceCost_nonneg u w)
    change _≤(E u+E u')/2-E w
    dsimp only [E]
    nlinarith only [hcost,hbound]
  have h := current_trial_partition_with n hs A hA V D ξ w N (fun u=>by
    have hh := hprice u
    have hh' := hN u
    change _≤(m u+(E u-E w)+ (m (fun i=>reflect (w i) (u i))+
      (E (fun i=>reflect (w i) (u i))-E w)))/2+2*s*distanceCost u w
    linarith only [hh,hh'])
  change g w*Thermal.laplace (s/48)^D.card≤
    (2:ℝ)^(808*D.card)*Real.exp (D.card:ℝ)*(∫u : D→SU2,g u*Real.exp (N u)) at h
  have hF (u : D→SU2) : F u=g u*Real.exp (E u) := by
    change Real.exp (E u)*g u=_
    ring
  have hRewrite : (fun u : D→SU2=>g u*Real.exp (N u))=
      fun u=>F u*Real.exp (m u)*Real.exp (-E w) := by
    funext u
    change g u*Real.exp (m u+(E u-E w))=_
    rw [hF,Real.exp_add,sub_eq_add_neg,Real.exp_add]
    ring
  rw [hRewrite,integral_mul_const] at h
  have he : Real.exp (-E w)*Real.exp (E w)=1 := by
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (E w)).le
  calc
    F w*Thermal.laplace (s/48)^D.card=
        (g w*Thermal.laplace (s/48)^D.card)*Real.exp (E w) := by rw [hF]; ring
    _≤_ := by simpa only [mul_assoc,he,mul_one] using hh

/-- A full Haar thermal width around any current trial at fixed older
field, with the same winding source in the trial and the integral. -/
theorem core_trial_le_log_curvature_partition (n j : ℕ) {s β t : ℝ}
    (hs : (2:ℝ)^28≤s) (hβ : 0≤β) (hwidth : 4*β≤s) (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (p : Exterior n) (w : D→SU2) :
    let F := coreFiber n D (jointSource n j s β t V T) p
    let C (u : D→SU2) := outgoingCurvature n D
      (rootedSection n V (Function.updateFinset p.2 D u))
    F w*Thermal.laplace (s/48)^D.card≤
      (2:ℝ)^(808*D.card)*Real.exp (D.card:ℝ)*
        ∫u : D→SU2,F u*Real.exp (widthDefectCharge s*C u) := by
  intro F C
  let U := Function.updateFinset p.2 D
  let K := coreFiber n D (jointKernel n s V) p
  let E (u : D→SU2) := t*β*sourceValue n j V T (U u)
  have hU := WilsonPinnedIntegral.continuous_updateFinset p.2 D
  have hEt : Continuous E := continuous_const.mul
    ((continuous_integerEnergy j T).comp ((continuous_rootedSection n V).comp hU))
  let m : C(D→SU2,ℝ) := ⟨fun u=>widthDefectCharge s*C u+(E u-E w),
    (continuous_const.mul ((continuous_outgoingCurvature n D).comp
      ((continuous_rootedSection n V).comp hU))).add (hEt.sub continuous_const)⟩
  have hs₁ : (1:ℝ)≤s := (by norm_num : (1:ℝ)≤2^28).trans hs
  have hs₀ : 0≤s := zero_le_one.trans hs₁
  have hreflection (u : D→SU2) := trial_reflection_log n hs₀ V (twoKernel n s p.1 V)
    (twoKernel_pos n s p.1 V) (twoKernel_modulus n hs₀ p.1 V)
    (fun S ζ a b hb=>twoKernel_core_reflection n hs₀ V S (p.1,ζ) a b hb) D p.2 u w
  have hprice (u : D→SU2) :
      8*Real.log (s+1)*((outgoingDefectRoots n D (rootedSection n V (U w))).card:ℝ)≤
        (m u+m (fun i=>reflect (w i) (u i)))/2+2*s*distanceCost u w := by
    let u' : D→SU2 := fun i=>reflect (w i) (u i)
    have hu := outgoingDefectRoots_log_charge n D V (U u) (U w) hs
    have hu' := outgoingDefectRoots_log_charge n D V (U u') (U w) hs
    rw [distanceCost_update] at hu hu'
    rw [show distanceCost u' w=distanceCost u w from distanceCost_reflect u w] at hu'
    have he := (abs_le.mp (abs_source_reflection n j V T (U u) (U w))).1
    have href : (fun i : RootIndex n=>reflect (U w i) (U u i))=U u' :=
      reflect_update D p.2 u w
    rw [href,distanceCost_update] at he
    have hcost := mul_le_mul_of_nonneg_left he (mul_nonneg ht hβ)
    have hcoef : 20*(t*β*referenceHessianBudget)≤s := by
      have hd := source_debit hβ hwidth htmax
      linarith only [hd,hs₀]
    have hcost' := mul_le_mul_of_nonneg_right hcoef (distanceCost_nonneg u w)
    change _≤(widthDefectCharge s*C u+(E u-E w)+
      (widthDefectCharge s*C u'+(E u'-E w)))/2+2*s*distanceCost u w
    change _≤widthDefectCharge s*C u+s*distanceCost u w at hu
    change _≤widthDefectCharge s*C u'+s*distanceCost u w at hu'
    dsimp only [E]
    nlinarith only [hu,hu',hcost,hcost']
  have h := trial_partition_with n hs₁ V D p.2 w K m
    (fun _=>jointKernel_pos n s V _) hreflection hprice
  have hF (u : D→SU2) : F u=K u*Real.exp (E u) := rfl
  have hRewrite : (fun u : D→SU2=>K u*Real.exp (m u))=
      fun u=>F u*Real.exp (widthDefectCharge s*C u)*Real.exp (-E w) := by
    funext u
    change K u*Real.exp (widthDefectCharge s*C u+(E u-E w))=_
    rw [hF,Real.exp_add,sub_eq_add_neg,Real.exp_add]
    ring
  rw [hRewrite,integral_mul_const] at h
  have he : Real.exp (-E w)*Real.exp (E w)=1 := by
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (E w)).le
  calc
    F w*Thermal.laplace (s/48)^D.card=
        (K w*Thermal.laplace (s/48)^D.card)*Real.exp (E w) := by rw [hF]; ring
    _≤_ := hh.trans_eq (by rw [mul_assoc,mul_assoc _ (Real.exp (-E w)),he,mul_one])

/-- The sourced current Haar partition pays a thermal-sized neighborhood
of any trial field. Only the trial's local outgoing curvature enters the
price, even if some of its touched path means vanish. -/
theorem current_sourced_trial_le_unmarked_partition (n j : ℕ) {s ε β t : ℝ} (hs : 1≤s)
    (hβ : 0≤β) (hwidth : 4*β≤s) (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate)
    (hε : 0<ε) (hε₁ : ε≤1) (hlarge : ((2:ℝ)^30/ε)^2≤s)
    (A : C(OldField n,ℝ)) (hA : ∀x,0<A x) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n)) (ξ : RootConfig n) (w : D→SU2) :
    let F := regionalSource n j s β t A V T D ξ
    let a := outgoingCurvature n D (rootedSection n V (Function.updateFinset ξ D w))
    F w*Thermal.laplace (s/48)^D.card≤
      (2:ℝ)^(808*D.card)*Real.exp ((D.card:ℝ)+ε*s*a)*(∫u : D→SU2,F u) := by
  intro F a
  let W := Function.updateFinset ξ D w
  have hcharge := outgoingDefectRoots_thermal_charge n D V W W hs hε hε₁ hlarge
  have he : distanceCost W W=0 := by
    simp [distanceCost,Thermal.potential_eq,scalar_eq_quaternion_re,quaternion_one]
  rw [he,mul_zero,add_zero] at hcharge
  have h := current_sourced_trial_partition_with n j hs hβ hwidth ht htmax A hA V T D ξ w
    (ContinuousMap.const _ (ε*s*a)) (fun u=>by
      change _≤(ε*s*a+ε*s*a)/2+s*distanceCost u w
      have hD := mul_nonneg (zero_le_one.trans hs) (distanceCost_nonneg u w)
      change _≤ε*s*a at hcharge
      linarith only [hcharge,hD])
  change _≤_*(∫u : D→SU2,F u*Real.exp (ε*s*a)) at h
  rw [integral_mul_const] at h
  rw [Real.exp_add]
  exact h.trans_eq (by ring)

/-- A curvature source under the same actual current Haar law can pay all
outgoing radius defects. The trial is independent of the integration
variable and can be anywhere in the full region. -/
theorem current_sourced_trial_le_curvature_marked_partition (n j : ℕ) {s ε β t : ℝ} (hs : 1≤s)
    (hβ : 0≤β) (hwidth : 4*β≤s) (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate)
    (hε : 0<ε) (hε₁ : ε≤1) (hlarge : ((2:ℝ)^30/ε)^2≤s)
    (A : C(OldField n,ℝ)) (hA : ∀x,0<A x) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n)) (ξ : RootConfig n) (w : D→SU2) :
    let F := regionalSource n j s β t A V T D ξ
    let a (u : D→SU2) := outgoingCurvature n D (rootedSection n V (Function.updateFinset ξ D u))
    F w*Thermal.laplace (s/48)^D.card≤
      (2:ℝ)^(808*D.card)*Real.exp (D.card:ℝ)*(∫u : D→SU2,F u*Real.exp (ε*s*a u)) := by
  intro F a
  let m : C(D→SU2,ℝ) := ⟨fun u=>ε*s*a u, continuous_const.mul
    ((continuous_outgoingCurvature n D).comp ((continuous_rootedSection n V).comp
      (WilsonPinnedIntegral.continuous_updateFinset ξ D)))⟩
  apply current_sourced_trial_partition_with n j hs hβ hwidth ht htmax A hA V T D ξ w m
  intro u
  let u' : D→SU2 := fun i=>reflect (w i) (u i)
  let W := Function.updateFinset ξ D w
  have h (v : D→SU2) := outgoingDefectRoots_thermal_charge n D V (Function.updateFinset ξ D v) W
    hs hε hε₁ hlarge
  have hD (v : D→SU2) := distanceCost_update D ξ v w
  have hU := h u
  have hU' := h u'
  change _≤ε*s*a u+s*distanceCost (Function.updateFinset ξ D u) W at hU
  change _≤ε*s*a u'+s*distanceCost (Function.updateFinset ξ D u') W at hU'
  rw [hD u] at hU
  rw [hD u'] at hU'
  have hre : distanceCost u' w=distanceCost u w := distanceCost_reflect u w
  rw [hre] at hU'
  change _≤(ε*s*a u+ε*s*a u')/2+s*distanceCost u w
  linarith only [hU,hU']


/-- The uniform denominator bound for the actual constant-width Wilson
prefix at a thermally regular trial on the touched plaquettes. -/
theorem wilson_current_trial_partition_lower (n h j : ℕ) {β₀ β t ε p : ℝ}
    (hβ : 1≤β) (hβ₀ : β≤β₀) (hwindow : β₀/2≤β)
    (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate)
    (hε : 0<ε) (hε₁ : ε≤1) (hlarge : ((2:ℝ)^30/ε)^2≤4*β₀)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (D : Finset (RootIndex n)) (ξ : RootConfig n) (w : D→SU2)
    (htrial : ∀q∈outgoingPlaquettes n D,
      β*potential (holonomy (fun i=>rootedSection n V
        (Function.updateFinset ξ D w) (linkAt q i)))≤p^2/2) :
    let F := regionalSource n j (4*β₀) β t (wilsonPrefix n h β₀) V T D ξ
    F w*Thermal.laplace (β₀/12)^D.card≤
      Real.exp ((808*Real.log 2+1+2048*ε*p^2)*(D.card:ℝ))*(∫u : D→SU2,F u) := by
  intro F
  let U := rootedSection n V (Function.updateFinset ξ D w)
  let a := outgoingCurvature n D U
  let s := 4*β₀
  have hs : 1≤s := by unfold s; linarith only [hβ,hβ₀]
  have hβn : 0≤β := zero_le_one.trans hβ
  have hbound := current_sourced_trial_le_unmarked_partition n j (s:=s) hs hβn
    (by unfold s; linarith only [hβ₀]) ht htmax hε hε₁ hlarge _ (wilsonPrefix_pos n h β₀)
    V T D ξ w
  have hsum : β*a≤256*p^2*(D.card:ℝ) := by
    unfold a outgoingCurvature
    rw [mul_sum]
    calc
      _≤∑_q∈outgoingPlaquettes n D,p^2/2 := sum_le_sum htrial
      _=(p^2/2)*((outgoingPlaquettes n D).card:ℝ) := by simp only [sum_const,nsmul_eq_mul,mul_comm]
      _≤_ := by
        have hc : ((outgoingPlaquettes n D).card:ℝ)≤512*(D.card:ℝ) := by
          exact_mod_cast outgoingPlaquettes_card n D
        have hh := mul_le_mul_of_nonneg_left hc (by positivity : 0≤p^2/2)
        linarith only [hh]
  have ha : 0≤a := outgoingCurvature_nonneg n D U
  have hpay : ε*s*a≤(2048*ε*p^2)*(D.card:ℝ) := by
    have hsb : s≤8*β := by unfold s; linarith only [hwindow]
    have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsb ha) hε.le
    have hh := mul_le_mul_of_nonneg_left hsum (show 0≤8*ε by positivity)
    nlinarith only [hb,hh]
  have hwidth' : s/48=β₀/12 := by unfold s; ring
  change F w*Thermal.laplace (s/48)^D.card≤
    (2:ℝ)^(808*D.card)*Real.exp ((D.card:ℝ)+ε*s*a)*(∫u : D→SU2,F u) at hbound
  rw [hwidth'] at hbound
  apply hbound.trans
  have hI : 0≤∫u : D→SU2,F u := integral_nonneg
    (fun u=>(regionalSource_pos n j s β t _ (wilsonPrefix_pos n h β₀) V T D ξ u).le)
  apply mul_le_mul_of_nonneg_right _ hI
  have hpow : (2:ℝ)^(808*D.card)=Real.exp (((808*D.card:ℕ):ℝ)*Real.log 2) := by
    nth_rw 1 [←Real.exp_log (by norm_num : (0:ℝ)<2)]
    rw [←Real.exp_nat_mul]
  rw [hpow,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  linarith only [hpay]

/-- The interpolation width is applicable whenever the trial is regular
on the outgoing plaquette neighborhoods. Remote plaquettes are unrestricted. -/
theorem outgoingAnnulus_of_local_trial_action (n : ℕ) (V : Field n)
    (D : Finset (RootIndex n)) (ξ : RootConfig n) (w : D→SU2)
    (htrial : ∀q∈outgoingPlaquettes n D,
      potential (holonomy (fun i=>rootedSection n V
        (Function.updateFinset ξ D w) (linkAt q i)))≤1/262144) :
    outgoingAnnulus n V D ξ w := by
  intro l hl
  let U := rootedSection n V (Function.updateFinset ξ D w)
  have hlmem := (mem_outgoingRows n D l).mpr hl
  have hsub : meanCurvatureNeighborhood l⊆outgoingPlaquettes n D := by
    intro q hq
    exact mem_biUnion.mpr ⟨l,hlmem,hq⟩
  have hlocal : (∑q∈meanCurvatureNeighborhood l,potential (holonomy (fun i=>U (linkAt q i))))≤
      256*(1/262144:ℝ) := by
    have h := sum_le_sum (s:=meanCurvatureNeighborhood l) (fun q hq=>htrial q (hsub hq))
    have hc : ((meanCurvatureNeighborhood l).card:ℝ)≤256 := by
      exact_mod_cast SU2WilsonAveragedFiniteEnergy.card_meanCurvatureNeighborhood_le l
    simp only [sum_const,nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have he := SU2WilsonAveragedFiniteEnergy.meanDefect_local_curvature_le U l
  have hm := SU2WilsonAveragedNormalizer.norm_defect_le_meanDefect U l
  change (3/4:ℝ)≤‖mean U l‖
  linarith only [hlocal,he,hm]


set_option maxHeartbeats 1900000 in
private theorem core_laplace_charge (n : ℕ) {s ε : ℝ} (hs : 1≤s)
    (hε : 0<ε) (hε₁ : ε≤1) (hlarge : ((2:ℝ)^30/ε)^2≤s)
    (V : Field n) (D : Finset (RootIndex n)) (p : Exterior n) (w : D→SU2)
    (hw : ∀u,coreFiber n D (jointKernel n s V) p u≤coreFiber n D (jointKernel n s V) p w)
    (P₀ : ℝ) (hP₀ : 0<P₀) (F : C(D→SU2,ℝ)) (hF : ∀u,0<F u)
    (hshift : ∀u,Real.log P₀-Real.log (coreFiber n D (jointKernel n s V) p w)≤
      Real.log (F u)+s*distanceCost u w) :
    let U (u : D→SU2) := rootedSection n V (Function.updateFinset p.2 D u)
    P₀*Thermal.laplace (s/48)^D.card≤(2:ℝ)^(808*D.card)*Real.exp (D.card:ℝ)*
      ∫u : D→SU2,coreFiber n D (jointKernel n s V) p u*F u*
        Real.exp (ε*s*outgoingCurvature n D (U u)) := by
  let f := coreFiber n D (jointKernel n s V) p
  let Q (u : D→SU2) := Function.updateFinset p.2 D u
  let A (u : D→SU2) := outgoingCurvature n D (rootedSection n V (Q u))
  let R := outgoingDefectRoots n D (rootedSection n V (Q w))
  have hR : R⊆D := outgoingDefectRoots_subset n D _
  let P := 8*Real.log (s+1)*(R.card:ℝ)
  let J (i : D) := outgoingPrecision s R i.1
  let a (u : D→SU2) := ∑i : D,J i*potential (u i*(w i)⁻¹)
  let Y : C(D→SU2,ℝ) := ⟨fun u=>f u*F u*Real.exp (ε*s*A u),by
    have hA : Continuous A := (continuous_outgoingCurvature n D).comp
      ((continuous_rootedSection n V).comp (WilsonPinnedIntegral.continuous_updateFinset p.2 D))
    fun_prop⟩
  have hs₀ : 0<s := zero_lt_one.trans_le hs
  have hY (u : D→SU2) : P₀*Real.exp (P-(R.card:ℝ))*Real.exp (-a u)≤Y u := by
    have hL := mixed_core_lower_log n hs₀.le V D R hR p u w hw
      (outgoingDefectRoots_annular n D (rootedSection n V (Q w)))
    have hPeak := hshift u
    have hCharge := outgoingDefectRoots_thermal_charge n D V (Q u) (Q w) hs hε hε₁ hlarge
    rw [show distanceCost (Q u) (Q w)=distanceCost u w from distanceCost_update D p.2 u w] at hCharge
    have hJ : a u=(∑i : D,(if i.1∈R then 2*s^2 else jointPeakScale s)*potential (u i*(w i)⁻¹))+
        2*s*distanceCost u w := by
      simp only [a,J,outgoingPrecision,add_mul,sum_add_distrib,distanceCost,mul_sum]
    have hf : 0<f u := jointKernel_pos n s V _
    change Real.log (f w)-(R.card:ℝ)-_≤Real.log (f u) at hL
    change Real.log P₀-Real.log (f w)≤_ at hPeak
    change P≤ε*s*A u+s*distanceCost u w at hCharge
    have h := Real.exp_le_exp.mpr (show Real.log P₀+(P-(R.card:ℝ))+(-a u)≤
        Real.log (f u)+Real.log (F u)+ε*s*A u from by linarith only [hL,hPeak,hCharge,hJ])
    simpa only [Real.exp_add,Real.exp_log hP₀,Real.exp_log hf,Real.exp_log (hF u),Y,ContinuousMap.coe_mk] using h
  have hi := integral_mono (μ:=(volume : Measure (D→SU2)))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (show Continuous
      (fun u : D→SU2=>P₀*Real.exp (P-(R.card:ℝ))*Real.exp (-a u)) by
        unfold a
        apply continuous_const.mul
        apply Real.continuous_exp.comp
        apply Continuous.neg
        apply continuous_finsetSum
        intro i _
        exact continuous_const.mul (potential.continuous.comp ((continuous_apply i).mul continuous_const))))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume Y.continuous) hY
  rw [integral_const_mul,show (∫u : D→SU2,Real.exp (-a u))=∏i : D,Thermal.laplace (J i) from
    integral_weighted_core J w] at hi
  have hcomp := weighted_laplace_comparison hs n D R hR
  change _≤(2:ℝ)^(808*D.card)*Real.exp P*∏i : D,Thermal.laplace (J i) at hcomp
  have hcount : (R.card:ℝ)≤D.card := by exact_mod_cast Finset.card_le_card hR
  have hY₀ : 0≤∫u : D→SU2,Y u := integral_nonneg (fun u=>mul_nonneg
    (mul_nonneg (jointKernel_pos n s V (p.1,Q u)).le (hF u).le) (Real.exp_pos _).le)
  let C := (2:ℝ)^(808*D.card)
  change P₀*Thermal.laplace (s/48)^D.card≤C*Real.exp (D.card:ℝ)*(∫u : D→SU2,Y u)
  calc
    _≤P₀*(C*Real.exp P*∏i : D,Thermal.laplace (J i)) := mul_le_mul_of_nonneg_left hcomp hP₀.le
    _=C*Real.exp (R.card:ℝ)*((P₀*Real.exp (P-(R.card:ℝ)))*∏i : D,Thermal.laplace (J i)) := by
      have he : Real.exp (R.card:ℝ)*Real.exp (P-(R.card:ℝ))=Real.exp P := by
        rw [←Real.exp_add]
        congr 1
        ring
      rw [←he]
      ring
    _≤C*Real.exp (R.card:ℝ)*(∫u : D→SU2,Y u) := mul_le_mul_of_nonneg_left hi (by positivity)
    _≤_ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcount) (by positivity)) hY₀

/-- The curvature tilt pays every outgoing radius defect. The core
integration uses the same rooted Haar coordinates and normalized kernels. -/
theorem source_peak_le_curvature_marked_partition (n j : ℕ) {s β t ε : ℝ} (hs : 1≤s)
    (hε : 0<ε) (hε₁ : ε≤1) (hlarge : ((2:ℝ)^30/ε)^2≤s)
    (hβ : 0≤β) (hwidth : 4*β≤s) (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (p : Exterior n) (hX : ∀i∈D,(3/4:ℝ)≤‖mean p.1 (rootLink n i)‖) (z : D→SU2)
    (hz : ∀u,coreFiber n D (jointSource n j s β t V T) p u≤
      coreFiber n D (jointSource n j s β t V T) p z) :
    let U (u : D→SU2) := rootedSection n V (Function.updateFinset p.2 D u)
    coreFiber n D (jointSource n j s β t V T) p z*Thermal.laplace (s/48)^D.card≤
      (2:ℝ)^(808*D.card)*Real.exp (D.card:ℝ)*
        ∫u : D→SU2,coreFiber n D (jointSource n j s β (2*t) V T) p u*
          Real.exp (ε*s*outgoingCurvature n D (U u)) := by
  let f := coreFiber n D (jointKernel n s V) p
  let g := coreFiber n D (jointSource n j s β t V T) p
  let Q (u : D→SU2) := Function.updateFinset p.2 D u
  let F : C(D→SU2,ℝ) := ⟨fun u=>Real.exp ((2*t)*β*sourceValue n j V T (Q u)),by
    have h : Continuous (fun u=>sourceValue n j V T (Q u)) :=
      (continuous_integerEnergy j T).comp ((continuous_rootedSection n V).comp
        (WilsonPinnedIntegral.continuous_updateFinset p.2 D))
    fun_prop⟩
  obtain ⟨w,_,hw₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.continuousOn
  have hw (u : D→SU2) : f u≤f w := hw₀ (Set.mem_univ u)
  have hshift (u : D→SU2) : Real.log (g z)-Real.log (f w)≤Real.log (F u)+s*distanceCost u w := by
    have h := core_peak_shift_at n j (zero_lt_one.trans_le hs) hβ hwidth ht htmax V T D p hX u w z hw hz
    change _≤Real.log (Real.exp ((2*t)*β*sourceValue n j V T (Q u)))+_
    rwa [Real.log_exp]
  exact core_laplace_charge n hs hε hε₁ hlarge V D p w hw (g z)
    (jointSource_pos n j s β t V T _) F (fun _=>Real.exp_pos _) hshift

set_option maxHeartbeats 1600000 in
/-- Minimum-adjusted source entropy with the exact residual curvature
moment under the unsourced core law. Outgoing zeros are allowed. -/
theorem conditional_source_entropy_with_outgoing_curvature (n j : ℕ) {s β t ε : ℝ} (hs : 1≤s)
    (hε : 0<ε) (hε₁ : ε≤1) (hlarge : ((2:ℝ)^30/ε)^2≤s)
    (hβ : 0≤β) (hwidth : 4*β≤s) (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (p : Exterior n) (hX : ∀i∈D,(3/4:ℝ)≤‖mean p.1 (rootLink n i)‖) :
    let F := jointKernel n s V
    let G := jointSource n j s β t V T
    let Z₀ := ∫u : D→SU2,coreFiber n D F p u
    let A (u : D→SU2) := outgoingCurvature n D (rootedSection n V (Function.updateFinset p.2 D u))
    Real.log (∫u : D→SU2,coreFiber n D G p u)-Real.log Z₀-
      (Real.log (corePeak n D G p)-Real.log (corePeak n D F p))≤
      (808*Real.log 2+1)*(D.card:ℝ)+
        (Real.log (∫u : D→SU2,coreFiber n D F p u*Real.exp (ε*s*A u))-Real.log Z₀) := by
  let F := jointKernel n s V
  let G := jointSource n j s β t V T
  let f := coreFiber n D F p
  let g := coreFiber n D G p
  let A (u : D→SU2) := outgoingCurvature n D (rootedSection n V (Function.updateFinset p.2 D u))
  let M : C(D→SU2,ℝ) := ⟨fun u=>f u*Real.exp (ε*s*A u),by
    have hA : Continuous A := (continuous_outgoingCurvature n D).comp
      ((continuous_rootedSection n V).comp (WilsonPinnedIntegral.continuous_updateFinset p.2 D))
    fun_prop⟩
  have hs₀ : 0<s := zero_lt_one.trans_le hs
  have hf (u : D→SU2) : 0<f u := jointKernel_pos n s V _
  have hg (u : D→SU2) : 0<g u := jointSource_pos n j s β t V T _
  obtain ⟨w,_,hw₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.continuousOn
  obtain ⟨z,_,hz₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty g.continuous.continuousOn
  have hw (u : D→SU2) : f u≤f w := hw₀ (Set.mem_univ u)
  have hz (u : D→SU2) : g u≤g z := hz₀ (Set.mem_univ u)
  have hlo := core_laplace_charge n hs hε hε₁ hlarge V D p w hw (f w) (hf w) 1
    (fun _=>by simp) (fun u=>by
      change Real.log (f w)-Real.log (f w)≤Real.log (1:ℝ)+s*distanceCost u w
      simpa only [Real.log_one,sub_self,zero_add] using
        mul_nonneg hs₀.le (distanceCost_nonneg u w))
  simp only [ContinuousMap.one_apply,mul_one] at hlo
  change f w*Thermal.laplace (s/48)^D.card≤(2:ℝ)^(808*D.card)*Real.exp (D.card:ℝ)*(∫u,M u) at hlo
  have hcap := sourced_core_cap n j hs₀ hβ hwidth ht htmax V T D p hX z hz
  have hhi := WilsonGeneratedPeak.haar_cap_upper g (s/48) (g z) z (fun u=>
    (hcap u).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith only [mul_nonneg hs₀.le (distanceCost_nonneg u z)])) (hg z).le))
  rw [Fintype.card_coe] at hhi
  have hZt := WilsonBlockElimination.partition_pos volume g hg
  have hZM := WilsonBlockElimination.partition_pos volume M (fun u=>mul_pos (hf u) (Real.exp_pos _))
  have hc : 0<(2:ℝ)^(808*D.card) := by positivity
  have hl : 0<Thermal.laplace (s/48)^D.card := pow_pos (Thermal.laplace_pos _) _
  have hh := Real.log_le_log hZt hhi
  rw [Real.log_mul (hg z).ne' hl.ne'] at hh
  have hlower := Real.log_le_log (mul_pos (hf w) hl) hlo
  rw [Real.log_mul (hf w).ne' hl.ne',Real.log_mul (mul_pos hc (Real.exp_pos _)).ne' hZM.ne',
    Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_pow] at hlower
  simp only [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at hh hlower
  dsimp only
  rw [coreFiber_maximum_eq n D F (jointKernel_pos n s V) p w hw,
    coreFiber_maximum_eq n D G (jointSource_pos n j s β t V T) p z hz]
  change Real.log (∫u,g u)-_-(Real.log (g z)-Real.log (f w))≤_+
    (Real.log (∫u,M u)-_)
  linarith only [hh,hlower]

/-- On the fixed retained field, the exact physical bad mask pays its
center-action debit. All outgoing means, including zero, are covered. -/
theorem conditional_bad_partition_le_with_outgoing_curvature (n j : ℕ) {s β t θ ε : ℝ} (hs : 1≤s)
    (hε : 0<ε) (hε₁ : ε≤1) (hlarge : ((2:ℝ)^30/ε)^2≤s)
    (hβ : 0≤β) (hwidth : 4*β≤s) (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate)
    (hθ : 0<θ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (D : Finset (RootIndex n)) (B : Finset (Site 4 (doubleIndex n)))
    (p : Exterior n) (hX : ∀i∈D,(3/4:ℝ)≤‖mean p.1 (rootLink n i)‖) (z : D→SU2)
    (hz : ∀u,coreFiber n D (jointSource n j s β t V T) p u≤coreFiber n D (jointSource n j s β t V T) p z) :
    let U (u : D→SU2) := rootedSection n V (Function.updateFinset p.2 D u)
    let g := coreFiber n D (jointSource n j s β t V T) p
    let r := θ^2/384*(B.card:ℝ)-selectedAction B (U z)/24
    (∫u : D→SU2,badMask θ B (U u)*g u)≤
      (2:ℝ)^(808*D.card)*Real.exp (D.card:ℝ)*Real.exp (-(s/48)*r)*
        ∫u : D→SU2,coreFiber n D (jointSource n j s β (2*t) V T) p u*
          Real.exp (ε*s*outgoingCurvature n D (U u)) := by
  have h := marked_core_cap_integral n j (zero_lt_one.trans_le hs) hβ hwidth ht htmax hθ V T D B p hX z hz
  have h₂ := source_peak_le_curvature_marked_partition n j hs hε hε₁ hlarge hβ hwidth ht htmax V T D p hX z hz
  dsimp only at h h₂ ⊢
  let L := Real.exp (-(s/48)*(θ^2/384*(B.card:ℝ)-
    selectedAction B (rootedSection n V (Function.updateFinset p.2 D z))/24))
  have h₂' := mul_le_mul_of_nonneg_left h₂ (show 0≤L from (Real.exp_pos _).le)
  change _≤L*_*_ at h
  calc
    _≤_ := h
    _≤_ := by
      rw [mul_assoc]
      exact h₂'.trans_eq (by ring)

/-- The outgoing-curvature comparison after integrating an arbitrary
actual Wilson prefix at fixed retained field. The exterior factor is
shared by the two integrals. -/
theorem wilson_joint_bad_source_le_with_outgoing_curvature (n h j : ℕ) {β₀ β t θ ε : ℝ}
    (hβ₀ : 1≤4*β₀) (hε : 0<ε) (hε₁ : ε≤1) (hlarge : ((2:ℝ)^30/ε)^2≤4*β₀)
    (hβ : 0≤β) (hβmax : β≤β₀) (ht : 0≤t) (htmax : t≤WilsonKineticResponse.sourceRate) (hθ : 0<θ)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (B : Finset (Site 4 (doubleIndex n)))
    (cutoff : C(Exterior n,ℝ)) (hcutoff : ∀p,0≤cutoff p)
    (hlocal : ∀X,WilsonLocalResponse.DependsOn Dᶜ (cutoff.curry X))
    (hincoming : ∀p,0<cutoff p→∀i∈D,(3/4:ℝ)≤‖mean p.1 (rootLink n i)‖)
    (hcenter : ∀p,0<cutoff p→
      ∃z : D→SU2,
        (∀u,coreFiber n D (jointSource n j (4*β₀) β t V T) p u≤
          coreFiber n D (jointSource n j (4*β₀) β t V T) p z) ∧
        selectedAction B (rootedSection n V (Function.updateFinset p.2 D z))≤θ^2/32*(B.card:ℝ)) :
    let s := 4*β₀
    let A := wilsonPrefix n h β₀
    let G := jointSource n j s β t V T
    let G₂ := jointSource n j s β (2*t) V T
    (∫X,A X*(∫u,cutoff (X,u)*(badMask θ B (rootedSection n V u)*G (X,u))))≤
      (2:ℝ)^(808*D.card)*Real.exp (D.card:ℝ)*Real.exp (-(s*θ^2/36864)*(B.card:ℝ))*
        (∫X,A X*(∫u,cutoff (X,u)*(G₂ (X,u)*
          Real.exp (ε*s*outgoingCurvature n D (rootedSection n V u))))) := by
  let s := 4*β₀
  let A := wilsonPrefix n h β₀
  let G := jointSource n j s β t V T
  let G₂ := jointSource n j s β (2*t) V T
  let c := (2:ℝ)^(808*D.card)*Real.exp (D.card:ℝ)*Real.exp (-(s*θ^2/36864)*(B.card:ℝ))
  let M : C(Exterior n,ℝ) := ⟨fun p=>badMask θ B (rootedSection n V p.2),by
    unfold badMask
    exact continuous_finsetProd _ (fun x _=>continuous_const.sub ((continuous_cellGood θ x).comp
      ((continuous_rootedSection n V).comp continuous_snd)))⟩
  let Q : C(Exterior n,ℝ) := ⟨fun p=>Real.exp (ε*s*outgoingCurvature n D (rootedSection n V p.2)),by
    have hc : Continuous (fun p : Exterior n=>outgoingCurvature n D (rootedSection n V p.2)) :=
      (continuous_outgoingCurvature n D).comp ((continuous_rootedSection n V).comp continuous_snd)
    fun_prop⟩
  have h₀ : ∀X,WilsonLocalResponse.DependsOn Dᶜ ((1 : C(Exterior n,ℝ)).curry X) := fun _ _ _ _=>rfl
  have hh := joint_source_le_of_core_bound n D (G₂*Q) (M*G) 1 c A
    (fun X=>(wilsonPrefix_pos n h β₀ X).le) cutoff hcutoff hlocal h₀
    (fun p hp=>by
      obtain ⟨z,hz,hreg⟩ := hcenter p hp
      have hwidth : 4*β≤s := by dsimp only [s]; linarith only [hβmax]
      have hi := conditional_bad_partition_le_with_outgoing_curvature n j hβ₀ hε hε₁ hlarge hβ hwidth
        ht htmax hθ V T D B p (hincoming p hp) z hz
      dsimp only at hi
      let r := θ^2/384*(B.card:ℝ)-selectedAction B (rootedSection n V (Function.updateFinset p.2 D z))/24
      have hr : θ^2*(B.card:ℝ)/768≤r := by dsimp only [r]; linarith only [hreg]
      have hL : Real.exp (-(s/48)*r)≤Real.exp (-(s*θ^2/36864)*(B.card:ℝ)) := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left hr (by linarith only [hβ₀] : 0≤s)
        nlinarith only [h]
      have hI : 0≤∫u : D→SU2,coreFiber n D (G₂*Q) p u := integral_nonneg (fun u=>mul_nonneg
        (jointSource_pos n j s β (2*t) V T (p.1,Function.updateFinset p.2 D u)).le (Real.exp_pos _).le)
      simp only [ContinuousMap.one_apply,mul_one]
      change (∫u : D→SU2,coreFiber n D (M*G) p u)≤_ at hi
      exact hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity)) hI))
  simpa only [M,Q,ContinuousMap.coe_mk,ContinuousMap.mul_apply,ContinuousMap.one_apply,mul_one] using hh

open WilsonKineticReference (wilsonReserve wilsonReserve_pos)
open WilsonKineticResponse (sourceRate sourceRate_pos)

lemma outgoingCurvature_le_integerEnergy (n j : ℕ) (D : Finset (RootIndex n))
    (U : Field (doubleIndex n)) :
    wilsonReserve*outgoingCurvature n D U ≤ integerEnergy j (outgoingPlaquettes n D) U := by
  rw [outgoingCurvature,mul_sum]
  exact sum_le_sum (fun p _=>integerEnergyTerm_lower j U p)

/-- The extra local curvature tilt fits the existing frozen source on
an explicit support enlargement in the comparable-coupling window. -/
theorem outgoing_curvature_source_budget (n j : ℕ) {s β t ε : ℝ}
    (hβ : 0≤β) (hsβ : s≤8*β) (htmax : 4*t≤sourceRate)
    (hε : 0≤ε) (hεmax : 16*ε≤sourceRate*wilsonReserve)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n)) (U : Field (doubleIndex n)) :
    (2*t)*β*integerEnergy j T U+ε*s*outgoingCurvature n D U≤
      sourceRate*β*integerEnergy j (T ∪ outgoingPlaquettes n D) U := by
  let J := T ∪ outgoingPlaquettes n D
  have hE := integerEnergy_nonneg j T U
  have hC := outgoingCurvature_nonneg n D U
  have h₁ := mul_le_mul_of_nonneg_right (show 2*t≤sourceRate/2 by linarith only [htmax])
    (mul_nonneg hβ hE)
  have h₂ : ε*s≤(sourceRate/2)*β*wilsonReserve := by
    have hh := mul_le_mul_of_nonneg_left hsβ hε
    have he := mul_le_mul_of_nonneg_right hεmax hβ
    nlinarith only [hh,he]
  have h₃ := mul_le_mul_of_nonneg_right h₂ hC
  have hcoef : 0≤(sourceRate/2)*β := mul_nonneg (div_nonneg sourceRate_pos.le (by norm_num)) hβ
  have h₄ := mul_le_mul_of_nonneg_left (outgoingCurvature_le_integerEnergy n j D U) hcoef
  have h₅ := mul_le_mul_of_nonneg_left (integerEnergy_mono j (show T⊆J from subset_union_left) U) hcoef
  have h₆ := mul_le_mul_of_nonneg_left (integerEnergy_mono j
    (show outgoingPlaquettes n D⊆J from subset_union_right) U) hcoef
  change _≤sourceRate*β*integerEnergy j J U
  nlinarith only [h₁,h₃,h₄,h₅,h₆]

/-- Physical plaquettes in the older field incident to the path stencils
of the incoming rows varied by the core. -/
def incomingPlaquettes (n : ℕ) (D : Finset (RootIndex n)) :
    Finset (Plaquette 4 (doubleIndex (doubleIndex n))) :=
  (D.image (rootLink n)).biUnion meanCurvatureNeighborhood

lemma incomingPlaquettes_card (n : ℕ) (D : Finset (RootIndex n)) :
    (incomingPlaquettes n D).card≤256*D.card :=
  (card_meanCurvatureUnion_le (D.image (rootLink n))).trans
    (Nat.mul_le_mul_left _ card_image_le)

def incomingCurvature (n : ℕ) (D : Finset (RootIndex n)) (X : OldField n) : ℝ :=
  ∑p∈incomingPlaquettes n D,potential (holonomy (fun i=>X (linkAt p i)))

lemma incomingCurvature_nonneg (n : ℕ) (D : Finset (RootIndex n)) (X : OldField n) :
    0 ≤ incomingCurvature n D X := sum_nonneg (fun _ _=>(potential_bounds _).1)

@[fun_prop] lemma continuous_incomingCurvature (n : ℕ) (D : Finset (RootIndex n)) :
    Continuous (incomingCurvature n D) := by
  unfold incomingCurvature
  apply continuous_finsetSum
  intro p _
  exact potential.continuous.comp (by unfold holonomy; fun_prop)

private def incomingDefectRoots (n : ℕ) (D : Finset (RootIndex n)) (X : OldField n) :
    Finset (RootIndex n) := D.filter (fun i=>‖mean X (rootLink n i)‖<(3/4:ℝ))

private lemma incomingDefectRoots_card_le (n : ℕ) (D : Finset (RootIndex n)) (X : OldField n) :
    ((incomingDefectRoots n D X).card:ℝ)≤2^20*incomingCurvature n D X := by
  let R := incomingDefectRoots n D X
  let a (l : Link 4 (doubleIndex n)) := 1-‖mean X l‖
  have ha (l : Link 4 (doubleIndex n)) : 0≤a l := sub_nonneg.mpr (norm_mean_le X l)
  have hcount : (∑i∈R,(1/4:ℝ))≤∑i∈R,a (rootLink n i) := by
    apply sum_le_sum
    intro i hi
    have h := (mem_filter.mp hi).2
    dsimp only [a]
    linarith only [h]
  rw [sum_const,nsmul_eq_mul,←sum_image (fun _ _ _ _ h=>
    SU2WilsonAveragedRegional.rootLink_injective n h)] at hcount
  have hsum : (∑l∈R.image (rootLink n),a l)≤∑l∈D.image (rootLink n),a l :=
    sum_le_sum_of_subset_of_nonneg (image_subset_image (filter_subset _ _)) (fun l _ _=>ha l)
  have henergy : (∑l∈D.image (rootLink n),a l)≤262144*incomingCurvature n D X :=
    (sum_le_sum (fun l _=>SU2WilsonAveragedNormalizer.norm_defect_le_meanDefect X l)).trans
      (meanDefect_set_curvature_le X _)
  change (R.card:ℝ)≤_
  nlinarith only [hcount,hsum,henergy]

private lemma core_integral_disjoint (n : ℕ) (R H : Finset (RootIndex n))
    (hRH : Disjoint R H) (F : C(Exterior n,ℝ)) (p : Exterior n) :
    (∫u : (↑(R∪H)→SU2),coreFiber n (R∪H) F p u)=
      ∫b : R→SU2,∫u : H→SU2,coreFiber n H F (p.1,Function.updateFinset p.2 R b) u := by
  let e := MeasurableEquiv.piFinsetUnion (fun _ : RootIndex n=>SU2) hRH
  have hm := volume_preserving_piFinsetUnion (fun _ : RootIndex n=>SU2) hRH
  have he (q : (R→SU2)×(H→SU2)) :
      Function.updateFinset p.2 (R∪H) (e q)=
        Function.updateFinset (Function.updateFinset p.2 R q.1) H q.2 := by
    funext i
    by_cases hi : i∈H
    · have hu : i∈R∪H := mem_union_right R hi
      simp only [Function.updateFinset,dite_eq_left hi,dite_eq_left hu]
      change Equiv.piFinsetUnion (fun _ : RootIndex n=>SU2) hRH (q.1,q.2) ⟨i,hu⟩=q.2 ⟨i,hi⟩
      exact Equiv.piFinsetUnion_right _ hRH hi hu
    · by_cases hr : i∈R
      · have hu : i∈R∪H := mem_union_left H hr
        simp only [Function.updateFinset,dite_eq_right hi,dite_eq_left hr,dite_eq_left hu]
        change Equiv.piFinsetUnion (fun _ : RootIndex n=>SU2) hRH (q.1,q.2) ⟨i,hu⟩=q.1 ⟨i,hr⟩
        exact Equiv.piFinsetUnion_left _ hRH hr hu
      · have hu : i∉R∪H := fun h=>(mem_union.mp h).elim hr hi
        simp only [Function.updateFinset,dite_eq_right hi,dite_eq_right hr,dite_eq_right hu]
  let f (q : (R→SU2)×(H→SU2)) : ℝ :=
    F (p.1,Function.updateFinset (Function.updateFinset p.2 R q.1) H q.2)
  have hf : Continuous f := by
    apply F.continuous.comp (continuous_const.prodMk ?_)
    apply continuous_pi
    intro i
    by_cases hi : i∈H
    · simp only [Function.updateFinset,dite_eq_left hi]
      exact (continuous_apply _).comp continuous_snd
    · by_cases hr : i∈R
      · simp only [Function.updateFinset,dite_eq_right hi,dite_eq_left hr]
        exact (continuous_apply _).comp continuous_fst
      · simp only [Function.updateFinset,dite_eq_right hi,dite_eq_right hr]
        exact continuous_const
  rw [←hm.integral_comp' (coreFiber n (R∪H) F p)]
  have hfun : (fun q=>coreFiber n (R∪H) F p (e q))=f := by
    funext q
    change F (p.1,Function.updateFinset p.2 (R∪H) (e q))=f q
    rw [he]
  change (∫q,coreFiber n (R∪H) F p (e q) ∂(volume.prod volume))=_
  rw [hfun,integral_prod f (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ hf)]
  rfl

private lemma core_cap_away_from_incoming_defects (n j : ℕ) {s β t : ℝ} (hs : 0<s)
    (hβ : 0≤β) (hwidth : 4*β≤s) (ht : 0≤t) (htmax : t≤sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (p : Exterior n) :
    let F := jointSource n j s β t V T
    (∫u : D→SU2,coreFiber n D F p u)≤corePeak n D F p*
      Thermal.laplace (s/48)^(D\incomingDefectRoots n D p.1).card := by
  let F := jointSource n j s β t V T
  let R := incomingDefectRoots n D p.1
  let H := D\R
  have hRD : R⊆D := filter_subset _ _
  have hRH : Disjoint R H := disjoint_sdiff
  have hU : R∪H=D := union_sdiff_of_subset hRD
  have hX (i : RootIndex n) (hi : i∈H) : (3/4:ℝ)≤‖mean p.1 (rootLink n i)‖ := by
    apply le_of_not_gt
    intro h
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
  have hcap (b : R→SU2) :
      (∫u : H→SU2,coreFiber n H F (p.1,Function.updateFinset p.2 R b) u)≤
        corePeak n D F p*Thermal.laplace (s/48)^H.card := by
    let q : Exterior n := (p.1,Function.updateFinset p.2 R b)
    let g := coreFiber n H F q
    obtain ⟨z,_,hz₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty g.continuous.continuousOn
    have hz (u : H→SU2) : g u≤g z := hz₀ (Set.mem_univ u)
    have hg (u : H→SU2) : 0<g u := jointSource_pos n j s β t V T _
    have henv := sourced_core_cap n j hs hβ hwidth ht htmax V T H q hX z hz
    have h := WilsonGeneratedPeak.haar_cap_upper g (s/48) (g z) z (fun u=>
      (henv u).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        nlinarith only [mul_nonneg hs.le (distanceCost_nonneg u z)])) (hg z).le))
    rw [Fintype.card_coe] at h
    have hm : g z≤corePeak n D F p := by
      let Z := Function.updateFinset q.2 H z
      have hZ (i : RootIndex n) (hi : i∉D) : Z i=p.2 i := by
        have hR : i∉R := fun h=>hi (hRD h)
        have hH : i∉H := fun h=>hi (mem_sdiff.mp h).1
        simp only [Z,q,Function.updateFinset,dite_eq_right hR,dite_eq_right hH]
      have he := update_eq_of_exterior n D p.2 Z hZ
      have hv := ContinuousMap.norm_coe_le_norm (coreFiber n D F p) (fun i=>Z i)
      change ‖F (p.1,Function.updateFinset p.2 D (fun i=>Z i))‖≤corePeak n D F p at hv
      rw [he,Real.norm_eq_abs,abs_of_pos (jointSource_pos n j s β t V T _)] at hv
      exact hv
    exact h.trans (mul_le_mul_of_nonneg_right hm (pow_nonneg (Thermal.laplace_pos _).le _))
  change (∫u : D→SU2,coreFiber n D F p u)≤_
  rw [←hU,core_integral_disjoint n R H hRH]
  rw [hU]
  let g := WilsonBlockElimination.marginal (volume : Measure (H→SU2))
    (show C((R→SU2)×(H→SU2),ℝ) from ⟨fun q=>coreFiber n H F
      (p.1,Function.updateFinset p.2 R q.1) q.2,by
        have hc : Continuous (fun b : R→SU2=>(p.1,Function.updateFinset p.2 R b)) :=
          continuous_const.prodMk (WilsonPinnedIntegral.continuous_updateFinset p.2 R)
        exact continuous_eval.comp
          (((coreFiber n H F).continuous.comp (hc.comp continuous_fst)).prodMk continuous_snd)⟩)
  have hh := integral_mono (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume g.continuous)
    (integrable_const (corePeak n D F p*Thermal.laplace (s/48)^H.card)) hcap
  change (∫b : R→SU2,g b)≤corePeak n D F p*Thermal.laplace (s/48)^H.card
  simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using hh

private lemma incoming_width_payment_of_cap (n : ℕ) (D : Finset (RootIndex n)) (X : OldField n)
    (s c q : ℝ) (hc : 0≤c) (haLow : Real.exp (-c)≤Thermal.laplace (s/48))
    (hcoeff : c*2^20≤q) :
    Thermal.laplace (s/48)^(D\incomingDefectRoots n D X).card≤
      Thermal.laplace (s/48)^D.card*Real.exp (q*incomingCurvature n D X) := by
  let R := incomingDefectRoots n D X
  let H := D\R
  let a := Thermal.laplace (s/48)
  have ha : 0<a := Thermal.laplace_pos _
  have hR : R⊆D := filter_subset _ _
  have hsum : H.card+R.card=D.card := by
    have hU : H∪R=D := union_comm H R ▸ union_sdiff_of_subset hR
    rw [←card_union_of_disjoint (show Disjoint H R from disjoint_sdiff.symm),hU]
  have hpay : c*(R.card:ℝ)≤q*incomingCurvature n D X :=
    (mul_le_mul_of_nonneg_left (incomingDefectRoots_card_le n D X) hc).trans (by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoeff (incomingCurvature_nonneg n D X))
  have he := pow_le_pow_left₀ (Real.exp_pos (-c)).le haLow R.card
  rw [←Real.exp_nat_mul,show (R.card:ℝ)*(-c)=-(c*(R.card:ℝ)) by ring] at he
  have hh := mul_le_mul_of_nonneg_left he (pow_nonneg ha.le H.card)
  rw [←pow_add,hsum] at hh
  have h₀ : a^H.card≤a^D.card*Real.exp (c*(R.card:ℝ)) := by
    have h := (le_div_iff₀ (Real.exp_pos (-(c*(R.card:ℝ))))).mpr hh
    rwa [div_eq_mul_inv,←Real.exp_neg,neg_neg] at h
  exact h₀.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpay) (pow_nonneg ha.le _))

private lemma incoming_width_payment (n : ℕ) (D : Finset (RootIndex n)) (X : OldField n)
    {s ε : ℝ} (hs : 1≤s) (hε : 0<ε) (hlarge : ((2:ℝ)^30/ε)^2≤s) :
    Thermal.laplace (s/48)^(D\incomingDefectRoots n D X).card≤
      Thermal.laplace (s/48)^D.card*Real.exp (ε*s*incomingCurvature n D X) := by
  let a := Thermal.laplace (s/48)
  let c := 2+16*Real.sqrt s
  have ha : 0<a := Thermal.laplace_pos _
  have haLow : Real.exp (-c)≤a := by
    have hs₀ : 0≤s := zero_le_one.trans hs
    have hc := SU2WilsonAveragedClassical.kernelCorrection_le_sqrt (s:=s/48) (by positivity)
    rw [SU2WilsonAveragedClassical.kernelCorrection_eq_neg_log_laplace] at hc
    have hr := Real.sqrt_le_sqrt (show s/48≤s by linarith only [hs₀])
    rw [←Real.exp_log ha]
    apply Real.exp_le_exp.mpr
    dsimp only [c,a]
    linarith only [hc,hr]
  have hcoeff : c*2^20≤ε*s := by
    have hs₀ : 0≤s := by linarith only [hs]
    have hroot : 1≤Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs
    have hbig : 2^30/ε≤Real.sqrt s := by
      have h := Real.sqrt_le_sqrt hlarge
      rwa [Real.sqrt_sq (by positivity)] at h
    have h1 := (div_le_iff₀ hε).mp hbig
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg s)
    have hsq := Real.sq_sqrt hs₀
    dsimp only [c]
    nlinarith only [hroot,h2,hsq]
  exact incoming_width_payment_of_cap n D X s c (ε*s) (by dsimp only [c]; positivity)
    haLow hcoeff

private lemma incoming_width_payment_log (n : ℕ) (D : Finset (RootIndex n)) (X : OldField n)
    {s : ℝ} (hs : 1≤s) :
    Thermal.laplace (s/48)^(D\incomingDefectRoots n D X).card≤
      Thermal.laplace (s/48)^D.card*Real.exp (widthDefectCharge s*incomingCurvature n D X) := by
  have hlog : (1:ℝ)/2≤Real.log (s+1) := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
    have h' := Real.log_le_log (show (0:ℝ)<2 by norm_num) (show 2≤s+1 by linarith)
    norm_num at h
    linarith only [h,h']
  have hc : -Real.log (Thermal.laplace (s/48))≤12*Real.log (s+1) := by
    rw [←SU2WilsonAveragedClassical.kernelCorrection_eq_neg_log_laplace]
    by_cases hb : 1≤s/48
    · have hr := SU2WilsonAveragedClassical.kernelCorrection_le_log hb
      have hle := Real.log_le_log (show 0<s/48 by linarith) (show s/48≤s+1 by linarith)
      linarith only [hr,hle,hlog]
    · have h := SU2WilsonAveragedClassical.laplace_lower (s/48) (by linarith)
      have hr := Real.log_le_log (Real.exp_pos _) h
      rw [Real.log_exp] at hr
      rw [SU2WilsonAveragedClassical.kernelCorrection_eq_neg_log_laplace]
      linarith only [hr,not_le.mp hb,hlog]
  have hcap : Real.exp (-(12*Real.log (s+1)))≤Thermal.laplace (s/48) := by
    rw [←Real.exp_log (Thermal.laplace_pos _)]
    exact Real.exp_le_exp.mpr (by linarith only [hc])
  apply incoming_width_payment_of_cap n D X s (12*Real.log (s+1)) (widthDefectCharge s)
    (by linarith only [hlog]) hcap
  unfold widthDefectCharge
  nlinarith only [hlog]

/-- The incoming curvature on the exact older neighborhood pays the
upper Haar width at every fixed older field, including zero means. -/
theorem core_log_curvature_partition_le_peak (n j : ℕ) {s β t : ℝ}
    (hs : 1≤s) (hβ : 0≤β) (hwidth : 4*β≤s) (ht : 0≤t) (htmax : t≤sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (p : Exterior n) :
    let F := jointSource n j s β t V T
    (∫u : D→SU2,coreFiber n D F p u*
      Real.exp (-(widthDefectCharge s*incomingCurvature n D p.1)))≤
      corePeak n D F p*Thermal.laplace (s/48)^D.card := by
  intro F
  let b := widthDefectCharge s*incomingCurvature n D p.1
  rw [integral_mul_const]
  change (∫u : D→SU2,coreFiber n D F p u)*Real.exp (-b)≤_
  have hcap := core_cap_away_from_incoming_defects n j (zero_lt_one.trans_le hs) hβ hwidth
    ht htmax V T D p
  have hp := corePeak_pos n D F (jointSource_pos n j s β t V T) p.1 p.2
  have hwidth' := incoming_width_payment_log n D p.1 hs
  have h := hcap.trans (mul_le_mul_of_nonneg_left hwidth' hp.le)
  have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (-b)).le
  change _≤(corePeak n D F p*(Thermal.laplace (s/48)^D.card*Real.exp b))*Real.exp (-b) at hh
  rwa [←mul_assoc (corePeak n D F p),mul_assoc,←Real.exp_add,
    add_neg_cancel,Real.exp_zero,mul_one] at hh

set_option maxHeartbeats 1800000 in
/-- The minimum-adjusted full-core source comparison without a radius
condition on either kernel. The two finite curvature marks are evaluated
on their respective physical fields. -/
theorem conditional_source_entropy_with_adjacent_curvature (n j : ℕ) {s β t ε : ℝ} (hs : 1≤s)
    (hε : 0<ε) (hε₁ : ε≤1) (hlarge : ((2:ℝ)^30/ε)^2≤s)
    (hβ : 0≤β) (hwidth : 4*β≤s) (ht : 0≤t) (htmax : t≤sourceRate)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (p : Exterior n) :
    let F := jointKernel n s V
    let G := jointSource n j s β t V T
    let Z₀ := ∫u : D→SU2,coreFiber n D F p u
    let Zₜ := ∫u : D→SU2,coreFiber n D G p u
    let A (u : D→SU2) := outgoingCurvature n D (rootedSection n V (Function.updateFinset p.2 D u))
    Real.log Zₜ-Real.log Z₀-(Real.log (corePeak n D G p)-Real.log (corePeak n D F p))≤
      (808*Real.log 2+1)*(D.card:ℝ)+ε*s*incomingCurvature n D p.1+
        (Real.log (∫u : D→SU2,coreFiber n D F p u*Real.exp (ε*s*A u))-Real.log Z₀) := by
  let F := jointKernel n s V
  let G := jointSource n j s β t V T
  let f := coreFiber n D F p
  let g := coreFiber n D G p
  let A (u : D→SU2) := outgoingCurvature n D (rootedSection n V (Function.updateFinset p.2 D u))
  let M : C(D→SU2,ℝ) := ⟨fun u=>f u*Real.exp (ε*s*A u),by
    have hA : Continuous A := (continuous_outgoingCurvature n D).comp
      ((continuous_rootedSection n V).comp (WilsonPinnedIntegral.continuous_updateFinset p.2 D))
    fun_prop⟩
  have hs₀ : 0<s := zero_lt_one.trans_le hs
  have hf (u : D→SU2) : 0<f u := jointKernel_pos n s V _
  have hg (u : D→SU2) : 0<g u := jointSource_pos n j s β t V T _
  obtain ⟨w,_,hw₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.continuousOn
  have hw (u : D→SU2) : f u≤f w := hw₀ (Set.mem_univ u)
  have hlo := core_laplace_charge n hs hε hε₁ hlarge V D p w hw (f w) (hf w) 1
    (fun _=>by simp) (fun u=>by
      change Real.log (f w)-Real.log (f w)≤Real.log (1:ℝ)+s*distanceCost u w
      simpa only [Real.log_one,sub_self,zero_add] using
        mul_nonneg hs₀.le (distanceCost_nonneg u w))
  simp only [ContinuousMap.one_apply,mul_one] at hlo
  change f w*Thermal.laplace (s/48)^D.card≤(2:ℝ)^(808*D.card)*Real.exp (D.card:ℝ)*(∫u,M u) at hlo
  have hp : 0<corePeak n D G p := corePeak_pos n D G (jointSource_pos n j s β t V T) p.1 p.2
  have hhi := (core_cap_away_from_incoming_defects n j hs₀ hβ hwidth ht htmax V T D p).trans
    (mul_le_mul_of_nonneg_left (incoming_width_payment n D p.1 hs hε hlarge) hp.le)
  have hZt := WilsonBlockElimination.partition_pos volume g hg
  have hZM := WilsonBlockElimination.partition_pos volume M (fun u=>mul_pos (hf u) (Real.exp_pos _))
  have hc : 0<(2:ℝ)^(808*D.card) := by positivity
  have hl : 0<Thermal.laplace (s/48)^D.card := pow_pos (Thermal.laplace_pos _) _
  have hh := Real.log_le_log hZt hhi
  rw [Real.log_mul hp.ne' (mul_pos hl (Real.exp_pos _)).ne',Real.log_mul hl.ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_pow] at hh
  have hL := Real.log_le_log (mul_pos (hf w) hl) hlo
  rw [Real.log_mul (hf w).ne' hl.ne',Real.log_mul (mul_pos hc (Real.exp_pos _)).ne' hZM.ne',
    Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp] at hL
  simp only [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at hL
  dsimp only
  rw [coreFiber_maximum_eq n D F (jointKernel_pos n s V) p w hw]
  change Real.log (∫u,g u)-_-(Real.log (corePeak n D G p)-Real.log (f w))≤_+
    (Real.log (∫u,M u)-_)
  linarith only [hh,hL]

open WilsonRegionalNormalization (completedReference cost)
open WilsonRegionalBoundaryPayment (boundaryWeight boundaryPartition boundaryPartition_pos)

private lemma reference_cost_log (n k : ℕ) (β s : ℝ) (V : Field n) (u : RootConfig n) :
    -cost β s (completedReference k) V u=
      -β*sourceValue n k V univ u+Real.log (density n s (V,rootedSection n V u))-
        Real.log (∏_l : Link 4 n,rho s (1:ℍ) 1) := by
  have h := WilsonRegionalNormalization.fieldWeight_eq_kernel β s (completedReference k) V (rootedSection n V u)
  change Real.exp (-cost β s (completedReference k) V u)=_
    at h
  change _=Real.exp (-β*sourceValue n k V univ u)*density n s (V,rootedSection n V u)/_ at h
  have hk := density_pos n s (V,rootedSection n V u)
  have hz : 0<∏_l : Link 4 n,rho s (1:ℍ) 1 := prod_pos (fun _ _=>rho_pos _ _ _)
  have he := congrArg Real.log h
  rwa [Real.log_exp,Real.log_div (mul_pos (Real.exp_pos _) hk).ne' hz.ne',
    Real.log_mul (Real.exp_ne_zero _) hk.ne',Real.log_exp] at he

private def referenceWidth (s : ℝ) : ℝ := ((2:ℝ)^90+40*referenceHessianBudget)*(s+1)

private def referenceSlope (s : ℝ) : ℝ := (1+2*referenceHessianBudget)*s

private lemma reference_cost_modulus (n k : ℕ) {β s : ℝ} (hβ : 0≤β) (hs : 4*β≤s)
    (V : Field n) (u w : RootConfig n) :
    |-cost β s (completedReference k) V u-(-cost β s (completedReference k) V w)|≤
      referenceSlope s*(∑i,chordDistance (u i) (w i)) := by
  rw [reference_cost_log,reference_cost_log]
  let d := ∑i,chordDistance (u i) (w i)
  have hd : 0≤d := sum_nonneg (fun _ _=>norm_nonneg _)
  have h := kernel_input_modulus n (by linarith only [hβ,hs] : 0≤s) V u w
  have hcoef := mul_le_mul_of_nonneg_right (show 8*β*referenceHessianBudget+s/4≤referenceSlope s by
    have hh := mul_le_mul_of_nonneg_right hs referenceHessianBudget_pos.le
    unfold referenceSlope
    nlinarith only [hh,hβ,hs]) hd
  change _≤(s/4)*d at h
  rcases abs_le.mp h with ⟨hlo,hhi⟩
  rcases abs_le.mp (source_chord_lipschitz n k V univ u w) with ⟨elo,ehi⟩
  have hl := mul_le_mul_of_nonneg_left elo hβ
  have hh := mul_le_mul_of_nonneg_left ehi hβ
  exact abs_le.mpr ⟨by change -(referenceSlope s*d)≤_; nlinarith only [hlo,hh,hcoef],
    by change _≤referenceSlope s*d; nlinarith only [hhi,hl,hcoef]⟩

private lemma reference_annular_log_lower (n k : ℕ) {β s : ℝ} (hβ : 0≤β) (hs : 4*β≤s)
    (V : Field n) (D : Finset (RootIndex n)) (ξ : RootConfig n) (u w : D→SU2)
    (hw : ∀v,boundaryWeight β s (completedReference k) V D ξ v≤
      boundaryWeight β s (completedReference k) V D ξ w)
    (hann : outgoingAnnulus n V D ξ w) :
    -cost β s (completedReference k) V (Function.updateFinset ξ D w)-referenceWidth s*distanceCost u w≤
      -cost β s (completedReference k) V (Function.updateFinset ξ D u) := by
  let U := Function.updateFinset ξ D u
  let W := Function.updateFinset ξ D w
  let u' : D→SU2 := fun i=>reflect (w i) (u i)
  let U' := Function.updateFinset ξ D u'
  let Q (v : RootConfig n) := density n s (V,rootedSection n V v)
  let L (v : RootConfig n) := -cost β s (completedReference k) V v
  have hpos (v : RootConfig n) : 0<Q v := density_pos n s _
  have hs₀ : 0≤s := by linarith only [hβ,hs]
  have href : (fun i=>reflect (W i) (U i))=U' := reflect_update D ξ u w
  have he := WilsonGeneratedPeak.next_kernel_regional_reflection_annular n hs₀ V D ξ u w hann
  change (Q W)^2≤Real.exp ((2:ℝ)^89*(s+1)*
    (∑e,‖quaternion (rootedSection n V U e)-quaternion (rootedSection n V W e)‖^2))*Q U*
    density n s (V,fun e=>reflect (rootedSection n V W e) (rootedSection n V U e)) at he
  rw [←rooted_reflection,href,chord_mass_eq_distance,rooted_distanceCost,
    show distanceCost U W=distanceCost u w from distanceCost_update D ξ u w] at he
  change (Q W)^2≤Real.exp ((2:ℝ)^89*(s+1)*(2*distanceCost u w))*Q U*Q U' at he
  have hlog := Real.log_le_log (pow_pos (hpos W) 2) he
  rw [Real.log_pow,Real.log_mul (mul_pos (Real.exp_pos _) (hpos U)).ne' (hpos U').ne',
    Real.log_mul (Real.exp_ne_zero _) (hpos U).ne',Real.log_exp] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hE := mul_le_mul_of_nonneg_left ((abs_le.mp (abs_source_reflection n k V univ U W)).2) hβ
  rw [href,show distanceCost U W=distanceCost u w from distanceCost_update D ξ u w] at hE
  have hmax : L U'≤L W := Real.exp_le_exp.mp (hw u')
  have h₁ : L W-L U≤referenceWidth s*distanceCost u w := by
    have hr (v : RootConfig n) : L v=-β*sourceValue n k V univ v+Real.log (Q v)-
        Real.log (∏_l : Link 4 n,rho s (1:ℍ) 1) := reference_cost_log n k β s V v
    have hd := distanceCost_nonneg u w
    have hcost := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show β≤s+1 by linarith only [hβ,hs])
        (show 0≤40*referenceHessianBudget by positivity [referenceHessianBudget_pos])) hd
    unfold referenceWidth
    nlinarith only [hr U,hr U',hr W,hlog,hE,hmax,hcost]
  change L W- _≤L U
  linarith only [h₁]

/-- A fixed bound on the thermal width ratio for a completed reference.
The coefficient depends only on the global chord-response majorant. -/
def referenceWidthRatio : ℝ :=
  1+96*((2:ℝ)^90+40*referenceHessianBudget)+24*(1+2*referenceHessianBudget)^2

private lemma referenceWidthRatio_pos : 0<referenceWidthRatio := by
  unfold referenceWidthRatio
  positivity [referenceHessianBudget_pos]

attribute [local irreducible] referenceWidthRatio in
/-- The exact uncut completed-reference partition has a lower bound at
its own maximum on the same rooted Haar variables. The additional width
loss counts only roots touching reference means of radius below `3/4`. -/
theorem completed_reference_partition_lower (n k : ℕ) {β s : ℝ} (hβ : 0≤β)
    (hs : 4*β≤s) (hs₁ : 1≤s) (V : Field n) (D : Finset (RootIndex n)) (ξ : RootConfig n)
    (w : D→SU2) (hw : ∀u,boundaryWeight β s (completedReference k) V D ξ u≤
      boundaryWeight β s (completedReference k) V D ξ w) :
    let F := boundaryWeight β s (completedReference k) V D ξ
    let R := outgoingDefectRoots n D (rootedSection n V (Function.updateFinset ξ D w))
    F w*Thermal.laplace (s/48)^D.card≤
      (referenceWidthRatio^8)^D.card*Real.exp ((1+8*Real.log (s+1))*(R.card:ℝ))*
        boundaryPartition β s (completedReference k) V D ξ := by
  let F := boundaryWeight β s (completedReference k) V D ξ
  let W := Function.updateFinset ξ D w
  let R := outgoingDefectRoots n D (rootedSection n V W)
  let H := D\R
  let L (v : RootConfig n) := -cost β s (completedReference k) V v
  let J (i : D) := if i.1∈R then referenceSlope s^2/2 else referenceWidth s
  have hR : R⊆D := outgoingDefectRoots_subset n D _
  let wH : H→SU2 := fun i=>w ⟨i.1,(mem_sdiff.mp i.2).1⟩
  have hwH : Function.updateFinset W H wH=W := by
    funext i
    by_cases hi : i∈H
    · have hd : i∈D := (mem_sdiff.mp hi).1
      simp only [W,wH,Function.updateFinset,dite_eq_left hi,dite_eq_left hd]
    · simp only [Function.updateFinset,dite_eq_right hi]
  have hmaxH (v : H→SU2) : boundaryWeight β s (completedReference k) V H W v≤
      boundaryWeight β s (completedReference k) V H W wH := by
    let Y := Function.updateFinset W H v
    have hY (i : RootIndex n) (hi : i∉D) : Y i=ξ i := by
      have h : i∉H := fun h=>hi (mem_sdiff.mp h).1
      simp only [Y,W,Function.updateFinset,dite_eq_right h,dite_eq_right hi]
    have he := update_eq_of_exterior n D ξ Y hY
    have hh := hw (fun i=>Y i)
    change Real.exp (L (Function.updateFinset ξ D (fun i=>Y i)))≤Real.exp (L W) at hh
    change Real.exp (L Y)≤Real.exp (L (Function.updateFinset W H wH))
    rwa [hwH,←he]
  have hAnn : outgoingAnnulus n V H W wH := by
    intro l hl
    rw [hwH]
    exact outgoingDefectRoots_annular n D (rootedSection n V W) l hl
  have henvelope (u : D→SU2) : (F w*Real.exp (-(R.card:ℝ)))*
      Real.exp (-(∑i,J i*potential (u i*(w i)⁻¹)))≤F u := by
    let uH : H→SU2 := fun i=>u ⟨i.1,(mem_sdiff.mp i.2).1⟩
    have h := reference_annular_log_lower n k hβ hs V H W uH wH hmaxH hAnn
    rw [hwH,←mixed_core_mass D R u w] at h
    have h' := mixed_core_log_bound n D R hR ξ u w L (referenceWidth s) (referenceSlope s)
      (reference_cost_modulus n k hβ hs V) h
    change Real.exp (L W)*Real.exp (-(R.card:ℝ))*Real.exp (-_)≤
      Real.exp (L (Function.updateFinset ξ D u))
    rw [←Real.exp_add,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    change L W-(R.card:ℝ)-_≤_ at h'
    linarith only [h']
  have hwc : Continuous (fun u : D→SU2 => ∑i, J i * potential (u i * (w i)⁻¹)) :=
    continuous_finsetSum _ (fun i _ => (continuous_coordinatePotential w i).const_mul (J i))
  have h1 := integral_mono (μ:=(volume : Measure (D→SU2)))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume
      (hwc.neg.rexp.const_mul (F w*Real.exp (-(R.card:ℝ)))))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume F.continuous) henvelope
  simp only [Pi.neg_apply] at h1
  rw [integral_const_mul,integral_weighted_core J w] at h1
  have ha : 0<s/48 := by positivity
  have hJ (i : D) : s/48≤J i := by
    have h1 : 1≤1+2*referenceHessianBudget := by linarith only [referenceHessianBudget_pos]
    have h2 := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hs₁)
    have h3 := pow_le_pow_left₀ (zero_le_one.trans hs₁)
      (show s≤referenceSlope s by simpa only [one_mul,referenceSlope] using h2) 2
    have h4 := mul_le_mul_of_nonneg_right hs₁ (zero_le_one.trans hs₁)
    unfold J referenceWidth
    split_ifs <;> nlinarith only [h3,h4,hs₁,
      mul_nonneg referenceHessianBudget_pos.le (show 0≤s+1 by positivity)]
  have hU (i : D) : J i/(s/48) ≤ (if i.1∈R then referenceWidthRatio*(s+1) else referenceWidthRatio) := by
    apply (div_le_iff₀ ha).mpr
    unfold J referenceWidthRatio referenceWidth referenceSlope
    split_ifs
    · have h := mul_nonneg (sq_nonneg (1+2*referenceHessianBudget)) (zero_le_one.trans hs₁)
      have h' := mul_nonneg (show 0≤(2:ℝ)^90+40*referenceHessianBudget by
        positivity [referenceHessianBudget_pos]) (show 0≤s*(s+1) by positivity)
      nlinarith only [hs₁,h,h',mul_nonneg (zero_le_one.trans hs₁) (show 0≤s+1 by positivity)]
    · have h := mul_le_mul_of_nonneg_right hs₁
        (show 0≤(2:ℝ)^90+40*referenceHessianBudget by positivity [referenceHessianBudget_pos])
      have h' := mul_nonneg (sq_nonneg (1+2*referenceHessianBudget)) (zero_le_one.trans hs₁)
      nlinarith only [hs₁,h,h']
  have h2 := weighted_laplace_ratio n D R hR ha (by positivity) J hJ hU
  have hF : 0<F w := Real.exp_pos _
  let K := (referenceWidthRatio^8)^D.card
  let r := (R.card:ℝ)
  let b := 8*Real.log (s+1)*r
  have hK : 0<K := pow_pos (pow_pos referenceWidthRatio_pos _) _
  change F w*Thermal.laplace (s/48)^D.card≤K*Real.exp ((1+8*Real.log (s+1))*r)*(∫u,F u)
  calc
    _≤F w*(K*Real.exp b*∏i : D,Thermal.laplace (J i)) := mul_le_mul_of_nonneg_left h2 hF.le
    _=K*Real.exp ((1+8*Real.log (s+1))*r)*
        ((F w*Real.exp (-r))*∏i : D,Thermal.laplace (J i)) := by
      rw [show (1+8*Real.log (s+1))*r=r+b by dsimp only [b]; ring,
        Real.exp_add,show Real.exp (-r)=(Real.exp r)⁻¹ from Real.exp_neg r]
      field_simp
    _≤_ := mul_le_mul_of_nonneg_left h1 (mul_nonneg hK.le (Real.exp_pos _).le)

/-- A common Haar width for the positive interpolation between the
unrestricted generated prior and the completed kinetic reference. -/
def interpolationWidth : ℝ := (2:ℝ)^94+5*referenceHessianBudget+1

/-- At an annular trial field, integrate the sourced interpolation of the
positive completed reference and the actual generated weight. Both endpoint
weights use the same outgoing normalized kernel. The fluctuating fields
range over the entire product group. -/
theorem interpolated_current_trial_partition_lower (n j k : ℕ) {s β t τ : ℝ}
    (hs : 1≤s) (hβ : 0≤β) (hwidth : 4*β≤s) (ht : 0≤t)
    (htmax : t≤WilsonKineticResponse.sourceRate) (hτ : 0≤τ) (hτ₁ : τ≤1)
    (A : C(OldField n,ℝ)) (hA : ∀x,0<A x) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n)) (ξ : RootConfig n)
    (w : D→SU2)
    (hann : outgoingAnnulus n V D ξ w) :
    let U (u : D→SU2) := Function.updateFinset ξ D u
    let q (u : D→SU2) := density n s (V,rootedSection n V (U u))
    let f (u : D→SU2) := currentWeight n s A V (U u)
    let g (u : D→SU2) := Real.exp (
      (1-τ)*(-β*sourceValue n k V univ (U u)+Real.log (q u))+
      τ*Real.log (f u)+t*β*sourceValue n j V T (U u))
    g w*Thermal.laplace (interpolationWidth*s)^D.card≤∫u : D→SU2,g u := by
  intro U q f g
  let B := interpolationWidth*s
  have hU : Continuous U := WilsonPinnedIntegral.continuous_updateFinset ξ D
  have hroot : Continuous (fun u=>rootedSection n V (U u)) :=
    (continuous_rootedSection n V).comp hU
  have hq (u : D→SU2) : 0<q u := density_pos n s _
  have hf (u : D→SU2) : 0<f u := currentWeight_pos n s A hA V _
  have hqC : Continuous q := (density n s).continuous.comp (continuous_const.prodMk hroot)
  have hfC : Continuous f := (currentWeight n s A V).continuous.comp hU
  let E (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) (u : D→SU2) :=
    sourceValue n j V T (U u)
  have hE (j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) : Continuous (E j T) :=
    (continuous_integerEnergy j T).comp hroot
  let R (u : D→SU2) := -β*E k univ u+Real.log (q u)
  have hRc : Continuous R := (continuous_const.mul (hE k univ)).add (hqC.log (fun u=>(hq u).ne'))
  have hgC : Continuous g := Real.continuous_exp.comp
    (((continuous_const.mul hRc).add (continuous_const.mul (hfC.log (fun u=>(hf u).ne')))).add
      (continuous_const.mul (hE j T)))
  have hsrc := source_debit hβ hwidth htmax
  have hs₀ := zero_le_one.trans hs
  have hlog (u : D→SU2) : Real.log (g u)=(1-τ)*R u+τ*Real.log (f u)+t*β*E j T u :=
    Real.log_exp _
  let c (u : D→SU2) := B*distanceCost u w
  have hc : Continuous c := (continuous_distanceCost w).const_mul B
  have hG (u : D→SU2) : 0<g u := Real.exp_pos _
  have hpoint (u : D→SU2) :
      Real.log (g w)-c u≤(Real.log (g u)+Real.log (g (fun i=>reflect (w i) (u i))))/2 := by
    let u' : D→SU2 := fun i=>reflect (w i) (u i)
    let d := distanceCost u w
    have hd : 0≤d := distanceCost_nonneg u w
    have hu' := reflect_update D ξ u w
    change (fun i : RootIndex n=>reflect (U w i) (U u i))=U u' at hu'
    have hDist : distanceCost (U u) (U w)=d := distanceCost_update D ξ u w
    have heRef := (abs_le.mp (abs_source_reflection n k V univ (U u) (U w))).2
    rw [hu',hDist] at heRef
    have heSource := (abs_le.mp (abs_source_reflection n j V T (U u) (U w))).1
    rw [hu',hDist] at heSource
    have hF := WilsonGeneratedPeak.current_reflection_annular n hs₀ A hA V D ξ u w hann
    change (f w)^2≤Real.exp (jointPeakScale s*d)*f u*f u' at hF
    have hFlog := Real.log_le_log (pow_pos (hf w) 2) hF
    rw [Real.log_pow,Real.log_mul (mul_pos (Real.exp_pos _) (hf u)).ne' (hf u').ne',
      Real.log_mul (Real.exp_ne_zero _) (hf u).ne',Real.log_exp] at hFlog
    norm_num only [Nat.cast_ofNat] at hFlog
    have hK := WilsonGeneratedPeak.next_kernel_regional_reflection_annular n hs₀ V D ξ u w hann
    rw [←rooted_reflection,hu',chord_mass_eq_distance,rooted_distanceCost,hDist] at hK
    change (q w)^2≤Real.exp ((2:ℝ)^89*(s+1)*(2*d))*q u*q u' at hK
    have hKlog := Real.log_le_log (pow_pos (hq w) 2) hK
    rw [Real.log_pow,Real.log_mul (mul_pos (Real.exp_pos _) (hq u)).ne' (hq u').ne',
      Real.log_mul (Real.exp_ne_zero _) (hq u).ne',Real.log_exp] at hKlog
    norm_num only [Nat.cast_ofNat] at hKlog
    let a := ((2:ℝ)^94+5*referenceHessianBudget)*s
    have haF : jointPeakScale s/2≤a := by
      unfold jointPeakScale a
      nlinarith only [hs,mul_nonneg referenceHessianBudget_pos.le hs₀]
    have haR : (2:ℝ)^89*(s+1)+20*β*referenceHessianBudget≤a := by
      have h := mul_le_mul_of_nonneg_right hwidth referenceHessianBudget_pos.le
      unfold a
      nlinarith only [hs,h]
    have haS : 20*(t*β*referenceHessianBudget)≤s := by linarith only [hsrc,hs₀]
    have hF' : Real.log (f w)-(Real.log (f u)+Real.log (f u'))/2≤a*d := by
      have h := mul_le_mul_of_nonneg_right haF hd
      linarith only [h,hFlog]
    have hR' : R w-(R u+R u')/2≤a*d := by
      have h := mul_le_mul_of_nonneg_right haR hd
      have hE' := mul_le_mul_of_nonneg_left heRef hβ
      change E k univ u+E k univ u'-2*E k univ w≤_ at heRef
      change β*(E k univ u+E k univ u'-2*E k univ w)≤_ at hE'
      dsimp only [R]
      nlinarith only [h,hE',hKlog]
    have hS' : t*β*(E j T w-(E j T u+E j T u')/2)≤s*d := by
      have h := mul_le_mul_of_nonneg_right haS hd
      change -_≤E j T u+E j T u'-2*E j T w at heSource
      nlinarith only [h,mul_le_mul_of_nonneg_left heSource (mul_nonneg ht hβ)]
    have hF'' := mul_le_mul_of_nonneg_left hF' hτ
    have hR'' := mul_le_mul_of_nonneg_left hR' (sub_nonneg.mpr hτ₁)
    change Real.log (g w)-B*d≤(Real.log (g u)+Real.log (g u'))/2
    rw [hlog,hlog,hlog,show B=a+s by unfold B interpolationWidth a; ring]
    linarith only [hF'',hR'',hS']
  have H := integral_lower_of_log_reflection w ⟨g,hgC⟩ hG (g w) (hG w) c hc hpoint
  rw [show (∫u : D→SU2,Real.exp (-c u))=Thermal.laplace B^D.card from
    by simpa only [c,neg_mul,Fintype.card_coe] using WilsonGeneratedPeak.integral_exp_distanceCost B w] at H
  exact H


open WilsonKernelSourceComparison (markedKernel generated_mark_integral)
open WilsonRegionalSourceErasure (erase)

/-- Allocate part of the complete physical source to the selected bad cells. -/
lemma bad_mask_source_spending {n : ℕ} (j : ℕ) {β t q θ : ℝ}
    (hβ : 0≤β) (ht : 0≤t) (hq : 0≤q) (hθ : 0<θ)
    (B : Finset (Site 4 n)) (T : Finset (Plaquette 4 n)) (U : Field n) :
    let T' := T∪(B ×ˢ (univ : Finset (Plane 4)))
    badMask θ B U*Real.exp (t*β*integerEnergy j T U)≤
      Real.exp (-(q*β*wilsonReserve*θ^2/8)*(B.card:ℝ))*
        Real.exp ((t+q)*β*integerEnergy j T' U) := by
  let T' := T∪(B ×ˢ (univ : Finset (Plane 4)))
  by_cases hz : badMask θ B U=0
  · simp only [hz,zero_mul]
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  · have ha := WilsonKernelBadPatterns.badMask_selectedAction hθ B U hz
    have he : wilsonReserve*selectedAction B U ≤ integerEnergy j T' U := by
      rw [selectedAction,mul_sum]
      apply (sum_le_sum (fun p (_ : p∈B ×ˢ (univ : Finset (Plane 4)))=>integerEnergyTerm_lower j U p)).trans
      exact integerEnergy_mono j subset_union_right U
    have hm := integerEnergy_mono j (show T⊆T' from subset_union_left) U
    have hb := (WilsonRegionalBoundaryPayment.badMask_bounds θ B U).2
    apply (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans
    rw [one_mul,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have he' := mul_le_mul_of_nonneg_left he (mul_nonneg hq hβ)
    have hm' := mul_le_mul_of_nonneg_left hm (mul_nonneg ht hβ)
    have ha' := mul_le_mul_of_nonneg_left ha (mul_nonneg (mul_nonneg hq hβ) wilsonReserve_pos.le)
    change _≤-(q*β*wilsonReserve*θ^2/8)*(B.card:ℝ)+(t+q)*β*integerEnergy j T' U
    nlinarith only [he',hm',ha']

set_option maxHeartbeats 2400000 in
private theorem wilson_regional_bad_source_le_peak_ratio_of_width (n h j k : ℕ) {β₀ β t q θ : ℝ} (cOld : ℝ)
    (hβ₀ : 1≤4*β₀) (hβ : 0≤β) (hβmax : β≤β₀) (ht : 0≤t) (hq : 0≤q)
    (hsource : t+q≤sourceRate) (hθ : 0<θ)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (B : Finset (Site 4 (doubleIndex n))) (ξ : RootConfig n) (w : D→SU2)
    (hprice : ∀X : OldField n,
      Thermal.laplace ((4*β₀)/48)^(D\incomingDefectRoots n D X).card≤
        Thermal.laplace ((4*β₀)/48)^D.card*Real.exp (cOld*incomingCurvature n D X))
    (hw : ∀u,boundaryWeight β (4*β₀) (completedReference k) V D ξ u≤
      boundaryWeight β (4*β₀) (completedReference k) V D ξ w) :
    let s := 4*β₀
    let A := wilsonPrefix n h β₀
    let T' := T∪(B ×ˢ (univ : Finset (Plane 4)))
    let G := jointSource n j s β (t+q) V T'
    let b := sourceValue n j V T (erase D ξ)
    let v := SU2WilsonAveragedBlock.coarseDensity (doubleIndex n) s A 1*
      ∏_l : Link 4 n,rho s (1:ℍ) 1
    let U (u : D→SU2) := Function.updateFinset ξ D u
    let R := outgoingDefectRoots n D (rootedSection n V (U w))
    (∫u : D→SU2,badMask θ B (rootedSection n V (U u))*
      Real.exp (t*β*(sourceValue n j V T (U u)-b))*currentWeight n s A V (U u))/
      (v*boundaryPartition β s (completedReference k) V D ξ)≤
      (referenceWidthRatio^8)^D.card*
        Real.exp ((1+8*Real.log (s+1))*(R.card:ℝ)-(q*β*wilsonReserve*θ^2/8)*(B.card:ℝ)-t*β*b)*
        ((∫X : OldField n,A X*Real.exp (cOld*incomingCurvature n D X)*corePeak n D G (X,ξ))/
          (v*boundaryWeight β s (completedReference k) V D ξ w)) := by
  let s := 4*β₀
  let A := wilsonPrefix n h β₀
  let T' := T∪(B ×ˢ (univ : Finset (Plane 4)))
  let G := jointSource n j s β (t+q) V T'
  let b := sourceValue n j V T (erase D ξ)
  let v := SU2WilsonAveragedBlock.coarseDensity (doubleIndex n) s A 1*
    ∏_l : Link 4 n,rho s (1:ℍ) 1
  let U (u : D→SU2) := Function.updateFinset ξ D u
  let F := boundaryWeight β s (completedReference k) V D ξ
  let Z := boundaryPartition β s (completedReference k) V D ξ
  let R := outgoingDefectRoots n D (rootedSection n V (U w))
  let e := Real.exp (-(q*β*wilsonReserve*θ^2/8)*(B.card:ℝ)-t*β*b)
  let L := Thermal.laplace (s/48)^D.card
  let K := (referenceWidthRatio^8)^D.card*Real.exp ((1+8*Real.log (s+1))*(R.card:ℝ))
  let H : C(D→SU2,ℝ) := WilsonRegionalBoundaryPayment.boundaryBadMask θ B V D ξ*
    ⟨fun u=>Real.exp (t*β*(sourceValue n j V T (U u)-b)),by
      unfold sourceValue
      have hU : Continuous U := WilsonPinnedIntegral.continuous_updateFinset ξ D
      fun_prop⟩
  let M : C(OldField n,ℝ) := ⟨fun X=>Real.exp (cOld*incomingCurvature n D X)*corePeak n D G (X,ξ),by fun_prop⟩
  have hA (X : OldField n) : 0<A X := wilsonPrefix_pos n h β₀ X
  have hwidth : 4*β≤s := by dsimp only [s]; linarith only [hβmax]
  have hs : 0<s := zero_lt_one.trans_le hβ₀
  have hH (u : D→SU2) : 0≤H u := mul_nonneg
    (WilsonRegionalBoundaryPayment.badMask_bounds θ B _).1 (Real.exp_pos _).le
  have hM (X : OldField n) : 0<M X :=
    mul_pos (Real.exp_pos _) (corePeak_pos n D G (jointSource_pos n j s β (t+q) V T') X ξ)
  have hP (X : OldField n) :
      (∫u : D→SU2,coreFiber n D G (X,ξ) u)≤L*M X := by
    have hh := (core_cap_away_from_incoming_defects n j hs hβ hwidth (add_nonneg ht hq)
      hsource V T' D (X,ξ)).trans (mul_le_mul_of_nonneg_left
        (hprice X)
        (corePeak_pos n D G (jointSource_pos n j s β (t+q) V T') X ξ).le)
    change (∫u : D→SU2,coreFiber n D G (X,ξ) u)≤corePeak n D G (X,ξ)*
      (L*Real.exp (cOld*incomingCurvature n D X)) at hh
    change _≤L*(Real.exp (cOld*incomingCurvature n D X)*corePeak n D G (X,ξ))
    exact hh.trans_eq (by ring)
  let f := markedKernel n s V D ξ H
  have hUpp (X : OldField n) : (∫u : D→SU2,|f (X,u)|)≤e*(L*M X) := by
    have hp (u : D→SU2) : |f (X,u)|≤e*coreFiber n D G (X,ξ) u := by
      let Y := rootedSection n V (U u)
      let a := twoKernel n s X V (U u)
      have ha : 0<a := twoKernel_pos n s X V _
      change |H u*a|≤e*(a*Real.exp ((t+q)*β*integerEnergy j T' Y))
      rw [abs_of_nonneg (mul_nonneg (hH u) ha.le)]
      have he : H u=(badMask θ B Y*Real.exp (t*β*integerEnergy j T Y))*Real.exp (-t*β*b) := by
        change badMask θ B Y*Real.exp (t*β*(integerEnergy j T Y-b))=_
        rw [show t*β*(integerEnergy j T Y-b)=t*β*integerEnergy j T Y+(-t*β*b) by ring,Real.exp_add]
        ring
      rw [he]
      have hh := mul_le_mul_of_nonneg_right (bad_mask_source_spending j hβ ht hq hθ B T Y)
        (mul_nonneg (Real.exp_pos (-t*β*b)).le ha.le)
      have h' : e=Real.exp (-(q*β*wilsonReserve*θ^2/8)*(B.card:ℝ))*Real.exp (-t*β*b) := by
        unfold e
        rw [←Real.exp_add]
        congr 1
        ring
      rw [h']
      change _≤(Real.exp (-(q*β*wilsonReserve*θ^2/8)*(B.card:ℝ))*
        Real.exp ((t+q)*β*integerEnergy j T' Y))*(Real.exp (-t*β*b)*a) at hh
      convert hh using 1 <;> ring
    have hI := integral_mono (μ:=(volume : Measure (D→SU2)))
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume ((f.curry X).continuous.abs))
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume
        (continuous_const.mul (coreFiber n D G (X,ξ)).continuous)) hp
    change (∫u : D→SU2,|f (X,u)|)≤∫u : D→SU2,e*coreFiber n D G (X,ξ) u at hI
    rw [integral_const_mul] at hI
    exact hI.trans (mul_le_mul_of_nonneg_left (hP X) (Real.exp_pos _).le)
  let N := WilsonBlockElimination.marginal (volume : Measure (D→SU2))
    (show C(OldField n×(D→SU2),ℝ) from ⟨fun p=>|f p|,f.continuous.abs⟩)
  have hfold (X : OldField n) : A X*N X≤(e*L)*(A X*M X) := by
    have hh := mul_le_mul_of_nonneg_left (hUpp X) (hA X).le
    change A X*(∫u : D→SU2,|f (X,u)|)≤_ at ⊢
    exact hh.trans_eq (by ring)
  have hfolded := integral_mono (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume
    (A.continuous.mul N.continuous)) (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume
    (continuous_const.mul (A.continuous.mul M.continuous))) hfold
  change (∫X : OldField n,A X*(∫u : D→SU2,|f (X,u)|))≤∫X : OldField n,(e*L)*(A X*M X) at hfolded
  rw [integral_const_mul] at hfolded
  rw [generated_mark_integral n s A hA V D ξ H] at hfolded
  change (∫u : D→SU2,|H u*currentWeight n s A V (U u)|)≤_ at hfolded
  have habs (u : D→SU2) : |H u*currentWeight n s A V (U u)|=H u*currentWeight n s A V (U u) :=
    abs_of_nonneg (mul_nonneg (hH u) (currentWeight_pos n s A hA V (U u)).le)
  simp_rw [habs] at hfolded
  have hv : 0<v := mul_pos (SU2WilsonAveragedBlock.coarseDensity_pos (doubleIndex n) s A hA _)
    (prod_pos (fun _ _=>rho_pos _ _ _))
  have hF : 0<F w := Real.exp_pos _
  have hZ : 0<Z := boundaryPartition_pos β s (completedReference k) V D ξ
  have hLower : F w*L≤K*Z := completed_reference_partition_lower n k hβ hwidth hβ₀ V D ξ w hw
  have hML : 0≤∫X : OldField n,A X*M X := integral_nonneg (fun X=>mul_nonneg (hA X).le (hM X).le)
  have hE : 0<e := Real.exp_pos _
  have hquote : (∫u : D→SU2,H u*currentWeight n s A V (U u))/(v*Z)≤
      K*e*((∫X : OldField n,A X*M X)/(v*F w)) := by
    calc
      _≤(e*L)*(∫X : OldField n,A X*M X)/(v*Z) :=
        div_le_div_of_nonneg_right hfolded (mul_pos hv hZ).le
      _≤_ := by
        have hh := mul_le_mul_of_nonneg_right hLower hML
        field_simp [hv.ne',hZ.ne',hF.ne']
        nlinarith only [hh]
  have hfactor : (referenceWidthRatio^8)^D.card*
      Real.exp ((1+8*Real.log (s+1))*(R.card:ℝ)-(q*β*wilsonReserve*θ^2/8)*(B.card:ℝ)-t*β*b)=K*e := by
    unfold K e
    let a := (1+8*Real.log (s+1))*(R.card:ℝ)
    let c := q*β*wilsonReserve*θ^2/8
    change _*Real.exp (a-c*(B.card:ℝ)-t*β*b)=(_*Real.exp a)*Real.exp (-c*(B.card:ℝ)-t*β*b)
    rw [show a-c*(B.card:ℝ)-t*β*b=a+(-c*(B.card:ℝ)-t*β*b) by ring,Real.exp_add]
    exact (mul_assoc _ _ _).symm
  have hmark : (∫X : OldField n,A X*Real.exp (cOld*incomingCurvature n D X)*corePeak n D G (X,ξ))=
      ∫X : OldField n,A X*M X := by
    apply integral_congr_ae
    exact ae_of_all _ (fun X=>mul_assoc _ _ _)
  change (∫u : D→SU2,H u*currentWeight n s A V (U u))/(v*Z)≤_
  change _≤(referenceWidthRatio^8)^D.card*
    Real.exp ((1+8*Real.log (s+1))*(R.card:ℝ)-(q*β*wilsonReserve*θ^2/8)*(B.card:ℝ)-t*β*b)*
    ((∫X : OldField n,A X*Real.exp (cOld*incomingCurvature n D X)*corePeak n D G (X,ξ))/(v*F w))
  rwa [hfactor,hmark]

/-- The physical bad insertion at fixed retained field and fixed exterior,
with the older Wilson history integrated. The denominator is the literal
uncut completed reference. Its thermal volume cancels against the actual
upper cap, leaving the integrated peak comparison and reference radius
charge explicit. The two aligned vacuum factors are kept on both sides. -/
theorem wilson_regional_bad_source_le_peak_ratio (n h j k : ℕ) {β₀ β t q θ ε : ℝ}
    (hβ₀ : 1≤4*β₀) (hβ : 0≤β) (hβmax : β≤β₀) (ht : 0≤t) (hq : 0≤q)
    (hsource : t+q≤sourceRate) (hθ : 0<θ) (hε : 0<ε) (hlarge : ((2:ℝ)^30/ε)^2≤4*β₀)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (B : Finset (Site 4 (doubleIndex n))) (ξ : RootConfig n) (w : D→SU2)
    (hw : ∀u,boundaryWeight β (4*β₀) (completedReference k) V D ξ u≤
      boundaryWeight β (4*β₀) (completedReference k) V D ξ w) :
    let s := 4*β₀
    let A := wilsonPrefix n h β₀
    let T' := T∪(B ×ˢ (univ : Finset (Plane 4)))
    let G := jointSource n j s β (t+q) V T'
    let b := sourceValue n j V T (erase D ξ)
    let v := SU2WilsonAveragedBlock.coarseDensity (doubleIndex n) s A 1*
      ∏_l : Link 4 n,rho s (1:ℍ) 1
    let U (u : D→SU2) := Function.updateFinset ξ D u
    let R := outgoingDefectRoots n D (rootedSection n V (U w))
    (∫u : D→SU2,badMask θ B (rootedSection n V (U u))*
      Real.exp (t*β*(sourceValue n j V T (U u)-b))*currentWeight n s A V (U u))/
      (v*boundaryPartition β s (completedReference k) V D ξ)≤
      (referenceWidthRatio^8)^D.card*
        Real.exp ((1+8*Real.log (s+1))*(R.card:ℝ)-(q*β*wilsonReserve*θ^2/8)*(B.card:ℝ)-t*β*b)*
        ((∫X : OldField n,A X*Real.exp (ε*s*incomingCurvature n D X)*corePeak n D G (X,ξ))/
          (v*boundaryWeight β s (completedReference k) V D ξ w)) :=
  wilson_regional_bad_source_le_peak_ratio_of_width n h j k (ε*(4*β₀))
    hβ₀ hβ hβmax ht hq hsource hθ V T D B ξ w
    (fun X=>incoming_width_payment n D X hβ₀ hε hlarge) hw

/-- The same regional comparison with only a logarithmic older curvature
charge, keeping the completed reference and both vacuum factors. -/
theorem wilson_regional_bad_source_le_log_peak_ratio (n h j k : ℕ) {β₀ β t q θ : ℝ}
    (hβ₀ : 1≤4*β₀) (hβ : 0≤β) (hβmax : β≤β₀) (ht : 0≤t) (hq : 0≤q)
    (hsource : t+q≤sourceRate) (hθ : 0<θ)
    (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (B : Finset (Site 4 (doubleIndex n))) (ξ : RootConfig n) (w : D→SU2)
    (hw : ∀u,boundaryWeight β (4*β₀) (completedReference k) V D ξ u≤
      boundaryWeight β (4*β₀) (completedReference k) V D ξ w) :
    let s := 4*β₀
    let A := wilsonPrefix n h β₀
    let T' := T∪(B ×ˢ (univ : Finset (Plane 4)))
    let G := jointSource n j s β (t+q) V T'
    let b := sourceValue n j V T (erase D ξ)
    let v := SU2WilsonAveragedBlock.coarseDensity (doubleIndex n) s A 1*
      ∏_l : Link 4 n,rho s (1:ℍ) 1
    let U (u : D→SU2) := Function.updateFinset ξ D u
    let R := outgoingDefectRoots n D (rootedSection n V (U w))
    (∫u : D→SU2,badMask θ B (rootedSection n V (U u))*
      Real.exp (t*β*(sourceValue n j V T (U u)-b))*currentWeight n s A V (U u))/
      (v*boundaryPartition β s (completedReference k) V D ξ)≤
      (referenceWidthRatio^8)^D.card*
        Real.exp ((1+8*Real.log (s+1))*(R.card:ℝ)-(q*β*wilsonReserve*θ^2/8)*(B.card:ℝ)-t*β*b)*
        ((∫X : OldField n,A X*Real.exp (widthDefectCharge s*incomingCurvature n D X)*corePeak n D G (X,ξ))/
          (v*boundaryWeight β s (completedReference k) V D ξ w)) :=
  wilson_regional_bad_source_le_peak_ratio_of_width n h j k (widthDefectCharge (4*β₀))
    hβ₀ hβ hβmax ht hq hsource hθ V T D B ξ w
    (fun X=>incoming_width_payment_log n D X hβ₀) hw

open SU2WilsonAveragedClassical
  (softPenalty relativeKernelCost relativeKernelCost_le relativeKernelCost_ge correctionThreshold
    kernelCorrection kernelCorrection_le_of_threshold)
open SU2WilsonAveragedLaplace (historyCost historyCost_bounds historyAction linkCount
  relativeDensity relativeDensity_pos relativeDensity_le_one integral_exp_neg_historyCost)
open WilsonRegionalBoundaryPayment (boundaryBadMask)
open WilsonKineticReference (basedPlaquette continuous_basedPlaquette)
open WilsonKineticCompletion (chord continuous_chord)

private lemma regional_first_prior_weight (n : ℕ) (β : ℝ) (V : Field n)
    (D : Finset (RootIndex n)) (ξ : RootConfig n) (u : D→SU2) :
    let s := 4*β
    let A := wilsonPrefix n 0 β
    let P := relativeDensity (doubleIndex n) 0 β 4
    let U := Function.updateFinset ξ D u
    P (rootedSection n V U)*boundaryWeight β s 0 V D ξ u/P 1=
      currentWeight n s A V U/(SU2WilsonAveragedBlock.coarseDensity (doubleIndex n) s A 1*
        ∏_l : Link 4 n,rho s (1:ℍ) 1) := by
  let s := 4*β
  let A := wilsonPrefix n 0 β
  let P := relativeDensity (doubleIndex n) 0 β 4
  let U := Function.updateFinset ξ D u
  let Q := SU2WilsonAveragedBlock.coarseDensity (doubleIndex n) s A
  let K := (rho s (1:ℍ) 1)^Fintype.card (Link 4 (doubleIndex n))
  let L := ∏_l : Link 4 n,rho s (1:ℍ) 1
  have hp (W : Field (doubleIndex n)) : P W=Q W/K := rfl
  have hQ : 0<Q 1 := SU2WilsonAveragedBlock.coarseDensity_pos _ _ _ (wilsonPrefix_pos n 0 β) _
  have hK : 0<K := pow_pos (rho_pos _ _ _) _
  have hL : 0<L := prod_pos (fun _ _=>rho_pos _ _ _)
  have hW : boundaryWeight β s 0 V D ξ u=density n s (V,rootedSection n V U)/L := by
    rw [WilsonRegionalBoundaryPayment.boundaryWeight_eq_kernel]
    simp only [ContinuousMap.zero_apply,mul_zero,Real.exp_zero,one_mul]
    rfl
  change P (rootedSection n V U)*boundaryWeight β s 0 V D ξ u/P 1=
    (Q (rootedSection n V U)*density n s (V,rootedSection n V U))/(Q 1*L)
  rw [hp,hp,hW]
  field_simp [hQ.ne',hK.ne',hL.ne']

/-- A strict classical trial with a physical witness in every selected
cell forces exponential growth of the actual first-generated bad insertion
relative to the specified uncut regional reference. The threshold can
depend on the fixed finite fiber and its trial. -/
theorem first_wilson_regional_bad_ratio_of_strict_trial (n : ℕ)
    (E : C(Field (doubleIndex n),ℝ)) (V : Field n) (D : Finset (RootIndex n)) (ξ : RootConfig n)
    (B : Finset (Site 4 (doubleIndex n))) (hB : B.Nonempty) (w : D→SU2) (X : OldField n)
    {m δ : ℝ} (hδ : 0<δ)
    (href : ∀u : D→SU2, let U := rootedSection n V (Function.updateFinset ξ D u)
      m≤E U+4*softPenalty V U)
    (htrial : let U := rootedSection n V (Function.updateFinset ξ D w)
      historyAction (doubleIndex n) 0 4 (U,X)+4*softPenalty V U+δ≤m)
    (hwitness : ∀x : B,∃a : Plane 4,
      0<‖chord (basedPlaquette (rootedSection n V (Function.updateFinset ξ D w)) (x : Site 4 (doubleIndex n)) (x,a))‖) :
    ∃ θ₀ β₀ : ℝ, 0<θ₀ ∧ 0<β₀ ∧ ∀β≥β₀, ∀θ, 0<θ→θ≤θ₀→
      let s := 4*β
      let A := wilsonPrefix n 0 β
      let v := SU2WilsonAveragedBlock.coarseDensity (doubleIndex n) s A 1*
        ∏_l : Link 4 n,rho s (1:ℍ) 1
      Real.exp (β*δ/2)≤
        (∫u : D→SU2,boundaryBadMask θ B V D ξ u*
          currentWeight n s A V (Function.updateFinset ξ D u))/(v*boundaryPartition β s E V D ξ) := by
  let U (u : D→SU2) := rootedSection n V (Function.updateFinset ξ D u)
  have hU : Continuous U := (continuous_rootedSection n V).comp
    (WilsonPinnedIntegral.continuous_updateFinset ξ D)
  let J (p : (D→SU2)×OldField n) := historyAction (doubleIndex n) 0 4 (U p.1,p.2)+4*softPenalty V (U p.1)
  have hJ : Continuous J := by
    have hF : Continuous (fun p : (D→SU2)×OldField n=>historyAction (doubleIndex n) 0 4 (U p.1,p.2)) :=
      (historyAction (doubleIndex n) 0 4).continuous.comp ((hU.comp continuous_fst).prodMk continuous_snd)
    have hp : Continuous (fun p : Field n×Field (doubleIndex n)=>softPenalty p.1 p.2) :=
      SU2WilsonAveragedClassical.continuous_softPenalty
    have hc : Continuous (fun p : (D→SU2)×OldField n=>(V,U p.1)) :=
      continuous_const.prodMk (hU.comp continuous_fst)
    have hpen : Continuous (fun p : (D→SU2)×OldField n=>softPenalty V (U p.1)) := by
      have h := hp.comp hc
      simpa only [Function.comp_def] using h
    have h4 : Continuous (fun _ : (D→SU2)×OldField n=>(4:ℝ)) := continuous_const
    exact hF.add (h4.mul hpen)
  choose a ha using hwitness
  let f (x : B) (u : D→SU2) := ‖chord (basedPlaquette (U u) x (x,a x))‖
  have hf (x : B) : Continuous (f x) := by
    let y : Site 4 (doubleIndex n) := x
    have hp := continuous_basedPlaquette y (y,a x)
    have hc := continuous_chord.comp hp
    have h := hc.norm.comp hU
    simpa only [f,y,Function.comp_def] using h
  let _ : Nonempty B := hB.to_subtype
  obtain ⟨x₀,_,hmin⟩ := Finset.exists_min_image (Finset.univ : Finset B) (fun x=>f x w) Finset.univ_nonempty
  let θ₀ := f x₀ w/2
  have hθ₀ : 0<θ₀ := half_pos (ha x₀)
  let O : Set ((D→SU2)×OldField n) := {p | J p<m-3*δ/4} ∩ ⋂x : B,{p | θ₀<f x p.1}
  have hO : IsOpen O := (isOpen_lt hJ continuous_const).inter
    (isOpen_iInter_of_finite (fun x=>isOpen_lt continuous_const ((hf x).comp continuous_fst)))
  have hwO : (w,X)∈O := by
    apply Set.mem_inter
    · change J (w,X)<m-3*δ/4
      change J (w,X)+δ≤m at htrial
      linarith only [htrial,hδ]
    · apply Set.mem_iInter.mpr
      intro x
      change θ₀<f x w
      have h := hmin x (Finset.mem_univ x)
      change f x₀ w≤f x w at h
      dsimp only [θ₀] at hθ₀ ⊢
      linarith only [hθ₀,h]
  let ν := (volume : Measure (D→SU2)).prod (volume : Measure (OldField n))
  let c := ν.real O
  have hc : 0<c := ENNReal.toReal_pos (hO.measure_pos ν ⟨(w,X),hwO⟩).ne' (measure_ne_top ν O)
  let N : ℝ := (linkCount (doubleIndex n) 0:ℝ)+Fintype.card (Link 4 n)
  have hN : 0≤N := by dsimp only [N]; positivity
  let e := δ/(8*(N+1))
  have he : 0<e := by dsimp only [e]; positivity
  let β₀ := max (correctionThreshold 4 e) (|Real.log c|/(δ/8))
  have hβ₀ : 0<β₀ := by
    unfold β₀ correctionThreshold
    exact zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨θ₀,β₀,hθ₀,hβ₀,?_⟩
  intro β hβ θ hθ hθle
  let s := 4*β
  let A := wilsonPrefix n 0 β
  let v := SU2WilsonAveragedBlock.coarseDensity (doubleIndex n) s A 1*
    ∏_l : Link 4 n,rho s (1:ℍ) 1
  let P := relativeDensity (doubleIndex n) 0 β 4
  let Z := boundaryPartition β s E V D ξ
  let M := boundaryBadMask θ B V D ξ
  let L := boundaryWeight β s 0 V D ξ
  let G (p : (D→SU2)×OldField n) := historyCost (doubleIndex n) 0 β 4 (U p.1,p.2)+
    cost β s (0 : C(Field (doubleIndex n),ℝ)) V (Function.updateFinset ξ D p.1)
  have hb : 0<β := hβ₀.trans_le hβ
  have hs : 0≤s := by dsimp only [s]; positivity
  have hC := (kernelCorrection_le_of_threshold (by norm_num : (0:ℝ)≤4) he
    ((le_max_left _ _).trans hβ)).2
  have hC' : N*kernelCorrection s≤β*δ/8 := by
    have hh := mul_le_mul_of_nonneg_left hC hN
    have hsum := mul_nonneg hb.le he.le
    have hδ' : 8*(N+1)*e=δ := by dsimp only [e]; field_simp
    have h := congrArg (fun x : ℝ=>β*x/8) hδ'
    change N*kernelCorrection s≤N*(β*e) at hh
    nlinarith only [hh,hsum,h]
  have hcost (p : (D→SU2)×OldField n) : G p≤β*J p+N*kernelCorrection s := by
    have hi := (historyCost_bounds (doubleIndex n) hb.le (by norm_num : (0:ℝ)≤4) 0 (U p.1) p.2).2
    have ho := sum_le_sum (s:=(univ : Finset (Link 4 n))) (fun l _=>
      relativeKernelCost_le hs (mean (U p.1) l) (V l))
    rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ] at ho
    change _≤s*softPenalty V (U p.1)+_ at ho
    change historyCost (doubleIndex n) 0 β 4 (U p.1,p.2)+
        (β*(0:ℝ)+∑l : Link 4 n,relativeKernelCost s (mean (U p.1) l) (V l))≤
      β*(historyAction (doubleIndex n) 0 4 (U p.1,p.2)+4*softPenalty V (U p.1))+N*kernelCorrection s
    dsimp only [s,N] at ho ⊢
    linarith only [hi,ho]
  have hM (p : (D→SU2)×OldField n) (hp : p∈O) : M p.1=1 := by
    change badMask θ B (U p.1)=1
    apply Finset.prod_eq_one
    intro x hx
    let y : B := ⟨x,hx⟩
    have hfY := Set.mem_iInter.mp hp.2 y
    have hY : θ≤‖chord (basedPlaquette (U p.1) x (x,a y))‖ := hθle.trans hfY.le
    have hgood := WilsonFieldPartition.cellGood_le_plaquetteGood θ x (a y) (U p.1)
    rw [WilsonFieldPartition.plaquetteGood_zero hθ (x,a y) (U p.1) hY] at hgood
    have hzero := le_antisymm hgood (WilsonFieldPartition.cellGood_bounds θ x (U p.1)).1
    rw [hzero,sub_zero]
  have hG : Continuous G := by
    exact ((historyCost (doubleIndex n) 0 β 4).continuous.comp
      ((hU.comp continuous_fst).prodMk continuous_snd)).add
      ((WilsonRegionalNormalization.continuous_cost β s 0 V).comp
        ((WilsonPinnedIntegral.continuous_updateFinset ξ D).comp continuous_fst))
  let F (p : (D→SU2)×OldField n) := M p.1*Real.exp (-G p)
  have hi : Integrable F ν := CompactTransferGap.IntegralKernel.integrable_continuous_fun ν
    ((M.continuous.comp continuous_fst).mul hG.neg.rexp)
  have hF (p : (D→SU2)×OldField n) : 0≤F p := mul_nonneg
    (WilsonRegionalBoundaryPayment.badMask_bounds θ B (U p.1)).1 (Real.exp_pos _).le
  have hn : c*Real.exp (-β*(m-5*δ/8))≤∫p,F p ∂ν := by
    have h := setIntegral_mono_on (integrable_const (Real.exp (-β*(m-5*δ/8)))).integrableOn
      hi.integrableOn hO.measurableSet
      (fun p hp=>by
        change _≤M p.1*Real.exp (-G p)
        rw [hM p hp,one_mul]
        apply Real.exp_le_exp.mpr
        have hJ : J p<m-3*δ/4 := hp.1
        have hJ' := mul_le_mul_of_nonneg_left hJ.le hb.le
        linarith only [hcost p,hC',hJ'])
    rw [setIntegral_const,smul_eq_mul] at h
    exact h.trans (setIntegral_le_integral hi (ae_of_all _ hF))
  have hc' := (div_le_iff₀ (show 0<δ/8 by positivity)).mp ((le_max_right _ _).trans hβ)
  have hn' : Real.exp (-β*(m-δ/2))≤∫p,F p ∂ν := by
    apply (le_trans _ hn)
    rw [←Real.exp_log hc,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hc',neg_le_abs (Real.log c)]
  have hfold : (∫p,F p ∂ν)=∫u : D→SU2,M u*P (U u)*L u := by
    rw [integral_prod _ hi]
    apply integral_congr_ae
    exact ae_of_all _ (fun u=>by
      have h₀ (x : OldField n) : F (u,x)=
          (M u*L u)*Real.exp (-historyCost (doubleIndex n) 0 β 4 (U u,x)) := by
        change M u*Real.exp (-(historyCost (doubleIndex n) 0 β 4 (U u,x)+
          cost β s (0 : C(Field (doubleIndex n),ℝ)) V (Function.updateFinset ξ D u)))=_
        rw [neg_add,Real.exp_add]
        change _=(M u*Real.exp (-cost β s (0 : C(Field (doubleIndex n),ℝ)) V (Function.updateFinset ξ D u)))*_
        ring
      have hI := integral_exp_neg_historyCost (doubleIndex n) 0 β 4 (U u)
      change (∫x : OldField n,Real.exp (-historyCost (doubleIndex n) 0 β 4 (U u,x)))=P (U u) at hI
      simp_rw [h₀]
      rw [integral_const_mul,hI]
      change M u*L u*P (U u)=M u*P (U u)*L u
      ring)
  have hZ : Z≤Real.exp (-β*m) := by
    have hp (u : D→SU2) : boundaryWeight β s E V D ξ u≤Real.exp (-β*m) := by
      have h := sum_le_sum (s:=(univ : Finset (Link 4 n))) (fun l _=>
        relativeKernelCost_ge hs (norm_mean_le (U u) l) (V l))
      rw [←mul_sum] at h
      change s*softPenalty V (U u)≤_ at h
      have hm := mul_le_mul_of_nonneg_left (href u) hb.le
      change Real.exp (-(β*E (U u)+_))≤_
      apply Real.exp_le_exp.mpr
      dsimp only [s] at h
      linarith only [h,hm]
    have hh := integral_mono (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume
      (boundaryWeight β s E V D ξ).continuous) (integrable_const _) hp
    change (∫u : D→SU2,boundaryWeight β s E V D ξ u)≤_
    simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using hh
  have hP : 0<P 1 := relativeDensity_pos (doubleIndex n) 0 β 4 1
  have hZ₀ : 0<Z := boundaryPartition_pos β s E V D ξ
  have hq : Real.exp (β*δ/2)≤(∫u : D→SU2,M u*P (U u)*L u)/(P 1*Z) := by
    apply (le_div_iff₀ (mul_pos hP hZ₀)).mpr
    calc
      _≤Real.exp (β*δ/2)*Real.exp (-β*m) := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left hZ₀.le (relativeDensity_le_one (doubleIndex n) 0 hb.le (by norm_num) 1) |>.trans hZ)
        (Real.exp_pos _).le
      _=Real.exp (-β*(m-δ/2)) := by rw [←Real.exp_add]; congr 1; ring
      _≤_ := hfold ▸ hn'
  change Real.exp (β*δ/2)≤(∫u : D→SU2,M u*currentWeight n s A V (Function.updateFinset ξ D u))/(v*Z)
  rw [←div_div,←integral_div] at hq ⊢
  apply hq.trans_eq
  apply congrArg (fun x : ℝ=>x/Z)
  apply integral_congr_ae
  exact ae_of_all _ (fun u=>by
    let v₀ := currentWeight n s A V (Function.updateFinset ξ D u)
    change M u*P (U u)*L u/P 1=M u*v₀/v
    calc
      _=M u*(P (U u)*L u/P 1) := by ring
      _=M u*(v₀/v) := congrArg (fun x : ℝ=>M u*x) (regional_first_prior_weight n β V D ξ u)
      _=_ := by ring)

end Mettapedia.QuantumTheory.YangMills.WilsonKernelSourcedCore
