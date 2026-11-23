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
It bounds the marked bad integral by a thermal exponential times the
unmasked integral at twice the source strength, under the same Wilson
prefix and exterior cutoff. The estimates involve only the selected
incoming means and the outgoing means at an unsourced core maximizer.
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
          Real.exp (2*s*d)*Real.exp ((2:ℝ)^89*(s+1)*(2*d)) by rw [←Real.exp_add]; congr 1; ring]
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

set_option maxHeartbeats 1600000 in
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
  let W := Function.updateFinset p.2 D w
  have hR : 0<R := div_pos (corePeak_pos n D G (jointSource_pos n j s β t V T) p.1 p.2)
    (corePeak_pos n D F (jointKernel_pos n s V) p.1 p.2)
  have hf (u : D→SU2) : 0<f u := twoKernel_pos n s p.1 V _
  have hs₀ : 0<s := zero_lt_one.trans_le hs
  have ht₀ : 0≤WilsonKineticResponse.sourceRate := ht.trans htmax
  obtain ⟨z,_,hz₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty g.continuous.continuousOn
  have hz (u : D→SU2) : g u≤g z := hz₀ (Set.mem_univ u)
  let Z := Function.updateFinset p.2 D z
  have hZW (i : RootIndex n) (hi : i∉D) : Z i=W i := by
    simp only [Z,W,Function.updateFinset,dite_eq_right hi]
  have hexterior (U : RootConfig n) (hU : ∀i∉D,U i=W i) (i : RootIndex n) (hi : i∉D) :
      U i=p.2 i := by simpa only [W,Function.updateFinset,dite_eq_right hi] using hU i hi
  have hU₀ (U : RootConfig n) (hU : ∀i∉D,U i=W i) :
      twoKernel n s p.1 V U≤twoKernel n s p.1 V W := by
    have h := hw (fun i : D=>U i)
    change twoKernel n s p.1 V (Function.updateFinset p.2 D (fun i : D=>U i))≤_ at h
    rwa [update_eq_of_exterior n D p.2 U (hexterior U hU)] at h
  have hUₜ (U : RootConfig n) (hU : ∀i∉D,U i=W i) :
      sourcedKernel n j s β t p.1 V T U≤sourcedKernel n j s β t p.1 V T Z := by
    have h := hz (fun i : D=>U i)
    change sourcedKernel n j s β t p.1 V T (Function.updateFinset p.2 D (fun i : D=>U i))≤_ at h
    rwa [update_eq_of_exterior n D p.2 U (hexterior U hU)] at h
  have hshift := (source_peak_shift_le n j hs₀ hβ hwidth ht htmax p.1 V T D W Z hZW hU₀ hUₜ hX).2
  have hlog : Real.log R≤(1+(4:ℝ)/1000000000)*(t*β)*sourceValue n j V T W := by
    change Real.log (corePeak n D G p/corePeak n D F p)≤_
    rw [coreFiber_maximum_eq n D F (jointKernel_pos n s V) p w hw,
      coreFiber_maximum_eq n D G (jointSource_pos n j s β t V T) p z hz]
    have hgp : 0<g z := sourcedKernel_pos n j s β t p.1 V T Z
    change Real.log (g z/f w)≤_
    rw [Real.log_div hgp.ne' (hf w).ne']
    exact hshift
  have hlow (u : D→SU2) : (f w*R)*Real.exp (-(jointPeakScale s+s)*distanceCost u w)≤g₂ u := by
    let U := Function.updateFinset p.2 D u
    let m := distanceCost u w
    have hm : 0≤m := distanceCost_nonneg u w
    have hsym : distanceCost W U=m := by
      unfold m
      have hnorm : (∑i,‖quaternion (W i)-quaternion (U i)‖^2)=
          ∑i,‖quaternion (U i)-quaternion (W i)‖^2 :=
        sum_congr rfl (fun i _=>congrArg (fun x : ℝ=>x^2) (norm_sub_rev _ _))
      have he : distanceCost W U=distanceCost U W := by
        linarith only [hnorm,chord_mass_eq_distance W U,chord_mass_eq_distance U W]
      rw [he]
      exact distanceCost_update D p.2 u w
    have hv := sourceValue_supporting_upper n j V T U W
    rw [hsym] at hv
    have hcoeff : 0≤(1+(4:ℝ)/1000000000)*(t*β) := by positivity
    have hcost := mul_le_mul_of_nonneg_left hv hcoeff
    have hdebit := mul_le_mul_of_nonneg_right (source_debit hβ hwidth htmax) hm
    have htail : Real.log R≤(2*t)*β*sourceValue n j V T U+s*m := by
      have hnon := mul_nonneg (mul_nonneg ht hβ)
        (show 0≤sourceValue n j V T U from integerEnergy_nonneg j T _)
      nlinarith only [hlog,hcost,hdebit,hnon,mul_nonneg hs₀.le hm]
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
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (show Continuous
        (fun u : D→SU2=>(f w*R)*Real.exp (-(jointPeakScale s+s)*distanceCost u w)) by
          unfold distanceCost
          fun_prop))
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
  let M : C(D→SU2,ℝ) := ⟨fun u=>badMask θ B (U u),by
    unfold badMask
    apply continuous_finsetProd
    intro x _
    exact continuous_const.sub ((continuous_cellGood θ x).comp
      ((continuous_rootedSection n V).comp (WilsonPinnedIntegral.continuous_updateFinset p.2 D)))⟩
  have hs₀ : 0<s := zero_lt_one.trans_le hs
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
        exact prod_le_one (fun x _=>sub_nonneg.mpr (cellGood_bounds θ x (U u)).2)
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
  change (∫u : D→SU2,(M*g) u)≤(2:ℝ)^(808*D.card)*L*((∫u : D→SU2,f u)*R p)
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
  apply prod_le_prod (fun l _=>(rho_pos s (mean U l) (V l)).le)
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

end Mettapedia.QuantumTheory.YangMills.WilsonKernelSourcedCore
