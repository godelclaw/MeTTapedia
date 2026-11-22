/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKernelConditionalCoercivity
import Mettapedia.QuantumTheory.YangMills.WilsonKernelGlobalJets
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizerHessian
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedThermalResponse
import Mettapedia.QuantumTheory.YangMills.WilsonRootNoiseBirth

/-!
# Locality of the conditional centre of the normalized SU(2) kernels

Fix the retained field and the current exterior. Compare the two core
maximizers for different previous fields by exchanging a patch of the
current roots. The incoming normalizations cancel from the comparison.
Each remaining outgoing term is a rectangle of the actual normalized
cost, with ordered products and their mixed change retained.

The squared displacement on the core is at most 144 times the squared
change of the incoming means, when their norms are at least 3/4.
On aligned rows the corresponding local estimate has incoming coefficient
288 and collar coefficient 18 * 452^2. The resulting weighted estimate
uses balls in the adjacency induced by the existing mean support.
If incoming means are within 1/128 of the reference and the fixed
exterior on incident rows has chord at most 33/64, the exchanged means
are aligned by an actual one-root comparison.

For fixed previous fields the cost of keeping the old maximizer under
the new input is at most 6 * s times the squared input change. A failed
incoming condition has an explicit witness in the previous row's full
alignment deficit or the current root's group potential. Both terms can
be evaluated in the adjacent joint law. The integrated older-field
variance and the normalized price of the exceptional region remain open.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology InnerProductSpace ContDiff

namespace Mettapedia.QuantumTheory.YangMills.WilsonKernelCenterLocality

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates
open SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedRooted SU2WilsonAveragedBlock SU2WilsonAveragedKernel
open SU2WilsonAveragedClassical SU2WilsonAveragedHaarQuadratic SU2WilsonAveragedRegional
open WilsonKernelConditionalCoercivity WilsonActionTaylor WilsonKernelGlobalJets

/-- A maximum in a specified current root core, with the actual exterior held fixed. -/
def IsCoreMaximum (n : ℕ) (s : ℝ) (q : RootIndex n → ℍ) (V : Field n)
    (D : Finset (RootIndex n)) (w : RootConfig n) : Prop :=
  ∀ u : RootConfig n, (∀ i∉D, u i=w i) → profile n s q V u≤profile n s q V w

/-- Choose a maximum of the actual profile in any declared subfiber. -/
theorem exists_coreMaximum (n : ℕ) (s : ℝ) (q : RootIndex n → ℍ) (V : Field n)
    (D : Finset (RootIndex n)) (ξ : RootConfig n) :
    ∃ w : RootConfig n, (∀ i∉D, w i=ξ i) ∧ IsCoreMaximum n s q V D w := by
  obtain ⟨z,hz,_⟩ := WilsonSourceCoreEntropy.exists_peak D
    (profile n s q V) (profile_pos n s q V) ξ
  let w := Function.updateFinset ξ D z
  have hw (i : RootIndex n) (hi : i∉D) : w i=ξ i := by
    simp only [w,Function.updateFinset,dite_eq_right hi]
  refine ⟨w,hw,?_⟩
  intro u hu
  have he : Function.updateFinset ξ D (fun i : D=>u i)=u := by
    funext i
    by_cases hi : i∈D
    · simp only [Function.updateFinset,dite_eq_left hi]
    · simp only [Function.updateFinset,dite_eq_right hi]
      exact ((hu i hi).trans (hw i hi)).symm
  have h := hz (fun i : D=>u i)
  change profile n s q V (Function.updateFinset ξ D (fun i : D=>u i))≤profile n s q V w at h
  rwa [he] at h

/-- Replace exactly the declared root coordinates. -/
def patch {n : ℕ} (R : Finset (RootIndex n)) (u v : RootConfig n) : RootConfig n :=
  Function.updateFinset u R (fun i : R => v i)

@[simp] lemma patch_mem {n : ℕ} (R : Finset (RootIndex n)) (u v : RootConfig n)
    {i : RootIndex n} (hi : i∈R) : patch R u v i=v i := by
  simp only [patch,Function.updateFinset,dite_eq_left hi]

@[simp] lemma patch_out {n : ℕ} (R : Finset (RootIndex n)) (u v : RootConfig n)
    {i : RootIndex n} (hi : i∉R) : patch R u v i=u i := by
  simp only [patch,Function.updateFinset,dite_eq_right hi]

private lemma patch_eq_right {n : ℕ} (D : Finset (RootIndex n)) (w w' : RootConfig n)
    (h : ∀i∉D,w i=w' i) : patch D w w'=w' := by
  funext i
  by_cases hi : i∈D
  · exact patch_mem _ _ _ hi
  · rw [patch_out _ _ _ hi,h i hi]

private lemma chord_sq_eq_potential (u w : SU2) :
    ‖quaternion u-quaternion w‖^2=2*potential (u*w⁻¹) := by
  rw [←norm_relative_chord,norm_quaternion_sub_one_sq]

/-- The rooted outgoing Hamiltonian with all next-kernel normalizers. -/
def outgoing (n : ℕ) (s : ℝ) (V : Field n) (u : RootConfig n) : ℝ :=
  nextCost n s V (fun e=>quaternion (rootedSection n V u e))

/-- The cost combination left by comparing both peaks to the two patch exchanges. -/
def exchangeCost (n : ℕ) (s : ℝ) (V : Field n) (R : Finset (RootIndex n))
    (w w' : RootConfig n) : ℝ :=
  outgoing n s V (patch R w w') + outgoing n s V (patch R w' w) -
    outgoing n s V w - outgoing n s V w'

private lemma profileCost_patch_eq (n : ℕ) (s : ℝ) (q : RootIndex n→ℍ) (V : Field n)
    (R : Finset (RootIndex n)) (w w' : RootConfig n) :
    profileCost n s q V (patch R w w')-profileCost n s q V w=
      (-s)*(∑ i∈R,⟪quaternion (w' i)-quaternion (w i),q i⟫_ℝ)+
        outgoing n s V (patch R w w')-outgoing n s V w := by
  have hsum : (∑ i, pairing (patch R w w' i) (q i))-(∑ i,pairing (w i) (q i)) =
       ∑i∈R,⟪quaternion (w' i)-quaternion (w i),q i⟫_ℝ := by
    rw [←sum_sub_distrib]
    have hz : (∑i∈R,(pairing (patch R w w' i) (q i)-pairing (w i) (q i))) =
        ∑i : RootIndex n,(pairing (patch R w w' i) (q i)-pairing (w i) (q i)) := by
      apply sum_subset (subset_univ R)
      intro i _ hi
      rw [patch_out _ _ _ hi,sub_self]
    rw [←hz]
    apply sum_congr rfl
    intro i hi
    rw [patch_mem _ _ _ hi,inner_sub_left]
    rfl
  unfold profileCost outgoing
  have h := congrArg (fun z : ℝ=>(-s)*z) hsum
  simp only [mul_sub] at h
  linarith only [h]

/-- The two patch comparisons leave exactly a local incoming pairing and an
outgoing rectangle. In particular all incoming normalizers cancel. -/
theorem paired_patch_growth {s : ℝ} (hs : 0<s) (n : ℕ)
    (q q' : RootIndex n→ℍ) (V : Field n)
    (D R : Finset (RootIndex n)) (hR : R⊆D) (w w' : RootConfig n)
    (hw : IsCoreMaximum n s q V D w) (hw' : IsCoreMaximum n s q' V D w')
    (hq : ∀i∈D,(3/4:ℝ)≤‖q i‖) (hq' : ∀i∈D,(3/4:ℝ)≤‖q' i‖) :
    (s/12)*(∑i∈R,‖quaternion (w' i)-quaternion (w i)‖^2)≤
      s*(∑i∈R,⟪quaternion (w' i)-quaternion (w i),q' i-q i⟫_ℝ)+
        exchangeCost n s V R w w' := by
  have hqR (i : RootIndex n) (hi : i∈R) := hq i (hR hi)
  have hqR' (i : RootIndex n) (hi : i∈R) := hq' i (hR hi)
  have hwR : IsCoreMaximum n s q V R w :=
    fun u hu => hw u (fun i hi=>hu i (fun hir=>hi (hR hir)))
  have hwR' : IsCoreMaximum n s q' V R w' :=
    fun u hu => hw' u (fun i hi=>hu i (fun hir=>hi (hR hir)))
  have hu (i : RootIndex n) (hi : i∉R) := patch_out R w w' hi
  have hv (i : RootIndex n) (hi : i∉R) := patch_out R w' w hi
  have h₁ := profile_fiber_growth hs n q V R w hwR hqR (patch R w w') hu
  have h₂ := profile_fiber_growth hs n q' V R w' hwR' hqR' (patch R w' w) hv
  have h₁' : (s/12)*(∑i∈R,potential (w' i*(w i)⁻¹)) ≤
      profileCost n s q V (patch R w w')-profileCost n s q V w := by
    have h := profileCost_log n s q V (patch R w w')
    have h' := profileCost_log n s q V w
    have hh : (∑i∈R,potential (patch R w w' i*(w i)⁻¹))=
        ∑i∈R,potential (w' i*(w i)⁻¹) :=
      sum_congr rfl (fun i hi=>by rw [patch_mem R w w' hi])
    rw [hh] at h₁
    linarith only [h₁,h,h']
  have h₂' : (s/12)*(∑i∈R,potential (w i*(w' i)⁻¹)) ≤
      profileCost n s q' V (patch R w' w)-profileCost n s q' V w' := by
    have h := profileCost_log n s q' V (patch R w' w)
    have h' := profileCost_log n s q' V w'
    have hh : (∑i∈R,potential (patch R w' w i*(w' i)⁻¹))=
        ∑i∈R,potential (w i*(w' i)⁻¹) :=
      sum_congr rfl (fun i hi=>by rw [patch_mem R w' w hi])
    rw [hh] at h₂
    linarith only [h₂,h,h']
  have hsquares : (∑i∈R,‖quaternion (w' i)-quaternion (w i)‖^2)=
      (∑i∈R,potential (w' i*(w i)⁻¹))+(∑i∈R,potential (w i*(w' i)⁻¹)) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have ha := chord_sq_eq_potential (w' i) (w i)
    have hb := chord_sq_eq_potential (w i) (w' i)
    rw [norm_sub_rev] at hb
    linarith only [ha,hb]
  have hpair : (∑i∈R,⟪quaternion (w' i)-quaternion (w i),q' i-q i⟫_ℝ)=
      -(∑i∈R,⟪quaternion (w' i)-quaternion (w i),q i⟫_ℝ)-
        (∑i∈R,⟪quaternion (w i)-quaternion (w' i),q' i⟫_ℝ) := by
    rw [←sum_neg_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [inner_sub_right,inner_sub_left]
    ring
  rw [profileCost_patch_eq] at h₁' h₂'
  rw [hsquares,hpair]
  unfold exchangeCost
  linarith only [h₁',h₂']

/-- A local perturbation of the incoming centers has bounded squared
response throughout the full current core. -/
theorem coreMaximum_stability {s : ℝ} (hs : 0<s) (n : ℕ)
    (q q' : RootIndex n→ℍ) (V : Field n) (D : Finset (RootIndex n))
    (w w' : RootConfig n) (hExt : ∀ i∉D,w i=w' i)
    (hw : IsCoreMaximum n s q V D w) (hw' : IsCoreMaximum n s q' V D w')
    (hq : ∀i∈D,(3/4:ℝ)≤‖q i‖) (hq' : ∀i∈D,(3/4:ℝ)≤‖q' i‖) :
    (∑i∈D,‖quaternion (w' i)-quaternion (w i)‖^2)≤
      144*∑i∈D,‖q' i-q i‖^2 := by
  have h := paired_patch_growth hs n q q' V D D subset_rfl w w' hw hw' hq hq'
  have ha := patch_eq_right D w w' hExt
  have hb := patch_eq_right D w' w (fun i hi=>(hExt i hi).symm)
  simp only [exchangeCost,ha,hb] at h
  have hf : (∑i∈D,‖quaternion (w' i)-quaternion (w i)‖^2)/12≤
        ∑i∈D,⟪quaternion (w' i)-quaternion (w i),q' i-q i⟫_ℝ := by
    apply (mul_le_mul_iff_right₀ hs).mp
    nlinarith only [h]
  have hn (i : RootIndex n) :
      ⟪quaternion (w' i)-quaternion (w i),q' i-q i⟫_ℝ ≤
        ‖quaternion (w' i)-quaternion (w i)‖^2/24+6*‖q' i-q i‖^2 := by
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (by nlinarith only [sq_nonneg (‖quaternion (w' i)-quaternion (w i)‖-12*‖q' i-q i‖)]))
  refine (by
    have hh := sum_le_sum (s:=D) (fun i _=>hn i)
    rw [sum_add_distrib,←sum_div,←mul_sum] at hh
    linarith only [hh,hf])


open WilsonRegionalMinimum (kernel_input_modulus chordDistance)
open SU2WilsonAveragedPaths (mean)
open scoped RealInnerProductSpace

/-- The actual core center stays near its root reference when the incoming
mean is near that reference. The comparison changes just one root. -/
theorem coreMaximum_chord_one {s : ℝ} (hs : 0<s) (n : ℕ)
    (q : RootIndex n→ℍ) (V : Field n) (D : Finset (RootIndex n)) (w : RootConfig n)
    (hw : IsCoreMaximum n s q V D w) (i : RootIndex n) (hi : i∈D)
    (hqi : ‖q i-1‖≤1/128) :
    ‖quaternion (w i)-1‖≤33/64 := by
  let u := patch ({i} : Finset (RootIndex n)) w 1
  let d := ‖quaternion (w i)-1‖
  have hu (j : RootIndex n) (hj : j∉D) : u j=w j := by
    apply patch_out
    intro hj'
    apply hj
    exact ((mem_singleton.mp hj') : j=i) ▸ hi
  have hmin := Real.log_le_log (profile_pos n s q V u) (hw u hu)
  have hpc : profileCost n s q V w≤profileCost n s q V u := by
    rw [profileCost_log,profileCost_log]
    linarith only [hmin]
  have he := profileCost_patch_eq n s q V ({i} : Finset (RootIndex n)) w (1 : RootConfig n)
  simp only [sum_singleton,Pi.one_apply,quaternion_one] at he
  have hd : (∑j,chordDistance (w j) (u j))=d := by
    rw [sum_eq_single i]
    · simp [u,patch_mem,chordDistance,d]
    · intro j _ hj
      simp [u,patch_out,chordDistance,hj]
    · simp
  have hk := kernel_input_modulus n hs.le V w u
  rw [hd] at hk
  have hOut : outgoing n s V u-outgoing n s V w≤s*d/4 := by
    unfold outgoing
    rw [nextCost_log,nextCost_log]
    linarith only [(abs_le.mp hk).2]
  have hpair : ⟪(1:ℍ)-quaternion (w i),q i⟫_ℝ≤d/4 := by
    change profileCost n s q V u-profileCost n s q V w=
      (-s)*⟪(1:ℍ)-quaternion (w i),q i⟫_ℝ+outgoing n s V u-outgoing n s V w at he
    apply (mul_le_mul_iff_right₀ hs).mp
    nlinarith only [he,hpc,hOut]
  have hd0 : 0≤d:=norm_nonneg _
  have hdot : ⟪(1:ℍ)-quaternion (w i),(1:ℍ)⟫_ℝ=d^2/2 := by
    have hh := norm_sub_sq_real (quaternion (w i)) (1:ℍ)
    rw [norm_quaternion,norm_one] at hh
    rw [inner_sub_left,real_inner_self_eq_norm_sq,norm_one]
    dsimp only [d]
    linarith only [hh]
  have heta : |⟪(1:ℍ)-quaternion (w i),q i-1⟫_ℝ|≤d*(1/128) := by
    exact (abs_real_inner_le_norm _ _).trans
      (by rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left hqi hd0)
  have hsum : ⟪(1:ℍ)-quaternion (w i),q i⟫_ℝ =
      d^2/2+⟪(1:ℍ)-quaternion (w i),q i-1⟫_ℝ := by
    rw [inner_sub_right,hdot]
    ring
  change d≤_
  nlinarith only [hpair,hd0,(abs_le.mp heta).1,hsum]

/-- The unit-ball halfspace for the actual outgoing kernel center. -/
def alignedAnnulus (v : SU2) : Set ℍ :=
  {x | ‖x‖≤1 ∧ (1/2:ℝ)≤⟪quaternion v,x⟫_ℝ}

private lemma alignedAnnulus_convex (v : SU2) : Convex ℝ (alignedAnnulus v) := by
  intro x hx y hy a b ha hb hab
  have hx' : ‖x‖≤1 ∧ (1/2:ℝ)≤⟪quaternion v,x⟫_ℝ := hx
  have hy' : ‖y‖≤1 ∧ (1/2:ℝ)≤⟪quaternion v,y⟫_ℝ := hy
  constructor
  · have h₀ := norm_add_le (a • x) (b • y)
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb] at h₀
    exact h₀.trans ((add_le_add (mul_le_mul_of_nonneg_left hx'.1 ha)
      (mul_le_mul_of_nonneg_left hy'.1 hb)).trans_eq (by simp [hab]))
  · rw [inner_add_right,inner_smul_right,inner_smul_right]
    have h₁ := mul_le_mul_of_nonneg_left hx'.2 ha
    have h₂ := mul_le_mul_of_nonneg_left hy'.2 hb
    nlinarith only [h₁,h₂,hab]

open SU2WilsonAveragedHessian (radialZ radialMean hasDerivAt_log_radialZ)
open SU2WilsonAveragedNormalizerHessian
  (hasDerivAt_deriv_radialRemainder radialRemainder_second_le_fourSixteen radialVariance_nonneg
    hasDerivAt_radialMean_variance)

private lemma fderiv_logZ_radial (s : ℝ) {x : ℍ} (hx : x≠0) :
    fderiv ℝ (fun q=>Real.log (Z s q)) x=
      innerSL ℝ ((s*radialMean s ‖x‖) • (‖x‖⁻¹ • x)) := by
  have hx₀ := norm_ne_zero_iff.mpr hx
  have hnorm := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hx₀)
  have hf : (fun y : ℍ=>Real.sqrt (‖y‖^2))=(fun y=>‖y‖) :=
    funext (fun y=>Real.sqrt_sq (norm_nonneg y))
  have hd : (1/(2*Real.sqrt (‖x‖^2)):ℝ) • (2 • innerSL ℝ x)=‖x‖⁻¹ • innerSL ℝ x := by
    rw [Real.sqrt_sq (norm_nonneg _),two_smul,smul_add,←add_smul]
    congr 1
    field_simp
    norm_num
  rw [hf,hd] at hnorm
  have hr := (hasDerivAt_log_radialZ s ‖x‖).comp_hasFDerivAt x hnorm
  have he : ((fun r=>Real.log (radialZ s r)) ∘ (fun q : ℍ=>‖q‖))=(fun q=>Real.log (Z s q)) := by
    funext q
    change Real.log (radialZ s ‖q‖)=Real.log (Z s q)
    rw [Z_eq_radial]
    rfl
  rw [←he,hr.fderiv,smul_smul,smul_smul,map_smul]

private lemma radial_slope_le (s t : ℝ) (hs : 0≤s) (ht : 0≤t) : |s*radialMean s t|≤s := by
  rw [abs_of_nonneg (mul_nonneg hs (SU2WilsonAveragedThermalResponse.radialMean_nonneg hs ht))]
  exact (mul_le_mul_of_nonneg_left (SU2WilsonAveragedHessian.radialMean_le_one s t) hs).trans_eq
    (mul_one _)

private lemma radial_slope_lipschitz {s : ℝ} (hs : 0≤s) {r t : ℝ}
    (hr : (1/2:ℝ)≤r) (ht : (1/2:ℝ)≤t) :
    |s*radialMean s r-s*radialMean s t|≤416*|r-t| := by
  let f := fun u=>s*radialMean s u
  have hd (u : ℝ) := (hasDerivAt_radialMean_variance s u).const_mul s
  have hbd (u : ℝ) (hu : u∈Set.Ici (1/2:ℝ)) : ‖fderiv ℝ f u‖≤416 := by
    rw [←norm_deriv_eq_norm_fderiv]
    change ‖deriv (fun u=>s*radialMean s u) u‖≤416
    rw [(hd u).deriv,Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity [radialVariance_nonneg (s*u)])]
    have h := (radialRemainder_second_le_fourSixteen hs hu).2
    rw [(hasDerivAt_deriv_radialRemainder s u).deriv] at h
    nlinarith only [h]
  have h := (convex_Ici (1/2:ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun u _=>(hd u).differentiableAt) hbd ht hr
  simpa only [f,Real.norm_eq_abs] using h

private lemma unit_norm (x : ℍ) (hx : 0<‖x‖) : ‖‖x‖⁻¹ • x‖=1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hx.le),inv_mul_cancel₀ hx.ne']

private lemma unit_lipschitz {x y : ℍ} (hx : (1/2:ℝ)≤‖x‖) (hy : (1/2:ℝ)≤‖y‖) :
    ‖‖x‖⁻¹ • x-‖y‖⁻¹ • y‖≤4*‖x-y‖ := by
  let r := ‖x‖
  let t := ‖y‖
  have hr : 0<r:=by linarith
  have ht : 0<t:=by linarith
  have h : r⁻¹ • x-t⁻¹ • y=r⁻¹ • (x-y)+(r⁻¹-t⁻¹) • y := by
    simp only [smul_sub,sub_smul]
    abel
  change ‖r⁻¹ • x-t⁻¹ • y‖≤_
  rw [h]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le)]
  change r⁻¹*‖x-y‖+|r⁻¹-t⁻¹| * t≤_
  have he : |r⁻¹-t⁻¹| * t=r⁻¹*|t-r| := by
    calc
      _=|(r⁻¹-t⁻¹)*t| :=by rw [abs_mul,abs_of_pos ht]
      _=|r⁻¹*(t-r)| := congrArg abs (by field_simp)
      _=_ :=by rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hr.le)]
  rw [he]
  have hb : r⁻¹≤2 := by
    rw [inv_le_comm₀ hr (by norm_num)]
    simpa only [one_div,r] using hx
  have hn : |t-r|≤‖x-y‖ := by
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  calc
    _≤r⁻¹*‖x-y‖+r⁻¹*‖x-y‖:=add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hr.le))
    _≤4*‖x-y‖:=by linarith only [mul_le_mul_of_nonneg_right hb (norm_nonneg (x-y))]

private lemma kernelCost_gradient_lipschitz {s : ℝ} (hs : 1≤s)
    (v : SU2) {x y : ℍ} (hx : x∈alignedAnnulus v) (hy : y∈alignedAnnulus v) :
    ‖fderiv ℝ (fun q : ℍ=>relativeKernelCost s q v) x-
      fderiv ℝ (fun q : ℍ=>relativeKernelCost s q v) y‖≤(420*s)*‖x-y‖ := by
  have hhalf {z : ℍ} (hz : z∈alignedAnnulus v) : (1/2:ℝ)≤‖z‖ := by
    have hh := (le_abs_self ⟪quaternion v,z⟫_ℝ).trans (abs_real_inner_le_norm _ _)
    rw [norm_quaternion,one_mul] at hh
    exact hz.2.trans hh
  have hx₀ : 0<‖x‖ := by linarith only [hhalf hx]
  have hy₀ : 0<‖y‖ := by linarith only [hhalf hy]
  rw [relativeKernelCost_fderiv,relativeKernelCost_fderiv,add_sub_add_left_eq_sub,
    fderiv_logZ_radial s (norm_ne_zero_iff.mp hx₀.ne'),fderiv_logZ_radial s (norm_ne_zero_iff.mp hy₀.ne'),
    ←map_sub,innerSL_apply_norm]
  let a := s*radialMean s ‖x‖
  let b := s*radialMean s ‖y‖
  let u := ‖x‖⁻¹ • x
  let w := ‖y‖⁻¹ • y
  change ‖a • u-b • w‖≤_
  have he : a • u-b • w=(a-b) • u+b • (u-w) := by simp only [sub_smul,smul_sub]; abel
  rw [he]
  apply (norm_add_le _ _).trans
  have hu : ‖u‖=1 := unit_norm x hx₀
  rw [norm_smul (a-b) u,norm_smul b (u-w),Real.norm_eq_abs,Real.norm_eq_abs,hu,mul_one]
  have hs₀ : 0≤s:=by linarith
  have h₁ : |a-b|≤416*‖x-y‖ :=
    (radial_slope_lipschitz hs₀ (hhalf hx) (hhalf hy)).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by norm_num))
  have h₂ := mul_le_mul (radial_slope_le s ‖y‖ hs₀ hy₀.le) (unit_lipschitz (hhalf hx) (hhalf hy))
    (norm_nonneg (u-w)) hs₀
  have h₃ := mul_le_mul_of_nonneg_right hs (norm_nonneg (x-y))
  linarith only [h₁,h₂,h₃]

/-- A mixed comparison for the four actual half-annulus centers. The
second term pays the change of the mean increment itself. -/
theorem kernelCost_rectangle {s : ℝ} (hs : 1≤s) (v : SU2)
    (x00 x10 x01 x11 : ℍ)
    (h00 : x00∈alignedAnnulus v) (h10 : x10∈alignedAnnulus v)
    (h01 : x01∈alignedAnnulus v) (h11 : x11∈alignedAnnulus v) {A B C : ℝ}
    (hA₀ : ‖x10-x00‖≤A) (hA₁ : ‖x11-x01‖≤A)
    (hB : ‖x01-x00‖≤B) (hC : ‖(x11-x10)-(x01-x00)‖≤C) :
    |relativeKernelCost s x11 v-relativeKernelCost s x10 v-
      (relativeKernelCost s x01 v-relativeKernelCost s x00 v)|≤
        (420*s)*A*B+(2*s)*C := by
  let f := fun q : ℍ=>relativeKernelCost s q v
  let X := fun t : ℝ=>x00+t • (x01-x00)
  let Y := fun t : ℝ=>x10+t • (x11-x10)
  let dx := x01-x00
  let dy := x11-x10
  let g := fun t : ℝ=>f (Y t)-f (X t)
  let g' := fun t : ℝ=>fderiv ℝ f (Y t) dy-fderiv ℝ f (X t) dx
  have hadd (a b : ℍ) (t : ℝ) : a+t • (b-a)=(1-t) • a+t • b := by module
  have hderiv (t : ℝ) : HasDerivAt g (g' t) t := by
    have hf := (kernelCost_smooth s v).differentiable (by simp)
    apply HasDerivAt.sub
    · exact (hf (Y t)).hasFDerivAt.comp_hasDerivAt t
        (by simpa only [one_smul,id_eq,dy,Y] using (((hasDerivAt_id t).smul_const dy).const_add x10))
    · exact (hf (X t)).hasFDerivAt.comp_hasDerivAt t
        (by simpa only [one_smul,id_eq,dx,X] using (((hasDerivAt_id t).smul_const dx).const_add x00))
  have hbd (t : ℝ) (ht : t∈Ico (0:ℝ) 1) :
      ‖g' t‖≤(420*s)*A*B+(2*s)*C := by
    have hXt : X t∈alignedAnnulus v := by
      rw [show X t=(1-t) • x00+t • x01 from hadd _ _ _]
      exact alignedAnnulus_convex v h00 h01 (sub_nonneg.mpr ht.2.le) ht.1 (by ring)
    have hYt : Y t∈alignedAnnulus v := by
      rw [show Y t=(1-t) • x10+t • x11 from hadd _ _ _]
      exact alignedAnnulus_convex v h10 h11 (sub_nonneg.mpr ht.2.le) ht.1 (by ring)
    have hm : Y t-X t=(1-t) • (x10-x00)+t • (x11-x01) := by
      dsimp only [X,Y]
      module
    have hn : ‖Y t-X t‖≤A := by
      rw [hm]
      have h := norm_add_le ((1-t) • (x10-x00)) (t • (x11-x01))
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le),
        Real.norm_of_nonneg ht.1] at h
      exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left hA₀ (sub_nonneg.mpr ht.2.le))
        (mul_le_mul_of_nonneg_left hA₁ ht.1)).trans_eq (by ring))
    let L := fderiv ℝ f (Y t)
    let K := fderiv ℝ f (X t)
    have hg : g' t=(L-K) dx+L (dy-dx) := by
      change L dy-K dx=(L-K) dx+L (dy-dx)
      simp only [sub_apply,map_sub]
      ring
    have hk := kernelCost_gradient_lipschitz hs v hYt hXt
    have hl := relativeKernelCost_first_bound s (Y t) v
    rw [abs_of_nonneg (by linarith : 0≤s)] at hl
    have hL : ‖L‖≤2*s:=hl
    have hK : ‖L-K‖≤(420*s)*A :=
      hk.trans (mul_le_mul_of_nonneg_left hn (by positivity [show 0≤s by linarith]))
    rw [hg]
    apply (norm_add_le _ _).trans
    exact add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hK hB (norm_nonneg dx) (by positivity [show 0≤s by linarith, (norm_nonneg _).trans hA₀])))
      ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hL hC (norm_nonneg (dy-dx)) (by positivity [show 0≤s by linarith])))
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _=>(hderiv t).hasDerivWithinAt) hbd
  have hx₀ : X 0=x00 := by simp [X]
  have hy₀ : Y 0=x10 := by simp [Y]
  have hx₁ : X 1=x01 := by simp [X]
  have hy₁ : Y 1=x11 := by simp [Y]
  dsimp only [g] at h
  rw [hx₀,hy₀,hx₁,hy₁,Real.norm_eq_abs] at h
  convert h using 2
  dsimp only [f]
  ring


open MaxwellAveragedBlock (Cell cellPoint)
open SU2WilsonAveragedSmallFieldHessian (rootedAmplitude)

private def firstLink {n : ℕ} (l : Link 4 n) (η : Cell 4) : Link 4 (doubleIndex n) :=
  (cellPoint l.1 η,l.2)

private def secondLink {n : ℕ} (l : Link 4 n) (η : Cell 4) : Link 4 (doubleIndex n) :=
  (cellPoint l.1 η+step l.2,l.2)

private def linkChord {n : ℕ} (V : Field n) (u w : RootConfig n) (e : Link 4 (doubleIndex n)) : ℝ :=
  ‖quaternion (rootedSection n V u e)-quaternion (rootedSection n V w e)‖

private def pairAverage {n : ℕ} (h : Link 4 (doubleIndex n)→ℝ) (l : Link 4 n) : ℝ :=
  (1/16:ℝ)*∑η : Cell 4,(h (firstLink l η)+h (secondLink l η))

private lemma pairAverage_nonneg {n : ℕ} (h : Link 4 (doubleIndex n)→ℝ) (hh : ∀e,0≤h e)
    (l : Link 4 n) : 0≤pairAverage h l :=
  mul_nonneg (by norm_num) (sum_nonneg (fun η _=>add_nonneg (hh _) (hh _)))

private lemma norm_pairMean_sub {n : ℕ} (U W : Field (doubleIndex n)) (l : Link 4 n) :
    ‖pairMean n (fun e=>quaternion (U e)) l-pairMean n (fun e=>quaternion (W e)) l‖≤
      pairAverage (fun e=>‖quaternion (U e)-quaternion (W e)‖) l := by
  simp only [pairMean,←smul_sub,←sum_sub_distrib,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0:ℝ)≤1/16),pairAverage,firstLink,secondLink]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro η _
  let e := firstLink l η
  let f := secondLink l η
  change ‖quaternion (U e)*quaternion (U f)-quaternion (W e)*quaternion (W f)‖ ≤ _
  have h :
      quaternion (U e)*quaternion (U f)-quaternion (W e)*quaternion (W f) =
        (quaternion (U e)-quaternion (W e))*quaternion (U f)+
          quaternion (W e)*(quaternion (U f)-quaternion (W f)) := by noncomm_ring
  rw [h]
  change _ ≤ ‖quaternion (U e)-quaternion (W e)‖+‖quaternion (U f)-quaternion (W f)‖
  simpa only [norm_mul,norm_quaternion,mul_one,one_mul] using norm_add_le
    ((quaternion (U e)-quaternion (W e))*quaternion (U f))
    (quaternion (W e)*(quaternion (U f)-quaternion (W f)))

private lemma rootedSection_patch_mem {n : ℕ} (V : Field n) (R : Finset (RootIndex n))
    (w w' : RootConfig n) (e : Link 4 (doubleIndex n))
    (he : ∃ i∈R, rootLink n i=e) :
    rootedSection n V (patch R w w') e=rootedSection n V w' e := by
  obtain ⟨i,hi,hie⟩ := he
  apply rootedSection_depends
  intro j hj
  have hj' : j=i := rootLink_injective n ((mem_rootSupport n e j).mp hj |>.trans hie.symm)
  subst j
  exact patch_mem _ _ _ hi

private lemma rootedSection_patch_out {n : ℕ} (V : Field n) (R : Finset (RootIndex n))
    (w w' : RootConfig n) (e : Link 4 (doubleIndex n))
    (he : ¬∃ i∈R,rootLink n i=e) :
    rootedSection n V (patch R w w') e=rootedSection n V w e := by
  apply rootedSection_depends
  intro j hj
  exact patch_out _ _ _ (fun h=>he ⟨j,h,(mem_rootSupport n e j).mp hj⟩)

private lemma rootedSection_patch_add {n : ℕ} (V : Field n) (R : Finset (RootIndex n))
    (w w' : RootConfig n) (e : Link 4 (doubleIndex n)) :
    quaternion (rootedSection n V w' e)=
      quaternion (rootedSection n V w e)+
        (quaternion (rootedSection n V (patch R w w') e)-quaternion (rootedSection n V w e))+
        (quaternion (rootedSection n V (patch R w' w) e)-quaternion (rootedSection n V w e)) := by
  by_cases he : ∃ i∈R,rootLink n i=e
  · rw [rootedSection_patch_mem V R w w' e he,rootedSection_patch_mem V R w' w e he]
    abel
  · rw [rootedSection_patch_out V R w w' e he,rootedSection_patch_out V R w' w e he]
    abel

private lemma pairMean_rectangle_increment {n : ℕ} (W : Link 4 (doubleIndex n)→ℍ)
    (A B : Link 4 (doubleIndex n)→ℍ) (l : Link 4 n) :
    (pairMean n (W+A+B) l-pairMean n (W+A) l)-
      (pairMean n (W+B) l-pairMean n W l)=
      (1/16:ℝ) • ∑η : Cell 4,(A (firstLink l η)*B (secondLink l η)+
        B (firstLink l η)*A (secondLink l η)) := by
  simp only [pairMean,←smul_sub,←sum_sub_distrib,Pi.add_apply,firstLink,secondLink]
  congr 1
  apply sum_congr rfl
  intro η _
  noncomm_ring

private lemma pairMean_rectangle_norm {n : ℕ} (W : Link 4 (doubleIndex n)→ℍ)
    (A B : Link 4 (doubleIndex n)→ℍ) (l : Link 4 n) :
    ‖(pairMean n (W+A+B) l-pairMean n (W+A) l)-
      (pairMean n (W+B) l-pairMean n W l)‖≤
      16*pairAverage (fun e=>‖A e‖) l*pairAverage (fun e=>‖B e‖) l := by
  rw [pairMean_rectangle_increment,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/16:ℝ))]
  let M := ∑η : Cell 4, (‖B (firstLink l η)‖+‖B (secondLink l η)‖)
  have hterm (η : Cell 4) :
      ‖A (firstLink l η)*B (secondLink l η)+B (firstLink l η)*A (secondLink l η)‖≤
      (‖A (firstLink l η)‖+‖A (secondLink l η)‖)*M := by
    have hB (ζ : Cell 4) : ‖B (firstLink l ζ)‖+‖B (secondLink l ζ)‖≤M := by
      exact single_le_sum (f:=fun y=>‖B (firstLink l y)‖+‖B (secondLink l y)‖)
        (fun _ _=>add_nonneg (norm_nonneg _) (norm_nonneg _)) (mem_univ ζ)
    have hb₁ : ‖B (firstLink l η)‖≤M := (le_add_of_nonneg_right (norm_nonneg _)).trans (hB η)
    have hb₂ : ‖B (secondLink l η)‖≤M := (le_add_of_nonneg_left (norm_nonneg _)).trans (hB η)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,add_mul,mul_comm ‖B (firstLink l η)‖]
    exact add_le_add (mul_le_mul_of_nonneg_left hb₂ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hb₁ (norm_nonneg _))
  calc
    _≤(1/16:ℝ)*∑η : Cell 4,(‖A (firstLink l η)‖+‖A (secondLink l η)‖)*M :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum (fun η _=>hterm η))) (by norm_num)
    _=_ := by rw [←sum_mul]; dsimp only [M,pairAverage]; ring

private def rowCost (n : ℕ) (s : ℝ) (V : Field n) (u : RootConfig n) (l : Link 4 n) : ℝ :=
  relativeKernelCost s (mean (rootedSection n V u) l) (V l)

/-- Exact mixed comparison for each outgoing row. The smallness premise is
on the four means in the exchange, where the bound is needed. -/
private theorem rowCost_exchange_bound (n : ℕ) {s : ℝ} (hs : 1≤s) (V : Field n)
    (R : Finset (RootIndex n)) (w w' : RootConfig n) (l : Link 4 n)
    (h₀ : mean (rootedSection n V w) l∈alignedAnnulus (V l))
    (h₁ : mean (rootedSection n V (patch R w w')) l∈alignedAnnulus (V l))
    (h₂ : mean (rootedSection n V (patch R w' w)) l∈alignedAnnulus (V l))
    (h₃ : mean (rootedSection n V w') l∈alignedAnnulus (V l)) :
    rowCost n s V (patch R w w') l+rowCost n s V (patch R w' w) l-
      rowCost n s V w l-rowCost n s V w' l≤
      (452*s)*pairAverage (linkChord V (patch R w w') w) l*
        pairAverage (linkChord V (patch R w' w) w) l := by
  let U := rootedSection n V w
  let P := rootedSection n V (patch R w w')
  let Q := rootedSection n V (patch R w' w)
  let W := rootedSection n V w'
  let H := fun e=>quaternion (U e)
  let A := fun e=>quaternion (P e)-quaternion (U e)
  let B := fun e=>quaternion (Q e)-quaternion (U e)
  have hP : (fun e=>quaternion (P e))=H+A := by
    funext e
    dsimp only [H,A,Pi.add_apply]
    abel
  have hQ : (fun e=>quaternion (Q e))=H+B := by
    funext e
    dsimp only [H,B,Pi.add_apply]
    abel
  have hW : (fun e=>quaternion (W e))=H+A+B :=
    funext (rootedSection_patch_add V R w w')
  let a := pairAverage (fun e=>‖A e‖) l
  let b := pairAverage (fun e=>‖B e‖) l
  have hA0 : ‖mean P l-mean U l‖≤a := by
    dsimp only [P,U]
    rw [pairMean_rooted,pairMean_rooted]
    exact norm_pairMean_sub _ _ _
  have hB0 : ‖mean Q l-mean U l‖≤b := by
    dsimp only [Q,U]
    rw [pairMean_rooted,pairMean_rooted]
    exact norm_pairMean_sub _ _ _
  have hA1 : ‖mean W l-mean Q l‖≤a := by
    have hh := norm_pairMean_sub W Q l
    have he : (fun e=>‖quaternion (W e)-quaternion (Q e)‖)=(fun e=>‖A e‖) := by
      funext e
      have hw:=congrFun hW e
      have hq:=congrFun hQ e
      rw [hw,hq]
      congr 1
      simp only [Pi.add_apply]
      abel
    rw [he] at hh
    dsimp only [W,Q]
    rw [pairMean_rooted,pairMean_rooted]
    exact hh
  have hC : ‖(mean W l-mean P l)-(mean Q l-mean U l)‖≤16*a*b := by
    have eW : mean W l=pairMean n (H+A+B) l :=
      (pairMean_rooted n V w' l).trans (congrArg (fun z=>pairMean n z l) hW)
    have eP : mean P l=pairMean n (H+A) l :=
      (pairMean_rooted n V (patch R w w') l).trans (congrArg (fun z=>pairMean n z l) hP)
    have eQ : mean Q l=pairMean n (H+B) l :=
      (pairMean_rooted n V (patch R w' w) l).trans (congrArg (fun z=>pairMean n z l) hQ)
    have eU : mean U l=pairMean n H l := pairMean_rooted n V w l
    rw [eW,eP,eQ,eU]
    exact pairMean_rectangle_norm (n:=n) H A B l
  have h := kernelCost_rectangle hs (V l) (mean U l) (mean P l) (mean Q l) (mean W l)
    h₀ h₁ h₂ h₃ hA0 hA1 hB0 hC
  have h' := (abs_le.mp h).1
  change rowCost n s V (patch R w w') l+rowCost n s V (patch R w' w) l-
      rowCost n s V w l-rowCost n s V w' l≤(452*s)*a*b
  unfold rowCost
  have ha : 0≤a := pairAverage_nonneg _ (fun _=>norm_nonneg _) _
  have hb : 0≤b := pairAverage_nonneg _ (fun _=>norm_nonneg _) _
  have hab : 0≤s*a*b := mul_nonneg (mul_nonneg (by linarith) ha) hb
  nlinarith only [h',hab]


private lemma pairAverage_sq_sum_le {n : ℕ} (h : Link 4 (doubleIndex n)→ℝ) :
    (∑l : Link 4 n,(pairAverage h l)^2)≤(1/4:ℝ)*∑e,h e^2 := by
  have hrow (l : Link 4 n) : (pairAverage h l)^2≤(1/8:ℝ)*∑η : Cell 4,
      (h (firstLink l η)^2+h (secondLink l η)^2) := by
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Cell 4)) (fun _=>(1:ℝ))
      (fun η=>h (firstLink l η)+h (secondLink l η))
    have hc : Fintype.card (Cell 4)=16 := by decide
    simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,hc] at hcs
    norm_num at hcs
    have hs : (∑η : Cell 4,(h (firstLink l η)+h (secondLink l η))^2)≤
        2*∑η : Cell 4,(h (firstLink l η)^2+h (secondLink l η)^2) := by
      rw [mul_sum]
      apply sum_le_sum
      intro η _
      nlinarith only [sq_nonneg (h (firstLink l η)-h (secondLink l η))]
    unfold pairAverage
    nlinarith only [hcs,hs]
  calc
    _≤∑l : Link 4 n,(1/8:ℝ)*∑η : Cell 4,(h (firstLink l η)^2+h (secondLink l η)^2) :=
      sum_le_sum (fun l _=>hrow l)
    _=_ := by
      rw [←mul_sum]
      have hsum := sum_cells_pair n (fun e=>h e^2)
      change (∑l : Link 4 n,∑η : Cell 4,(h (firstLink l η)^2+h (secondLink l η)^2)) =
        2*∑e,h e^2 at hsum
      rw [hsum]
      ring

private lemma first_in_row {n : ℕ} (l : Link 4 n) (η : Cell 4) : firstLink l η∈meanEdges n l :=
  mem_biUnion.mpr ⟨η, mem_univ _, by simp [firstLink]⟩

private lemma second_in_row {n : ℕ} (l : Link 4 n) (η : Cell 4) : secondLink l η∈meanEdges n l :=
  mem_biUnion.mpr ⟨η, mem_univ _, by simp [secondLink]⟩

/-- Outgoing rows affected by a patch. -/
def affectedRows (n : ℕ) (R : Finset (RootIndex n)) : Finset (Link 4 n) :=
  univ.filter (fun l=>∃ i∈R,i∈meanSupport n l)

/-- Exterior free roots that share an outgoing row with the patch. -/
def collar (n : ℕ) (D R : Finset (RootIndex n)) : Finset (RootIndex n) :=
  (D\R).filter (fun i=>∃ l∈affectedRows n R,i∈meanSupport n l)

private lemma collar_sub (n : ℕ) (D R : Finset (RootIndex n)) : collar n D R⊆D :=
  fun _ hi=>(mem_sdiff.mp (mem_filter.mp hi).1).1

private lemma patchChords_sq_sum {n : ℕ} (V : Field n) (R : Finset (RootIndex n))
    (w w' : RootConfig n) :
    (∑e : Link 4 (doubleIndex n),linkChord V (patch R w w') w e ^2)=
      ∑i∈R,‖quaternion (w' i)-quaternion (w i)‖^2 := by
  unfold linkChord
  rw [rooted_square_sum,mul_sum]
  have hsum : (∑i∈R, 2*potential (patch R w w' i*(w i)⁻¹))=
      ∑i : RootIndex n,2*potential (patch R w w' i*(w i)⁻¹) := by
    apply sum_subset (subset_univ R)
    intro i _ hi
    simp [patch_out _ _ _ hi,SU2WilsonAssembly.Periodic.potential_one]
  rw [←hsum]
  apply sum_congr rfl
  intro i hi
  rw [patch_mem _ _ _ hi,chord_sq_eq_potential]

private lemma swap_eq_patch_sdiff {n : ℕ} (D R : Finset (RootIndex n)) (w w' : RootConfig n)
    (he : ∀ i∉D,w i=w' i) :
    patch R w' w=patch (D\R) w w' := by
  funext i
  by_cases hi : i∈R
  · rw [patch_mem _ _ _ hi,patch_out]
    exact fun h=>(mem_sdiff.mp h).2 hi
  · rw [patch_out _ _ _ hi]
    by_cases hd : i∈D
    · rw [patch_mem _ _ _ (mem_sdiff.mpr ⟨hd,hi⟩)]
    · rw [patch_out _ _ _ (fun h=>hd (mem_sdiff.mp h).1),he i hd]

private lemma collar_matches_on_row {n : ℕ} (D R : Finset (RootIndex n)) (V : Field n)
    (w w' : RootConfig n) (he : ∀i∉D,w i=w' i)
    (l : Link 4 n) (hl : l∈affectedRows n R) (e : Link 4 (doubleIndex n)) (h : e∈meanEdges n l) :
    rootedSection n V (patch R w' w) e=rootedSection n V (patch (collar n D R) w w') e := by
  rw [swap_eq_patch_sdiff D R w w' he]
  apply rootedSection_depends
  intro i hi
  have hm : i∈meanSupport n l := mem_biUnion.mpr ⟨e,h,hi⟩
  by_cases hh : i∈D\R
  · have hc : i∈collar n D R := mem_filter.mpr ⟨hh,l,hl,hm⟩
    rw [patch_mem _ _ _ hh,patch_mem _ _ _ hc]
  · have hc : i∉collar n D R := fun hi=>hh (mem_filter.mp hi).1
    rw [patch_out _ _ _ hh,patch_out _ _ _ hc]

private lemma unchanged_row {n : ℕ} (R : Finset (RootIndex n)) (V : Field n)
    (w w' : RootConfig n) (l : Link 4 n) (hl : l∉affectedRows n R) :
    mean (rootedSection n V (patch R w w')) l=mean (rootedSection n V w) l := by
  apply mean_rootedSection_depends
  intro i hi
  apply patch_out
  intro h
  exact hl (mem_filter.mpr ⟨mem_univ _,i,h,hi⟩)

/-- The row condition is required only where the exchange can affect the two
roots. It refers to the actual four kernel means. -/
def ExchangeAnnular (n : ℕ) (V : Field n) (R : Finset (RootIndex n)) (w w' : RootConfig n) : Prop :=
  ∀l∈affectedRows n R,
    mean (rootedSection n V w) l∈alignedAnnulus (V l) ∧
    mean (rootedSection n V (patch R w w')) l∈alignedAnnulus (V l) ∧
    mean (rootedSection n V (patch R w' w)) l∈alignedAnnulus (V l) ∧
    mean (rootedSection n V w') l∈alignedAnnulus (V l)


/-- Counting sum of squared root displacements in the declared core. -/
def displacement {n : ℕ} (R : Finset (RootIndex n)) (w w' : RootConfig n) : ℝ :=
  ∑i∈R,‖quaternion (w' i)-quaternion (w i)‖^2

private lemma displacement_mono {n : ℕ} {R D : Finset (RootIndex n)}
    (h : R⊆D) (w w' : RootConfig n) : displacement R w w' ≤ displacement D w w' :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _=>sq_nonneg _)

private lemma outgoing_eq_sum_rows (n : ℕ) (s : ℝ) (V : Field n) (u : RootConfig n) :
    outgoing n s V u=∑l : Link 4 n,rowCost n s V u l := by
  simp only [outgoing,nextCost,rowCost,←pairMean_rooted]

private lemma exchange_eq_affected (n : ℕ) (s : ℝ) (V : Field n)
    (R : Finset (RootIndex n)) (w w' : RootConfig n) :
    exchangeCost n s V R w w'=
      ∑l∈affectedRows n R,(rowCost n s V (patch R w w') l+rowCost n s V (patch R w' w) l-
        rowCost n s V w l-rowCost n s V w' l) := by
  unfold exchangeCost
  simp only [outgoing_eq_sum_rows,←sum_add_distrib,←sum_sub_distrib]
  symm
  apply sum_subset (subset_univ _)
  intro l _ hl
  simp only [rowCost,unchanged_row R V w w' l hl,unchanged_row R V w' w l hl]
  ring

private lemma exchange_young (s a b C x : ℝ) (hs : 0≤s) (h : x≤(C*s)*a*b) :
    x≤(s/12)*a^2+3*s*C^2*b^2 := by
  have hYoung : C*a*b≤a^2/12+3*C^2*b^2 := by nlinarith [sq_nonneg (a-6*C*b)]
  have hmul := mul_le_mul_of_nonneg_left hYoung hs
  linarith only [h,hmul]

private lemma sum_exchange_young {ι : Type*} (L : Finset ι) (s C A B : ℝ)
    (a b x : ι→ℝ) (hs : 0≤s)
    (ha : (∑l∈L,(a l)^2)≤(1/4:ℝ)*A) (hb : (∑l∈L,(b l)^2)≤(1/4:ℝ)*B)
    (hl : ∀l∈L,x l≤(s/12)*(a l)^2+3*s*C^2*(b l)^2) :
    (∑l∈L,x l)≤(s/48)*A+((3:ℝ)/4)*s*C^2*B := by
  have h := sum_le_sum hl
  rw [sum_add_distrib,←mul_sum,←mul_sum] at h
  have h₁ := mul_le_mul_of_nonneg_left ha (div_nonneg hs (by norm_num : (0:ℝ)≤12))
  have h₂ := mul_le_mul_of_nonneg_left hb (show 0≤3*s*C^2 by positivity)
  linarith only [h,h₁,h₂]

private lemma exchangeCost_collar_upper {s : ℝ} (hs : 1≤s) (n : ℕ) (V : Field n)
    (D R : Finset (RootIndex n)) (w w' : RootConfig n) (he : ∀i∉D,w i=w' i)
    (hA : ExchangeAnnular n V R w w') :
    exchangeCost n s V R w w'≤
      (s/48)*displacement R w w'+((3:ℝ)/4)*s*(452:ℝ)^2*displacement (collar n D R) w w' := by
  let a := fun l=>pairAverage (linkChord V (patch R w w') w) l
  let b := fun l=>pairAverage (linkChord V (patch (collar n D R) w w') w) l
  let L := affectedRows n R
  let C := (452:ℝ)
  have hs₀ : 0≤s:=by linarith
  have hrow (l : Link 4 n) (hl : l∈L) :
      rowCost n s V (patch R w w') l+rowCost n s V (patch R w' w) l-
        rowCost n s V w l-rowCost n s V w' l≤
          (s/12)*(a l)^2+3*s*C^2*(b l)^2 := by
    obtain ⟨h₀,h₁,h₂,h₃⟩ := hA l hl
    have h := rowCost_exchange_bound n hs V R w w' l h₀ h₁ h₂ h₃
    have hb : pairAverage (linkChord V (patch R w' w) w) l=b l := by
      unfold b pairAverage
      apply congrArg ((1/16:ℝ)*·)
      apply sum_congr rfl
      intro η _
      unfold linkChord
      rw [collar_matches_on_row D R V w w' he l hl _ (first_in_row l η),
        collar_matches_on_row D R V w w' he l hl _ (second_in_row l η)]
    rw [hb] at h
    exact exchange_young s (a l) (b l) C _ hs₀ h
  have ha := (sum_le_sum_of_subset_of_nonneg (subset_univ L)
    (fun l _ _=>sq_nonneg (a l))).trans (pairAverage_sq_sum_le (linkChord V (patch R w w') w))
  have hb := (sum_le_sum_of_subset_of_nonneg (subset_univ L)
    (fun l _ _=>sq_nonneg (b l))).trans
    (pairAverage_sq_sum_le (linkChord V (patch (collar n D R) w w') w))
  rw [patchChords_sq_sum] at ha hb
  rw [exchange_eq_affected]
  exact sum_exchange_young L s C (displacement R w w') (displacement (collar n D R) w w')
    a b _ hs₀ ha hb hrow

/-- The uniform squared coupling coefficient in the center-motion estimate. -/
def collarBudget : ℝ := 18*(452:ℝ)^2

theorem collarBudget_pos : 0<collarBudget := by unfold collarBudget;positivity

/-- Center motion inside a region is controlled by new incoming data on that
region and center motion in the immediately adjacent outgoing collar. -/
theorem coreMaximum_local_energy {s : ℝ} (hs : 1≤s) (n : ℕ)
    (q q' : RootIndex n→ℍ) (V : Field n) (D R : Finset (RootIndex n)) (hR : R⊆D)
    (w w' : RootConfig n) (he : ∀i∉D,w i=w' i)
    (hw : IsCoreMaximum n s q V D w) (hw' : IsCoreMaximum n s q' V D w')
    (hq : ∀i∈D,(3/4:ℝ)≤‖q i‖) (hq' : ∀i∈D,(3/4:ℝ)≤‖q' i‖)
    (hA : ExchangeAnnular n V R w w') :
    displacement R w w'≤
      288*(∑i∈R,‖q' i-q i‖^2)+collarBudget*displacement (collar n D R) w w' := by
  have hs₀ : 0<s:=by linarith
  have h := paired_patch_growth hs₀ n q q' V D R hR w w' hw hw' hq hq'
  have hE := exchangeCost_collar_upper hs n V D R w w' he hA
  have hpair (i : RootIndex n) :
      ⟪quaternion (w' i)-quaternion (w i),q' i-q i⟫_ℝ ≤
        ‖quaternion (w' i)-quaternion (w i)‖^2/48+12*‖q' i-q i‖^2 := by
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (by nlinarith only [sq_nonneg (‖quaternion (w' i)-quaternion (w i)‖-24*‖q' i-q i‖)]))
  have hh := sum_le_sum (s:=R) (fun i _=>hpair i)
  rw [sum_add_distrib,←sum_div,←mul_sum] at hh
  have ht := mul_le_mul_of_nonneg_left hh hs₀.le
  apply (mul_le_mul_iff_right₀ hs₀).mp
  unfold displacement at hE ⊢
  unfold collarBudget
  nlinarith only [h,hE,ht]

/-- One layer of root adjacency in the exact ordered two-factor rows. -/
def enlarge (n : ℕ) (D R : Finset (RootIndex n)) : Finset (RootIndex n) :=
  R∪collar n D R

private lemma enlarge_subset {n : ℕ} {D R : Finset (RootIndex n)} (hR : R⊆D) :
    enlarge n D R⊆D :=
  union_subset hR (collar_sub n D R)

private lemma displacement_enlarge (n : ℕ) (D R : Finset (RootIndex n))
    (w w' : RootConfig n) :
    displacement (enlarge n D R) w w'=
      displacement R w w'+displacement (collar n D R) w w' := by
  have h : Disjoint R (collar n D R) := by
    rw [Finset.disjoint_left]
    intro i hi hcol
    exact (mem_sdiff.mp (mem_filter.mp hcol).1).2 hi
  unfold enlarge displacement
  rw [sum_union h]

/-- Exact shell ratio supplied by the positive coercivity. -/
def decayFactor : ℝ := collarBudget/(1+collarBudget)

theorem decayFactor_pos : 0<decayFactor :=
  div_pos collarBudget_pos (by linarith [collarBudget_pos])

theorem decayFactor_lt_one : decayFactor<1 := by
  unfold decayFactor
  exact (div_lt_one (by linarith [collarBudget_pos])).mpr (by linarith)

private lemma local_energy_decay {n : ℕ} (D R : Finset (RootIndex n))
    (w w' : RootConfig n) (B : ℝ)
    (h : displacement R w w'≤288*B+collarBudget*displacement (collar n D R) w w') :
    displacement R w w'≤decayFactor*displacement (enlarge n D R) w w'+(288/(1+collarBudget))*B := by
  rw [displacement_enlarge,decayFactor,div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div]
  apply (le_div_iff₀ (by linarith [collarBudget_pos])).mpr
  nlinarith only [h]

/-- A ball of outgoing-row steps, clipped to the same core. -/
def thickening (n : ℕ) (D R : Finset (RootIndex n)) : ℕ→Finset (RootIndex n)
  | 0=>R
  | k+1=>enlarge n D (thickening n D R k)

private lemma thickening_subset {n : ℕ} {D R : Finset (RootIndex n)} (hR : R⊆D) :
    ∀k,thickening n D R k⊆D
  | 0=>hR
  | k+1=>enlarge_subset (thickening_subset hR k)

private lemma iterate_energy (a δ : ℝ) (hδ : 0≤δ) (A B : ℕ→ℝ) (j : ℕ)
    (h : ∀k<j,A k≤δ*A (k+1)+a*B k) :
    A 0≤δ^j*A j+a*∑k∈range j,δ^k*B k := by
  induction j with
  | zero=>simp
  | succ j ih=>
    have h₁ := ih (fun k hk=>h k (Nat.lt_succ_of_lt hk))
    have h₂ := mul_le_mul_of_nonneg_left (h j (Nat.lt_succ_self j)) (pow_nonneg hδ j)
    refine h₁.trans ((add_le_add h₂ le_rfl).trans_eq ?_)
    rw [sum_range_succ,pow_succ]
    ring

/-- The squared displacement of the centre on a patch has a discounted
finite-layer bound for arbitrary incoming mean changes. -/
theorem coreMaximum_weighted_energy {s : ℝ} (hs : 1≤s) (n : ℕ)
    (q q' : RootIndex n→ℍ) (V : Field n) (D R : Finset (RootIndex n)) (hR : R⊆D)
    (w w' : RootConfig n) (he : ∀i∉D,w i=w' i)
    (hw : IsCoreMaximum n s q V D w) (hw' : IsCoreMaximum n s q' V D w')
    (hq : ∀i∈D,(3/4:ℝ)≤‖q i‖) (hq' : ∀i∈D,(3/4:ℝ)≤‖q' i‖)
    (j : ℕ)
    (hann : ∀k<j,ExchangeAnnular n V (thickening n D R k) w w') :
    displacement R w w'≤
      144*decayFactor^j*(∑i∈D,‖q' i-q i‖^2)+
        (288/(1+collarBudget))*∑k∈range j,decayFactor^k*
          ∑i∈thickening n D R k,‖q' i-q i‖^2 := by
  let A (k : ℕ) := displacement (thickening n D R k) w w'
  let B (k : ℕ) := ∑i∈thickening n D R k,‖q' i-q i‖^2
  have hstep (k : ℕ) (hk : k<j) :
      A k≤decayFactor*A (k+1)+(288/(1+collarBudget))*B k := by
    apply local_energy_decay D (thickening n D R k) w w' (B k)
    exact coreMaximum_local_energy hs n q q' V D (thickening n D R k)
      (thickening_subset hR k) w w' he hw hw' hq hq' (hann k hk)
  have hchain := iterate_energy (288/(1+collarBudget)) decayFactor decayFactor_pos.le A B j hstep
  have hj : A j≤144*∑i∈D,‖q' i-q i‖^2 :=
    (displacement_mono (thickening_subset hR j) w w').trans
      (coreMaximum_stability (by linarith) n q q' V D w w' he hw hw' hq hq')
  have hh : decayFactor^j*A j≤144*decayFactor^j*∑i∈D,‖q' i-q i‖^2 := by
    rw [mul_comm (144:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left hj (pow_nonneg decayFactor_pos.le _)
  exact hchain.trans (add_le_add hh le_rfl)

/-- An incoming change outside a prescribed number of outgoing-row layers
affects the centre only by the corresponding power of the decay factor. -/
theorem coreMaximum_spatial_energy {s : ℝ} (hs : 1≤s) (n : ℕ)
    (q q' : RootIndex n→ℍ) (V : Field n) (D R : Finset (RootIndex n)) (hR : R⊆D)
    (w w' : RootConfig n) (he : ∀i∉D,w i=w' i)
    (hw : IsCoreMaximum n s q V D w) (hw' : IsCoreMaximum n s q' V D w')
    (hq : ∀i∈D,(3/4:ℝ)≤‖q i‖) (hq' : ∀i∈D,(3/4:ℝ)≤‖q' i‖)
    (j : ℕ)
    (hdata : ∀k<j,∀i∈thickening n D R k,q' i=q i)
    (hann : ∀k<j,ExchangeAnnular n V (thickening n D R k) w w') :
    displacement R w w'≤
      144*decayFactor^j*∑i∈D,‖q' i-q i‖^2 := by
  have h := coreMaximum_weighted_energy hs n q q' V D R hR w w' he hw hw' hq hq' j hann
  have hz : (∑k∈range j,decayFactor^k*∑i∈thickening n D R k,‖q' i-q i‖^2)=0 := by
    apply sum_eq_zero
    intro k hk
    have ht : (∑i∈thickening n D R k,‖q' i-q i‖^2)=0 := by
      apply sum_eq_zero
      intro i hi
      rw [hdata k (mem_range.mp hk) i hi,sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)]
    rw [ht,mul_zero]
  rwa [hz,mul_zero,add_zero] at h

open SU2WilsonAveragedPaths (path)
open WilsonBlockGauge (referenceLift)

private lemma chord_one_re_lower (u : SU2) (h : ‖quaternion u-1‖≤33/64) :
    (13/15:ℝ)≤(quaternion u).re := by
  have hd := norm_quaternion_sub_one_sq u
  rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re] at hd
  have hsq := mul_self_le_mul_self (norm_nonneg _) h
  nlinarith only [hd,hsq]

private lemma near_unit_pair_re (u v : SU2)
    (hu : ‖quaternion u-1‖≤33/64) (hv : ‖quaternion v-1‖≤33/64) :
    (1/2:ℝ)≤(quaternion (u*v)).re := by
  let a := quaternion u
  let b := quaternion v
  have ha : (13/15:ℝ)≤a.re := chord_one_re_lower u hu
  have hb : (13/15:ℝ)≤b.re := chord_one_re_lower v hv
  have ha' : Quaternion.normSq a=1 := by
    rw [Quaternion.normSq_eq_norm_mul_self]
    simp only [a,norm_quaternion,one_mul]
  have hb' : Quaternion.normSq b=1 := by
    rw [Quaternion.normSq_eq_norm_mul_self]
    simp only [b,norm_quaternion,one_mul]
  rw [Quaternion.normSq_def'] at ha' hb'
  have hs₁ := mul_le_mul ha ha (by norm_num) (show 0≤a.re by linarith)
  have hs₂ := mul_le_mul hb hb (by norm_num) (show 0≤b.re by linarith)
  have hp := mul_le_mul ha hb (by norm_num) (show 0≤a.re by linarith)
  rw [quaternion_mul]
  change (1/2:ℝ)≤(a*b).re
  rw [Quaternion.re_mul]
  nlinarith only [ha',hb',hs₁,hs₂,hp,sq_nonneg (a.imI-b.imI),
    sq_nonneg (a.imJ-b.imJ),sq_nonneg (a.imK-b.imK)]

private lemma chord_conjugate (g u : SU2) :
    ‖quaternion (g*u*g⁻¹)-1‖=‖quaternion u-1‖ := by
  have h : quaternion (g*u*g⁻¹)-1 =
      quaternion g*(quaternion u-1)*quaternion g⁻¹ := by
    calc
      _=quaternion (g*u*g⁻¹)-quaternion (g*g⁻¹) :=by simp only [mul_inv_cancel,quaternion_one]
      _=_ :=by simp only [quaternion_mul];noncomm_ring
  rw [h,norm_mul,norm_mul,norm_quaternion,norm_quaternion,one_mul,mul_one]

private lemma rootedLink_chord (n : ℕ) (V : Field n) (w : RootConfig n)
    (e : Link 4 (doubleIndex n))
    (h : ∀ i∈rootSupport n e,‖quaternion (w i)-1‖≤33/64) :
    ‖quaternion (rootedSection n V w e*(referenceLift V e)⁻¹)-1‖≤33/64 := by
  by_cases hn : (rootSupport n e).Nonempty
  · obtain ⟨i,hi⟩:=hn
    have he := (mem_rootSupport n e i).mp hi
    rw [←he]
    have heq := WilsonRootNoiseBirth.noise_rootLink n V w i
    have hg : WilsonBlockGauge.gaugeFix (rootedSection n V w)=rootedSection n V w :=
      SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField n _ _
    rw [WilsonRootNoiseBirth.noise,hg] at heq
    rw [heq]
    exact h i hi
  · have he : rootedSection n V w e=referenceLift V e := by
      rw [←rootedSection_one n V]
      apply rootedSection_depends
      intro i hi
      exact (hn ⟨i,hi⟩).elim
    rw [he,mul_inv_cancel,quaternion_one,sub_self,norm_zero]
    norm_num

private lemma row_mean_mem_alignedAnnulus (n : ℕ) (V : Field n)
    (w : RootConfig n) (l : Link 4 n)
    (h : ∀i∈meanSupport n l,‖quaternion (w i)-1‖≤33/64) :
    mean (rootedSection n V w) l∈alignedAnnulus (V l) := by
  refine ⟨SU2WilsonAveragedPaths.norm_mean_le _ _,?_⟩
  have hp (η : Cell 4) :
      (1/2:ℝ)≤⟪quaternion (V l),quaternion (path (rootedSection n V w) l η)⟫_ℝ := by
    let e := firstLink l η
    let f := secondLink l η
    let B := referenceLift V
    let U := rootedSection n V w
    have hB : B e*B f=V l := SU2WilsonAveragedClassical.referenceLift_pair V l.1 η l.2
    have hU : path U l η=U e*U f := by
      rw [SU2WilsonAveragedClassical.path_eq_gaugeFix_pair]
      exact congrArg (fun W : Field (doubleIndex n)=>W e*W f)
        (SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField n _ _)
    have he := rootedLink_chord n V w e (fun i hi=>h i (mem_biUnion.mpr ⟨e,first_in_row l η,hi⟩))
    have hf := rootedLink_chord n V w f (fun i hi=>h i (mem_biUnion.mpr ⟨f,second_in_row l η,hi⟩))
    change ‖quaternion (U e*(B e)⁻¹)-1‖≤_ at he
    change ‖quaternion (U f*(B f)⁻¹)-1‖≤_ at hf
    have hc := near_unit_pair_re (U e*(B e)⁻¹) (B e*(U f*(B f)⁻¹)*(B e)⁻¹) he
      (by rw [chord_conjugate]; exact hf)
    have heq : (U e*(B e)⁻¹)*(B e*(U f*(B f)⁻¹)*(B e)⁻¹)=path U l η*(V l)⁻¹ := by
      rw [hU,←hB]
      group
    rw [heq] at hc
    change (1/2:ℝ)≤pairing (V l) (quaternion (path U l η))
    rw [pairing_quaternion,SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re]
    linarith only [hc]
  change (1/2:ℝ)≤⟪quaternion (V l),mean (rootedSection n V w) l⟫_ℝ
  rw [SU2WilsonAveragedPaths.mean,inner_smul_right,inner_sum]
  have hh := mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun η _=>hp η))
    (by norm_num : (0:ℝ)≤1/16)
  have hcard : Fintype.card (Cell 4)=16 := by decide
  simpa only [sum_const,card_univ,hcard,nsmul_eq_mul,Nat.cast_ofNat] using
    (show (1/2:ℝ)≤_ from (show (1/2:ℝ)=(1/16:ℝ)*∑_ : Cell 4,(1/2:ℝ) by
      simp only [sum_const,card_univ,hcard,nsmul_eq_mul,Nat.cast_ofNat];norm_num).le.trans hh)

private lemma affectedRows_mono {n : ℕ} {R D : Finset (RootIndex n)} (h : R⊆D) :
    affectedRows n R⊆affectedRows n D := by
  intro l hl
  obtain ⟨_,i,hi,hr⟩:=mem_filter.mp hl
  exact mem_filter.mpr ⟨mem_univ _,i,h hi,hr⟩

/-- Alignment of the four exact exchanged means follows from close incoming
means on the free roots and close fixed roots on the outgoing collar. -/
theorem exchangeAnnular_of_near_input {s : ℝ} (hs : 0<s) (n : ℕ)
    (q q' : RootIndex n→ℍ) (V : Field n) (D R : Finset (RootIndex n)) (hR : R⊆D)
    (w w' : RootConfig n) (he : ∀i∉D,w i=w' i)
    (hw : IsCoreMaximum n s q V D w) (hw' : IsCoreMaximum n s q' V D w')
    (hq : ∀i∈D,‖q i-1‖≤1/128) (hq' : ∀i∈D,‖q' i-1‖≤1/128)
    (hξ : ∀l∈affectedRows n D,∀i∈meanSupport n l,i∉D→‖quaternion (w i)-1‖≤33/64) :
    ExchangeAnnular n V R w w' := by
  intro l hl
  have h₁ (i : RootIndex n) (hi : i∈meanSupport n l) : ‖quaternion (w i)-1‖≤33/64 := by
    by_cases hd : i∈D
    · exact coreMaximum_chord_one hs n q V D w hw i hd (hq i hd)
    · exact hξ l (affectedRows_mono hR hl) i hi hd
  have h₂ (i : RootIndex n) (hi : i∈meanSupport n l) : ‖quaternion (w' i)-1‖≤33/64 := by
    by_cases hd : i∈D
    · exact coreMaximum_chord_one hs n q' V D w' hw' i hd (hq' i hd)
    · rw [←he i hd]
      exact h₁ i hi
  refine ⟨row_mean_mem_alignedAnnulus n V w l h₁,?_,?_,row_mean_mem_alignedAnnulus n V w' l h₂⟩
  · apply row_mean_mem_alignedAnnulus
    intro i hi
    by_cases hr : i∈R
    · rw [patch_mem _ _ _ hr]
      exact h₂ i hi
    · rw [patch_out _ _ _ hr]
      exact h₁ i hi
  · apply row_mean_mem_alignedAnnulus
    intro i hi
    by_cases hr : i∈R
    · rw [patch_mem _ _ _ hr]
      exact h₁ i hi
    · rw [patch_out _ _ _ hr]
      exact h₂ i hi



private lemma annular_of_near_one (q : ℍ) (h : ‖q-1‖≤1/128) :
    (3/4:ℝ)≤‖q‖ := by
  have h' := norm_sub_norm_le (1:ℍ) q
  rw [norm_one,norm_sub_rev] at h'
  linarith only [h,h']

/-- The profile and the product of the two normalized kernels have the same
core maximizers. They have identical differences of logarithms. -/
theorem coreMaximum_iff_twoKernel (n : ℕ) (s : ℝ)
    (X : Field (doubleIndex (doubleIndex n))) (V : Field n)
    (D : Finset (RootIndex n)) (w : RootConfig n) :
    IsCoreMaximum n s (incomingMean n X V) V D w ↔
      ∀u : RootConfig n,(∀i∉D,u i=w i)→twoKernel n s X V u≤twoKernel n s X V w := by
  constructor
  · intro h u hu
    apply (Real.log_le_log_iff (twoKernel_pos n s X V u) (twoKernel_pos n s X V w)).mp
    have hp := Real.log_le_log (profile_pos n s _ V u) (h u hu)
    linarith only [twoKernel_log_difference n s X V u w,hp]
  · intro h u hu
    apply (Real.log_le_log_iff (profile_pos n s _ V u) (profile_pos n s _ V w)).mp
    have hp := Real.log_le_log (twoKernel_pos n s X V u) (h u hu)
    linarith only [twoKernel_log_difference n s X V u w,hp]

/-- Uniform weighted locality of the current centre for fixed old fields in
the actual adjacent normalized kernels. No annulus for the resulting
centres is assumed; it follows from the displayed local input conditions. -/
theorem twoKernel_center_locality {s : ℝ} (hs : 1≤s) (n : ℕ)
    (X X' : Field (doubleIndex (doubleIndex n))) (V : Field n)
    (D : Finset (RootIndex n)) (ξ : RootConfig n)
    (hX : ∀i∈D,‖incomingMean n X V i-1‖≤1/128)
    (hX' : ∀i∈D,‖incomingMean n X' V i-1‖≤1/128)
    (hξ : ∀l∈affectedRows n D,∀i∈meanSupport n l,i∉D→‖quaternion (ξ i)-1‖≤33/64) :
    ∃w w' : RootConfig n,
      (∀i∉D,w i=ξ i ∧ w' i=ξ i) ∧
      (∀u : RootConfig n,(∀i∉D,u i=ξ i)→twoKernel n s X V u≤twoKernel n s X V w) ∧
      (∀u : RootConfig n,(∀i∉D,u i=ξ i)→twoKernel n s X' V u≤twoKernel n s X' V w') ∧
      ∀(R : Finset (RootIndex n)),R⊆D→∀j : ℕ,
        displacement R w w'≤
          144*decayFactor^j*(∑i∈D,‖incomingMean n X' V i-incomingMean n X V i‖^2)+
            (288/(1+collarBudget))*∑k∈range j,decayFactor^k*
              ∑i∈thickening n D R k,‖incomingMean n X' V i-incomingMean n X V i‖^2 := by
  have hs₀ : 0<s := by linarith
  obtain ⟨w,hw,hm⟩ := exists_coreMaximum n s (incomingMean n X V) V D ξ
  obtain ⟨w',hw',hm'⟩ := exists_coreMaximum n s (incomingMean n X' V) V D ξ
  have he (i : RootIndex n) (hi : i∉D) : w i=w' i := (hw i hi).trans (hw' i hi).symm
  refine ⟨w,w',fun i hi=>⟨hw i hi,hw' i hi⟩,
    fun u hu=>(coreMaximum_iff_twoKernel n s X V D w).mp hm u (fun i hi=>(hu i hi).trans (hw i hi).symm),
    fun u hu=>(coreMaximum_iff_twoKernel n s X' V D w').mp hm' u (fun i hi=>(hu i hi).trans (hw' i hi).symm),
    ?_⟩
  intro R hR j
  apply coreMaximum_weighted_energy hs n _ _ V D R hR w w' he hm hm'
    (fun i hi=>annular_of_near_one _ (hX i hi)) (fun i hi=>annular_of_near_one _ (hX' i hi))
  intro k _
  exact exchangeAnnular_of_near_input hs₀ n _ _ V D _ (thickening_subset hR k) w w' he hm hm' hX hX'
    (fun l hl i hi hd=>by rw [hw i hd]; exact hξ l hl i hi hd)



/-- At fixed old fields, replacing the current optimal centre after a change
of incoming means can improve the log two-kernel weight by at most this
quadratic amount. Both kernels are evaluated on the same declared fibre. -/
theorem twoKernel_center_minimum_loss {s : ℝ} (hs : 0<s) (n : ℕ)
    (X X' : Field (doubleIndex (doubleIndex n))) (V : Field n)
    (D : Finset (RootIndex n)) (w w' : RootConfig n)
    (he : ∀i∉D,w i=w' i)
    (hw : IsCoreMaximum n s (incomingMean n X V) V D w)
    (hw' : IsCoreMaximum n s (incomingMean n X' V) V D w')
    (hq : ∀i∈D,(3/4:ℝ)≤‖incomingMean n X V i‖) :
    0≤Real.log (twoKernel n s X' V w')-Real.log (twoKernel n s X' V w) ∧
    Real.log (twoKernel n s X' V w')-Real.log (twoKernel n s X' V w)≤
      6*s*∑i∈D,‖incomingMean n X' V i-incomingMean n X V i‖^2 := by
  let q := incomingMean n X V
  let r := incomingMean n X' V
  have hr := twoKernel_log_difference n s X' V w' w
  constructor
  · have hm := Real.log_le_log (profile_pos n s r V w) (hw' w he)
    linarith only [hr,hm]
  have hpatch : patch D w w'=w' := patch_eq_right D w w' he
  have hp := profileCost_patch_eq n s q V D w w'
  have hp' := profileCost_patch_eq n s r V D w w'
  rw [hpatch] at hp hp'
  have hqg := profile_fiber_growth hs n q V D w hw hq w' (fun i hi=>(he i hi).symm)
  have hcost (a : RootIndex n→ℍ) (u : RootConfig n) := profileCost_log n s a V u
  have hsum : (∑i∈D,‖quaternion (w' i)-quaternion (w i)‖^2)=
      2*∑i∈D,potential (w' i*(w i)⁻¹) := by
    simp only [chord_sq_eq_potential,mul_sum]
  have hpair : (∑i∈D,⟪quaternion (w' i)-quaternion (w i),r i-q i⟫_ℝ)=
      (∑i∈D,⟪quaternion (w' i)-quaternion (w i),r i⟫_ℝ)-
        ∑i∈D,⟪quaternion (w' i)-quaternion (w i),q i⟫_ℝ := by
    simp only [inner_sub_right,sum_sub_distrib]
  have hh (i : RootIndex n) :
      ⟪quaternion (w' i)-quaternion (w i),r i-q i⟫_ℝ≤
        ‖quaternion (w' i)-quaternion (w i)‖^2/24+6*‖r i-q i‖^2 :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (by nlinarith only [sq_nonneg (‖quaternion (w' i)-quaternion (w i)‖-12*‖r i-q i‖)]))
  have hY := sum_le_sum (s:=D) (fun i _=>hh i)
  rw [sum_add_distrib,←sum_div,←mul_sum,hpair,hsum] at hY
  have hY' := mul_le_mul_of_nonneg_left hY hs.le
  change Real.log (twoKernel n s X' V w')-Real.log (twoKernel n s X' V w)≤
    6*s*∑i∈D,‖r i-q i‖^2
  change _=Real.log (profile n s r V w')-Real.log (profile n s r V w) at hr
  nlinarith only [hr,hqg,hp,hp',hcost q w,hcost q w',hcost r w,hcost r w',hY']

/-- Close incoming means can be certified under the actual joint fields:
the previous alignment deficit and the current root fluctuation both enter.
The alignment deficit includes the radial loss, so zero means are covered. -/
theorem incomingMean_deviation_sq (n : ℕ)
    (X : Field (doubleIndex (doubleIndex n))) (V : Field n)
    (u : RootConfig n) (i : RootIndex n) :
    ‖incomingMean n X V i-1‖^2≤
      4*(1-pairing (rootedSection n V u (rootLink n i)) (mean X (rootLink n i)))+
      4*potential (u i) := by
  let e := rootLink n i
  let M := mean X e
  let B := referenceLift V e
  let U := rootedSection n V u e
  have hM : ‖M‖≤1 := SU2WilsonAveragedPaths.norm_mean_le X e
  have h₁ : ‖incomingMean n X V i-1‖=‖M-quaternion B‖ := by
    change ‖M*quaternion B⁻¹-1‖=_
    have h : (M-quaternion B)*quaternion B⁻¹=M*quaternion B⁻¹-1 := by
      rw [sub_mul,←quaternion_mul,mul_inv_cancel,quaternion_one]
    rw [←h,norm_mul,norm_quaternion,mul_one]
  have h₂ : ‖M-quaternion U‖^2≤2*(1-pairing U M) := by
    rw [norm_sub_sq_real,norm_quaternion,real_inner_comm]
    change ‖M‖^2-2*pairing U M+1^2≤_
    nlinarith only [mul_self_le_mul_self (norm_nonneg M) hM]
  have h₃ : ‖quaternion U-quaternion B‖^2=2*potential (u i) := by
    have hg : WilsonBlockGauge.gaugeFix (rootedSection n V u)=rootedSection n V u :=
      SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField n _ _
    have h := WilsonRootNoiseBirth.noise_rootLink n V u i
    rw [WilsonRootNoiseBirth.noise,hg] at h
    change U*B⁻¹=u i at h
    rw [←norm_relative_chord U B,norm_quaternion_sub_one_sq,h]
  have h := norm_add_le (M-quaternion U) (quaternion U-quaternion B)
  rw [sub_add_sub_cancel] at h
  have hsq := mul_self_le_mul_self (norm_nonneg (M-quaternion B)) h
  rw [h₁]
  nlinarith only [h₂,h₃,hsq,sq_nonneg (‖M-quaternion U‖-‖quaternion U-quaternion B‖)]

/-- A failed incoming condition has a local witness at one of the two
adjacent levels, at threshold 1/131072 in the displayed energies. -/
theorem incomingMean_bad_has_witness (n : ℕ)
    (X : Field (doubleIndex (doubleIndex n))) (V : Field n)
    (u : RootConfig n) (i : RootIndex n) (h : 1/128<‖incomingMean n X V i-1‖) :
    (1/131072:ℝ)<1-pairing (rootedSection n V u (rootLink n i)) (mean X (rootLink n i)) ∨
      (1/131072:ℝ)<potential (u i) := by
  have hb := incomingMean_deviation_sq n X V u i
  have hs := mul_self_lt_mul_self (by norm_num : (0:ℝ)≤1/128) h
  by_contra! hn
  linarith only [hb,hs,hn.1,hn.2]

end Mettapedia.QuantumTheory.YangMills.WilsonKernelCenterLocality
