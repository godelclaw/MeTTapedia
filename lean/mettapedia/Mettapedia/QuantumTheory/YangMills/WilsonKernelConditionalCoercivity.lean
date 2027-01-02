/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonSourceCoreEntropy
import Mathlib.Analysis.Convex.Deriv
/-!
# Conditional coercivity of adjacent normalized Wilson kernels

Fix the previous fine field X, the retained field V and any finite core D
of independent current roots. The actual profile is the product of the
incoming normalized sixteen-path kernel and the next normalized kernel,
evaluated on the existing rooted section. All Haar normalizers and fixed
right frames remain in that profile. Only incoming means at roots in D
are required to have norm at least 3/4; the exterior and V are arbitrary.

For every s>0, a core maximum w exists before the core fluctuation u, and

  -log P(u)+log P(w) >= (s/12) sum_{i in D} potential(u_i w_i^-1).

The constant precedes volume and every background. At s=4 betaStart it
is betaStart/3, with no history factor. Each ordered fine-link pair keeps
its noncommutative order. Exact incidence gives linear and bilinear
coefficients 1/8 and 1/16. Convexity of the full quaternion-center kernel
cost includes zero outgoing means. Genuine group stationarity cancels
the tangent response, leaving incoming alignment 7/12 and two debits 1/4.
No Haar-coordinate Jacobian is used as a stationarity condition.

The generated current weight, including every actual finite Wilson
prefix, is exactly the integral of these profiles against its previous
density. The maximizing center can depend on X. Consequently the result
does not bound the integrated score variance, pay nonannular incoming
fields, compare the coupled reference normalization, or establish a
Poincare inequality, a signed marginal reserve or nonlinear iteration.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Finset MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonKernelConditionalCoercivity
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonBlockIntegration SU2WilsonAveragedRooted SU2WilsonAveragedBlock
open SU2WilsonAveragedKernel SU2WilsonAveragedClassical WilsonRegionalMinimum WilsonActionTaylor

def profile (n : ℕ) (s : ℝ) (q : RootIndex n→ℍ) (V : Field n) : C(RootConfig n,ℝ) :=
  ⟨fun u=>(∏i,rho s (q i) (u i))*SU2WilsonAveragedBlock.density n s (V,rootedSection n V u),by fun_prop⟩

lemma profile_pos (n : ℕ) (s : ℝ) (q : RootIndex n→ℍ) (V : Field n) (u : RootConfig n) :
    0<profile n s q V u :=
  mul_pos (prod_pos (fun i _=>rho_pos s (q i) (u i))) (SU2WilsonAveragedBlock.density_pos n s _)

lemma log_profile (n : ℕ) (s : ℝ) (q : RootIndex n→ℍ) (V : Field n) (u : RootConfig n) :
    Real.log (profile n s q V u)=
      (∑i,(s*pairing (u i) (q i)-Real.log (Z s (q i))))+
      Real.log (SU2WilsonAveragedBlock.density n s (V,rootedSection n V u)) := by
  rw [profile,ContinuousMap.coe_mk,Real.log_mul
    (prod_ne_zero_iff.mpr (fun i _=>(rho_pos s (q i) (u i)).ne'))
    (SU2WilsonAveragedBlock.density_pos n s _).ne',
    Real.log_prod (fun i _=>(rho_pos s (q i) (u i)).ne')]
  simp_rw [log_rho_eq]

lemma single_update_alignment_cost (n : ℕ) {s : ℝ} (hs : 0<s)
    (q : RootIndex n→ℍ) (V : Field n) (w : RootConfig n)
    (i : RootIndex n) (r : ℝ) (R : SU2) (hqi : q i=r • quaternion R)
    (ε : ℝ) (hmax : Real.log (profile n s q V (Function.update w i R))-
      Real.log (profile n s q V w)≤s*ε*chordDistance R (w i)) :
    r*potential (R*(w i)⁻¹)≤(1/4+ε)*chordDistance R (w i) := by
  let u:=Function.update w i R
  let φ:=potential (R*(w i)⁻¹)
  let d:=chordDistance R (w i)
  have hpair (v : SU2) : pairing v (q i)=r*(1-potential (R*v⁻¹)) := by
    rw [hqi]
    change ⟪quaternion v,r • quaternion R⟫_ℝ=_
    rw [inner_smul_right]
    change r*pairing v (quaternion R)=_
    rw [pairing_quaternion]
  have hself : pairing R (q i)=r := by
    rw [hqi]
    change ⟪quaternion R,r • quaternion R⟫_ℝ=_
    rw [inner_smul_right,real_inner_self_eq_norm_sq,norm_quaternion]
    ring
  have hsum : (∑j,(s*pairing (u j) (q j)-Real.log (Z s (q j))))-
      (∑j,(s*pairing (w j) (q j)-Real.log (Z s (q j))))=s*r*φ := by
    rw [←sum_sub_distrib]
    calc
      _=(s*pairing (u i) (q i)-Real.log (Z s (q i)))-
          (s*pairing (w i) (q i)-Real.log (Z s (q i))) := by
        apply sum_eq_single i
        · intro j _ hji
          simp [u,Function.update_of_ne hji]
        · simp
      _=s*r*φ := by
        have hui : u i=R := by simp [u]
        rw [hui,hself,hpair]
        dsimp only [φ]
        ring
  have he : (∑j,chordDistance (u j) (w j))=d := by
    calc
      _=chordDistance (u i) (w i) := by
        apply sum_eq_single i
        · intro j _ hji
          simp [u,Function.update_of_ne hji,chordDistance]
        · simp
      _=d:=by simp [u,d]
  change Real.log (profile n s q V u)-Real.log (profile n s q V w)≤s*ε*d at hmax
  rw [log_profile,log_profile] at hmax
  have hk:=kernel_input_modulus n hs.le V w u
  have hsym : (∑j,chordDistance (w j) (u j))=d := by
    simpa only [chordDistance,norm_sub_rev] using he
  rw [hsym] at hk
  apply (mul_le_mul_iff_right₀ hs).mp
  nlinarith only [hmax,hsum,(abs_le.mp hk).2]

/-- A one-root tilt debit reduces the incoming alignment by an explicit amount. -/
lemma single_update_alignment (n : ℕ) {s : ℝ} (hs : 0<s)
    (q : RootIndex n→ℍ) (V : Field n) (w : RootConfig n)
    (i : RootIndex n) (r : ℝ) (R : SU2) (hri : (3/4:ℝ)≤r)
    (hqi : q i=r • quaternion R) {ε : ℝ} (hε : 0≤ε) (hεmax : ε≤1/96)
    (hmax : Real.log (profile n s q V (Function.update w i R))-
      Real.log (profile n s q V w)≤s*ε*chordDistance R (w i)) :
    (3/4:ℝ)*(1-(32/9)*(1/4+ε)^2)≤pairing (w i) (q i) := by
  let d := chordDistance R (w i)
  let φ := potential (R*(w i)⁻¹)
  have hd : 0≤d := norm_nonneg _
  have hφ : 0≤φ := (potential_bounds _).1
  have hnorm : d^2=2*φ := by
    dsimp only [d,chordDistance,φ]
    rw [←norm_relative_chord R (w i)]
    exact norm_quaternion_sub_one_sq _
  have hc : (0:ℝ)≤1/4+ε := by positivity
  have hcost := single_update_alignment_cost n hs q V w i r R hqi ε hmax
  change r*φ≤(1/4+ε)*d at hcost
  have hdb : d≤(8/3)*(1/4+ε) := by
    rcases hd.eq_or_lt with h | h
    · rw [←h]
      positivity
    · apply (mul_le_mul_iff_right₀ h).mp
      nlinarith only [hcost,mul_le_mul_of_nonneg_right hri hφ,hnorm]
  have hφb : φ≤(32/9)*(1/4+ε)^2 := by
    nlinarith only [mul_self_le_mul_self hd hdb,hnorm]
  have hsmall : (32/9:ℝ)*(1/4+ε)^2≤1/4 := by
    nlinarith only [mul_self_le_mul_self hc (show (1/4:ℝ)+ε≤25/96 by linarith)]
  have hp := mul_le_mul_of_nonneg_right hri (show 0≤1-φ by linarith only [hφb,hsmall])
  have hpair (v : SU2) : pairing v (q i)=r*(1-potential (R*v⁻¹)) := by
    rw [hqi]
    change ⟪quaternion v,r • quaternion R⟫_ℝ=_
    rw [inner_smul_right]
    change r*pairing v (quaternion R)=_
    rw [pairing_quaternion]
  rw [hpair]
  change _≤r*(1-φ)
  nlinarith only [hp,hφb]

lemma aligned_of_single_update (n : ℕ) {s : ℝ} (hs : 0<s)
    (q : RootIndex n→ℍ) (V : Field n) (w : RootConfig n)
    (i : RootIndex n) (r : ℝ) (R : SU2) (hri : (3/4:ℝ)≤r)
    (hqi : q i=r • quaternion R)
    (hmax : profile n s q V (Function.update w i R)≤profile n s q V w) :
    (7/12:ℝ)≤pairing (w i) (q i) := by
  have h := single_update_alignment n hs q V w i r R hri hqi (ε:=0) le_rfl (by norm_num)
    (by simp only [mul_zero,zero_mul]; exact sub_nonpos.mpr (Real.log_le_log
      (profile_pos n s q V _) hmax))
  norm_num at h
  exact h


lemma aligned_at_global_peak (n : ℕ) {s : ℝ} (hs : 0<s)
    (q : RootIndex n→ℍ) (V : Field n) (w : RootConfig n)
    (hmax : ∀u,profile n s q V u≤profile n s q V w)
    (i : RootIndex n) (r : ℝ) (R : SU2) (hri : (3/4:ℝ)≤r)
    (hqi : q i=r • quaternion R) : (7/12:ℝ)≤pairing (w i) (q i) :=
  aligned_of_single_update n hs q V w i r R hri hqi (hmax _)

open WilsonKernelGlobalJets WilsonBlockElimination SU2WilsonAveragedStein

lemma kernelCost_smooth (s : ℝ) (v : SU2) :
    ContDiff ℝ ω (fun q : ℍ=>relativeKernelCost s q v) := by
  have he : (fun q : ℍ=>relativeKernelCost s q v)=
      fun q=>(-s)*pairing v q+Real.log (Z s q)+Real.log (rho s 1 1) :=
    funext (fun q=>relativeKernelCost_log s q v)
  rw [he]
  exact ((contDiff_const.mul ((innerSL ℝ (quaternion v)).contDiff)).add
    ((contDiff_Z s).log (fun q=>(Z_pos s q).ne'))).add contDiff_const

lemma hasDerivAt_kernelCost_line (s : ℝ) (q d : ℍ) (v : SU2) (t : ℝ) :
    HasDerivAt (fun r : ℝ=>relativeKernelCost s (q+r • d) v)
      (fderiv ℝ (fun a : ℍ=>relativeKernelCost s a v) (q+t • d) d) t := by
  have hf := (kernelCost_smooth s v).differentiable (by simp)
  have hl : HasDerivAt (fun r : ℝ=>q+r • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add q
  exact (hf (q+t • d)).hasFDerivAt.comp_hasDerivAt t hl

lemma hasDerivAt_kernelCost_line_first (s : ℝ) (q d : ℍ) (v : SU2) (t : ℝ) :
    HasDerivAt (fun r : ℝ=>fderiv ℝ (fun a : ℍ=>relativeKernelCost s a v) (q+r • d) d)
      (s^2*covariance volume (weight s (q+t • d)) (pairingMark d) (pairingMark d)) t := by
  let F := fun a : ℍ=>relativeKernelCost s a v
  have hf : ContDiff ℝ ω F := kernelCost_smooth s v
  have hd := (hf.fderiv_right (m:=ω) (by simp)).differentiable (by simp)
  have hl : HasDerivAt (fun r : ℝ=>q+r • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add q
  have he := ((hd (q+t • d)).hasFDerivAt.clm_apply (hasFDerivAt_const d (q+t • d))).comp_hasDerivAt t hl
  convert! he using 1
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    zero_apply,map_zero,zero_add,ContinuousLinearMap.flip_apply,F,
    relativeKernelCost_hessian,logZ_hessian]

lemma kernelCost_line_convex (s : ℝ) (q d : ℍ) (v : SU2) :
    ConvexOn ℝ Set.univ (fun r : ℝ=>relativeKernelCost s (q+r • d) v) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    ((kernelCost_smooth s v).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    (fun t _=>(hasDerivAt_kernelCost_line s q d v t).hasDerivWithinAt)
    (fun t _=>(hasDerivAt_kernelCost_line_first s q d v t).hasDerivWithinAt)
  intro t _
  exact mul_nonneg (sq_nonneg s) (covariance_self_nonneg volume
    (weight s (q+t • d)) (pairingMark d) (weight_pos s _))

lemma kernelCost_supporting (s : ℝ) (q r : ℍ) (v : SU2) :
    relativeKernelCost s q v+
      fderiv ℝ (fun a : ℍ=>relativeKernelCost s a v) q (r-q)≤relativeKernelCost s r v := by
  have h := (kernelCost_line_convex s q (r-q) v).le_slope_of_hasDerivAt
    (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ)) (by norm_num)
    (hasDerivAt_kernelCost_line s q (r-q) v 0)
  simp only [zero_smul,add_zero] at h
  simp only [slope_def_field,sub_zero,div_one,zero_smul,add_zero,one_smul] at h
  have hqr : q+(r-q)=r := by abel
  rw [hqr] at h
  linarith only [h]


open SU2WilsonAveragedPaths WilsonBlockGauge
open MaxwellAveragedBlock (cellPoint Cell)

def pairMean (n : ℕ) (X : Link 4 (doubleIndex n)→ℍ) (l : Link 4 n) : ℍ :=
  (1/16:ℝ) • ∑ε : Cell 4,X (cellPoint l.1 ε,l.2)*X (cellPoint l.1 ε+step l.2,l.2)

def pairLinear (n : ℕ) (W : Field (doubleIndex n))
    (H : Link 4 (doubleIndex n)→ℍ) (l : Link 4 n) : ℍ :=
  (1/16:ℝ) • ∑ε : Cell 4,
    (H (cellPoint l.1 ε,l.2)*quaternion (W (cellPoint l.1 ε+step l.2,l.2))+
     quaternion (W (cellPoint l.1 ε,l.2))*H (cellPoint l.1 ε+step l.2,l.2))

def pairQuadratic (n : ℕ) (H : Link 4 (doubleIndex n)→ℍ) (l : Link 4 n) : ℍ :=
  pairMean n H l

lemma pairMean_rooted (n : ℕ) (V : Field n) (u : RootConfig n) (l : Link 4 n) :
    mean (rootedSection n V u) l=pairMean n (fun e=>quaternion (rootedSection n V u e)) l := by
  have hg : gaugeFix (rootedSection n V u)=rootedSection n V u :=
    SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField n _ _
  simp only [mean,path_eq_gaugeFix_pair,hg,quaternion_mul,pairMean]

lemma pairMean_expansion (n : ℕ) (U W : Field (doubleIndex n)) (l : Link 4 n) :
    pairMean n (fun e=>quaternion (U e)) l-pairMean n (fun e=>quaternion (W e)) l=
      pairLinear n W (fun e=>quaternion (U e)-quaternion (W e)) l+
      pairQuadratic n (fun e=>quaternion (U e)-quaternion (W e)) l := by
  simp only [pairMean,pairLinear,pairQuadratic,←smul_add,←smul_sub,←sum_add_distrib,←sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro ε _
  noncomm_ring

lemma pairLinear_norm (n : ℕ) (W : Field (doubleIndex n))
    (H : Link 4 (doubleIndex n)→ℍ) (l : Link 4 n) :
    ‖pairLinear n W H l‖≤(1/16:ℝ)*∑ε : Cell 4,
      (‖H (cellPoint l.1 ε,l.2)‖+‖H (cellPoint l.1 ε+step l.2,l.2)‖) := by
  unfold pairLinear
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/16)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro ε _
  simpa only [norm_mul,norm_quaternion,mul_one,one_mul] using
    norm_add_le (H (cellPoint l.1 ε,l.2)*quaternion (W (cellPoint l.1 ε+step l.2,l.2)))
      (quaternion (W (cellPoint l.1 ε,l.2))*H (cellPoint l.1 ε+step l.2,l.2))

lemma pairLinear_sum (n : ℕ) (W : Field (doubleIndex n))
    (H : Link 4 (doubleIndex n)→ℍ) :
    (∑l : Link 4 n,‖pairLinear n W H l‖)≤(1/8:ℝ)*∑e,‖H e‖ := by
  calc
    _≤∑l : Link 4 n,(1/16:ℝ)*∑ε : Cell 4,
        (‖H (cellPoint l.1 ε,l.2)‖+‖H (cellPoint l.1 ε+step l.2,l.2)‖) :=
      sum_le_sum (fun l _=>pairLinear_norm n W H l)
    _=_ := by rw [←mul_sum,sum_cells_pair n (fun e=>‖H e‖)];ring

lemma pairQuadratic_norm (n : ℕ) (H : Link 4 (doubleIndex n)→ℍ) (l : Link 4 n) :
    ‖pairQuadratic n H l‖≤(1/32:ℝ)*∑ε : Cell 4,
      (‖H (cellPoint l.1 ε,l.2)‖^2+‖H (cellPoint l.1 ε+step l.2,l.2)‖^2) := by
  unfold pairQuadratic pairMean
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/16)]
  calc
    _≤(1/16:ℝ)*∑ε : Cell 4,
        ((‖H (cellPoint l.1 ε,l.2)‖^2+‖H (cellPoint l.1 ε+step l.2,l.2)‖^2)/2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro ε _
      rw [norm_mul]
      nlinarith only [sq_nonneg (‖H (cellPoint l.1 ε,l.2)‖-‖H (cellPoint l.1 ε+step l.2,l.2)‖)]
    _=_ := by rw [←sum_div];ring

lemma pairQuadratic_sum (n : ℕ) (H : Link 4 (doubleIndex n)→ℍ) :
    (∑l : Link 4 n,‖pairQuadratic n H l‖)≤(1/16:ℝ)*∑e,‖H e‖^2 := by
  calc
    _≤∑l : Link 4 n,(1/32:ℝ)*∑ε : Cell 4,
        (‖H (cellPoint l.1 ε,l.2)‖^2+‖H (cellPoint l.1 ε+step l.2,l.2)‖^2) :=
      sum_le_sum (fun l _=>pairQuadratic_norm n H l)
    _=_ := by rw [←mul_sum,sum_cells_pair n (fun e=>‖H e‖^2)];ring


def nextCost (n : ℕ) (s : ℝ) (V : Field n) (X : Link 4 (doubleIndex n)→ℍ) : ℝ :=
  ∑l : Link 4 n,relativeKernelCost s (pairMean n X l) (V l)

def response (n : ℕ) (s : ℝ) (V : Field n) (W : Field (doubleIndex n))
    (H : Link 4 (doubleIndex n)→ℍ) : ℝ :=
  ∑l : Link 4 n,fderiv ℝ (fun a : ℍ=>relativeKernelCost s a (V l))
    (pairMean n (fun e=>quaternion (W e)) l) (pairLinear n W H l)

lemma pairLinear_add (n : ℕ) (W : Field (doubleIndex n))
    (H J : Link 4 (doubleIndex n)→ℍ) (l : Link 4 n) :
    pairLinear n W (H+J) l=pairLinear n W H l+pairLinear n W J l := by
  simp only [pairLinear,Pi.add_apply,add_mul,mul_add,←smul_add,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro ε _
  abel

lemma response_add (n : ℕ) (s : ℝ) (V : Field n) (W : Field (doubleIndex n))
    (H J : Link 4 (doubleIndex n)→ℍ) :
    response n s V W (H+J)=response n s V W H+response n s V W J := by
  simp only [response,pairLinear_add,map_add,sum_add_distrib]

lemma response_bound (n : ℕ) {s : ℝ} (hs : 0≤s) (V : Field n)
    (W : Field (doubleIndex n)) (H : Link 4 (doubleIndex n)→ℍ) :
    |response n s V W H|≤(s/4)*∑e,‖H e‖ := by
  have hrow (l : Link 4 n) :
      |fderiv ℝ (fun a : ℍ=>relativeKernelCost s a (V l))
        (pairMean n (fun e=>quaternion (W e)) l) (pairLinear n W H l)|≤
      (2*s)*‖pairLinear n W H l‖ := by
    rw [←Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right
        (by simpa only [abs_of_nonneg hs] using (relativeKernelCost_first_bound s
          (pairMean n (fun e=>quaternion (W e)) l) (V l))) (norm_nonneg _))
  calc
    _≤∑l : Link 4 n,(2*s)*‖pairLinear n W H l‖ :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun l _=>hrow l))
    _=(2*s)*∑l : Link 4 n,‖pairLinear n W H l‖ := by rw [mul_sum]
    _≤(2*s)*((1/8:ℝ)*∑e,‖H e‖) :=
      mul_le_mul_of_nonneg_left (pairLinear_sum n W H) (by positivity)
    _=_ := by ring

lemma nextCost_lower (n : ℕ) {s : ℝ} (hs : 0≤s) (V : Field n)
    (U W : Field (doubleIndex n)) :
    nextCost n s V (fun e=>quaternion (W e))+
      response n s V W (fun e=>quaternion (U e)-quaternion (W e))-
      (s/8)*∑e,‖quaternion (U e)-quaternion (W e)‖^2≤
    nextCost n s V (fun e=>quaternion (U e)) := by
  let H := fun e=>quaternion (U e)-quaternion (W e)
  let D := fun l : Link 4 n=>fderiv ℝ (fun a : ℍ=>relativeKernelCost s a (V l))
    (pairMean n (fun e=>quaternion (W e)) l)
  have he : nextCost n s V (fun e=>quaternion (W e))+response n s V W H+
      (∑l : Link 4 n,D l (pairQuadratic n H l))≤nextCost n s V (fun e=>quaternion (U e)) := by
    have hh := sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>
      kernelCost_supporting s (pairMean n (fun e=>quaternion (W e)) l)
        (pairMean n (fun e=>quaternion (U e)) l) (V l))
    simp_rw [pairMean_expansion,map_add] at hh
    simpa only [sum_add_distrib,nextCost,response,H,D,add_assoc] using hh
  have hq : |∑l : Link 4 n,D l (pairQuadratic n H l)|≤(s/8)*∑e,‖H e‖^2 := by
    calc
      _≤∑l : Link 4 n,(2*s)*‖pairQuadratic n H l‖ := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
        intro l _
        rw [←Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right
            (by simpa only [D,abs_of_nonneg hs] using (relativeKernelCost_first_bound s
              (pairMean n (fun e=>quaternion (W e)) l) (V l))) (norm_nonneg _))
      _=(2*s)*∑l : Link 4 n,‖pairQuadratic n H l‖ := by rw [mul_sum]
      _≤(2*s)*((1/16:ℝ)*∑e,‖H e‖^2) :=
        mul_le_mul_of_nonneg_left (pairQuadratic_sum n H) (by positivity)
      _=_ := by ring
  change nextCost n s V (fun e=>quaternion (W e))+response n s V W H-
    (s/8)*∑e,‖H e‖^2≤_
  linarith only [he,(abs_le.mp hq).1]


open WilsonFlatKineticComparison SU2WilsonAveragedHaarFrames

def rootCurve {n : ℕ} (u w : RootConfig n) (t : ℝ) : RootConfig n :=
  fun i=>expChart (t • vectorL (relativeScore (u i) (w i)))*w i

lemma rootCurve_zero {n : ℕ} (u w : RootConfig n) : rootCurve u w 0=w := by
  funext i
  simp only [rootCurve,zero_smul,expChart_zero,one_mul]

lemma relativeScore_right (u w r : SU2) : relativeScore (u*r) (w*r)=relativeScore u w := by
  unfold relativeScore
  have he : (u*r)*(w*r)⁻¹=u*w⁻¹ := by group
  rw [he]

lemma rooted_curve_variation (n : ℕ) (V : Field n) (u w : RootConfig n) (t : ℝ) :
    leftVariation (rootedSection n V w)
      (fun e=>relativeScore (rootedSection n V u e) (rootedSection n V w e)) t=
        rootedSection n V (rootCurve u w t) := by
  funext e
  simp only [leftVariation,rootedSection_eq_extendNoise,Pi.mul_apply]
  obtain ⟨x,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  rcases x with (i|i)|j
  all_goals simp only [extendNoise_index]
  · simp only [relativeScore,mul_inv_cancel,quaternion_one,Quaternion.im_one,map_zero]
    simp
  · rw [relativeScore_right]
    simp only [rootCurve,mul_assoc]
  · split_ifs
    · simp only [relativeScore,mul_inv_cancel,quaternion_one,Quaternion.im_one,map_zero]
      simp
    · rw [relativeScore_right]
      simp only [rootCurve,mul_assoc]

lemma rootCurve_derivative {n : ℕ} (u w : RootConfig n) (i : RootIndex n) :
    HasDerivAt (fun t : ℝ=>quaternion (rootCurve u w t i))
      (relativeScore (u i) (w i)*quaternion (w i)) 0 := by
  have hi : imaginary (vectorL (relativeScore (u i) (w i)))=relativeScore (u i) (w i) := by
    rw [imaginary_vectorL,←Quaternion.sub_re_self,relativeScore_re]
    simp only [Quaternion.coe_zero,sub_zero]
  simpa only [rootCurve,quaternion_mul,hi] using
    (SU2WilsonAveragedHessian.hasDerivAt_expChart
      (vectorL (relativeScore (u i) (w i)))).mul_const (quaternion (w i))

lemma rooted_curve_derivative (n : ℕ) (V : Field n) (u w : RootConfig n)
    (e : Link 4 (doubleIndex n)) :
    HasDerivAt (fun t : ℝ=>quaternion (rootedSection n V (rootCurve u w t) e))
      (relativeScore (rootedSection n V u e) (rootedSection n V w e)*
        quaternion (rootedSection n V w e)) 0 := by
  have hi : imaginary (vectorL (relativeScore (rootedSection n V u e) (rootedSection n V w e)))=
      relativeScore (rootedSection n V u e) (rootedSection n V w e) := by
    rw [imaginary_vectorL,←Quaternion.sub_re_self,relativeScore_re]
    simp only [Quaternion.coe_zero,sub_zero]
  have he := (SU2WilsonAveragedHessian.hasDerivAt_expChart
    (vectorL (relativeScore (rootedSection n V u e) (rootedSection n V w e)))).mul_const
      (quaternion (rootedSection n V w e))
  have hh : (fun t : ℝ=>quaternion (rootedSection n V (rootCurve u w t) e))=
      fun t : ℝ=>quaternion (leftVariation (rootedSection n V w)
        (fun f=>relativeScore (rootedSection n V u f) (rootedSection n V w f)) t e) := by
    funext t
    rw [rooted_curve_variation]
  rw [hh]
  simpa only [leftVariation,quaternion_mul,hi] using he

set_option maxHeartbeats 150000 in
lemma nextCost_curve_derivative (n : ℕ) (s : ℝ) (V : Field n) (u w : RootConfig n) :
    HasDerivAt (fun t : ℝ=>nextCost n s V
      (fun e=>quaternion (rootedSection n V (rootCurve u w t) e)))
      (response n s V (rootedSection n V w)
        (fun e=>relativeScore (rootedSection n V u e) (rootedSection n V w e)*
          quaternion (rootedSection n V w e))) 0 := by
  let W := rootedSection n V w
  let H := fun e=>relativeScore (rootedSection n V u e) (W e)*quaternion (W e)
  have hm (l : Link 4 n) :
      HasDerivAt (fun t : ℝ=>pairMean n
        (fun e=>quaternion (rootedSection n V (rootCurve u w t) e)) l)
        (pairLinear n W H l) 0 := by
    have h := (HasDerivAt.fun_sum (u:=univ) (fun ε (_ : ε∈(univ : Finset (Cell 4)))=>
      (rooted_curve_derivative n V u w (cellPoint l.1 ε,l.2)).mul
      (rooted_curve_derivative n V u w (cellPoint l.1 ε+step l.2,l.2)))).const_smul (1/16:ℝ)
    simp only [rootCurve_zero] at h
    convert! h using 1
  have hd (l : Link 4 n) : HasDerivAt (fun t : ℝ=>relativeKernelCost s
      (pairMean n (fun e=>quaternion (rootedSection n V (rootCurve u w t) e)) l) (V l))
      (fderiv ℝ (fun a : ℍ=>relativeKernelCost s a (V l))
        (pairMean n (fun e=>quaternion (W e)) l) (pairLinear n W H l)) 0 := by
    have hc := (((kernelCost_smooth s (V l)).differentiable (by simp))
      (pairMean n (fun e=>quaternion (rootedSection n V (rootCurve u w 0) e)) l)).hasFDerivAt
    have hh := hc.comp_hasDerivAt
      (f := fun t => pairMean n (fun e => quaternion (rootedSection n V (rootCurve u w t) e)) l) 0 (hm l)
    simp only [rootCurve_zero] at hh
    convert! hh using 1
  exact HasDerivAt.fun_sum (u:=univ) (fun l _=>hd l)

def profileCost (n : ℕ) (s : ℝ) (q : RootIndex n→ℍ) (V : Field n) (u : RootConfig n) : ℝ :=
  (-s)*(∑i,pairing (u i) (q i))+nextCost n s V (fun e=>quaternion (rootedSection n V u e))

lemma nextCost_log (n : ℕ) (s : ℝ) (V : Field n) (u : RootConfig n) :
    nextCost n s V (fun e=>quaternion (rootedSection n V u e))=
      -Real.log (SU2WilsonAveragedBlock.density n s (V,rootedSection n V u))+
        ∑_l : Link 4 n,Real.log (rho s 1 1) := by
  have hl : Real.log (SU2WilsonAveragedBlock.density n s (V,rootedSection n V u))=
      ∑l : Link 4 n,Real.log (rho s (mean (rootedSection n V u) l) (V l)) := by
    exact Real.log_prod (fun l _=>(rho_pos s (mean (rootedSection n V u) l) (V l)).ne')
  rw [hl]
  simp only [nextCost,←pairMean_rooted,relativeKernelCost,sum_add_distrib,sum_neg_distrib]

lemma profileCost_log (n : ℕ) (s : ℝ) (q : RootIndex n→ℍ) (V : Field n) (u : RootConfig n) :
    profileCost n s q V u= -Real.log (profile n s q V u)-
      (∑i,Real.log (Z s (q i)))+(∑_l : Link 4 n,Real.log (rho s 1 1)) := by
  have h := log_profile n s q V u
  rw [sum_sub_distrib,←mul_sum] at h
  unfold profileCost
  rw [nextCost_log]
  linarith only [h]

lemma profileCost_min (n : ℕ) (s : ℝ) (q : RootIndex n→ℍ) (V : Field n) (w : RootConfig n)
    (hmax : ∀u,profile n s q V u≤profile n s q V w) (u : RootConfig n) :
    profileCost n s q V w≤profileCost n s q V u := by
  rw [profileCost_log,profileCost_log]
  have h := Real.log_le_log (profile_pos n s q V u) (hmax u)
  linarith only [h]

def profileSlope (n : ℕ) (s : ℝ) (q : RootIndex n→ℍ) (V : Field n)
    (w u : RootConfig n) : ℝ :=
  (-s)*(∑i,⟪relativeScore (u i) (w i)*quaternion (w i),q i⟫_ℝ)+
    response n s V (rootedSection n V w)
      (fun e=>relativeScore (rootedSection n V u e) (rootedSection n V w e)*
        quaternion (rootedSection n V w e))

lemma profileCost_hasDerivAt (n : ℕ) (s : ℝ) (q : RootIndex n→ℍ)
    (V : Field n) (w u : RootConfig n) :
    HasDerivAt (fun t=>profileCost n s q V (rootCurve u w t)) (profileSlope n s q V w u) 0 := by
  have hp (i : RootIndex n) : HasDerivAt (fun t : ℝ=>pairing (rootCurve u w t i) (q i))
      ⟪relativeScore (u i) (w i)*quaternion (w i),q i⟫_ℝ 0 := by
    simpa only [inner_zero_right,zero_add,pairing] using
      (rootCurve_derivative u w i).inner ℝ (hasDerivAt_const 0 (q i))
  exact ((HasDerivAt.fun_sum (u:=univ) (fun i _=>hp i)).const_mul (-s)).add
    (nextCost_curve_derivative n s V u w)

lemma profileCost_stationary_curve (n : ℕ) (s : ℝ) (q : RootIndex n→ℍ)
    (V : Field n) (w u : RootConfig n)
    (hmax : ∀t : ℝ,profile n s q V (rootCurve u w t)≤profile n s q V w) :
    (-s)*(∑i,⟪relativeScore (u i) (w i)*quaternion (w i),q i⟫_ℝ)+
      response n s V (rootedSection n V w)
        (fun e=>relativeScore (rootedSection n V u e) (rootedSection n V w e)*
          quaternion (rootedSection n V w e))=0 := by
  have hm : IsLocalMin (fun t : ℝ=>profileCost n s q V (rootCurve u w t)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change profileCost n s q V (rootCurve u w 0)≤profileCost n s q V (rootCurve u w t)
    rw [rootCurve_zero]
    rw [profileCost_log,profileCost_log]
    have hl := Real.log_le_log (profile_pos n s q V (rootCurve u w t)) (hmax t)
    linarith only [hl]
  exact hm.hasDerivAt_eq_zero (profileCost_hasDerivAt n s q V w u)

lemma rooted_potential_sum (n : ℕ) (V : Field n) (u w : RootConfig n) :
    (∑e : Link 4 (doubleIndex n),potential (rootedSection n V u e*(rootedSection n V w e)⁻¹))=
      ∑i,potential (u i*(w i)⁻¹) := by
  have he (e : Link 4 (doubleIndex n)) :
      potential (rootedSection n V u e*(rootedSection n V w e)⁻¹)=
      SU2WilsonAveragedSmallFieldHessian.rootedAmplitude n (fun i=>potential (u i*(w i)⁻¹)) e := by
    have hright (a b r : SU2) : potential ((a*r)*(b*r)⁻¹)=potential (a*b⁻¹) := by
      congr 1
      group
    rw [rootedSection_eq_extendNoise,rootedSection_eq_extendNoise]
    simp only [Pi.mul_apply,hright]
    obtain ⟨x,rfl⟩:=(blockIndexEquiv 4 n).surjective e
    rcases x with (k|k)|k
    all_goals simp only [extendNoise_index,SU2WilsonAveragedSmallFieldHessian.rootedAmplitude,
      Equiv.symm_apply_apply]
    all_goals first | rfl | (split_ifs <;> simp [SU2WilsonAssembly.Periodic.potential_one]) |
      simp [SU2WilsonAssembly.Periodic.potential_one]
  simp_rw [he]
  exact WilsonConditionalCenter.rootedAmplitude_sum n _

lemma rooted_square_sum (n : ℕ) (V : Field n) (u w : RootConfig n) :
    (∑e : Link 4 (doubleIndex n),‖quaternion (rootedSection n V u e)-quaternion (rootedSection n V w e)‖^2)=
      2*∑i,potential (u i*(w i)⁻¹) := by
  simp_rw [←norm_relative_chord,norm_quaternion_sub_one_sq]
  rw [←mul_sum,rooted_potential_sum]

lemma rooted_radial_sum (n : ℕ) (V : Field n) (u w : RootConfig n) :
    (∑e : Link 4 (doubleIndex n),‖-(potential
      (rootedSection n V u e*(rootedSection n V w e)⁻¹)) • quaternion (rootedSection n V w e)‖)=
      ∑i,potential (u i*(w i)⁻¹) := by
  simp only [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (potential_bounds _).1,
    norm_quaternion,mul_one]
  exact rooted_potential_sum n V u w

lemma annular_direction (q : ℍ) (hq : (3/4:ℝ)≤‖q‖) :
    ∃ r : ℝ,∃ R : SU2,(3/4:ℝ)≤r ∧ q=r • quaternion R := by
  have hpos : 0<‖q‖ := by linarith only [hq]
  let z := ‖q‖⁻¹ • q
  have hz : ‖z‖=1 := by
    simp only [z,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg q),
      inv_mul_cancel₀ hpos.ne']
  let R : SU2 := ⟨matrix z,matrix_mem z hz⟩
  have hR : quaternion R=z := by
    apply matrix_injective
    exact matrix_quaternion R
  refine ⟨‖q‖,R,hq,?_⟩
  rw [hR]
  simp only [z,smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]

lemma incoming_increment (q : ℍ) (u w : SU2) :
    pairing u q-pairing w q=
      ⟪relativeScore u w*quaternion w,q⟫_ℝ-potential (u*w⁻¹)*pairing w q := by
  have h := congrArg (fun x : ℍ=>⟪x,q⟫_ℝ) (relative_increment_error u w)
  simp only [inner_sub_left,inner_smul_left,starRingEnd_apply,star_trivial,neg_mul] at h
  change ⟪quaternion u,q⟫_ℝ-⟪quaternion w,q⟫_ℝ=
    ⟪relativeScore u w*quaternion w,q⟫_ℝ-potential (u*w⁻¹)*⟪quaternion w,q⟫_ℝ
  linarith only [h]

lemma profileCost_supporting (n : ℕ) {s : ℝ} (hs : 0<s)
    (q : RootIndex n→ℍ) (V : Field n) (w u : RootConfig n) (a₀ : ℝ)
    (halign : ∀i,a₀*potential (u i*(w i)⁻¹)≤
      potential (u i*(w i)⁻¹)*pairing (w i) (q i)) :
    profileSlope n s q V w u+s*(a₀-1/2)*(∑i,potential (u i*(w i)⁻¹))≤
      profileCost n s q V u-profileCost n s q V w := by
  let U := rootedSection n V u
  let W := rootedSection n V w
  let H := fun e=>relativeScore (U e) (W e)*quaternion (W e)
  let N := fun e=>-(potential (U e*(W e)⁻¹)) • quaternion (W e)
  let m := ∑i,potential (u i*(w i)⁻¹)
  let a := ∑i,⟪relativeScore (u i) (w i)*quaternion (w i),q i⟫_ℝ
  let b := ∑i,potential (u i*(w i)⁻¹)*pairing (w i) (q i)
  have hb : a₀*m≤b := by
    rw [mul_sum]
    exact sum_le_sum (fun i _=>halign i)
  have hd : (fun e=>quaternion (U e)-quaternion (W e))=H+N := by
    funext e
    have h := relative_increment_error (U e) (W e)
    change quaternion (U e)-quaternion (W e)=H e+N e
    dsimp only [H,N]
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hr := response_bound n hs.le V W N
  rw [rooted_radial_sum] at hr
  change |response n s V W N|≤(s/4)*m at hr
  have hn := nextCost_lower n hs.le V U W
  rw [hd,response_add,rooted_square_sum] at hn
  change nextCost n s V (fun e=>quaternion (W e))+(response n s V W H+
    response n s V W N)-(s/8)*(2*m)≤nextCost n s V (fun e=>quaternion (U e)) at hn
  have hi : (∑i,pairing (u i) (q i))-(∑i,pairing (w i) (q i))=a-b := by
    rw [←sum_sub_distrib]
    simp_rw [incoming_increment]
    dsimp only [a,b]
    rw [sum_sub_distrib]
  change (-s)*a+response n s V W H+s*(a₀-1/2)*m≤_
  unfold profileCost
  change (-s)*a+response n s V W H+s*(a₀-1/2)*m≤
    (-s)*(∑i,pairing (u i) (q i))+nextCost n s V (fun e=>quaternion (U e))-
    ((-s)*(∑i,pairing (w i) (q i))+nextCost n s V (fun e=>quaternion (W e)))
  have hsi := congrArg (fun x : ℝ=>s*x) hi
  nlinarith only [hn,(abs_le.mp hr).1,hsi,mul_le_mul_of_nonneg_left hb hs.le]

lemma profileCost_growth_of_alignment (n : ℕ) {s : ℝ} (hs : 0<s)
    (q : RootIndex n→ℍ) (V : Field n) (w u : RootConfig n)
    (halign : ∀i,(7/12:ℝ)*potential (u i*(w i)⁻¹)≤
      potential (u i*(w i)⁻¹)*pairing (w i) (q i))
    (hstationary : (-s)*(∑i,⟪relativeScore (u i) (w i)*quaternion (w i),q i⟫_ℝ)+
      response n s V (rootedSection n V w)
        (fun e=>relativeScore (rootedSection n V u e) (rootedSection n V w e)*
          quaternion (rootedSection n V w e))=0) :
    (s/12)*(∑i,potential (u i*(w i)⁻¹))≤
      profileCost n s q V u-profileCost n s q V w := by
  have h := profileCost_supporting n hs q V w u (7/12) halign
  change profileSlope n s q V w u=0 at hstationary
  rwa [hstationary,zero_add,show s*((7/12:ℝ)-1/2)=s/12 by ring] at h

lemma profileCost_growth (n : ℕ) {s : ℝ} (hs : 0<s)
    (q : RootIndex n→ℍ) (V : Field n) (w : RootConfig n)
    (hmax : ∀u,profile n s q V u≤profile n s q V w)
    (hq : ∀i,(3/4:ℝ)≤‖q i‖) (u : RootConfig n) :
    (s/12)*(∑i,potential (u i*(w i)⁻¹))≤
      profileCost n s q V u-profileCost n s q V w := by
  apply profileCost_growth_of_alignment n hs q V w u
  · intro i
    obtain ⟨r,R,hr,hR⟩ := annular_direction (q i) (hq i)
    have hp := aligned_at_global_peak n hs q V w hmax i r R hr hR
    nlinarith only [mul_le_mul_of_nonneg_left hp (potential_bounds (u i*(w i)⁻¹)).1]
  · exact profileCost_stationary_curve n s q V w u (fun _=>hmax _)

lemma profile_log_growth (n : ℕ) {s : ℝ} (hs : 0<s)
    (q : RootIndex n→ℍ) (V : Field n) (w : RootConfig n)
    (hmax : ∀u,profile n s q V u≤profile n s q V w)
    (hq : ∀i,(3/4:ℝ)≤‖q i‖) (u : RootConfig n) :
    (s/12)*(∑i,potential (u i*(w i)⁻¹))≤
      -Real.log (profile n s q V u)+Real.log (profile n s q V w) := by
  have h := profileCost_growth n hs q V w hmax hq u
  rw [profileCost_log,profileCost_log] at h
  linarith only [h]


open SU2WilsonAveragedRegional

def incomingMean (n : ℕ) (X : Field (doubleIndex (doubleIndex n))) (V : Field n)
    (i : RootIndex n) : ℍ :=
  mean X (rootLink n i)*quaternion ((referenceLift V (rootLink n i))⁻¹)

lemma norm_incomingMean (n : ℕ) (X : Field (doubleIndex (doubleIndex n))) (V : Field n)
    (i : RootIndex n) : ‖incomingMean n X V i‖=‖mean X (rootLink n i)‖ := by
  simp only [incomingMean,norm_mul,norm_quaternion,mul_one]

lemma rho_right_frame (s : ℝ) (q : ℍ) (u r : SU2) :
    rho s q (u*r)=rho s (q*quaternion r⁻¹) u := by
  simpa only [frame_apply,quaternion_one,one_mul,mul_assoc,mul_inv_cancel,mul_one] using (rho_frame s 1 r (u*r) q).symm

lemma incoming_log_difference (n : ℕ) (s : ℝ) (X : Field (doubleIndex (doubleIndex n)))
    (V : Field n) (u w : RootConfig n) :
    Real.log (SU2WilsonAveragedBlock.density (doubleIndex n) s (rootedSection n V u,X))-
      Real.log (SU2WilsonAveragedBlock.density (doubleIndex n) s (rootedSection n V w,X))=
    ∑i, (Real.log (rho s (incomingMean n X V i) (u i))-
      Real.log (rho s (incomingMean n X V i) (w i))) := by
  have he (e : Link 4 (doubleIndex n)) :
      Real.log (rho s (mean X e) (rootedSection n V u e))-
        Real.log (rho s (mean X e) (rootedSection n V w e))=
      SU2WilsonAveragedSmallFieldHessian.rootedAmplitude n
        (fun i=>Real.log (rho s (incomingMean n X V i) (u i))-
          Real.log (rho s (incomingMean n X V i) (w i))) e := by
    rw [rootedSection_eq_extendNoise,rootedSection_eq_extendNoise]
    simp only [Pi.mul_apply]
    obtain ⟨x,rfl⟩:=(blockIndexEquiv 4 n).surjective e
    rcases x with (k|k)|k
    all_goals simp only [extendNoise_index,SU2WilsonAveragedSmallFieldHessian.rootedAmplitude,
      Equiv.symm_apply_apply]
    · simp
    · dsimp only [incomingMean,rootLink]
      rw [rho_right_frame,rho_right_frame]
    · split_ifs
      · simp
      · dsimp only [incomingMean,rootLink]
        rw [rho_right_frame,rho_right_frame]
  change Real.log (∏e,rho s (mean X e) (rootedSection n V u e))-
    Real.log (∏e,rho s (mean X e) (rootedSection n V w e))=_
  rw [Real.log_prod (fun e _=>(rho_pos s (mean X e) (rootedSection n V u e)).ne'),
    Real.log_prod (fun e _=>(rho_pos s (mean X e) (rootedSection n V w e)).ne'),←sum_sub_distrib]
  simp_rw [he]
  exact WilsonConditionalCenter.rootedAmplitude_sum n _

def twoKernel (n : ℕ) (s : ℝ) (X : Field (doubleIndex (doubleIndex n))) (V : Field n) :
    C(RootConfig n,ℝ) :=
  ⟨fun u=>SU2WilsonAveragedBlock.density (doubleIndex n) s (rootedSection n V u,X)*
    SU2WilsonAveragedBlock.density n s (V,rootedSection n V u),by fun_prop⟩

lemma twoKernel_pos (n : ℕ) (s : ℝ) (X : Field (doubleIndex (doubleIndex n))) (V : Field n)
    (u : RootConfig n) : 0<twoKernel n s X V u := by
  exact mul_pos (SU2WilsonAveragedBlock.density_pos _ _ _) (SU2WilsonAveragedBlock.density_pos _ _ _)

lemma twoKernel_log_difference (n : ℕ) (s : ℝ) (X : Field (doubleIndex (doubleIndex n)))
    (V : Field n) (u w : RootConfig n) :
    Real.log (twoKernel n s X V u)-Real.log (twoKernel n s X V w)=
      Real.log (profile n s (incomingMean n X V) V u)-Real.log (profile n s (incomingMean n X V) V w) := by
  have hi := incoming_log_difference n s X V u w
  simp_rw [log_rho_eq] at hi
  rw [log_profile,log_profile]
  change Real.log (SU2WilsonAveragedBlock.density (doubleIndex n) s (rootedSection n V u,X)*
    SU2WilsonAveragedBlock.density n s (V,rootedSection n V u))-
    Real.log (SU2WilsonAveragedBlock.density (doubleIndex n) s (rootedSection n V w,X)*
    SU2WilsonAveragedBlock.density n s (V,rootedSection n V w))=_
  rw [Real.log_mul (SU2WilsonAveragedBlock.density_pos _ _ _).ne' (SU2WilsonAveragedBlock.density_pos _ _ _).ne',
    Real.log_mul (SU2WilsonAveragedBlock.density_pos _ _ _).ne' (SU2WilsonAveragedBlock.density_pos _ _ _).ne']
  rw [sum_sub_distrib] at hi
  linarith only [hi]

/-- The exact incoming and outgoing normalized kernels, conditional on the old field. -/
theorem exists_twoKernel_growth {s : ℝ} (hs : 0<s) (n : ℕ)
    (X : Field (doubleIndex (doubleIndex n))) (V : Field n)
    (hX : ∀i : RootIndex n,(3/4:ℝ)≤‖mean X (rootLink n i)‖) :
    ∃w : RootConfig n,∀u : RootConfig n,
      (s/12)*(∑i,potential (u i*(w i)⁻¹))≤
        -Real.log (twoKernel n s X V u)+Real.log (twoKernel n s X V w) := by
  obtain ⟨w,_,hw⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (profile n s (incomingMean n X V) V).continuous.continuousOn
  refine ⟨w,fun u=>?_⟩
  have h := profile_log_growth n hs (incomingMean n X V) V w
    (fun v=>hw (Set.mem_univ v)) (fun i=>by simpa only [norm_incomingMean] using hX i) u
  have he := twoKernel_log_difference n s X V u w
  linarith only [h,he]


lemma profile_fiber_growth {s : ℝ} (hs : 0<s) (n : ℕ) (q : RootIndex n→ℍ)
    (V : Field n) (D : Finset (RootIndex n)) (w : RootConfig n)
    (hpeak : ∀u : RootConfig n,(∀i∉D,u i=w i)→profile n s q V u≤profile n s q V w)
    (hq : ∀i∈D,(3/4:ℝ)≤‖q i‖) (u : RootConfig n) (hu : ∀i∉D,u i=w i) :
    (s/12)*(∑i∈D,potential (u i*(w i)⁻¹))≤
      -Real.log (profile n s q V u)+Real.log (profile n s q V w) := by
  have ha (i : RootIndex n) : (7/12:ℝ)*potential (u i*(w i)⁻¹)≤
      potential (u i*(w i)⁻¹)*pairing (w i) (q i) := by
    by_cases hi : i∈D
    · obtain ⟨r,R,hr,hR⟩ := annular_direction (q i) (hq i hi)
      have hm : profile n s q V (Function.update w i R)≤profile n s q V w := by
        apply hpeak
        intro j hj
        have hji : j≠i := by intro he;subst j;exact hj hi
        simp only [Function.update_of_ne hji]
      have hp := aligned_of_single_update n hs q V w i r R hr hR hm
      nlinarith only [mul_le_mul_of_nonneg_left hp (potential_bounds (u i*(w i)⁻¹)).1]
    · simp only [hu i hi,mul_inv_cancel,SU2WilsonAssembly.Periodic.potential_one,mul_zero,zero_mul]
      exact le_rfl
  have hc (t : ℝ) (i : RootIndex n) (hi : i∉D) : rootCurve u w t i=w i := by
    simp only [rootCurve,hu i hi,relativeScore,mul_inv_cancel,quaternion_one,Quaternion.im_one,
      map_zero,smul_zero,expChart_zero,one_mul]
  have hz := profileCost_stationary_curve n s q V w u (fun t=>hpeak _ (hc t))
  have h := profileCost_growth_of_alignment n hs q V w u ha hz
  rw [profileCost_log,profileCost_log] at h
  have hm : (∑i,potential (u i*(w i)⁻¹))=∑i∈D,potential (u i*(w i)⁻¹) := by
    symm
    apply sum_subset (subset_univ D)
    intro i _ hi
    simp only [hu i hi,mul_inv_cancel,SU2WilsonAssembly.Periodic.potential_one]
  rw [hm] at h
  linarith only [h]

/-- Every finite core and every exterior; only its varied incoming means need be annular. -/
theorem exists_twoKernel_fiber_growth {s : ℝ} (hs : 0<s) (n : ℕ)
    (X : Field (doubleIndex (doubleIndex n))) (V : Field n) (D : Finset (RootIndex n))
    (ξ : RootConfig n) (hX : ∀i∈D,(3/4:ℝ)≤‖mean X (rootLink n i)‖) :
    ∃w : RootConfig n,(∀i∉D,w i=ξ i) ∧ ∀u : RootConfig n,(∀i∉D,u i=ξ i)→
      (s/12)*(∑i∈D,potential (u i*(w i)⁻¹))≤
        -Real.log (twoKernel n s X V u)+Real.log (twoKernel n s X V w) := by
  obtain ⟨z,hz,_⟩ := WilsonSourceCoreEntropy.exists_peak D
    (profile n s (incomingMean n X V) V) (profile_pos n s _ V) ξ
  let w := Function.updateFinset ξ D z
  have hw (i : RootIndex n) (hi : i∉D) : w i=ξ i := by
    simp only [w,Function.updateFinset,dite_eq_right hi]
  have hp (u : RootConfig n) (hu : ∀i∉D,u i=w i) :
      profile n s (incomingMean n X V) V u≤profile n s (incomingMean n X V) V w := by
    have he : Function.updateFinset ξ D (fun i : D=>u i)=u := by
      funext i
      by_cases hi : i∈D
      · simp only [Function.updateFinset,dite_eq_left hi]
      · simp only [Function.updateFinset,dite_eq_right hi]
        exact (hu i hi).trans (hw i hi) |>.symm
    have h := hz (fun i : D=>u i)
    change profile n s (incomingMean n X V) V (Function.updateFinset ξ D (fun i : D=>u i))≤
      profile n s (incomingMean n X V) V w at h
    rw [he] at h
    exact h
  refine ⟨w,hw,fun u hu=>?_⟩
  have hu' : ∀i∉D,u i=w i := fun i hi=>(hu i hi).trans (hw i hi).symm
  have h := profile_fiber_growth hs n (incomingMean n X V) V D w hp
    (fun i hi=>by simpa only [norm_incomingMean] using hX i hi) u hu'
  have he := twoKernel_log_difference n s X V u w
  linarith only [h,he]

/-- Exact mixture identity; integrating the old field can still create a negative score variance. -/
theorem currentWeight_eq_twoKernel_integral (n : ℕ) (s : ℝ)
    (A : C(Field (doubleIndex (doubleIndex n)),ℝ)) (V : Field n) (u : RootConfig n) :
    currentWeight n s A V u=∫X : Field (doubleIndex (doubleIndex n)),A X*twoKernel n s X V u := by
  change (∫X : Field (doubleIndex (doubleIndex n)),A X*
    SU2WilsonAveragedBlock.density (doubleIndex n) s (rootedSection n V u,X))*
    SU2WilsonAveragedBlock.density n s (V,rootedSection n V u)=_
  rw [←integral_mul_const]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun X=>by change (A X*_)*_=A X*(_*_);ring)

/-- The frozen calibration has coefficient betaStart/3 at every actual finite prefix. -/
theorem wilson_twoKernel_fiber_growth {βStart : ℝ} (hβ : 0<βStart) (n : ℕ)
    (X : Field (doubleIndex (doubleIndex n))) (V : Field n) (D : Finset (RootIndex n))
    (ξ : RootConfig n) (hX : ∀i∈D,(3/4:ℝ)≤‖mean X (rootLink n i)‖) :
    ∃w : RootConfig n,(∀i∉D,w i=ξ i) ∧ ∀u : RootConfig n,(∀i∉D,u i=ξ i)→
      (βStart/3)*(∑i∈D,potential (u i*(w i)⁻¹))≤
        -Real.log (twoKernel n (4*βStart) X V u)+Real.log (twoKernel n (4*βStart) X V w) := by
  have hr : 4*βStart/12=βStart/3 := by ring
  simpa only [hr] using exists_twoKernel_fiber_growth
    (show 0<4*βStart by positivity) n X V D ξ hX

/-- The actual arbitrary-depth Wilson prefix is the exterior weight in this mixture. -/
theorem wilson_currentWeight_eq_twoKernel_integral (βStart : ℝ) (n h : ℕ)
    (V : Field n) (u : RootConfig n) :
    currentWeight n (4*βStart) (wilsonPrefix n h βStart) V u=
      ∫X : Field (doubleIndex (doubleIndex n)),
        wilsonPrefix n h βStart X*twoKernel n (4*βStart) X V u :=
  currentWeight_eq_twoKernel_integral n (4*βStart) (wilsonPrefix n h βStart) V u

end Mettapedia.QuantumTheory.YangMills.WilsonKernelConditionalCoercivity
