/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.CompactGibbsForcing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Local moments around constrained Gibbs minima

On a product of Euclidean balls, a constrained minimum supplies the
nonnegative weighted inward derivative needed for radial coercivity.
The minimum may lie on the boundary. Weighted Hessian coercivity kappa
therefore gives E sum s_i^2 |A_i-b_i|^2 <= d/kappa sum s_i^2,
without a reference-force cost or an interior-stationarity assumption.

A separate one-dimensional calibration shows why these moment bounds do
not give uniform entropy after the exact constrained minimum shift.
For H(x)=(x+p)^2+(x-(1-tau)p)^2 on [0,2p], F(x)=(x+p)^2,
0<tau<=1 and p>=1, all tilted potentials H-tF, 0<=t<=tau,
have second derivative at least two and minimum at zero. Also 0<=F<=H
and (F')^2=4F. Nevertheless the centered partition ratio is at least
2 tau p exp(-2), hence its logarithm has no bound independent of p.
The source removes the outward normal force at the boundary. This is a
compact Gibbs counterexample, not a counterexample for a full Haar law.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Finset Set Filter MeasureTheory
open scoped Classical Topology ContDiff
namespace Mettapedia.ProbabilityTheory.CompactGibbsMinima
open CompactGibbsLocalization CompactGibbsForcing LocalConvexity
variable {ι δ : Type*} [Fintype ι] [Fintype δ]
lemma minimum_weighted_direction_nonneg {r : ℝ} (hr : 0≤r)
    (H : (ι→EuclideanSpace ℝ δ)→ℝ) (b A : ι→EuclideanSpace ℝ δ)
    (hb : ‖b‖≤r) (hA : ‖A‖≤r)
    (hmin : IsMinOn H (Metric.closedBall 0 r) b) (hH : DifferentiableAt ℝ H b)
    (w : ι→ℝ) (hw : ∀i,0≤w i) (hw1 : ∀i,w i≤1) :
    0≤fderiv ℝ H b (scale w (A-b)) := by
  let c:=b+scale w (A-b)
  have hc : ‖c‖≤r := by
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro i
    exact LogConcave.norm_affine_segment_le ((norm_le_pi_norm b i).trans hb)
      ((norm_le_pi_norm A i).trans hA) ⟨hw i,hw1 i⟩
  have hh:=hmin.localize.hasFDerivWithinAt_nonneg hH.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset
      ((convex_closedBall (0 : ι→EuclideanSpace ℝ δ) r).segment_subset
        (by simpa only [Metric.mem_closedBall,dist_zero_right] using hb)
        (by simpa only [Metric.mem_closedBall,dist_zero_right] using hc)))
  simpa only [c,add_sub_cancel_left] using hh

lemma radial_coercivity_at_min {r R κ : ℝ} (hr : 0≤r) (hrR : r<R)
    (H : (ι→EuclideanSpace ℝ δ)→ℝ)
    (hH : ∀A,‖A‖<R→ContDiffAt ℝ 2 H A)
    (b : ι→EuclideanSpace ℝ δ) (hb : ‖b‖≤r)
    (hmin : IsMinOn H (Metric.closedBall 0 r) b)
    (s : ι→ℝ) (hs : ∀i,0≤s i) (hs1 : ∀i,s i≤1)
    (hgap : ∀B,‖B‖≤r→∀v,κ*mass (scale s v)≤
      fderiv ℝ (fderiv ℝ H) B v (scale (fun i=>(s i)^2) v))
    (A : ι→EuclideanSpace ℝ δ) (hA : ‖A‖≤r) :
    κ*mass (scale s (A-b))≤fderiv ℝ H A (scale (fun i=>(s i)^2) (A-b)) := by
  have hseg (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖b+t • (A-b)‖≤r :=
    LogConcave.norm_affine_segment_le hb hA ht
  have h:=weighted_gradient_lower_from H s b (A-b)
    (fun t ht=>hH _ ((hseg t ht).trans_lt hrR))
    (fun t ht=>hgap _ (hseg t ht) (A-b))
  have hf:=minimum_weighted_direction_nonneg hr H b A hb hA hmin
    ((hH b (hb.trans_lt hrR)).differentiableAt (by norm_num))
    (fun i=>(s i)^2) (fun i=>sq_nonneg _) (fun i=>by nlinarith only [hs i,hs1 i])
  rw [add_sub_cancel] at h
  linarith only [h,hf]

theorem block_weighted_moment_at_min {r R κ : ℝ} (hr : 0<r) (hrR : r<R) (hκ : 0<κ)
    (H : (ι→EuclideanSpace ℝ δ)→ℝ)
    (hH : ∀A,‖A‖<R→ContDiffAt ℝ 2 H A)
    (b : ι→EuclideanSpace ℝ δ) (hb : ‖b‖≤r)
    (hmin : IsMinOn H (Metric.closedBall 0 r) b)
    (s : ι→ℝ) (hs : ∀i,0≤s i) (hs1 : ∀i,s i≤1)
    (hgap : ∀B,‖B‖≤r→∀v,κ*mass (scale s v)≤
      fderiv ℝ (fderiv ℝ H) B v (scale (fun i=>(s i)^2) v)) :
    (∫A,mass (scale s (A-b)) ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun A=>-H A)))≤
      ((Fintype.card δ:ℝ)/κ)*(∑i,(s i)^2) := by
  let K:=Metric.closedBall (0 : ι→EuclideanSpace ℝ δ) r
  have hK : IsCompact K:=isCompact_closedBall _ _
  have hcont : ContinuousOn H K:=by
    intro A hA
    exact (hH A ((by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hA : ‖A‖≤r).trans_lt hrR)).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fderiv ℝ H) K:=by
    intro A hA
    exact ((hH A ((by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hA : ‖A‖≤r).trans_lt hrR)).fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).continuousAt.continuousWithinAt
  have hm : Continuous (fun A : ι→EuclideanSpace ℝ δ=>mass (scale s (A-b))):=by
    unfold mass scale
    fun_prop
  have hmass : IntegrableOn (fun A=>mass (scale s (A-b))*Real.exp (-H A)) K:=
    (hm.continuousOn.mul hcont.neg.rexp).integrableOn_compact hK
  have hrad : IntegrableOn (fun A=>fderiv ℝ H A (scale (fun i=>(s i)^2) (A-b))*Real.exp (-H A)) K:=by
    have hscont : Continuous (fun A : ι→EuclideanSpace ℝ δ=>scale (fun i=>(s i)^2) (A-b)):=by
      unfold scale
      fun_prop
    exact ((hd.clm_apply hscont.continuousOn).mul hcont.neg.rexp).integrableOn_compact hK
  have hi : κ*(∫A in K,mass (scale s (A-b))*Real.exp (-H A))≤
      ∫A in K,fderiv ℝ H A (scale (fun i=>(s i)^2) (A-b))*Real.exp (-H A):=by
    rw [←integral_const_mul]
    apply integral_mono_ae (hmass.const_mul _) hrad
    filter_upwards [ae_restrict_mem hK.measurableSet] with A hA
    have h:=mul_le_mul_of_nonneg_right
      (radial_coercivity_at_min hr.le hrR H hH b hb hmin s hs hs1 hgap A
        (by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hA))
      (Real.exp_pos (-H A)).le
    simpa only [mul_assoc] using h
  have hscore:=block_radial_score_at hr hrR H (fun A hA=>(hH A hA).of_le (by norm_num)) b hb
    (fun i=>(s i)^2) (fun i=>sq_nonneg _) (fun i=>by nlinarith only [hs i,hs1 i])
  have hprob : IsProbabilityMeasure ((volume.restrict K).tilted (fun A=>-H A)):=by
    dsimp only [K]
    rw [LogConcave.volume_restrict_closedBall_eq_ball _ hr.ne']
    exact LogConcave.ball_tilted_probability _ hr hcont
  have hZ : 0<∫A in K,Real.exp (-H A):=LogConcave.integral_exp_pos_of_tilted_probability _ _
  rw [LogConcave.integral_tilted_neg]
  apply (div_le_iff₀ hZ).mpr
  apply (mul_le_mul_iff_right₀ hκ).mp
  have hh:=hi.trans hscore
  convert! hh using 1
  field_simp
  rfl

theorem block_coordinate_moment_at_min {r R κ : ℝ} (hr : 0<r) (hrR : r<R) (hκ : 0<κ)
    (H : (ι→EuclideanSpace ℝ δ)→ℝ)
    (hH : ∀A,‖A‖<R→ContDiffAt ℝ 2 H A)
    (b : ι→EuclideanSpace ℝ δ) (hb : ‖b‖≤r)
    (hmin : IsMinOn H (Metric.closedBall 0 r) b)
    (s : ι→ℝ) (hs : ∀i,0≤s i) (hs1 : ∀i,s i≤1) (o : ι) (hself : s o=1)
    (hgap : ∀B,‖B‖≤r→∀v,κ*mass (scale s v)≤
      fderiv ℝ (fderiv ℝ H) B v (scale (fun i=>(s i)^2) v)) :
    (∫A,‖A o-b o‖^2 ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun A=>-H A)))≤
      ((Fintype.card δ:ℝ)/κ)*(∑i,(s i)^2) := by
  apply le_trans _ (block_weighted_moment_at_min hr hrR hκ H hH b hb hmin s hs hs1 hgap)
  have hK:=isCompact_closedBall (0 : ι→EuclideanSpace ℝ δ) r
  apply integral_mono
    ((LogConcave.memLp_tilted_compact volume (fun A=>-H A) _ (by fun_prop) hK 1).integrable le_rfl)
    ((LogConcave.memLp_tilted_compact volume (fun A=>-H A) _ (by unfold mass scale;fun_prop) hK 1).integrable le_rfl)
  intro A
  have hh:=Finset.single_le_sum (fun i (_ : i∈(univ : Finset ι))=>sq_nonneg ‖scale s (A-b) i‖) (mem_univ o)
  simpa only [mass,scale,hself,one_smul,Pi.sub_apply] using hh


/-! ## Hard-boundary source calibration -/

namespace BoundarySource

def energy (p τ x : ℝ) : ℝ := (x+p)^2+(x-(1-τ)*p)^2
def source (p x : ℝ) : ℝ := (x+p)^2
def tilted (p τ t x : ℝ) : ℝ := energy p τ x-t*source p x

def partition (p τ t : ℝ) : ℝ := ∫ x in (0:ℝ)..(2*p),Real.exp (-tilted p τ t x)
def centeredBase (p τ : ℝ) : ℝ := ∫ x in (0:ℝ)..(2*p),Real.exp (-(2*x^2+2*τ*p*x))
def centeredSourced (p τ : ℝ) : ℝ := ∫ x in (0:ℝ)..(2*p),Real.exp (-((2-τ)*x^2))

lemma centered_identity (p τ t x : ℝ) :
    tilted p τ t x-tilted p τ t 0=(2-t)*x^2+2*(τ-t)*p*x := by
  unfold tilted energy source
  ring

lemma source_nonneg (p x : ℝ) : 0≤source p x:=sq_nonneg _

lemma minimum_zero {p τ t : ℝ} (hp : 0≤p) (htτ : t≤τ) (hτ : τ≤1) :
    IsMinOn (tilted p τ t) (Icc 0 (2*p)) 0 := by
  intro x hx
  change tilted p τ t 0≤tilted p τ t x
  have h:=centered_identity p τ t x
  have h1 : 0≤(2-t)*x^2:=mul_nonneg (by linarith) (sq_nonneg x)
  have h2 : 0≤2*(τ-t)*p*x:=mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr htτ)) hp) hx.1
  linarith only [h,h1,h2]

lemma first_derivative (p τ t x : ℝ) :
    HasDerivAt (tilted p τ t) (2*(2-t)*x+2*(τ-t)*p) x := by
  have h1:=(((hasDerivAt_id x).add_const p).pow 2)
  have h2:=(((hasDerivAt_id x).sub_const ((1-τ)*p)).pow 2)
  convert! (h1.add h2).sub (h1.const_mul t) using 1 <;> dsimp only [tilted,energy,source,id_eq] <;> ring

lemma second_derivative (p τ t x : ℝ) :
    HasDerivAt (deriv (tilted p τ t)) (4-2*t) x := by
  have he : deriv (tilted p τ t)=fun y=>2*(2-t)*y+2*(τ-t)*p:=funext (fun y=>(first_derivative p τ t y).deriv)
  rw [he]
  convert! ((hasDerivAt_id x).const_mul (2*(2-t))).add_const (2*(τ-t)*p) using 1 <;> ring

lemma minimum_shift (p τ : ℝ) : tilted p τ 0 0-tilted p τ τ 0=τ*p^2 := by
  unfold tilted source
  ring

lemma partition_zero (p τ : ℝ) : partition p τ 0=Real.exp (-tilted p τ 0 0)*centeredBase p τ := by
  unfold partition centeredBase
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [←Real.exp_add]
  congr 1
  have h:=centered_identity p τ 0 x
  simp only [sub_zero] at h
  linarith only [h]

lemma partition_final (p τ : ℝ) : partition p τ τ=Real.exp (-tilted p τ τ 0)*centeredSourced p τ := by
  unfold partition centeredSourced
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [←Real.exp_add]
  congr 1
  have h:=centered_identity p τ τ x
  simp only [sub_self,mul_zero,zero_mul,add_zero] at h
  linarith only [h]

lemma centeredBase_pos {p τ : ℝ} (hp : 0<p) : 0<centeredBase p τ := by
  apply intervalIntegral.integral_pos (by linarith : (0:ℝ)<2*p)
    (by fun_prop) (fun x hx=>(Real.exp_pos _).le)
  exact ⟨0,⟨le_rfl,by positivity⟩,Real.exp_pos _⟩

lemma centeredBase_upper {p τ : ℝ} (hp : 0<p) (hτ : 0<τ) : centeredBase p τ≤1/(2*τ*p) := by
  let c:=2*τ*p
  have hc : 0<c:=by dsimp only [c];positivity
  have hcompare : centeredBase p τ≤∫x in (0:ℝ)..(2*p),Real.exp (-c*x) := by
    apply intervalIntegral.integral_mono_on (by positivity)
      ((show Continuous (fun x : ℝ=>Real.exp (-(2*x^2+2*τ*p*x))) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ=>Real.exp (-c*x)) by fun_prop).intervalIntegrable _ _)
    intro x hx
    apply Real.exp_le_exp.mpr
    dsimp only [c]
    nlinarith [sq_nonneg x]
  have hd (x : ℝ) : HasDerivAt (fun y=>Real.exp (-c*y)/(-c)) (Real.exp (-c*x)) x:=by
    convert! (((hasDerivAt_id x).const_mul (-c)).exp).div_const (-c) using 1 <;> simp only [id_eq] <;> field_simp
  have hi : (∫x in (0:ℝ)..(2*p),Real.exp (-c*x))=(1-Real.exp (-c*(2*p)))/c := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx=>hd x)
      ((show Continuous (fun x : ℝ=>Real.exp (-c*x)) by fun_prop).intervalIntegrable _ _)]
    simp only [mul_zero,Real.exp_zero]
    ring
  apply hcompare.trans
  rw [hi]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-c*(2*p))]) hc.le

lemma centeredSourced_lower {p τ : ℝ} (hp : 1≤p) (hτ : 0≤τ) :
    Real.exp (-2)≤centeredSourced p τ := by
  have h1 : Real.exp (-2)≤∫x in (0:ℝ)..1,Real.exp (-((2-τ)*x^2)) := by
    have h:=intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1) (by norm_num)
      (f:=fun _=>Real.exp (-2)) (g:=fun x=>Real.exp (-((2-τ)*x^2)))
      (continuous_const.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ=>Real.exp (-((2-τ)*x^2))) by fun_prop).intervalIntegrable _ _)
      (fun x hx=>Real.exp_le_exp.mpr (by nlinarith [hx.1,hx.2,mul_nonneg hx.1 (sub_nonneg.mpr hx.2),mul_nonneg hτ (sq_nonneg x)]))
    simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using h
  apply h1.trans
  exact intervalIntegral.integral_mono_interval (by rfl) (by norm_num) (by linarith)
    (Filter.Eventually.of_forall (fun x=>(Real.exp_pos _).le))
    ((show Continuous (fun x : ℝ=>Real.exp (-((2-τ)*x^2))) by fun_prop).intervalIntegrable _ _)

/-- Subtracting the exact minimum shift still leaves unbounded entropy. -/
theorem centered_ratio_lower {p τ : ℝ} (hp : 1≤p) (hτ : 0<τ) (hτ1 : τ≤1) :
    (2*τ*p)*Real.exp (-2)≤centeredSourced p τ/centeredBase p τ := by
  have hp0 : 0<p:=by linarith
  have hb:=centeredBase_pos (τ:=τ) hp0
  apply (le_div_iff₀ hb).mpr
  have h:=mul_le_mul_of_nonneg_left (centeredBase_upper hp0 hτ)
    (show 0≤(2*τ*p)*Real.exp (-2) by positivity)
  have he : (2*τ*p)*Real.exp (-2)*(1/(2*τ*p))=Real.exp (-2):=by field_simp
  rw [he] at h
  exact h.trans (centeredSourced_lower hp hτ.le)

theorem no_uniform_centered_ratio {τ : ℝ} (hτ : 0<τ) (hτ1 : τ≤1) :
    ¬∃C : ℝ,∀p : ℝ,1≤p→centeredSourced p τ/centeredBase p τ≤C := by
  rintro ⟨C,hC⟩
  let a:=2*τ*Real.exp (-2)
  have ha : 0<a:=by dsimp only [a];positivity
  obtain ⟨p,hp⟩:=exists_gt (max 1 (C/a))
  have hp1 : 1≤p:=((le_max_left _ _).trans hp.le)
  have hlt : C<p*a:=(div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt hp)
  have hle:=(centered_ratio_lower hp1 hτ hτ1).trans (hC p hp1)
  dsimp only [a] at hlt
  nlinarith only [hlt,hle]


lemma source_derivative_square (p x : ℝ) : (deriv (source p) x)^2=4*source p x := by
  have h : HasDerivAt (source p) (2*(x+p)) x:=by
    convert! ((hasDerivAt_id x).add_const p).pow 2 using 1 <;> simp [source]
  rw [h.deriv]
  unfold source
  ring

lemma source_le_energy (p τ x : ℝ) : source p x≤energy p τ x := by
  unfold source energy
  nlinarith only [sq_nonneg (x-(1-τ)*p)]

lemma uniform_curvature {p τ t x : ℝ} (ht : t≤1) :
    2≤deriv (deriv (tilted p τ t)) x := by
  rw [(second_derivative p τ t x).deriv]
  linarith only [ht]

lemma normal_derivatives (p τ : ℝ) :
    deriv (tilted p τ 0) 0=2*τ*p ∧ deriv (tilted p τ τ) 0=0 := by
  rw [(first_derivative p τ 0 0).deriv,(first_derivative p τ τ 0).deriv]
  simp

lemma entropy_identity {p τ : ℝ} (hp : 1≤p) (hτ : 0≤τ) (hτ1 : τ≤1) :
    Real.log (partition p τ τ/partition p τ 0)-
      (tilted p τ 0 0-tilted p τ τ 0)=Real.log (centeredSourced p τ/centeredBase p τ) := by
  have hb:=centeredBase_pos (τ:=τ) (show 0<p by linarith)
  have hf:=(Real.exp_pos (-2)).trans_le (centeredSourced_lower hp hτ)
  rw [partition_final,partition_zero,
    Real.log_div (mul_pos (Real.exp_pos _) hf).ne' (mul_pos (Real.exp_pos _) hb).ne',
    Real.log_mul (Real.exp_pos _).ne' hf.ne',Real.log_mul (Real.exp_pos _).ne' hb.ne',
    Real.log_div hf.ne' hb.ne',Real.log_exp,Real.log_exp]
  ring

/-- No p-independent entropy constant follows from convexity and source
kinetic domination on this fixed hard interval, even after the exact
constrained minimum shift has been subtracted. -/
theorem no_uniform_centered_entropy {τ : ℝ} (hτ : 0<τ) (hτ1 : τ≤1) :
    ¬∃C : ℝ,∀p : ℝ,1≤p→
      Real.log (partition p τ τ/partition p τ 0)-
        (tilted p τ 0 0-tilted p τ τ 0)≤C := by
  rintro ⟨C,hC⟩
  apply no_uniform_centered_ratio hτ hτ1
  refine ⟨Real.exp C,?_⟩
  intro p hp
  have h:=hC p hp
  rw [entropy_identity hp hτ.le hτ1] at h
  exact (Real.log_le_iff_le_exp
    (div_pos ((Real.exp_pos (-2)).trans_le (centeredSourced_lower hp hτ.le))
      (centeredBase_pos (show 0<p by linarith)))).mp h

/-- The actual normalized Gibbs law on the compact interval. -/
def law (p τ : ℝ) : Measure ℝ :=
  (volume.restrict (Icc 0 (2*p))).tilted (fun x=>-energy p τ x)

lemma partition_set {p : ℝ} (hp : 0≤p) (τ t : ℝ) :
    partition p τ t=∫x in Icc 0 (2*p),Real.exp (-tilted p τ t x) := by
  rw [partition,intervalIntegral.integral_of_le (by positivity),integral_Icc_eq_integral_Ioc]

lemma law_probability {p τ : ℝ} (hp : 0<p) : IsProbabilityMeasure (law p τ) := by
  have hZ : 0<∫x in Icc 0 (2*p),Real.exp (-energy p τ x) := by
    have h:=mul_pos (Real.exp_pos (-tilted p τ 0 0)) (centeredBase_pos (τ:=τ) hp)
    rw [←partition_zero,partition_set hp.le] at h
    simpa only [tilted,zero_mul,sub_zero] using h
  let : NeZero (volume.restrict (Icc (0:ℝ) (2*p))) := ⟨by
    intro h
    rw [h] at hZ
    simp only [integral_zero_measure,lt_self_iff_false] at hZ⟩
  exact isProbabilityMeasure_tilted
    ((show Continuous (fun x=>Real.exp (-energy p τ x)) by unfold energy;fun_prop).continuousOn.integrableOn_compact isCompact_Icc)

lemma source_moment_eq_ratio {p τ : ℝ} (hp : 0≤p) :
    (∫x,Real.exp (τ*source p x) ∂law p τ)=partition p τ τ/partition p τ 0 := by
  rw [law,LogConcave.integral_tilted_neg,partition_set hp,partition_set hp]
  congr 1
  · apply integral_congr_ae
    filter_upwards [] with x
    rw [←Real.exp_add]
    congr 1
    unfold tilted
    ring
  · apply integral_congr_ae
    filter_upwards [] with x
    simp only [tilted,zero_mul,sub_zero]

theorem no_uniform_source_entropy {τ : ℝ} (hτ : 0<τ) (hτ1 : τ≤1) :
    ¬∃C : ℝ,∀p : ℝ,1≤p→
      Real.log (∫x,Real.exp (τ*source p x) ∂law p τ)-τ*p^2≤C := by
  rintro ⟨C,hC⟩
  apply no_uniform_centered_entropy hτ hτ1
  refine ⟨C,?_⟩
  intro p hp
  have h:=hC p hp
  rwa [source_moment_eq_ratio (by linarith : 0≤p),←minimum_shift] at h

end BoundarySource

end Mettapedia.ProbabilityTheory.CompactGibbsMinima
