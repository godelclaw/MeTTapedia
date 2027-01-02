/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKernelCurvedComparison

/-!
# Joint fine and retained response of the normalized Wilson kernel

The retained variable of an incoming kernel fluctuates in a joint integration.
Append its actual inverse to each ordered path before taking the relative
word score. The resulting score retains every fine-link occurrence and the
retained inverse response. Only the background paths must be aligned; both
fluctuating fields range over the full group, including zero path means.

The comparison retains the complete Haar normalizer and relative reference
cost. It is a pointwise comparison, not a generated-law partition bound or
a curvature reserve after integration.

The cell coefficient is `2^75*(s+1)*theta` against squared augmented word
budgets. Fine-path overlap and sixteen retained occurrences give lattice
coefficient `2^88*(s+1)*theta` against fine plus retained squared chord mass.
At the unchanged width `s=4*betaStart`, `beta>=1`, `betaStart<=2*beta` and
`beta>=256*p^2`, the thermal coefficient is `2^92*p/sqrt(beta)` against
beta-normalized mass. These constants precede volume and both fields.
Background-path alignment is an explicit premise, not inferred from
regular plaquettes or from the numerical location of Gaussian centers.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open Finset Set
open scoped Classical Quaternion Topology InnerProductSpace ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonKernelJointComparison
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonBlockIntegration SU2WilsonAveragedClassical SU2WilsonAveragedPaths
open SU2WilsonAveragedCurvature SU2WilsonAveragedHessian SU2WilsonAveragedNormalizerHessian
open SU2WilsonAveragedKernel WilsonActionTaylor WilsonKernelCurvedComparison
open WilsonFlatKineticComparison SU2WilsonAveragedLinearization

def jointPathPairs {n : ℕ} (U W : Link 4 (doubleIndex n)→SU2)
    (v w : SU2) (l : Link 4 n) (i : SU2WilsonAveragedCurvature.PathIndex) : List (SU2×SU2) :=
  averagedPathPairs U W l i++[(v⁻¹,w⁻¹)]

lemma jointPathPairs_values {n : ℕ} (U W : Link 4 (doubleIndex n)→SU2)
    (v w : SU2) (l : Link 4 n) (i : SU2WilsonAveragedCurvature.PathIndex) :
    ((jointPathPairs U W v w l i).map Prod.fst).prod=path U l i*v⁻¹ ∧
    ((jointPathPairs U W v w l i).map Prod.snd).prod=path W l i*w⁻¹ := by
  simp only [jointPathPairs,List.map_append,List.prod_append,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,(averagedPathPairs_values U W l i).1,
    (averagedPathPairs_values U W l i).2]
  trivial

lemma jointPathPairs_budget {n : ℕ} (U W : Link 4 (doubleIndex n)→SU2)
    (v w : SU2) (l : Link 4 n) (i : SU2WilsonAveragedCurvature.PathIndex) :
    ((jointPathPairs U W v w l i).map (fun p=>‖quaternion p.1-quaternion p.2‖)).sum=
      pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i+
        ‖quaternion v-quaternion w‖ := by
  simp only [jointPathPairs,List.map_append,List.sum_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,averagedPathPairs_budget]
  rw [quaternion_inv_star,quaternion_inv_star,←star_sub,norm_star]

def jointFirstResponse {n : ℕ} (s : ℝ) (U W : Link 4 (doubleIndex n)→SU2)
    (v w : SU2) (l : Link 4 n) : ℝ :=
  fderiv ℝ (fun q : ℍ=>relativeKernelCost s q 1) (mean W l*quaternion w⁻¹)
    (average (fun i=>wordRelativeScore (jointPathPairs U W v w l i)*quaternion (path W l i*w⁻¹)))

private lemma hasDerivAt_relative_left {n : ℕ} (U W : Link 4 n→SU2) (e : Link 4 n) :
    HasDerivAt (fun t=>quaternion (leftVariation W (fun f=>relativeScore (U f) (W f)) t e))
      (relativeScore (U e) (W e)*quaternion (W e)) 0 := by
  have hi : imaginary (vectorL (relativeScore (U e) (W e)))=relativeScore (U e) (W e) := by
    rw [imaginary_vectorL,←Quaternion.sub_re_self,relativeScore_re]
    simp only [Quaternion.coe_zero,sub_zero]
  convert! (hasDerivAt_expChart (vectorL (relativeScore (U e) (W e)))).mul_const
    (quaternion (W e)) using 1
  · funext t
    simp only [leftVariation,quaternion_mul]

private lemma hasDerivAt_relative_inverse {n : ℕ} (U W : Link 4 n→SU2) (e : Link 4 n) :
    HasDerivAt (fun t=>quaternion (leftVariation W (fun f=>relativeScore (U f) (W f)) t e)⁻¹)
      (relativeScore (U e)⁻¹ (W e)⁻¹*quaternion (W e)⁻¹) 0 := by
  have hw : quaternion (W e)*quaternion (W e)⁻¹=1:=by rw [←quaternion_mul];simp
  have hh:=(hasDerivAt_relative_left U W e).star
  have he : relativeScore (U e)⁻¹ (W e)⁻¹*quaternion (W e)⁻¹=
      star (relativeScore (U e) (W e)*quaternion (W e)) := by
    rw [relativeScore_inv,star_mul]
    simp only [relativeScore,Quaternion.star_im,quaternion_inv_star,neg_mul,mul_neg,mul_assoc]
    rw [←quaternion_inv_star]
    rw [hw,mul_one]
  rw [he]
  convert! hh using 1
  funext t
  rw [quaternion_inv_star]

private def jointWord {n : ℕ} (l : Link 4 n) (i : SU2WilsonAveragedCurvature.PathIndex) :
    List ((Link 4 (doubleIndex n)×Bool)⊕Unit) :=
  (averagedPathWord l i).map Sum.inl++[Sum.inr ()]

private def jointValue {n : ℕ} (U : Link 4 (doubleIndex n)→SU2) (v : SU2) :
    (Link 4 (doubleIndex n)×Bool)⊕Unit→SU2 :=
  Sum.elim (signedValue U) (fun _=>v⁻¹)

private lemma jointWord_value {n : ℕ} (U : Link 4 (doubleIndex n)→SU2) (v : SU2)
    (l : Link 4 n) (i : SU2WilsonAveragedCurvature.PathIndex) :
    ((jointWord l i).map (jointValue U v)).prod=path U l i*v⁻¹ := by
  simp only [jointWord,List.map_append,List.prod_append,List.map_map,Function.comp_def,
    jointValue,Sum.elim_inl,Sum.elim_inr,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,averagedPathWord_value]

private lemma jointWord_pairs {n : ℕ} (U W : Link 4 (doubleIndex n)→SU2) (v w : SU2)
    (l : Link 4 n) (i : SU2WilsonAveragedCurvature.PathIndex) :
    (jointWord l i).map (fun e=>(jointValue U v e,jointValue W w e))=
      jointPathPairs U W v w l i := by
  simp only [jointWord,List.map_append,List.map_map,Function.comp_def,jointValue,
    Sum.elim_inl,Sum.elim_inr,List.map_cons,List.map_nil,jointPathPairs,averagedPathPairs]

/-- Simultaneous variation of the original fine and retained links realizes
the complete response, including the reversed retained factor. -/
lemma hasDerivAt_jointFirstResponse {n : ℕ} (s : ℝ)
    (U W : Link 4 (doubleIndex n)→SU2) (V Z : Link 4 n→SU2) (l : Link 4 n) :
    HasDerivAt (fun t=>relativeKernelCost s
      (mean (leftVariation W (fun e=>relativeScore (U e) (W e)) t) l)
      (leftVariation Z (fun e=>relativeScore (V e) (Z e)) t l))
      (jointFirstResponse s U W (V l) (Z l) l) 0 := by
  let f:=leftVariation W (fun e=>relativeScore (U e) (W e))
  let g:=leftVariation Z (fun e=>relativeScore (V e) (Z e))
  have hf : f 0=W:=leftVariation_zero _ _
  have hg : g 0=Z:=leftVariation_zero _ _
  have hp (i : SU2WilsonAveragedCurvature.PathIndex) :
      HasDerivAt (fun t=>quaternion (path (f t) l i*(g t l)⁻¹))
        (wordRelativeScore (jointPathPairs U W (V l) (Z l) l i)*
          quaternion (path W l i*(Z l)⁻¹)) 0 := by
    have hd (e : (Link 4 (doubleIndex n)×Bool)⊕Unit) :
        HasDerivAt (fun t=>quaternion (jointValue (f t) (g t l) e))
          (relativeScore (jointValue U (V l) e) (jointValue W (Z l) e)*
            quaternion (jointValue W (Z l) e)) 0 := by
      rcases e with ⟨e,b⟩|u
      · cases b
        · exact hasDerivAt_relative_left U W e
        · exact hasDerivAt_relative_inverse U W e
      · exact hasDerivAt_relative_inverse V Z l
    have h:=hasDerivAt_word_first (jointValue U (V l)) (jointValue W (Z l))
      (fun t=>jointValue (f t) (g t l)) (by rw [hf,hg]) hd (jointWord l i)
    simpa only [jointWord_value,jointWord_pairs] using h
  have hm:=(HasDerivAt.sum (u:=univ) (fun i _=>hp i)).const_smul (1/16:ℝ)
  have he : (fun t=>(1/16:ℝ) • ∑i,quaternion (path (f t) l i*(g t l)⁻¹))=
      fun t=>mean (f t) l*quaternion (g t l)⁻¹ := by
    funext t
    simp only [quaternion_mul,mean,←Finset.sum_mul,smul_mul_assoc]
  change HasDerivAt (fun t=>(1/16:ℝ) • ∑i,quaternion (path (f t) l i*(g t l)⁻¹)) _ 0 at hm
  rw [he] at hm
  have hh:=((WilsonConditionalThird.analytic_relativeKernelCost s 1).differentiable (by simp)
    (mean (f 0) l*quaternion (g 0 l)⁻¹)).hasFDerivAt.comp_hasDerivAt (f := fun t => mean (f t) l*quaternion (g t l)⁻¹) 0 hm
  have heq : (fun t=>relativeKernelCost s (mean (f t) l) (g t l))=
      fun t=>relativeKernelCost s (mean (f t) l*quaternion (g t l)⁻¹) 1 :=
    funext (fun t=>relativeKernelCost_retained_frame s _ (g t l))
  change HasDerivAt (fun t=>relativeKernelCost s (mean (f t) l) (g t l)) _ 0
  rw [heq]
  simpa only [hf,hg,Function.comp_def,jointFirstResponse,average] using hh

/-- Both fields fluctuate globally. The appended inverse retains its own
contact terms; the background alignment is the only field restriction. -/
theorem cell_joint_curved_comparison {n : ℕ} {s θ : ℝ} (hs : 0≤s) (hθ : θ≤1/16)
    (U W : Link 4 (doubleIndex n)→SU2) (v w : SU2) (l : Link 4 n)
    (hW : ∀i,‖quaternion (path W l i*w⁻¹)-1‖≤θ) :
    |relativeKernelCost s (mean U l) v-relativeKernelCost s (mean W l) w-
      jointFirstResponse s U W v w l-
      relativeKernelCost s (average (fun i=>quaternion
        (path U l i*v⁻¹*(path W l i*w⁻¹)⁻¹))) 1+relativeKernelCost s 1 1|≤
      (2:ℝ)^75*(s+1)*θ*∑i,
        (pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i+
          ‖quaternion v-quaternion w‖)^2 := by
  have h:=word_family_curved_comparison hs hθ (jointPathPairs U W v w l)
    (by simpa only [(jointPathPairs_values U W v w l _).2] using hW)
  simp_rw [(jointPathPairs_values U W v w l _).1,
    (jointPathPairs_values U W v w l _).2,jointPathPairs_budget] at h
  have he (X : Link 4 (doubleIndex n)→SU2) (a : SU2) :
      average (fun i=>quaternion (path X l i*a⁻¹))=mean X l*quaternion a⁻¹ := by
    simp only [quaternion_mul,average_mul_const]
    rfl
  rw [he U v,he W w,←relativeKernelCost_retained_frame,
    ←relativeKernelCost_retained_frame] at h
  simpa only [jointFirstResponse] using h

/-- The appended retained factor has sixteen occurrences per coarse link.
The original fine-path overlap is 2056. -/
lemma joint_path_mass {n : ℕ} (U W : Link 4 (doubleIndex n)→SU2)
    (V Z : Link 4 n→SU2) :
    (∑l : Link 4 n,∑i : SU2WilsonAveragedCurvature.PathIndex,
      (pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i+
        ‖quaternion (V l)-quaternion (Z l)‖)^2)≤
      4112*(∑e : Link 4 (doubleIndex n),‖quaternion (U e)-quaternion (W e)‖^2)+
      32*(∑l : Link 4 n,‖quaternion (V l)-quaternion (Z l)‖^2) := by
  have hcard : Fintype.card SU2WilsonAveragedCurvature.PathIndex=16:=by decide
  have hh:=sum_le_sum (s:=univ) (fun (l : Link 4 n) _=>
    sum_le_sum (s:=univ) (fun (i : SU2WilsonAveragedCurvature.PathIndex) _=>
      show (pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i+
        ‖quaternion (V l)-quaternion (Z l)‖)^2≤
        2*(pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i)^2+
        2*‖quaternion (V l)-quaternion (Z l)‖^2 from by
          nlinarith only [sq_nonneg (pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i-
            ‖quaternion (V l)-quaternion (Z l)‖)]))
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hcard,nsmul_eq_mul] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hm:=sum_pathBudget_sq_le (fun e=>‖quaternion (U e)-quaternion (W e)‖)
  change (∑l : Link 4 n,∑i : SU2WilsonAveragedCurvature.PathIndex,
    (pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i)^2)≤
    2056*(∑e : Link 4 (doubleIndex n),‖quaternion (U e)-quaternion (W e)‖^2) at hm
  exact hh.trans (by nlinarith only [hm])

def relativeJointCost {n : ℕ} (s : ℝ) (U W : Link 4 (doubleIndex n)→SU2)
    (V Z : Link 4 n→SU2) : ℝ :=
  ∑l : Link 4 n,(relativeKernelCost s (average (fun i=>quaternion
    (path U l i*(V l)⁻¹*(path W l i*(Z l)⁻¹)⁻¹))) 1-relativeKernelCost s 1 1)

def kernelCost {n : ℕ} (s : ℝ) (U : Link 4 (doubleIndex n)→SU2)
    (V : Link 4 n→SU2) : ℝ :=∑l : Link 4 n,relativeKernelCost s (mean U l) (V l)

/-- Identification with the actual normalized kernel; the vacuum is explicit. -/
lemma kernelCost_eq_log_density {n : ℕ} (s : ℝ) (U : Link 4 (doubleIndex n)→SU2)
    (V : Link 4 n→SU2) :
    kernelCost s U V= -Real.log (SU2WilsonAveragedBlock.density n s (V,U))+
      (Fintype.card (Link 4 n):ℝ)*Real.log (rho s 1 1) :=
  sum_relativeKernelCost_eq_log_density s V U

def jointResponse {n : ℕ} (s : ℝ) (U W : Link 4 (doubleIndex n)→SU2)
    (V Z : Link 4 n→SU2) : ℝ :=∑l : Link 4 n,jointFirstResponse s U W (V l) (Z l) l

lemma hasDerivAt_jointResponse {n : ℕ} (s : ℝ)
    (U W : Link 4 (doubleIndex n)→SU2) (V Z : Link 4 n→SU2) :
    HasDerivAt (fun t=>kernelCost s
      (leftVariation W (fun e=>relativeScore (U e) (W e)) t)
      (leftVariation Z (fun e=>relativeScore (V e) (Z e)) t))
      (jointResponse s U W V Z) 0 := by
  exact HasDerivAt.fun_sum (u:=univ) (fun l _=>hasDerivAt_jointFirstResponse s U W V Z l)

/-- Uniform in volume, fine and retained group fields, including vanishing
means. The full relative reference and its vacuum subtraction remain. -/
theorem lattice_joint_curved_comparison {n : ℕ} {s θ : ℝ} (hs : 0≤s) (hθ : θ≤1/16)
    (U W : Link 4 (doubleIndex n)→SU2) (V Z : Link 4 n→SU2)
    (hW : ∀l i,‖quaternion (path W l i*(Z l)⁻¹)-1‖≤θ) :
    |kernelCost s U V-kernelCost s W Z-jointResponse s U W V Z-relativeJointCost s U W V Z|≤
      (2:ℝ)^88*(s+1)*θ*
        ((∑e : Link 4 (doubleIndex n),‖quaternion (U e)-quaternion (W e)‖^2)+
          ∑l : Link 4 n,‖quaternion (V l)-quaternion (Z l)‖^2) := by
  have hθ0 : 0≤θ:=(norm_nonneg _).trans (hW (0,0) (fun _=>0))
  have he : kernelCost s U V-kernelCost s W Z-jointResponse s U W V Z-relativeJointCost s U W V Z=
      ∑l : Link 4 n,(relativeKernelCost s (mean U l) (V l)-relativeKernelCost s (mean W l) (Z l)-
        jointFirstResponse s U W (V l) (Z l) l-relativeKernelCost s (average (fun i=>quaternion
          (path U l i*(V l)⁻¹*(path W l i*(Z l)⁻¹)⁻¹))) 1+relativeKernelCost s 1 1) := by
    simp only [kernelCost,jointResponse,relativeJointCost,sum_sub_distrib,sum_add_distrib]
    ring
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun l _=>cell_joint_curved_comparison hs hθ U W (V l) (Z l) l (hW l))).trans
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (joint_path_mass U W V Z) (by positivity)).trans
  have hf : 0≤(s+1)*θ*(∑e : Link 4 (doubleIndex n),‖quaternion (U e)-quaternion (W e)‖^2):=by positivity
  have hc : 0≤(s+1)*θ*(∑l : Link 4 n,‖quaternion (V l)-quaternion (Z l)‖^2):=by positivity
  nlinarith only [hf,hc]

/-- The original width remains `4*betaStart`, also when both adjacent fields
are integrated. No coupling is reset to a new Wilson action. -/
theorem lattice_thermal_joint_curved_comparison {n : ℕ} {βStart β p : ℝ}
    (hStart : 0≤βStart) (hβ : 1≤β) (hp : 0≤p) (hwindow : βStart≤2*β)
    (hsmall : 256*p^2≤β)
    (U W : Link 4 (doubleIndex n)→SU2) (V Z : Link 4 n→SU2)
    (hW : ∀l i,‖quaternion (path W l i*(Z l)⁻¹)-1‖≤p/Real.sqrt β) :
    |kernelCost (4*βStart) U V-kernelCost (4*βStart) W Z-
      jointResponse (4*βStart) U W V Z-relativeJointCost (4*βStart) U W V Z|≤
      ((2:ℝ)^92*p/Real.sqrt β)*
        ((∑e : Link 4 (doubleIndex n),β*‖quaternion (U e)-quaternion (W e)‖^2)+
          ∑l : Link 4 n,β*‖quaternion (V l)-quaternion (Z l)‖^2) := by
  have hβ0 : 0<β:=by linarith only [hβ]
  have hr : 0<Real.sqrt β:=Real.sqrt_pos.mpr hβ0
  have hrs : (Real.sqrt β)^2=β:=Real.sq_sqrt hβ0.le
  have hθ : p/Real.sqrt β≤1/16 := by
    apply (div_le_iff₀ hr).2
    nlinarith only [hsmall,hrs,hp,Real.sqrt_nonneg β]
  apply (lattice_joint_curved_comparison (by positivity) hθ U W V Z hW).trans
  simp only [←mul_sum]
  have h0 : 0≤(p/Real.sqrt β)*
      ((∑e : Link 4 (doubleIndex n),‖quaternion (U e)-quaternion (W e)‖^2)+
        ∑l : Link 4 n,‖quaternion (V l)-quaternion (Z l)‖^2):=by positivity
  have hc : 4*βStart+1≤16*β:=by linarith only [hwindow,hβ]
  have hm:=mul_le_mul_of_nonneg_right hc h0
  convert mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤2^88) using 1 <;> ring

end Mettapedia.QuantumTheory.YangMills.WilsonKernelJointComparison
