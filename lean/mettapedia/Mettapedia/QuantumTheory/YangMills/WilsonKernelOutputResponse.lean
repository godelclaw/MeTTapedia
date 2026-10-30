/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedKernel
import Mettapedia.Analysis.CompactMeanContinuousRate
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedChain

/-!
# Haar smoothing in the output variable of the averaged Wilson kernel

For an arbitrary quaternion centre q, the actual normalized SU(2) kernel
has output Fisher information at most s*norm(q), for s nonnegative.
Its even output-score moment of order 2k is bounded by
(2k-1)!! * (s*norm(q))^k. Both estimates include the zero centre.
They follow from exact Haar Ward identities along unit imaginary frames.

For s at least one and norm(q) at most one, the ordered output-density
responses through orders one to four have Haar L1 bounds
sqrt(s), 2s, 7s*sqrt(s), and 17s^2. Every ordered unitary contact is kept.
These are output rotations, not derivatives with respect to the centre.

Differentiation commutes with integration against an arbitrary finite
input measure and a continuous signed amplitude. A finite bad-region
restriction therefore retains its actual input mass. The existing
normalized kernel and all finite actual averaged-block chains contract
signed-density L1 with constant one. Applying smoothing at the last
kernel gives a one-link fourth-response bound 1088*beta^2 times the
original signed L1 mass on the fixed coupling window, before volume
and arbitrary finite prefix depth. The actual ordered-path mean is used.
Its centre kernel is exactly the one-link marginal of the full kernel.

These unconditioned Haar L1 estimates do not supply the regular-boundary
supremum in the spatial activity norm, connected-region reconstruction,
the current conditional source partition bound, or the signed curvature
reserve. They assert no nonlinear RG contraction or weak-coupling entrance.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 1024
noncomputable section
open MeasureTheory
open scoped Quaternion InnerProductSpace Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonKernelOutputResponse
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel

abbrev Frame := {a : SU2 // SU2WilsonBlockIntegration.Thermal.scalar a=0}

def generator (a : Frame) : ℍ := quaternion a.1

lemma generator_re (a : Frame) : (generator a).re=0:=by
  change (quaternion a.1).re=0
  rw [←scalar_eq_quaternion_re]
  exact a.2

lemma generator_sq (a : Frame) : generator a*generator a= -1 :=by
  have hs : star (generator a)= -generator a:=by
    apply Quaternion.ext <;> simp [Quaternion.re_star,Quaternion.imI_star,
      Quaternion.imJ_star,Quaternion.imK_star,generator_re]
  have he:=Quaternion.self_mul_star (generator a)
  have hn : Quaternion.normSq (generator a)=1:=by
    rw [Quaternion.normSq_eq_norm_mul_self]
    simp [generator]
  rw [hs,hn] at he
  simpa only [mul_neg,neg_eq_iff_eq_neg,Quaternion.coe_one] using he

private lemma flow_norm (a : Frame) (t : ℝ) :
    ‖Real.cos t • (1:ℍ)+Real.sin t • generator a‖=1:=by
  have hn : Quaternion.normSq (generator a)=1:=by
    rw [Quaternion.normSq_eq_norm_mul_self]
    simp [generator]
  have ha : (generator a).re=0:=generator_re a
  have hq : Quaternion.normSq (Real.cos t • (1:ℍ)+Real.sin t • generator a)=1:=by
    simp only [Quaternion.normSq_def'] at hn ⊢
    simp only [Quaternion.re_add,Quaternion.re_smul,Quaternion.re_one,
      Quaternion.imI_add,Quaternion.imI_smul,Quaternion.imI_one,
      Quaternion.imJ_add,Quaternion.imJ_smul,Quaternion.imJ_one,
      Quaternion.imK_add,Quaternion.imK_smul,Quaternion.imK_one,ha,smul_eq_mul,mul_one,
      mul_zero,add_zero,zero_add]
    rw [ha] at hn
    nlinarith only [congrArg (fun x : ℝ=>Real.sin t^2*x) hn,Real.sin_sq_add_cos_sq t]
  rw [Quaternion.normSq_eq_norm_mul_self] at hq
  nlinarith [norm_nonneg (Real.cos t • (1:ℍ)+Real.sin t • generator a)]

def flow (a : Frame) (t : ℝ) : SU2:=
  ⟨matrix (Real.cos t • (1:ℍ)+Real.sin t • generator a),matrix_mem _ (flow_norm a t)⟩

@[simp] lemma quaternion_flow (a : Frame) (t : ℝ) :
    quaternion (flow a t)=Real.cos t • (1:ℍ)+Real.sin t • generator a:=by
  apply matrix_injective
  rw [matrix_quaternion]
  rfl

@[simp] lemma flow_zero (a : Frame) : flow a 0=1:=by
  apply Subtype.ext
  change matrix (Real.cos 0 • (1:ℍ)+Real.sin 0 • generator a)=1
  simp

def tangentPair (a : Frame) (q : ℍ) (v : SU2) : ℝ:=
  ⟪generator a*quaternion v,q⟫_ℝ

lemma pairing_flow (a : Frame) (q : ℍ) (t : ℝ) (v : SU2) :
    pairing (flow a t*v) q=Real.cos t*pairing v q+Real.sin t*tangentPair a q v:=by
  simp only [pairing,quaternion_mul,quaternion_flow,add_mul,smul_mul_assoc,
    one_mul,inner_add_left,inner_smul_left,starRingEnd_apply,star_trivial,tangentPair]

lemma tangentPair_flow (a : Frame) (q : ℍ) (t : ℝ) (v : SU2) :
    tangentPair a q (flow a t*v)= -Real.sin t*pairing v q+Real.cos t*tangentPair a q v:=by
  simp only [tangentPair,quaternion_mul,quaternion_flow,add_mul,mul_add,
    smul_mul_assoc,mul_smul_comm,one_mul,←mul_assoc,generator_sq,neg_mul,
    inner_add_left,inner_smul_left,inner_neg_left,starRingEnd_apply,star_trivial,pairing]
  ring

private lemma ci {f : SU2→ℝ} (hf : Continuous f) : Integrable f volume:=
  CompactTransferGap.IntegralKernel.integrable_continuous_fun _ hf

@[fun_prop] lemma continuous_tangentPair (a : Frame) (q : ℍ) :
    Continuous (tangentPair a q):=by
  unfold tangentPair
  fun_prop

lemma ward_power (a : Frame) (q : ℍ) (s : ℝ) (k : ℕ) :
    (∫v : SU2,(s*tangentPair a q v^(k+2)-((k+1:ℕ):ℝ)*pairing v q*tangentPair a q v^k)*
      Real.exp (s*pairing v q))=0:=by
  let A (t : ℝ) (v : SU2):=Real.cos t*pairing v q+Real.sin t*tangentPair a q v
  let B (t : ℝ) (v : SU2):= -Real.sin t*pairing v q+Real.cos t*tangentPair a q v
  let f (t : ℝ) (v : SU2):=B t v^(k+1)*Real.exp (s*A t v)
  let rate (t : ℝ) (v : SU2):=
    (s*B t v^(k+2)-((k+1:ℕ):ℝ)*A t v*B t v^k)*Real.exp (s*A t v)
  have hA (t : ℝ) (v : SU2) : HasDerivAt (fun r=>A r v) (B t v) t:=by
    convert ((Real.hasDerivAt_cos t).mul_const (pairing v q)).add
      ((Real.hasDerivAt_sin t).mul_const (tangentPair a q v)) using 1 <;> rfl
  have hB (t : ℝ) (v : SU2) : HasDerivAt (fun r=>B r v) (-A t v) t:=by
    convert ((Real.hasDerivAt_sin t).neg.mul_const (pairing v q)).add
      ((Real.hasDerivAt_cos t).mul_const (tangentPair a q v)) using 1 <;> try rfl
    dsimp only [A]
    ring
  have hd (t : ℝ) (v : SU2) : HasDerivAt (fun r=>f r v) (rate t v) t:=by
    have hh:=((hB t v).pow (k+1)).mul (((hA t v).const_mul s).exp)
    convert! hh using 1
    simp only [rate,Nat.add_sub_cancel,Pi.pow_apply]
    ring
  have h:=Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous
    (volume : Measure SU2) f rate (by dsimp [f,A,B,Function.uncurry];fun_prop)
    (by dsimp [rate,A,B,Function.uncurry];fun_prop) hd 0
  have he (t : ℝ) : (∫v : SU2,f t v)=∫v : SU2,tangentPair a q v^(k+1)*Real.exp (s*pairing v q):=by
    have hh:=integral_mul_left_eq_self (μ:=(volume : Measure SU2))
      (fun v=>tangentPair a q v^(k+1)*Real.exp (s*pairing v q)) (flow a t)
    simpa only [pairing_flow,tangentPair_flow,f,A,B] using hh
  simp_rw [he] at h
  simpa only [rate,A,B,Real.cos_zero,Real.sin_zero,zero_mul,one_mul,add_zero,
    zero_add,neg_zero] using h.unique (hasDerivAt_const 0 _)


def score (s : ℝ) (a : Frame) (q : ℍ) (v : SU2) : ℝ:=s*tangentPair a q v

@[fun_prop] lemma continuous_score (s : ℝ) (a : Frame) (q : ℍ) : Continuous (score s a q):=by
  unfold score;fun_prop

@[fun_prop] lemma continuous_rho_fixed (s : ℝ) (q : ℍ) : Continuous (rho s q):=
  continuous_rho.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id)

lemma ward_score_power (a : Frame) (q : ℍ) (s : ℝ) (k : ℕ) :
    (∫v : SU2,(score s a q v^(k+2)-((k+1:ℕ):ℝ)*s*pairing v q*score s a q v^k)*rho s q v)=0:=by
  have he (v : SU2) :
      (score s a q v^(k+2)-((k+1:ℕ):ℝ)*s*pairing v q*score s a q v^k)*rho s q v=
      (s^(k+1)/Z s q)*((s*tangentPair a q v^(k+2)-((k+1:ℕ):ℝ)*pairing v q*tangentPair a q v^k)*Real.exp (s*pairing v q)):=by
    simp only [score,rho,weight,ContinuousMap.coe_mk,mul_pow,pow_add]
    field_simp
  simp_rw [he]
  rw [integral_const_mul,ward_power,mul_zero]

def evenMoment (s : ℝ) (a : Frame) (q : ℍ) (k : ℕ) : ℝ:=
  ∫v : SU2,score s a q v^(2*k)*rho s q v

def momentBudget : ℕ→ℝ
  | 0=>1
  | k+1=>((2*k+1:ℕ):ℝ)*momentBudget k

lemma momentBudget_nonneg (k : ℕ) : 0≤momentBudget k:=by
  induction k with
  | zero=>norm_num [momentBudget]
  | succ k ih=>exact mul_nonneg (Nat.cast_nonneg _) ih

@[simp] lemma evenMoment_zero (s : ℝ) (a : Frame) (q : ℍ) : evenMoment s a q 0=1:=by
  simp only [evenMoment,mul_zero,pow_zero,one_mul,integral_rho]

lemma evenMoment_step {s : ℝ} (hs : 0≤s) (a : Frame) (q : ℍ) (k : ℕ) :
    evenMoment s a q (k+1)≤((2*k+1:ℕ):ℝ)*(s*‖q‖)*evenMoment s a q k:=by
  have h:=ward_score_power a q s (2*k)
  have he (v : SU2) :
      (score s a q v^(2*k+2)-((2*k+1:ℕ):ℝ)*s*pairing v q*score s a q v^(2*k))*rho s q v=
      score s a q v^(2*(k+1))*rho s q v-
        (((2*k+1:ℕ):ℝ)*s*pairing v q)*(score s a q v^(2*k)*rho s q v):=by
    rw [show 2*(k+1)=2*k+2 by omega]
    ring
  simp_rw [he] at h
  rw [integral_sub (ci (by fun_prop)) (ci (by fun_prop))] at h
  change evenMoment s a q (k+1)-_ =0 at h
  rw [sub_eq_zero] at h
  rw [h]
  have hn (v : SU2) : 0≤score s a q v^(2*k)*rho s q v:=
    mul_nonneg (by rw [show 2*k=k*2 by omega,pow_mul];exact sq_nonneg _) (rho_pos s q v).le
  have hp (v : SU2) :=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_le.mp (abs_pairing_le v q)).2
      (show (0:ℝ)≤((2*k+1:ℕ):ℝ)*s from mul_nonneg (Nat.cast_nonneg _) hs)) (hn v)
  have hi:=integral_mono (ci (by fun_prop)) (ci (by fun_prop)) hp
  rw [integral_const_mul] at hi
  convert! hi using 1
  simp only [evenMoment]
  ring

/-- All even output-score moments of the actual Haar kernel, including its zero centre. -/
theorem evenMoment_le {s : ℝ} (hs : 0≤s) (a : Frame) (q : ℍ) (k : ℕ) :
    evenMoment s a q k≤momentBudget k*(s*‖q‖)^k:=by
  induction k with
  | zero=>simp [momentBudget]
  | succ k ih=>
    apply (evenMoment_step hs a q k).trans
    have hh:=mul_le_mul_of_nonneg_left ih (show (0:ℝ)≤((2*k+1:ℕ):ℝ)*(s*‖q‖) from mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hs (norm_nonneg q)))
    convert! hh using 1
    simp only [momentBudget,pow_succ]
    ring


lemma evenMoment_unit {s : ℝ} (hs : 0≤s) (a : Frame) (q : ℍ) (hq : ‖q‖≤1) (k : ℕ) :
    evenMoment s a q k≤momentBudget k*s^k:=by
  apply (evenMoment_le hs a q k).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hs (norm_nonneg q))
    (by simpa using mul_le_mul_of_nonneg_left hq hs) k) (momentBudget_nonneg k)

/-- An ordered contact mark; its unitary prefix is never commuted. -/
def mark (s : ℝ) (u : SU2) (q : ℍ) (v : SU2) : ℝ:=s*pairing (u*v) q

lemma mark_generator (s : ℝ) (a : Frame) (q : ℍ) (v : SU2) :
    mark s a.1 q v=score s a q v:=by
  simp only [mark,pairing,quaternion_mul,score,tangentPair,generator]

@[fun_prop] lemma continuous_mark (s : ℝ) (u : SU2) (q : ℍ) : Continuous (mark s u q):=by
  unfold mark pairing;fun_prop

lemma mark_bound {s : ℝ} (hs : 0≤s) (u : SU2) (q : ℍ) (hq : ‖q‖≤1) (v : SU2) :
    |mark s u q v|≤s:=by
  simpa only [mark,abs_mul,abs_of_nonneg hs,mul_one] using
    mul_le_mul_of_nonneg_left ((abs_pairing_le (u*v) q).trans hq) hs

lemma hasDerivAt_mark_flow (s : ℝ) (u : SU2) (a : Frame) (q : ℍ) (v : SU2) :
    HasDerivAt (fun t : ℝ=>mark s u q (flow a t*v)) (mark s (u*a.1) q v) 0:=by
  have he (t : ℝ) : mark s u q (flow a t*v)=
      Real.cos t*mark s u q v+Real.sin t*mark s (u*a.1) q v:=by
    simp only [mark,pairing,quaternion_mul,quaternion_flow,mul_add,add_mul,
      smul_mul_assoc,mul_smul_comm,one_mul,inner_add_left,inner_smul_left,
      starRingEnd_apply,star_trivial,generator,mul_assoc]
    ring
  simp_rw [he]
  convert! ((Real.hasDerivAt_cos 0).mul_const (mark s u q v)).add
    ((Real.hasDerivAt_sin 0).mul_const (mark s (u*a.1) q v)) using 1
  simp

lemma hasDerivAt_rho_flow (s : ℝ) (a : Frame) (q : ℍ) (v : SU2) :
    HasDerivAt (fun t : ℝ=>rho s q (flow a t*v)) (rho s q v*mark s a.1 q v) 0:=by
  have hd : HasDerivAt (fun t : ℝ=>s*pairing (flow a t*v) q) (mark s a.1 q v) 0:=by
    simp_rw [pairing_flow]
    convert! (((Real.hasDerivAt_cos 0).mul_const (pairing v q)).add
      ((Real.hasDerivAt_sin 0).mul_const (tangentPair a q v))).const_mul s using 1
    simp only [Real.sin_zero,Real.cos_zero,neg_zero,zero_mul,one_mul,zero_add,mark_generator,score]
  have he (t : ℝ) : rho s q (flow a t*v)=Real.exp (s*pairing (flow a t*v) q)/Z s q:=rfl
  simp_rw [he]
  convert! hd.exp.div_const (Z s q) using 1
  simp only [pairing_flow,Real.cos_zero,Real.sin_zero,one_mul,zero_mul,add_zero,
    rho,weight,ContinuousMap.coe_mk]
  ring

/-- Left output differentiation along a genuine unit imaginary SU(2) frame. -/
def outputDerivative (a : Frame) (f : SU2→ℝ) (v : SU2) : ℝ:=
  deriv (fun t : ℝ=>f (flow a t*v)) 0

def response1 (s : ℝ) (q : ℍ) (a : Frame) : SU2→ℝ:=outputDerivative a (rho s q)
def response2 (s : ℝ) (q : ℍ) (a b : Frame) : SU2→ℝ:=outputDerivative b (response1 s q a)
def response3 (s : ℝ) (q : ℍ) (a b c : Frame) : SU2→ℝ:=outputDerivative c (response2 s q a b)
def response4 (s : ℝ) (q : ℍ) (a b c d : Frame) : SU2→ℝ:=outputDerivative d (response3 s q a b c)

lemma response1_eq (s : ℝ) (q : ℍ) (a : Frame) (v : SU2) :
    response1 s q a v=rho s q v*mark s a.1 q v:=
  (hasDerivAt_rho_flow s a q v).deriv

lemma response2_eq (s : ℝ) (q : ℍ) (a b : Frame) (v : SU2) :
    response2 s q a b v=rho s q v*(mark s a.1 q v*mark s b.1 q v+mark s (a.1*b.1) q v):=by
  unfold response2 outputDerivative
  simp_rw [response1_eq]
  convert! ((hasDerivAt_rho_flow s b q v).mul (hasDerivAt_mark_flow s a.1 b q v)).deriv using 1
  simp only [flow_zero,one_mul]
  ring

lemma response3_eq (s : ℝ) (q : ℍ) (a b c : Frame) (v : SU2) :
    response3 s q a b c v=rho s q v*(
      mark s a.1 q v*mark s b.1 q v*mark s c.1 q v+
      mark s (a.1*b.1) q v*mark s c.1 q v+
      mark s (a.1*c.1) q v*mark s b.1 q v+
      mark s a.1 q v*mark s (b.1*c.1) q v+mark s (a.1*b.1*c.1) q v):=by
  unfold response3 outputDerivative
  simp_rw [response2_eq]
  convert! ((hasDerivAt_rho_flow s c q v).mul
    (((hasDerivAt_mark_flow s a.1 c q v).mul (hasDerivAt_mark_flow s b.1 c q v)).add
      (hasDerivAt_mark_flow s (a.1*b.1) c q v))).deriv using 1
  simp only [Pi.mul_apply,Pi.add_apply,flow_zero,one_mul]
  ring

lemma response4_eq (s : ℝ) (q : ℍ) (a b c d : Frame) (v : SU2) :
    response4 s q a b c d v=rho s q v*(
      mark s a.1 q v*mark s b.1 q v*mark s c.1 q v*mark s d.1 q v+
      mark s (a.1*b.1) q v*mark s c.1 q v*mark s d.1 q v+
      mark s (a.1*c.1) q v*mark s b.1 q v*mark s d.1 q v+
      mark s a.1 q v*mark s (b.1*c.1) q v*mark s d.1 q v+
      mark s (a.1*b.1*c.1) q v*mark s d.1 q v+
      mark s (a.1*d.1) q v*mark s b.1 q v*mark s c.1 q v+
      mark s a.1 q v*mark s (b.1*d.1) q v*mark s c.1 q v+
      mark s a.1 q v*mark s b.1 q v*mark s (c.1*d.1) q v+
      mark s (a.1*b.1*d.1) q v*mark s c.1 q v+
      mark s (a.1*b.1) q v*mark s (c.1*d.1) q v+
      mark s (a.1*c.1*d.1) q v*mark s b.1 q v+
      mark s (a.1*c.1) q v*mark s (b.1*d.1) q v+
      mark s (a.1*d.1) q v*mark s (b.1*c.1) q v+
      mark s a.1 q v*mark s (b.1*c.1*d.1) q v+
      mark s (a.1*b.1*c.1*d.1) q v):=by
  unfold response4 outputDerivative
  simp_rw [response3_eq]
  have h1:=hasDerivAt_mark_flow s a.1 d q v
  have h2:=hasDerivAt_mark_flow s b.1 d q v
  have h3:=hasDerivAt_mark_flow s c.1 d q v
  have h12:=hasDerivAt_mark_flow s (a.1*b.1) d q v
  have h13:=hasDerivAt_mark_flow s (a.1*c.1) d q v
  have h23:=hasDerivAt_mark_flow s (b.1*c.1) d q v
  have h123:=hasDerivAt_mark_flow s (a.1*b.1*c.1) d q v
  have hp:=((((h1.mul h2).mul h3).add (h12.mul h3)).add (h13.mul h2)).add (h1.mul h23) |>.add h123
  convert! ((hasDerivAt_rho_flow s d q v).mul hp).deriv using 1
  simp only [Pi.mul_apply,Pi.add_apply,flow_zero,one_mul]
  ring


private lemma two_abs_mul (x y : ℝ) : 2*|x*y|≤x^2+y^2:=by
  have hh:=sq_nonneg (|x|-|y|)
  rw [abs_mul]
  nlinarith only [hh,sq_abs x,sq_abs y]

private lemma four_abs_mul (x y z w : ℝ) : 4*|x*y*z*w|≤x^4+y^4+z^4+w^4:=by
  have h1:=two_abs_mul (x*y) (z*w)
  have h2:=sq_nonneg (x^2-y^2)
  have h3:=sq_nonneg (z^2-w^2)
  rw [show x*y*z*w=(x*y)*(z*w) by ring]
  nlinarith only [h1,h2,h3]

private lemma ci_weighted (s : ℝ) (q : ℍ) (f : SU2→ℝ) (hf : Continuous f) :
    Integrable (fun v=>f v*rho s q v) volume:=
  ci (hf.mul (continuous_rho_fixed s q))

private def wL1 (s : ℝ) (q : ℍ) (f : SU2→ℝ) : ℝ:=∫v : SU2,|f v| *rho s q v

private lemma wL1_const (s : ℝ) (q : ℍ) (c : ℝ) : wL1 s q (fun _=>c)=|c|:=by
  simp only [wL1,integral_const_mul,integral_rho,mul_one]

private lemma wL1_add (s : ℝ) (q : ℍ) (f g : SU2→ℝ) (hf : Continuous f) (hg : Continuous g) :
    wL1 s q (f+g)≤wL1 s q f+wL1 s q g:=by
  have h:=integral_mono (ci_weighted s q _ (by fun_prop)) (ci_weighted s q _ (by fun_prop))
    (fun v=>mul_le_mul_of_nonneg_right (abs_add_le (f v) (g v)) (rho_pos s q v).le)
  simp_rw [add_mul] at h
  rw [integral_add (ci (by fun_prop)) (ci (by fun_prop))] at h
  exact h

private lemma wL1_contact {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1) (u : SU2)
    (f : SU2→ℝ) (hf : Continuous f) {C : ℝ} (hC : wL1 s q f≤C) :
    wL1 s q (fun v=>mark s u q v*f v)≤s*C:=by
  apply le_trans ?_ (mul_le_mul_of_nonneg_left hC hs)
  have h:=integral_mono
    (ci_weighted s q _ ((continuous_mark s u q).abs.mul hf.abs))
    (ci_weighted s q _ (hf.abs.const_mul s))
    (fun v=>mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mark_bound hs u q hq v) (abs_nonneg (f v))) (rho_pos s q v).le)
  simp only [abs_mul,wL1] at h ⊢
  simpa only [Pi.mul_apply,mul_assoc,integral_const_mul] using h

private lemma wL1_mark {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1) (u : SU2) :
    wL1 s q (mark s u q)≤s:=by
  have h:=wL1_contact hs q hq u (fun _=>1) continuous_const (le_of_eq (wL1_const s q 1))
  simpa only [mul_one,abs_one] using h

private lemma score_second {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1) (a : Frame) :
    (∫v : SU2,mark s a.1 q v^2*rho s q v)≤s:=by
  have h:=evenMoment_unit hs a q hq 1
  simpa only [evenMoment,mark_generator,momentBudget,Nat.cast_ofNat,Nat.cast_one,pow_one,
    mul_zero,zero_add,mul_one,one_mul,show 2*1=2 by omega] using h

private lemma score_fourth {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1) (a : Frame) :
    (∫v : SU2,mark s a.1 q v^4*rho s q v)≤3*s^2:=by
  have h:=evenMoment_unit hs a q hq 2
  norm_num only [evenMoment,mark_generator,momentBudget] at h ⊢
  exact h

private lemma wL1_single {s : ℝ} (hs : 0<s) (q : ℍ) (hq : ‖q‖≤1) (a : Frame) :
    wL1 s q (mark s a.1 q)≤Real.sqrt s:=by
  have he (v : SU2) : 2*Real.sqrt s*|mark s a.1 q v|≤mark s a.1 q v^2+s:=by
    nlinarith only [sq_nonneg (|mark s a.1 q v|-Real.sqrt s),sq_abs (mark s a.1 q v),Real.sq_sqrt hs.le]
  have h:=integral_mono (ci_weighted s q _ (by fun_prop)) (ci_weighted s q _ (by fun_prop))
    (fun v=>mul_le_mul_of_nonneg_right (he v) (rho_pos s q v).le)
  simp_rw [add_mul,mul_assoc] at h
  rw [integral_const_mul,integral_add (ci (by fun_prop)) (ci (by fun_prop)),
    integral_const_mul] at h
  simp only [integral_const_mul,integral_rho,mul_one] at h
  have h2:=score_second hs.le q hq a
  change 2*(Real.sqrt s*wL1 s q (mark s a.1 q))≤_ at h
  nlinarith only [h,h2,Real.sq_sqrt hs.le,Real.sqrt_pos.mpr hs]

private lemma wL1_pair {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1) (a b : Frame) :
    wL1 s q (fun v=>mark s a.1 q v*mark s b.1 q v)≤s:=by
  have h:=integral_mono (ci_weighted s q _ (by fun_prop)) (ci_weighted s q _ (by fun_prop))
    (fun v=>mul_le_mul_of_nonneg_right (two_abs_mul (mark s a.1 q v) (mark s b.1 q v)) (rho_pos s q v).le)
  simp_rw [add_mul,mul_assoc] at h
  rw [integral_const_mul,integral_add (ci (by fun_prop)) (ci (by fun_prop))] at h
  change 2*wL1 s q (fun v=>mark s a.1 q v*mark s b.1 q v)≤_ at h
  linarith only [h,score_second hs q hq a,score_second hs q hq b]

private lemma wL1_triple {s : ℝ} (hs : 0<s) (q : ℍ) (hq : ‖q‖≤1) (a b c : Frame) :
    wL1 s q (fun v=>mark s a.1 q v*mark s b.1 q v*mark s c.1 q v)≤(5/2:ℝ)*s*Real.sqrt s:=by
  have he (v : SU2) :=four_abs_mul (mark s a.1 q v) (mark s b.1 q v) (mark s c.1 q v) (Real.sqrt s)
  have h:=integral_mono (ci_weighted s q _ (by fun_prop)) (ci_weighted s q _ (by fun_prop))
    (fun v=>mul_le_mul_of_nonneg_right (he v) (rho_pos s q v).le)
  have heq (v : SU2) :
      4*|mark s a.1 q v*mark s b.1 q v*mark s c.1 q v*Real.sqrt s| *rho s q v=
      (4*Real.sqrt s)*(|mark s a.1 q v*mark s b.1 q v*mark s c.1 q v| *rho s q v):=by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg s)]
    ring
  simp_rw [heq,add_mul] at h
  rw [integral_const_mul,integral_add (ci (by fun_prop)) (ci (by fun_prop)),
    integral_add (ci (by fun_prop)) (ci (by fun_prop)),integral_add (ci (by fun_prop)) (ci (by fun_prop)),
    integral_const_mul] at h
  simp only [integral_rho,mul_one] at h
  have hh : (Real.sqrt s)^4=s^2:=by nlinarith only [Real.sq_sqrt hs.le]
  rw [hh] at h
  have h1:=score_fourth hs.le q hq a
  have h2:=score_fourth hs.le q hq b
  have h3:=score_fourth hs.le q hq c
  change 4*Real.sqrt s*wL1 s q (fun v=>mark s a.1 q v*mark s b.1 q v*mark s c.1 q v)≤_ at h
  nlinarith only [h,h1,h2,h3,Real.sq_sqrt hs.le,Real.sqrt_pos.mpr hs]

private lemma wL1_four {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1) (a b c d : Frame) :
    wL1 s q (fun v=>mark s a.1 q v*mark s b.1 q v*mark s c.1 q v*mark s d.1 q v)≤3*s^2:=by
  have h:=integral_mono (ci_weighted s q _ (by fun_prop)) (ci_weighted s q _ (by fun_prop))
    (fun v=>mul_le_mul_of_nonneg_right
      (four_abs_mul (mark s a.1 q v) (mark s b.1 q v) (mark s c.1 q v) (mark s d.1 q v)) (rho_pos s q v).le)
  simp_rw [add_mul,mul_assoc] at h
  rw [integral_const_mul,integral_add (ci (by fun_prop)) (ci (by fun_prop)),
    integral_add (ci (by fun_prop)) (ci (by fun_prop)),integral_add (ci (by fun_prop)) (ci (by fun_prop))] at h
  simp only [←mul_assoc] at h
  change 4*wL1 s q (fun v=>mark s a.1 q v*mark s b.1 q v*mark s c.1 q v*mark s d.1 q v)≤_ at h
  linarith only [h,score_fourth hs q hq a,score_fourth hs q hq b,score_fourth hs q hq c,score_fourth hs q hq d]


private lemma wL1_contact_single {s : ℝ} (hs : 0<s) (q : ℍ) (hq : ‖q‖≤1) (u : SU2) (a : Frame) :
    wL1 s q (fun v=>mark s u q v*mark s a.1 q v)≤s*Real.sqrt s:=
  wL1_contact hs.le q hq u _ (continuous_mark _ _ _) (wL1_single hs q hq a)

private lemma wL1_contact_pair {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1) (u : SU2) (a b : Frame) :
    wL1 s q (fun v=>mark s u q v*(mark s a.1 q v*mark s b.1 q v))≤s^2:=by
  simpa only [pow_two] using wL1_contact hs q hq u _ (by fun_prop) (wL1_pair hs q hq a b)

private lemma wL1_contact_contact {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1) (u z : SU2) :
    wL1 s q (fun v=>mark s u q v*mark s z q v)≤s^2:=by
  simpa only [pow_two] using wL1_contact hs q hq u _ (by fun_prop) (wL1_mark hs q hq z)

private lemma continuous_function_sum (xs : List ((SU2→ℝ)×ℝ))
    (hc : ∀p∈xs,Continuous p.1) : Continuous (fun v=>(xs.map (fun p=>p.1 v)).sum):=by
  induction xs with
  | nil=>simpa using (continuous_const (y:=(0:ℝ)))
  | cons p xs ih=>
    simp only [List.map_cons,List.sum_cons]
    change Continuous (p.1+(fun v=>(xs.map (fun p=>p.1 v)).sum))
    exact (hc p (List.mem_cons_self ..)).add (ih (fun z hz=>hc z (List.mem_cons_of_mem _ hz)))

private lemma wL1_function_sum (s : ℝ) (q : ℍ) (xs : List ((SU2→ℝ)×ℝ))
    (hc : ∀p∈xs,Continuous p.1) (hb : ∀p∈xs,wL1 s q p.1≤p.2) :
    wL1 s q (fun v=>(xs.map (fun p=>p.1 v)).sum)≤(xs.map Prod.snd).sum:=by
  induction xs with
  | nil=>simp [wL1]
  | cons p xs ih=>
    have ht (z) (hz : z∈xs) := hc z (List.mem_cons_of_mem p hz)
    have hB (z) (hz : z∈xs) := hb z (List.mem_cons_of_mem p hz)
    simp only [List.map_cons,List.sum_cons]
    change wL1 s q (p.1+(fun v=>(xs.map (fun p=>p.1 v)).sum))≤p.2+(xs.map Prod.snd).sum
    exact (wL1_add s q p.1 _ (hc p (List.mem_cons_self ..)) (continuous_function_sum xs ht)).trans
      (add_le_add (hb p (List.mem_cons_self ..)) (ih ht hB))

/-- The first genuine left output derivative has the thermal L1 scale. -/
theorem response1_l1 {s : ℝ} (hs : 0<s) (q : ℍ) (hq : ‖q‖≤1) (a : Frame) :
    (∫v : SU2,|response1 s q a v|)≤Real.sqrt s:=by
  have he (v : SU2) : |response1 s q a v|=|mark s a.1 q v| *rho s q v:=by
    rw [response1_eq,abs_mul,abs_of_pos (rho_pos s q v)]
    ring
  simp_rw [he]
  exact wL1_single hs q hq a

/-- Ordered repeated and mixed contacts are included. -/
theorem response2_l1 {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1) (a b : Frame) :
    (∫v : SU2,|response2 s q a b v|)≤2*s:=by
  have he (v : SU2) : |response2 s q a b v|=
      |mark s a.1 q v*mark s b.1 q v+mark s (a.1*b.1) q v| *rho s q v:=by
    rw [response2_eq,abs_mul,abs_of_pos (rho_pos s q v)]
    ring
  simp_rw [he]
  exact (wL1_add s q _ _ (by fun_prop) (by fun_prop)).trans
    ((add_le_add (wL1_pair hs q hq a b) (wL1_mark hs q hq (a.1*b.1))).trans_eq (by ring))


/-- Every ordered contact is retained; constants do not depend on the centre or frame. -/
theorem response3_l1 {s : ℝ} (hs1 : 1≤s) (q : ℍ) (hq : ‖q‖≤1) (a b c : Frame) :
    (∫v : SU2,|response3 s q a b c v|)≤7*s*Real.sqrt s:=by
  have hs : 0<s:=lt_of_lt_of_le (by norm_num) hs1
  let xs : List ((SU2→ℝ)×ℝ):=[
    (fun v : SU2=>mark s a.1 q v*mark s b.1 q v*mark s c.1 q v, (5/2:ℝ)*s*Real.sqrt s),
    (fun v : SU2=>mark s (a.1*b.1) q v*mark s c.1 q v, s*Real.sqrt s),
    (fun v : SU2=>mark s (a.1*c.1) q v*mark s b.1 q v, s*Real.sqrt s),
    (fun v : SU2=>mark s a.1 q v*mark s (b.1*c.1) q v, s*Real.sqrt s),
    (fun v : SU2=>mark s (a.1*b.1*c.1) q v, s)]
  have hc : ∀p∈xs,Continuous p.1:=by
    intro p hp
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> fun_prop
  have hb : ∀p∈xs,wL1 s q p.1≤p.2:=by
    intro p hp
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · simpa only [wL1,mul_assoc,mul_left_comm,mul_comm] using wL1_triple hs q hq a b c
    · simpa only [wL1,mul_assoc,mul_left_comm,mul_comm] using wL1_contact_single hs q hq (a.1*b.1) c
    · simpa only [wL1,mul_assoc,mul_left_comm,mul_comm] using wL1_contact_single hs q hq (a.1*c.1) b
    · simpa only [wL1,mul_assoc,mul_left_comm,mul_comm] using wL1_contact_single hs q hq (b.1*c.1) a
    · simpa only [wL1,mul_assoc,mul_left_comm,mul_comm] using wL1_mark hs.le q hq (a.1*b.1*c.1)
  have he (v : SU2) : |response3 s q a b c v|=
      |(xs.map (fun p=>p.1 v)).sum| *rho s q v:=by
    rw [response3_eq,abs_mul,abs_of_pos (rho_pos s q v)]
    simp only [xs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    ring_nf
  have hbound : (∫v : SU2,|response3 s q a b c v|)≤(xs.map Prod.snd).sum:=by
    simp_rw [he]
    exact wL1_function_sum s q xs hc hb
  simp only [xs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hbound
  have hroot : 1≤Real.sqrt s:=by nlinarith only [Real.sq_sqrt hs.le,Real.sqrt_nonneg s,hs1]
  have hlast:=mul_le_mul_of_nonneg_left hroot hs.le
  nlinarith only [hbound,hlast,mul_nonneg hs.le (Real.sqrt_nonneg s)]


/-- Every ordered contact is retained; constants do not depend on the centre or frame. -/
theorem response4_l1 {s : ℝ} (hs1 : 1≤s) (q : ℍ) (hq : ‖q‖≤1) (a b c d : Frame) :
    (∫v : SU2,|response4 s q a b c d v|)≤17*s^2:=by
  have hs : 0<s:=lt_of_lt_of_le (by norm_num) hs1
  let xs : List ((SU2→ℝ)×ℝ):=[
    (fun v : SU2=>mark s a.1 q v*mark s b.1 q v*mark s c.1 q v*mark s d.1 q v, 3*s^2),
    (fun v : SU2=>mark s (a.1*b.1) q v*mark s c.1 q v*mark s d.1 q v, s^2),
    (fun v : SU2=>mark s (a.1*c.1) q v*mark s b.1 q v*mark s d.1 q v, s^2),
    (fun v : SU2=>mark s a.1 q v*mark s (b.1*c.1) q v*mark s d.1 q v, s^2),
    (fun v : SU2=>mark s (a.1*b.1*c.1) q v*mark s d.1 q v, s*Real.sqrt s),
    (fun v : SU2=>mark s (a.1*d.1) q v*mark s b.1 q v*mark s c.1 q v, s^2),
    (fun v : SU2=>mark s a.1 q v*mark s (b.1*d.1) q v*mark s c.1 q v, s^2),
    (fun v : SU2=>mark s a.1 q v*mark s b.1 q v*mark s (c.1*d.1) q v, s^2),
    (fun v : SU2=>mark s (a.1*b.1*d.1) q v*mark s c.1 q v, s*Real.sqrt s),
    (fun v : SU2=>mark s (a.1*b.1) q v*mark s (c.1*d.1) q v, s^2),
    (fun v : SU2=>mark s (a.1*c.1*d.1) q v*mark s b.1 q v, s*Real.sqrt s),
    (fun v : SU2=>mark s (a.1*c.1) q v*mark s (b.1*d.1) q v, s^2),
    (fun v : SU2=>mark s (a.1*d.1) q v*mark s (b.1*c.1) q v, s^2),
    (fun v : SU2=>mark s a.1 q v*mark s (b.1*c.1*d.1) q v, s*Real.sqrt s),
    (fun v : SU2=>mark s (a.1*b.1*c.1*d.1) q v, s)]
  have hc : ∀p∈xs,Continuous p.1:=by
    intro p hp
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> fun_prop
  have hb : ∀p∈xs,wL1 s q p.1≤p.2:=by
    intro p hp
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa only [wL1,mul_assoc,mul_left_comm,mul_comm] using wL1_four hs.le q hq a b c d
    · simpa only [wL1,mul_assoc,mul_left_comm,mul_comm] using wL1_contact_pair hs.le q hq (a.1*b.1) c d
    · simpa only [wL1,mul_assoc,mul_left_comm,mul_comm] using wL1_contact_pair hs.le q hq (a.1*c.1) b d
    · simpa only [wL1,mul_assoc,mul_left_comm,mul_comm] using wL1_contact_pair hs.le q hq (b.1*c.1) a d
    · simpa only [wL1,mul_assoc,mul_left_comm,mul_comm] using wL1_contact_single hs q hq (a.1*b.1*c.1) d
    · simpa only [wL1,mul_assoc,mul_left_comm,mul_comm] using wL1_contact_pair hs.le q hq (a.1*d.1) b c
    · simpa only [wL1,mul_assoc,mul_left_comm,mul_comm] using wL1_contact_pair hs.le q hq (b.1*d.1) a c
    · simpa only [wL1,mul_assoc,mul_left_comm,mul_comm] using wL1_contact_pair hs.le q hq (c.1*d.1) a b
    · simpa only [wL1,mul_assoc,mul_left_comm,mul_comm] using wL1_contact_single hs q hq (a.1*b.1*d.1) c
    · simpa only [wL1,mul_assoc,mul_left_comm,mul_comm] using wL1_contact_contact hs.le q hq (a.1*b.1) (c.1*d.1)
    · simpa only [wL1,mul_assoc,mul_left_comm,mul_comm] using wL1_contact_single hs q hq (a.1*c.1*d.1) b
    · simpa only [wL1,mul_assoc,mul_left_comm,mul_comm] using wL1_contact_contact hs.le q hq (a.1*c.1) (b.1*d.1)
    · simpa only [wL1,mul_assoc,mul_left_comm,mul_comm] using wL1_contact_contact hs.le q hq (a.1*d.1) (b.1*c.1)
    · simpa only [wL1,mul_assoc,mul_left_comm,mul_comm] using wL1_contact_single hs q hq (b.1*c.1*d.1) a
    · simpa only [wL1,mul_assoc,mul_left_comm,mul_comm] using wL1_mark hs.le q hq (a.1*b.1*c.1*d.1)
  have he (v : SU2) : |response4 s q a b c d v|=
      |(xs.map (fun p=>p.1 v)).sum| *rho s q v:=by
    rw [response4_eq,abs_mul,abs_of_pos (rho_pos s q v)]
    simp only [xs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    ring_nf
  have hbound : (∫v : SU2,|response4 s q a b c d v|)≤(xs.map Prod.snd).sum:=by
    simp_rw [he]
    exact wL1_function_sum s q xs hc hb
  simp only [xs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hbound
  have hs2 : s≤s^2:=by nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hs1)]
  have hroot : Real.sqrt s≤s:=by nlinarith only [Real.sq_sqrt hs.le,Real.sqrt_nonneg s,hs2]
  have hlast:=mul_le_mul_of_nonneg_left hroot hs.le
  nlinarith only [hbound,hlast,hs2]


@[fun_prop] lemma continuous_flow (a : Frame) : Continuous (flow a):=by
  apply continuous_induced_rng.mpr
  change Continuous (fun t : ℝ=>matrix (Real.cos t • (1:ℍ)+Real.sin t • generator a))
  exact continuous_matrix.comp (by fun_prop)

lemma flow_add (a : Frame) (t u : ℝ) : flow a (t+u)=flow a t*flow a u:=by
  apply Subtype.ext
  rw [←matrix_quaternion,←matrix_quaternion,quaternion_mul]
  congr 1
  simp only [quaternion_flow,Real.cos_add,Real.sin_add,add_mul,mul_add,
    smul_mul_assoc,mul_smul_comm,one_mul,mul_one,generator_sq]
  module

private lemma derivative_at_flow (a : Frame) (f g : SU2→ℝ)
    (h0 : ∀v,HasDerivAt (fun t : ℝ=>f (flow a t*v)) (g v) 0) (v : SU2) (t : ℝ) :
    HasDerivAt (fun r : ℝ=>f (flow a r*v)) (g (flow a t*v)) t:=by
  have hi : HasDerivAt (fun r : ℝ=>f (flow a r*(flow a t*v))) (g (flow a t*v)) (t-t):=by
    simpa only [sub_self] using h0 (flow a t*v)
  have h:=HasDerivAt.comp (h:=fun r : ℝ=>r-t) t hi (by simpa only [id_eq] using (hasDerivAt_id t).sub_const t)
  have he (r : ℝ) : flow a (r-t)*(flow a t*v)=flow a r*v:=by
    rw [←mul_assoc,←flow_add,sub_add_cancel]
  simpa only [sub_self,one_mul,mul_one,Function.comp_def,he] using h

lemma hasDerivAt_response1_flow (s : ℝ) (q : ℍ) (a b : Frame) (v : SU2) :
    HasDerivAt (fun t : ℝ=>response1 s q a (flow b t*v)) (response2 s q a b v) 0:=by
  have hd : DifferentiableAt ℝ (fun t : ℝ=>response1 s q a (flow b t*v)) 0:=by
    simp_rw [response1_eq]
    exact ((hasDerivAt_rho_flow s b q v).mul (hasDerivAt_mark_flow s a.1 b q v)).differentiableAt
  exact hd.hasDerivAt

lemma hasDerivAt_response2_flow (s : ℝ) (q : ℍ) (a b c : Frame) (v : SU2) :
    HasDerivAt (fun t : ℝ=>response2 s q a b (flow c t*v)) (response3 s q a b c v) 0:=by
  have hd : DifferentiableAt ℝ (fun t : ℝ=>response2 s q a b (flow c t*v)) 0:=by
    simp_rw [response2_eq]
    exact ((hasDerivAt_rho_flow s c q v).mul
      (((hasDerivAt_mark_flow s a.1 c q v).mul (hasDerivAt_mark_flow s b.1 c q v)).add
        (hasDerivAt_mark_flow s (a.1*b.1) c q v))).differentiableAt
  exact hd.hasDerivAt

lemma hasDerivAt_response3_flow (s : ℝ) (q : ℍ) (a b c d : Frame) (v : SU2) :
    HasDerivAt (fun t : ℝ=>response3 s q a b c (flow d t*v)) (response4 s q a b c d v) 0:=by
  have hd : DifferentiableAt ℝ (fun t : ℝ=>response3 s q a b c (flow d t*v)) 0:=by
    simp_rw [response3_eq]
    have h1:=hasDerivAt_mark_flow s a.1 d q v
    have h2:=hasDerivAt_mark_flow s b.1 d q v
    have h3:=hasDerivAt_mark_flow s c.1 d q v
    have h12:=hasDerivAt_mark_flow s (a.1*b.1) d q v
    have h13:=hasDerivAt_mark_flow s (a.1*c.1) d q v
    have h23:=hasDerivAt_mark_flow s (b.1*c.1) d q v
    have h123:=hasDerivAt_mark_flow s (a.1*b.1*c.1) d q v
    have hp:=((((h1.mul h2).mul h3).add (h12.mul h3)).add (h13.mul h2)).add (h1.mul h23) |>.add h123
    exact ((hasDerivAt_rho_flow s d q v).mul hp).differentiableAt
  exact hd.hasDerivAt

@[fun_prop] lemma continuous_response1 (s : ℝ) (a : Frame) :
    Continuous (fun p : ℍ×SU2=>response1 s p.1 a p.2):=by
  simp_rw [response1_eq]
  have hρ : Continuous (fun p : ℍ×SU2=>rho s p.1 p.2):=
    continuous_rho.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  apply hρ.mul
  unfold mark pairing
  fun_prop

@[fun_prop] lemma continuous_response2 (s : ℝ) (a b : Frame) :
    Continuous (fun p : ℍ×SU2=>response2 s p.1 a b p.2):=by
  simp_rw [response2_eq]
  have hρ : Continuous (fun p : ℍ×SU2=>rho s p.1 p.2):=
    continuous_rho.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  apply hρ.mul
  unfold mark pairing
  fun_prop

@[fun_prop] lemma continuous_response3 (s : ℝ) (a b c : Frame) :
    Continuous (fun p : ℍ×SU2=>response3 s p.1 a b c p.2):=by
  simp_rw [response3_eq]
  have hρ : Continuous (fun p : ℍ×SU2=>rho s p.1 p.2):=
    continuous_rho.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  apply hρ.mul
  unfold mark pairing
  fun_prop

@[fun_prop] lemma continuous_response4 (s : ℝ) (a b c d : Frame) :
    Continuous (fun p : ℍ×SU2=>response4 s p.1 a b c d p.2):=by
  simp_rw [response4_eq]
  have hρ : Continuous (fun p : ℍ×SU2=>rho s p.1 p.2):=
    continuous_rho.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  apply hρ.mul
  unfold mark pairing
  fun_prop


section CompactMixtures
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- A single output factor of the existing normalized SU(2) kernel, with its actual centre. -/
def centerKernel (s : ℝ) (Q : C(X,ℍ)) : WilsonKernelTransport.Kernel (X:=X) (volume : Measure SU2) where
  density:=⟨fun p=>rho s (Q p.2) p.1,continuous_rho.comp
    ((continuous_const.prodMk (Q.continuous.comp continuous_snd)).prodMk continuous_fst)⟩
  positive:=fun p=>rho_pos s (Q p.2) p.1
  normalized:=fun x=>integral_rho s (Q x)

lemma outputDerivative_integral (a : Frame) (A : C(X,ℝ)) (Q : C(X,ℍ))
    (F G : ℍ→SU2→ℝ) (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G))
    (hD : ∀q v,HasDerivAt (fun t : ℝ=>F q (flow a t*v)) (G q v) 0) (v : SU2) :
    outputDerivative a (fun w=>∫x,A x*F (Q x) w ∂μ) v=∫x,A x*G (Q x) v ∂μ:=by
  let f (t : ℝ) (x : X):=A x*F (Q x) (flow a t*v)
  let rate (t : ℝ) (x : X):=A x*G (Q x) (flow a t*v)
  have hc : Continuous (fun z : ℝ×X=>(Q z.2,flow a z.1*v)):=by fun_prop
  have hf : Continuous f.uncurry:=(A.continuous.comp continuous_snd).mul (hF.comp hc)
  have hg : Continuous rate.uncurry:=(A.continuous.comp continuous_snd).mul (hG.comp hc)
  have hd (t : ℝ) (x : X) : HasDerivAt (fun r=>f r x) (rate t x) t:=
    (derivative_at_flow a (F (Q x)) (G (Q x)) (hD (Q x)) v t).const_mul (A x)
  have h:=Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous μ f rate hf hg hd 0
  simpa only [outputDerivative,f,rate,flow_zero,one_mul] using h.deriv

variable [SecondCountableTopology X]

omit [SecondCountableTopology X] in
/-- Differentiating the signed generated density commutes with the actual normalized integration. -/
theorem mixture_response4 (s : ℝ) (A : C(X,ℝ)) (Q : C(X,ℍ)) (a b c d : Frame) (v : SU2) :
    outputDerivative d (outputDerivative c (outputDerivative b (outputDerivative a
      (fun w=>∫x,A x*rho s (Q x) w ∂μ)))) v=
      ∫x,A x*response4 s (Q x) a b c d v ∂μ:=by
  have h1 : outputDerivative a (fun w=>∫x,A x*rho s (Q x) w ∂μ)=
      (fun w=>∫x,A x*response1 s (Q x) a w ∂μ):=by
    funext w
    apply outputDerivative_integral μ a A Q (fun q w=>rho s q w) (fun q w=>response1 s q a w)
    · exact continuous_rho.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
    · exact continuous_response1 s a
    · intro q v
      simpa only [response1_eq] using hasDerivAt_rho_flow s a q v
  rw [h1]
  have h2 : outputDerivative b (fun w=>∫x,A x*response1 s (Q x) a w ∂μ)=
      (fun w=>∫x,A x*response2 s (Q x) a b w ∂μ):=by
    funext w
    exact outputDerivative_integral μ b A Q (fun q v=>response1 s q a v) (fun q v=>response2 s q a b v) (continuous_response1 s a) (continuous_response2 s a b)
      (fun q v=>hasDerivAt_response1_flow s q a b v) w
  rw [h2]
  have h3 : outputDerivative c (fun w=>∫x,A x*response2 s (Q x) a b w ∂μ)=
      (fun w=>∫x,A x*response3 s (Q x) a b c w ∂μ):=by
    funext w
    exact outputDerivative_integral μ c A Q (fun q v=>response2 s q a b v) (fun q v=>response3 s q a b c v) (continuous_response2 s a b) (continuous_response3 s a b c)
      (fun q v=>hasDerivAt_response2_flow s q a b c v) w
  rw [h3]
  exact outputDerivative_integral μ d A Q (fun q v=>response3 s q a b c v) (fun q v=>response4 s q a b c d v) (continuous_response3 s a b c) (continuous_response4 s a b c d)
    (fun q v=>hasDerivAt_response3_flow s q a b c d v) v

omit [Nonempty X] in
private lemma integral_mixture_L1 (A : C(X,ℝ)) (Q : C(X,ℍ)) (F : ℍ→SU2→ℝ)
    (hF : Continuous (Function.uncurry F)) {B : ℝ}
    (hB : ∀x,(∫v : SU2,|F (Q x) v|)≤B) :
    (∫v : SU2,|∫x,A x*F (Q x) v ∂μ|)≤B*∫x,|A x| ∂μ:=by
  have hc : Continuous (fun z : SU2×X=>A z.2*F (Q z.2) z.1):=
    (A.continuous.comp continuous_snd).mul (hF.comp ((Q.continuous.comp continuous_snd).prodMk continuous_fst))
  have hci : Integrable (fun z : SU2×X=>|A z.2*F (Q z.2) z.1|) (volume.prod μ):=
    hc.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ho : Continuous (fun v : SU2=>∫x,A x*F (Q x) v ∂μ):=by
    have h:=continuous_parametric_integral_of_continuous (μ:=μ)
      (f:=fun v : SU2=>fun x : X=>A x*F (Q x) v) hc (s:=Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using h
  have ha : Continuous (fun v : SU2=>∫x,|A x*F (Q x) v| ∂μ):=by
    have h:=continuous_parametric_integral_of_continuous (μ:=μ)
      (f:=fun v : SU2=>fun x : X=>|A x*F (Q x) v|) hc.abs (s:=Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using h
  calc
    _≤∫v : SU2,∫x,|A x*F (Q x) v| ∂μ:=by
      apply integral_mono (ci ho.abs) (ci ha)
      intro v
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f:=fun x=>A x*F (Q x) v) (μ:=μ)
    _=∫x,(∫v : SU2,|A x*F (Q x) v|) ∂μ:=integral_integral_swap hci
    _=∫x,|A x| *(∫v : SU2,|F (Q x) v|) ∂μ:=by simp_rw [abs_mul,integral_const_mul]
    _≤∫x,|A x| *B ∂μ:=by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ (fun x=>mul_nonneg (abs_nonneg _) (integral_nonneg (fun _=>abs_nonneg _)))
      · exact (A.continuous.abs.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact ae_of_all _ (fun x=>mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _))
    _=B*∫x,|A x| ∂μ:=by rw [integral_mul_const];ring

/-- The finite input measure is not normalized or replaced. -/
theorem mixture_response4_L1 {s : ℝ} (hs : 1≤s) (A : C(X,ℝ)) (Q : C(X,ℍ))
    (hQ : ∀x,‖Q x‖≤1) (a b c d : Frame) :
    (∫v : SU2,|outputDerivative d (outputDerivative c (outputDerivative b (outputDerivative a
      (fun w=>∫x,A x*rho s (Q x) w ∂μ)))) v|)≤17*s^2*(∫x,|A x| ∂μ):=by
  simp_rw [mixture_response4]
  exact integral_mixture_L1 μ A Q (fun q v=>response4 s q a b c d v) (continuous_response4 s a b c d)
    (fun x=>response4_l1 hs (Q x) (hQ x) a b c d)

/-- Restricting the input measure to a bad region leaves its actual mass on the right. -/
theorem finite_measure_response4_L1 {s : ℝ} (hs : 1≤s) (Q : C(X,ℍ))
    (hQ : ∀x,‖Q x‖≤1) (a b c d : Frame) :
    (∫v : SU2,|outputDerivative d (outputDerivative c (outputDerivative b (outputDerivative a
      (fun w=>∫x,rho s (Q x) w ∂μ)))) v|)≤17*s^2*μ.real Set.univ:=by
  have h:=mixture_response4_L1 μ hs 1 Q hQ a b c d
  simpa only [ContinuousMap.one_apply,one_mul,abs_one,integral_const,smul_eq_mul,mul_one] using h

variable [IsProbabilityMeasure μ]

omit [SecondCountableTopology X] in
/-- The same derivative identity for the existing weighted-state generated density. -/
theorem generated_response4 (s : ℝ) (A : C(X,ℝ)) (Q : C(X,ℍ)) (a b c d : Frame) (v : SU2) :
    outputDerivative d (outputDerivative c (outputDerivative b (outputDerivative a
      (WilsonKernelTransport.generated μ volume (centerKernel s Q) A)))) v=
      ∫x,A x*response4 s (Q x) a b c d v ∂μ:=
  mixture_response4 μ s A Q a b c d v

/-- A signed insertion is differentiated only at the last output kernel. -/
theorem generated_response4_L1 {s : ℝ} (hs : 1≤s) (A : C(X,ℝ)) (Q : C(X,ℍ))
    (hQ : ∀x,‖Q x‖≤1) (a b c d : Frame) :
    (∫v : SU2,|outputDerivative d (outputDerivative c (outputDerivative b (outputDerivative a
      (WilsonKernelTransport.generated μ volume (centerKernel s Q) A)))) v|)≤
      17*s^2*(∫x,|A x| ∂μ):=by
  exact mixture_response4_L1 μ hs A Q hQ a b c d

end CompactMixtures


section KernelContraction
variable {X Y : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The unchanged normalized kernel never increases the total variation of a continuous signed density. -/
theorem kernel_L1_contraction (K : WilsonKernelTransport.Kernel (X:=X) ν) (A : C(X,ℝ)) :
    (∫y,|WilsonKernelTransport.generated μ ν K A y| ∂ν)≤∫x,|A x| ∂μ:=by
  have hp (y : Y) : |WilsonKernelTransport.generated μ ν K A y|≤
      WilsonKernelTransport.generated μ ν K |A| y:=by
    change |∫x,A x*K.density (y,x) ∂μ|≤∫x,|A x| *K.density (y,x) ∂μ
    have h:=norm_integral_le_integral_norm (f:=fun x=>A x*K.density (y,x)) (μ:=μ)
    simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos (K.positive _)] using h
  have h:=integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun ν (WilsonKernelTransport.generated μ ν K A).continuous.abs)
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun ν (WilsonKernelTransport.generated μ ν K |A|).continuous) hp
  exact h.trans_eq (WilsonKernelTransport.partition_generated μ ν K |A|)

end KernelContraction

open SU2WilsonAveragedBlock StrongCouplingCrossing WilsonDyadicGeometry

/-- All finite actual averaged-block chains carry the signed L1 budget with constant one. -/
theorem chain_L1_contraction (n : ℕ) (s : ℝ) : ∀j (A : C(Field (scaleIndex n j),ℝ)),
    (∫V,|SU2WilsonAveragedChain.density n s j A V|)≤∫U,|A U|:=by
  intro j
  induction j with
  | zero=>intro A;exact le_rfl
  | succ j ih=>
    intro A
    exact (ih (coarseDensity (scaleIndex n j) s A)).trans
      (kernel_L1_contraction volume volume (kernel (scaleIndex n j) s) A)

/-- The actual ordered-path mean, at every volume, satisfies the output smoothing estimate. -/
theorem actual_mean_response4_L1 {s : ℝ} (hs : 1≤s) (n : ℕ)
    (A : C(Field (doubleIndex n),ℝ)) (l : Link 4 n) (a b c d : Frame) :
    (∫v : SU2,|outputDerivative d (outputDerivative c (outputDerivative b (outputDerivative a
      (WilsonKernelTransport.generated volume volume
        (centerKernel s ⟨fun U=>SU2WilsonAveragedPaths.mean U l,SU2WilsonAveragedPaths.continuous_mean l⟩) A)))) v|)≤
      17*s^2*(∫U,|A U|):=by
  apply generated_response4_L1 volume hs A _ _ a b c d
  intro U
  exact SU2WilsonAveragedPaths.norm_mean_le U l


/-- The centre kernel is exactly the one-link marginal of the full product kernel. -/
theorem actual_kernel_link_integral (n : ℕ) (s : ℝ) (U : Field (doubleIndex n))
    (l : Link 4 n) (f : C(SU2,ℝ)) :
    (∫V : Field n,density n s (V,U)*f (V l))=
      ∫v : SU2,rho s (SU2WilsonAveragedPaths.mean U l) v*f v:=by
  classical
  let g (i : Link 4 n) (v : SU2):=rho s (SU2WilsonAveragedPaths.mean U i) v*(if i=l then f v else 1)
  have he (V : Field n) : (∏i : Link 4 n,g i (V i))=density n s (V,U)*f (V l):=by
    simp only [g,Finset.prod_mul_distrib,density,ContinuousMap.coe_mk]
    simp only [Fintype.prod_ite_eq']
  simp_rw [←he]
  rw [volume_pi,integral_fintype_prod_eq_prod (μ:=fun _ : Link 4 n=>(volume : Measure SU2))]
  have hi (i : Link 4 n) : (∫v : SU2,g i v)=
      if i=l then (∫v : SU2,rho s (SU2WilsonAveragedPaths.mean U l) v*f v) else 1:=by
    by_cases h : i=l
    · subst i;simp only [g,ite_true]
    · simp only [g,h,ite_false,mul_one,integral_rho]
  simp_rw [hi]
  exact Fintype.prod_ite_eq' l _

/-- Last-step one-link C4 smoothing after any finite actual prefix has no depth multiplier. -/
theorem chain_response4_thermal_L1 {β₀ β : ℝ} (hβ₀ : 1≤β₀) (hβ : β₀/2≤β)
    (n j : ℕ) (A : C(Field (scaleIndex (doubleIndex n) j),ℝ)) (l : Link 4 n) (a b c d : Frame) :
    (∫v : SU2,|outputDerivative d (outputDerivative c (outputDerivative b (outputDerivative a
      (WilsonKernelTransport.generated volume volume
        (centerKernel (4*β₀) ⟨fun U=>SU2WilsonAveragedPaths.mean U l,SU2WilsonAveragedPaths.continuous_mean l⟩)
        (SU2WilsonAveragedChain.density (doubleIndex n) (4*β₀) j A))))) v|)≤
      1088*β^2*(∫U,|A U|):=by
  have hs : 1≤4*β₀:=by linarith only [hβ₀]
  have hh:=actual_mean_response4_L1 hs n (SU2WilsonAveragedChain.density (doubleIndex n) (4*β₀) j A) l a b c d
  have ht:=chain_L1_contraction (doubleIndex n) (4*β₀) j A
  have hβp : 0<β:=by linarith only [hβ₀,hβ]
  have hsβ : 4*β₀≤8*β:=by linarith only [hβ]
  have hb : 17*(4*β₀)^2≤1088*β^2:=by nlinarith only [sq_le_sq₀ (by linarith only [hβ₀] : 0≤4*β₀) (by positivity : 0≤8*β) |>.mpr hsβ]
  exact hh.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans
    (mul_le_mul_of_nonneg_right hb (integral_nonneg (fun _=>abs_nonneg _))))


/-- Exact output Fisher identity for the normalized Haar kernel. -/
theorem fisher_identity (s : ℝ) (q : ℍ) (a : Frame) :
    (∫v : SU2,response1 s q a v^2/rho s q v)=s*(∫v : SU2,pairing v q*rho s q v):=by
  have he (v : SU2) : response1 s q a v^2/rho s q v=score s a q v^2*rho s q v:=by
    rw [response1_eq,mark_generator]
    field_simp [(rho_pos s q v).ne']
  simp_rw [he]
  have h:=ward_score_power a q s 0
  simp only [zero_add,pow_zero,Nat.cast_one,one_mul,mul_one] at h
  simp_rw [sub_mul,mul_assoc] at h
  rw [integral_sub (ci (by fun_prop)) (ci (by fun_prop)),integral_const_mul] at h
  exact sub_eq_zero.mp h

/-- No nonzero-centre hypothesis is required for output Fisher control. -/
theorem fisher_le {s : ℝ} (hs : 0≤s) (q : ℍ) (a : Frame) :
    (∫v : SU2,response1 s q a v^2/rho s q v)≤s*‖q‖:=by
  rw [fisher_identity]
  have h:=integral_mono (ci_weighted s q _ (by unfold pairing;fun_prop)) (ci_weighted s q _ continuous_const)
    (fun v=>mul_le_mul_of_nonneg_right (abs_le.mp (abs_pairing_le v q)).2 (rho_pos s q v).le)
  rw [integral_const_mul,integral_rho,mul_one] at h
  exact mul_le_mul_of_nonneg_left h hs

end Mettapedia.QuantumTheory.YangMills.WilsonKernelOutputResponse
