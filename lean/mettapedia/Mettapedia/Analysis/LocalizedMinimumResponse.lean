/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.LocalConvexity
import Mettapedia.Analysis.ParametricMinimum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Local response and exact values of affine-source minima

Weighted Hessian coercivity controls the summed displacement caused by a
localized force. The bound uses a column sum of spatial weights, rather
than the ambient number of coordinates. A separate norm estimate gives
continuity of stationary minimizing families.

The conditional infimum is identified only with a witnessed minimum.
Its affine-source derivative retains the complete moving-minimum value;
no derivative of the minimizing field is assumed. Two witnessed minima
also compare values using only the perturbation at those two fields.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Finset Set Filter
open scoped Classical Topology ContDiff

namespace Mettapedia.ProbabilityTheory.LocalConvexity
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]


lemma mass_le_of_weighted_force (s c : ι→ℝ) (A : ι→E) {γ : ℝ}
    (hγ : 0<γ) (hs : ∀i,0≤s i)
    (hforce : γ*mass (scale s A)≤∑i,c i*(s i)^2*‖A i‖) :
    γ^2*mass (scale s A)≤∑i,(c i*s i)^2 := by
  have hy (i : ι) : 2*γ*(c i*(s i)^2*‖A i‖)≤
      γ^2*(s i*‖A i‖)^2+(c i*s i)^2 := by
    nlinarith only [sq_nonneg (γ*s i*‖A i‖-c i*s i)]
  have hy' := sum_le_sum (fun i (_ : i∈(univ : Finset ι))=>hy i)
  simp only [sum_add_distrib,←mul_sum] at hy'
  have hm : mass (scale s A)=∑i,(s i*‖A i‖)^2 := by
    simp only [mass,scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hs _)]
  rw [←hm] at hy'
  have hh:=mul_le_mul_of_nonneg_left hforce (show 0≤2*γ by positivity)
  nlinarith only [hh,hy']

lemma coordinate_le_of_weighted_force (s c : ι→ℝ) (A : ι→E) {γ : ℝ}
    (hγ : 0<γ) (hs : ∀i,0≤s i) (hc : ∀i,0≤c i) (o : ι) (hself : s o=1)
    (hforce : γ*mass (scale s A)≤∑i,c i*(s i)^2*‖A i‖) :
    γ*‖A o‖≤∑i,c i*s i := by
  have hm:=mass_le_of_weighted_force s c A hγ hs hforce
  have hlocal : ‖A o‖^2≤mass (scale s A) := by
    have h:=single_le_sum (fun i (_ : i∈(univ : Finset ι))=>sq_nonneg ‖scale s A i‖) (mem_univ o)
    simpa only [mass,scale,hself,one_smul] using h
  have hsum : (∑i,(c i*s i)^2)≤(∑i,c i*s i)^2 :=
    sum_sq_le_sq_sum_of_nonneg (fun i _=>mul_nonneg (hc i) (hs i))
  have hh:=(mul_le_mul_of_nonneg_left hlocal (sq_nonneg γ)).trans (hm.trans hsum)
  apply (sq_le_sq₀ (mul_nonneg hγ.le (norm_nonneg _))
    (sum_nonneg (fun i _=>mul_nonneg (hc i) (hs i)))).mp
  simpa only [mul_pow] using hh

lemma sum_norm_le_of_weighted_force (s : ι→ι→ℝ) (c : ι→ℝ) (A : ι→E)
    {γ W : ℝ} (hγ : 0<γ) (hs : ∀o i,0≤s o i) (hc : ∀i,0≤c i)
    (hself : ∀o,s o o=1) (hcol : ∀i,(∑o,s o i)≤W)
    (hforce : ∀o,γ*mass (scale (s o) A)≤∑i,c i*(s o i)^2*‖A i‖) :
    (∑o,‖A o‖)≤(W/γ)*(∑i,c i) := by
  have h (o : ι):=coordinate_le_of_weighted_force (s o) c A hγ (hs o) hc o (hself o) (hforce o)
  have hh:=sum_le_sum (fun o (_ : o∈(univ : Finset ι))=>h o)
  rw [←mul_sum,sum_comm] at hh
  have hu : (∑i,∑o,c i*s o i)≤W*(∑i,c i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left (hcol i) (hc i)).trans_eq (mul_comm _ _)
  have hf:=hh.trans hu
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hγ).mpr
  convert hf using 1
  ring


lemma norm_response_le (V W : (ι→E)→ℝ) (b c : ι→E) {γ L : ℝ}
    (hγ : 0<γ) (hL : 0≤L) (hV : ContDiff ℝ 2 V)
    (hgap : ∀B A,γ*mass A≤fderiv ℝ (fderiv ℝ V) B A A)
    (hb : fderiv ℝ V b=0) (hc : fderiv ℝ W c=0)
    (hforce : |fderiv ℝ V c (c-b)-fderiv ℝ W c (c-b)|≤L*‖c-b‖) :
    ‖c-b‖≤L/γ := by
  let A:=c-b
  have hscale (a : ι→E) : scale (fun _ : ι=>(1:ℝ)) a=a := by ext i;simp [scale]
  have hg:=weighted_gradient_lower_from V (fun _ : ι=>1) b A
    (fun _ _=>hV.contDiffAt) (fun t ht=>by simpa only [one_pow,hscale] using hgap (b+t • A) A)
  have he : b+A=c:=by dsimp only [A];abel
  rw [he,hb] at hg
  simp only [one_pow,hscale,_root_.zero_apply,sub_zero] at hg
  rw [hc] at hforce
  simp only [_root_.zero_apply,sub_zero] at hforce
  have hh:=(mul_le_mul_of_nonneg_left (norm_sq_le_mass A) hγ.le).trans
    (hg.trans ((le_abs_self _).trans hforce))
  by_cases hz : A=0
  · simpa only [show c-b=A from rfl,hz,norm_zero] using div_nonneg hL hγ.le
  · have hn : 0<‖A‖:=norm_pos_iff.mpr hz
    apply (le_div_iff₀ hγ).mpr
    change ‖A‖*γ≤L
    apply (mul_le_mul_iff_right₀ hn).mp
    nlinarith only [hh]

end Mettapedia.ProbabilityTheory.LocalConvexity

namespace Mettapedia.Analysis.ParametricMinimum
variable {Ω : Type*}

def value (K : Set Ω) (H : Ω→ℝ) : ℝ:=⨅x : K,H x.val
lemma value_eq (K : Set Ω) (H : Ω→ℝ) (b : Ω) (hb : b∈K) (hmin : IsMinOn H K b) :
    value K H=H b:=hmin.iInf_eq hb
lemma value_congr (K : Set Ω) (H G : Ω→ℝ) (heq : ∀x∈K,H x=G x) :
    value K H=value K G:=iInf_congr (fun x : K=>heq x.val x.property)
def sourceCost (K : Set Ω) (H F : Ω→ℝ) : ℝ:=value K H-value K (fun x=>H x-F x)
lemma hasDerivWithinAt_value (V F : Ω→ℝ) (K : Set Ω) (b : ℝ→Ω)
    (I : Set ℝ) (t : ℝ) (ht : t∈I) (hb : ∀u∈I,b u∈K)
    (hmin : ∀u∈I,IsMinOn (fun z=>V z-u*F z) K (b u))
    (hF : ContinuousWithinAt (fun u=>F (b u)) I t) :
    HasDerivWithinAt (fun u=>value K (fun z=>V z-u*F z)) (-F (b t)) I t := by
  apply (hasDerivWithinAt_minimum V F K b I t ht hb hmin hF).congr_of_mem _ ht
  intro u hu
  exact value_eq K _ (b u) (hb u hu) (hmin u hu)

lemma value_sub_le_of_minima (K : Set Ω) (H G : Ω→ℝ) (b c : Ω) {C : ℝ}
    (hb : b∈K) (hc : c∈K) (hminb : IsMinOn H K b) (hminc : IsMinOn G K c)
    (hbcost : |H b-G b|≤C) (hccost : |H c-G c|≤C) :
    |value K H-value K G|≤C := by
  rw [value_eq K H b hb hminb,value_eq K G c hc hminc]
  have h1 : H b≤H c:=hminb hc
  have h2 : G c≤G b:=hminc hb
  have h3:=abs_le.mp hbcost
  have h4:=abs_le.mp hccost
  exact abs_le.mpr ⟨by linarith only [h2,h3.1],by linarith only [h1,h4.2]⟩

end Mettapedia.Analysis.ParametricMinimum
