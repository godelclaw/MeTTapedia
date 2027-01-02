/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCycleResponse
import Mettapedia.QuantumTheory.YangMills.WilsonFlatGaussianSources
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSmallFieldHessian
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalProjection
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Curved cycle responses and actual conditional coordinates

The second derivative through a genuine SU(2) curve is its ordered second
cycle response plus the first score applied to the curve's left-frame
acceleration. No flatness, stationarity or commutation is assumed. The
quaternion acceleration retains all coordinate contacts.

After quadratic cycle extraction, a summed third-response budget K and
cycle radius rho give, for ordered words of length at most ell and
rho = ell * theta,

`theta^2 * |(f o W(x+t*v))''(0)| <=
  (1 + rho * exp(2*norm x)) * T * norm v^2`,

provided `rho^3*K <= T` and the stated regularity and cycle hypotheses
hold. The supplied signed-forest reconstruction gives the corresponding
physical-link bound. The actual rooted Haar chart is identified exactly
with these exponential-letter maps, with projection norms at most one.

For a fixed chart radius r and support exponent a > 0, the explicit price
`1 + 16*exp(2*r)*(2 + 4/a^2)` absorbs the polynomial cycle length across
one support-weight margin. The existing spatial interaction seminorm is
used, with the same Steiner-tree length. A local response family satisfying
the proved pointwise bounds pays a beta*gamma/8 contact allowance when
its Taylor budget R obeys `8*C*R <= gamma*p^2` and `theta^2*beta = p^2`.

These are the second-response and coordinate-contact parts of the
regular dictionary. Actual generated interaction budgets, local fillings
and dependency supports, third and fourth physical-response dictionaries,
score variance, sourced regional normalizers and bad-sector reconstruction
are separate obligations. No nonlinear generated-law preservation or
positive unconditioned marginal reserve is inferred.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Filter
open scoped Classical Quaternion InnerProductSpace Topology ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonCycleSecondResponse
open SU2WilsonBlockPilot SU2WilsonCoordinates WilsonCycleResponse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def cycleAxis (i : ι) (k : Fin 3) : ι→Vector :=
  Pi.single i (EuclideanSpace.basisFun (Fin 3) ℝ k)

private lemma expand_cycle_direction (A : ι→Vector) :
    (∑i,∑k : Fin 3,(A i k) • cycleAxis i k)=A := by
  ext j k
  simp [cycleAxis,EuclideanSpace.basisFun_apply,Pi.single_apply]

private lemma score_coordinates (f : (ι→SU2)→ℝ) (U : ι→SU2) (A : ι→Vector) :
    score f U A=∑i,∑k : Fin 3,(A i k)*score f U (cycleAxis i k) := by
  change (fderiv ℝ (pullback f U) 0) A=_
  conv_lhs => rw [←expand_cycle_direction A]
  simp only [map_sum,map_smul,smul_eq_mul,score]

omit [DecidableEq ι] in
lemma hasDerivAt_groupCurve (f : (ι→SU2)→ℝ) (U : ℝ→ι→SU2)
    (t : ℝ) (q : ι→ℍ)
    (hU : ∀i,HasDerivAt (fun u=>quaternion (U u i)) (q i) t)
    (hf : DifferentiableAt ℝ (pullback f (U t)) 0) :
    HasDerivAt (fun u=>f (U u))
      (score f (U t) (fun i=>vectorL (q i*quaternion ((U t i)⁻¹)))) t := by
  have hh:=(hasFDerivAt_groupMap f U t
    (fun i=>ContinuousLinearMap.toSpanSingleton ℝ (q i)) (fun i=>(hU i).hasFDerivAt) hf).hasDerivAt
  convert hh using 1
  simp only [ContinuousLinearMap.comp_apply,score]
  congr 1
  funext i
  simp

def velocity (U : ℝ→ι→SU2) (t : ℝ) : ι→Vector :=
  fun i=>vectorL (deriv (fun u=>quaternion (U u i)) t*quaternion ((U t i)⁻¹))

def acceleration (U : ℝ→ι→SU2) (t : ℝ) : ι→Vector :=
  fun i=>vectorL (deriv (deriv (fun u=>quaternion (U u i))) t*quaternion ((U t i)⁻¹))

private lemma vector_mul_star_self (q : ℍ) : vectorL (q*star q)=0 := by
  ext i
  fin_cases i <;> simp [vectorL,Quaternion.imI_mul,Quaternion.imJ_mul,
    Quaternion.imK_mul,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star,Quaternion.re_star] <;> ring

omit [Fintype ι] [DecidableEq ι] in
lemma hasDerivAt_velocity (U : ℝ→ι→SU2)
    (hU : ∀i,ContDiff ℝ 2 (fun t=>quaternion (U t i))) (t : ℝ) :
    HasDerivAt (velocity U) (acceleration U t) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have hq:=((hU i).differentiable (by norm_num) t).hasDerivAt
  have hqq:=((hU i).differentiable_deriv_two t).hasDerivAt
  have hh:=vectorCLM.hasFDerivAt.comp_hasDerivAt t (hqq.mul hq.star)
  simpa only [velocity,acceleration,SU2WilsonAveragedLinearization.quaternion_inv_star,ContinuousLinearMap.comp_apply,
    vectorCLM_apply,map_add,vector_mul_star_self,add_zero,Function.comp_def,Pi.mul_apply] using hh

private lemma second_coordinates (f : (ι→SU2)→ℝ) (U : ι→SU2) (A B : ι→Vector)
    (hd : ∀P,DifferentiableAt ℝ (pullback (fun V=>score f V P) U) 0) :
    second f U A B=∑i,∑k : Fin 3,(B i k)*second f U A (cycleAxis i k) := by
  have he : (fun V=>score f V B)=(fun V=>∑i,∑k : Fin 3,(B i k)*score f V (cycleAxis i k)):=
    funext (fun V=>score_coordinates f V B)
  rw [second,he,score_fun_sum]
  · apply sum_congr rfl
    intro i _
    rw [score_fun_sum]
    · apply sum_congr rfl
      intro k _
      exact score_fun_smul _ _ _ _ (hd _)
    · intro k
      exact (hd _).const_mul _
  · intro i
    change DifferentiableAt ℝ (fun y : ι→Vector=>∑k : Fin 3,
      (B i k)*score f (fun j=>expChart (y j)*U j) (cycleAxis i k)) 0
    exact DifferentiableAt.fun_sum (fun k _=>(hd (cycleAxis i k)).const_mul (B i k))

/-- Differentiating a moving score retains its differentiated direction. -/
lemma hasDerivAt_moving_score (f : (ι→SU2)→ℝ) (U : ℝ→ι→SU2)
    (A : ℝ→ι→Vector) (A' : ι→Vector) (t : ℝ) (q : ι→ℍ)
    (hU : ∀i,HasDerivAt (fun u=>quaternion (U u i)) (q i) t)
    (hA : HasDerivAt A A' t)
    (hd : ∀P,DifferentiableAt ℝ (pullback (fun V=>score f V P) (U t)) 0) :
    HasDerivAt (fun u=>score f (U u) (A u))
      (second f (U t) (fun i=>vectorL (q i*quaternion ((U t i)⁻¹))) (A t)+
        score f (U t) A') t := by
  let B : ι→Vector:=fun i=>vectorL (q i*quaternion ((U t i)⁻¹))
  have hc (i : ι) (k : Fin 3) : HasDerivAt (fun u=>A u i k) (A' i k) t := by
    have hh:=((EuclideanSpace.proj k).comp (ContinuousLinearMap.proj i)).hasFDerivAt.comp_hasDerivAt t hA
    exact hh
  have hs (i : ι) (k : Fin 3) :
      HasDerivAt (fun u=>score f (U u) (cycleAxis i k)) (second f (U t) B (cycleAxis i k)) t :=
    hasDerivAt_groupCurve (fun V=>score f V (cycleAxis i k)) U t q hU (hd _)
  have hh:=HasDerivAt.fun_sum (u:=univ) (fun i _=>HasDerivAt.fun_sum (u:=univ) (fun k _=>(hc i k).mul (hs i k)))
  have he : (fun u=>score f (U u) (A u))=(fun u=>∑i,∑k : Fin 3,(A u i k)*score f (U u) (cycleAxis i k)):=
    funext (fun u=>score_coordinates f (U u) (A u))
  rw [he]
  convert! hh using 1
  rw [score_coordinates,second_coordinates f (U t) B (A t) hd]
  simp_rw [sum_add_distrib]
  ring

/-- The genuine second derivative, including the nonlinear acceleration contact. -/
lemma hasDerivAt_deriv_groupCurve (f : (ι→SU2)→ℝ) (U : ℝ→ι→SU2)
    (hU : ∀i,ContDiff ℝ 2 (fun t=>quaternion (U t i)))
    (hf : ∀t,DifferentiableAt ℝ (pullback f (U t)) 0)
    (hd : ∀P,DifferentiableAt ℝ (pullback (fun V=>score f V P) (U 0)) 0) :
    HasDerivAt (deriv (fun t=>f (U t)))
      (second f (U 0) (velocity U 0) (velocity U 0)+score f (U 0) (acceleration U 0)) 0 := by
  have he : deriv (fun t=>f (U t))=(fun t=>score f (U t) (velocity U t)) := by
    funext t
    exact (hasDerivAt_groupCurve f U t _
      (fun i=>((hU i).differentiable (by norm_num) t).hasDerivAt) (hf t)).deriv
  rw [he]
  exact hasDerivAt_moving_score f U (velocity U) (acceleration U 0) 0 _
    (fun i=>((hU i).differentiable (by norm_num) 0).hasDerivAt)
    (hasDerivAt_velocity U hU 0) hd

lemma abs_second_le (f : (ι→SU2)→ℝ) (U : ι→SU2) (A B : ι→Vector)
    {C D K : ℝ} (hC : 0<C) (hD : 0<D)
    (hA : ∀i,‖A i‖≤C) (hB : ∀i,‖B i‖≤D)
    (hd : ∀P,DifferentiableAt ℝ (pullback (fun V=>score f V P) U) 0)
    (hbound : ∀P Q : ι×ι→Vector,(∀v,‖P v‖≤1)→(∀v,‖Q v‖≤1)→
      (∑v : ι×ι,|second f U (Pi.single v.2 (P v)) (Pi.single v.1 (Q v))|)≤K) :
    |second f U A B|≤C*D*K := by
  let a : ι→Vector:=C⁻¹ • A
  let b : ι→Vector:=D⁻¹ • B
  have ha (i : ι) : ‖a i‖≤1 := by
    simp only [a,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hC]
    exact (inv_mul_le_one₀ hC).mpr (hA i)
  have hb (i : ι) : ‖b i‖≤1 := by
    simp only [b,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hD]
    exact (inv_mul_le_one₀ hD).mpr (hB i)
  have hAe : A=C • a := by simp [a,smul_smul,hC.ne']
  have hBe : B=D • b := by simp [b,smul_smul,hD.ne']
  have he : |second f U a b|≤K := by
    rw [second_sum_directions f U a b (fun i=>hd _)]
    calc
      _≤∑k,∑j,|second f U (Pi.single j (a j)) (Pi.single k (b k))| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun k _=>abs_sum_le_sum_abs _ _))
      _=∑v : ι×ι,|second f U (Pi.single v.2 (a v.2)) (Pi.single v.1 (b v.1))| := by
        rw [Fintype.sum_prod_type]
      _≤K:=hbound (fun v=>a v.2) (fun v=>b v.1) (fun v=>ha _) (fun v=>hb _)
  rw [hAe,hBe,second_smul_left,second_smul_right f U a b D (hd b),abs_mul,
    abs_of_pos hC,abs_mul,abs_of_pos hD]
  calc
    C*(D*|second f U a b|)=(C*D)*|second f U a b|:=by ring
    _≤C*D*K:=mul_le_mul_of_nonneg_left he (mul_nonneg hC.le hD.le)

omit [DecidableEq ι] in
lemma norm_velocity_le (U : ℝ→ι→SU2) {C : ℝ} (hC : 0≤C) (t : ℝ)
    (hq : ∀i,‖deriv (fun u=>quaternion (U u i)) t‖≤C) :
    ‖velocity U t‖≤C := by
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  exact (norm_vector_leftFrame _ _).trans (hq i)

omit [DecidableEq ι] in
lemma norm_acceleration_le (U : ℝ→ι→SU2) {C : ℝ} (hC : 0≤C) (t : ℝ)
    (hq : ∀i,‖deriv (deriv (fun u=>quaternion (U u i))) t‖≤C) :
    ‖acceleration U t‖≤C := by
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  exact (norm_vector_leftFrame _ _).trans (hq i)

lemma deriv2_groupCurve_bound (f : (ι→SU2)→ℝ) (U : ℝ→ι→SU2)
    (hU : ∀i,ContDiff ℝ 2 (fun t=>quaternion (U t i)))
    (hf : ∀t,DifferentiableAt ℝ (pullback f (U t)) 0)
    (hd : ∀P,DifferentiableAt ℝ (pullback (fun V=>score f V P) (U 0)) 0)
    {C D K1 K2 : ℝ} (hC : 0<C) (hD : 0<D) (hK1 : 0≤K1)
    (hq : ∀i,‖deriv (fun u=>quaternion (U u i)) 0‖≤C)
    (hqq : ∀i,‖deriv (deriv (fun u=>quaternion (U u i))) 0‖≤D)
    (hs : ∀B : ι→Vector,(∀i,‖B i‖≤1)→
      (∑i,|score f (U 0) (Pi.single i (B i))|)≤K1)
    (hss : ∀P Q : ι×ι→Vector,(∀v,‖P v‖≤1)→(∀v,‖Q v‖≤1)→
      (∑v : ι×ι,|second f (U 0) (Pi.single v.2 (P v)) (Pi.single v.1 (Q v))|)≤K2) :
    |deriv (deriv (fun t=>f (U t))) 0|≤C^2*K2+D*K1 := by
  rw [(hasDerivAt_deriv_groupCurve f U hU hf hd).deriv]
  have hv:=norm_velocity_le U hC.le 0 hq
  have ha:=norm_acceleration_le U hD.le 0 hqq
  have h1 : |score f (U 0) (acceleration U 0)|≤D*K1 := by
    have hh:=ContinuousLinearMap.le_opNorm (fderiv ℝ (pullback f (U 0)) 0) (acceleration U 0)
    exact (hh.trans (mul_le_mul (norm_fderiv_pullback_le f _ hK1 hs) ha
      (norm_nonneg _) hK1)).trans_eq (mul_comm _ _)
  have h2:=abs_second_le f (U 0) (velocity U 0) (velocity U 0) hC hC
    (fun i=>(norm_le_pi_norm _ i).trans hv) (fun i=>(norm_le_pi_norm _ i).trans hv) hd hss
  exact (abs_add_le _ _).trans (by nlinarith only [h1,h2])

section Lines
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma deriv2_line_eq (f : E→ℍ) (hf : ContDiff ℝ 2 f) (x v : E) :
    deriv (deriv (fun t : ℝ=>f (x+t • v))) 0=
      iteratedFDeriv ℝ 2 f x (fun _=>v) := by
  let L : ℝ→L[ℝ] E:=ContinuousLinearMap.toSpanSingleton ℝ v
  let g : E→ℍ:=fun y=>f (x+y)
  have hg : ContDiff ℝ 2 g:=hf.comp (contDiff_const.add contDiff_id)
  have hh:=L.iteratedFDeriv_comp_right hg (0:ℝ) (i:=2) (by norm_num)
  have he : (fun t : ℝ=>f (x+t • v))=g ∘ L:=rfl
  calc
    _=iteratedDeriv 2 (g ∘ L) 0 :=by rw [iteratedDeriv_succ,iteratedDeriv_one,he]
    _=iteratedFDeriv ℝ 2 (g ∘ L) 0 (fun _=>1):=iteratedDeriv_eq_iteratedFDeriv
    _=_:=by
      rw [hh]
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,L,
        ContinuousLinearMap.toSpanSingleton_apply,one_smul,g,iteratedFDeriv_comp_add_left',
        map_zero,add_zero]

private lemma norm_deriv2_line_le (f : E→ℍ) (hf : ContDiff ℝ 2 f) (x v : E) :
    ‖deriv (deriv (fun t : ℝ=>f (x+t • v))) 0‖≤‖iteratedFDeriv ℝ 2 f x‖*‖v‖^2 := by
  rw [deriv2_line_eq f hf x v]
  simpa only [Fin.prod_univ_two,pow_two] using
    (iteratedFDeriv ℝ 2 f x).le_opNorm (fun _=>v)

end Lines

/-- Second-response transport at an arbitrary exponential-coordinate base. -/
theorem wordMap_second_chart_taylor_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (ι→SU2)→ℝ)
    (s : ι→List ((E→L[ℝ] Vector)×SU2)) (x v : E) (A : ι→Vector)
    {ell theta ρ K T : ℝ} (hell : 0<ell) (htheta : 0<theta) (hrho : ρ=ell*theta)
    (hK : 0≤K) (hT : ρ^3*K≤T) (hA : ∀i,‖A i‖≤ρ)
    (hlen : ∀i,((s i).length:ℝ)≤ell) (hs : ∀i,∀a∈s i,‖a.1‖≤1)
    (hbase : (fun i=>groupWord (s i) x)=flow A 1 1)
    (hinv : ∀g U,f (fun i=>g*U i*g⁻¹)=f U)
    (hzero : ∀P Q,second f 1 P Q=0)
    (hf : ∀U,DifferentiableAt ℝ (pullback f U) 0)
    (hd : ∀U P,DifferentiableAt ℝ (pullback (fun V=>score f V P) U) 0)
    (hdd : ∀t∈Set.Icc (0:ℝ) 1,∀P Q,
      DifferentiableAt ℝ (pullback (fun V=>second f V P Q) (flow A t 1)) 0)
    (M : ℝ→ι→ι→ι→ℝ)
    (hM : ∀t∈Set.Icc (0:ℝ) 1,∀i j k (a b c : Vector),‖a‖≤1→‖b‖≤1→‖c‖≤1→
      |third f (flow A t 1) (Pi.single j a) (Pi.single k b) (Pi.single i c)|≤M t i k j)
    (hsum : ∀t∈Set.Icc (0:ℝ) 1,(∑i,∑k,∑j,M t i k j)≤K) :
    theta^2*|deriv (deriv (fun t : ℝ=>f (fun i=>groupWord (s i) (x+t • v)))) 0|≤
      (1+ρ*Real.exp (2*‖x‖))*T*‖v‖^2 := by
  by_cases hv : v=0
  · simp only [hv,smul_zero,add_zero,deriv_const',deriv_const,abs_zero,mul_zero,
      norm_zero,zero_pow (by decide : 2≠0),le_refl]
  have hρ : 0<ρ:=by rw [hrho];exact mul_pos hell htheta
  have hscore : ∀B : ι→Vector,(∀i,‖B i‖≤1)→
      (∑i,|score f (fun i=>groupWord (s i) x) (Pi.single i (B i))|)≤ρ^2*K := by
    intro B hB
    rw [hbase]
    exact sum_score_le_radius_sq f A B hρ hK hA hB hinv (hf _) hzero
      (fun t ht P=>hd _ P) hdd M hM hsum
  have hsecond : ∀P Q : ι×ι→Vector,(∀v,‖P v‖≤1)→(∀v,‖Q v‖≤1)→
      (∑v : ι×ι,|second f (fun i=>groupWord (s i) x)
        (Pi.single v.2 (P v)) (Pi.single v.1 (Q v))|)≤ρ*K := by
    intro P Q hP hQ
    rw [hbase]
    exact sum_second_le_radius f A P Q hρ hK hA hP hQ hzero hdd M hM hsum
  have hvp : 0<‖v‖:=norm_pos_iff.mpr hv
  have hl (t : ℝ) : HasDerivAt (fun u : ℝ=>x+u • v) v t :=by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hq1 (i : ι) : ‖deriv (fun t : ℝ=>quaternion (groupWord (s i) (x+t • v))) 0‖≤ell*‖v‖ := by
    have hh:=(((contDiff_quaternion_groupWord (s i)).differentiable (by simp) (x+(0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt
      (0:ℝ) (hl (0:ℝ))).deriv
    simp only [zero_smul,add_zero,Function.comp_def] at hh
    rw [hh]
    exact ((fderiv ℝ (fun y=>quaternion (groupWord (s i) y)) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((norm_fderiv_groupWord_le (s i) (hs i) x).trans (hlen i)) (norm_nonneg _))
  have hq2 (i : ι) :
      ‖deriv (deriv (fun t : ℝ=>quaternion (groupWord (s i) (x+t • v)))) 0‖≤
        (ell*Real.exp ‖x‖)^2*‖v‖^2 := by
    have hh:=(norm_deriv2_line_le (fun y=>quaternion (groupWord (s i) y))
      ((contDiff_quaternion_groupWord (s i)).of_le (by simp)) x v).trans
      (mul_le_mul_of_nonneg_right (norm_iteratedFDeriv_groupWord (s i) (hs i) x 2) (sq_nonneg ‖v‖))
    exact hh.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hlen i) (Real.exp_nonneg _)) 2)
      (sq_nonneg ‖v‖))
  have hh:=deriv2_groupCurve_bound f (fun t i=>groupWord (s i) (x+t • v))
    (fun i=>((contDiff_quaternion_groupWord (s i)).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))).of_le (by simp))
    (fun t=>hf _) (by simpa only [zero_smul,add_zero] using hd (fun i=>groupWord (s i) x))
    (mul_pos hell hvp) (by positivity) (mul_nonneg (sq_nonneg ρ) hK)
    hq1 hq2
    (by simpa only [zero_smul,add_zero] using hscore)
    (by simpa only [zero_smul,add_zero] using hsecond)
  calc
    _≤theta^2*((ell*‖v‖)^2*(ρ*K)+(ell*Real.exp ‖x‖)^2*‖v‖^2*(ρ^2*K)) :=
      mul_le_mul_of_nonneg_left hh (sq_nonneg theta)
    _=(1+ρ*Real.exp (2*‖x‖))*(ρ^3*K)*‖v‖^2:=by
      rw [hrho,show Real.exp (2*‖x‖)=(Real.exp ‖x‖)^2 from by rw [two_mul,Real.exp_add,pow_two]]
      ring
    _≤(1+ρ*Real.exp (2*‖x‖))*T*‖v‖^2:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (by positivity)) (sq_nonneg _)

/-- The zero-base specialization has coordinate-contact price `1 + rho`. -/
theorem wordMap_second_taylor_le (f : (ι→SU2)→ℝ)
    (s : ι→List ((ℝ→L[ℝ] Vector)×SU2)) (A : ι→Vector)
    {ell theta ρ K T : ℝ} (hell : 0<ell) (htheta : 0<theta) (hrho : ρ=ell*theta)
    (hK : 0≤K) (hT : ρ^3*K≤T) (hA : ∀i,‖A i‖≤ρ)
    (hlen : ∀i,((s i).length:ℝ)≤ell) (hs : ∀i,∀a∈s i,‖a.1‖≤1)
    (hbase : (fun i=>groupWord (s i) 0)=flow A 1 1)
    (hinv : ∀g U,f (fun i=>g*U i*g⁻¹)=f U)
    (hzero : ∀P Q,second f 1 P Q=0)
    (hf : ∀U,DifferentiableAt ℝ (pullback f U) 0)
    (hd : ∀U P,DifferentiableAt ℝ (pullback (fun V=>score f V P) U) 0)
    (hdd : ∀t∈Set.Icc (0:ℝ) 1,∀P Q,
      DifferentiableAt ℝ (pullback (fun V=>second f V P Q) (flow A t 1)) 0)
    (M : ℝ→ι→ι→ι→ℝ)
    (hM : ∀t∈Set.Icc (0:ℝ) 1,∀i j k (a b c : Vector),‖a‖≤1→‖b‖≤1→‖c‖≤1→
      |third f (flow A t 1) (Pi.single j a) (Pi.single k b) (Pi.single i c)|≤M t i k j)
    (hsum : ∀t∈Set.Icc (0:ℝ) 1,(∑i,∑k,∑j,M t i k j)≤K) :
    theta^2*|deriv (deriv (fun t=>f (fun i=>groupWord (s i) t))) 0|≤(1+ρ)*T := by
  simpa only [smul_eq_mul,mul_one,zero_add,norm_zero,mul_zero,Real.exp_zero,
    norm_one,one_pow] using wordMap_second_chart_taylor_le f s (0:ℝ) 1 A hell htheta
      hrho hK hT hA hlen hs hbase hinv hzero hf hd hdd M hM hsum

private lemma deriv2_comp_scale (f : ℝ→ℝ) (c : ℝ) :
    deriv (deriv (fun t=>f (c*t))) 0=c^2*deriv (deriv f) 0 := by
  have he : deriv (fun t=>f (c*t))=(fun t=>c*deriv f (c*t)) := by
    funext t
    exact deriv_comp_mul_left c f t
  rw [he,deriv_const_mul_field,deriv_comp_mul_left]
  simp only [mul_zero,smul_eq_mul]
  ring

namespace ForestCoordinates
open WilsonCycleResponse.ForestCoordinates
open SU2WilsonAveragedRooted WilsonBlockGauge
variable {V I : Type*} (D : Forest V (I × Bool)) [Fintype I] [DecidableEq I]

theorem second_response_le
    (hs : ∀i,D.source (i,true)=D.target (i,false))
    (ht : ∀i,D.target (i,true)=D.source (i,false))
    (r : (I→SU2)→ℝ) (hinv : ∀g U,r (gaugeAct D g U)=r U) (U : I→SU2)
    (L : I→ℝ→L[ℝ] Vector) (hL : ∀i,‖L i‖≤1)
    (A : Cycle D→Vector) {ell theta ρ K T : ℝ}
    (hell : 0<ell) (htheta : 0<theta) (hrho : ρ=ell*theta)
    (hK : 0≤K) (hT : ρ^3*K≤T) (hA : ∀i,‖A i‖≤ρ)
    (hlen : ∀i : Cycle D,((D.height (D.source (i.val,false))+1+
      D.height (D.target (i.val,false)) : ℕ) : ℝ)≤ell)
    (hbase : cycles D U=flow A 1 1)
    (hzero : ∀P Q,second (cycleFunction D r) 1 P Q=0)
    (hf : ∀W,DifferentiableAt ℝ (pullback (cycleFunction D r) W) 0)
    (hd : ∀W P,DifferentiableAt ℝ (pullback (fun V=>score (cycleFunction D r) V P) W) 0)
    (hdd : ∀t∈Set.Icc (0:ℝ) 1,∀P Q,DifferentiableAt ℝ
      (pullback (fun V=>second (cycleFunction D r) V P Q) (flow A t 1)) 0)
    (M : ℝ→Cycle D→Cycle D→Cycle D→ℝ)
    (hM : ∀t∈Set.Icc (0:ℝ) 1,∀i j k (a b c : Vector),‖a‖≤1→‖b‖≤1→‖c‖≤1→
      |third (cycleFunction D r) (flow A t 1)
        (Pi.single j a) (Pi.single k b) (Pi.single i c)|≤M t i k j)
    (hsum : ∀t∈Set.Icc (0:ℝ) 1,(∑i,∑k,∑j,M t i k j)≤K) :
    theta^2*|deriv (deriv (fun t=>r (fun i=>expChart (L i t)*U i))) 0|≤(1+ρ)*T := by
  let a : I→(ℝ→L[ℝ] Vector)×SU2:=fun i=>(L i,U i)
  have he : (fun y=>r (fun i=>expChart (L i y)*U i))=
      (fun y=>cycleFunction D r (fun i : Cycle D=>groupWord (cycleLetters D a i.val) y)) := by
    funext y
    have h:=reconstruct D hs ht r hinv (fun i=>expChart (L i y)*U i)
    rw [←h]
    congr 1
    funext i
    exact (eval_cycleLetters D a i.val y).symm
  rw [he]
  have hh:=wordMap_second_taylor_le (cycleFunction D r)
    (fun i : Cycle D=>cycleLetters D a i.val) A hell htheta hrho hK hT hA
    (fun i=>by simpa only [length_cycleLetters] using hlen i)
    (fun i=>norm_cycleLetters_le D a hL i.val) (by
      funext i
      rw [eval_cycleLetters]
      simpa only [map_zero,expChart_zero,one_mul,a,cycles] using congrFun hbase i)
    (cycleFunction_adjinv D r hinv) hzero hf hd hdd M hM hsum
  exact hh

/-- Exact signed-forest reconstruction retains the nonzero coordinate base. -/
theorem second_chart_response_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hs : ∀i,D.source (i,true)=D.target (i,false))
    (ht : ∀i,D.target (i,true)=D.source (i,false))
    (r : (I→SU2)→ℝ) (hinv : ∀g U,r (gaugeAct D g U)=r U) (U : I→SU2)
    (L : I→E→L[ℝ] Vector) (hL : ∀i,‖L i‖≤1) (x v : E)
    (A : Cycle D→Vector) {ell theta ρ K T : ℝ}
    (hell : 0<ell) (htheta : 0<theta) (hrho : ρ=ell*theta)
    (hK : 0≤K) (hT : ρ^3*K≤T) (hA : ∀i,‖A i‖≤ρ)
    (hlen : ∀i : Cycle D,((D.height (D.source (i.val,false))+1+
      D.height (D.target (i.val,false)) : ℕ) : ℝ)≤ell)
    (hbase : cycles D (fun i=>expChart (L i x)*U i)=flow A 1 1)
    (hzero : ∀P Q,second (cycleFunction D r) 1 P Q=0)
    (hf : ∀W,DifferentiableAt ℝ (pullback (cycleFunction D r) W) 0)
    (hd : ∀W P,DifferentiableAt ℝ (pullback (fun V=>score (cycleFunction D r) V P) W) 0)
    (hdd : ∀t∈Set.Icc (0:ℝ) 1,∀P Q,DifferentiableAt ℝ
      (pullback (fun V=>second (cycleFunction D r) V P Q) (flow A t 1)) 0)
    (M : ℝ→Cycle D→Cycle D→Cycle D→ℝ)
    (hM : ∀t∈Set.Icc (0:ℝ) 1,∀i j k (a b c : Vector),‖a‖≤1→‖b‖≤1→‖c‖≤1→
      |third (cycleFunction D r) (flow A t 1)
        (Pi.single j a) (Pi.single k b) (Pi.single i c)|≤M t i k j)
    (hsum : ∀t∈Set.Icc (0:ℝ) 1,(∑i,∑k,∑j,M t i k j)≤K) :
    theta^2*|deriv (deriv (fun t : ℝ=>r (fun i=>expChart (L i (x+t • v))*U i))) 0|≤
      (1+ρ*Real.exp (2*‖x‖))*T*‖v‖^2 := by
  let a : I→(E→L[ℝ] Vector)×SU2:=fun i=>(L i,U i)
  have he : (fun y=>r (fun i=>expChart (L i y)*U i))=
      (fun y=>cycleFunction D r (fun i : Cycle D=>groupWord (cycleLetters D a i.val) y)) := by
    funext y
    have h:=reconstruct D hs ht r hinv (fun i=>expChart (L i y)*U i)
    rw [←h]
    refine congrArg (cycleFunction D r) ?_
    funext i
    exact (eval_cycleLetters D a i.val y).symm
  simp_rw [show ∀y,r (fun i=>expChart (L i y)*U i)=
    cycleFunction D r (fun i : Cycle D=>groupWord (cycleLetters D a i.val) y) from congrFun he]
  have hh:=wordMap_second_chart_taylor_le (cycleFunction D r)
    (fun i : Cycle D=>cycleLetters D a i.val) x v A hell htheta hrho hK hT hA
    (fun i=>by simpa only [length_cycleLetters] using hlen i)
    (fun i=>norm_cycleLetters_le D a hL i.val) (by
      funext i
      rw [eval_cycleLetters]
      exact congrFun hbase i)
    (cycleFunction_adjinv D r hinv) hzero hf hd hdd M hM hsum
  exact hh

theorem second_response_mass_le
    (hs : ∀i,D.source (i,true)=D.target (i,false))
    (ht : ∀i,D.target (i,true)=D.source (i,false))
    (r : (I→SU2)→ℝ) (hinv : ∀g U,r (gaugeAct D g U)=r U) (U : I→SU2)
    (B : I→Vector)
    (A : Cycle D→Vector) {ell theta ρ K T : ℝ}
    (hell : 0<ell) (htheta : 0<theta) (hrho : ρ=ell*theta)
    (hK : 0≤K) (hT : ρ^3*K≤T) (hA : ∀i,‖A i‖≤ρ)
    (hlen : ∀i : Cycle D,((D.height (D.source (i.val,false))+1+
      D.height (D.target (i.val,false)) : ℕ) : ℝ)≤ell)
    (hbase : cycles D U=flow A 1 1)
    (hzero : ∀P Q,second (cycleFunction D r) 1 P Q=0)
    (hf : ∀W,DifferentiableAt ℝ (pullback (cycleFunction D r) W) 0)
    (hd : ∀W P,DifferentiableAt ℝ (pullback (fun V=>score (cycleFunction D r) V P) W) 0)
    (hdd : ∀t∈Set.Icc (0:ℝ) 1,∀P Q,DifferentiableAt ℝ
      (pullback (fun V=>second (cycleFunction D r) V P Q) (flow A t 1)) 0)
    (M : ℝ→Cycle D→Cycle D→Cycle D→ℝ)
    (hM : ∀t∈Set.Icc (0:ℝ) 1,∀i j k (a b c : Vector),‖a‖≤1→‖b‖≤1→‖c‖≤1→
      |third (cycleFunction D r) (flow A t 1)
        (Pi.single j a) (Pi.single k b) (Pi.single i c)|≤M t i k j)
    (hsum : ∀t∈Set.Icc (0:ℝ) 1,(∑i,∑k,∑j,M t i k j)≤K) :
    theta^2*|deriv (deriv (fun t : ℝ=>r (fun i=>expChart (t • B i)*U i))) 0|≤
      (1+ρ)*T*(∑i,‖B i‖^2) := by
  by_cases hB : B=0
  · simp only [hB,Pi.zero_apply,smul_zero,expChart_zero,one_mul,deriv_const',deriv_const,
      abs_zero,mul_zero,norm_zero,zero_pow (by decide : 2≠0),sum_const_zero,le_refl]
  let c : ℝ:=Real.sqrt (∑i,‖B i‖^2)
  have hmass : 0<∑i,‖B i‖^2 := by
    have he : ∃i,B i≠0 := by
      by_contra hn
      apply hB
      funext i
      exact not_ne_iff.mp (fun hi=>hn ⟨i,hi⟩)
    obtain ⟨i,hi⟩:=he
    exact sum_pos' (fun j _=>sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  have hc : 0<c:=Real.sqrt_pos.mpr hmass
  have hc2 : c^2=∑i,‖B i‖^2:=Real.sq_sqrt hmass.le
  have hBi (i : I) : ‖B i‖≤c := by
    have hh : ‖B i‖^2≤∑j,‖B j‖^2:=single_le_sum (f:=fun j=>‖B j‖^2) (fun j _=>sq_nonneg _) (mem_univ i)
    nlinarith only [hc2,hh,norm_nonneg (B i),hc]
  let L : I→ℝ→L[ℝ] Vector:=fun i=>ContinuousLinearMap.toSpanSingleton ℝ (c⁻¹ • B i)
  have hL (i : I) : ‖L i‖≤1 := by
    apply (L i).opNorm_le_bound zero_le_one
    intro t
    change ‖t • (c⁻¹ • B i)‖≤1*‖t‖
    simp only [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hc,one_mul]
    exact mul_le_of_le_one_right (norm_nonneg t) ((inv_mul_le_one₀ hc).mpr (hBi i))
  have hh:=second_response_le D hs ht r hinv U L hL A hell htheta hrho hK hT hA hlen
    hbase hzero hf hd hdd M hM hsum
  let f : ℝ→ℝ:=fun t=>r (fun i=>expChart (L i t)*U i)
  have he : (fun t : ℝ=>r (fun i=>expChart (t • B i)*U i))=(fun t=>f (c*t)) := by
    funext t
    congr 1
    funext i
    simp only [L,ContinuousLinearMap.toSpanSingleton_apply,smul_smul]
    congr 2
    field_simp
  rw [he,deriv2_comp_scale,abs_mul,abs_of_nonneg (sq_nonneg c)]
  calc
    theta^2*(c^2*|deriv (deriv f) 0|)=c^2*(theta^2*|deriv (deriv f) 0|):=by ring
    _≤c^2*((1+ρ)*T):=mul_le_mul_of_nonneg_left hh (sq_nonneg c)
    _=(1+ρ)*T*(∑i,‖B i‖^2):=by rw [hc2];ring

end ForestCoordinates

section RootedCoordinates
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock
open SU2WilsonAveragedRooted WilsonFlatGaussianSources WilsonFlatKineticElimination
open SU2WilsonAveragedHaarFrames SU2WilsonAveragedHessian WilsonBlockGauge WilsonFlatKineticComparison WilsonConditionalCoercivity

/-- The actual current chart's free-link coordinate projection. It is zero on tree links. -/
def rootCoordinateL (n : ℕ) (e : Link 4 (doubleIndex n)) : Tangent n→L[ℝ] Vector :=
  (ContinuousLinearMap.proj e).comp (rootVectorL n).toContinuousLinearMap

@[simp] lemma rootCoordinateL_apply (n : ℕ) (e : Link 4 (doubleIndex n)) (X : Tangent n) :
    rootCoordinateL n e X=vectorL (rootJet n X e) := rfl

lemma norm_rootCoordinateL_le (n : ℕ) (e : Link 4 (doubleIndex n)) : ‖rootCoordinateL n e‖≤1 := by
  apply (rootCoordinateL n e).opNorm_le_bound zero_le_one
  intro X
  rw [rootCoordinateL_apply,one_mul]
  obtain ⟨s,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  rcases s with (l|l)|j
  all_goals simp only [rootJet,rootedExtension,Equiv.symm_apply_apply]
  · simpa only [vectorL.map_zero,norm_zero] using norm_nonneg X
  · simpa only [vectorL_imaginary] using norm_le_pi_norm X (.inl l)
  · split_ifs
    · simpa only [vectorL.map_zero,norm_zero] using norm_nonneg X
    · simpa only [vectorL_imaginary] using norm_le_pi_norm X (.inr ⟨j,by assumption⟩)

/-- Exact nonlinear identification at every current chart point, not just at its tangent. -/
lemma rootedChart_word_form (n : ℕ) (V : Field n) (X : Tangent n) :
    rootedChart n V X=(fun e=>expChart (rootCoordinateL n e X)*referenceLift V e) := by
  have hh:=(rootVariation_eq n V X (1:ℝ)).symm
  calc
    _=leftVariation (referenceLift V) (rootJet n X) 1:=by simpa only [one_smul] using hh
    _=_:=by
      funext e
      simp only [leftVariation,one_smul,rootCoordinateL_apply]

end RootedCoordinates

/-- Price for the second-response dictionary across one fixed support-weight margin. -/
def chartDictionaryConstant (a r : ℝ) : ℝ:=1+16*Real.exp (2*r)*(2+4/a^2)

lemma chartDictionaryConstant_pos {a : ℝ} (ha : 0<a) (r : ℝ) :
    0<chartDictionaryConstant a r := by
  unfold chartDictionaryConstant
  positivity

lemma chart_price_le_exp {a : ℝ} (ha : 0<a) (r : ℝ) (N : ℕ) :
    1+16*(1+(N:ℝ))^2*Real.exp (2*r)≤chartDictionaryConstant a r*Real.exp (a*N) := by
  have hE : 1≤Real.exp (a*N):=Real.one_le_exp (by positivity)
  have hpow:=Real.pow_div_factorial_le_exp (a*N) (by positivity) 2
  norm_num at hpow
  have hN : (N:ℝ)^2≤(2/a^2)*Real.exp (a*N) := by
    apply le_of_mul_le_mul_left ?_ (sq_pos_of_pos ha)
    have he : a^2*((2/a^2)*Real.exp (a*N))=2*Real.exp (a*N):=by field_simp
    rw [he]
    nlinarith only [hpow]
  have hpoly : (1+(N:ℝ))^2≤(2+4/a^2)*Real.exp (a*N) := by
    calc
      _≤2+2*(N:ℝ)^2:=by nlinarith only [sq_nonneg ((N:ℝ)-1)]
      _≤2*Real.exp (a*N)+2*((2/a^2)*Real.exp (a*N)):=
        add_le_add (by linarith only [hE]) (mul_le_mul_of_nonneg_left hN (by norm_num))
      _=_:=by ring
  calc
    _≤Real.exp (a*N)+(16*Real.exp (2*r))*((2+4/a^2)*Real.exp (a*N)):=by
      have hh:=mul_le_mul_of_nonneg_left hpoly (show 0≤16*Real.exp (2*r) by positivity)
      nlinarith only [hE,hh]
    _=_:=by unfold chartDictionaryConstant;ring

section LocalFamilies
variable {κ X : Type*} [Fintype κ] [Fintype X] [DecidableEq X]

/-- The support row sum prices an actual sum of local second responses.
All summation occurs before taking the ambient link mass. -/
theorem local_response_sum_bound (S : κ→Finset X) (T : κ→ℝ) (B : X→Vector)
    (f : κ→ℝ→ℝ) {theta R : ℝ}
    (hf : ∀i,ContDiffAt ℝ 2 (f i) 0)
    (hlocal : ∀i,theta^2*|deriv (deriv (f i)) 0|≤T i*(∑e∈S i,‖B e‖^2))
    (hrow : ∀e,(∑i,if e∈S i then T i else 0)≤R) :
    theta^2*|deriv (deriv (fun t=>∑i,f i t)) 0|≤R*(∑e,‖B e‖^2) := by
  rw [SU2WilsonAveragedSmallFieldHessian.deriv2_sum f hf]
  calc
    _≤theta^2*(∑i,|deriv (deriv (f i)) 0|):=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (sq_nonneg theta)
    _=∑i,theta^2*|deriv (deriv (f i)) 0|:=mul_sum _ _ _
    _≤∑i,T i*(∑e∈S i,‖B e‖^2):=sum_le_sum (fun i _=>hlocal i)
    _=∑e,(∑i,if e∈S i then T i else 0)*‖B e‖^2:=by
      calc
        _=∑i,∑e,if e∈S i then T i*‖B e‖^2 else 0 := by
          apply sum_congr rfl
          intro i _
          rw [mul_sum]
          simp
        _=∑e,∑i,if e∈S i then T i*‖B e‖^2 else 0:=sum_comm
        _=_:=by
          apply sum_congr rfl
          intro e _
          rw [sum_mul]
          apply sum_congr rfl
          intro i _
          split_ifs <;> simp
    _≤∑e,R*‖B e‖^2:=sum_le_sum (fun e _=>mul_le_mul_of_nonneg_right (hrow e) (sq_nonneg _))
    _=R*(∑e,‖B e‖^2):=(mul_sum _ _ _).symm
open WilsonConditionalProjection.PairedHaar Mettapedia.Combinatorics.PolymerGas
variable [PseudoMetricSpace X]

/-- The second-response and coordinate-contact prices fit the exact
support-weight margin of the cycle Taylor contract. The spatial rate stays fixed. -/
theorem cycle_response_row_bound (T ρ : Finset X→ℝ) (hT : ∀S,0≤T S)
    {a η r : ℝ} (ha : 0<a) (hη : 0≤η)
    (hρ : ∀S,ρ S≤16*(1+(S.card:ℝ))^2) (e : X) :
    (∑S : Finset X,if e∈S then
      Real.exp (a*S.card+η*treeLength S)*(1+ρ S*Real.exp (2*r))*T S else 0)≤
      chartDictionaryConstant a r*spatialInteractionNorm (2*a) (2*η)
        (fun S=>ContinuousMap.const (X→SU2) (T S)) := by
  apply le_trans (b:=chartDictionaryConstant a r*spatialInteractionRow (2*a) (2*η) e
    (fun S=>ContinuousMap.const (X→SU2) (T S))) _
    (mul_le_mul_of_nonneg_left (spatialInteractionRow_le _ _ _ _) (chartDictionaryConstant_pos ha r).le)
  rw [spatialInteractionRow_apply,←sum_filter,mul_sum]
  apply sum_le_sum
  intro S hS
  have hc : ‖ContinuousMap.const (X→SU2) (T S)‖=T S := by
    simp [ContinuousMap.norm_eq_iSup_norm,abs_of_nonneg (hT S)]
  rw [hc]
  have hp : 1+ρ S*Real.exp (2*r)≤
      chartDictionaryConstant a r*Real.exp (a*S.card+η*treeLength S) := by
    calc
      _≤1+16*(1+(S.card:ℝ))^2*Real.exp (2*r):=by
        nlinarith only [mul_le_mul_of_nonneg_right (hρ S) (Real.exp_nonneg (2*r))]
      _≤chartDictionaryConstant a r*Real.exp (a*S.card):=chart_price_le_exp ha r S.card
      _≤_:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (le_add_of_nonneg_right (mul_nonneg hη (treeLength_nonneg S)))) (chartDictionaryConstant_pos ha r).le
  have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (Real.exp_nonneg (a*S.card+η*treeLength S))) (hT S)
  apply hh.trans_eq
  have he : 2*a*(S.card:ℝ)+2*η*treeLength S=
      (a*S.card+η*treeLength S)+(a*S.card+η*treeLength S):=by ring
  rw [he]
  simp only [Real.exp_add]
  ring

/-- The cubic Taylor budget pays the regular contact allowance through the
fixed support and spatial margin. Actual generated budgets and bad sectors are not inferred. -/
theorem cycle_contact_thermal_allowance (T ρ : Finset X→ℝ) (hT : ∀S,0≤T S)
    (B : X→Vector) (f : Finset X→ℝ→ℝ) {theta a η r R β p γ : ℝ}
    (htheta : 0<theta) (ha : 0<a) (hη : 0≤η)
    (hρ0 : ∀S,0≤ρ S) (hρ : ∀S,ρ S≤16*(1+(S.card:ℝ))^2)
    (hscale : theta^2*β=p^2) (hsmall : 8*chartDictionaryConstant a r*R≤γ*p^2)
    (hf : ∀S,ContDiffAt ℝ 2 (f S) 0)
    (hlocal : ∀S,theta^2*|deriv (deriv (f S)) 0|≤
      (1+ρ S*Real.exp (2*r))*T S*(∑e∈S,‖B e‖^2))
    (hnorm : spatialInteractionNorm (2*a) (2*η)
      (fun S=>ContinuousMap.const (X→SU2) (T S))≤R) :
    |deriv (deriv (fun t=>∑S,f S t)) 0|≤(β*γ/8)*(∑e,‖B e‖^2) := by
  have hrow (e : X) : (∑S : Finset X,if e∈S then
      (1+ρ S*Real.exp (2*r))*T S else 0)≤chartDictionaryConstant a r*R := by
    calc
      _≤∑S : Finset X,if e∈S then Real.exp (a*S.card+η*treeLength S)*
          (1+ρ S*Real.exp (2*r))*T S else 0 := by
        apply sum_le_sum
        intro S _
        split_ifs
        · have hw : 1≤Real.exp (a*S.card+η*treeLength S):=Real.one_le_exp (by positivity [treeLength_nonneg S])
          have hp : 0≤(1+ρ S*Real.exp (2*r))*T S:=by positivity [hρ0 S,hT S]
          simpa only [mul_assoc] using le_mul_of_one_le_left hp hw
        · rfl
      _≤chartDictionaryConstant a r*spatialInteractionNorm (2*a) (2*η)
          (fun S=>ContinuousMap.const (X→SU2) (T S)):=cycle_response_row_bound T ρ hT ha hη hρ e
      _≤chartDictionaryConstant a r*R:=mul_le_mul_of_nonneg_left hnorm (chartDictionaryConstant_pos ha r).le
  have hh:=local_response_sum_bound (fun S=>S) (fun S=>(1+ρ S*Real.exp (2*r))*T S)
    B f hf hlocal hrow
  have hm : 0≤∑e,‖B e‖^2:=sum_nonneg (fun e _=>sq_nonneg _)
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos htheta)).mp
  rw [←hscale] at hsmall
  have hs:=mul_le_mul_of_nonneg_right hsmall hm
  nlinarith only [hh,hs]
end LocalFamilies

end Mettapedia.QuantumTheory.YangMills.WilsonCycleSecondResponse
