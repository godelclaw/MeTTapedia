/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarFrames
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Ordered cycle responses and actual SU(2) word maps

Diagonal adjoint invariance forces the first cycle jet to vanish.
After quadratic extraction, pointwise sums of unit-frame third responses
recover the value and all first and second cycle responses with radius
powers three, two and one. The sums precede the configuration supremum;
coincident cycles and ordered commutators are retained.

A first-differential chain rule transports these estimates through actual
SU(2)-valued maps using their quaternion tangents. It differentiates the
logarithm only at the identity, after translating the moving base. Actual
ordered exponential words have derivative envelope
`(length * exp(norm x))^k` when their letter maps have norm at most one.
Undifferentiated unitary factors cost one. Reversed links use the existing
isometric adjoint frame and reverse the list order exactly.

For a cycle radius `rho = ell * theta`, a cubic Taylor budget `T` bounds
`theta * norm(first response)` by `exp(norm x) * T`; `ell` bounds the word
length. This is the first-response part of the cycle-to-link dictionary.
Constructing a support's fundamental cycles and their filling bounds,
proving the actual generated quadratic extraction, higher coordinate
contacts, and chart/sector normalizers remain application obligations.
No nonlinear generated-density preservation is inferred from these bounds.
-/
open Finset
open scoped Quaternion InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Mettapedia.QuantumTheory.YangMills.WilsonCycleResponse
open SU2WilsonBlockPilot SU2WilsonCoordinates

def axisQuaternion (i : Fin 3) : ℍ := imaginary (EuclideanSpace.basisFun (Fin 3) ℝ i)
lemma norm_axisQuaternion (i : Fin 3) : ‖axisQuaternion i‖=1 := by
  simp [axisQuaternion,norm_imaginary]
def axisGroup (i : Fin 3) : SU2 :=⟨matrix (axisQuaternion i),matrix_mem _ (norm_axisQuaternion i)⟩
lemma quaternion_axisGroup (i : Fin 3) : quaternion (axisGroup i)=axisQuaternion i := by
  apply matrix_injective
  rw [matrix_quaternion]
  rfl
@[simp] lemma axisQuaternion_re (i : Fin 3) : (axisQuaternion i).re=0 := rfl
@[simp] lemma axisQuaternion_imI (i : Fin 3) : (axisQuaternion i).imI=if i=2 then 1 else 0 := by
  change (EuclideanSpace.basisFun (Fin 3) ℝ i) 2=_
  simp [EuclideanSpace.basisFun_apply,eq_comm]
@[simp] lemma axisQuaternion_imJ (i : Fin 3) : (axisQuaternion i).imJ=if i=1 then 1 else 0 := by
  change (EuclideanSpace.basisFun (Fin 3) ℝ i) 1=_
  simp [EuclideanSpace.basisFun_apply,eq_comm]
@[simp] lemma axisQuaternion_imK (i : Fin 3) : (axisQuaternion i).imK=if i=0 then 1 else 0 := by
  change (EuclideanSpace.basisFun (Fin 3) ℝ i) 0=_
  simp [EuclideanSpace.basisFun_apply,eq_comm]
@[simp] lemma quaternionHalfTurn_imI (i : Fin 3) (q : ℍ) :
    (quaternionHalfTurn i q).imI=axisSign i 2*q.imI :=rfl
@[simp] lemma quaternionHalfTurn_imJ (i : Fin 3) (q : ℍ) :
    (quaternionHalfTurn i q).imJ=axisSign i 1*q.imJ :=rfl
@[simp] lemma quaternionHalfTurn_imK (i : Fin 3) (q : ℍ) :
    (quaternionHalfTurn i q).imK=axisSign i 0*q.imK :=rfl
lemma axisQuaternion_halfTurn (i : Fin 3) (q : ℍ) :
    axisQuaternion i*q*star (axisQuaternion i)=quaternionHalfTurn i q := by
  fin_cases i <;> apply Quaternion.ext <;>
    norm_num [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,axisSign,Fin.ext_iff]
lemma expChart_halfTurn (i : Fin 3) (a : Vector) :
    expChart (halfTurn i a)=axisGroup i*expChart a*(axisGroup i)⁻¹ := by
  apply quaternion_injective
  rw [quaternion_mul,quaternion_mul,quaternion_axisGroup,quaternion_expChart,quaternion_expChart,
    imaginary_halfTurn,←quaternionHalfTurn_exp]
  have he : quaternion (axisGroup i)⁻¹=star (axisQuaternion i) := by
    rw [quaternion_inv,quaternion_axisGroup,Quaternion.inv_def]
    have hnorm : Quaternion.normSq (axisQuaternion i)=1 := by
      rw [Quaternion.normSq_eq_norm_mul_self,norm_axisQuaternion];norm_num
    simp [hnorm]
  rw [he,axisQuaternion_halfTurn]
lemma expChart_line_add (a : Vector) (s t : ℝ) :
    expChart ((s+t) • a)=expChart (s • a)*expChart (t • a) := by
  apply quaternion_injective
  simp only [quaternion_mul,quaternion_expChart,map_smul,map_add,add_smul]
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂:=ℝ)
    ((Commute.refl (imaginary a)).smul_left s |>.smul_right t)
    (by simp [NormedSpace.expSeries_radius_eq_top]) (by simp [NormedSpace.expSeries_radius_eq_top])

section Cycles
variable {ι : Type*} [Fintype ι]

def pullback (f : (ι→SU2)→ℝ) (U : ι→SU2) (A : ι→Vector) : ℝ :=
  f (fun i=>expChart (A i)*U i)

def score (f : (ι→SU2)→ℝ) (U : ι→SU2) (A : ι→Vector) : ℝ :=
  fderiv ℝ (pullback f U) 0 A

def flow (A : ι→Vector) (t : ℝ) (U : ι→SU2) : ι→SU2 :=
  fun i=>expChart (t • A i)*U i

omit [Fintype ι] in
lemma flow_zero (A : ι→Vector) (U : ι→SU2) : flow A 0 U=U := by
  funext i;simp [flow]
omit [Fintype ι] in
lemma flow_add (A : ι→Vector) (s t : ℝ) (U : ι→SU2) :
    flow A (s+t) U=flow A s (flow A t U) := by
  funext i;simp only [flow,expChart_line_add,mul_assoc]

lemma hasDerivAt_flow (f : (ι→SU2)→ℝ) (A : ι→Vector) (U : ι→SU2)
    (t : ℝ) (hf : DifferentiableAt ℝ (pullback f (flow A t U)) 0) :
    HasDerivAt (fun t=>f (flow A t U)) (score f (flow A t U) A) t := by
  have hline : HasDerivAt (fun s : ℝ=>s • A) A 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const A
  have hf0 : HasFDerivAt (pullback f (flow A t U))
      (fderiv ℝ (pullback f (flow A t U)) 0) ((0:ℝ) • A) := by simpa using hf.hasFDerivAt
  have h0:=hf0.comp_hasDerivAt 0 hline
  have he : (fun s : ℝ=>pullback f (flow A t U) (s • A))=
      (fun s=>f (flow A (s+t) U)) := by
    funext s;rw [flow_add];rfl
  change HasDerivAt (fun s : ℝ=>pullback f (flow A t U) (s • A)) (score f (flow A t U) A) 0 at h0
  rw [he] at h0
  have ht : HasDerivAt (fun s : ℝ=>s-t) 1 t:=(hasDerivAt_id t).sub_const t
  have h0t : HasDerivAt (fun s=>f (flow A (s+t) U)) (score f (flow A t U) A) (t-t) := by simpa only [sub_self] using h0
  have hh:=HasDerivAt.comp (h:=fun s : ℝ=>s-t) t h0t ht
  simpa only [Function.comp_def,sub_add_cancel,mul_one] using hh

omit [Fintype ι] in
lemma pullback_halfTurn (f : (ι→SU2)→ℝ)
    (hinv : ∀g U,f (fun i=>g*U i*g⁻¹)=f U) (i : Fin 3) (A : ι→Vector) :
    pullback f 1 (piHalfTurn i A)=pullback f 1 A := by
  simp only [pullback,piHalfTurn_apply,Pi.one_apply,mul_one,expChart_halfTurn]
  exact hinv _ _

omit [Fintype ι] in
lemma sum_piHalfTurn (A : ι→Vector) : (∑i : Fin 3,piHalfTurn i A)=-A := by
  ext l k
  fin_cases k <;> simp [Fin.sum_univ_three,piHalfTurn_apply,halfTurn_apply,axisSign]

/-- Diagonal SU(2) adjoint invariance kills the first cycle jet.
Differentiability is explicit; no vanishing jet is assumed. -/
theorem first_cycle_jet_zero (f : (ι→SU2)→ℝ)
    (hinv : ∀g U,f (fun i=>g*U i*g⁻¹)=f U)
    (hf : DifferentiableAt ℝ (pullback f 1) 0) :
    fderiv ℝ (pullback f 1) 0=0 := by
  let L:=fderiv ℝ (pullback f 1) 0
  have hL (i : Fin 3) : L.comp (piHalfTurn i).toContinuousLinearMap=L := by
    have h0 : DifferentiableAt ℝ (pullback f 1) (piHalfTurn (ι:=ι) i 0) := by
      simpa only [map_zero] using hf
    have hh:=h0.hasFDerivAt.comp 0 (piHalfTurn (ι:=ι) i).hasFDerivAt
    have he : (pullback f 1) ∘ piHalfTurn (ι:=ι) i=pullback f 1 :=
      funext (pullback_halfTurn f hinv i)
    rw [he] at hh
    simpa only [map_zero] using hh.unique hf.hasFDerivAt
  ext A
  have hi (i : Fin 3) : L (piHalfTurn i A)=L A:=congrArg (fun T : (ι→Vector)→L[ℝ] ℝ=>T A) (hL i)
  have hh : L (∑i : Fin 3,piHalfTurn i A)=3*L A := by simp [hi,Fin.sum_univ_three];ring
  rw [sum_piHalfTurn,map_neg] at hh
  change L A=0
  linarith

/-- Outer directions act last; no symmetry of ordered group responses is asserted. -/
def second (f : (ι→SU2)→ℝ) (U : ι→SU2) (A B : ι→Vector) : ℝ :=
  score (fun V=>score f V B) U A

def third (f : (ι→SU2)→ℝ) (U : ι→SU2) (A B C : ι→Vector) : ℝ :=
  score (fun V=>second f V B C) U A

omit [Fintype ι] in
lemma score_smul_direction (f : (ι→SU2)→ℝ) (U : ι→SU2) (r : ℝ) (A : ι→Vector) :
    score f U (r • A)=r*score f U A := by
  simp only [score,map_smul,smul_eq_mul]

lemma score_fun_smul (f : (ι→SU2)→ℝ) (U : ι→SU2) (r : ℝ) (A : ι→Vector)
    (hf : DifferentiableAt ℝ (pullback f U) 0) :
    score (fun V=>r*f V) U A=r*score f U A := by
  unfold score
  have he : pullback (fun V=>r*f V) U=(fun x=>r*pullback f U x) := rfl
  rw [he,(hf.hasFDerivAt.const_mul r).fderiv]
  rfl

lemma score_fun_sum {κ : Type*} [Fintype κ]
    (f : κ→(ι→SU2)→ℝ) (U : ι→SU2) (A : ι→Vector)
    (hf : ∀i,DifferentiableAt ℝ (pullback (f i) U) 0) :
    score (fun V=>∑i,f i V) U A=∑i,score (f i) U A := by
  unfold score
  have he : pullback (fun V=>∑i,f i V) U=(fun x=>∑i,pullback (f i) U x) := rfl
  rw [he,fderiv_fun_sum (fun i _=>hf i)]
  simp only [_root_.sum_apply]

lemma score_sum_directions [DecidableEq ι] (f : (ι→SU2)→ℝ) (U : ι→SU2) (A : ι→Vector) :
    score f U A=∑i,score f U (Pi.single i (A i)) := by
  have hh:=map_sum (fderiv ℝ (pullback f U) 0) (fun i=>Pi.single i (A i)) univ
  rw [Finset.univ_sum_single] at hh
  simpa only [score] using hh

lemma second_sum_directions [DecidableEq ι] (f : (ι→SU2)→ℝ) (U : ι→SU2) (A B : ι→Vector)
    (hf : ∀i,DifferentiableAt ℝ (pullback (fun V=>score f V (Pi.single i (B i))) U) 0) :
    second f U A B=∑k,∑j,second f U (Pi.single j (A j)) (Pi.single k (B k)) := by
  have he : (fun V=>score f V B)=(fun V=>∑k,score f V (Pi.single k (B k))) :=
    funext (fun V=>score_sum_directions f V B)
  rw [second,he,score_fun_sum _ U A hf]
  apply sum_congr rfl
  intro k _
  exact score_sum_directions _ U A

omit [Fintype ι] in
lemma second_smul_left (f : (ι→SU2)→ℝ) (U : ι→SU2) (A B : ι→Vector) (r : ℝ) :
    second f U (r • A) B=r*second f U A B :=score_smul_direction _ _ _ _

lemma second_smul_right (f : (ι→SU2)→ℝ) (U : ι→SU2) (A B : ι→Vector) (r : ℝ)
    (hf : DifferentiableAt ℝ (pullback (fun V=>score f V B) U) 0) :
    second f U A (r • B)=r*second f U A B := by
  unfold second
  have he : (fun V=>score f V (r • B))=(fun V=>r*score f V B) :=
    funext (fun V=>score_smul_direction f V r B)
  rw [he,score_fun_smul _ U r A hf]

private lemma norm_recover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g g' g'' : ℝ→E) {K : ℝ} (hK : 0≤K) (h0 : g 0=0) (h1 : g' 0=0)
    (hd : ∀t∈Set.Icc (0:ℝ) 1,HasDerivAt g (g' t) t)
    (hdd : ∀t∈Set.Icc (0:ℝ) 1,HasDerivAt g' (g'' t) t)
    (hb : ∀t∈Set.Icc (0:ℝ) 1,‖g'' t‖≤K) : ‖g 1‖≤K := by
  have hb' (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : ‖g' t‖≤K := by
    have hh:=norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs=>(hdd s hs).hasDerivWithinAt)
      (fun s hs=>hb s (Set.Ico_subset_Icc_self hs)) t ht
    rw [h1,sub_zero] at hh
    exact hh.trans (by nlinarith only [ht.2,hK])
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht=>(hd t ht).hasDerivWithinAt)
    (fun t ht=>hb' t (Set.Ico_subset_Icc_self ht))
  simpa only [h0,sub_zero] using hh

private lemma norm_toL1 (x : ι→ℝ) : ‖WithLp.toLp 1 x‖=∑i,|x i| := by
  simp [PiLp.norm_eq_sum (by norm_num : (0:ℝ)<(1:ENNReal).toReal),Real.norm_eq_abs]

private lemma hasDerivAt_toL1 (g g' : ℝ→ι→ℝ) (t : ℝ)
    (hg : ∀i,HasDerivAt (fun t=>g t i) (g' t i) t) :
    HasDerivAt (fun t=>WithLp.toLp 1 (g t)) (WithLp.toLp 1 (g' t)) t := by
  exact (PiLp.continuousLinearEquiv 1 ℝ (fun _ : ι=>ℝ)).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr hg)

/-- The sum over cycle scores is recovered before taking a spatial or
configuration supremum. There is no number-of-cycles loss. -/
theorem sum_score_from_third_flow [DecidableEq ι] (f : (ι→SU2)→ℝ)
    (U : ι→SU2) (A B : ι→Vector) {K : ℝ} (hK : 0≤K)
    (h0 : ∀i,score f U (Pi.single i (B i))=0)
    (h1 : ∀i,second f U A (Pi.single i (B i))=0)
    (hd : ∀t∈Set.Icc (0:ℝ) 1,∀i,
      DifferentiableAt ℝ (pullback (fun V=>score f V (Pi.single i (B i))) (flow A t U)) 0)
    (hdd : ∀t∈Set.Icc (0:ℝ) 1,∀i,
      DifferentiableAt ℝ (pullback (fun V=>second f V A (Pi.single i (B i))) (flow A t U)) 0)
    (hbound : ∀t∈Set.Icc (0:ℝ) 1,∑i,|third f (flow A t U) A A (Pi.single i (B i))|≤K) :
    (∑i,|score f (flow A 1 U) (Pi.single i (B i))|)≤K := by
  let g : ℝ→ι→ℝ:=fun t i=>score f (flow A t U) (Pi.single i (B i))
  let g' : ℝ→ι→ℝ:=fun t i=>second f (flow A t U) A (Pi.single i (B i))
  let g'' : ℝ→ι→ℝ:=fun t i=>third f (flow A t U) A A (Pi.single i (B i))
  have hz : WithLp.toLp 1 (g 0)=0 := by
    ext i
    change score f (flow A 0 U) (Pi.single i (B i))=0
    simpa only [flow_zero] using h0 i
  have hz' : WithLp.toLp 1 (g' 0)=0 := by
    ext i
    change second f (flow A 0 U) A (Pi.single i (B i))=0
    simpa only [flow_zero] using h1 i
  have hh:=norm_recover (fun t=>WithLp.toLp 1 (g t))
    (fun t=>WithLp.toLp 1 (g' t)) (fun t=>WithLp.toLp 1 (g'' t)) hK hz hz'
    (fun t ht=>hasDerivAt_toL1 g g' t (fun i=>hasDerivAt_flow _ A U t (hd t ht i)))
    (fun t ht=>hasDerivAt_toL1 g' g'' t (fun i=>hasDerivAt_flow _ A U t (hdd t ht i)))
    (fun t ht=>by rw [norm_toL1];exact hbound t ht)
  rw [norm_toL1] at hh
  exact hh

private lemma normalized_norm_le {ρ : ℝ} (hρ : 0<ρ) {v : Vector} (hv : ‖v‖≤ρ) :
    ‖ρ⁻¹ • v‖≤1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hρ]
  calc
    _≤ρ⁻¹*ρ:=mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hρ.le)
    _=1:=inv_mul_cancel₀ hρ.ne'

omit [Fintype ι] in
private lemma single_normalized [DecidableEq ι] {ρ : ℝ} (hρ : 0<ρ) (i : ι) (v : Vector) :
    (Pi.single i v : ι→Vector)=ρ • (Pi.single i (ρ⁻¹ • v) : ι→Vector) := by
  ext j
  by_cases hj : j=i
  · subst j
    simp [smul_smul,hρ.ne']
  · simp [hj]

/-- Contracting the first two directions of the ordered third-response
array costs the square of the cycle radius. The sum is pointwise in the
background, before taking a supremum. -/
theorem sum_third_directions_le [DecidableEq ι] (f : (ι→SU2)→ℝ) (U : ι→SU2)
    (A B : ι→Vector) {ρ : ℝ} (hρ : 0<ρ) (hA : ∀i,‖A i‖≤ρ) (hB : ∀i,‖B i‖≤1)
    (M : ι→ι→ι→ℝ)
    (hd : ∀P Q,DifferentiableAt ℝ (pullback (fun V=>second f V P Q) U) 0)
    (hM : ∀i j k (a b c : Vector),‖a‖≤1→‖b‖≤1→‖c‖≤1→
      |third f U (Pi.single j a) (Pi.single k b) (Pi.single i c)|≤M i k j) :
    (∑i,|third f U A A (Pi.single i (B i))|)≤ρ^2*(∑i,∑k,∑j,M i k j) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  let Y : ι→Vector:=Pi.single i (B i)
  let g : (ι→SU2)→ℝ:=fun V=>score f V Y
  have he : third f U A A Y=∑k,∑j,second g U (Pi.single j (A j)) (Pi.single k (A k)) :=
    second_sum_directions g U A A (fun k=>hd (Pi.single k (A k)) Y)
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum (fun k _=>abs_sum_le_sum_abs _ _))
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  have hj:=single_normalized hρ j (A j)
  have hk:=single_normalized hρ k (A k)
  have he' : second g U (Pi.single j (A j)) (Pi.single k (A k))=
      ρ^2*third f U (Pi.single j (ρ⁻¹ • A j)) (Pi.single k (ρ⁻¹ • A k)) Y := by
    rw [hj,hk,second_smul_left,second_smul_right g U _ _ ρ (hd _ Y)]
    dsimp only [g,second,third]
    ring
  rw [he',abs_mul,abs_of_nonneg (sq_nonneg ρ)]
  exact mul_le_mul_of_nonneg_left
    (hM i j k _ _ _ (normalized_norm_le hρ (hA j)) (normalized_norm_le hρ (hA k)) (hB i))
    (sq_nonneg ρ)

/-- Unit-frame third-response bounds recover all first cycle responses
with the radius powers required by a Taylor seminorm. -/
theorem sum_score_le_radius_sq [DecidableEq ι] (f : (ι→SU2)→ℝ)
    (A B : ι→Vector) {ρ K : ℝ} (hρ : 0<ρ) (hK : 0≤K)
    (hA : ∀i,‖A i‖≤ρ) (hB : ∀i,‖B i‖≤1)
    (hinv : ∀g U,f (fun i=>g*U i*g⁻¹)=f U)
    (hf : DifferentiableAt ℝ (pullback f 1) 0)
    (hzero : ∀P Q,second f 1 P Q=0)
    (hd : ∀t∈Set.Icc (0:ℝ) 1,∀P,
      DifferentiableAt ℝ (pullback (fun V=>score f V P) (flow A t 1)) 0)
    (hdd : ∀t∈Set.Icc (0:ℝ) 1,∀P Q,
      DifferentiableAt ℝ (pullback (fun V=>second f V P Q) (flow A t 1)) 0)
    (M : ℝ→ι→ι→ι→ℝ)
    (hM : ∀t∈Set.Icc (0:ℝ) 1,∀i j k (a b c : Vector),‖a‖≤1→‖b‖≤1→‖c‖≤1→
      |third f (flow A t 1) (Pi.single j a) (Pi.single k b) (Pi.single i c)|≤M t i k j)
    (hsum : ∀t∈Set.Icc (0:ℝ) 1,(∑i,∑k,∑j,M t i k j)≤K) :
    (∑i,|score f (flow A 1 1) (Pi.single i (B i))|)≤ρ^2*K := by
  apply sum_score_from_third_flow f 1 A B (mul_nonneg (sq_nonneg ρ) hK)
  · intro i
    simp only [score,first_cycle_jet_zero f hinv hf,_root_.zero_apply]
  · intro i;exact hzero _ _
  · intro t ht i;exact hd t ht _
  · intro t ht i;exact hdd t ht _ _
  · intro t ht
    exact (sum_third_directions_le f _ A B hρ hA hB (M t) (hdd t ht) (hM t ht)).trans
      (mul_le_mul_of_nonneg_left (hsum t ht) (sq_nonneg ρ))

/-- All second cycle responses are recovered together from the ordered
third array, including the diagonal words. Frames may vary with each pair. -/
theorem sum_second_le_radius [DecidableEq ι] (f : (ι→SU2)→ℝ)
    (A : ι→Vector) (B C : ι×ι→Vector) {ρ K : ℝ} (hρ : 0<ρ) (_hK : 0≤K)
    (hA : ∀i,‖A i‖≤ρ) (hB : ∀v,‖B v‖≤1) (hC : ∀v,‖C v‖≤1)
    (hzero : ∀P Q,second f 1 P Q=0)
    (hd : ∀t∈Set.Icc (0:ℝ) 1,∀P Q,
      DifferentiableAt ℝ (pullback (fun V=>second f V P Q) (flow A t 1)) 0)
    (M : ℝ→ι→ι→ι→ℝ)
    (hM : ∀t∈Set.Icc (0:ℝ) 1,∀i j k (a b c : Vector),‖a‖≤1→‖b‖≤1→‖c‖≤1→
      |third f (flow A t 1) (Pi.single j a) (Pi.single k b) (Pi.single i c)|≤M t i k j)
    (hsum : ∀t∈Set.Icc (0:ℝ) 1,(∑i,∑k,∑j,M t i k j)≤K) :
    (∑v : ι×ι,|second f (flow A 1 1) (Pi.single v.2 (B v)) (Pi.single v.1 (C v))|)≤ρ*K := by
  let g : ℝ→ι×ι→ℝ:=fun t v=>second f (flow A t 1) (Pi.single v.2 (B v)) (Pi.single v.1 (C v))
  let g' : ℝ→ι×ι→ℝ:=fun t v=>third f (flow A t 1) A (Pi.single v.2 (B v)) (Pi.single v.1 (C v))
  have hgd t ht : HasDerivAt (fun t=>WithLp.toLp 1 (g t)) (WithLp.toLp 1 (g' t)) t:=
    hasDerivAt_toL1 g g' t (fun v=>hasDerivAt_flow _ A 1 t (hd t ht _ _))
  have hgb (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : ‖WithLp.toLp 1 (g' t)‖≤ρ*K := by
    rw [norm_toL1]
    have hone (v : ι×ι) : |g' t v|≤ρ*(∑j,M t v.1 v.2 j) := by
      unfold g' third
      rw [score_sum_directions]
      apply (abs_sum_le_sum_abs _ _).trans
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      rw [single_normalized hρ j (A j),score_smul_direction,abs_mul,abs_of_pos hρ]
      exact mul_le_mul_of_nonneg_left
        (hM t ht v.1 j v.2 _ _ _ (normalized_norm_le hρ (hA j)) (hB v) (hC v)) hρ.le
    calc
      _≤∑v : ι×ι,ρ*(∑j,M t v.1 v.2 j):=sum_le_sum (fun v _=>hone v)
      _=ρ*(∑i,∑k,∑j,M t i k j) :=by rw [←mul_sum,Fintype.sum_prod_type]
      _≤ρ*K:=mul_le_mul_of_nonneg_left (hsum t ht) hρ.le
  have hz : WithLp.toLp 1 (g 0)=0 := by
    ext v
    change second f (flow A 0 1) _ _=0
    simpa only [flow_zero] using hzero (Pi.single v.2 (B v)) (Pi.single v.1 (C v))
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht=>(hgd t ht).hasDerivWithinAt)
    (fun t ht=>hgb t (Set.Ico_subset_Icc_self ht))
  rw [hz,sub_zero,norm_toL1] at hh
  exact hh

omit [Fintype ι] in
lemma flow_smul (A : ι→Vector) (r t : ℝ) (U : ι→SU2) :
    flow (r • A) t U=flow A (t*r) U := by
  funext i
  simp only [flow,Pi.smul_apply,smul_smul]

/-- Recover the value after removing the vacuum and the first two cycle
jets. This uses third responses only, with no chart inversion. -/
theorem value_le_radius_cube [DecidableEq ι] (f : (ι→SU2)→ℝ)
    (A : ι→Vector) {ρ K : ℝ} (hρ : 0<ρ) (hK : 0≤K) (hA : ∀i,‖A i‖≤ρ)
    (hinv : ∀g U,f (fun i=>g*U i*g⁻¹)=f U) (hzero0 : f 1=0)
    (hzero : ∀P Q,second f 1 P Q=0)
    (hf : ∀t∈Set.Icc (0:ℝ) 1,DifferentiableAt ℝ (pullback f (flow A t 1)) 0)
    (hd : ∀t∈Set.Icc (0:ℝ) 1,∀P,
      DifferentiableAt ℝ (pullback (fun V=>score f V P) (flow A t 1)) 0)
    (hdd : ∀t∈Set.Icc (0:ℝ) 1,∀P Q,
      DifferentiableAt ℝ (pullback (fun V=>second f V P Q) (flow A t 1)) 0)
    (M : ℝ→ι→ι→ι→ℝ)
    (hM : ∀t∈Set.Icc (0:ℝ) 1,∀i j k (a b c : Vector),‖a‖≤1→‖b‖≤1→‖c‖≤1→
      |third f (flow A t 1) (Pi.single j a) (Pi.single k b) (Pi.single i c)|≤M t i k j)
    (hsum : ∀t∈Set.Icc (0:ℝ) 1,(∑i,∑k,∑j,M t i k j)≤K) :
    |f (flow A 1 1)|≤ρ^3*K := by
  let B : ι→Vector:=ρ⁻¹ • A
  have hB : ∀i,‖B i‖≤1:=fun i=>normalized_norm_le hρ (hA i)
  have hAi : A=ρ • B :=by simp only [B,smul_smul,mul_inv_cancel₀ hρ.ne',one_smul]
  have hf0 : DifferentiableAt ℝ (pullback f 1) 0 := by
    simpa only [flow_zero] using hf 0 ⟨le_rfl,zero_le_one⟩
  have hfirst (s : ℝ) (hs : s∈Set.Icc (0:ℝ) 1) :
      (∑i,|score f (flow A s 1) (Pi.single i (B i))|)≤ρ^2*K := by
    have hst (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : t*s∈Set.Icc (0:ℝ) 1 :=
      ⟨mul_nonneg ht.1 hs.1,by nlinarith only [ht.2,hs.2,mul_nonneg (sub_nonneg.mpr ht.2) hs.1]⟩
    have hAs (i : ι) : ‖(s • A) i‖≤ρ := by
      simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
      exact (mul_le_mul_of_nonneg_left (hA i) hs.1).trans (by nlinarith only [hs.2,hρ.le])
    have hh:=sum_score_le_radius_sq f (s • A) B hρ hK hAs hB hinv hf0 hzero
      (fun t ht P=>by rw [flow_smul];exact hd (t*s) (hst t ht) P)
      (fun t ht P Q=>by rw [flow_smul];exact hdd (t*s) (hst t ht) P Q)
      (fun t=>M (t*s))
      (fun t ht=>by rw [flow_smul];exact hM (t*s) (hst t ht))
      (fun t ht=>hsum (t*s) (hst t ht))
    simpa only [flow_smul,one_mul] using hh
  have hb (s : ℝ) (hs : s∈Set.Icc (0:ℝ) 1) : |score f (flow A s 1) A|≤ρ^3*K := by
    have he : score f (flow A s 1) A=ρ*score f (flow A s 1) B := by rw [hAi,score_smul_direction]
    rw [he,abs_mul,abs_of_pos hρ,score_sum_directions]
    calc
      _≤ρ*(∑i,|score f (flow A s 1) (Pi.single i (B i))|):=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hρ.le
      _≤ρ*(ρ^2*K):=mul_le_mul_of_nonneg_left (hfirst s hs) hρ.le
      _=ρ^3*K:=by ring
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht=>(hasDerivAt_flow f A 1 t (hf t ht)).hasDerivWithinAt)
    (fun t ht=>show ‖score f (flow A t 1) A‖≤ρ^3*K from by simpa using hb t (Set.Ico_subset_Icc_self ht))
  simpa only [flow_zero,hzero0,sub_zero,Real.norm_eq_abs] using hh
end Cycles

open Filter Asymptotics
open scoped Topology

/-- The total logarithm is linearly controlled by the quaternion chord.
No inverse-chart smoothness away from the identity is asserted. -/
lemma norm_logChart_le_chord (U : SU2) : ‖logChart U‖≤2*‖quaternion U-1‖ := by
  have ha:=norm_logChart_sq_le_potential U
  have hb:=norm_quaternion_sub_one_sq U
  nlinarith only [ha,hb,norm_nonneg (logChart U),norm_nonneg (quaternion U-1)]

lemma tangent_imaginary_one (u : ℝ→SU2) (v : ℍ) (hu : u 0=1)
    (hq : HasDerivAt (fun t=>quaternion (u t)) v 0) :
    imaginary (vectorL v)=v := by
  have hh:=hq.norm_sq
  have he : (fun t=>‖quaternion (u t)‖^2)=(fun _ : ℝ=>(1:ℝ)) := by
    funext t;simp
  rw [he] at hh
  have hz:=hh.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  have hv : v.re=0 := by
    simpa only [hu,quaternion_one,Quaternion.inner_def,star_one,one_mul,Quaternion.re_one,Quaternion.re_star,
      mul_eq_zero,OfNat.ofNat_ne_zero,false_or] using hz
  rw [imaginary_vectorL]
  apply Quaternion.ext <;> simp [hv]



lemma hasFDerivAt_logChart_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E→SU2) (A : E→L[ℝ] Vector) (x : E) (hu : u x=1)
    (hq : HasFDerivAt (fun y=>quaternion (u y)) (imaginaryL.comp A) x) :
    HasFDerivAt (fun y=>logChart (u y)) A x := by
  have hqO : (fun y=>quaternion (u y)-1)=O[𝓝 x] (fun y=>y-x) := by
    simpa only [hu,quaternion_one] using hq.isBigO_sub
  have hlq : (fun y=>logChart (u y))=O[𝓝 x] (fun y=>quaternion (u y)-1) := by
    apply isBigO_iff.mpr
    exact ⟨2,Eventually.of_forall (fun y=>norm_logChart_le_chord (u y))⟩
  have hlO:=hlq.trans hqO
  have hz : Tendsto (fun y : E=>y-x) (𝓝 x) (𝓝 0) := by
    have hc : Tendsto (fun _ : E=>x) (𝓝 x) (𝓝 x):=tendsto_const_nhds
    simpa only [id_eq,sub_self] using (tendsto_id.sub hc)
  have hlt : Tendsto (fun y=>logChart (u y)) (𝓝 x) (𝓝 0):=hlO.trans_tendsto hz
  have heps : Tendsto (fun y=>1-Real.sinc ‖logChart (u y)‖) (𝓝 x) (𝓝 0) := by
    have hc : Tendsto (fun _ : E=>(1:ℝ)) (𝓝 x) (𝓝 1):=tendsto_const_nhds
    have hh:=hc.sub (Real.continuous_sinc.tendsto 0 |>.comp (by simpa only [norm_zero] using hlt.norm))
    simpa only [Function.comp_def,norm_zero,Real.sinc_zero,sub_self] using hh
  have hepsO : (fun y=>1-Real.sinc ‖logChart (u y)‖)=o[𝓝 x] (fun _=>(1:ℝ)) :=
    (isLittleO_one_iff ℝ).mpr heps
  have hsmall:=hepsO.smul_isBigO hlO
  have hscalar : Tendsto (fun y=>SU2WilsonBlockIntegration.Thermal.scalar (u y)) (𝓝 x) (𝓝 1) := by
    have hr:=(Quaternion.continuous_re.tendsto _).comp hq.continuousAt.tendsto
    simpa only [Function.comp_def,hu,quaternion_one,Quaternion.re_one,scalar_eq_quaternion_re] using hr
  have hgood : ∀ᶠy in 𝓝 x,-1<SU2WilsonBlockIntegration.Thermal.scalar (u y) :=
    hscalar.eventually (eventually_gt_nhds (by norm_num))
  have heq : (fun y=>logChart (u y)-vector (u y)) =ᶠ[𝓝 x]
      (fun y=>(1-Real.sinc ‖logChart (u y)‖) • logChart (u y)) := by
    filter_upwards [hgood] with y hy
    have hh:=vector_expChart (logChart (u y))
    rw [expChart_logChart (u y) hy] at hh
    rw [hh,sub_smul,one_smul]
  have hs : (fun y=>logChart (u y)-vector (u y))=o[𝓝 x] (fun y=>y-x) :=
    hsmall.congr' heq.symm (Eventually.of_forall (fun _=>one_smul ℝ _))
  have hv : HasFDerivAt (fun y=>vector (u y)) A x := by
    have hh:=vectorCLM.hasFDerivAt.comp x hq
    convert! hh using 1
    ext v
    simp only [ContinuousLinearMap.comp_apply,vectorCLM_apply,imaginaryL_apply,vectorL_imaginary]
  apply HasFDerivAt.of_isLittleO
  have hh:=hs.add hv.isLittleO
  simpa only [hu,logChart_one,vector,quaternion_one,
    show vectorL (1:ℍ)=0 from by ext j;fin_cases j <;> simp [vectorL],sub_zero,sub_add_sub_cancel] using hh

section DifferentialTransport
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

def tangentMap (U : E→ι→SU2) (x : E) (L : ι→E→L[ℝ] ℍ) : E→L[ℝ] (ι→Vector) :=
  ContinuousLinearMap.pi (fun i=>vectorCLM.comp ((quaternionRightCLM (quaternion ((U x i)⁻¹))).comp (L i)))

omit [Fintype ι] in
@[simp] lemma tangentMap_apply (U : E→ι→SU2) (x : E) (L : ι→E→L[ℝ] ℍ) (v : E) (i : ι) :
    tangentMap U x L v i=vectorL (L i v*quaternion ((U x i)⁻¹)) :=rfl

/-- The exact first differential through group-valued cycle maps.
The tangent retains the ordered right multiplication by the inverse base. -/
theorem hasFDerivAt_groupMap (f : (ι→SU2)→ℝ) (U : E→ι→SU2) (x : E)
    (L : ι→E→L[ℝ] ℍ) (hU : ∀i,HasFDerivAt (fun y=>quaternion (U y i)) (L i) x)
    (hf : DifferentiableAt ℝ (pullback f (U x)) 0) :
    HasFDerivAt (fun y=>f (U y))
      ((fderiv ℝ (pullback f (U x)) 0).comp (tangentMap U x L)) x := by
  let d : ι→E→SU2:=fun i y=>U y i*(U x i)⁻¹
  let D : ι→E→L[ℝ] ℍ:=fun i=>(quaternionRightCLM (quaternion ((U x i)⁻¹))).comp (L i)
  have hd0 (i : ι) : d i x=1:=by simp [d]
  have hdq (i : ι) : HasFDerivAt (fun y=>quaternion (d i y)) (D i) x := by
    have hh:=(quaternionRightCLM (quaternion ((U x i)⁻¹))).hasFDerivAt.comp x (hU i)
    simpa only [Function.comp_def,d,quaternion_mul,quaternionRightCLM_apply] using hh
  have hDi (i : ι) : imaginaryL.comp (vectorCLM.comp (D i))=D i := by
    apply ContinuousLinearMap.ext
    intro v
    have hline : HasDerivAt (fun t : ℝ=>x+t • v) v 0 := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
    have hqx : HasFDerivAt (fun y=>quaternion (d i y)) (D i) (x+(0:ℝ) • v) := by simpa using hdq i
    have hh:=hqx.comp_hasDerivAt 0 hline
    have hz : (fun t : ℝ=>d i (x+t • v)) 0=1:=by simpa using hd0 i
    have hp:=tangent_imaginary_one (fun t : ℝ=>d i (x+t • v)) (D i v) hz hh
    simpa only [ContinuousLinearMap.comp_apply,imaginaryL_apply,vectorCLM_apply] using hp
  let a : E→ι→Vector:=fun y i=>logChart (d i y)
  have ha : HasFDerivAt a (tangentMap U x L) x := by
    apply hasFDerivAt_pi.mpr
    intro i
    exact hasFDerivAt_logChart_one (d i) (vectorCLM.comp (D i)) x (hd0 i) (by rw [hDi];exact hdq i)
  have ha0 : a x=0 :=by funext i;simp only [a,hd0,logChart_one,Pi.zero_apply]
  have hf' : HasFDerivAt (pullback f (U x)) (fderiv ℝ (pullback f (U x)) 0) (a x) :=by
    simpa only [ha0] using hf.hasFDerivAt
  have hh:=hf'.comp x ha
  have hgood (i : ι) : ∀ᶠy in 𝓝 x,-1<SU2WilsonBlockIntegration.Thermal.scalar (d i y) := by
    have hs:=(Quaternion.continuous_re.tendsto _).comp (hdq i).continuousAt.tendsto
    have ht : Tendsto (fun y=>SU2WilsonBlockIntegration.Thermal.scalar (d i y)) (𝓝 x) (𝓝 1) := by
      simpa only [Function.comp_def,hd0,quaternion_one,Quaternion.re_one,scalar_eq_quaternion_re] using hs
    exact ht.eventually (eventually_gt_nhds (by norm_num))
  have he : (fun y=>pullback f (U x) (a y))=ᶠ[𝓝 x] (fun y=>f (U y)) := by
    filter_upwards [Filter.eventually_all.mpr hgood] with y hy
    unfold pullback
    congr 1
    funext i
    rw [show a y i=logChart (d i y) from rfl,expChart_logChart (d i y) (hy i)]
    simp only [d,inv_mul_cancel_right]
  exact hh.congr_of_eventuallyEq he.symm

lemma norm_vector_leftFrame (q : ℍ) (U : SU2) : ‖vectorL (q*quaternion U⁻¹)‖≤‖q‖ := by
  have hh:=vectorCLM.le_opNorm (q*quaternion U⁻¹)
  apply hh.trans
  exact (mul_le_mul_of_nonneg_right norm_vectorCLM_le (norm_nonneg _)).trans_eq
    (by rw [one_mul,norm_mul,norm_quaternion,mul_one])

theorem norm_tangentMap_le (U : E→ι→SU2) (x : E) (L : ι→E→L[ℝ] ℍ)
    {C : ℝ} (hC : 0≤C) (hL : ∀i,‖L i‖≤C) : ‖tangentMap U x L‖≤C := by
  apply (tangentMap U x L).opNorm_le_bound hC
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg v))).mpr
  intro i
  rw [tangentMap_apply]
  exact (norm_vector_leftFrame _ _).trans
    ((L i).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (hL i) (norm_nonneg v)))

lemma norm_fderiv_pullback_le [DecidableEq ι] (f : (ι→SU2)→ℝ) (U : ι→SU2)
    {K : ℝ} (hK : 0≤K)
    (hscore : ∀B : ι→Vector,(∀i,‖B i‖≤1)→(∑i,|score f U (Pi.single i (B i))|)≤K) :
    ‖fderiv ℝ (pullback f U) 0‖≤K := by
  apply (fderiv ℝ (pullback f U) 0).opNorm_le_bound hK
  intro A
  by_cases hA : A=0
  · simp [hA]
  have hn : 0<‖A‖:=norm_pos_iff.mpr hA
  let B : ι→Vector:=‖A‖⁻¹ • A
  have hB : ∀i,‖B i‖≤1:=fun i=>normalized_norm_le hn (norm_le_pi_norm A i)
  have he : A=‖A‖ • B:=by simp only [B,smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  change |score f U A|≤K*‖A‖
  have heScore : score f U A=‖A‖*score f U B :=by
    calc
      _=score f U (‖A‖ • B):=congrArg (score f U) he
      _=_:=score_smul_direction f U _ B
  rw [heScore,abs_mul,abs_of_pos hn,score_sum_directions]
  calc
    _≤‖A‖*(∑i,|score f U (Pi.single i (B i))|):=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hn.le
    _≤‖A‖*K:=mul_le_mul_of_nonneg_left (hscore B hB) hn.le
    _=K*‖A‖:=mul_comm _ _

/-- Finite cycle families introduce no cardinality loss in the first
response through an actual smooth group map. -/
theorem norm_fderiv_groupMap_le [DecidableEq ι] (f : (ι→SU2)→ℝ) (U : E→ι→SU2) (x : E)
    (L : ι→E→L[ℝ] ℍ) (hU : ∀i,HasFDerivAt (fun y=>quaternion (U y i)) (L i) x)
    (hf : DifferentiableAt ℝ (pullback f (U x)) 0)
    {C K : ℝ} (hC : 0≤C) (hK : 0≤K) (hL : ∀i,‖L i‖≤C)
    (hscore : ∀B : ι→Vector,(∀i,‖B i‖≤1)→
      (∑i,|score f (U x) (Pi.single i (B i))|)≤K) :
    ‖fderiv ℝ (fun y=>f (U y)) x‖≤C*K := by
  rw [(hasFDerivAt_groupMap f U x L hU hf).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (norm_fderiv_pullback_le f _ hK hscore) (norm_tangentMap_le U x L hC hL)
      (norm_nonneg _) hK).trans_eq (mul_comm _ _))
end DifferentialTransport

/-- Pure imaginary letter generators keep every undifferentiated factor
unitary. Only differentiated factors pay the exponential chart bound. -/
theorem norm_iteratedFDeriv_unitaryWord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : List ((E→L[ℝ] ℍ)×SU2)) (hL : ∀a∈s,‖a.1‖≤1)
    (hI : ∀a∈s,∀y : E,(a.1 y).re=0) (x : E) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (orderedExpWord s) x‖≤((s.length:ℝ)*Real.exp ‖x‖)^k := by
  induction s generalizing k with
  | nil =>
    cases k with
    | zero =>simp [orderedExpWord]
    | succ k =>
      rw [show orderedExpWord ([] : List ((E→L[ℝ] ℍ)×SU2))=(fun _ : E=>(1:ℍ)) from rfl]
      simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
  | cons a s ih =>
    have ha : ‖a.1‖≤1:=hL a (List.mem_cons_self ..)
    have hs : ∀b∈s,‖b.1‖≤1:=fun b hb=>hL b (List.mem_cons_of_mem _ hb)
    have hIs : ∀b∈s,∀y : E,(b.1 y).re=0:=fun b hb=>hI b (List.mem_cons_of_mem _ hb)
    let f : E→ℍ:=fun y=>NormedSpace.exp (a.1 y)*quaternion a.2
    have hf : ContDiff ℝ ω f:=(contDiff_quaternion_exp.comp a.1.contDiff).mul contDiff_const
    have hfn : ‖f x‖=1 := by
      simp only [f,norm_mul,Quaternion.norm_exp,hI a (List.mem_cons_self ..) x,NormedSpace.exp_zero,norm_one,norm_quaternion,mul_one]
    have hb (j : ℕ) : ‖iteratedFDeriv ℝ j f x‖≤Real.exp ‖x‖ := by
      have hr:=(quaternionRightCLM (quaternion a.2)).norm_iteratedFDeriv_comp_left (x:=x)
        (contDiff_quaternion_exp.comp a.1.contDiff).contDiffAt (by simp : (j:WithTop ℕ∞)≤ω)
      have hn : ‖quaternionRightCLM (quaternion a.2)‖≤1:=
        (norm_quaternionRightCLM_le _).trans_eq (norm_quaternion _)
      change ‖iteratedFDeriv ℝ j ((quaternionRightCLM (quaternion a.2)) ∘
        (fun y=>NormedSpace.exp (a.1 y))) x‖≤_
      exact hr.trans ((mul_le_mul hn
        ((norm_iteratedFDeriv_exp_comp_le a.1 ha x j).trans (Real.exp_le_exp.mpr
          ((a.1.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) ha))))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hfb (j : ℕ) : ‖iteratedFDeriv ℝ j f x‖≤(Real.exp ‖x‖)^j*1 := by
      cases j with
      | zero =>simpa only [norm_iteratedFDeriv_zero,pow_zero,one_mul] using hfn.le
      | succ j =>
        rw [mul_one]
        exact (hb _).trans (by
          have hh:=pow_le_pow_right₀ (Real.one_le_exp (norm_nonneg x)) (by omega : 1≤j+1)
          simpa only [pow_one] using hh)
    have hh:=norm_iteratedFDeriv_mul_envelope hf (contDiff_orderedExpWord s)
      (Real.exp_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _))
      zero_le_one zero_le_one x hfb (fun j=>by simpa only [mul_one] using ih hs hIs j) k
    have he : orderedExpWord (a::s)=(fun y=>f y*orderedExpWord s y) :=rfl
    rw [he]
    apply hh.trans_eq
    rw [one_mul,mul_one]
    congr 1
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

lemma expChart_neg (a : Vector) : expChart (-a)=(expChart a)⁻¹ := by
  have hh:=expChart_line_add a 1 (-1)
  have hmul : expChart a*expChart (-a)=1 :=by simpa using hh.symm
  calc
    _=(expChart a)⁻¹*(expChart a*expChart (-a)):=by group
    _=_:=by rw [hmul,mul_one]

section GeneralWords
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def groupWord (s : List ((E→L[ℝ] Vector)×SU2)) (x : E) : SU2:=
  (s.map (fun a=>expChart (a.1 x)*a.2)).prod

private def pureWord (s : List ((E→L[ℝ] Vector)×SU2)) : List ((E→L[ℝ] ℍ)×SU2):=
  s.map (fun a=>(imaginaryL.comp a.1,a.2))

lemma quaternion_groupWord (s : List ((E→L[ℝ] Vector)×SU2)) (x : E) :
    quaternion (groupWord s x)=orderedExpWord (pureWord s) x := by
  induction s with
  | nil =>simp [groupWord,orderedExpWord,pureWord,quaternion_one]
  | cons a s ih =>
    simp only [groupWord,List.map_cons,List.prod_cons,quaternion_mul,quaternion_expChart,
      pureWord,orderedExpWord,List.map_map,Function.comp_def,ContinuousLinearMap.comp_apply,imaginaryL_apply] at *
    rw [ih]

lemma contDiff_quaternion_groupWord (s : List ((E→L[ℝ] Vector)×SU2)) :
    ContDiff ℝ ω (fun x=>quaternion (groupWord s x)) := by
  have he : (fun x=>quaternion (groupWord s x))=orderedExpWord (pureWord s):=
    funext (quaternion_groupWord s)
  rw [he]
  exact contDiff_orderedExpWord _

/-- Actual SU(2) words have polynomial length cost at every order.
For a fixed logarithmic radius r the chart factor is exp(k*r). -/
theorem norm_iteratedFDeriv_groupWord (s : List ((E→L[ℝ] Vector)×SU2))
    (hs : ∀a∈s,‖a.1‖≤1) (x : E) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun x=>quaternion (groupWord s x)) x‖≤
      ((s.length:ℝ)*Real.exp ‖x‖)^k := by
  have hp : ∀a∈pureWord s,‖a.1‖≤1 :=by
    intro a ha
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul norm_imaginaryL_le (hs b hb) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hI : ∀a∈pureWord s,∀y : E,(a.1 y).re=0 :=by
    intro a ha
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
    intro y
    exact imaginary_re (b.1 y)
  have hh:=norm_iteratedFDeriv_unitaryWord (pureWord s) hp hI x k
  have he : (fun x=>quaternion (groupWord s x))=orderedExpWord (pureWord s):=
    funext (quaternion_groupWord s)
  rw [he]
  simpa only [pureWord,List.length_map] using hh

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- First-response dictionary for an actual family of ordered SU(2) words.
The number of cycles does not enter the constant. -/
theorem norm_fderiv_wordMap_le (f : (ι→SU2)→ℝ) (s : ι→List ((E→L[ℝ] Vector)×SU2)) (x : E)
    {ell K : ℝ} (hell : 0<ell) (hK : 0≤K) (hlen : ∀i,((s i).length:ℝ)≤ell)
    (hs : ∀i,∀a∈s i,‖a.1‖≤1)
    (hf : DifferentiableAt ℝ (pullback f (fun i=>groupWord (s i) x)) 0)
    (hscore : ∀B : ι→Vector,(∀i,‖B i‖≤1)→
      (∑i,|score f (fun i=>groupWord (s i) x) (Pi.single i (B i))|)≤K) :
    ‖fderiv ℝ (fun y=>f (fun i=>groupWord (s i) y)) x‖≤ell*Real.exp ‖x‖*K := by
  apply norm_fderiv_groupMap_le f (fun y i=>groupWord (s i) y) x
    (fun i=>fderiv ℝ (fun y=>quaternion (groupWord (s i) y)) x)
    (fun i=>((contDiff_quaternion_groupWord (s i)).differentiable (by simp) x).hasFDerivAt)
    hf (mul_nonneg hell.le (Real.exp_nonneg _)) hK _ hscore
  intro i
  have hh:=norm_iteratedFDeriv_groupWord (s i) (hs i) x 1
  simp only [norm_iteratedFDeriv_one,pow_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (hlen i) (Real.exp_nonneg _))

/-- The word length cancels the declared cycle-radius factor.
For rho=ell*theta, a cubic Taylor budget T controls theta times the actual
first response by exp(norm x)*T, independently of the number of cycles. -/
theorem wordMap_first_taylor_le (f : (ι→SU2)→ℝ)
    (s : ι→List ((E→L[ℝ] Vector)×SU2)) (x : E) (A : ι→Vector)
    {ell theta ρ K T : ℝ} (hell : 0<ell) (htheta : 0<theta) (hrho : ρ=ell*theta)
    (hK : 0≤K) (hT : ρ^3*K≤T) (hA : ∀i,‖A i‖≤ρ)
    (hlen : ∀i,((s i).length:ℝ)≤ell) (hs : ∀i,∀a∈s i,‖a.1‖≤1)
    (hbase : (fun i=>groupWord (s i) x)=flow A 1 1)
    (hinv : ∀g U,f (fun i=>g*U i*g⁻¹)=f U)
    (hzero : ∀P Q,second f 1 P Q=0)
    (hf : ∀t∈Set.Icc (0:ℝ) 1,DifferentiableAt ℝ (pullback f (flow A t 1)) 0)
    (hd : ∀t∈Set.Icc (0:ℝ) 1,∀P,
      DifferentiableAt ℝ (pullback (fun V=>score f V P) (flow A t 1)) 0)
    (hdd : ∀t∈Set.Icc (0:ℝ) 1,∀P Q,
      DifferentiableAt ℝ (pullback (fun V=>second f V P Q) (flow A t 1)) 0)
    (M : ℝ→ι→ι→ι→ℝ)
    (hM : ∀t∈Set.Icc (0:ℝ) 1,∀i j k (a b c : Vector),‖a‖≤1→‖b‖≤1→‖c‖≤1→
      |third f (flow A t 1) (Pi.single j a) (Pi.single k b) (Pi.single i c)|≤M t i k j)
    (hsum : ∀t∈Set.Icc (0:ℝ) 1,(∑i,∑k,∑j,M t i k j)≤K) :
    theta*‖fderiv ℝ (fun y=>f (fun i=>groupWord (s i) y)) x‖≤Real.exp ‖x‖*T := by
  have hρ : 0<ρ:=by rw [hrho];exact mul_pos hell htheta
  have hscore : ∀B : ι→Vector,(∀i,‖B i‖≤1)→
      (∑i,|score f (fun i=>groupWord (s i) x) (Pi.single i (B i))|)≤ρ^2*K := by
    intro B hB
    rw [hbase]
    have hf0 : DifferentiableAt ℝ (pullback f 1) 0 :=by
      simpa only [flow_zero] using hf 0 ⟨le_rfl,zero_le_one⟩
    exact sum_score_le_radius_sq f A B hρ hK hA hB hinv hf0 hzero hd hdd M hM hsum
  have hfx : DifferentiableAt ℝ (pullback f (fun i=>groupWord (s i) x)) 0 :=by
    rw [hbase];exact hf 1 ⟨zero_le_one,le_rfl⟩
  have hh:=norm_fderiv_wordMap_le f s x hell (mul_nonneg (sq_nonneg ρ) hK) hlen hs hfx hscore
  calc
    _≤theta*(ell*Real.exp ‖x‖*(ρ^2*K)):=mul_le_mul_of_nonneg_left hh htheta.le
    _=Real.exp ‖x‖*(ρ^3*K) :=by rw [hrho];ring
    _≤Real.exp ‖x‖*T:=mul_le_mul_of_nonneg_left hT (Real.exp_nonneg _)

/-- Reversing a link conjugates its negative tangent by the fixed inverse
link. This uses the existing isometric adjoint frame. -/
def inverseLetter (a : (E→L[ℝ] Vector)×SU2) : (E→L[ℝ] Vector)×SU2:=
  ((SU2WilsonAveragedHaarFrames.adjointEquiv a.2⁻¹).toContinuousLinearEquiv.toContinuousLinearMap.comp (-a.1),a.2⁻¹)

lemma eval_inverseLetter (a : (E→L[ℝ] Vector)×SU2) (x : E) :
    expChart ((inverseLetter a).1 x)*(inverseLetter a).2=(expChart (a.1 x)*a.2)⁻¹ := by
  change expChart (SU2WilsonAveragedHaarFrames.adjointEquiv a.2⁻¹ (-(a.1 x)))*a.2⁻¹=_
  rw [SU2WilsonAveragedHaarFrames.expChart_adjointEquiv,expChart_neg]
  group

lemma norm_inverseLetter_le (a : (E→L[ℝ] Vector)×SU2) (ha : ‖a.1‖≤1) :
    ‖(inverseLetter a).1‖≤1 := by
  apply (inverseLetter a).1.opNorm_le_bound zero_le_one
  intro x
  change ‖SU2WilsonAveragedHaarFrames.adjointEquiv a.2⁻¹ (-(a.1 x))‖≤1*‖x‖
  rw [LinearIsometryEquiv.norm_map,norm_neg,one_mul]
  exact (a.1.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) ha)

lemma groupWord_append (s t : List ((E→L[ℝ] Vector)×SU2)) (x : E) :
    groupWord (s++t) x=groupWord s x*groupWord t x :=by
  simp [groupWord,List.map_append,List.prod_append]

lemma groupWord_inverse (s : List ((E→L[ℝ] Vector)×SU2)) (x : E) :
    groupWord (s.reverse.map inverseLetter) x=(groupWord s x)⁻¹ := by
  induction s with
  | nil =>simp [groupWord]
  | cons a s ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    rw [groupWord_append,ih]
    have hi : groupWord [inverseLetter a] x=(expChart (a.1 x)*a.2)⁻¹ :=by
      simpa only [groupWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
        using eval_inverseLetter a x
    rw [hi]
    change (groupWord s x)⁻¹*(expChart (a.1 x)*a.2)⁻¹=
      ((expChart (a.1 x)*a.2)*groupWord s x)⁻¹
    group
end GeneralWords
end Mettapedia.QuantumTheory.YangMills.WilsonCycleResponse
