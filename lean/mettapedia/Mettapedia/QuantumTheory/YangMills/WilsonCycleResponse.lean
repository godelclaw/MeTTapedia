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

The SU(2) exponential is globally 1-Lipschitz in quaternion chord distance.
Consequently the first derivative of a word costs only its length, at every
base point. For `rho = ell * theta`, a cubic Taylor budget `T` bounds
`theta * norm(first response)` by `T`, without a number-of-cycles factor.

Signed tree coordinates reuse the existing finite forest. The actual gauge
action gives exact reconstruction, endpoint-root covariance and diagonal
adjoint invariance of the cycle function. A root path has height at most the
number of physical edges. Its based word has length at most `2*card I+1`,
below `16*(1+card I)^2`. Filling products of conjugated faces give actual
logarithms with a chord bound, including the point excluded by `logChart`.

The forest is supplied explicitly. For a spanning forest its complementary
coordinates are based fundamental cycles. Constructing the lattice filling,
proving actual generated quadratic extraction, higher coordinate contacts,
and chart/sector normalizers remain application obligations.
No nonlinear generated-density preservation is inferred from these bounds.
-/
open Finset
open scoped Classical Quaternion InnerProductSpace ContDiff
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

lemma quaternion_inner_coordinates (p q : ℍ) :
    inner ℝ p q=p.re*q.re+inner ℝ (vectorL p) (vectorL q) := by
  simp [Quaternion.inner_def,Quaternion.re_mul,vectorL,PiLp.inner_apply,Fin.sum_univ_three]
  ring

lemma inner_quaternion_expChart (a b : Vector) :
    inner ℝ (quaternion (expChart a)) (quaternion (expChart b))=
      Real.cos ‖a‖*Real.cos ‖b‖+(Real.sinc ‖a‖*Real.sinc ‖b‖)*inner ℝ a b := by
  rw [quaternion_inner_coordinates]
  rw [←scalar_eq_quaternion_re,←scalar_eq_quaternion_re,scalar_expChart,scalar_expChart]
  change _+inner ℝ (vector (expChart a)) (vector (expChart b))=_
  rw [vector_expChart,vector_expChart,real_inner_smul_left,real_inner_smul_right]
  ring

lemma expChart_chord_global (a b : Vector) :
    ‖quaternion (expChart a)-quaternion (expChart b)‖≤‖a-b‖ := by
  let r:=‖a‖
  let s:=‖b‖
  let k:=Real.sinc r*Real.sinc s
  have hk : k≤1:=by
    have hh : |k|≤1:=by
      rw [show k=Real.sinc r*Real.sinc s from rfl,abs_mul]
      exact (mul_le_mul (Real.abs_sinc_le_one r) (Real.abs_sinc_le_one s) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    exact (le_abs_self _).trans hh
  have hi : inner ℝ a b≤r*s:=real_inner_le_norm a b
  have hprod:=mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hi)
  have hsin (x : ℝ) : Real.sinc x*x=Real.sin x:=by
    by_cases hx : x=0
    · simp [hx]
    · rw [Real.sinc_of_ne_zero hx,div_mul_cancel₀ _ hx]
  have hsinprod : k*r*s=Real.sin r*Real.sin s:=by
    dsimp only [k]
    calc
      _=(Real.sinc r*r)*(Real.sinc s*s):=by ring
      _=_:=by rw [hsin,hsin]
  have hcos : 2*(1-Real.cos (r-s))≤(r-s)^2:=by
    have hh:=Real.cos_two_mul ((r-s)/2)
    have he : 2*((r-s)/2)=r-s:=by ring
    rw [he] at hh
    nlinarith only [Real.sin_sq_le_sq (x:=(r-s)/2),Real.sin_sq_add_cos_sq ((r-s)/2),hh]
  rw [Real.cos_sub] at hcos
  have hq : ‖quaternion (expChart a)-quaternion (expChart b)‖^2=
      2-2*(Real.cos r*Real.cos s+k*inner ℝ a b):=by
    rw [norm_sub_sq_real,norm_quaternion,norm_quaternion,inner_quaternion_expChart]
    dsimp [r,s,k]
    ring
  have ha : ‖a-b‖^2=r^2-2*inner ℝ a b+s^2:=norm_sub_sq_real a b
  have hsquare : ‖quaternion (expChart a)-quaternion (expChart b)‖^2≤‖a-b‖^2:=by
    have he : ‖a-b‖^2-‖quaternion (expChart a)-quaternion (expChart b)‖^2=
        ((r-s)^2-2*(1-(Real.cos r*Real.cos s+Real.sin r*Real.sin s)))+
          2*((1-k)*(r*s-inner ℝ a b)):=by
      rw [hq,ha]
      linear_combination 2*hsinprod
    apply sub_nonneg.mp
    rw [he]
    exact add_nonneg (sub_nonneg.mpr hcos) (mul_nonneg (by norm_num) hprod)
  nlinarith only [hsquare,norm_nonneg (quaternion (expChart a)-quaternion (expChart b)),norm_nonneg (a-b)]

lemma quaternion_product_pair (U W V Z : SU2) :
    ‖quaternion (U*W)-quaternion (V*Z)‖≤
      ‖quaternion U-quaternion V‖+‖quaternion W-quaternion Z‖ := by
  simp only [quaternion_mul]
  calc
    _=‖(quaternion U-quaternion V)*quaternion W+
      quaternion V*(quaternion W-quaternion Z)‖:=by congr 1;noncomm_ring
    _≤‖(quaternion U-quaternion V)*quaternion W‖+
      ‖quaternion V*(quaternion W-quaternion Z)‖:=norm_add_le _ _
    _=_:=by simp only [norm_mul,norm_quaternion,one_mul,mul_one]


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

theorem groupWord_chord_le (s : List ((E→L[ℝ] Vector)×SU2))
    (hs : ∀a∈s,‖a.1‖≤1) (x y : E) :
    ‖quaternion (groupWord s x)-quaternion (groupWord s y)‖≤(s.length:ℝ)*‖x-y‖ := by
  induction s with
  | nil =>simp [groupWord]
  | cons a s ih =>
    have ha:=hs a (List.mem_cons_self ..)
    have hsa : ∀b∈s,‖b.1‖≤1:=fun b hb=>hs b (List.mem_cons_of_mem _ hb)
    have he : ‖quaternion (expChart (a.1 x)*a.2)-quaternion (expChart (a.1 y)*a.2)‖≤‖x-y‖ := by
      simp only [quaternion_mul,←sub_mul,norm_mul,norm_quaternion,mul_one]
      exact (expChart_chord_global _ _).trans
        (by rw [←map_sub];exact (a.1.le_opNorm (x-y)).trans (mul_le_of_le_one_left (norm_nonneg _) ha))
    change ‖quaternion ((expChart (a.1 x)*a.2)*groupWord s x)-
      quaternion ((expChart (a.1 y)*a.2)*groupWord s y)‖≤_
    exact (quaternion_product_pair _ _ _ _).trans
      ((add_le_add he (ih hsa)).trans_eq (by simp only [List.length_cons,Nat.cast_add,Nat.cast_one];ring))

theorem norm_fderiv_groupWord_le (s : List ((E→L[ℝ] Vector)×SU2))
    (hs : ∀a∈s,‖a.1‖≤1) (x : E) :
    ‖fderiv ℝ (fun y=>quaternion (groupWord s y)) x‖≤(s.length:ℝ) := by
  let C : NNReal:=⟨s.length,Nat.cast_nonneg _⟩
  have h : LipschitzWith C (fun y=>quaternion (groupWord s y)) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [dist_eq_norm,dist_eq_norm]
    exact groupWord_chord_le s hs y z
  exact norm_fderiv_le_of_lipschitz ℝ h


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- First-response dictionary for an actual family of ordered SU(2) words.
The number of cycles and the logarithmic base radius do not enter the constant. -/
theorem norm_fderiv_wordMap_le (f : (ι→SU2)→ℝ)
    (s : ι→List ((E→L[ℝ] Vector)×SU2)) (x : E)
    {ell K : ℝ} (hell : 0<ell) (hK : 0≤K) (hlen : ∀i,((s i).length:ℝ)≤ell)
    (hs : ∀i,∀a∈s i,‖a.1‖≤1)
    (hf : DifferentiableAt ℝ (pullback f (fun i=>groupWord (s i) x)) 0)
    (hscore : ∀B : ι→Vector,(∀i,‖B i‖≤1)→
      (∑i,|score f (fun i=>groupWord (s i) x) (Pi.single i (B i))|)≤K) :
    ‖fderiv ℝ (fun y=>f (fun i=>groupWord (s i) y)) x‖≤ell*K := by
  apply norm_fderiv_groupMap_le f (fun y i=>groupWord (s i) y) x
    (fun i=>fderiv ℝ (fun y=>quaternion (groupWord (s i) y)) x)
    (fun i=>((contDiff_quaternion_groupWord (s i)).differentiable (by simp) x).hasFDerivAt)
    hf hell.le hK _ hscore
  intro i
  exact (norm_fderiv_groupWord_le (s i) (hs i) x).trans (hlen i)


/-- The word length cancels the declared cycle-radius factor.
For rho=ell*theta, a cubic Taylor budget T controls theta times the actual
first response by T, independently of the number of cycles. -/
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
    theta*‖fderiv ℝ (fun y=>f (fun i=>groupWord (s i) y)) x‖≤T := by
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
    _≤theta*(ell*(ρ^2*K)):=mul_le_mul_of_nonneg_left hh htheta.le
    _=ρ^3*K :=by rw [hrho];ring
    _≤T:=hT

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

theorem wordMap_lipschitz_on (f : (ι→SU2)→ℝ)
    (s : ι→List ((E→L[ℝ] Vector)×SU2)) (D : Set E) (hD : Convex ℝ D)
    {ell K : ℝ} (hell : 0<ell) (hK : 0≤K) (hlen : ∀i,((s i).length:ℝ)≤ell)
    (hs : ∀i,∀a∈s i,‖a.1‖≤1)
    (hf : ∀x∈D,DifferentiableAt ℝ (pullback f (fun i=>groupWord (s i) x)) 0)
    (hscore : ∀x∈D,∀B : ι→Vector,(∀i,‖B i‖≤1)→
      (∑i,|score f (fun i=>groupWord (s i) x) (Pi.single i (B i))|)≤K)
    (x : E) (hx : x∈D) (y : E) (hy : y∈D) :
    |f (fun i=>groupWord (s i) x)-f (fun i=>groupWord (s i) y)|≤ell*K*‖x-y‖ := by
  have hdiff (z : E) (hz : z∈D) :
      DifferentiableAt ℝ (fun z=>f (fun i=>groupWord (s i) z)) z := by
    exact (hasFDerivAt_groupMap f (fun z i=>groupWord (s i) z) z
      (fun i=>fderiv ℝ (fun z=>quaternion (groupWord (s i) z)) z)
      (fun i=>((contDiff_quaternion_groupWord (s i)).differentiable (by simp) z).hasFDerivAt)
      (hf z hz)).differentiableAt
  have hh:=Convex.norm_image_sub_le_of_norm_fderiv_le hdiff
    (fun z hz=>norm_fderiv_wordMap_le f s z hell hK hlen hs (hf z hz) (hscore z hz)) hD hy hx
  exact hh

end GeneralWords

open WilsonBlockGauge
theorem exists_log_le_chord (U : SU2) :
    ∃a : Vector,expChart a=U ∧ ‖a‖≤2*‖quaternion U-1‖ := by
  by_cases hU : -1<SU2WilsonBlockIntegration.Thermal.scalar U
  · exact ⟨logChart U,expChart_logChart U hU,norm_logChart_le_chord U⟩
  · let a : Vector:=WithLp.toLp 2 ![Real.pi,0,0]
    have ha : ‖a‖=Real.pi := by
      apply (sq_eq_sq₀ (norm_nonneg _) Real.pi_pos.le).mp
      simp [a,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    have he : U=expChart a := by
      have hh : U∈{W : SU2 | ¬ -1<SU2WilsonBlockIntegration.Thermal.scalar W}:=hU
      rw [scalar_compl_chart_singleton] at hh
      exact hh
    refine ⟨a,he.symm,?_⟩
    have hs : SU2WilsonBlockIntegration.Thermal.scalar U= -1 :=
      le_antisymm (le_of_not_gt hU) (SU2WilsonBlockIntegration.Thermal.scalar_bounds U).1
    have hn:=norm_quaternion_sub_one_sq U
    rw [SU2WilsonBlockIntegration.Thermal.potential_eq,hs] at hn
    rw [ha]
    nlinarith only [hn,norm_nonneg (quaternion U-1),Real.pi_le_four]

lemma quaternion_chord_mul_le (U W : SU2) :
    ‖quaternion (U*W)-1‖≤‖quaternion U-1‖+‖quaternion W-1‖ := by
  rw [quaternion_mul]
  calc
    _=‖(quaternion U-1)*quaternion W+(quaternion W-1)‖:=by congr 1;noncomm_ring
    _≤‖(quaternion U-1)*quaternion W‖+‖quaternion W-1‖:=norm_add_le _ _
    _=_:=by rw [norm_mul,norm_quaternion,mul_one]

lemma quaternion_chord_inv (U : SU2) :
    ‖quaternion U⁻¹-1‖=‖quaternion U-1‖ := by
  have he : quaternion U⁻¹-1=(1-quaternion U)*quaternion U⁻¹ := by
    rw [sub_mul,one_mul,←quaternion_mul,mul_inv_cancel,quaternion_one]
  rw [he,norm_mul,norm_quaternion,mul_one,norm_sub_rev]

lemma quaternion_chord_conjugate (g U : SU2) :
    ‖quaternion (g*U*g⁻¹)-1‖=‖quaternion U-1‖ := by
  have he : quaternion (g*U*g⁻¹)-1=quaternion g*(quaternion U-1)*quaternion g⁻¹ := by
    rw [quaternion_mul,quaternion_mul,mul_sub,sub_mul,mul_one,
      ←quaternion_mul g g⁻¹,mul_inv_cancel,quaternion_one]
  rw [he,norm_mul,norm_mul,norm_quaternion,norm_quaternion,one_mul,mul_one]

theorem quaternion_chord_prod_le (s : List SU2) :
    ‖quaternion s.prod-1‖≤(s.map (fun U=>‖quaternion U-1‖)).sum := by
  induction s with
  | nil =>simp [quaternion_one]
  | cons U s ih =>
    rw [List.prod_cons,List.map_cons,List.sum_cons]
    exact (quaternion_chord_mul_le U s.prod).trans (add_le_add le_rfl ih)

/-- An explicit ordered product of conjugated faces supplies a logarithm
bound even at the excluded logarithmic-chart point. No smooth global
inverse exponential is used. -/
theorem log_of_filling (s : List (SU2×SU2)) {U : SU2} {θ : ℝ}
    (hfill : U=(s.map (fun gq=>gq.1*gq.2*gq.1⁻¹)).prod)
    (hgood : ∀gq∈s,‖quaternion gq.2-1‖≤θ) :
    ∃a : Vector,expChart a=U ∧ ‖a‖≤2*(s.length:ℝ)*θ := by
  obtain ⟨a,ha,hb⟩:=exists_log_le_chord U
  refine ⟨a,ha,hb.trans ?_⟩
  have hbound : ‖quaternion U-1‖≤(s.length:ℝ)*θ := by
    rw [hfill]
    apply (quaternion_chord_prod_le _).trans
    rw [List.map_map]
    have hh : (s.map (fun gq=>‖quaternion (gq.1*gq.2*gq.1⁻¹)-1‖)).sum≤
        (s.map (fun _=>θ)).sum := by
      exact List.sum_le_sum (fun gq hgq=>by rw [quaternion_chord_conjugate];exact hgood gq hgq)
    exact hh.trans_eq (by simp only [List.map_const',List.sum_replicate,nsmul_eq_mul])
  nlinarith only [hbound]

namespace ForestCoordinates
variable {V I : Type*} (D : Forest V (I × Bool))

def signedField {G : Type*} [Group G] (U : I → G) (e : I × Bool) : G :=
  if e.2 then (U e.1)⁻¹ else U e.1

def treeEdge (i : I) : Prop := D.IsTree (i,false) ∨ D.IsTree (i,true)

/-- Independent non-tree coordinates; these are based cycles when the
forest spans each component of the support graph. -/
abbrev Cycle := {i : I // ¬treeEdge D i}

def sectionField {G : Type*} [Group G] (v : Cycle D → G) (i : I) : G :=
  if h : treeEdge D i then 1 else v ⟨i,h⟩

def fixedField {G : Type*} [Group G] (U : I → G) (i : I) : G :=
  D.gauge (signedField U) (D.source (i,false)) * U i *
    (D.gauge (signedField U) (D.target (i,false)))⁻¹

def cycles {G : Type*} [Group G] (U : I → G) : Cycle D → G :=
  fun i => fixedField D U i

lemma treeVertex_edge_injective
    (hs : ∀i,D.source (i,true)=D.target (i,false))
    (ht : ∀i,D.target (i,true)=D.source (i,false)) :
    Function.Injective (fun x : {x : V // 0<D.height x}=>(D.edge x.val).1) := by
  intro x y he
  by_cases hb : (D.edge x.val).2=(D.edge y.val).2
  · exact D.treeEdge_injective (Prod.ext he hb)
  · have hx:=D.parent_height x.val x.property
    have hy:=D.parent_height y.val y.property
    have hxs:=D.source_edge x.val x.property
    have hxt:=D.target_edge x.val x.property
    have hys:=D.source_edge y.val y.property
    have hyt:=D.target_edge y.val y.property
    have hp : D.parent x.val=y.val ∧ D.parent y.val=x.val := by
      generalize hxe : D.edge x.val=ex at hxs hxt he hb
      generalize hye : D.edge y.val=ey at hys hyt he hb
      rcases ex with ⟨i,b⟩
      rcases ey with ⟨j,c⟩
      dsimp only at he hb
      have hij : i=j := by simpa only [hxe,hye] using he
      subst j
      cases b <;> cases c <;> try contradiction
      · exact ⟨hxs.symm.trans ((ht i).symm.trans hyt),hys.symm.trans ((hs i).trans hxt)⟩
      · exact ⟨hxs.symm.trans ((hs i).trans hyt),hys.symm.trans ((ht i).symm.trans hxt)⟩
    rw [hp.1] at hx
    rw [hp.2] at hy
    omega

lemma exists_vertex_height (x : V) (k : ℕ) (hk : k≤D.height x) :
    ∃y : V,D.height y=k := by
  suffices ∀h,∀x : V,D.height x=h→∀k≤h,∃y : V,D.height y=k from this _ x rfl k hk
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro x hx k hk
    by_cases he : k=h
    · exact ⟨x,hx.trans he.symm⟩
    · have hh : 0<D.height x := by omega
      have hp:=D.parent_height x hh
      exact ih (D.height (D.parent x)) (by omega) (D.parent x) rfl k (by omega)

theorem height_le_card [Fintype I]
    (hs : ∀i,D.source (i,true)=D.target (i,false))
    (ht : ∀i,D.target (i,true)=D.source (i,false)) (x : V) :
    D.height x≤Fintype.card I := by
  have hex (i : Fin (D.height x)) : ∃y : V,D.height y=i.val+1 :=
    exists_vertex_height D x (i.val+1) (by omega)
  choose y hy using hex
  let f : Fin (D.height x)→{v : V // 0<D.height v}:=fun i=>⟨y i,by rw [hy];omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hh:=congrArg (fun v : {v : V // 0<D.height v}=>D.height v.val) hij
    dsimp only [f] at hh
    rw [hy,hy] at hh
    exact Fin.ext (by omega)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
    (fun i : Fin (D.height x)=>(D.edge (f i).val).1)
    ((treeVertex_edge_injective D hs ht).comp hf)

lemma fixedField_tree {G : Type*} [Group G]
    (hs : ∀i,D.source (i,true)=D.target (i,false))
    (ht : ∀i,D.target (i,true)=D.source (i,false))
    (U : I → G) (i : I) (hi : treeEdge D i) : fixedField D U i=1 := by
  rcases hi with hi|hi
  · have h:=D.gaugeFix_tree (signedField U) (i,false) hi
    simpa only [Forest.gaugeFix,signedField,Bool.false_eq_true,ite_false,fixedField] using h
  · have h:=D.gaugeFix_tree (signedField U) (i,true) hi
    simp only [Forest.gaugeFix,signedField,ite_true,hs,ht] at h
    change _=1
    have hh:=congrArg Inv.inv h
    simpa only [fixedField,mul_inv_rev,inv_inv,inv_one,mul_assoc] using hh

lemma section_cycles {G : Type*} [Group G]
    (hs : ∀i,D.source (i,true)=D.target (i,false))
    (ht : ∀i,D.target (i,true)=D.source (i,false)) (U : I → G) :
    sectionField D (cycles D U)=fixedField D U := by
  funext i
  by_cases hi : treeEdge D i
  · simp only [sectionField,dite_eq_left hi,fixedField_tree D hs ht U i hi]
  · simp only [sectionField,dite_eq_right hi,cycles]

def gaugeAct {G : Type*} [Group G] (g : V → G) (U : I → G) (i : I) : G :=
  g (D.source (i,false))*U i*(g (D.target (i,false)))⁻¹

def ancestor : ℕ→V→V
  | 0,x=>x
  | k+1,x=>ancestor k (D.parent x)

def root (x : V) : V:=ancestor D (D.height x) x

lemma root_step (x : V) (hx : 0<D.height x) : root D x=root D (D.parent x) := by
  unfold root
  rw [D.parent_height x hx]
  rfl

lemma root_of_height_zero (x : V) (hx : D.height x=0) : root D x=x := by
  simp only [root,hx,ancestor]

lemma signedField_gaugeAct {G : Type*} [Group G]
    (hs : ∀i,D.source (i,true)=D.target (i,false))
    (ht : ∀i,D.target (i,true)=D.source (i,false))
    (g : V→G) (U : I→G) (e : I×Bool) :
    signedField (gaugeAct D g U) e=g (D.source e)*signedField U e*(g (D.target e))⁻¹ := by
  rcases e with ⟨i,b⟩
  cases b
  · rfl
  · simp only [signedField,ite_true,gaugeAct,hs,ht]
    group

theorem gauge_transform {G : Type*} [Group G]
    (hs : ∀i,D.source (i,true)=D.target (i,false))
    (ht : ∀i,D.target (i,true)=D.source (i,false))
    (g : V→G) (U : I→G) (x : V) :
    D.gauge (signedField (gaugeAct D g U)) x=
      g (root D x)*D.gauge (signedField U) x*(g x)⁻¹ := by
  suffices ∀h,∀x : V,D.height x=h→
      D.gauge (signedField (gaugeAct D g U)) x=
        g (root D x)*D.gauge (signedField U) x*(g x)⁻¹ from this _ x rfl
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro x hx
    by_cases hz : D.height x=0
    · rw [D.gauge_root _ x hz,D.gauge_root _ x hz,root_of_height_zero D x hz]
      group
    · have hp : 0<D.height x:=Nat.pos_of_ne_zero hz
      have hheight:=D.parent_height x hp
      rw [D.gauge_step _ x hp,D.gauge_step _ x hp,
        ih (D.height (D.parent x)) (by omega) (D.parent x) rfl,
        signedField_gaugeAct D hs ht,D.source_edge x hp,D.target_edge x hp,root_step D x hp]
      group

/-- The exact endpoint-root covariance also covers forests with several
components. A spanning-forest edge whose endpoints have the same root
has the expected based-cycle conjugation law. -/
theorem fixedField_gaugeAct {G : Type*} [Group G]
    (hs : ∀i,D.source (i,true)=D.target (i,false))
    (ht : ∀i,D.target (i,true)=D.source (i,false))
    (g : V→G) (U : I→G) (i : I) :
    fixedField D (gaugeAct D g U) i=
      g (root D (D.source (i,false)))*fixedField D U i*
        (g (root D (D.target (i,false))))⁻¹ := by
  simp only [fixedField,gauge_transform D hs ht,gaugeAct]
  group

theorem fixedField_gaugeAct_same_root {G : Type*} [Group G]
    (hs : ∀i,D.source (i,true)=D.target (i,false))
    (ht : ∀i,D.target (i,true)=D.source (i,false))
    (g : V→G) (U : I→G) (i : I)
    (hroot : root D (D.source (i,false))=root D (D.target (i,false))) :
    fixedField D (gaugeAct D g U) i=
      g (root D (D.source (i,false)))*fixedField D U i*
        (g (root D (D.source (i,false))))⁻¹ := by
  rw [fixedField_gaugeAct D hs ht,hroot]

def cycleFunction (r : (I → SU2) → ℝ) : (Cycle D → SU2) → ℝ :=
  fun v => r (sectionField D v)

theorem reconstruct
    (hs : ∀i,D.source (i,true)=D.target (i,false))
    (ht : ∀i,D.target (i,true)=D.source (i,false))
    (r : (I → SU2) → ℝ) (hinv : ∀g U,r (gaugeAct D g U)=r U) (U : I → SU2) :
    cycleFunction D r (cycles D U)=r U := by
  rw [cycleFunction,section_cycles D hs ht]
  exact hinv (D.gauge (signedField U)) U

lemma section_conjugate {G : Type*} [Group G] (g : G) (v : Cycle D → G) :
    sectionField D (fun i=>g*v i*g⁻¹)=fun i=>g*sectionField D v i*g⁻¹ := by
  funext i
  by_cases hi : treeEdge D i <;> simp [sectionField,hi]

theorem cycleFunction_adjinv (r : (I → SU2) → ℝ)
    (hinv : ∀g U,r (gaugeAct D g U)=r U) (g : SU2) (v : Cycle D → SU2) :
    cycleFunction D r (fun i=>g*v i*g⁻¹)=cycleFunction D r v := by
  unfold cycleFunction
  rw [section_conjugate]
  exact hinv (fun _=>g) _

section Words
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def signedLetter (a : I → (E→L[ℝ] Vector) × SU2) (e : I × Bool) :
    (E→L[ℝ] Vector) × SU2 := if e.2 then inverseLetter (a e.1) else a e.1

lemma eval_signedLetter (a : I → (E→L[ℝ] Vector) × SU2) (e : I × Bool) (x : E) :
    expChart ((signedLetter a e).1 x)*(signedLetter a e).2=
      signedField (fun i=>expChart ((a i).1 x)*(a i).2) e := by
  rcases e with ⟨i,b⟩
  cases b <;> simp only [signedLetter,signedField,ite_true,ite_false,Bool.false_eq_true]
  exact eval_inverseLetter (a i) x

lemma norm_signedLetter_le (a : I → (E→L[ℝ] Vector) × SU2)
    (ha : ∀i,‖(a i).1‖≤1) (e : I × Bool) : ‖(signedLetter a e).1‖≤1 := by
  rcases e with ⟨i,b⟩
  cases b
  · exact ha i
  · exact norm_inverseLetter_le _ (ha i)

def walkLetters (a : I → (E→L[ℝ] Vector) × SU2) : ℕ → V →
    List ((E→L[ℝ] Vector) × SU2)
  | 0,_=>[]
  | k+1,x=>walkLetters a k (D.parent x)++[signedLetter a (D.edge x)]

lemma length_walkLetters (a : I → (E→L[ℝ] Vector) × SU2) (k : ℕ) (x : V) :
    (walkLetters D a k x).length=k := by
  induction k generalizing x with
  | zero =>rfl
  | succ k ih =>simp only [walkLetters,List.length_append,List.length_singleton,ih]

lemma eval_walkLetters (a : I → (E→L[ℝ] Vector) × SU2) (k : ℕ) (v : V) (x : E) :
    groupWord (walkLetters D a k v) x=
      D.walk (signedField (fun i=>expChart ((a i).1 x)*(a i).2)) k v := by
  induction k generalizing v with
  | zero =>simp only [walkLetters,groupWord,List.map_nil,List.prod_nil,Forest.walk]
  | succ k ih =>
    rw [walkLetters,groupWord_append,ih]
    simp only [groupWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      eval_signedLetter,Forest.walk]

lemma norm_walkLetters_le (a : I → (E→L[ℝ] Vector) × SU2)
    (ha : ∀i,‖(a i).1‖≤1) (k : ℕ) (v : V) :
    ∀b∈walkLetters D a k v,‖b.1‖≤1 := by
  induction k generalizing v with
  | zero =>simp only [walkLetters,List.not_mem_nil,IsEmpty.forall_iff,forall_const]
  | succ k ih =>
    intro b hb
    rw [walkLetters,List.mem_append,List.mem_singleton] at hb
    rcases hb with hb|rfl
    · exact ih _ b hb
    · exact norm_signedLetter_le a ha _

def cycleLetters (a : I → (E→L[ℝ] Vector) × SU2) (i : I) :
    List ((E→L[ℝ] Vector) × SU2) :=
  walkLetters D a (D.height (D.source (i,false))) (D.source (i,false))++[a i]++
    (walkLetters D a (D.height (D.target (i,false))) (D.target (i,false))).reverse.map inverseLetter

lemma length_cycleLetters (a : I → (E→L[ℝ] Vector) × SU2) (i : I) :
    (cycleLetters D a i).length=D.height (D.source (i,false))+1+D.height (D.target (i,false)) := by
  simp only [cycleLetters,List.length_append,List.length_singleton,List.length_map,
    List.length_reverse,length_walkLetters]

theorem length_cycleLetters_le [Fintype I]
    (hs : ∀i,D.source (i,true)=D.target (i,false))
    (ht : ∀i,D.target (i,true)=D.source (i,false))
    (a : I → (E→L[ℝ] Vector) × SU2) (i : I) :
    (cycleLetters D a i).length≤2*Fintype.card I+1 := by
  rw [length_cycleLetters]
  have h1:=height_le_card D hs ht (D.source (i,false))
  have h2:=height_le_card D hs ht (D.target (i,false))
  omega

/-- The declared polynomial cycle radius exceeds every actual signed
forest word length; no ambient number of vertices is charged. -/
theorem length_cycleLetters_frozen [Fintype I]
    (hs : ∀i,D.source (i,true)=D.target (i,false))
    (ht : ∀i,D.target (i,true)=D.source (i,false))
    (a : I → (E→L[ℝ] Vector) × SU2) (i : I) :
    ((cycleLetters D a i).length:ℝ)≤16*(1+(Fintype.card I:ℝ))^2 := by
  have h : ((cycleLetters D a i).length:ℝ)≤2*(Fintype.card I:ℝ)+1 := by
    exact_mod_cast length_cycleLetters_le D hs ht a i
  have hc : 0≤(Fintype.card I:ℝ):=Nat.cast_nonneg _
  nlinarith only [h,hc,sq_nonneg (Fintype.card I:ℝ)]

theorem eval_cycleLetters (a : I → (E→L[ℝ] Vector) × SU2) (i : I) (x : E) :
    groupWord (cycleLetters D a i) x=
      fixedField D (fun i=>expChart ((a i).1 x)*(a i).2) i := by
  unfold cycleLetters
  rw [groupWord_append,groupWord_append,groupWord_inverse,eval_walkLetters,eval_walkLetters]
  simp only [groupWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,fixedField,Forest.gauge]

lemma norm_cycleLetters_le (a : I → (E→L[ℝ] Vector) × SU2)
    (ha : ∀i,‖(a i).1‖≤1) (i : I) :
    ∀b∈cycleLetters D a i,‖b.1‖≤1 := by
  intro b hb
  simp only [cycleLetters,List.mem_append,List.mem_singleton,List.mem_map,List.mem_reverse] at hb
  rcases hb with (hb|rfl)|⟨c,hc,rfl⟩
  · exact norm_walkLetters_le D a ha _ _ b hb
  · exact ha i
  · exact norm_inverseLetter_le _ (norm_walkLetters_le D a ha _ _ c hc)
end Words

section Responses
variable [Fintype I]

lemma sum_abs_score_le_norm (r : (I→SU2)→ℝ) (U : I→SU2) (B : I→Vector)
    (hB : ∀i,‖B i‖≤1) :
    (∑i,|score r U (Pi.single i (B i))|)≤‖fderiv ℝ (pullback r U) 0‖ := by
  let A : I→Vector:=fun i=>if 0≤score r U (Pi.single i (B i)) then B i else -B i
  have hA : ‖A‖≤1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    dsimp only [A]
    split_ifs <;> simpa only [norm_neg] using hB i
  have he (i : I) : score r U (Pi.single i (A i))=|score r U (Pi.single i (B i))| := by
    dsimp only [A]
    split_ifs with hi
    · exact (abs_of_nonneg hi).symm
    · have hn : (Pi.single i (-B i) : I→Vector)=(-1 : ℝ) • (Pi.single i (B i)) := by
        ext j
        by_cases hj : j=i <;> simp [hj]
      rw [hn,score_smul_direction,neg_one_mul,abs_of_neg (lt_of_not_ge hi)]
  calc
    _=score r U A:=by rw [score_sum_directions];simp only [he]
    _≤|score r U A|:=le_abs_self _
    _≤‖fderiv ℝ (pullback r U) 0‖*‖A‖:=
      (fderiv ℝ (pullback r U) 0).le_opNorm A
    _≤‖fderiv ℝ (pullback r U) 0‖:=mul_le_of_le_one_right (norm_nonneg _) hA

theorem first_response_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hs : ∀i,D.source (i,true)=D.target (i,false))
    (ht : ∀i,D.target (i,true)=D.source (i,false))
    (r : (I→SU2)→ℝ) (hinv : ∀g U,r (gaugeAct D g U)=r U) (U : I→SU2)
    (L : I→E→L[ℝ] Vector) (hL : ∀i,‖L i‖≤1) (x : E)
    (A : Cycle D→Vector) {ell theta ρ K T : ℝ}
    (hell : 0<ell) (htheta : 0<theta) (hrho : ρ=ell*theta)
    (hK : 0≤K) (hT : ρ^3*K≤T) (hA : ∀i,‖A i‖≤ρ)
    (hlen : ∀i : Cycle D,((D.height (D.source (i.val,false))+1+
      D.height (D.target (i.val,false)) : ℕ) : ℝ)≤ell)
    (hbase : cycles D (fun i=>expChart (L i x)*U i)=flow A 1 1)
    (hzero : ∀P Q,second (cycleFunction D r) 1 P Q=0)
    (hf : ∀t∈Set.Icc (0:ℝ) 1,DifferentiableAt ℝ
      (pullback (cycleFunction D r) (flow A t 1)) 0)
    (hd : ∀t∈Set.Icc (0:ℝ) 1,∀P,DifferentiableAt ℝ
      (pullback (fun V=>score (cycleFunction D r) V P) (flow A t 1)) 0)
    (hdd : ∀t∈Set.Icc (0:ℝ) 1,∀P Q,DifferentiableAt ℝ
      (pullback (fun V=>second (cycleFunction D r) V P Q) (flow A t 1)) 0)
    (M : ℝ→Cycle D→Cycle D→Cycle D→ℝ)
    (hM : ∀t∈Set.Icc (0:ℝ) 1,∀i j k (a b c : Vector),‖a‖≤1→‖b‖≤1→‖c‖≤1→
      |third (cycleFunction D r) (flow A t 1)
        (Pi.single j a) (Pi.single k b) (Pi.single i c)|≤M t i k j)
    (hsum : ∀t∈Set.Icc (0:ℝ) 1,(∑i,∑k,∑j,M t i k j)≤K) :
    theta*‖fderiv ℝ (fun y=>r (fun i=>expChart (L i y)*U i)) x‖≤T := by
  let a : I→(E→L[ℝ] Vector)×SU2:=fun i=>(L i,U i)
  have he : (fun y=>r (fun i=>expChart (L i y)*U i))=
      (fun y=>cycleFunction D r (fun i : Cycle D=>groupWord (cycleLetters D a i.val) y)) := by
    funext y
    have h:=reconstruct D hs ht r hinv (fun i=>expChart (L i y)*U i)
    rw [←h]
    refine congrArg (cycleFunction D r) ?_
    funext i
    exact (eval_cycleLetters D a i.val y).symm
  rw [he]
  have hh:=wordMap_first_taylor_le (cycleFunction D r)
    (fun i : Cycle D=>cycleLetters D a i.val) x A hell htheta hrho hK hT hA
    (fun i=>by simpa only [length_cycleLetters] using hlen i)
    (fun i=>norm_cycleLetters_le D a hL i.val) (by
      funext i
      rw [eval_cycleLetters]
      exact congrFun hbase i)
    (cycleFunction_adjinv D r hinv) hzero hf hd hdd M hM hsum
  exact hh

end Responses
end ForestCoordinates

end Mettapedia.QuantumTheory.YangMills.WilsonCycleResponse
