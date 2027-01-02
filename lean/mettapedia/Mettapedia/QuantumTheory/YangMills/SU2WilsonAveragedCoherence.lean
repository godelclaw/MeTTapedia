import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedDissipation
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHomogeneous
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Topology.Algebra.Polynomial
/-!
# Coherence obstructions for the coordinate-ordered averaged Wilson block

An explicit SU(2) field on the even fine torus alternates in the third
coordinate. Its actual sixteen coordinate-ordered common-endpoint paths
reduce to two ordered conjugation averages. The resulting coarse field is
homogeneous, so both the fine curvature budget and the polar coarse Wilson
action can be computed exactly.

For the rational unit-quaternion family `stereoField n s`, the signed
correction from the mean action of complete rectangle holonomies to the
actual polar coarse action has leading coefficient
`1024 * card (Site 4 n) * s^10`. The sum of squared fine plaquette potentials
has leading coefficient `2048 * card (Site 4 n) * s^12`.

`no_uniform_quartic_payment` therefore rules out paying this correction
using a fixed multiple of the quartic curvature budget, even on any fixed
volume, with arbitrarily small total fine action and every path mean norm
greater than one half. The quaternion order, polar denominators and finite
volume multiplicities are retained throughout.

This is a one-step obstruction to a particular estimate. It supplies no
cheap integration history and does not refute depth-uniform nonlinear
stability. Spatial curvature differences or coupled lower-field data can
still contribute to the correction. No estimate for the identity-normalized
integrated generated density is asserted here.

The final section tests ordinary site reflection in the second coordinate,
with inversion of reversed normal links. For an actual unit-quaternion
family, the squared norm of the direction-zero path mean changes by
`4 * c^5 * s^5`. Its rational small-field specialization has leading
coefficient `128 * t^5`. In every volume the fine links can be arbitrarily
close to the identity while no endpoint gauge frames repair this defect.
Thus this ordered mean does not intertwine that reflection pointwise.
This is not a failure of reflection positivity of an integrated generated
measure: that property would require a separate measure-level argument.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section
open Finset Filter
open scoped Quaternion Classical InnerProductSpace Topology
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCoherence
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonAveragedPaths
open SU2WilsonAveragedCurvature SU2WilsonAveragedDissipation

section Group
variable {E : Type*} [Group E]

/-- An actual SC4 field, periodic in the third-coordinate parity. -/
def aliasField (n : ℕ) (X Y : Fin 2 → E) : Link 4 (doubleIndex n) → E := fun l =>
  if l.2=0 then X (parity l.1 2) else if l.2=1 then Y (parity l.1 2) else 1

lemma parity_doubleSite (n : ℕ) (x : Site 4 n) (i : Fin 4) :
    parity (doubleSite x) i=0 := by
  apply Fin.ext
  change (doubleCoordinate n (x i)).val%2=0
  rw [val_doubleCoordinate]
  omega

lemma parity_cellPoint (n : ℕ) (x : Site 4 n) (b : PathIndex) (i : Fin 4) :
    parity (MaxwellAveragedBlock.cellPoint x b) i=b i := by
  apply Fin.ext
  change (MaxwellAveragedBlock.cellPoint x b i).val%2=(b i).val
  rw [MaxwellAveragedBlock.val_cellPoint]
  have h := (b i).isLt
  omega

lemma aliasField_site_other {n : ℕ} (X Y : Fin 2 → E) (x : Site 4 (doubleIndex n))
    (μ : Fin 4) (h0 : μ≠0) (h1 : μ≠1) : aliasField n X Y (x,μ)=1 := by
  simp only [aliasField,h0,h1,ite_false]

lemma aliasField_step_own {n : ℕ} (X Y : Fin 2 → E) (x : Site 4 (doubleIndex n))
    (μ : Fin 4) : aliasField n X Y (x+step μ,μ)=aliasField n X Y (x,μ) := by
  fin_cases μ <;> simp [aliasField,parity_add_step_of_ne]

lemma connector_alias {n : ℕ} (X Y : Fin 2 → E) (x : Site 4 n) (b : PathIndex) :
    connector (aliasField n X Y) x b=(X 0)^((b 0).val)*(Y 0)^((b 1).val) := by
  have hb : b=![b 0,b 1,b 2,b 3] := by ext i;fin_cases i<;>rfl
  rw [hb]
  generalize b 0=z0,b 1=z1,b 2=z2,b 3=z3
  fin_cases z0<;>fin_cases z1<;>fin_cases z2<;>fin_cases z3<;>
    simp [connector,directions,walk,aliasField,parity_add_step_of_ne,parity_doubleSite]

lemma path_alias {n : ℕ} (X Y : Fin 2 → E) (x : Site 4 n) (b : PathIndex) (μ : Fin 4) :
    path (aliasField n X Y) (x,μ) b=
      ((X 0)^((b 0).val)*(Y 0)^((b 1).val))*
        (if μ=0 then (X (b 2))^2 else if μ=1 then (Y (b 2))^2 else 1)*
      ((X 0)^((b 0).val)*(Y 0)^((b 1).val))⁻¹ := by
  rw [path,connector_alias,connector_alias,aliasField_step_own]
  simp only [aliasField,parity_cellPoint]
  split_ifs <;> first | (simp only [pow_two]; group) | group

end Group


open SU2WilsonAveragedHomogeneous (frameAverage sum_bits)

lemma mean_alias_zero {n : ℕ} (X Y : Fin 2 → SU2) (x : Site 4 n) :
    mean (aliasField n X Y) (x,0)=frameAverage (X 0) (frameAverage (Y 0)
      ((1/2:ℝ) • (quaternion ((X 0)^2)+quaternion ((X 1)^2)))) := by
  unfold mean
  rw [sum_bits]
  simp only [path_alias,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail,
    Function.comp_apply,Fin.reduceEq,Fin.val_zero,Fin.val_one,quaternion_one,ite_true,ite_false,pow_zero,pow_one,mul_one,one_mul,
    quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star,star_mul,star_one]
  simp only [frameAverage,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_assoc]
  module

lemma mean_alias_one {n : ℕ} (X Y : Fin 2 → SU2) (x : Site 4 n) :
    mean (aliasField n X Y) (x,1)=frameAverage (X 0) (frameAverage (Y 0)
      ((1/2:ℝ) • (quaternion ((Y 0)^2)+quaternion ((Y 1)^2)))) := by
  unfold mean
  rw [sum_bits]
  simp only [path_alias,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail,
    Function.comp_apply,Fin.reduceEq,Fin.val_zero,Fin.val_one,quaternion_one,ite_true,ite_false,pow_zero,pow_one,mul_one,one_mul,
    quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star,star_mul,star_one]
  simp only [frameAverage,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_assoc]
  module

lemma mean_alias_other {n : ℕ} (X Y : Fin 2 → SU2) (x : Site 4 n) (μ : Fin 4)
    (h0 : μ≠0) (h1 : μ≠1) : mean (aliasField n X Y) (x,μ)=1 := by
  have he (b : PathIndex) : path (aliasField n X Y) (x,μ) b=1 := by
    rw [path_alias]
    simp only [h0,h1,ite_false,mul_one,mul_inv_cancel]
  change average (fun b : PathIndex => quaternion (path (aliasField n X Y) (x,μ) b))=1
  simp_rw [he,quaternion_one]
  exact average_const 1

def unitOfNormSq (q : ℍ) (h : Quaternion.normSq q=1) : SU2 :=
  sphereHomeomorph.symm ⟨q,by
    rw [mem_sphere_zero_iff_norm]
    have hn : ‖q‖^2=1 := by
      rw [pow_two,←Quaternion.normSq_eq_norm_mul_self,h]
    nlinarith only [hn,norm_nonneg q]⟩

lemma quaternion_unitOfNormSq (q : ℍ) (h : Quaternion.normSq q=1) :
    quaternion (unitOfNormSq q h)=q := by
  exact congrArg Subtype.val (sphereHomeomorph.apply_symm_apply _)

/-- A unit quaternion with two real imaginary coordinates. -/
def unitPair (a b c : ℝ) (h : a^2+b^2+c^2=1) : SU2 :=
  unitOfNormSq (⟨a,b,c,0⟩ : ℍ) (by
    simpa only [Quaternion.normSq_def',zero_pow (by decide : 2≠0),add_zero] using h)

lemma quaternion_unitPair (a b c : ℝ) (h : a^2+b^2+c^2=1) :
    quaternion (unitPair a b c h)=(⟨a,b,c,0⟩ : Quaternion ℝ) := by
  exact quaternion_unitOfNormSq _ _

local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

lemma frameAverage_smul (U : SU2) (r : ℝ) (p : ℍ) :
    frameAverage U (r • p)=r • frameAverage U p := by
  simp only [frameAverage,mul_smul_comm,smul_mul_assoc,←smul_add,smul_smul]
  congr 1
  ring

lemma frameAverage_real (U : SU2) (r : ℝ) : frameAverage U (r:ℍ)=(r:ℍ) := by
  have he : quaternion U*(r:ℍ)*star (quaternion U)=(r:ℍ) := by
    rw [Quaternion.mul_coe_eq_smul,smul_mul_assoc,Quaternion.self_mul_star,normSq_quaternion]
    rw [←Quaternion.coe_mul_eq_smul,Quaternion.coe_one,mul_one]
  rw [frameAverage,he]
  module

def basisI : ℍ := ⟨0,1,0,0⟩
def basisJ : ℍ := ⟨0,0,1,0⟩

def channelI (a b c : ℝ) (h : a^2+b^2+c^2=1) : ℍ :=
  frameAverage (unitPair a b c h) (frameAverage (unitPair a c b (by nlinarith only [h])) basisI)

def channelJ (a b c : ℝ) (h : a^2+b^2+c^2=1) : ℍ :=
  frameAverage (unitPair a b c h) (frameAverage (unitPair a c b (by nlinarith only [h])) basisJ)

lemma channelI_pure (a b c : ℝ) (h : a^2+b^2+c^2=1) : (channelI a b c h).re=0 := by
  apply SU2WilsonAveragedHomogeneous.frameAverage_pure
  exact SU2WilsonAveragedHomogeneous.frameAverage_pure _ (by rfl)

lemma channelJ_pure (a b c : ℝ) (h : a^2+b^2+c^2=1) : (channelJ a b c h).re=0 := by
  apply SU2WilsonAveragedHomogeneous.frameAverage_pure
  exact SU2WilsonAveragedHomogeneous.frameAverage_pure _ (by rfl)

lemma inner_channel (a b c : ℝ) (h : a^2+b^2+c^2=1) :
    SU2WilsonAveragedHomogeneous.imDot (quaternion (unitPair a b c h))
      (frameAverage (unitPair a c b (by nlinarith only [h])) basisI)=b*(a^2+2*c^2) ∧
    SU2WilsonAveragedHomogeneous.imDot (quaternion (unitPair a b c h))
      (frameAverage (unitPair a c b (by nlinarith only [h])) basisJ)=c*(a^2+2*b^2) := by
  constructor <;>
    rw [SU2WilsonAveragedHomogeneous.frameAverage_formula _ (by rfl)] <;>
    simp only [quaternion_unitPair,SU2WilsonAveragedHomogeneous.imDot,basisI,basisJ,
      Quaternion.re_coe,Quaternion.imI_coe,Quaternion.imJ_coe,Quaternion.imK_coe,
      Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,
      Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add,
      Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,smul_eq_mul] <;> ring

lemma channel_gram (a b c : ℝ) (h : a^2+b^2+c^2=1) :
    Quaternion.normSq (channelI a b c h)=a^4+a^2*c^2+b^2*(a^2+2*c^2)^2 ∧
    Quaternion.normSq (channelJ a b c h)=a^4+a^2*b^2+c^2*(a^2+2*b^2)^2 ∧
    SU2WilsonAveragedHomogeneous.imDot (channelI a b c h) (channelJ a b c h)=
      b*c*(a^2+(a^2+2*c^2)*(a^2+2*b^2)) := by
  have hi : basisI.re=0 := rfl
  have hj : basisJ.re=0 := rfl
  have hfi := SU2WilsonAveragedHomogeneous.frameAverage_pure (unitPair a c b (by nlinarith only [h])) hi
  have hfj := SU2WilsonAveragedHomogeneous.frameAverage_pure (unitPair a c b (by nlinarith only [h])) hj
  constructor
  · rw [channelI,SU2WilsonAveragedHomogeneous.normSq_frameAverage _ hfi,
      SU2WilsonAveragedHomogeneous.normSq_frameAverage _ hi,(inner_channel a b c h).1,
      quaternion_unitPair,quaternion_unitPair]
    simp only [SU2WilsonAveragedHomogeneous.imDot,Quaternion.normSq_def',basisI]
    ring
  constructor
  · rw [channelJ,SU2WilsonAveragedHomogeneous.normSq_frameAverage _ hfj,
      SU2WilsonAveragedHomogeneous.normSq_frameAverage _ hj,(inner_channel a b c h).2,
      quaternion_unitPair,quaternion_unitPair]
    simp only [SU2WilsonAveragedHomogeneous.imDot,Quaternion.normSq_def',basisJ]
    ring
  · rw [channelI,channelJ,SU2WilsonAveragedHomogeneous.imDot_frameAverage _ hfi hfj,
      SU2WilsonAveragedHomogeneous.imDot_frameAverage _ hi hj,
      (inner_channel a b c h).1,(inner_channel a b c h).2,
      quaternion_unitPair,quaternion_unitPair]
    simp only [SU2WilsonAveragedHomogeneous.imDot,basisI,basisJ]
    ring

def xPair (a b c : ℝ) (h : a^2+b^2+c^2=1) : Fin 2 → SU2 :=
  ![unitPair a b c h,unitPair a b (-c) (by nlinarith only [h])]

def yPair (a b c : ℝ) (h : a^2+b^2+c^2=1) : Fin 2 → SU2 :=
  ![unitPair a c b (by nlinarith only [h]),unitPair a (-c) b (by nlinarith only [h])]

def testField (n : ℕ) (a b c : ℝ) (h : a^2+b^2+c^2=1) : Link 4 (doubleIndex n) → SU2 :=
  aliasField n (xPair a b c h) (yPair a b c h)

lemma pair_square_mean_x (a b c : ℝ) (h : a^2+b^2+c^2=1) :
    (1/2:ℝ) • (quaternion ((xPair a b c h 0)^2)+quaternion ((xPair a b c h 1)^2))=
      ((2*a^2-1:ℝ):ℍ)+(2*a*b) • basisI := by
  simp only [xPair,Matrix.cons_val_zero,Matrix.cons_val_one,pow_two,quaternion_mul,quaternion_unitPair]
  apply Quaternion.ext <;>
    simp only [Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,
      Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add,
      Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
      Quaternion.re_coe,Quaternion.imI_coe,Quaternion.imJ_coe,Quaternion.imK_coe,basisI,smul_eq_mul]
  · nlinarith only [h]
  all_goals ring

lemma pair_square_mean_y (a b c : ℝ) (h : a^2+b^2+c^2=1) :
    (1/2:ℝ) • (quaternion ((yPair a b c h 0)^2)+quaternion ((yPair a b c h 1)^2))=
      ((2*a^2-1:ℝ):ℍ)+(2*a*b) • basisJ := by
  simp only [yPair,Matrix.cons_val_zero,Matrix.cons_val_one,pow_two,quaternion_mul,quaternion_unitPair]
  apply Quaternion.ext <;>
    simp only [Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,
      Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add,
      Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
      Quaternion.re_coe,Quaternion.imI_coe,Quaternion.imJ_coe,Quaternion.imK_coe,basisJ,smul_eq_mul]
  · nlinarith only [h]
  all_goals ring

lemma mean_test_zero (n : ℕ) (a b c : ℝ) (h : a^2+b^2+c^2=1) (x : Site 4 n) :
    mean (testField n a b c h) (x,0)=((2*a^2-1:ℝ):ℍ)+(2*a*b) • channelI a b c h := by
  rw [testField,mean_alias_zero,pair_square_mean_x,
    SU2WilsonAveragedHomogeneous.frameAverage_add,frameAverage_real,frameAverage_smul,
    SU2WilsonAveragedHomogeneous.frameAverage_add,frameAverage_real,frameAverage_smul]
  rfl

lemma mean_test_one (n : ℕ) (a b c : ℝ) (h : a^2+b^2+c^2=1) (x : Site 4 n) :
    mean (testField n a b c h) (x,1)=((2*a^2-1:ℝ):ℍ)+(2*a*b) • channelJ a b c h := by
  rw [testField,mean_alias_one,pair_square_mean_y,
    SU2WilsonAveragedHomogeneous.frameAverage_add,frameAverage_real,frameAverage_smul,
    SU2WilsonAveragedHomogeneous.frameAverage_add,frameAverage_real,frameAverage_smul]
  rfl

lemma parity_add_step (n : ℕ) (x : Site 4 (doubleIndex n)) (i : Fin 4) :
    parity (x+step i) i=1-parity x i := by
  apply Fin.ext
  have hv := MaxwellAveragedBlock.val_add_one_mod_two n (x i)
  simp only [parity,Pi.add_apply,step] at *
  change ((x i+1).val%2)=(1-(⟨(x i).val%2,by omega⟩:Fin 2)).val
  rw [hv]
  have hz : (x i).val%2=0 ∨ (x i).val%2=1 := by omega
  rcases hz with hz|hz <;> norm_num [hz,Nat.add_mod]

lemma aliasField_step_two {n : ℕ} (X Y : Fin 2 → SU2) (x : Site 4 (doubleIndex n))
    (μ : Fin 4) : aliasField n X Y (x+step 2,μ)=
      if μ=0 then X (1-parity x 2) else if μ=1 then Y (1-parity x 2) else 1 := by
  simp only [aliasField,parity_add_step]

lemma aliasField_two_step {n : ℕ} (X Y : Fin 2 → SU2) (x : Site 4 (doubleIndex n))
    (μ ν : Fin 4) : aliasField n X Y (x+step ν+step ν,μ)=aliasField n X Y (x,μ) := by
  by_cases hv : ν=2
  · subst ν
    have hp : parity (x+step 2+step 2) 2=parity x 2 := by
      rw [parity_add_step,parity_add_step]
      omega
    simp only [aliasField,hp]
  · simp only [aliasField,parity_add_step_of_ne _ ν 2 (Ne.symm hv)]

lemma test_face01 {n : ℕ} (a b c : ℝ) (h : a^2+b^2+c^2=1)
    (x : Site 4 (doubleIndex n)) :
    SU2WilsonBlockIntegration.potential (faceAlong (testField n a b c h) x 0 1)=2*(b^2-c^2)^2 := by
  have hp := (parity x 2).isLt
  have hg : faceAlong (testField n a b c h) x 0 1=
      xPair a b c h (parity x 2)*yPair a b c h (parity x 2)*
        (xPair a b c h (parity x 2))⁻¹*(yPair a b c h (parity x 2))⁻¹ := by
    simp [faceAlong,testField,aliasField,parity_add_step_of_ne]
  rw [hg]
  have he (i : Fin 2) :
      SU2WilsonBlockIntegration.potential (xPair a b c h i*yPair a b c h i*(xPair a b c h i)⁻¹*(yPair a b c h i)⁻¹)=
        2*(b^2-c^2)^2 := by
    have hc := SU2WilsonAveragedHomogeneous.normSq_group_commutator
      (xPair a b c h i) (yPair a b c h i)
    have hh : Quaternion.normSq
        (quaternion (xPair a b c h i)*quaternion (yPair a b c h i)-
          quaternion (yPair a b c h i)*quaternion (xPair a b c h i))=4*(b^2-c^2)^2 := by
      fin_cases i <;>
      norm_num [xPair,yPair,quaternion_unitPair,
        Quaternion.normSq_def',Quaternion.re_sub,Quaternion.imI_sub,Quaternion.imJ_sub,Quaternion.imK_sub,
        Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;> ring
    linarith only [hc,hh]
  exact he _

lemma test_face02 {n : ℕ} (a b c : ℝ) (h : a^2+b^2+c^2=1)
    (x : Site 4 (doubleIndex n)) :
    SU2WilsonBlockIntegration.potential (faceAlong (testField n a b c h) x 0 2)=2*c^2 := by
  simp only [faceAlong,testField,aliasField,Fin.reduceEq,ite_true,ite_false,
    parity_add_step,mul_one,inv_one,
    SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,
    quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star]
  generalize parity x 2=i
  fin_cases i <;>
    norm_num [xPair,
      quaternion_unitPair,Quaternion.re_mul,Quaternion.re_star,Quaternion.imI_star,
      Quaternion.imJ_star,Quaternion.imK_star] <;> nlinarith only [h]

lemma test_face12 {n : ℕ} (a b c : ℝ) (h : a^2+b^2+c^2=1)
    (x : Site 4 (doubleIndex n)) :
    SU2WilsonBlockIntegration.potential (faceAlong (testField n a b c h) x 1 2)=2*c^2 := by
  simp only [faceAlong,testField,aliasField,Fin.reduceEq,ite_true,ite_false,
    parity_add_step,mul_one,inv_one,
    SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,
    quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star]
  generalize parity x 2=i
  fin_cases i <;>
    norm_num [yPair,
      quaternion_unitPair,Quaternion.re_mul,Quaternion.re_star,Quaternion.imI_star,
      Quaternion.imJ_star,Quaternion.imK_star] <;> nlinarith only [h]

lemma test_face03 {n : ℕ} (a b c : ℝ) (h : a^2+b^2+c^2=1)
    (x : Site 4 (doubleIndex n)) :
    faceAlong (testField n a b c h) x 0 3=1 := by
  simp [faceAlong,testField,aliasField,parity_add_step_of_ne]

lemma test_face13 {n : ℕ} (a b c : ℝ) (h : a^2+b^2+c^2=1)
    (x : Site 4 (doubleIndex n)) :
    faceAlong (testField n a b c h) x 1 3=1 := by
  simp [faceAlong,testField,aliasField,parity_add_step_of_ne]

lemma test_face23 {n : ℕ} (a b c : ℝ) (h : a^2+b^2+c^2=1)
    (x : Site 4 (doubleIndex n)) :
    faceAlong (testField n a b c h) x 2 3=1 := by
  simp [faceAlong,testField,aliasField]

lemma rectangle_alias {n : ℕ} (X Y : Fin 2 → SU2) (x : Site 4 (doubleIndex n))
    (μ ν : Fin 4) :
    rectangleAlong (aliasField n X Y) x μ ν=
      (aliasField n X Y (x,μ))^2*(aliasField n X Y (x,ν))^2*
        ((aliasField n X Y (x,μ))^2)⁻¹*((aliasField n X Y (x,ν))^2)⁻¹ := by
  simp only [rectangleAlong,SU2WilsonAveragedCurvature.segment,aliasField_step_own,aliasField_two_step,pow_two]

lemma test_rectangle01 {n : ℕ} (a b c : ℝ) (h : a^2+b^2+c^2=1)
    (x : Site 4 (doubleIndex n)) :
    SU2WilsonBlockIntegration.potential (rectangleAlong (testField n a b c h) x 0 1)=32*a^4*(b^2-c^2)^2 := by
  rw [testField,rectangle_alias]
  simp only [aliasField,Fin.reduceEq,ite_true,ite_false]
  rw [commutator_potential_square]
  have hf := test_face01 a b c h x
  simp [faceAlong,testField,aliasField,parity_add_step_of_ne] at hf
  rw [hf]
  generalize parity x 2=i
  fin_cases i <;>
    norm_num [xPair,yPair,quaternion_unitPair] <;> ring

lemma test_rectangle02 {n : ℕ} (a b c : ℝ) (h : a^2+b^2+c^2=1)
    (x : Site 4 (doubleIndex n)) :
    rectangleAlong (testField n a b c h) x 0 2=1 := by
  rw [testField,rectangle_alias]
  simp [aliasField]

lemma test_rectangle12 {n : ℕ} (a b c : ℝ) (h : a^2+b^2+c^2=1)
    (x : Site 4 (doubleIndex n)) :
    rectangleAlong (testField n a b c h) x 1 2=1 := by
  rw [testField,rectangle_alias]
  simp [aliasField]

lemma test_rectangle03 {n : ℕ} (a b c : ℝ) (h : a^2+b^2+c^2=1)
    (x : Site 4 (doubleIndex n)) :
    rectangleAlong (testField n a b c h) x 0 3=1 := by
  rw [testField,rectangle_alias]
  simp [aliasField]

lemma test_rectangle13 {n : ℕ} (a b c : ℝ) (h : a^2+b^2+c^2=1)
    (x : Site 4 (doubleIndex n)) :
    rectangleAlong (testField n a b c h) x 1 3=1 := by
  rw [testField,rectangle_alias]
  simp [aliasField]

lemma test_rectangle23 {n : ℕ} (a b c : ℝ) (h : a^2+b^2+c^2=1)
    (x : Site 4 (doubleIndex n)) :
    rectangleAlong (testField n a b c h) x 2 3=1 := by
  rw [testField,rectangle_alias]
  simp [aliasField]

lemma polar_commutator (p q : ℍ) (hp : p≠0) (hq : q≠0) :
    SU2WilsonBlockIntegration.potential
      (SU2WilsonAveragedJets.polar p*SU2WilsonAveragedJets.polar q*
        (SU2WilsonAveragedJets.polar p)⁻¹*(SU2WilsonAveragedJets.polar q)⁻¹)=
      Quaternion.normSq (p*q-q*p)/(2*Quaternion.normSq p*Quaternion.normSq q) := by
  have he : quaternion (SU2WilsonAveragedJets.polar p)*quaternion (SU2WilsonAveragedJets.polar q)-
      quaternion (SU2WilsonAveragedJets.polar q)*quaternion (SU2WilsonAveragedJets.polar p)=
        (‖p‖⁻¹*‖q‖⁻¹) • (p*q-q*p) := by
    rw [SU2WilsonAveragedJets.quaternion_polar hp,SU2WilsonAveragedJets.quaternion_polar hq]
    simp only [mul_smul_comm,smul_mul_assoc,smul_smul,smul_sub]
    rw [mul_comm ‖q‖⁻¹ ‖p‖⁻¹]
  have hc := SU2WilsonAveragedHomogeneous.normSq_group_commutator
    (SU2WilsonAveragedJets.polar p) (SU2WilsonAveragedJets.polar q)
  rw [he,Quaternion.normSq_smul] at hc
  have hp0 := norm_ne_zero_iff.mpr hp
  have hq0 := norm_ne_zero_iff.mpr hq
  rw [Quaternion.normSq_eq_norm_mul_self p,Quaternion.normSq_eq_norm_mul_self q]
  apply (eq_div_iff (by positivity : 2*(‖p‖*‖p‖)*(‖q‖*‖q‖)≠0)).2
  field_simp at hc
  nlinarith only [hc]

lemma normSq_scalar_pure (z r : ℝ) (q : ℍ) (hq : q.re=0) :
    Quaternion.normSq ((z:ℍ)+r • q)=z^2+r^2*Quaternion.normSq q := by
  simp only [Quaternion.normSq_def',Quaternion.re_add,Quaternion.imI_add,
    Quaternion.imJ_add,Quaternion.imK_add,Quaternion.re_coe,Quaternion.imI_coe,
    Quaternion.imJ_coe,Quaternion.imK_coe,Quaternion.re_smul,Quaternion.imI_smul,
    Quaternion.imJ_smul,Quaternion.imK_smul,hq,smul_eq_mul]
  ring

lemma normSq_affine_commutator (z r : ℝ) (p q : ℍ) :
    Quaternion.normSq (((z:ℍ)+r • p)*((z:ℍ)+r • q)-((z:ℍ)+r • q)*((z:ℍ)+r • p))=
      r^4*Quaternion.normSq (p*q-q*p) := by
  have he : ((z:ℍ)+r • p)*((z:ℍ)+r • q)-((z:ℍ)+r • q)*((z:ℍ)+r • p)=
      r^2 • (p*q-q*p) := by
    simp only [add_mul,mul_add,Quaternion.coe_mul_eq_smul,Quaternion.mul_coe_eq_smul,
      mul_smul_comm,smul_mul_assoc,smul_smul,smul_sub]
    module
  rw [he,Quaternion.normSq_smul]
  ring

def gram0 (a b c : ℝ) : ℝ := a^4+a^2*c^2+b^2*(a^2+2*c^2)^2
def gram1 (a b c : ℝ) : ℝ := a^4+a^2*b^2+c^2*(a^2+2*b^2)^2
def gram01 (a b c : ℝ) : ℝ := b*c*(a^2+(a^2+2*c^2)*(a^2+2*b^2))
def radius0 (a b c : ℝ) : ℝ := (2*a^2-1)^2+4*a^2*b^2*gram0 a b c
def radius1 (a b c : ℝ) : ℝ := (2*a^2-1)^2+4*a^2*b^2*gram1 a b c

def mean0 (a b c : ℝ) (h : a^2+b^2+c^2=1) : ℍ :=
  ((2*a^2-1:ℝ):ℍ)+(2*a*b) • channelI a b c h

def mean1 (a b c : ℝ) (h : a^2+b^2+c^2=1) : ℍ :=
  ((2*a^2-1:ℝ):ℍ)+(2*a*b) • channelJ a b c h

lemma normSq_mean0 (a b c : ℝ) (h : a^2+b^2+c^2=1) :
    Quaternion.normSq (mean0 a b c h)=radius0 a b c := by
  rw [mean0,normSq_scalar_pure _ _ _ (channelI_pure a b c h),(channel_gram a b c h).1]
  unfold radius0 gram0
  ring

lemma normSq_mean1 (a b c : ℝ) (h : a^2+b^2+c^2=1) :
    Quaternion.normSq (mean1 a b c h)=radius1 a b c := by
  rw [mean1,normSq_scalar_pure _ _ _ (channelJ_pure a b c h),(channel_gram a b c h).2.1]
  unfold radius1 gram1
  ring

lemma mean0_ne_zero (a b c : ℝ) (h : a^2+b^2+c^2=1) (ha : 2*a^2-1≠0) :
    mean0 a b c h≠0 := by
  intro hm
  have hr := congrArg QuaternionAlgebra.re hm
  simp only [mean0,Quaternion.re_add,Quaternion.re_coe,Quaternion.re_smul,
    channelI_pure,smul_eq_mul,mul_zero,add_zero,Quaternion.re_zero] at hr
  exact ha hr

lemma mean1_ne_zero (a b c : ℝ) (h : a^2+b^2+c^2=1) (ha : 2*a^2-1≠0) :
    mean1 a b c h≠0 := by
  intro hm
  have hr := congrArg QuaternionAlgebra.re hm
  simp only [mean1,Quaternion.re_add,Quaternion.re_coe,Quaternion.re_smul,
    channelJ_pure,smul_eq_mul,mul_zero,add_zero,Quaternion.re_zero] at hr
  exact ha hr

lemma potential_polar_means (a b c : ℝ) (h : a^2+b^2+c^2=1) (ha : 2*a^2-1≠0) :
    SU2WilsonBlockIntegration.potential
      (SU2WilsonAveragedJets.polar (mean0 a b c h)*SU2WilsonAveragedJets.polar (mean1 a b c h)*
        (SU2WilsonAveragedJets.polar (mean0 a b c h))⁻¹*(SU2WilsonAveragedJets.polar (mean1 a b c h))⁻¹)=
      32*a^4*b^4*(gram0 a b c*gram1 a b c-gram01 a b c^2)/(radius0 a b c*radius1 a b c) := by
  rw [polar_commutator _ _ (mean0_ne_zero a b c h ha) (mean1_ne_zero a b c h ha),
    normSq_mean0,normSq_mean1,mean0,mean1,normSq_affine_commutator,
    SU2WilsonAveragedHomogeneous.normSq_commutator_pure (channelI_pure a b c h) (channelJ_pure a b c h),
    (channel_gram a b c h).1,(channel_gram a b c h).2.1,(channel_gram a b c h).2.2]
  unfold gram0 gram1 gram01
  ring

def coarseTuple (a b c : ℝ) (h : a^2+b^2+c^2=1) : Fin 4 → SU2 :=
  ![SU2WilsonAveragedJets.polar (mean0 a b c h),SU2WilsonAveragedJets.polar (mean1 a b c h),1,1]

lemma block_test (n : ℕ) (a b c : ℝ) (h : a^2+b^2+c^2=1) :
    SU2WilsonAveragedJets.block (testField n a b c h)=fun l=>coarseTuple a b c h l.2 := by
  funext ⟨x,μ⟩
  fin_cases μ
  · exact congrArg SU2WilsonAveragedJets.polar (mean_test_zero n a b c h x)
  · exact congrArg SU2WilsonAveragedJets.polar (mean_test_one n a b c h x)
  · change SU2WilsonAveragedJets.polar (mean (testField n a b c h) (x,2))=1
    rw [testField,mean_alias_other _ _ _ 2 (by decide) (by decide),SU2WilsonAveragedJets.polar_one]
  · change SU2WilsonAveragedJets.polar (mean (testField n a b c h) (x,3))=1
    rw [testField,mean_alias_other _ _ _ 3 (by decide) (by decide),SU2WilsonAveragedJets.polar_one]

lemma potential_one : SU2WilsonBlockIntegration.potential (1:SU2)=0 := by
  rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,quaternion_one]
  norm_num

attribute [local simp] potential_one

lemma totalAction_test (n : ℕ) (a b c : ℝ) (h : a^2+b^2+c^2=1) :
    SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (testField n a b c h)=
      (Fintype.card (Site 4 n):ℝ)*(32*(b^2-c^2)^2+64*c^2) := by
  have he (x : Site 4 (doubleIndex n)) :
      (∑p : Plane 4,SU2WilsonBlockIntegration.potential (faceAlong (testField n a b c h) x p.1.1 p.1.2))=
        2*(b^2-c^2)^2+4*c^2 := by
    rw [PathBlock.sum_plane_four]
    simp only [test_face01,test_face02,test_face12,test_face03,test_face13,test_face23]
    simp
    ring
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply,Fintype.sum_prod_type]
  simp_rw [←faceAlong_eq_holonomy]
  simp_rw [he]
  simp only [sum_const,card_univ,nsmul_eq_mul,SU2WilsonAveragedHomogeneous.card_double_site,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma quartic_test (n : ℕ) (a b c : ℝ) (h : a^2+b^2+c^2=1) :
    (∑p : Plaquette 4 (doubleIndex n),
      SU2WilsonBlockIntegration.potential (holonomy (fun i=>testField n a b c h (linkAt p i)))^2)=
      (Fintype.card (Site 4 n):ℝ)*(64*(b^2-c^2)^4+128*c^4) := by
  have he (x : Site 4 (doubleIndex n)) :
      (∑p : Plane 4,SU2WilsonBlockIntegration.potential (faceAlong (testField n a b c h) x p.1.1 p.1.2)^2)=
        4*(b^2-c^2)^4+8*c^4 := by
    rw [PathBlock.sum_plane_four]
    simp only [test_face01,test_face02,test_face12,test_face03,test_face13,test_face23]
    simp
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [←faceAlong_eq_holonomy]
  simp_rw [he]
  simp only [sum_const,card_univ,nsmul_eq_mul,SU2WilsonAveragedHomogeneous.card_double_site,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma coherent_test (n : ℕ) (a b c : ℝ) (h : a^2+b^2+c^2=1) :
    coherentLoopAction (testField n a b c h)=
      (Fintype.card (Site 4 n):ℝ)*(32*a^4*(b^2-c^2)^2) := by
  have he (x : Site 4 (doubleIndex n)) :
      (∑p : Plane 4,SU2WilsonBlockIntegration.potential (rectangleAlong (testField n a b c h) x p.1.1 p.1.2))=
        32*a^4*(b^2-c^2)^2 := by
    rw [PathBlock.sum_plane_four]
    simp only [test_rectangle01,test_rectangle02,test_rectangle12,test_rectangle03,test_rectangle13,test_rectangle23]
    simp
  rw [coherentLoopAction_eq_rectangles,Fintype.sum_prod_type]
  simp_rw [he]
  simp only [sum_const,card_univ,nsmul_eq_mul,SU2WilsonAveragedHomogeneous.card_double_site,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma blockedAction_test (n : ℕ) (a b c : ℝ) (h : a^2+b^2+c^2=1) (ha : 2*a^2-1≠0) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (SU2WilsonAveragedJets.block (testField n a b c h))=
      (Fintype.card (Site 4 n):ℝ)*
        (32*a^4*b^4*(gram0 a b c*gram1 a b c-gram01 a b c^2)/(radius0 a b c*radius1 a b c)) := by
  rw [block_test,SU2WilsonAveragedHomogeneous.action_constant]
  congr 1
  rw [SU2WilsonAveragedHomogeneous.commutatorAction,PathBlock.sum_plane_four]
  simpa [coarseTuple] using potential_polar_means a b c h ha

namespace Payment
open Polynomial Filter
open scoped Topology


def den : ℝ[X] := 1+X^2+X^3
def an : ℝ[X] := (1-X^2-X^3)^2
def bn : ℝ[X] := 4*X^2
def cn : ℝ[X] := 4*X^3
def g0 : ℝ[X] := (an^2+an*cn)*den^2+bn*(an+2*cn)^2
def g1 : ℝ[X] := (an^2+an*bn)*den^2+cn*(an+2*bn)^2
def off : ℝ[X] := an*den^2+(an+2*cn)*(an+2*bn)
def cross : ℝ[X] := g0*g1-bn*cn*off^2
def r0 : ℝ[X] := (2*an-den^2)^2*den^6+4*an*bn*g0
def r1 : ℝ[X] := (2*an-den^2)^2*den^6+4*an*bn*g1
def p : ℝ[X] := 32*an^2*(bn^2*cross*den^8-(bn-cn)^2*r0*r1)

lemma p_low (i : Fin 6) : p.coeff i=if i=5 then 1024 else 0 := by
  unfold p cross r0 r1 g0 g1 off an bn cn den
  conv_lhs => arg 1; ring_nf
  fin_cases i <;> norm_num [Fin.ext_iff]


def tail : ℝ[X] := p.divX.divX.divX.divX.divX

lemma factor_tail : p=X^5*tail := by
  have h0 : p.coeff 0=0 := p_low 0
  have h1 : p.divX.coeff 0=0 := by simpa using p_low 1
  have h2 : p.divX.divX.coeff 0=0 := by simpa using p_low 2
  have h3 : p.divX.divX.divX.coeff 0=0 := by simpa using p_low 3
  have h4 : p.divX.divX.divX.divX.coeff 0=0 := by simpa using p_low 4
  have e0 := p.X_mul_divX_add
  have e1 := p.divX.X_mul_divX_add
  have e2 := p.divX.divX.X_mul_divX_add
  have e3 := p.divX.divX.divX.X_mul_divX_add
  have e4 := p.divX.divX.divX.divX.X_mul_divX_add
  simp only [h0,h1,h2,h3,h4,map_zero,add_zero] at e0 e1 e2 e3 e4
  rw [←e0,←e1,←e2,←e3,←e4]
  unfold tail
  ring

lemma tail_zero : tail.eval 0=1024 := by
  rw [←Polynomial.coeff_zero_eq_eval_zero]
  simpa [tail,Polynomial.coeff_divX] using p_low 5

def artifact (s : ℝ) : ℝ := p.eval (s^2)/(den.eval (s^2)^8*r0.eval (s^2)*r1.eval (s^2))

lemma artifact_factor (s : ℝ) : artifact s=
    s^10*(tail.eval (s^2)/(den.eval (s^2)^8*r0.eval (s^2)*r1.eval (s^2))) := by
  unfold artifact
  conv_lhs => arg 1; rw [factor_tail]
  simp only [eval_mul,eval_pow,eval_X]
  ring

lemma scaled_artifact_limit :
    Tendsto (fun s : ℝ => artifact s/s^10) (𝓝[≠] 0) (𝓝 1024) := by
  have ht : ContinuousAt (fun s : ℝ => tail.eval (s^2)) 0 :=
    tail.continuousAt.comp (continuousAt_id.pow 2)
  have hd : ContinuousAt (fun s : ℝ => den.eval (s^2)^8*r0.eval (s^2)*r1.eval (s^2)) 0 := by
    exact (((den.continuousAt.comp (continuousAt_id.pow 2)).pow 8).mul
      (r0.continuousAt.comp (continuousAt_id.pow 2))).mul (r1.continuousAt.comp (continuousAt_id.pow 2))
  have hn : den.eval (0^2)^8*r0.eval (0^2)*r1.eval (0^2)≠0 := by
    norm_num [den,r0,r1,g0,g1,an,bn,cn]
  have hh := ((ht.div hd hn).tendsto).mono_left (show 𝓝[≠] (0:ℝ)≤𝓝 0 from inf_le_left)
  have hc : Tendsto (fun s : ℝ =>
      tail.eval (s^2)/(den.eval (s^2)^8*r0.eval (s^2)*r1.eval (s^2))) (𝓝[≠] 0) (𝓝 1024) := by
    have he : tail.eval (0^2)/(den.eval (0^2)^8*r0.eval (0^2)*r1.eval (0^2))=1024 := by
      norm_num [tail_zero,den,r0,r1,g0,g1,an,bn,cn]
    simp only [Pi.div_apply,he] at hh
    convert! hh using 1
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s≠0 := hs
  rw [artifact_factor]
  field_simp


end Payment


def stereoDen (s : ℝ) : ℝ := 1+s^4+s^6
def stereoA (s : ℝ) : ℝ := (1-s^4-s^6)/stereoDen s
def stereoB (s : ℝ) : ℝ := 2*s^2/stereoDen s
def stereoC (s : ℝ) : ℝ := 2*s^3/stereoDen s

lemma stereoDen_pos (s : ℝ) : 0<stereoDen s := by
  unfold stereoDen
  positivity

lemma stereo_unit (s : ℝ) : stereoA s^2+stereoB s^2+stereoC s^2=1 := by
  unfold stereoA stereoB stereoC stereoDen
  have hd := ne_of_gt (stereoDen_pos s)
  dsimp only [stereoDen] at hd
  field_simp; ring

def stereoField (n : ℕ) (s : ℝ) : Link 4 (doubleIndex n) → SU2 :=
  testField n (stereoA s) (stereoB s) (stereoC s) (stereo_unit s)

namespace Payment

lemma eval_den (s : ℝ) : den.eval (s^2)=stereoDen s := by simp [den,stereoDen];ring

lemma stereoA_sq (s : ℝ) : stereoA s^2=an.eval (s^2)/den.eval (s^2)^2 := by
  simp only [an,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X,eval_den]
  unfold stereoA
  field_simp

lemma stereoB_sq (s : ℝ) : stereoB s^2=bn.eval (s^2)/den.eval (s^2)^2 := by
  simp only [bn,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,eval_den]
  unfold stereoB
  field_simp; ring

lemma stereoC_sq (s : ℝ) : stereoC s^2=cn.eval (s^2)/den.eval (s^2)^2 := by
  simp only [cn,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,eval_den]
  unfold stereoC
  field_simp; ring

lemma stereo_gram0 (s : ℝ) :
    gram0 (stereoA s) (stereoB s) (stereoC s)=g0.eval (s^2)/den.eval (s^2)^6 := by
  have hd : den.eval (s^2)≠0 := by rw [eval_den];exact ne_of_gt (stereoDen_pos s)
  unfold gram0
  rw [show stereoA s^4=(stereoA s^2)^2 by ring,stereoA_sq,stereoB_sq,stereoC_sq]
  simp only [g0,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_ofNat]
  field_simp

lemma stereo_gram1 (s : ℝ) :
    gram1 (stereoA s) (stereoB s) (stereoC s)=g1.eval (s^2)/den.eval (s^2)^6 := by
  have hd : den.eval (s^2)≠0 := by rw [eval_den];exact ne_of_gt (stereoDen_pos s)
  unfold gram1
  rw [show stereoA s^4=(stereoA s^2)^2 by ring,stereoA_sq,stereoB_sq,stereoC_sq]
  simp only [g1,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_ofNat]
  field_simp

lemma stereo_gram01_sq (s : ℝ) :
    gram01 (stereoA s) (stereoB s) (stereoC s)^2=
      bn.eval (s^2)*cn.eval (s^2)*off.eval (s^2)^2/den.eval (s^2)^12 := by
  have hd : den.eval (s^2)≠0 := by rw [eval_den];exact ne_of_gt (stereoDen_pos s)
  unfold gram01
  rw [mul_pow,mul_pow,stereoA_sq,stereoB_sq,stereoC_sq]
  simp only [off,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_ofNat]
  field_simp

lemma stereo_radius0 (s : ℝ) :
    radius0 (stereoA s) (stereoB s) (stereoC s)=r0.eval (s^2)/den.eval (s^2)^10 := by
  have hd : den.eval (s^2)≠0 := by rw [eval_den];exact ne_of_gt (stereoDen_pos s)
  unfold radius0
  rw [stereoA_sq,stereoB_sq,stereo_gram0]
  simp only [r0,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_ofNat]
  field_simp

lemma stereo_radius1 (s : ℝ) :
    radius1 (stereoA s) (stereoB s) (stereoC s)=r1.eval (s^2)/den.eval (s^2)^10 := by
  have hd : den.eval (s^2)≠0 := by rw [eval_den];exact ne_of_gt (stereoDen_pos s)
  unfold radius1
  rw [stereoA_sq,stereoB_sq,stereo_gram1]
  simp only [r1,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_ofNat]
  field_simp

lemma stereo_artifact (s : ℝ) (h0 : r0.eval (s^2)≠0) (h1 : r1.eval (s^2)≠0) :
    32*stereoA s^4*stereoB s^4*
        (gram0 (stereoA s) (stereoB s) (stereoC s)*gram1 (stereoA s) (stereoB s) (stereoC s)-
          gram01 (stereoA s) (stereoB s) (stereoC s)^2)/
        (radius0 (stereoA s) (stereoB s) (stereoC s)*radius1 (stereoA s) (stereoB s) (stereoC s))-
        32*stereoA s^4*(stereoB s^2-stereoC s^2)^2=artifact s := by
  have hd : den.eval (s^2)≠0 := by rw [eval_den];exact ne_of_gt (stereoDen_pos s)
  have ha4 : stereoA s^4=(stereoA s^2)^2 := by ring
  have hb4 : stereoB s^4=(stereoB s^2)^2 := by ring
  simp only [ha4,hb4,stereo_radius0,stereo_radius1,stereo_gram0,stereo_gram1,
    stereo_gram01_sq,stereoA_sq,stereoB_sq,stereoC_sq]
  simp only [artifact,p,cross,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_ofNat]
  field_simp

end Payment


lemma action_difference_stereo (n : ℕ) (s : ℝ)
    (ha : 2*stereoA s^2-1≠0) (h0 : Payment.r0.eval (s^2)≠0) (h1 : Payment.r1.eval (s^2)≠0) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (SU2WilsonAveragedJets.block (stereoField n s))-
      coherentLoopAction (stereoField n s)=(Fintype.card (Site 4 n):ℝ)*Payment.artifact s := by
  unfold stereoField
  rw [blockedAction_test _ _ _ _ _ ha,coherent_test,←mul_sub,Payment.stereo_artifact s h0 h1]

lemma quartic_stereo_factor (n : ℕ) (s : ℝ) :
    (∑p : Plaquette 4 (doubleIndex n),
      SU2WilsonBlockIntegration.potential (holonomy (fun i=>stereoField n s (linkAt p i)))^2)=
      (Fintype.card (Site 4 n):ℝ)*s^12*
        (16384*s^4*(1-s^2)^4/stereoDen s^8+2048/stereoDen s^4) := by
  unfold stereoField
  rw [quartic_test]
  unfold stereoB stereoC
  field_simp; ring


@[fun_prop] lemma continuous_stereoDen : Continuous stereoDen := by
  unfold stereoDen
  fun_prop

@[fun_prop] lemma continuous_stereoA : Continuous stereoA := by
  have hn : Continuous (fun s : ℝ => 1-s^4-s^6) := by fun_prop
  exact hn.div continuous_stereoDen (fun s => ne_of_gt (stereoDen_pos s))

@[fun_prop] lemma continuous_stereoB : Continuous stereoB := by
  unfold stereoB
  exact ((continuous_const.mul (continuous_id.pow 2)).div continuous_stereoDen (fun s=>ne_of_gt (stereoDen_pos s)))

@[fun_prop] lemma continuous_stereoC : Continuous stereoC := by
  unfold stereoC
  exact ((continuous_const.mul (continuous_id.pow 3)).div continuous_stereoDen (fun s=>ne_of_gt (stereoDen_pos s)))

lemma regular_eventually : ∀ᶠ s : ℝ in 𝓝 0,
    2*stereoA s^2-1≠0 ∧ Payment.r0.eval (s^2)≠0 ∧ Payment.r1.eval (s^2)≠0 ∧
    1/4<radius0 (stereoA s) (stereoB s) (stereoC s) ∧
    1/4<radius1 (stereoA s) (stereoB s) (stereoC s) := by
  have hz : Tendsto (fun s : ℝ=>2*stereoA s^2-1) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun s : ℝ=>2*stereoA s^2-1) := by fun_prop
    convert! hc.tendsto 0 using 1; norm_num [stereoA,stereoDen]
  have hr0 : Tendsto (fun s : ℝ=>Payment.r0.eval (s^2)) (𝓝 0) (𝓝 1) := by
    convert! ((Payment.r0.continuous.comp (continuous_id.pow 2)).tendsto 0) using 1;
      norm_num [Payment.r0,Payment.den,Payment.g0,Payment.an,Payment.bn,Payment.cn]
  have hr1 : Tendsto (fun s : ℝ=>Payment.r1.eval (s^2)) (𝓝 0) (𝓝 1) := by
    convert! ((Payment.r1.continuous.comp (continuous_id.pow 2)).tendsto 0) using 1;
      norm_num [Payment.r1,Payment.den,Payment.g1,Payment.an,Payment.bn,Payment.cn]
  have hq0 : Tendsto (fun s : ℝ=>radius0 (stereoA s) (stereoB s) (stereoC s)) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun s : ℝ=>radius0 (stereoA s) (stereoB s) (stereoC s)) := by
      unfold radius0 gram0
      fun_prop
    convert! hc.tendsto 0 using 1; norm_num [radius0,gram0,stereoA,stereoB,stereoC,stereoDen]
  have hq1 : Tendsto (fun s : ℝ=>radius1 (stereoA s) (stereoB s) (stereoC s)) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun s : ℝ=>radius1 (stereoA s) (stereoB s) (stereoC s)) := by
      unfold radius1 gram1
      fun_prop
    convert! hc.tendsto 0 using 1; norm_num [radius1,gram1,stereoA,stereoB,stereoC,stereoDen]
  filter_upwards [hz.eventually (eventually_ne_nhds one_ne_zero),
    hr0.eventually (eventually_ne_nhds one_ne_zero),hr1.eventually (eventually_ne_nhds one_ne_zero),
    hq0.eventually (eventually_gt_nhds (by norm_num : (1/4:ℝ)<1)),
    hq1.eventually (eventually_gt_nhds (by norm_num : (1/4:ℝ)<1))] with s hz hr0 hr1 hq0 hq1
  exact ⟨hz,hr0,hr1,hq0,hq1⟩

lemma mean_stereo_regular (n : ℕ) (s : ℝ)
    (h0 : 1/4<radius0 (stereoA s) (stereoB s) (stereoC s))
    (h1 : 1/4<radius1 (stereoA s) (stereoB s) (stereoC s)) :
    ∀l : Link 4 n,(1/2:ℝ)<‖mean (stereoField n s) l‖ := by
  rintro ⟨x,μ⟩
  fin_cases μ
  · change 1/2<‖mean (stereoField n s) (x,(0:Fin 4))‖
    rw [stereoField,mean_test_zero]
    have hh := normSq_mean0 (stereoA s) (stereoB s) (stereoC s) (stereo_unit s)
    rw [Quaternion.normSq_eq_norm_mul_self] at hh
    change 1/2<‖mean0 (stereoA s) (stereoB s) (stereoC s) (stereo_unit s)‖
    nlinarith only [h0,hh,norm_nonneg (mean0 (stereoA s) (stereoB s) (stereoC s) (stereo_unit s))]
  · change 1/2<‖mean (stereoField n s) (x,(1:Fin 4))‖
    rw [stereoField,mean_test_one]
    have hh := normSq_mean1 (stereoA s) (stereoB s) (stereoC s) (stereo_unit s)
    rw [Quaternion.normSq_eq_norm_mul_self] at hh
    change 1/2<‖mean1 (stereoA s) (stereoB s) (stereoC s) (stereo_unit s)‖
    nlinarith only [h1,hh,norm_nonneg (mean1 (stereoA s) (stereoB s) (stereoC s) (stereo_unit s))]
  · change 1/2<‖mean (stereoField n s) (x,(2:Fin 4))‖
    rw [stereoField,testField,mean_alias_other _ _ _ 2 (by decide) (by decide),norm_one]
    norm_num
  · change 1/2<‖mean (stereoField n s) (x,(3:Fin 4))‖
    rw [stereoField,testField,mean_alias_other _ _ _ 3 (by decide) (by decide),norm_one]
    norm_num

def quarticCoefficient (s : ℝ) : ℝ := 16384*s^4*(1-s^2)^4/stereoDen s^8+2048/stereoDen s^4

@[fun_prop] lemma continuous_quarticCoefficient : Continuous quarticCoefficient := by
  unfold quarticCoefficient
  have h₁ := (by fun_prop : Continuous (fun s:ℝ=>16384*s^4*(1-s^2)^4)).div
    (continuous_stereoDen.pow 8) (fun s => pow_ne_zero 8 (ne_of_gt (stereoDen_pos s)))
  have h₂ := (continuous_const (y := (2048:ℝ))).div (continuous_stereoDen.pow 4)
    (fun s => pow_ne_zero 4 (ne_of_gt (stereoDen_pos s)))
  exact h₁.add h₂

lemma fine_action_tendsto (n : ℕ) :
    Tendsto (fun s:ℝ=>SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (stereoField n s))
      (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun s : ℝ=>
      (Fintype.card (Site 4 n):ℝ)*(32*(stereoB s^2-stereoC s^2)^2+64*stereoC s^2)) := by fun_prop
  simp only [stereoField,totalAction_test]
  convert! hc.tendsto 0 using 1; norm_num [stereoB,stereoC,stereoDen]



/-- The actual signed polar correction has order ten in this family. -/
theorem correction_scaled_limit (n : ℕ) :
    Tendsto (fun s : ℝ =>
      (SU2WilsonAssembly.ScaleTwo.totalAction n (SU2WilsonAveragedJets.block (stereoField n s))-
        coherentLoopAction (stereoField n s))/s^10) (𝓝[≠] 0)
      (𝓝 ((Fintype.card (Site 4 n):ℝ)*1024)) := by
  have hc := (tendsto_const_nhds (x := (Fintype.card (Site 4 n):ℝ))).mul Payment.scaled_artifact_limit
  apply hc.congr'
  filter_upwards [regular_eventually.filter_mono (show 𝓝[≠] (0:ℝ)≤𝓝 0 from inf_le_left)] with s hs
  rw [action_difference_stereo n s hs.1 hs.2.1 hs.2.2.1]
  ring

/-- The quartic curvature budget has order twelve in the same actual family. -/
theorem quartic_scaled_limit (n : ℕ) :
    Tendsto (fun s : ℝ =>
      (∑p : Plaquette 4 (doubleIndex n),
        SU2WilsonBlockIntegration.potential (holonomy (fun i=>stereoField n s (linkAt p i)))^2)/s^12)
      (𝓝[≠] 0) (𝓝 ((Fintype.card (Site 4 n):ℝ)*2048)) := by
  have ht : Tendsto quarticCoefficient (𝓝 0) (𝓝 2048) := by
    convert! continuous_quarticCoefficient.tendsto 0 using 1;
      norm_num [quarticCoefficient,stereoDen]
  have hc := (tendsto_const_nhds (x := (Fintype.card (Site 4 n):ℝ))).mul
    (ht.mono_left (show 𝓝[≠] (0:ℝ)≤𝓝 0 from inf_le_left))
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s≠0 := hs
  rw [quartic_stereo_factor]
  unfold quarticCoefficient
  field_simp

/-- Quartic curvature alone cannot pay the correction from coherent loops
    to the actual polar coarse connection, even for regular small fields. -/
theorem no_uniform_quartic_payment (n : ℕ) (K δ : ℝ) (hδ : 0<δ) :
    ∃ U : Link 4 (doubleIndex n) → SU2,
      SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U<δ ∧
      (∀l : Link 4 n,(1/2:ℝ)<‖mean U l‖) ∧
      coherentLoopAction U+K*(∑p : Plaquette 4 (doubleIndex n),
        SU2WilsonBlockIntegration.potential (holonomy (fun i=>U (linkAt p i)))^2)<
        SU2WilsonAssembly.ScaleTwo.totalAction n (SU2WilsonAveragedJets.block U) := by
  have hA : ∀ᶠ s : ℝ in 𝓝[≠] 0,(512:ℝ)<Payment.artifact s/s^10 :=
    Payment.scaled_artifact_limit.eventually (eventually_gt_nhds (by norm_num : (512:ℝ)<1024))
  have hKlim : Tendsto (fun s : ℝ=>K*s^2*quarticCoefficient s) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ=>K*s^2*quarticCoefficient s) := by fun_prop
    simpa [quarticCoefficient,stereoDen] using hc.tendsto 0
  have hK : ∀ᶠ s : ℝ in 𝓝[≠] 0,K*s^2*quarticCoefficient s<512 :=
    (hKlim.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<512))).filter_mono inf_le_left
  have hpaid : ∀ᶠ s : ℝ in 𝓝[≠] 0,K*s^12*quarticCoefficient s<Payment.artifact s := by
    filter_upwards [hA,hK,self_mem_nhdsWithin] with s ha hk hs
    have hs0 : s≠0 := hs
    have hp : 0<s^10 := by positivity
    have hpK : K*s^12*quarticCoefficient s<512*s^10 := by
      convert! mul_lt_mul_of_pos_right hk hp using 1 <;> ring
    exact hpK.trans ((lt_div_iff₀ hp).1 ha)
  have hf : ∀ᶠ s : ℝ in 𝓝[≠] 0,
      SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (stereoField n s)<δ :=
    ((fine_action_tendsto n).eventually (eventually_lt_nhds hδ)).filter_mono inf_le_left
  have hr : ∀ᶠ s : ℝ in 𝓝[≠] 0,
      2*stereoA s^2-1≠0 ∧ Payment.r0.eval (s^2)≠0 ∧ Payment.r1.eval (s^2)≠0 ∧
      1/4<radius0 (stereoA s) (stereoB s) (stereoC s) ∧
      1/4<radius1 (stereoA s) (stereoB s) (stereoC s) := regular_eventually.filter_mono inf_le_left
  obtain ⟨s,hsf,hsr,hsp⟩ := (hf.and (hr.and hpaid)).exists
  refine ⟨stereoField n s,hsf,mean_stereo_regular n s hsr.2.2.2.1 hsr.2.2.2.2,?_⟩
  have hcard : 0<(Fintype.card (Site 4 n):ℝ) := by exact_mod_cast Fintype.card_pos
  have hscaled := mul_lt_mul_of_pos_left hsp hcard
  have hd := action_difference_stereo n s hsr.1 hsr.2.1 hsr.2.2.1
  rw [quartic_stereo_factor]
  unfold quarticCoefficient at hscaled
  nlinarith only [hscaled,hd]

/-! ## Site reflection of the ordered path mean -/

open SU2WilsonAveragedKernel (frame)

section ReflectionGeometry
variable {E : Type*} [Group E]

/-- Site reflection in coordinate one (the second coordinate). -/
def reflectSecondSite {n : ℕ} (x : Site 4 n) : Site 4 n:=Function.update x 1 (-x 1)

lemma reflectSecondSite_involutive {n : ℕ} (x : Site 4 n) :
    reflectSecondSite (reflectSecondSite x)=x := by
  ext i
  by_cases hi : i=1 <;> simp [reflectSecondSite,hi]

lemma reflectSecondSite_sub_step {n : ℕ} (x : Site 4 n) :
    reflectSecondSite (x-step 1)=reflectSecondSite x+step 1 := by
  ext i
  by_cases hi : i=1
  · simp [reflectSecondSite,hi,step]
    ring
  · simp [reflectSecondSite,hi,step]

/-- Tangential links reflect directly; normal links reverse and invert. -/
def reflectSecond {n : ℕ} (U : Link 4 n → E) : Link 4 n → E:=fun l=>
  if l.2=1 then (U (reflectSecondSite l.1-step 1,l.2))⁻¹ else U (reflectSecondSite l.1,l.2)

lemma reflectSecond_involutive {n : ℕ} (U : Link 4 n → E) :
    reflectSecond (reflectSecond U)=U := by
  ext l
  rcases l with ⟨x,μ⟩
  by_cases hl : μ=1 <;>
    simp [reflectSecond,hl,reflectSecondSite_sub_step,reflectSecondSite_involutive]

lemma reflectSecond_alias (n : ℕ) (X Y : Fin 2 → E) :
    reflectSecond (aliasField n X Y)=aliasField n X (fun b=>(Y b)⁻¹) := by
  funext l
  rcases l with ⟨x,μ⟩
  fin_cases μ <;>
    simp [reflectSecond,reflectSecondSite,aliasField,parity,step]

end ReflectionGeometry

/-- The K-axis unit quaternion in the reflection witness. -/
def reflectionThird (c s : ℝ) (h : c^2+s^2=1) : SU2:=
  unitOfNormSq (⟨c,0,0,s⟩ : ℍ) (by simpa only [Quaternion.normSq_def',zero_pow (by decide : 2≠0),add_zero,zero_add] using h)

/-- An actual even-torus field whose ordered mean fails reflection covariance. -/
def reflectionField (n : ℕ) (c s : ℝ) (h : c^2+s^2=1) : Link 4 (doubleIndex n) → SU2:=
  aliasField n ![unitPair c s 0 (by simpa using h),reflectionThird c s h]
    (fun _=>unitPair c 0 s (by simpa using h))

/-- The exact defect retains all sixteen paths and their connector order. -/
theorem reflection_mean_normSq_defect (n : ℕ) (c s : ℝ) (h : c^2+s^2=1) (x : Site 4 n) :
    Quaternion.normSq (mean (reflectionField n c s h) (x,0))-
      Quaternion.normSq (mean (reflectSecond (reflectionField n c s h)) (x,0))=4*c^5*s^5 := by
  unfold reflectionField
  rw [reflectSecond_alias,mean_alias_zero,mean_alias_zero]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,frameAverage,pow_two,quaternion_mul,
    SU2WilsonAveragedLinearization.quaternion_inv_star,
    quaternion_unitPair,reflectionThird,quaternion_unitOfNormSq]
  simp only [Quaternion.normSq_def',
    Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
    Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,
    Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add,
    Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]
  norm_num only [smul_eq_mul,mul_zero,zero_mul,add_zero,zero_add,neg_zero] at *
  linear_combination (-2*c^3*s^5)*h

/-- The coarse link at the origin is fixed by reflection, but no endpoint
    gauge frames repair the changed norm of its path mean. -/
theorem reflection_mean_not_endpoint_frame (n : ℕ) (c s : ℝ) (h : c^2+s^2=1)
    (hc : 0<c) (hs : 0<s) (a b : SU2) :
    mean (reflectSecond (reflectionField n c s h)) (0,0)≠
      frame a b (mean (reflectionField n c s h) (0,0)) := by
  intro he
  have hn:=congrArg (fun q : ℍ=>‖q‖) he
  rw [(frame a b).norm_map] at hn
  have hsq : Quaternion.normSq (mean (reflectSecond (reflectionField n c s h)) (0,0))=
      Quaternion.normSq (mean (reflectionField n c s h) (0,0)) := by
    rw [Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_eq_norm_mul_self,hn]
  have hd:=reflection_mean_normSq_defect n c s h 0
  rw [hsq,sub_self] at hd
  have hp : 0<4*c^5*s^5:=mul_pos (mul_pos (by norm_num) (pow_pos hc 5)) (pow_pos hs 5)
  linarith only [hd,hp]

lemma reflectionField_chord_sq_le (n : ℕ) (c s : ℝ) (h : c^2+s^2=1)
    (e : Link 4 (doubleIndex n)) :
    ‖quaternion (reflectionField n c s h e)-1‖^2≤2*(1-c) := by
  have hc : c≤1:=by nlinarith only [sq_nonneg (c-1),sq_nonneg s,h]
  rw [norm_quaternion_sub_one_sq,Thermal.potential_eq,scalar_eq_quaternion_re]
  rcases e with ⟨x,μ⟩
  fin_cases μ <;>
    simp [reflectionField,aliasField,quaternion_one,
      QuaternionAlgebra.re_one]
  · generalize parity x 2=i
    fin_cases i <;> simp [quaternion_unitPair,reflectionThird,quaternion_unitOfNormSq]
  · simp [quaternion_unitPair]
  · linarith only [hc]
  · linarith only [hc]

/-- Rational circle coordinate for the reflection witness. -/
def reflectionCos (t : ℝ) : ℝ:=(1-t^2)/(1+t^2)
/-- Rational circle coordinate for the reflection witness. -/
def reflectionSin (t : ℝ) : ℝ:=2*t/(1+t^2)

lemma reflection_unit (t : ℝ) : reflectionCos t^2+reflectionSin t^2=1 := by
  unfold reflectionCos reflectionSin
  have h : 1+t^2≠0:=ne_of_gt (by positivity)
  field_simp
  ring

/-- A reflection witness with every fine-link chord at most `2 * |t|`. -/
def smallReflectionField (n : ℕ) (t : ℝ) : Link 4 (doubleIndex n) → SU2:=
  reflectionField n (reflectionCos t) (reflectionSin t) (reflection_unit t)

theorem smallReflection_normSq_defect (n : ℕ) (t : ℝ) (x : Site 4 n) :
    Quaternion.normSq (mean (smallReflectionField n t) (x,0))-
      Quaternion.normSq (mean (reflectSecond (smallReflectionField n t)) (x,0))=
        128*t^5*(1-t^2)^5/(1+t^2)^10 := by
  rw [smallReflectionField,reflection_mean_normSq_defect]
  unfold reflectionCos reflectionSin
  field_simp
  ring

/-- This family has a nonzero fifth-order squared-norm defect. -/
theorem smallReflection_scaled_limit (n : ℕ) (x : Site 4 n) :
    Tendsto (fun t : ℝ=>
      (Quaternion.normSq (mean (smallReflectionField n t) (x,0))-
        Quaternion.normSq (mean (reflectSecond (smallReflectionField n t)) (x,0)))/t^5)
      (𝓝[≠] 0) (𝓝 128) := by
  have hcoef : Continuous (fun t : ℝ=>128*(1-t^2)^5/(1+t^2)^10) :=
    (by fun_prop : Continuous (fun t : ℝ=>128*(1-t^2)^5)).div
      (by fun_prop) (fun t=>pow_ne_zero _ (ne_of_gt (by positivity)))
  have ht : Tendsto (fun t : ℝ=>128*(1-t^2)^5/(1+t^2)^10)
      (𝓝[≠] 0) (𝓝 128) := by
    simpa using (hcoef.tendsto 0).mono_left (show 𝓝[≠] (0:ℝ)≤𝓝 0 from inf_le_left)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht0
  have hne : t≠0:=ht0
  rw [smallReflection_normSq_defect]
  field_simp

lemma smallReflection_chord_le (n : ℕ) {t : ℝ} (ht : 0≤t)
    (e : Link 4 (doubleIndex n)) : ‖quaternion (smallReflectionField n t e)-1‖≤2*t := by
  have h:=reflectionField_chord_sq_le n (reflectionCos t) (reflectionSin t) (reflection_unit t) e
  have he : 2*(1-reflectionCos t)=4*t^2/(1+t^2) := by
    unfold reflectionCos
    field_simp
    ring
  rw [he] at h
  have hb : 4*t^2/(1+t^2)≤4*t^2:=div_le_self (by positivity) (by nlinarith only [sq_nonneg t])
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤2*t)).mp
  simpa only [smallReflectionField,mul_pow,show (2:ℝ)^2=4 by norm_num] using h.trans hb

/-- Direct reflection covariance fails in every neighborhood of the identity
    field, even allowing arbitrary endpoint frames. This statement does not
    assert failure of reflection positivity of an integrated measure. -/
theorem exists_small_reflection_defect (n : ℕ) (δ : ℝ) (hδ : 0<δ) :
    ∃ U : Link 4 (doubleIndex n) → SU2,
      (∀e,‖quaternion (U e)-1‖<δ) ∧
      ∀a b : SU2,mean (reflectSecond U) (0,0)≠frame a b (mean U (0,0)) := by
  let t:=min (δ/4) (1/2:ℝ)
  have ht : 0<t:=lt_min (by positivity) (by norm_num)
  have ht2 : t≤(1/2:ℝ):=min_le_right _ _
  have htsq : t^2≤(1/2:ℝ)^2:=(sq_le_sq₀ ht.le (by norm_num)).mpr ht2
  have hc : 0<reflectionCos t:=div_pos (by nlinarith only [htsq]) (by positivity)
  have hs : 0<reflectionSin t:=div_pos (mul_pos (by norm_num) ht) (by positivity)
  refine ⟨smallReflectionField n t,?_,?_⟩
  · intro e
    apply (smallReflection_chord_le n ht.le e).trans_lt
    have hsmall : t≤δ/4:=min_le_left _ _
    linarith only [hsmall,hδ]
  · exact reflection_mean_not_endpoint_frame n (reflectionCos t) (reflectionSin t)
      (reflection_unit t) hc hs


end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCoherence
