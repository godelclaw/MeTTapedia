/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalPrincipal
import Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingConvolution

/-!
# The positive integer curl Gram and the full generated precision

The actual four-direction curl and its six-plane adjoint have finite
integer coefficients. Exact Fourier multiplication identifies their
curvature-weighted principal with the complete generated precision.

Put rho = factorDecayRate/16, B = coefficientBudget and
W = wilsonReserve + (B+B/rho)^2. The positive integer curl/factor Gram
H and the ordered full precision filter P satisfy
`channelNorm(H f-P f) <= C_G*theta*channelNorm f`, where
`C_G = (960*W+576*B^2/rho^2)*exp(2*rho)`.
This constant precedes volume, depth, regular background, origin and
field, for every spatial rate between zero and rho. Every winding is
retained. The quadratic form of H equals integerQuadratic on the actual
imaginary-quaternion tangent insertion; no normalization is suppressed.
The nonlinear action contacts and generated-law variance are separate.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonCurlPrincipal
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot WilsonDyadicGeometry
open WilsonCovariantEnergy WilsonCovariantCommutator WilsonCovariantFourierProduct
open WilsonKineticWinding WilsonKineticReference WilsonKineticWindingOperators
open WilsonReferenceSoftBlock WilsonFlatKineticComparison

def differenceCoefficient (μ : Fin 4) (k : Fin 4→ℤ) : ℝ :=
  (if k=Pi.single μ 1 then 1 else 0)-(if k=0 then 1 else 0)

def curlCoefficient (p : Plane 4) (μ : Fin 4) (k : Fin 4→ℤ) : ℝ :=
  (if μ=p.1.2 then differenceCoefficient p.1.1 k else 0)-
    (if μ=p.1.1 then differenceCoefficient p.1.2 k else 0)

def curl {n : ℕ} (U : Link 4 n→SU2) (f : ChannelField (Fin 4) n) :
    ChannelField (Plane 4) n := fun p=>
  forward U p.1.1 (f p.1.2)-f p.1.2-(forward U p.1.2 (f p.1.1)-f p.1.1)

def curlAdjoint {n : ℕ} (U : Link 4 n→SU2) (g : ChannelField (Plane 4) n) :
    ChannelField (Fin 4) n := fun μ=>∑p : Plane 4,
  ((if μ=p.1.2 then backward U p.1.1 (g p)-g p else 0)-
    (if μ=p.1.1 then backward U p.1.2 (g p)-g p else 0))

lemma curl_eq_fieldCurl {n : ℕ} (U : Link 4 n→SU2) (f : ChannelField (Fin 4) n)
    (p : Plane 4) (x : Site 4 n) :
    curl U f p x=fieldCurl U (fun e=>f e.2 e.1) (x,p) := by
  dsimp [curl,fieldCurl,linkAt,forward,adjointAction]
  abel

lemma pairing_right_zero {n : ℕ} (f : WilsonCovariantEnergy.Field n) :
    pairing f 0=0 := by simp [pairing]

lemma pairing_ite_right {n : ℕ} (f g h : WilsonCovariantEnergy.Field n) (P : Prop)
    [Decidable P] : pairing f (if P then g else h)=if P then pairing f g else pairing f h := by
  split_ifs <;> rfl

lemma curl_adjoint {n : ℕ} (U : Link 4 n→SU2) (f : ChannelField (Fin 4) n)
    (g : ChannelField (Plane 4) n) :
    (∑p : Plane 4,pairing (curl U f p) (g p))=
      ∑μ : Fin 4,pairing (f μ) (curlAdjoint U g μ) := by
  simp only [curlAdjoint,pairing_sum_right,pairing_sub_right]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  simp only [curl,pairing_sub_left,pairing_forward,pairing_sub_right,pairing_ite_right,
    pairing_right_zero,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]

lemma summable_difference_abs (μ : Fin 4) :
    Summable (fun k=>|differenceCoefficient μ k|) := by
  simpa only [differenceCoefficient,Real.norm_eq_abs] using
    ((hasSum_ite_eq (Pi.single μ 1) (1:ℝ)).summable.sub
      (hasSum_ite_eq (0 : Fin 4→ℤ) (1:ℝ)).summable).norm

lemma integerFilter_coefficient_sub {n : ℕ} (U : Link 4 n→SU2)
    (a b : (Fin 4→ℤ)→ℝ) (ha : Summable (fun k=>|a k|))
    (hb : Summable (fun k=>|b k|)) (f : WilsonCovariantEnergy.Field n) :
    integerFilter U (fun k=>a k-b k) f=integerFilter U a f-integerFilter U b f := by
  simp only [integerFilter,sub_smul]
  exact (summable_word_series U a ha coordinateWord f).tsum_sub
    (summable_word_series U b hb coordinateWord f)

lemma integerFilter_difference {n : ℕ} (U : Link 4 n→SU2) (μ : Fin 4)
    (f : WilsonCovariantEnergy.Field n) :
    integerFilter U (differenceCoefficient μ) f=forward U μ f-f := by
  rw [show differenceCoefficient μ=(fun k : Fin 4→ℤ=>
      (if k=Pi.single μ 1 then 1 else 0)-(if k=0 then 1 else 0)) by rfl,
    integerFilter_coefficient_sub U _ _ (summable_ite_abs _ _) (summable_ite_abs _ _),
    integerFilter_ite,integerFilter_delta,one_smul,coordinateWord_single_forward]

lemma integerFilter_coefficient_zero {n : ℕ} (U : Link 4 n→SU2)
    (f : WilsonCovariantEnergy.Field n) :
    integerFilter U (fun _=>0) f=0 := by simp [integerFilter]

lemma summable_curlCoefficient_abs (p : Plane 4) (μ : Fin 4) :
    Summable (fun k=>|curlCoefficient p μ k|) := by
  by_cases hν : μ=p.1.2 <;> by_cases hμ : μ=p.1.1
  · exact False.elim ((ne_of_lt p.2) (hμ.symm.trans hν))
  · simpa [curlCoefficient,hν,hμ,ne_of_lt p.2,(ne_of_lt p.2).symm] using summable_difference_abs p.1.1
  · simpa [curlCoefficient,hν,hμ,ne_of_lt p.2,(ne_of_lt p.2).symm] using summable_difference_abs p.1.2
  · simp [curlCoefficient,hν,hμ,ne_of_lt p.2,(ne_of_lt p.2).symm]

lemma integerFilter_curlCoefficient {n : ℕ} (U : Link 4 n→SU2)
    (p : Plane 4) (μ : Fin 4) (f : WilsonCovariantEnergy.Field n) :
    integerFilter U (curlCoefficient p μ) f=
      (if μ=p.1.2 then forward U p.1.1 f-f else 0)-
        (if μ=p.1.1 then forward U p.1.2 f-f else 0) := by
  unfold curlCoefficient
  rw [integerFilter_coefficient_sub U _ _
    (by split_ifs <;> simp only [summable_difference_abs,abs_zero,summable_zero])
    (by split_ifs <;> simp only [summable_difference_abs,abs_zero,summable_zero])]
  split_ifs <;> simp only [integerFilter_difference,integerFilter_coefficient_zero]

lemma rectFilter_curlCoefficient {n : ℕ} (U : Link 4 n→SU2)
    (f : ChannelField (Fin 4) n) : rectFilter U curlCoefficient f=curl U f := by
  funext p
  simp only [rectFilter,integerFilter_curlCoefficient,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,curl]


lemma momentTerm_ite (v : Fin 4→ℤ) (c η : ℝ) (r : ℕ) :
    momentTerm (fun k=>if k=v then c else 0) η r=
      (fun k=>if k=v then |c| *Real.exp (η*(integerLength v:ℝ))*(integerLength v:ℝ)^r else 0) := by
  funext k
  by_cases h : k=v
  · subst k;simp [momentTerm]
  · simp [momentTerm,h]

lemma summable_moment_ite (v : Fin 4→ℤ) (c η : ℝ) (r : ℕ) :
    Summable (momentTerm (fun k=>if k=v then c else 0) η r) := by
  rw [momentTerm_ite]
  exact (hasSum_ite_eq _ _).summable

lemma coefficientMoment_ite (v : Fin 4→ℤ) (c η : ℝ) (r : ℕ) :
    coefficientMoment (fun k=>if k=v then c else 0) η r=
      |c| *Real.exp (η*(integerLength v:ℝ))*(integerLength v:ℝ)^r := by
  unfold coefficientMoment
  rw [momentTerm_ite,tsum_ite_eq]

lemma momentTerm_sub_le (a b : (Fin 4→ℤ)→ℝ) (η : ℝ) (r : ℕ) (k : Fin 4→ℤ) :
    momentTerm (fun k=>a k-b k) η r k≤momentTerm a η r k+momentTerm b η r k := by
  have h := mul_le_mul_of_nonneg_right (abs_sub (a k) (b k))
    (show 0≤Real.exp (η*(integerLength k:ℝ))*(integerLength k:ℝ)^r by positivity)
  simpa only [momentTerm,add_mul,mul_assoc] using h

lemma summable_moment_sub (a b : (Fin 4→ℤ)→ℝ) (η : ℝ) (r : ℕ)
    (ha : Summable (momentTerm a η r)) (hb : Summable (momentTerm b η r)) :
    Summable (momentTerm (fun k=>a k-b k) η r) :=
  Summable.of_nonneg_of_le (momentTerm_nonneg _ _ _) (momentTerm_sub_le a b η r) (ha.add hb)

lemma coefficientMoment_sub_le (a b : (Fin 4→ℤ)→ℝ) (η : ℝ) (r : ℕ)
    (ha : Summable (momentTerm a η r)) (hb : Summable (momentTerm b η r)) :
    coefficientMoment (fun k=>a k-b k) η r≤coefficientMoment a η r+coefficientMoment b η r :=
  ((summable_moment_sub a b η r ha hb).tsum_le_tsum (momentTerm_sub_le a b η r)
    (ha.add hb)).trans_eq (ha.tsum_add hb)

lemma integerLength_single_one (μ : Fin 4) : integerLength (Pi.single μ 1)=1 := by
  simp [integerLength,Pi.single_apply,apply_ite]

lemma integerLength_zero : integerLength (0 : Fin 4→ℤ)=0 := by simp [integerLength]

lemma integerLength_neg (k : Fin 4→ℤ) : integerLength (-k)=integerLength k := by
  simp [integerLength]

lemma summable_difference_moment (μ : Fin 4) (η : ℝ) (r : ℕ) :
    Summable (momentTerm (differenceCoefficient μ) η r) :=
  summable_moment_sub _ _ η r (summable_moment_ite _ _ _ _) (summable_moment_ite _ _ _ _)

lemma difference_moment_bound (μ : Fin 4) (η : ℝ) (hη : 0≤η) (r : ℕ) :
    coefficientMoment (differenceCoefficient μ) η r≤2*Real.exp η := by
  have h := coefficientMoment_sub_le (fun k=>if k=Pi.single μ 1 then (1:ℝ) else 0)
    (fun k=>if k=0 then (1:ℝ) else 0) η r
    (summable_moment_ite _ _ _ _) (summable_moment_ite _ _ _ _)
  simp only [coefficientMoment_ite,integerLength_single_one,integerLength_zero,
    Nat.cast_one,Nat.cast_zero,abs_one,mul_one,one_mul,mul_zero,Real.exp_zero,one_pow] at h
  have hr : (0:ℝ)^r≤1 := by cases r <;> simp
  exact h.trans (by nlinarith [Real.one_le_exp_iff.mpr hη])


lemma momentTerm_curl (p : Plane 4) (μ : Fin 4) (η : ℝ) (r : ℕ) :
    momentTerm (curlCoefficient p μ) η r=
      if μ=p.1.2 then momentTerm (differenceCoefficient p.1.1) η r
      else if μ=p.1.1 then momentTerm (differenceCoefficient p.1.2) η r else 0 := by
  funext k
  by_cases hν : μ=p.1.2 <;> by_cases hμ : μ=p.1.1
  · exact False.elim ((ne_of_lt p.2) (hμ.symm.trans hν))
  all_goals simp [momentTerm,curlCoefficient,hν,hμ,ne_of_lt p.2,(ne_of_lt p.2).symm]

lemma summable_curl_moment (p : Plane 4) (μ : Fin 4) (η : ℝ) (r : ℕ) :
    Summable (momentTerm (curlCoefficient p μ) η r) := by
  rw [momentTerm_curl]
  split_ifs <;> first | exact summable_difference_moment _ _ _ | exact summable_zero

lemma curl_moment_bound (p : Plane 4) (μ : Fin 4) (η : ℝ) (hη : 0≤η) (r : ℕ) :
    coefficientMoment (curlCoefficient p μ) η r≤2*Real.exp η := by
  unfold coefficientMoment
  rw [momentTerm_curl]
  split_ifs
  · exact difference_moment_bound _ η hη r
  · exact difference_moment_bound _ η hη r
  · simp only [Pi.zero_apply,tsum_zero];positivity


def adjointCoefficient (μ : Fin 4) (p : Plane 4) (k : Fin 4→ℤ) : ℝ :=
  curlCoefficient p μ (-k)

lemma integerFilter_reverse_difference {n : ℕ} (U : Link 4 n→SU2) (μ : Fin 4)
    (f : WilsonCovariantEnergy.Field n) :
    integerFilter U (fun k=>differenceCoefficient μ (-k)) f=backward U μ f-f := by
  simp only [differenceCoefficient,neg_eq_iff_eq_neg,neg_zero]
  rw [integerFilter_coefficient_sub U _ _ (summable_ite_abs _ _) (summable_ite_abs _ _),
    integerFilter_ite,integerFilter_delta,one_smul,coordinateWord_single_backward]

lemma integerFilter_adjointCoefficient {n : ℕ} (U : Link 4 n→SU2)
    (μ : Fin 4) (p : Plane 4) (f : WilsonCovariantEnergy.Field n) :
    integerFilter U (adjointCoefficient μ p) f=
      (if μ=p.1.2 then backward U p.1.1 f-f else 0)-
        (if μ=p.1.1 then backward U p.1.2 f-f else 0) := by
  have hs (i : Fin 4) : Summable (fun k : Fin 4→ℤ=>|differenceCoefficient i (-k)|) :=
    (summable_difference_abs i).comp_injective neg_injective
  unfold adjointCoefficient curlCoefficient
  rw [integerFilter_coefficient_sub U _ _
    (by split_ifs <;> simp only [hs,abs_zero,summable_zero])
    (by split_ifs <;> simp only [hs,abs_zero,summable_zero])]
  split_ifs <;> simp only [integerFilter_reverse_difference,integerFilter_coefficient_zero]

lemma rectFilter_adjointCoefficient {n : ℕ} (U : Link 4 n→SU2)
    (g : ChannelField (Plane 4) n) : rectFilter U adjointCoefficient g=curlAdjoint U g := by
  funext μ
  simp only [rectFilter,integerFilter_adjointCoefficient,curlAdjoint]

lemma momentTerm_reverse (a : (Fin 4→ℤ)→ℝ) (η : ℝ) (r : ℕ) :
    momentTerm (fun k=>a (-k)) η r=(fun k=>momentTerm a η r (-k)) := by
  funext k
  simp only [momentTerm,integerLength_neg]

lemma coefficientMoment_reverse (a : (Fin 4→ℤ)→ℝ) (η : ℝ) (r : ℕ) :
    coefficientMoment (fun k=>a (-k)) η r=coefficientMoment a η r := by
  unfold coefficientMoment
  rw [momentTerm_reverse]
  exact (Equiv.neg (Fin 4→ℤ)).tsum_eq (momentTerm a η r)

lemma summable_adjoint_abs (μ : Fin 4) (p : Plane 4) :
    Summable (fun k=>|adjointCoefficient μ p k|) :=
  (summable_curlCoefficient_abs p μ).comp_injective neg_injective

lemma summable_adjoint_moment (μ : Fin 4) (p : Plane 4) (η : ℝ) (r : ℕ) :
    Summable (momentTerm (adjointCoefficient μ p) η r) := by
  change Summable (momentTerm (fun k=>curlCoefficient p μ (-k)) η r)
  rw [momentTerm_reverse]
  exact (summable_curl_moment p μ η r).comp_injective neg_injective

lemma adjoint_moment_bound (μ : Fin 4) (p : Plane 4) (η : ℝ) (hη : 0≤η) (r : ℕ) :
    coefficientMoment (adjointCoefficient μ p) η r≤2*Real.exp η := by
  change coefficientMoment (fun k=>curlCoefficient p μ (-k)) η r≤_
  rw [coefficientMoment_reverse]
  exact curl_moment_bound p μ η hη r

lemma curl_weighted {n : ℕ} (U : Link 4 n→SU2) (η : ℝ) (hη : 0≤η)
    (o : Site 4 n) (f : ChannelField (Fin 4) n) :
    channelNorm η o (curl U f)≤12*Real.exp η*channelNorm η o f := by
  rw [←rectFilter_curlCoefficient]
  have h := rectFilter_weighted U curlCoefficient summable_curlCoefficient_abs η hη
    (fun p μ=>summable_curl_moment p μ η 0) (2*Real.exp η)
    (fun p μ=>curl_moment_bound p μ η hη 0) o f
  norm_num [show Fintype.card (Plane 4)=6 by decide] at h
  exact h.trans_eq (by ring)

lemma curlAdjoint_weighted {n : ℕ} (U : Link 4 n→SU2) (η : ℝ) (hη : 0≤η)
    (o : Site 4 n) (g : ChannelField (Plane 4) n) :
    channelNorm η o (curlAdjoint U g)≤8*Real.exp η*channelNorm η o g := by
  rw [←rectFilter_adjointCoefficient]
  have h := rectFilter_weighted U adjointCoefficient summable_adjoint_abs η hη
    (fun μ p=>summable_adjoint_moment μ p η 0) (2*Real.exp η)
    (fun μ p=>adjoint_moment_bound μ p η hη 0) o g
  norm_num at h
  exact h.trans_eq (by ring)

lemma curlAdjoint_sub {n : ℕ} (U : Link 4 n→SU2) (f g : ChannelField (Plane 4) n) :
    curlAdjoint U (f-g)=curlAdjoint U f-curlAdjoint U g := by
  funext μ
  unfold curlAdjoint
  simp only [Pi.sub_apply,backward_sub]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  split_ifs <;> abel

end Mettapedia.QuantumTheory.YangMills.WilsonCurlPrincipal

namespace Mettapedia.QuantumTheory.YangMills.WilsonCurvatureFourier
open StrongCouplingCrossing WilsonKineticCurvature WilsonKineticReference WilsonKineticWinding
open WilsonConditionalPrior WilsonReferenceSoftBlock
open Mettapedia.Analysis.PeriodicFourierLocalization Mettapedia.Analysis.UnitTorusContinuousFourier
open UnitAddTorus

def curlSymbol (d : Fin 4→ℂ) (p : Plane 4) (μ : Fin 4) : ℂ :=
  (if μ=p.1.2 then d p.1.1 else 0)-(if μ=p.1.1 then d p.1.2 else 0)

lemma sum_plane_four {R : Type*} [AddCommMonoid R] (f : Plane 4→R) :
    ∑p,f p=f ⟨(0,1),by decide⟩+f ⟨(0,2),by decide⟩+f ⟨(0,3),by decide⟩+
      f ⟨(1,2),by decide⟩+f ⟨(1,3),by decide⟩+f ⟨(2,3),by decide⟩ := by
  have h : (univ : Finset (Plane 4))=
      {⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(0,3),by decide⟩,
        ⟨(1,2),by decide⟩,⟨(1,3),by decide⟩,⟨(2,3),by decide⟩} := by decide
  rw [h]
  simp [add_assoc]

lemma curvatureSymbol_plane_gram (d : Fin 4→ℂ) (C : Fin 4→Fin 4→ℂ)
    (hC : ∀μ ν,C μ ν=C ν μ) (μ ν : Fin 4) :
    curvatureSymbol d C μ ν=∑p : Plane 4,star (curlSymbol d p μ)*C p.1.1 p.1.2*curlSymbol d p ν := by
  rw [sum_plane_four]
  have h10 := hC 1 0
  have h20 := hC 2 0
  have h30 := hC 3 0
  have h21 := hC 2 1
  have h31 := hC 3 1
  have h32 := hC 3 2
  fin_cases μ <;> fin_cases ν <;>
    simp [curvatureSymbol,curlSymbol,Matrix.diagonal_apply,Fin.sum_univ_four,
      h10,h20,h30,h21,h31,h32] <;> ring

def torusCurvature (j : ℕ) (μ ν : Fin 4) : C(UnitAddTorus (Fin 4),ℂ) :=
  ContinuousMap.const _ (wilsonReserve:ℂ)+torusFactor j μ ν*torusFactor j μ ν

lemma torusCurvature_angular (j : ℕ) (μ ν : Fin 4) (p : Fin 4→ℝ) :
    torusCurvature j μ ν (torusQuotient p)=
      (coefficient 0 (SU2WilsonAveragedGaussianAnalytic.momentumRoots (fun i=>2*Real.pi*p i)) j 1 μ ν:ℂ) := by
  rw [←momentumFactor_norm_sq]
  simp only [torusCurvature,ContinuousMap.add_apply,ContinuousMap.const_apply,
    ContinuousMap.mul_apply,torusFactor,torusDescend_coe,momentumFactor_real,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  push_cast
  ring

def curlPolynomial (p : Plane 4) (μ : Fin 4) : C(UnitAddTorus (Fin 4),ℂ) :=
  (if μ=p.1.2 then mFourier (Pi.single p.1.1 1)-1 else 0)-
    (if μ=p.1.1 then mFourier (Pi.single p.1.2 1)-1 else 0)

lemma curlPolynomial_angular (p : Plane 4) (μ : Fin 4) (t : Fin 4→ℝ) :
    curlPolynomial p μ (torusQuotient t)=
      curlSymbol (fun i=>(Circle.exp (2*Real.pi*t i):ℂ)-1) p μ := by
  unfold curlPolynomial curlSymbol
  split_ifs <;> simp [mFourier_single_angular]

lemma torusPrecision_plane_gram (j : ℕ) (μ ν : Fin 4) :
    torusPrecision j μ ν=
      ∑p : Plane 4,star (curlPolynomial p μ)*torusCurvature j p.1.1 p.1.2*curlPolynomial p ν := by
  ext x
  obtain ⟨t,rfl⟩:=isOpenQuotientMap_torusQuotient.surjective x
  simp only [ContinuousMap.sum_apply,ContinuousMap.mul_apply,ContinuousMap.star_apply,
    curlPolynomial_angular,torusCurvature_angular]
  simp only [torusPrecision,torusDescend_coe]
  rw [momentumPrecision_eq_factorSymbol]
  simp only [momentumFactor_norm_sq]
  have hd : SU2WilsonAveragedGaugeCoordinates.modeGradient
      (fun μ=>(SU2WilsonAveragedGaussianAnalytic.momentumRoots (fun i=>2*Real.pi*t i) 0 μ)^2)
      (1 : AddChar (Site 4 0) ℂ)=fun i=>(Circle.exp (2*Real.pi*t i):ℂ)-1 := by
    funext i
    simp only [SU2WilsonAveragedGaugeCoordinates.modeGradient,
      SU2WilsonAveragedGaussianAnalytic.momentumRoots_coarse,AddChar.one_apply,mul_one,Circle.coe_exp]
  rw [hd]
  exact curvatureSymbol_plane_gram _ _ (fun a b=>by rw [coefficient_symm]) μ ν

end Mettapedia.QuantumTheory.YangMills.WilsonCurvatureFourier

namespace Mettapedia.QuantumTheory.YangMills.WilsonCurvatureFourier
open StrongCouplingCrossing WilsonKineticCurvature WilsonKineticReference WilsonKineticWinding
open WilsonConditionalPrior WilsonReferenceSoftBlock WilsonCurlPrincipal
open WilsonKineticWindingOperators
open Mettapedia.Analysis.PeriodicFourierLocalization Mettapedia.Analysis.UnitTorusContinuousFourier
open Mettapedia.Analysis.PeriodicFourierAlgebra UnitAddTorus

lemma constant_coefficient (c : ℂ) (k : Fin 4→ℤ) :
    mFourierCoeff (ContinuousMap.const (UnitAddTorus (Fin 4)) c) k=if k=0 then c else 0 := by
  have he : ContinuousMap.const (UnitAddTorus (Fin 4)) c=c • mFourier 0 := by ext;simp only [ContinuousMap.const_apply,ContinuousMap.smul_apply,mFourier_zero,ContinuousMap.one_apply,smul_eq_mul,mul_one]
  change coefficientCLM k (ContinuousMap.const _ c)=_
  rw [he,map_smul]
  simp only [coefficientCLM_apply,Mettapedia.Analysis.UnitTorusFourierEnergy.mFourierCoeff_character,
    smul_eq_mul,mul_ite,mul_one,mul_zero]

lemma one_coefficient (k : Fin 4→ℤ) :
    coefficientCLM k (1 : C(UnitAddTorus (Fin 4),ℂ))=if k=0 then 1 else 0 :=
  constant_coefficient 1 k


lemma character_coefficient (v k : Fin 4→ℤ) :
    coefficientCLM k (mFourier v)=if k=v then 1 else 0 :=
  Mettapedia.Analysis.UnitTorusFourierEnergy.mFourierCoeff_character v k

lemma star_character (v : Fin 4→ℤ) : star (mFourier v)=mFourier (-v) := by
  ext x
  exact mFourier_neg.symm

lemma complex_ofReal_ite (P : Prop) [Decidable P] (a b : ℝ) :
    ((if P then a else b:ℝ):ℂ)=if P then (a:ℂ) else (b:ℂ) := by split_ifs <;> rfl

lemma curlPolynomial_coefficient (p : Plane 4) (μ : Fin 4) (k : Fin 4→ℤ) :
    mFourierCoeff (curlPolynomial p μ) k=(curlCoefficient p μ k:ℂ) := by
  change coefficientCLM k (curlPolynomial p μ)=_
  by_cases hν : μ=p.1.2 <;> by_cases hμ : μ=p.1.1
  all_goals simp only [curlPolynomial,curlCoefficient,differenceCoefficient,hν,hμ,
    ne_of_lt p.2,(ne_of_lt p.2).symm,map_sub,character_coefficient,one_coefficient,
    Complex.ofReal_sub,Complex.ofReal_neg,map_neg,star_neg,ite_true,ite_false,map_zero,complex_ofReal_ite,Complex.ofReal_one,Complex.ofReal_zero,sub_zero,zero_sub]

lemma adjointPolynomial_coefficient (μ : Fin 4) (p : Plane 4) (k : Fin 4→ℤ) :
    mFourierCoeff (star (curlPolynomial p μ)) k=(adjointCoefficient μ p k:ℂ) := by
  change coefficientCLM k (star (curlPolynomial p μ))=_
  by_cases hν : μ=p.1.2 <;> by_cases hμ : μ=p.1.1
  all_goals simp only [curlPolynomial,adjointCoefficient,curlCoefficient,differenceCoefficient,hν,hμ,
    ne_of_lt p.2,(ne_of_lt p.2).symm,map_sub,character_coefficient,one_coefficient,
    Complex.ofReal_sub,Complex.ofReal_neg,map_neg,star_neg,star_character,neg_eq_iff_eq_neg,neg_zero,ite_true,ite_false,
    map_zero,complex_ofReal_ite,Complex.ofReal_one,Complex.ofReal_zero,sub_zero,zero_sub,star_sub,star_zero,star_one]

lemma summable_convolution_at (a b : (Fin 4→ℤ)→ℝ)
    (ha : Summable (fun k=>|a k|)) (hb : Summable (fun k=>|b k|)) (r : Fin 4→ℤ) :
    Summable (fun u=>a u*b (r-u)) := by
  apply Summable.of_norm
  simp only [Real.norm_eq_abs,abs_mul]
  have h := (ha.mul_of_nonneg hb (fun _=>abs_nonneg _) (fun _=>abs_nonneg _)).comp_injective
    (show Function.Injective (fun u : Fin 4→ℤ=>(u,r-u)) from fun _ _ h=>congrArg Prod.fst h)
  exact h

def curvatureCoefficient (j : ℕ) (μ ν : Fin 4) (r : Fin 4→ℤ) : ℝ :=
  (if r=0 then wilsonReserve else 0)+
    ∑'u,realCoefficient j μ ν false u*realCoefficient j μ ν false (r-u)

lemma factor_product_coefficient (j : ℕ) (μ ν : Fin 4) (r : Fin 4→ℤ) :
    mFourierCoeff (torusFactor j μ ν*torusFactor j μ ν) r=
      ((∑'u,realCoefficient j μ ν false u*realCoefficient j μ ν false (r-u):ℝ):ℂ) := by
  have hc := coefficient_mul_hasSum (torusFactor j μ ν) (torusFactor j μ ν)
    (Summable.of_norm (summable_factorCoefficient_norm j μ ν)) r
  have hc' : HasSum (fun u=>((realCoefficient j μ ν false u*
      realCoefficient j μ ν false (r-u):ℝ):ℂ))
      (mFourierCoeff (torusFactor j μ ν*torusFactor j μ ν) r) := by
    convert hc using 1
    funext u
    change ((realCoefficient j μ ν false u*realCoefficient j μ ν false (r-u):ℝ):ℂ)=
      factorCoefficient j μ ν u*factorCoefficient j μ ν (r-u)
    simp only [realCoefficient,Bool.false_eq_true,ite_false,Complex.ofReal_mul,
      factorCoefficient_eq_re]
  exact hc'.unique (Complex.ofRealCLM.hasSum
    (summable_convolution_at _ _ (summable_realCoefficient_abs j μ ν false)
      (summable_realCoefficient_abs j μ ν false) r).hasSum)

lemma torusCurvature_coefficient (j : ℕ) (μ ν : Fin 4) (r : Fin 4→ℤ) :
    mFourierCoeff (torusCurvature j μ ν) r=(curvatureCoefficient j μ ν r:ℂ) := by
  change coefficientCLM r (torusCurvature j μ ν)=_
  rw [torusCurvature,map_add]
  simp only [coefficientCLM_apply,constant_coefficient,factor_product_coefficient,
    curvatureCoefficient,Complex.ofReal_add,apply_ite,Complex.ofReal_zero]

end Mettapedia.QuantumTheory.YangMills.WilsonCurvatureFourier

namespace Mettapedia.QuantumTheory.YangMills.WilsonCurvatureFourier
open StrongCouplingCrossing WilsonKineticCurvature WilsonKineticReference WilsonKineticWinding
open WilsonConditionalPrior WilsonReferenceSoftBlock WilsonCurlPrincipal
open WilsonKineticWindingOperators
open Mettapedia.Analysis.PeriodicFourierLocalization Mettapedia.Analysis.UnitTorusContinuousFourier
open Mettapedia.Analysis.PeriodicFourierAlgebra UnitAddTorus

lemma coefficient_mul_real (f g : C(UnitAddTorus (Fin 4),ℂ))
    (a b : (Fin 4→ℤ)→ℝ) (ha : Summable (fun k=>|a k|)) (hb : Summable (fun k=>|b k|))
    (hf : ∀k,mFourierCoeff f k=(a k:ℂ)) (hg : ∀k,mFourierCoeff g k=(b k:ℂ))
    (r : Fin 4→ℤ) :
    mFourierCoeff (f*g) r=((∑'u,a u*b (r-u):ℝ):ℂ) := by
  have hs : Summable (mFourierCoeff f) := by
    apply Summable.of_norm
    simpa only [hf,Complex.norm_real,Real.norm_eq_abs] using ha
  have hh := coefficient_mul_hasSum f g hs r
  have hh' : HasSum (fun u=>((a u*b (r-u):ℝ):ℂ)) (mFourierCoeff (f*g) r) := by
    simpa only [hf,hg,Complex.ofReal_mul] using hh
  exact hh'.unique (Complex.ofRealCLM.hasSum (summable_convolution_at a b ha hb r).hasSum)

lemma summable_curvature_abs (j : ℕ) (μ ν : Fin 4) :
    Summable (fun k=>|curvatureCoefficient j μ ν k|) := by
  have hc := summable_convolution_abs _ _ (summable_realCoefficient_abs j μ ν false)
    (summable_realCoefficient_abs j μ ν false)
  have hh := (hasSum_ite_eq (0 : Fin 4→ℤ) wilsonReserve).summable.add (Summable.of_norm
    (by simpa only [Real.norm_eq_abs] using hc))
  simpa only [curvatureCoefficient,Real.norm_eq_abs] using hh.norm

def combinedCoefficient (j : ℕ) (μ : Fin 4) (p : Plane 4) (r : Fin 4→ℤ) : ℝ :=
  ∑'u,adjointCoefficient μ p u*curvatureCoefficient j p.1.1 p.1.2 (r-u)

lemma summable_combined_abs (j : ℕ) (μ : Fin 4) (p : Plane 4) :
    Summable (fun k=>|combinedCoefficient j μ p k|) :=
  summable_convolution_abs _ _ (summable_adjoint_abs μ p) (summable_curvature_abs j p.1.1 p.1.2)

lemma combinedPolynomial_coefficient (j : ℕ) (μ : Fin 4) (p : Plane 4) (r : Fin 4→ℤ) :
    mFourierCoeff (star (curlPolynomial p μ)*torusCurvature j p.1.1 p.1.2) r=
      (combinedCoefficient j μ p r:ℂ) := by
  have h := coefficient_mul_real (star (curlPolynomial p μ)) (torusCurvature j p.1.1 p.1.2)
    (adjointCoefficient μ p) (curvatureCoefficient j p.1.1 p.1.2)
    (summable_adjoint_abs μ p) (summable_curvature_abs j p.1.1 p.1.2)
    (adjointPolynomial_coefficient μ p) (torusCurvature_coefficient j p.1.1 p.1.2) r
  exact h

def fullCoefficient (j : ℕ) (μ ν : Fin 4) (r : Fin 4→ℤ) : ℝ :=
  ∑p : Plane 4,∑'u,combinedCoefficient j μ p u*curlCoefficient p ν (r-u)

lemma precisionCoefficient_convolution (j : ℕ) (μ ν : Fin 4) (r : Fin 4→ℤ) :
    precisionCoefficient j μ ν r=(fullCoefficient j μ ν r:ℂ) := by
  change coefficientCLM r (torusPrecision j μ ν)=_
  rw [torusPrecision_plane_gram,map_sum]
  simp only [coefficientCLM_apply,fullCoefficient,Complex.ofReal_sum]
  apply sum_congr rfl
  intro p _
  exact coefficient_mul_real _ _ _ _ (summable_combined_abs j μ p)
    (summable_curlCoefficient_abs p ν) (combinedPolynomial_coefficient j μ p)
    (curlPolynomial_coefficient p ν) r

end Mettapedia.QuantumTheory.YangMills.WilsonCurvatureFourier

namespace Mettapedia.QuantumTheory.YangMills.WilsonCurvatureFourier
open StrongCouplingCrossing WilsonKineticReference WilsonKineticWinding
open WilsonKineticWindingOperators WilsonCurlPrincipal

def curvatureMomentBudget : ℝ :=
  wilsonReserve+(coefficientBudget+coefficientBudget/(factorDecayRate/16))^2

lemma curvatureMomentBudget_pos : 0<curvatureMomentBudget := by
  unfold curvatureMomentBudget
  positivity [wilsonReserve_pos]

lemma momentTerm_add_le (a b : (Fin 4→ℤ)→ℝ) (η : ℝ) (r : ℕ) (k : Fin 4→ℤ) :
    momentTerm (fun k=>a k+b k) η r k≤momentTerm a η r k+momentTerm b η r k := by
  have h := mul_le_mul_of_nonneg_right (abs_add_le (a k) (b k))
    (show 0≤Real.exp (η*(WilsonCovariantFourierProduct.integerLength k:ℝ))*
      (WilsonCovariantFourierProduct.integerLength k:ℝ)^r by positivity)
  simpa only [momentTerm,add_mul,mul_assoc] using h

lemma summable_moment_add (a b : (Fin 4→ℤ)→ℝ) (η : ℝ) (r : ℕ)
    (ha : Summable (momentTerm a η r)) (hb : Summable (momentTerm b η r)) :
    Summable (momentTerm (fun k=>a k+b k) η r) :=
  Summable.of_nonneg_of_le (momentTerm_nonneg _ _ _) (momentTerm_add_le a b η r) (ha.add hb)

lemma coefficientMoment_add_le (a b : (Fin 4→ℤ)→ℝ) (η : ℝ) (r : ℕ)
    (ha : Summable (momentTerm a η r)) (hb : Summable (momentTerm b η r)) :
    coefficientMoment (fun k=>a k+b k) η r≤coefficientMoment a η r+coefficientMoment b η r :=
  ((summable_moment_add a b η r ha hb).tsum_le_tsum (momentTerm_add_le a b η r)
    (ha.add hb)).trans_eq (ha.tsum_add hb)

lemma curvature_moment_zero (j : ℕ) (μ ν : Fin 4) (η : ℝ) (hη : 0≤η)
    (hηupper : η≤factorDecayRate/16) :
    Summable (momentTerm (curvatureCoefficient j μ ν) η 0) ∧
      coefficientMoment (curvatureCoefficient j μ ν) η 0≤curvatureMomentBudget := by
  let a := realCoefficient j μ ν false
  have ha := summable_realCoefficient_abs j μ ν false
  have h0 := summable_wilson_moment j μ ν false η hηupper 0
  have hc := convolution_moment_zero a a η hη ha ha h0 h0
  refine ⟨summable_moment_add _ _ _ _ (summable_moment_ite _ _ _ _) hc.1,?_⟩
  have hadd := coefficientMoment_add_le (fun k : Fin 4→ℤ=>if k=0 then wilsonReserve else 0)
    (fun r : Fin 4→ℤ=>∑'u,a u*a (r-u)) η 0 (summable_moment_ite _ _ _ _) hc.1
  have hB := wilson_coefficientMoment_le j μ ν false η hηupper 0
  norm_num only [Nat.factorial,pow_zero,Nat.cast_one,div_one,one_mul] at hB
  have hN : 0≤coefficientMoment a η 0 := tsum_nonneg (momentTerm_nonneg _ _ _)
  have hBB := mul_self_le_mul_self hN hB
  have hmore : 0≤coefficientBudget/(factorDecayRate/16) := by
    positivity [coefficientBudget_pos,factorDecayRate_pos]
  simp only [coefficientMoment_ite,integerLength_zero,Nat.cast_zero,mul_zero,Real.exp_zero,
    pow_zero,mul_one,abs_of_pos wilsonReserve_pos] at hadd
  change coefficientMoment (curvatureCoefficient j μ ν) η 0≤_ at hadd
  unfold curvatureMomentBudget
  nlinarith [hc.2,coefficientBudget_pos]

lemma curvature_moment_first (j : ℕ) (μ ν : Fin 4) (η : ℝ) (hη : 0≤η)
    (hηupper : η≤factorDecayRate/16) :
    Summable (momentTerm (curvatureCoefficient j μ ν) η 1) ∧
      coefficientMoment (curvatureCoefficient j μ ν) η 1≤curvatureMomentBudget := by
  let a := realCoefficient j μ ν false
  have ha := summable_realCoefficient_abs j μ ν false
  have h0 := summable_wilson_moment j μ ν false η hηupper 0
  have h1 := summable_wilson_moment j μ ν false η hηupper 1
  have hc := convolution_moment_first a a η hη ha ha h0 h0 h1 h1
  refine ⟨summable_moment_add _ _ _ _ (summable_moment_ite _ _ _ _) hc.1,?_⟩
  have hadd := coefficientMoment_add_le (fun k : Fin 4→ℤ=>if k=0 then wilsonReserve else 0)
    (fun r : Fin 4→ℤ=>∑'u,a u*a (r-u)) η 1 (summable_moment_ite _ _ _ _) hc.1
  have hB0 := wilson_coefficientMoment_le j μ ν false η hηupper 0
  have hB1 := wilson_coefficientMoment_le j μ ν false η hηupper 1
  norm_num only [Nat.factorial,pow_zero,pow_one,Nat.cast_one,div_one,one_mul] at hB0 hB1
  have hN0 : 0≤coefficientMoment a η 0 := tsum_nonneg (momentTerm_nonneg _ _ _)
  have hN1 : 0≤coefficientMoment a η 1 := tsum_nonneg (momentTerm_nonneg _ _ _)
  have hB1' : coefficientMoment a η 1≤coefficientBudget/(factorDecayRate/16) :=
    hB1.trans_eq (by ring)
  have hBB := mul_self_le_mul_self (add_nonneg hN0 hN1) (add_le_add hB0 hB1')
  simp only [coefficientMoment_ite,integerLength_zero,Nat.cast_zero,mul_zero,Real.exp_zero,
    pow_one,mul_one,add_zero,zero_add] at hadd
  change coefficientMoment (curvatureCoefficient j μ ν) η 1≤_ at hadd
  unfold curvatureMomentBudget
  nlinarith [hc.2,wilsonReserve_pos]

lemma combined_moment_first (j : ℕ) (μ : Fin 4) (p : Plane 4) (η : ℝ) (hη : 0≤η)
    (hηupper : η≤factorDecayRate/16) :
    Summable (momentTerm (combinedCoefficient j μ p) η 1) ∧
      coefficientMoment (combinedCoefficient j μ p) η 1≤8*Real.exp η*curvatureMomentBudget := by
  have hw0 := curvature_moment_zero j p.1.1 p.1.2 η hη hηupper
  have hw1 := curvature_moment_first j p.1.1 p.1.2 η hη hηupper
  have hc := convolution_moment_first (adjointCoefficient μ p) (curvatureCoefficient j p.1.1 p.1.2)
    η hη (summable_adjoint_abs μ p) (summable_curvature_abs j p.1.1 p.1.2)
    (summable_adjoint_moment μ p η 0) hw0.1 (summable_adjoint_moment μ p η 1) hw1.1
  refine ⟨hc.1,hc.2.trans ?_⟩
  have h := mul_le_mul
    (add_le_add (adjoint_moment_bound μ p η hη 0) (adjoint_moment_bound μ p η hη 1))
    (add_le_add hw0.2 hw1.2)
    (add_nonneg (tsum_nonneg (momentTerm_nonneg _ _ _)) (tsum_nonneg (momentTerm_nonneg _ _ _)))
    (by positivity)
  exact h.trans_eq (by ring)

end Mettapedia.QuantumTheory.YangMills.WilsonCurvatureFourier

namespace Mettapedia.QuantumTheory.YangMills.WilsonCurlGram
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot WilsonDyadicGeometry
open WilsonCovariantEnergy WilsonCovariantCommutator WilsonCovariantFourierProduct
open WilsonKineticWinding WilsonKineticReference WilsonKineticWindingOperators
open WilsonReferenceSoftBlock WilsonCurlPrincipal WilsonCurvatureFourier

lemma integerPrincipal_even {n : ℕ} (U : Link 4 n→SU2) (a : (Fin 4→ℤ)→ℝ)
    (ha : ∀k,a (-k)=a k) (f : WilsonCovariantEnergy.Field n) :
    integerPrincipal U a f=integerProductPrincipal U a a f := by
  let e := Equiv.prodCongr (Equiv.neg (Fin 4→ℤ)) (Equiv.refl (Fin 4→ℤ))
  unfold integerPrincipal integerProductPrincipal
  calc
    _=(∑'k : (Fin 4→ℤ)×(Fin 4→ℤ),(a (e k).1*a (e k).2) •
        word U (coordinateWord ((e k).2-(e k).1)) f) := by
          have h := (e.tsum_eq (fun k => (a k.1*a k.2) • word U (coordinateWord (k.2-k.1)) f)).symm
          exact h
    _=_ := by
      apply tsum_congr
      intro k
      change (a (-k.1)*a k.2) • word U (coordinateWord (k.2-(-k.1))) f=_
      rw [ha,sub_neg_eq_add,add_comm k.2 k.1]

lemma realCoefficient_even (j : ℕ) (μ ν : Fin 4) (b : Bool) (k : Fin 4→ℤ) :
    WilsonKineticWinding.realCoefficient j μ ν b (-k)=WilsonKineticWinding.realCoefficient j μ ν b k := by
  simp only [WilsonKineticWinding.realCoefficient,factorCoefficient_neg]

def curvatureFilter {n : ℕ} (j : ℕ) (U : Link 4 n→SU2) (f : ChannelField (Plane 4) n) :
    ChannelField (Plane 4) n := fun p=>integerFilter U (curvatureCoefficient j p.1.1 p.1.2) (f p)

def positiveCurvature {n : ℕ} (j : ℕ) (U : Link 4 n→SU2) (f : ChannelField (Plane 4) n) :
    ChannelField (Plane 4) n := fun p=>wilsonReserve • f p+
      integerAdjointFilter U (WilsonKineticWinding.realCoefficient j p.1.1 p.1.2 false)
        (integerFilter U (WilsonKineticWinding.realCoefficient j p.1.1 p.1.2 false) (f p))

lemma curvatureFilter_principal {n : ℕ} (j : ℕ) (U : Link 4 n→SU2)
    (f : ChannelField (Plane 4) n) (p : Plane 4) :
    curvatureFilter j U f p=wilsonReserve • f p+
      integerPrincipal U (WilsonKineticWinding.realCoefficient j p.1.1 p.1.2 false) (f p) := by
  rw [integerPrincipal_even U _ (realCoefficient_even j p.1.1 p.1.2 false),
    integerProductPrincipal_convolution U _ _ (summable_realCoefficient_abs _ _ _ _)
      (summable_realCoefficient_abs _ _ _ _)]
  unfold curvatureFilter curvatureCoefficient
  rw [integerFilter_coefficient_add U _ _ (summable_ite_abs _ _)
    (summable_convolution_abs _ _ (summable_realCoefficient_abs _ _ _ _)
      (summable_realCoefficient_abs _ _ _ _)),integerFilter_ite]
  have hz : word U (coordinateWord 0) (f p)=f p := by
    simp [coordinateWord,coordinateWords,axisWord,word]
  rw [hz]

lemma positiveCurvature_sub {n : ℕ} (j : ℕ) (U : Link 4 n→SU2)
    (f : ChannelField (Plane 4) n) :
    positiveCurvature j U f-curvatureFilter j U f=
      fun p=>integerGramError U (WilsonKineticWinding.realCoefficient j p.1.1 p.1.2 false) (f p) := by
  funext p
  rw [Pi.sub_apply,positiveCurvature,curvatureFilter_principal,
    integerGram_decomposition U _ (summable_realCoefficient_abs _ _ _ _)]
  abel

lemma positiveCurvature_error_weighted {n : ℕ} (j : ℕ) (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (η : ℝ) (hη : 0≤η)
    (hηupper : η≤factorDecayRate/16) (o : Site 4 n) (f : ChannelField (Plane 4) n) :
    channelNorm η o (positiveCurvature j U f-curvatureFilter j U f)≤
      (6*θ*coefficientBudget^2/(factorDecayRate/16)^2)*channelNorm η o f := by
  rw [positiveCurvature_sub]
  unfold channelNorm
  rw [mul_sum]
  exact sum_le_sum (fun p _=>wilson_integerGramError_weighted U θ hθ hreg j p.1.1 p.1.2 false
    η hη hηupper o (f p))

def positiveFine {n : ℕ} (j : ℕ) (U : Link 4 n→SU2) (f : ChannelField (Fin 4) n) :
    ChannelField (Fin 4) n := curlAdjoint U (positiveCurvature j U (WilsonCurlPrincipal.curl U f))

def principalFine {n : ℕ} (j : ℕ) (U : Link 4 n→SU2) (f : ChannelField (Fin 4) n) :
    ChannelField (Fin 4) n := curlAdjoint U (curvatureFilter j U (WilsonCurlPrincipal.curl U f))

lemma positiveFine_principal_error {n : ℕ} (j : ℕ) (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (η : ℝ) (hη : 0≤η)
    (hηupper : η≤factorDecayRate/16) (o : Site 4 n) (f : ChannelField (Fin 4) n) :
    channelNorm η o (positiveFine j U f-principalFine j U f)≤
      (576*θ*Real.exp η^2*coefficientBudget^2/(factorDecayRate/16)^2)*channelNorm η o f := by
  unfold positiveFine principalFine
  rw [←curlAdjoint_sub]
  have h := curlAdjoint_weighted U η hη o
    (positiveCurvature j U (WilsonCurlPrincipal.curl U f)-curvatureFilter j U (WilsonCurlPrincipal.curl U f))
  have h1 := positiveCurvature_error_weighted j U θ hθ hreg η hη hηupper o (WilsonCurlPrincipal.curl U f)
  have h2 := curl_weighted U η hη o f
  exact (h.trans (mul_le_mul_of_nonneg_left h1 (by positivity))).trans
    ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)).trans_eq (by ring))


lemma positiveFine_energy {n : ℕ} (j : ℕ) (U : Link 4 n→SU2) (f : ChannelField (Fin 4) n) :
    (∑μ : Fin 4,pairing (f μ) (positiveFine j U f μ))=
      ∑p : Plane 4,(wilsonReserve*WilsonCovariantEnergy.energy (WilsonCurlPrincipal.curl U f p)+
        WilsonCovariantEnergy.energy
          (integerFilter U (WilsonKineticWinding.realCoefficient j p.1.1 p.1.2 false)
            (WilsonCurlPrincipal.curl U f p))) := by
  unfold positiveFine
  rw [←curl_adjoint]
  apply sum_congr rfl
  intro p _
  rw [positiveCurvature,pairing_add_right,pairing_smul_right,pairing_self,
    ←integerFilter_adjoint U _ (summable_realCoefficient_abs _ _ _ _),pairing_self]

lemma positiveFine_nonneg {n : ℕ} (j : ℕ) (U : Link 4 n→SU2) (f : ChannelField (Fin 4) n) :
    0≤∑μ : Fin 4,pairing (f μ) (positiveFine j U f μ) := by
  rw [positiveFine_energy]
  apply sum_nonneg
  intro p _
  exact add_nonneg (mul_nonneg wilsonReserve_pos.le (sum_nonneg (fun _ _=>sq_nonneg _)))
    (sum_nonneg (fun _ _=>sq_nonneg _))

lemma positiveFine_integerQuadratic {n : ℕ} (j : ℕ) (U : Link 4 n→SU2)
    (A : WilsonKineticResponse.Tangent n) :
    (∑μ : Fin 4,pairing (fun x=>imaginary (A (x,μ)))
      (positiveFine j U (fun μ x=>imaginary (A (x,μ))) μ))=integerQuadratic j U A := by
  rw [positiveFine_energy,integerQuadratic_filter_energy]
  have hc (p : Plane 4) : WilsonCurlPrincipal.curl U (fun μ x=>imaginary (A (x,μ))) p=
      (fun x=>WilsonFlatKineticComparison.fieldCurl U (fun e=>imaginary (A e)) (x,p)) := by
    funext x
    exact curl_eq_fieldCurl U _ p x
  have hz (μ ν : Fin 4) : WilsonKineticWinding.realCoefficient j μ ν true=(fun _=>0) :=
    funext (realCoefficient_true j μ ν)
  simp only [hc,hz,integerFilter_coefficient_zero,WilsonCovariantEnergy.energy,
    Pi.zero_apply,norm_zero,zero_pow (by decide : 2≠0),sum_const_zero,add_zero]

end Mettapedia.QuantumTheory.YangMills.WilsonCurlGram

namespace Mettapedia.QuantumTheory.YangMills.WilsonCurlGram
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot WilsonDyadicGeometry
open WilsonCovariantEnergy WilsonCovariantCommutator WilsonCovariantFourierProduct
open WilsonKineticWinding WilsonKineticReference WilsonKineticWindingOperators
open WilsonReferenceSoftBlock WilsonCurlPrincipal WilsonCurvatureFourier WilsonConditionalPrior

lemma adjoint_curvature_error {n : ℕ} (j : ℕ) (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (η : ℝ) (hη : 0≤η)
    (hηupper : η≤factorDecayRate/16) (o : Site 4 n) (g : ChannelField (Plane 4) n) :
    channelNorm η o (curlAdjoint U (curvatureFilter j U g)-rectFilter U (combinedCoefficient j) g)≤
      (16*θ*Real.exp η*curvatureMomentBudget)*channelNorm η o g := by
  have ht (μ : Fin 4) (p : Plane 4) :
      weightedNorm η o (integerFilter U (adjointCoefficient μ p)
        (integerFilter U (curvatureCoefficient j p.1.1 p.1.2) (g p))-
          integerFilter U (combinedCoefficient j μ p) (g p))≤
        (4*θ*Real.exp η*curvatureMomentBudget)*weightedNorm η o (g p) := by
    have h := integerFilter_product_error U θ hθ hreg (adjointCoefficient μ p)
      (curvatureCoefficient j p.1.1 p.1.2) (summable_adjoint_abs μ p)
      (summable_curvature_abs j p.1.1 p.1.2) η hη (summable_adjoint_moment μ p η 1)
      (curvature_moment_first j p.1.1 p.1.2 η hη hηupper).1 o (g p)
    rw [integerProductPrincipal_convolution U _ _ (summable_adjoint_abs μ p)
      (summable_curvature_abs j p.1.1 p.1.2)] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (weightedNorm_nonneg _ _ _)
    have hh := mul_le_mul
      (mul_le_mul_of_nonneg_left (adjoint_moment_bound μ p η hη 1) (by positivity : 0≤2*θ))
      (curvature_moment_first j p.1.1 p.1.2 η hη hηupper).2
      (tsum_nonneg (momentTerm_nonneg _ _ _)) (by positivity)
    exact hh.trans_eq (by ring)
  rw [←rectFilter_adjointCoefficient]
  unfold channelNorm
  calc
    _≤∑μ : Fin 4,∑p : Plane 4,weightedNorm η o
        (integerFilter U (adjointCoefficient μ p) (integerFilter U (curvatureCoefficient j p.1.1 p.1.2) (g p))-
          integerFilter U (combinedCoefficient j μ p) (g p)) := by
      apply sum_le_sum
      intro μ _
      simp only [Pi.sub_apply,rectFilter,curvatureFilter,←sum_sub_distrib]
      exact weightedNorm_sum_le η o univ _
    _≤∑μ : Fin 4,∑p : Plane 4,(4*θ*Real.exp η*curvatureMomentBudget)*weightedNorm η o (g p) :=
      sum_le_sum (fun μ _=>sum_le_sum (fun p _=>ht μ p))
    _=_ := by simp only [←mul_sum,channelNorm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring

lemma principalFine_precision_error {n : ℕ} (j : ℕ) (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (η : ℝ) (hη : 0≤η)
    (hηupper : η≤factorDecayRate/16) (o : Site 4 n) (f : ChannelField (Fin 4) n) :
    channelNorm η o (principalFine j U f-rectFilter U (fullCoefficient j) f)≤
      (960*θ*Real.exp η^2*curvatureMomentBudget)*channelNorm η o f := by
  have h1 := adjoint_curvature_error j U θ hθ hreg η hη hηupper o (WilsonCurlPrincipal.curl U f)
  have h2 := rectFilter_product_error U θ hθ hreg (combinedCoefficient j) curlCoefficient
    (summable_combined_abs j) summable_curlCoefficient_abs η hη
    (fun μ p=>(combined_moment_first j μ p η hη hηupper).1)
    (fun p μ=>summable_curl_moment p μ η 1)
    (8*Real.exp η*curvatureMomentBudget) (2*Real.exp η)
    (by positivity [curvatureMomentBudget_pos])
    (fun μ p=>(combined_moment_first j μ p η hη hηupper).2)
    (fun p μ=>curl_moment_bound p μ η hη 1) o f
  rw [rectFilter_curlCoefficient,rectProductPrincipal_convolution U _ _
    (summable_combined_abs j) summable_curlCoefficient_abs] at h2
  change channelNorm η o
    (rectFilter U (combinedCoefficient j) (WilsonCurlPrincipal.curl U f)-rectFilter U (fullCoefficient j) f)≤_ at h2
  norm_num only [Fintype.card_fin,show Fintype.card (Plane 4)=6 by decide,Nat.cast_ofNat] at h2
  have ht : channelNorm η o (principalFine j U f-rectFilter U (fullCoefficient j) f)≤
      channelNorm η o (principalFine j U f-rectFilter U (combinedCoefficient j) (WilsonCurlPrincipal.curl U f))+
        channelNorm η o (rectFilter U (combinedCoefficient j) (WilsonCurlPrincipal.curl U f)-rectFilter U (fullCoefficient j) f) := by
    unfold channelNorm
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro μ _
    have h := weightedNorm_add_le η o
      ((principalFine j U f-rectFilter U (combinedCoefficient j) (WilsonCurlPrincipal.curl U f)) μ)
      ((rectFilter U (combinedCoefficient j) (WilsonCurlPrincipal.curl U f)-rectFilter U (fullCoefficient j) f) μ)
    simpa only [Pi.sub_apply,sub_add_sub_cancel] using h
  have hc := curl_weighted U η hη o f
  have h1' := h1.trans (mul_le_mul_of_nonneg_left hc
    (by positivity [curvatureMomentBudget_pos]))
  exact (ht.trans (add_le_add h1' h2)).trans_eq (by ring)

def fullGramBudget : ℝ :=
  (960*curvatureMomentBudget+576*coefficientBudget^2/(factorDecayRate/16)^2)*
    Real.exp (2*(factorDecayRate/16))

lemma fullGramBudget_pos : 0<fullGramBudget := by
  unfold fullGramBudget
  positivity [curvatureMomentBudget_pos]

lemma positiveFine_precision_error {n : ℕ} (j : ℕ) (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (η : ℝ) (hη : 0≤η)
    (hηupper : η≤factorDecayRate/16) (o : Site 4 n) (f : ChannelField (Fin 4) n) :
    channelNorm η o (positiveFine j U f-
      rectFilter U (fun μ ν k=>(precisionCoefficient j μ ν k).re) f)≤
        fullGramBudget*θ*channelNorm η o f := by
  have he : (fun μ ν k=>(precisionCoefficient j μ ν k).re)=fullCoefficient j := by
    funext μ ν k
    rw [precisionCoefficient_convolution,Complex.ofReal_re]
  rw [he]
  have h1 := positiveFine_principal_error j U θ hθ hreg η hη hηupper o f
  have h2 := principalFine_precision_error j U θ hθ hreg η hη hηupper o f
  have ht : channelNorm η o (positiveFine j U f-rectFilter U (fullCoefficient j) f)≤
      channelNorm η o (positiveFine j U f-principalFine j U f)+
        channelNorm η o (principalFine j U f-rectFilter U (fullCoefficient j) f) := by
    unfold channelNorm
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro μ _
    have h := weightedNorm_add_le η o ((positiveFine j U f-principalFine j U f) μ)
      ((principalFine j U f-rectFilter U (fullCoefficient j) f) μ)
    simpa only [Pi.sub_apply,sub_add_sub_cancel] using h
  have hexp : Real.exp η^2≤Real.exp (2*(factorDecayRate/16)) := by
    rw [pow_two,←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  apply (ht.trans (add_le_add h1 h2)).trans
  have hh := mul_le_mul_of_nonneg_right hexp
    (show 0≤(960*curvatureMomentBudget+576*coefficientBudget^2/(factorDecayRate/16)^2)*
      θ*channelNorm η o f by
      have hn : 0≤channelNorm η o f := sum_nonneg (fun _ _=>weightedNorm_nonneg _ _ _)
      positivity [curvatureMomentBudget_pos])
  unfold fullGramBudget
  convert hh using 1 <;> ring

end Mettapedia.QuantumTheory.YangMills.WilsonCurlGram

namespace Mettapedia.QuantumTheory.YangMills.WilsonCurlGram
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot
open WilsonCovariantEnergy WilsonCovariantCommutator WilsonKineticReference WilsonKineticWindingOperators
open WilsonCurlPrincipal

lemma positiveFine_pairing {n : ℕ} (j : ℕ) (U : Link 4 n→SU2) (f g : ChannelField (Fin 4) n) :
    (∑μ : Fin 4,pairing (f μ) (positiveFine j U g μ))=
      ∑p : Plane 4,(wilsonReserve*pairing (curl U f p) (curl U g p)+
        pairing (integerFilter U (WilsonKineticWinding.realCoefficient j p.1.1 p.1.2 false) (curl U f p))
          (integerFilter U (WilsonKineticWinding.realCoefficient j p.1.1 p.1.2 false) (curl U g p))) := by
  unfold positiveFine
  rw [←curl_adjoint]
  apply sum_congr rfl
  intro p _
  rw [positiveCurvature,pairing_add_right,pairing_smul_right,
    ←integerFilter_adjoint U _ (summable_realCoefficient_abs _ _ _ _)]

end Mettapedia.QuantumTheory.YangMills.WilsonCurlGram

