/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingOperators
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedAlias
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedConditionalLocality
/-!
# Integer convolution and the physical rooted channels

Full signed integer paths compose up to the actual plaquette commutator.
For summable scalar coefficients the error is at most
`2*theta*M1(a)*M1(b)` in the exponential counting norm. Matrix coefficients
on m internal channels have error `2*theta*m^2*A*B` when each entry's
weighted first moment is bounded by A or B. All winding paths remain.

The actual 49 free-root coordinates are identified with cell channels.
The channel norm lies between the physical root norm and seven times
that norm. Thus a uniform entry zeroth moment A gives operator bound
343*A, and entry first moments A,B give inverse error 33614*theta*A*B.
Constants are independent of the torus side. The coefficient convolution
inverse identity is an explicit premise; it is not inferred for a
particular Wilson conditional precision from these generic estimates.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
open Finset
open scoped Classical Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingOperators
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot WilsonDyadicGeometry
open WilsonCovariantEnergy WilsonCovariantCommutator WilsonCovariantFourierProduct
open WilsonKineticWinding WilsonKineticReference

lemma coordinateWord_product_weighted {n : ℕ} (U : Link 4 n→SU2) (θ : ℝ)
    (hθ : 0≤θ) (hreg : Regular U θ) (u v : Fin 4→ℤ)
    (η : ℝ) (hη : 0≤η) (o : Site 4 n) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (word U (coordinateWord u) (word U (coordinateWord v) f)-
      word U (coordinateWord (u+v)) f)≤
      (2*θ*(integerLength u:ℝ)*(integerLength v:ℝ))*
        Real.exp (η*((integerLength u:ℝ)+(integerLength v:ℝ)))*weightedNorm η o f := by
  have he : displacement (n:=n) (coordinateWord u++coordinateWord v)=
      displacement (coordinateWord (u+v)) := by
    rw [displacement_append,displacement_coordinateWord,displacement_coordinateWord,
      displacement_coordinateWord]
    funext μ
    simp only [Pi.add_apply,Int.cast_add]
  have h := word_difference_weighted U (coordinateWord u++coordinateWord v)
    (coordinateWord (u+v)) he (2*θ*(integerLength u:ℝ)*(integerLength v:ℝ))
    (by positivity) (fun g=>by
      have hc := coordinateWords_product U θ hθ hreg [0,1,2,3] u v g
      change countingNorm (word U (coordinateWord u) (word U (coordinateWord v) g)-
        word U (coordinateWord (u+v)) g)≤
          2*θ*((coordinateWord u).length:ℝ)*((coordinateWord v).length:ℝ)*countingNorm g at hc
      simpa only [word_append,length_coordinateWord] using hc) η hη o f
  simpa only [word_append,List.length_append,length_coordinateWord,Nat.cast_add] using h

lemma summable_mixed_word_pairs {n : ℕ} (U : Link 4 n→SU2)
    (a b : (Fin 4→ℤ)→ℝ) (ha : Summable (fun k=>|a k|)) (hb : Summable (fun k=>|b k|))
    (w : ((Fin 4→ℤ)×(Fin 4→ℤ))→List Letter) (f : WilsonCovariantEnergy.Field n) :
    Summable (fun k : (Fin 4→ℤ)×(Fin 4→ℤ)=>(a k.1*b k.2) • word U (w k) f) := by
  apply Summable.of_norm_bounded
    ((ha.mul_of_nonneg hb (fun _=>abs_nonneg _) (fun _=>abs_nonneg _)).mul_right (countingNorm f))
  intro k
  rw [norm_smul,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (word_norm_le_counting U (w k) f)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

def integerProductPrincipal {n : ℕ} (U : Link 4 n→SU2) (a b : (Fin 4→ℤ)→ℝ)
    (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  ∑'k : (Fin 4→ℤ)×(Fin 4→ℤ),(a k.1*b k.2) • word U (coordinateWord (k.1+k.2)) f

lemma integerFilter_product_pairs {n : ℕ} (U : Link 4 n→SU2)
    (a b : (Fin 4→ℤ)→ℝ) (ha : Summable (fun k=>|a k|)) (hb : Summable (fun k=>|b k|))
    (f : WilsonCovariantEnergy.Field n) :
    integerFilter U a (integerFilter U b f)=
      ∑'k : (Fin 4→ℤ)×(Fin 4→ℤ),(a k.1*b k.2) •
        word U (coordinateWord k.1++coordinateWord k.2) f := by
  rw [(summable_mixed_word_pairs U a b ha hb _ f).tsum_prod]
  unfold integerFilter
  apply tsum_congr
  intro k
  rw [word_tsum U _ _ (summable_word_series U b hb coordinateWord f),←tsum_const_smul'']
  apply tsum_congr
  intro h
  simp only [word_smul,smul_smul,word_append]

set_option maxHeartbeats 400000 in
theorem integerFilter_product_error {n : ℕ} (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ)
    (a b : (Fin 4→ℤ)→ℝ) (ha : Summable (fun k=>|a k|)) (hb : Summable (fun k=>|b k|))
    (η : ℝ) (hη : 0≤η) (ha1 : Summable (momentTerm a η 1))
    (hb1 : Summable (momentTerm b η 1)) (o : Site 4 n) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (integerFilter U a (integerFilter U b f)-integerProductPrincipal U a b f)≤
      2*θ*coefficientMoment a η 1*coefficientMoment b η 1*weightedNorm η o f := by
  let E (k : (Fin 4→ℤ)×(Fin 4→ℤ)) : WilsonCovariantEnergy.Field n :=
    (a k.1*b k.2) • (word U (coordinateWord k.1++coordinateWord k.2) f-
      word U (coordinateWord (k.1+k.2)) f)
  have hg := summable_mixed_word_pairs U a b ha hb (fun k=>coordinateWord k.1++coordinateWord k.2) f
  have hp := summable_mixed_word_pairs U a b ha hb (fun k=>coordinateWord (k.1+k.2)) f
  have hE : Summable E := by
    simp only [E,smul_sub]
    exact hg.sub hp
  have hpair := ha1.mul_of_nonneg hb1 (momentTerm_nonneg a η 1) (momentTerm_nonneg b η 1)
  have hsum : (∑'k : (Fin 4→ℤ)×(Fin 4→ℤ),momentTerm a η 1 k.1*momentTerm b η 1 k.2)=
      coefficientMoment a η 1*coefficientMoment b η 1 :=
    (ha1.tsum_mul_tsum hb1 hpair).symm
  have he : integerFilter U a (integerFilter U b f)-integerProductPrincipal U a b f=∑'k,E k := by
    rw [integerFilter_product_pairs U a b ha hb f,integerProductPrincipal,←hg.tsum_sub hp]
    apply tsum_congr
    intro k
    simp only [E,smul_sub]
  have hterm (k : (Fin 4→ℤ)×(Fin 4→ℤ)) : weightedNorm η o (E k)≤
      (2*θ*weightedNorm η o f)*(momentTerm a η 1 k.1*momentTerm b η 1 k.2) := by
    dsimp only [E]
    rw [weightedNorm_smul,abs_mul,word_append]
    apply (mul_le_mul_of_nonneg_left
      (coordinateWord_product_weighted U θ hθ hreg k.1 k.2 η hη o f)
      (mul_nonneg (abs_nonneg (a k.1)) (abs_nonneg (b k.2)))).trans_eq
    simp only [momentTerm,mul_add,Real.exp_add,pow_one]
    ring
  rw [he]
  calc
    _≤∑'(k : (Fin 4→ℤ)×(Fin 4→ℤ)),weightedNorm η o (E k) := weightedNorm_tsum_le η o E hE
    _≤∑'(k : (Fin 4→ℤ)×(Fin 4→ℤ)),(2*θ*weightedNorm η o f)*(momentTerm a η 1 k.1*momentTerm b η 1 k.2) :=
      Summable.tsum_le_tsum hterm ((weightedMap η o).summable hE).norm (hpair.mul_left (2*θ*weightedNorm η o f))
    _=_ := by
      rw [tsum_mul_left,hsum]
      ring


def sumPairEquiv : ((Fin 4→ℤ)×(Fin 4→ℤ)) ≃ ((Fin 4→ℤ)×(Fin 4→ℤ)) where
  toFun k := (k.2,k.1-k.2)
  invFun k := (k.1+k.2,k.1)
  left_inv k := by ext <;> simp
  right_inv k := by ext <;> simp

lemma integerProductPrincipal_convolution {n : ℕ} (U : Link 4 n→SU2)
    (a b : (Fin 4→ℤ)→ℝ) (ha : Summable (fun k=>|a k|)) (hb : Summable (fun k=>|b k|))
    (f : WilsonCovariantEnergy.Field n) :
    integerProductPrincipal U a b f=integerFilter U (fun r=>∑'k,a k*b (r-k)) f := by
  have hp := summable_mixed_word_pairs U a b ha hb (fun k=>coordinateWord (k.1+k.2)) f
  have hs : Summable (fun k : (Fin 4→ℤ)×(Fin 4→ℤ)=>a k.1*b k.2) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs,abs_mul] using
      ha.mul_of_nonneg hb (fun _=>abs_nonneg _) (fun _=>abs_nonneg _)
  have ht (r : Fin 4→ℤ) : Summable (fun k=>a k*b (r-k)) :=
    hs.comp_injective (show Function.Injective (fun k : Fin 4→ℤ=>(k,r-k)) from
      fun _ _ h=>congrArg Prod.fst h)
  rw [integerProductPrincipal,←sumPairEquiv.tsum_eq]
  have he : (fun k : (Fin 4→ℤ)×(Fin 4→ℤ)=>
      (a (sumPairEquiv k).1*b (sumPairEquiv k).2) •
        word U (coordinateWord ((sumPairEquiv k).1+(sumPairEquiv k).2)) f)=
      (fun k : (Fin 4→ℤ)×(Fin 4→ℤ)=>
        (a k.2*b (k.1-k.2)) • word U (coordinateWord k.1) f) := by
    funext k
    simp only [sumPairEquiv,Equiv.coe_fn_mk]
    rw [show k.2+(k.1-k.2)=k.1 by abel]
  rw [he]
  have hpair := (hp.comp_injective sumPairEquiv.injective).congr (fun k=>congrFun he k)
  rw [hpair.tsum_prod,integerFilter]
  apply tsum_congr
  intro r
  exact (ht r).tsum_smul_const (word U (coordinateWord r) f)

lemma coordinateWord_weighted {n : ℕ} (U : Link 4 n→SU2) (k : Fin 4→ℤ)
    (η : ℝ) (hη : 0≤η) (o : Site 4 n) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (word U (coordinateWord k) f)≤
      Real.exp (η*(integerLength k:ℝ))*weightedNorm η o f := by
  have h := weightedNorm_endpoint_le η hη o (residue n k) (integerLength k) 1 (by norm_num)
    (fun x=>by
      rw [dist_comm]
      change dist (x+(fun μ=>(k μ : ZMod (n+3))),(0:Fin 4)) (x,(0:Fin 4))≤_
      simpa only [length_coordinateWord,displacement_coordinateWord] using
        displacement_distance_le (coordinateWord k) x)
    f (word U (coordinateWord k) f) (fun x=>by
      rw [coordinateWord_apply,WilsonFlatKineticComparison.norm_adjointAction,one_mul])
  simpa only [one_mul] using h


lemma integerFilter_weighted {n : ℕ} (U : Link 4 n→SU2)
    (a : (Fin 4→ℤ)→ℝ) (ha : Summable (fun k=>|a k|))
    (η : ℝ) (hη : 0≤η) (ha0 : Summable (momentTerm a η 0))
    (o : Site 4 n) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (integerFilter U a f)≤coefficientMoment a η 0*weightedNorm η o f := by
  have hs := summable_word_series U a ha coordinateWord f
  have ht (k : Fin 4→ℤ) : weightedNorm η o (a k • word U (coordinateWord k) f)≤
      momentTerm a η 0 k*weightedNorm η o f := by
    rw [weightedNorm_smul]
    apply (mul_le_mul_of_nonneg_left (coordinateWord_weighted U k η hη o f)
      (abs_nonneg (a k))).trans_eq
    simp only [momentTerm,pow_zero,mul_one,mul_assoc]
  calc
    _≤∑'(k : Fin 4→ℤ),weightedNorm η o (a k • word U (coordinateWord k) f) :=
      weightedNorm_tsum_le η o _ hs
    _≤∑'(k : Fin 4→ℤ),momentTerm a η 0 k*weightedNorm η o f :=
      Summable.tsum_le_tsum ht ((weightedMap η o).summable hs).norm
        (ha0.mul_right (weightedNorm η o f))
    _=_ := by rw [tsum_mul_right];rfl


lemma integerFilter_delta {n : ℕ} (U : Link 4 n→SU2) (f : WilsonCovariantEnergy.Field n) :
    integerFilter U (fun k : Fin 4→ℤ=>if k=0 then 1 else 0) f=f := by
  rw [integerFilter,tsum_eq_single (0:Fin 4→ℤ)]
  · simp [coordinateWord,coordinateWords,axisWord,word]
  · intro k hk
    simp only [hk,ite_false,zero_smul]

lemma integerFilter_inverse_error {n : ℕ} (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ)
    (a b : (Fin 4→ℤ)→ℝ) (ha : Summable (fun k=>|a k|)) (hb : Summable (fun k=>|b k|))
    (hconv : ∀ r : Fin 4→ℤ,(∑'k,a k*b (r-k))=if r=0 then 1 else 0)
    (η : ℝ) (hη : 0≤η) (ha1 : Summable (momentTerm a η 1))
    (hb1 : Summable (momentTerm b η 1)) (o : Site 4 n) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (integerFilter U a (integerFilter U b f)-f)≤
      2*θ*coefficientMoment a η 1*coefficientMoment b η 1*weightedNorm η o f := by
  have h := integerFilter_product_error U θ hθ hreg a b ha hb η hη ha1 hb1 o f
  rw [integerProductPrincipal_convolution U a b ha hb f] at h
  simp_rw [hconv] at h
  rw [integerFilter_delta] at h
  exact h

lemma weightedNorm_sub_le {n : ℕ} (η : ℝ) (o : Site 4 n)
    (f g : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (f-g)≤weightedNorm η o f+weightedNorm η o g := by
  change ‖weightedMap η o (f-g)‖≤‖weightedMap η o f‖+‖weightedMap η o g‖
  rw [map_sub]
  exact norm_sub_le _ _

lemma integerFilter_inverse_coercivity {n : ℕ} (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ)
    (a b : (Fin 4→ℤ)→ℝ) (ha : Summable (fun k=>|a k|)) (hb : Summable (fun k=>|b k|))
    (hconv : ∀ r : Fin 4→ℤ,(∑'k,b k*a (r-k))=if r=0 then 1 else 0)
    (η : ℝ) (hη : 0≤η) (hb0 : Summable (momentTerm b η 0))
    (ha1 : Summable (momentTerm a η 1)) (hb1 : Summable (momentTerm b η 1))
    (o : Site 4 n) (f : WilsonCovariantEnergy.Field n) :
    (1-2*θ*coefficientMoment b η 1*coefficientMoment a η 1)*weightedNorm η o f≤
      coefficientMoment b η 0*weightedNorm η o (integerFilter U a f) := by
  have he := integerFilter_inverse_error U θ hθ hreg b a hb ha hconv η hη hb1 ha1 o f
  have hbnd := integerFilter_weighted U b hb η hη hb0 o (integerFilter U a f)
  have ht := weightedNorm_sub_le η o (integerFilter U b (integerFilter U a f))
    (integerFilter U b (integerFilter U a f)-f)
  rw [show integerFilter U b (integerFilter U a f)-
    (integerFilter U b (integerFilter U a f)-f)=f by abel] at ht
  nlinarith only [he,hbnd,ht]


lemma integerFilter_add {n : ℕ} (U : Link 4 n→SU2)
    (a : (Fin 4→ℤ)→ℝ) (ha : Summable (fun k=>|a k|))
    (f g : WilsonCovariantEnergy.Field n) :
    integerFilter U a (f+g)=integerFilter U a f+integerFilter U a g := by
  simp only [integerFilter,word_add,smul_add]
  exact (summable_word_series U a ha coordinateWord f).tsum_add
    (summable_word_series U a ha coordinateWord g)

lemma integerFilter_zero {n : ℕ} (U : Link 4 n→SU2) (a : (Fin 4→ℤ)→ℝ) :
    integerFilter U a (0 : WilsonCovariantEnergy.Field n)=0 := by
  have hz (k : Fin 4→ℤ) : word U (coordinateWord k) (0 : WilsonCovariantEnergy.Field n)=0 :=
    (wordMap U (coordinateWord k)).map_zero
  simp only [integerFilter,hz,smul_zero,tsum_zero]

lemma integerFilter_sum {n : ℕ} {ι : Type*} (U : Link 4 n→SU2)
    (a : (Fin 4→ℤ)→ℝ) (ha : Summable (fun k=>|a k|))
    (s : Finset ι) (f : ι→WilsonCovariantEnergy.Field n) :
    integerFilter U a (∑i∈s,f i)=∑i∈s,integerFilter U a (f i) := by
  induction s using Finset.induction_on with
  | empty=>simp only [sum_empty,integerFilter_zero]
  | @insert i s hi ih=>simp only [sum_insert hi,integerFilter_add U a ha,ih]

abbrev ChannelField (ι : Type*) (n : ℕ) := ι→WilsonCovariantEnergy.Field n

def channelNorm {n : ℕ} {ι : Type*} [Fintype ι] (η : ℝ) (o : Site 4 n)
    (f : ChannelField ι n) : ℝ := ∑i,weightedNorm η o (f i)

def matrixFilter {n : ℕ} {ι : Type*} [Fintype ι] (U : Link 4 n→SU2)
    (a : ι→ι→(Fin 4→ℤ)→ℝ) (f : ChannelField ι n) : ChannelField ι n :=
  fun i=>∑j,integerFilter U (a i j) (f j)

def matrixProductPrincipal {n : ℕ} {ι : Type*} [Fintype ι] (U : Link 4 n→SU2)
    (a b : ι→ι→(Fin 4→ℤ)→ℝ) (f : ChannelField ι n) : ChannelField ι n :=
  fun i=>∑j,∑k,integerProductPrincipal U (a i j) (b j k) (f k)

lemma matrixFilter_product {n : ℕ} {ι : Type*} [Fintype ι] (U : Link 4 n→SU2)
    (a b : ι→ι→(Fin 4→ℤ)→ℝ) (ha : ∀i j,Summable (fun k=>|a i j k|))
    (f : ChannelField ι n) (i : ι) :
    matrixFilter U a (matrixFilter U b f) i=
      ∑j,∑k,integerFilter U (a i j) (integerFilter U (b j k) (f k)) := by
  simp only [matrixFilter,integerFilter_sum U _ (ha _ _)]

lemma matrixFilter_product_error {n : ℕ} {ι : Type*} [Fintype ι]
    (U : Link 4 n→SU2) (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ)
    (a b : ι→ι→(Fin 4→ℤ)→ℝ)
    (ha : ∀i j,Summable (fun k=>|a i j k|)) (hb : ∀i j,Summable (fun k=>|b i j k|))
    (η : ℝ) (hη : 0≤η)
    (ha1 : ∀i j,Summable (momentTerm (a i j) η 1))
    (hb1 : ∀i j,Summable (momentTerm (b i j) η 1))
    (A B : ℝ) (hA : 0≤A)
    (hAb : ∀i j,coefficientMoment (a i j) η 1≤A)
    (hBb : ∀i j,coefficientMoment (b i j) η 1≤B)
    (o : Site 4 n) (f : ChannelField ι n) :
    channelNorm η o (matrixFilter U a (matrixFilter U b f)-matrixProductPrincipal U a b f)≤
      (2*θ*(Fintype.card ι:ℝ)^2*A*B)*channelNorm η o f := by
  have ht (i j k : ι) :
      weightedNorm η o (integerFilter U (a i j) (integerFilter U (b j k) (f k))-
        integerProductPrincipal U (a i j) (b j k) (f k))≤
        (2*θ*A*B)*weightedNorm η o (f k) := by
    have h := integerFilter_product_error U θ hθ hreg (a i j) (b j k)
      (ha i j) (hb j k) η hη (ha1 i j) (hb1 j k) o (f k)
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (weightedNorm_nonneg _ _ _)
    apply mul_le_mul (mul_le_mul_of_nonneg_left (hAb i j) (by positivity)) (hBb j k)
      (tsum_nonneg (momentTerm_nonneg _ _ _)) (by positivity)
  have hi (i : ι) : weightedNorm η o
      ((matrixFilter U a (matrixFilter U b f)-matrixProductPrincipal U a b f) i)≤
      (Fintype.card ι:ℝ)*(2*θ*A*B)*channelNorm η o f := by
    change weightedNorm η o (matrixFilter U a (matrixFilter U b f) i-
      matrixProductPrincipal U a b f i)≤_
    rw [matrixFilter_product U a b ha,matrixProductPrincipal,←sum_sub_distrib]
    simp_rw [←sum_sub_distrib]
    apply (weightedNorm_sum_le η o univ _).trans
    calc
      _≤∑j : ι,∑k : ι,weightedNorm η o
          (integerFilter U (a i j) (integerFilter U (b j k) (f k))-
            integerProductPrincipal U (a i j) (b j k) (f k)) :=
        sum_le_sum (fun j _=>weightedNorm_sum_le η o univ _)
      _≤∑j : ι,∑k : ι,(2*θ*A*B)*weightedNorm η o (f k) :=
        sum_le_sum (fun j _=>sum_le_sum (fun k _=>ht i j k))
      _=_ := by simp only [←mul_sum,sum_const,card_univ,nsmul_eq_mul,channelNorm];ring
  calc
    _≤∑i : ι,(Fintype.card ι:ℝ)*(2*θ*A*B)*channelNorm η o f :=
      sum_le_sum (fun i _=>hi i)
    _=_ := by simp only [sum_const,card_univ,nsmul_eq_mul];ring


lemma summable_convolution_abs (a b : (Fin 4→ℤ)→ℝ)
    (ha : Summable (fun k=>|a k|)) (hb : Summable (fun k=>|b k|)) :
    Summable (fun r : Fin 4→ℤ=>|∑'k,a k*b (r-k)|) := by
  have hp := ha.mul_of_nonneg hb (fun _=>abs_nonneg _) (fun _=>abs_nonneg _)
  have hs : Summable (fun k : (Fin 4→ℤ)×(Fin 4→ℤ)=>|a k.2| * |b (k.1-k.2)|) :=
    by
      have h := hp.comp_injective sumPairEquiv.injective
      exact h
  apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) _ hs.prod
  intro r
  have ht : Summable (fun k : Fin 4→ℤ=>‖a k*b (r-k)‖) := by
    simpa only [Real.norm_eq_abs,abs_mul] using hs.prod_factor r
  simpa only [Real.norm_eq_abs,abs_mul] using norm_tsum_le_tsum_norm ht

lemma integerFilter_coefficient_sum {n : ℕ} {ι : Type*} (U : Link 4 n→SU2)
    (s : Finset ι) (a : ι→(Fin 4→ℤ)→ℝ)
    (ha : ∀i∈s,Summable (fun k=>|a i k|)) (f : WilsonCovariantEnergy.Field n) :
    integerFilter U (fun k=>∑i∈s,a i k) f=∑i∈s,integerFilter U (a i) f := by
  simp only [integerFilter,Finset.sum_smul]
  exact Summable.tsum_finsetSum (fun i hi=>summable_word_series U (a i) (ha i hi) coordinateWord f)

lemma matrixProductPrincipal_convolution {n : ℕ} {ι : Type*} [Fintype ι]
    (U : Link 4 n→SU2) (a b : ι→ι→(Fin 4→ℤ)→ℝ)
    (ha : ∀i j,Summable (fun k=>|a i j k|)) (hb : ∀i j,Summable (fun k=>|b i j k|))
    (f : ChannelField ι n) :
    matrixProductPrincipal U a b f=
      matrixFilter U (fun i k r=>∑j,∑'u,a i j u*b j k (r-u)) f := by
  funext i
  rw [matrixProductPrincipal,Finset.sum_comm,matrixFilter]
  apply sum_congr rfl
  intro k _
  simp_rw [integerProductPrincipal_convolution U _ _ (ha i _) (hb _ k)]
  exact (integerFilter_coefficient_sum U univ _
    (fun j _=>summable_convolution_abs (a i j) (b j k) (ha i j) (hb j k)) (f k)).symm

lemma matrixFilter_delta {n : ℕ} {ι : Type*} [Fintype ι] (U : Link 4 n→SU2)
    (f : ChannelField ι n) :
    matrixFilter U (fun i j (k : Fin 4→ℤ)=>if i=j ∧ k=0 then 1 else 0) f=f := by
  classical
  funext i
  rw [matrixFilter,Finset.sum_eq_single i]
  · simp only [true_and]
    exact integerFilter_delta U (f i)
  · intro j _ hji
    have hij : i≠j := Ne.symm hji
    simp only [hij,false_and,ite_false,integerFilter,zero_smul,tsum_zero]
  · simp

lemma matrixFilter_inverse_error {n : ℕ} {ι : Type*} [Fintype ι]
    (U : Link 4 n→SU2) (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ)
    (a b : ι→ι→(Fin 4→ℤ)→ℝ)
    (ha : ∀i j,Summable (fun k=>|a i j k|)) (hb : ∀i j,Summable (fun k=>|b i j k|))
    (hconv : ∀i k (r : Fin 4→ℤ),(∑j,∑'u,a i j u*b j k (r-u))=
      if i=k ∧ r=0 then 1 else 0)
    (η : ℝ) (hη : 0≤η)
    (ha1 : ∀i j,Summable (momentTerm (a i j) η 1))
    (hb1 : ∀i j,Summable (momentTerm (b i j) η 1))
    (A B : ℝ) (hA : 0≤A)
    (hAb : ∀i j,coefficientMoment (a i j) η 1≤A)
    (hBb : ∀i j,coefficientMoment (b i j) η 1≤B)
    (o : Site 4 n) (f : ChannelField ι n) :
    channelNorm η o (matrixFilter U a (matrixFilter U b f)-f)≤
      (2*θ*(Fintype.card ι:ℝ)^2*A*B)*channelNorm η o f := by
  have h := matrixFilter_product_error U θ hθ hreg a b ha hb η hη ha1 hb1 A B hA hAb hBb o f
  rw [matrixProductPrincipal_convolution U a b ha hb f] at h
  simp_rw [hconv] at h
  rw [matrixFilter_delta] at h
  exact h


open SU2WilsonAveragedHaarFrames SU2WilsonAveragedRooted SU2WilsonAveragedBlock SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open SU2WilsonAveragedConditionalLocality SU2WilsonAveragedResolvent

def rootChannelEquiv (n : ℕ) : (RootIndex n→ℍ[ℝ]) ≃ₗ[ℝ] ChannelField FreeCell n :=
  (LinearEquiv.piCongrLeft ℝ (fun _ : FreeCell×Site 4 n=>ℍ[ℝ])
    ((rootCellEquiv n).trans (Equiv.prodComm _ _))).trans
    (LinearEquiv.curry ℝ ℍ[ℝ] FreeCell (Site 4 n))

lemma rootChannelEquiv_apply (n : ℕ) (f : RootIndex n→ℍ[ℝ]) (e : FreeCell) (x : Site 4 n) :
    rootChannelEquiv n f e x=f ((rootCellEquiv n).symm (x,e)) := by
  simp [rootChannelEquiv,LinearEquiv.piCongrLeft,LinearEquiv.piCongrLeft']

lemma rootOrigin_rootCell (n : ℕ) (x : Site 4 n) (e : FreeCell) :
    rootOrigin n ((rootCellEquiv n).symm (x,e))=(x,e.val.2) := by
  change halfLink (freeEdge n ((rootCellEquiv n).symm (x,e)))=_
  rw [freeEdge_rootCell,MaxwellAveragedBlock.halfLink_cellPoint]

def rootWeightedNorm {n : ℕ} (η : ℝ) (o : Site 4 n) (f : RootIndex n→ℍ[ℝ]) : ℝ :=
  ‖WithLp.toLp 2 (fun i=>Real.exp (η*dist (rootOrigin n i) (o,(0:Fin 4))) • f i)‖

lemma rootWeightedNorm_nonneg {n : ℕ} (η : ℝ) (o : Site 4 n) (f : RootIndex n→ℍ[ℝ]) :
    0≤rootWeightedNorm η o f := norm_nonneg _

lemma rootWeightedNorm_sq {n : ℕ} (η : ℝ) (o : Site 4 n) (f : RootIndex n→ℍ[ℝ]) :
    rootWeightedNorm η o f^2=∑e,weightedNorm η o (rootChannelEquiv n f e)^2 := by
  rw [rootWeightedNorm,PiLp.norm_sq_eq_of_L2]
  rw [←Equiv.sum_comp (rootCellEquiv n).symm,Fintype.sum_prod_type,Finset.sum_comm]
  apply sum_congr rfl
  intro e _
  simp only [weightedNorm,countingNorm_sq,WilsonCovariantEnergy.energy,
    rootOrigin_rootCell,rootChannelEquiv_apply,spatialWeight]
  rfl

lemma rootWeightedNorm_le_channelNorm {n : ℕ} (η : ℝ) (o : Site 4 n)
    (f : RootIndex n→ℍ[ℝ]) :
    rootWeightedNorm η o f≤channelNorm η o (rootChannelEquiv n f) := by
  have h := Finset.sum_sq_le_sq_sum_of_nonneg
    (s:=univ) (f:=fun e=>weightedNorm η o (rootChannelEquiv n f e))
    (fun e _=>weightedNorm_nonneg _ _ _)
  rw [←rootWeightedNorm_sq] at h
  have hp : 0≤channelNorm η o (rootChannelEquiv n f) :=
    sum_nonneg (fun e _=>weightedNorm_nonneg _ _ _)
  change _≤(channelNorm η o (rootChannelEquiv n f))^2 at h
  nlinarith [rootWeightedNorm_nonneg η o f]

lemma channelNorm_le_rootWeightedNorm {n : ℕ} (η : ℝ) (o : Site 4 n)
    (f : RootIndex n→ℍ[ℝ]) :
    channelNorm η o (rootChannelEquiv n f)≤7*rootWeightedNorm η o f := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun e : FreeCell=>(1:ℝ))
    (fun e=>weightedNorm η o (rootChannelEquiv n f e))
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,freeCell_card] at h
  rw [←rootWeightedNorm_sq] at h
  change (channelNorm η o (rootChannelEquiv n f))^2≤(49:ℝ)*rootWeightedNorm η o f^2 at h
  nlinarith [rootWeightedNorm_nonneg η o f]


lemma matrixFilter_weighted {n : ℕ} {ι : Type*} [Fintype ι]
    (U : Link 4 n→SU2) (a : ι→ι→(Fin 4→ℤ)→ℝ)
    (ha : ∀i j,Summable (fun k=>|a i j k|)) (η : ℝ) (hη : 0≤η)
    (ha0 : ∀i j,Summable (momentTerm (a i j) η 0))
    (A : ℝ) (hAb : ∀i j,coefficientMoment (a i j) η 0≤A)
    (o : Site 4 n) (f : ChannelField ι n) :
    channelNorm η o (matrixFilter U a f)≤(Fintype.card ι:ℝ)*A*channelNorm η o f := by
  have h (i j : ι) : weightedNorm η o (integerFilter U (a i j) (f j))≤
      A*weightedNorm η o (f j) :=
    (integerFilter_weighted U (a i j) (ha i j) η hη (ha0 i j) o (f j)).trans
      (mul_le_mul_of_nonneg_right (hAb i j) (weightedNorm_nonneg _ _ _))
  calc
    _≤∑i : ι,∑j : ι,weightedNorm η o (integerFilter U (a i j) (f j)) :=
      sum_le_sum (fun i _=>weightedNorm_sum_le η o univ _)
    _≤∑i : ι,∑j : ι,A*weightedNorm η o (f j) :=
      sum_le_sum (fun i _=>sum_le_sum (fun j _=>h i j))
    _=_ := by simp only [←mul_sum,sum_const,card_univ,nsmul_eq_mul,channelNorm];ring

def rootFilter {n : ℕ} (U : Link 4 n→SU2)
    (a : FreeCell→FreeCell→(Fin 4→ℤ)→ℝ) (f : RootIndex n→ℍ[ℝ]) : RootIndex n→ℍ[ℝ] :=
  (rootChannelEquiv n).symm (matrixFilter U a (rootChannelEquiv n f))

lemma rootFilter_weighted {n : ℕ} (U : Link 4 n→SU2)
    (a : FreeCell→FreeCell→(Fin 4→ℤ)→ℝ)
    (ha : ∀i j,Summable (fun k=>|a i j k|)) (η : ℝ) (hη : 0≤η)
    (ha0 : ∀i j,Summable (momentTerm (a i j) η 0))
    (A : ℝ) (hA : 0≤A) (hAb : ∀i j,coefficientMoment (a i j) η 0≤A)
    (o : Site 4 n) (f : RootIndex n→ℍ[ℝ]) :
    rootWeightedNorm η o (rootFilter U a f)≤343*A*rootWeightedNorm η o f := by
  apply (rootWeightedNorm_le_channelNorm η o _).trans
  rw [rootFilter,LinearEquiv.apply_symm_apply]
  have h := matrixFilter_weighted U a ha η hη ha0 A hAb o (rootChannelEquiv n f)
  rw [freeCell_card] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (channelNorm_le_rootWeightedNorm η o f)
    (by positivity)).trans_eq (by ring))

lemma rootFilter_inverse_error {n : ℕ} (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ)
    (a b : FreeCell→FreeCell→(Fin 4→ℤ)→ℝ)
    (ha : ∀i j,Summable (fun k=>|a i j k|)) (hb : ∀i j,Summable (fun k=>|b i j k|))
    (hconv : ∀i k (r : Fin 4→ℤ),(∑j,∑'u,a i j u*b j k (r-u))=
      if i=k ∧ r=0 then 1 else 0)
    (η : ℝ) (hη : 0≤η)
    (ha1 : ∀i j,Summable (momentTerm (a i j) η 1))
    (hb1 : ∀i j,Summable (momentTerm (b i j) η 1))
    (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hAb : ∀i j,coefficientMoment (a i j) η 1≤A)
    (hBb : ∀i j,coefficientMoment (b i j) η 1≤B)
    (o : Site 4 n) (f : RootIndex n→ℍ[ℝ]) :
    rootWeightedNorm η o (rootFilter U a (rootFilter U b f)-f)≤
      33614*θ*A*B*rootWeightedNorm η o f := by
  apply (rootWeightedNorm_le_channelNorm η o _).trans
  rw [map_sub]
  simp only [rootFilter,LinearEquiv.apply_symm_apply]
  have h := matrixFilter_inverse_error U θ hθ hreg a b ha hb
    (fun i k r=>by split_ifs with h <;> simpa [h] using hconv i k r) η hη ha1 hb1
    A B hA hAb hBb o (rootChannelEquiv n f)
  rw [freeCell_card] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (channelNorm_le_rootWeightedNorm η o f)
    (by positivity)).trans_eq (by norm_num;ring))

end Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingOperators
