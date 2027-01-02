/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingProducts

/-!
# Rectangular covariant filters and weighted convolution

Integer filters between different finite channel sets compose with error
`2*theta*card(output)*card(middle)*A1*B1` in the spatial counting norm.
The convolution is exact at the coefficient level. Weighted absolute
summability and zeroth and first moments are proved, including every
integer winding. Constants depend on coefficient moments and channel
counts, never on the lattice volume.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingOperators
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot WilsonDyadicGeometry
open WilsonCovariantEnergy WilsonCovariantCommutator WilsonCovariantFourierProduct
open WilsonKineticWinding WilsonKineticReference
def rectFilter {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] (U : Link 4 n→SU2)
    (a : ι→κ→(Fin 4→ℤ)→ℝ) (f : ChannelField κ n) : ChannelField ι n :=
  fun i=>∑j,integerFilter U (a i j) (f j)

def rectProductPrincipal {n : ℕ} {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ] (U : Link 4 n→SU2)
    (a : ι→κ→(Fin 4→ℤ)→ℝ) (b : κ→σ→(Fin 4→ℤ)→ℝ) (f : ChannelField σ n) : ChannelField ι n :=
  fun i=>∑j,∑k,integerProductPrincipal U (a i j) (b j k) (f k)

lemma rectFilter_product {n : ℕ} {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ] (U : Link 4 n→SU2)
    (a : ι→κ→(Fin 4→ℤ)→ℝ) (b : κ→σ→(Fin 4→ℤ)→ℝ) (ha : ∀i j,Summable (fun k=>|a i j k|))
    (f : ChannelField σ n) (i : ι) :
    rectFilter U a (rectFilter U b f) i=
      ∑j,∑k,integerFilter U (a i j) (integerFilter U (b j k) (f k)) := by
  simp only [rectFilter,integerFilter_sum U _ (ha _ _)]

lemma rectFilter_product_error {n : ℕ} {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ]
    (U : Link 4 n→SU2) (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ)
    (a : ι→κ→(Fin 4→ℤ)→ℝ) (b : κ→σ→(Fin 4→ℤ)→ℝ)
    (ha : ∀i j,Summable (fun k=>|a i j k|)) (hb : ∀i j,Summable (fun k=>|b i j k|))
    (η : ℝ) (hη : 0≤η)
    (ha1 : ∀i j,Summable (momentTerm (a i j) η 1))
    (hb1 : ∀i j,Summable (momentTerm (b i j) η 1))
    (A B : ℝ) (hA : 0≤A)
    (hAb : ∀i j,coefficientMoment (a i j) η 1≤A)
    (hBb : ∀i j,coefficientMoment (b i j) η 1≤B)
    (o : Site 4 n) (f : ChannelField σ n) :
    channelNorm η o (rectFilter U a (rectFilter U b f)-rectProductPrincipal U a b f)≤
      (2*θ*(Fintype.card ι:ℝ)*(Fintype.card κ:ℝ)*A*B)*channelNorm η o f := by
  have ht (i : ι) (j : κ) (k : σ) :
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
      ((rectFilter U a (rectFilter U b f)-rectProductPrincipal U a b f) i)≤
      (Fintype.card κ:ℝ)*(2*θ*A*B)*channelNorm η o f := by
    change weightedNorm η o (rectFilter U a (rectFilter U b f) i-
      rectProductPrincipal U a b f i)≤_
    rw [rectFilter_product U a b ha,rectProductPrincipal,←sum_sub_distrib]
    simp_rw [←sum_sub_distrib]
    apply (weightedNorm_sum_le η o univ _).trans
    calc
      _≤∑j : κ,∑k : σ,weightedNorm η o
          (integerFilter U (a i j) (integerFilter U (b j k) (f k))-
            integerProductPrincipal U (a i j) (b j k) (f k)) :=
        sum_le_sum (fun j _=>weightedNorm_sum_le η o univ _)
      _≤∑j : κ,∑k : σ,(2*θ*A*B)*weightedNorm η o (f k) :=
        sum_le_sum (fun j _=>sum_le_sum (fun k _=>ht i j k))
      _=_ := by simp only [←mul_sum,sum_const,card_univ,nsmul_eq_mul,channelNorm];ring
  calc
    _≤∑i : ι,(Fintype.card κ:ℝ)*(2*θ*A*B)*channelNorm η o f :=
      sum_le_sum (fun i _=>hi i)
    _=_ := by simp only [sum_const,card_univ,nsmul_eq_mul];ring

lemma rectProductPrincipal_convolution {n : ℕ} {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ]
    (U : Link 4 n→SU2) (a : ι→κ→(Fin 4→ℤ)→ℝ) (b : κ→σ→(Fin 4→ℤ)→ℝ)
    (ha : ∀i j,Summable (fun k=>|a i j k|)) (hb : ∀i j,Summable (fun k=>|b i j k|))
    (f : ChannelField σ n) :
    rectProductPrincipal U a b f=
      rectFilter U (fun i k r=>∑j,∑'u,a i j u*b j k (r-u)) f := by
  funext i
  rw [rectProductPrincipal,Finset.sum_comm,rectFilter]
  apply sum_congr rfl
  intro k _
  simp_rw [integerProductPrincipal_convolution U _ _ (ha i _) (hb _ k)]
  exact (integerFilter_coefficient_sum U univ _
    (fun j _=>summable_convolution_abs (a i j) (b j k) (ha i j) (hb j k)) (f k)).symm

lemma rectFilter_weighted {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : Link 4 n→SU2) (a : ι→κ→(Fin 4→ℤ)→ℝ)
    (ha : ∀i j,Summable (fun k=>|a i j k|)) (η : ℝ) (hη : 0≤η)
    (ha0 : ∀i j,Summable (momentTerm (a i j) η 0))
    (A : ℝ) (hAb : ∀i j,coefficientMoment (a i j) η 0≤A)
    (o : Site 4 n) (f : ChannelField κ n) :
    channelNorm η o (rectFilter U a f)≤(Fintype.card ι:ℝ)*A*channelNorm η o f := by
  have h (i : ι) (j : κ) : weightedNorm η o (integerFilter U (a i j) (f j))≤
      A*weightedNorm η o (f j) :=
    (integerFilter_weighted U (a i j) (ha i j) η hη (ha0 i j) o (f j)).trans
      (mul_le_mul_of_nonneg_right (hAb i j) (weightedNorm_nonneg _ _ _))
  calc
    _≤∑i : ι,∑j : κ,weightedNorm η o (integerFilter U (a i j) (f j)) :=
      sum_le_sum (fun i _=>weightedNorm_sum_le η o univ _)
    _≤∑i : ι,∑j : κ,A*weightedNorm η o (f j) :=
      sum_le_sum (fun i _=>sum_le_sum (fun j _=>h i j))
    _=_ := by simp only [←mul_sum,sum_const,card_univ,nsmul_eq_mul,channelNorm];ring


set_option maxHeartbeats 2000000 in
lemma weighted_convolution_bound (a b w : (Fin 4→ℤ)→ℝ)
    (hw : ∀k,0≤w k) (hm : ∀u v,w (u+v)≤w u*w v)
    (ha : Summable (fun k=>|a k|)) (hb : Summable (fun k=>|b k|))
    (haW : Summable (fun k=>|a k| *w k)) (hbW : Summable (fun k=>|b k| *w k)) :
    Summable (fun r : Fin 4→ℤ=>|∑'u,a u*b (r-u)| *w r) ∧
      (∑'r : Fin 4→ℤ,|∑'u,a u*b (r-u)| *w r)≤
        (∑'u,|a u| *w u)*(∑'v,|b v| *w v) := by
  have hp := haW.mul_of_nonneg hbW (fun k=>mul_nonneg (abs_nonneg _) (hw k))
    (fun k=>mul_nonneg (abs_nonneg _) (hw k))
  have hs : Summable (fun k : (Fin 4→ℤ)×(Fin 4→ℤ)=>
      (|a k.2| *w k.2)*(|b (k.1-k.2)| *w (k.1-k.2))) := by
    have h := hp.comp_injective sumPairEquiv.injective
    exact h
  have hp0 := ha.mul_of_nonneg hb (fun _=>abs_nonneg _) (fun _=>abs_nonneg _)
  have hs0 : Summable (fun k : (Fin 4→ℤ)×(Fin 4→ℤ)=>|a k.2| *|b (k.1-k.2)|) := by
    have h := hp0.comp_injective sumPairEquiv.injective
    exact h
  have he (r : Fin 4→ℤ) : |∑'u,a u*b (r-u)| *w r≤
      ∑'u,(|a u| *w u)*(|b (r-u)| *w (r-u)) := by
    have h := norm_tsum_le_tsum_norm
      (show Summable (fun u : Fin 4→ℤ=>‖a u*b (r-u)‖) by
        simpa only [Real.norm_eq_abs,abs_mul] using hs0.prod_factor r)
    calc
      _≤(∑'u,|a u| *|b (r-u)|)*w r :=
        mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs,abs_mul] using h) (hw r)
      _=∑'u,(|a u| *|b (r-u)|)*w r := (tsum_mul_right).symm
      _≤_ := Summable.tsum_le_tsum (fun u=>by
        have h := mul_le_mul_of_nonneg_left (hm u (r-u))
          (mul_nonneg (abs_nonneg (a u)) (abs_nonneg (b (r-u))))
        rw [show u+(r-u)=r by abel] at h
        exact h.trans_eq (by ring)) ((hs0.prod_factor r).mul_right (w r)) (hs.prod_factor r)
  have hW : Summable (fun r : Fin 4→ℤ=>|∑'u,a u*b (r-u)| *w r) :=
    Summable.of_nonneg_of_le (fun r=>mul_nonneg (abs_nonneg _) (hw r)) he hs.prod
  refine ⟨hW,(hW.tsum_le_tsum he hs.prod).trans_eq ?_⟩
  rw [←hs.tsum_prod]
  change (∑'k : (Fin 4→ℤ)×(Fin 4→ℤ),
    (|a (sumPairEquiv k).1| *w (sumPairEquiv k).1)*
      (|b (sumPairEquiv k).2| *w (sumPairEquiv k).2))=_
  exact (sumPairEquiv.tsum_eq (fun k : (Fin 4→ℤ)×(Fin 4→ℤ)=>
    (|a k.1| * w k.1)*(|b k.2| * w k.2))).trans (haW.tsum_mul_tsum hbW hp).symm

lemma integerLength_add (u v : Fin 4→ℤ) :
    integerLength (u+v)≤ integerLength u+integerLength v := by
  unfold integerLength
  rw [←sum_add_distrib]
  exact sum_le_sum (fun i _=>Int.natAbs_add_le (u i) (v i))

lemma exponential_weight_submultiplicative (η : ℝ) (hη : 0≤η)
    (u v : Fin 4→ℤ) :
    Real.exp (η*(integerLength (u+v):ℝ))≤
      Real.exp (η*(integerLength u:ℝ))*Real.exp (η*(integerLength v:ℝ)) := by
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : (integerLength (u+v):ℝ)≤(integerLength u:ℝ)+(integerLength v:ℝ) :=
    by exact_mod_cast integerLength_add u v
  nlinarith only [mul_le_mul_of_nonneg_left h hη]

lemma first_weight_submultiplicative (η : ℝ) (hη : 0≤η)
    (u v : Fin 4→ℤ) :
    Real.exp (η*(integerLength (u+v):ℝ))*(1+(integerLength (u+v):ℝ))≤
      (Real.exp (η*(integerLength u:ℝ))*(1+(integerLength u:ℝ)))*
        (Real.exp (η*(integerLength v:ℝ))*(1+(integerLength v:ℝ))) := by
  have h : (integerLength (u+v):ℝ)≤(integerLength u:ℝ)+(integerLength v:ℝ) :=
    by exact_mod_cast integerLength_add u v
  have h' : 1+(integerLength (u+v):ℝ)≤
      (1+(integerLength u:ℝ))*(1+(integerLength v:ℝ)) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (integerLength u))
      (Nat.cast_nonneg (α:=ℝ) (integerLength v))]
  exact (mul_le_mul (exponential_weight_submultiplicative η hη u v) h'
    (by positivity) (by positivity)).trans_eq (by ring)

lemma momentTerm_zero (a : (Fin 4→ℤ)→ℝ) (η : ℝ) :
    momentTerm a η 0=(fun k=>|a k| * Real.exp (η*(integerLength k:ℝ))) := by
  funext k
  simp only [momentTerm,pow_zero,mul_one]

lemma convolution_moment_zero (a b : (Fin 4→ℤ)→ℝ) (η : ℝ) (hη : 0≤η)
    (ha : Summable (fun k=>|a k|)) (hb : Summable (fun k=>|b k|))
    (ha0 : Summable (momentTerm a η 0)) (hb0 : Summable (momentTerm b η 0)) :
    Summable (momentTerm (fun r : Fin 4→ℤ=>∑'u,a u*b (r-u)) η 0) ∧
      coefficientMoment (fun r : Fin 4→ℤ=>∑'u,a u*b (r-u)) η 0≤
        coefficientMoment a η 0*coefficientMoment b η 0 := by
  simpa only [coefficientMoment,momentTerm_zero] using
    weighted_convolution_bound a b (fun k=>Real.exp (η*(integerLength k:ℝ)))
      (fun k=>(Real.exp_pos _).le) (exponential_weight_submultiplicative η hη) ha hb
      (by simpa only [momentTerm_zero] using ha0)
      (by simpa only [momentTerm_zero] using hb0)

lemma convolution_moment_first (a b : (Fin 4→ℤ)→ℝ) (η : ℝ) (hη : 0≤η)
    (ha : Summable (fun k=>|a k|)) (hb : Summable (fun k=>|b k|))
    (ha0 : Summable (momentTerm a η 0)) (hb0 : Summable (momentTerm b η 0))
    (ha1 : Summable (momentTerm a η 1)) (hb1 : Summable (momentTerm b η 1)) :
    Summable (momentTerm (fun r : Fin 4→ℤ=>∑'u,a u*b (r-u)) η 1) ∧
      coefficientMoment (fun r : Fin 4→ℤ=>∑'u,a u*b (r-u)) η 1≤
        (coefficientMoment a η 0+coefficientMoment a η 1)*
          (coefficientMoment b η 0+coefficientMoment b η 1) := by
  let w (k : Fin 4→ℤ) := Real.exp (η*(integerLength k:ℝ))*(1+(integerLength k:ℝ))
  have hw (c : (Fin 4→ℤ)→ℝ) (k : Fin 4→ℤ) :
      |c k| *w k=momentTerm c η 0 k+momentTerm c η 1 k := by
    simp only [w,momentTerm,pow_zero,pow_one];ring
  have haW : Summable (fun k=>|a k| *w k) := by simp_rw [hw];exact ha0.add ha1
  have hbW : Summable (fun k=>|b k| *w k) := by simp_rw [hw];exact hb0.add hb1
  have hh := weighted_convolution_bound a b w (fun k=>by dsimp [w];positivity)
    (first_weight_submultiplicative η hη) ha hb haW hbW
  let c := fun r : Fin 4→ℤ=>∑'u,a u*b (r-u)
  have he (k : Fin 4→ℤ) : momentTerm c η 1 k≤|c k| *w k := by
    rw [hw];exact le_add_of_nonneg_left (momentTerm_nonneg _ _ _ _)
  have hc : Summable (momentTerm c η 1) :=
    Summable.of_nonneg_of_le (momentTerm_nonneg _ _ _) he hh.1
  refine ⟨hc,(hc.tsum_le_tsum he hh.1).trans ?_⟩
  apply hh.2.trans_eq
  simp_rw [hw]
  rw [ha0.tsum_add ha1,hb0.tsum_add hb1]
  rfl

end Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingOperators
