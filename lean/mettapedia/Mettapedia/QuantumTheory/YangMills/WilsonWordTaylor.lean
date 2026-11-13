/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCurvedActionTaylor
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizerHessian
import Mettapedia.QuantumTheory.YangMills.WilsonFlatKineticComparison

/-!
# First-response Taylor bounds for ordered Wilson words

For any ordered pair of unit-quaternion words, subtracting the response in
the original relative imaginary link scores leaves a norm at most half
the squared sum of link chords. No small-field, flatness or distinct-link
hypothesis is used. Reversed factors retain their actual inverse response.

The sixteen averaged Wilson paths are represented by their original
coordinate-ordered connectors, two links and reversed endpoint connector.
Their chord budget agrees exactly with the existing path budget. The
recursive relative score is the genuine first derivative along the
existing fine-link Lie variation, with every repeated occurrence retained.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Finset Set Filter
open MeasureTheory (volume Measure)
open scoped Classical Quaternion Topology InnerProductSpace ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonActionTaylor
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration SU2WilsonAveragedHessian

def wordRelativeScore : List (SU2×SU2)→ℍ
  | []=>0
  | (v,w)::xs=>relativeScore v w+quaternion w*wordRelativeScore xs*quaternion (w⁻¹)

lemma wordRelativeScore_re (xs : List (SU2×SU2)) : (wordRelativeScore xs).re=0 := by
  induction xs with
  | nil=>simp [wordRelativeScore]
  | cons x xs ih=>
    rcases x with ⟨v,w⟩
    have hw : quaternion (w⁻¹)*quaternion w=1:=by rw [←quaternion_mul];simp
    have hr : (quaternion w*wordRelativeScore xs*quaternion (w⁻¹)).re=(wordRelativeScore xs).re := by
      have hcomm (a b : ℍ) : (a*b).re=(b*a).re:=by simp only [Quaternion.re_mul];ring
      rw [hcomm,←mul_assoc,hw,one_mul]
    simp only [wordRelativeScore,Quaternion.re_add,relativeScore_re,hr,ih,add_zero]

lemma wordRelativeScore_first (v w : SU2) (xs : List (SU2×SU2)) :
    wordRelativeScore ((v,w)::xs)*quaternion ((w::xs.map Prod.snd).prod)=
      relativeScore v w*quaternion w*quaternion ((xs.map Prod.snd).prod)+
        quaternion w*(wordRelativeScore xs*quaternion ((xs.map Prod.snd).prod)) := by
  have hw : quaternion (w⁻¹)*quaternion w=1:=by rw [←quaternion_mul];simp
  have hww (q : ℍ) : quaternion (w⁻¹)*(quaternion w*q)=q :=by rw [←mul_assoc,hw,one_mul]
  simp only [wordRelativeScore,List.prod_cons,quaternion_mul,add_mul,mul_assoc,hww]

lemma norm_word_difference (xs : List (SU2×SU2)) :
    ‖quaternion ((xs.map Prod.fst).prod)-quaternion ((xs.map Prod.snd).prod)‖≤
      (xs.map (fun p=>‖quaternion p.1-quaternion p.2‖)).sum := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    rcases x with ⟨v,w⟩
    simp only [List.map_cons,List.prod_cons,quaternion_mul,List.sum_cons]
    have he : quaternion v*quaternion ((xs.map Prod.fst).prod)-quaternion w*quaternion ((xs.map Prod.snd).prod)=
        (quaternion v-quaternion w)*quaternion ((xs.map Prod.fst).prod)+
        quaternion w*(quaternion ((xs.map Prod.fst).prod)-quaternion ((xs.map Prod.snd).prod)) := by noncomm_ring
    rw [he]
    exact (norm_add_le _ _).trans (by simpa only [norm_mul,norm_quaternion,mul_one,one_mul] using
      (add_le_add le_rfl ih))

/-- Every occurrence retains its order, even for repeated and reversed links. -/
lemma norm_word_first_remainder (xs : List (SU2×SU2)) :
    ‖quaternion ((xs.map Prod.fst).prod)-quaternion ((xs.map Prod.snd).prod)-
      wordRelativeScore xs*quaternion ((xs.map Prod.snd).prod)‖≤
      ((xs.map (fun p=>‖quaternion p.1-quaternion p.2‖)).sum)^2/2 := by
  induction xs with
  | nil=>simp [wordRelativeScore]
  | cons x xs ih=>
    rcases x with ⟨v,w⟩
    let P:=quaternion ((xs.map Prod.fst).prod)
    let Q:=quaternion ((xs.map Prod.snd).prod)
    let D:=(xs.map (fun p=>‖quaternion p.1-quaternion p.2‖)).sum
    have hQ : ‖Q‖=1:=norm_quaternion _
    have hd : ‖P-Q‖≤D:=norm_word_difference xs
    have hh:=norm_relative_increment_error v w
    have he : quaternion v*P-quaternion w*Q-
        (relativeScore v w*quaternion w*Q+quaternion w*(wordRelativeScore xs*Q))=
        (quaternion v-quaternion w-relativeScore v w*quaternion w)*Q+
        ((quaternion v-quaternion w)*(P-Q)+quaternion w*(P-Q-wordRelativeScore xs*Q)) := by noncomm_ring
    simp only [List.map_cons,List.sum_cons]
    rw [wordRelativeScore_first]
    simp only [List.prod_cons,quaternion_mul]
    change ‖quaternion v*P-quaternion w*Q-
      (relativeScore v w*quaternion w*Q+quaternion w*(wordRelativeScore xs*Q))‖≤(‖quaternion v-quaternion w‖+D)^2/2
    rw [he]
    have h:=norm_add_le ((quaternion v-quaternion w-relativeScore v w*quaternion w)*Q)
      ((quaternion v-quaternion w)*(P-Q)+quaternion w*(P-Q-wordRelativeScore xs*Q))
    have h':=norm_add_le ((quaternion v-quaternion w)*(P-Q))
      (quaternion w*(P-Q-wordRelativeScore xs*Q))
    simp only [norm_mul,hQ,hh,mul_one,norm_quaternion,one_mul] at h h'
    change ‖P-Q-wordRelativeScore xs*Q‖≤D^2/2 at ih
    nlinarith only [h,h',ih,mul_le_mul_of_nonneg_left hd (norm_nonneg (quaternion v-quaternion w))]

open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration SU2WilsonAveragedHessian

lemma norm_word_score_error (xs : List (SU2×SU2)) :
    ‖(quaternion (((xs.map Prod.fst).prod)*((xs.map Prod.snd).prod)⁻¹)).im-wordRelativeScore xs‖≤
      ((xs.map (fun p=>‖quaternion p.1-quaternion p.2‖)).sum)^2/2 := by
  let v:=(xs.map Prod.fst).prod
  let w:=(xs.map Prod.snd).prod
  let D:=(xs.map (fun p=>‖quaternion p.1-quaternion p.2‖)).sum
  have hw : quaternion w*quaternion (w⁻¹)=1:=by rw [←quaternion_mul];simp
  have he : (quaternion v-quaternion w-wordRelativeScore xs*quaternion w)*quaternion (w⁻¹)=
      quaternion (v*w⁻¹)-1-wordRelativeScore xs := by
    simp only [sub_mul,mul_assoc,hw,mul_one,quaternion_mul]
  have hh:=norm_word_first_remainder xs
  change ‖quaternion v-quaternion w-wordRelativeScore xs*quaternion w‖≤D^2/2 at hh
  have hm:=congrArg norm he
  rw [norm_mul,norm_quaternion,mul_one] at hm
  rw [hm] at hh
  have him : (wordRelativeScore xs).im=wordRelativeScore xs := by
    apply Quaternion.ext <;> simp [wordRelativeScore_re]
  have hi:=WilsonActionTaylor.norm_quaternion_im_le
    (quaternion (v*w⁻¹)-1-wordRelativeScore xs)
  simp only [Quaternion.im_sub,Quaternion.im_one,sub_zero,him] at hi
  exact hi.trans hh

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedPaths
open SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedLinearization

def walkLinks {n : ℕ} (x : Site 4 n) : List (Fin 4)→List (Link 4 n)
  | []=>[]
  | μ::ds=>(x,μ)::walkLinks (x+step μ) ds

def signedValue {E : Type*} [Group E] {n : ℕ} (U : Link 4 n→E) (e : Link 4 n×Bool) : E :=
  if e.2 then (U e.1)⁻¹ else U e.1

@[simp] lemma signedValue_false {E : Type*} [Group E] {n : ℕ} (U : Link 4 n→E) (e : Link 4 n) :
    signedValue U (e,false)=U e:=rfl
@[simp] lemma signedValue_true {E : Type*} [Group E] {n : ℕ} (U : Link 4 n→E) (e : Link 4 n) :
    signedValue U (e,true)=(U e)⁻¹:=rfl

def averagedPathWord {n : ℕ} (l : Link 4 n) (b : SU2WilsonAveragedCurvature.PathIndex) :
    List (Link 4 (doubleIndex n)×Bool) :=
  ((walkLinks (doubleSite l.1) (directions b)).map (fun e=>(e,false)))++
    [((MaxwellAveragedBlock.cellPoint l.1 b,l.2),false),
      ((MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2),false)]++
    ((walkLinks (doubleSite (l.1+step l.2)) (directions b)).reverse.map (fun e=>(e,true)))

lemma walkLinks_value {E : Type*} [Group E] {n : ℕ} (U : Link 4 n→E)
    (x : Site 4 n) (ds : List (Fin 4)) : ((walkLinks x ds).map U).prod=walk U x ds := by
  induction ds generalizing x with
  | nil=>rfl
  | cons μ ds ih=>simp only [walkLinks,List.map_cons,List.prod_cons,walk,ih]

lemma averagedPathWord_value {E : Type*} [Group E] {n : ℕ}
    (U : Link 4 (doubleIndex n)→E) (l : Link 4 n) (b : SU2WilsonAveragedCurvature.PathIndex) :
    ((averagedPathWord l b).map (signedValue U)).prod=path U l b := by
  have hs (xs : List (Link 4 (doubleIndex n))) :
      ((xs.reverse.map (fun e=>(e,true))).map (signedValue U)).prod=((xs.map U).prod)⁻¹ := by
    simpa [signedValue,List.map_map,List.map_reverse,Function.comp_def] using
      (List.prod_inv_reverse (xs.map U)).symm
  simp only [averagedPathWord,List.map_append,List.prod_append]
  rw [hs]
  simp [List.map_map,signedValue,walkLinks_value,path,connector,mul_assoc]
  rfl

lemma walkLinks_sum {n : ℕ} (a : Link 4 n→ℝ) (x : Site 4 n) (ds : List (Fin 4)) :
    ((walkLinks x ds).map a).sum=walkSum a x ds := by
  induction ds generalizing x with
  | nil=>rfl
  | cons μ ds ih=>simp only [walkLinks,List.map_cons,List.sum_cons,walkSum,ih]

def averagedPathPairs {n : ℕ} (U W : Link 4 (doubleIndex n)→SU2)
    (l : Link 4 n) (b : SU2WilsonAveragedCurvature.PathIndex) : List (SU2×SU2) :=
  (averagedPathWord l b).map (fun e=>(signedValue U e,signedValue W e))

lemma averagedPathPairs_values {n : ℕ} (U W : Link 4 (doubleIndex n)→SU2)
    (l : Link 4 n) (b : SU2WilsonAveragedCurvature.PathIndex) :
    ((averagedPathPairs U W l b).map Prod.fst).prod=path U l b ∧
    ((averagedPathPairs U W l b).map Prod.snd).prod=path W l b := by
  simp only [averagedPathPairs,List.map_map,Function.comp_def,averagedPathWord_value]
  trivial

private lemma word_inverse_chord (u v : SU2) :
    ‖quaternion u⁻¹-quaternion v⁻¹‖=‖quaternion u-quaternion v‖ := by
  rw [quaternion_inv_star,quaternion_inv_star,←star_sub,norm_star]

lemma averagedPathPairs_budget {n : ℕ} (U W : Link 4 (doubleIndex n)→SU2)
    (l : Link 4 n) (b : SU2WilsonAveragedCurvature.PathIndex) :
    ((averagedPathPairs U W l b).map (fun p=>‖quaternion p.1-quaternion p.2‖)).sum=
      pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l b := by
  simp only [averagedPathPairs,averagedPathWord,List.map_append,List.sum_append,List.map_map,
    Function.comp_def,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,signedValue_true,signedValue_false,word_inverse_chord,
    List.map_reverse,List.sum_reverse,walkLinks_sum,pathBudget]
  ring

open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration SU2WilsonAveragedHessian
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedPaths SU2WilsonAveragedLinearization
open WilsonFlatKineticComparison

lemma hasDerivAt_word_first {ι : Type*} (v w : ι→SU2) (f : ℝ→ι→SU2)
    (h0 : f 0=w) (hd : ∀i,HasDerivAt (fun t=>quaternion (f t i))
      (relativeScore (v i) (w i)*quaternion (w i)) 0) (xs : List ι) :
    HasDerivAt (fun t=>quaternion ((xs.map (f t)).prod))
      (wordRelativeScore (xs.map (fun i=>(v i,w i)))*quaternion ((xs.map w).prod)) 0 := by
  induction xs with
  | nil=>simpa [wordRelativeScore,quaternion_one] using hasDerivAt_const (0:ℝ) (1:ℍ)
  | cons i xs ih=>
    have hh:=(hd i).mul ih
    have he : ((xs.map (fun i=>(v i,w i))).map Prod.snd).prod=(xs.map w).prod:=by
      simp only [List.map_map,Function.comp_def]
    simp only [h0] at hh
    convert! hh using 1
    · funext t
      simp only [List.map_cons,List.prod_cons,quaternion_mul,Pi.mul_apply]
    · simpa only [List.map_cons,List.map_map,Function.comp_def] using
        (wordRelativeScore_first (v i) (w i) (xs.map (fun i=>(v i,w i))))

def averagedPathFineScore {n : ℕ} (U W : Link 4 (doubleIndex n)→SU2)
    (l : Link 4 n) (b : SU2WilsonAveragedCurvature.PathIndex) : ℍ:=
  wordRelativeScore (averagedPathPairs U W l b)

lemma averagedPathFineScore_re {n : ℕ} (U W : Link 4 (doubleIndex n)→SU2)
    (l : Link 4 n) (b : SU2WilsonAveragedCurvature.PathIndex) :
    (averagedPathFineScore U W l b).re=0:=wordRelativeScore_re _

lemma averagedPathFineScore_error {n : ℕ} (U W : Link 4 (doubleIndex n)→SU2)
    (l : Link 4 n) (b : SU2WilsonAveragedCurvature.PathIndex) :
    ‖(quaternion (path U l b*(path W l b)⁻¹)).im-averagedPathFineScore U W l b‖≤
      (SU2WilsonAveragedNormalizerHessian.pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l b)^2/2 := by
  have hh:=norm_word_score_error (averagedPathPairs U W l b)
  rw [(averagedPathPairs_values U W l b).1,(averagedPathPairs_values U W l b).2,
    averagedPathPairs_budget] at hh
  exact hh

lemma hasDerivAt_averagedPathFineScore {n : ℕ} (U W : Link 4 (doubleIndex n)→SU2)
    (l : Link 4 n) (b : SU2WilsonAveragedCurvature.PathIndex) :
    HasDerivAt (fun t=>quaternion (path (leftVariation W (fun e=>relativeScore (U e) (W e)) t) l b))
      (averagedPathFineScore U W l b*quaternion (path W l b)) 0 := by
  let ξ:=fun e=>relativeScore (U e) (W e)
  let f:=leftVariation W ξ
  have hf : f 0=W:=leftVariation_zero _ _
  have hi (e : Link 4 (doubleIndex n)) : imaginary (vectorL (ξ e))=ξ e := by
    rw [imaginary_vectorL,←Quaternion.sub_re_self,relativeScore_re]
    simp only [Quaternion.coe_zero,sub_zero]
  have hd (e : Link 4 (doubleIndex n)) : HasDerivAt (fun t=>quaternion (f t e))
      (ξ e*quaternion (W e)) 0 := by
    convert! (hasDerivAt_expChart (vectorL (ξ e))).mul_const (quaternion (W e)) using 1
    · funext t
      simp only [f,leftVariation,quaternion_mul]
  have hs (e : Link 4 (doubleIndex n)×Bool) :
      HasDerivAt (fun t=>quaternion (signedValue (f t) e))
        (relativeScore (signedValue U e) (signedValue W e)*quaternion (signedValue W e)) 0 := by
    rcases e with ⟨e,b⟩
    cases b
    · exact hd e
    · have hw : quaternion (W e)*quaternion ((W e)⁻¹)=1:=by rw [←quaternion_mul];simp
      have hh:=(hd e).star
      have he : relativeScore (U e)⁻¹ (W e)⁻¹*quaternion ((W e)⁻¹)=star (ξ e*quaternion (W e)) := by
        rw [relativeScore_inv,star_mul]
        simp only [ξ,relativeScore,Quaternion.star_im,quaternion_inv_star,neg_mul,mul_neg,mul_assoc]
        rw [←quaternion_inv_star]
        rw [hw,mul_one]
      simp only [signedValue_true]
      rw [he]
      convert! hh using 1
      funext t
      rw [quaternion_inv_star]
  have h:=hasDerivAt_word_first (signedValue U) (signedValue W)
    (fun t=>signedValue (f t)) (by rw [hf]) hs (averagedPathWord l b)
  simp only [averagedPathWord_value] at h
  simpa only [averagedPathFineScore,averagedPathPairs,f,ξ] using h
end Mettapedia.QuantumTheory.YangMills.WilsonActionTaylor
