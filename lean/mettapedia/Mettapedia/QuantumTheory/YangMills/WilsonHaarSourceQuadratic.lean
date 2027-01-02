/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonHaarSourceCost
import Mettapedia.QuantumTheory.YangMills.WilsonWordTaylor

/-!
# Local change of the Wilson history cost relative to its covariant quadratic

A difference of two remainders at the same reference in an ordered word of
length `N` costs at most `N * θ` times the sum of changed factor chords, when
both sets of factors are within chord `θ` of the reference. Inverse and
repeated factors are counted. The actual sixteen averaging paths have at
most ten occurrences. Replacing the square of the imaginary constraint by
its square in the fine-link responses gains a factor `320 * θ^2` times the
explicit path and retained-link movement. The normalized kernel then has
error modulus `160*s*θ^2 + (3*s+848)*(10*θ)^3`, with every retained path loop
kept at its finite coefficient.

At a compatible flat reference family these quadratics are precisely the
native covariant curl and the derivative of the actual averaged block.
The complete normalized history cost splits into these kinetic terms, the
exact retained path loops, and the original Wilson and kernel remainders.
The Wilson action occurs once. Only changed plaquettes and kernel rows need
small charts. Summing over finite histories counts each intermediate field
once as fine and once as retained, giving `73/8` on explicit history movement
with the finest field counted at `65/8` and the retained field at one.

In independent Haar variables the history scores are exactly the relative
imaginary coordinates. At the canonical flat reference family the quadratic
is the squared norm of the native real row operator with its `β/2` factor.
For fixed retained field and `s = 4 * βStart`, thermal radius `p / sqrt β`
and a supplied movement budget `K * p / sqrt β` give remainder bound
`11752*K*p^3/sqrt β + 7957000*K*p^4/β` in the comparable-coupling window.
The total movement of the proposed source map, the completed reference
comparison and the integrated exceptional contribution are separate estimates.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Finset
open scoped Classical Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonHaarSourceQuadratic
open SU2WilsonBlockPilot SU2WilsonBlockIntegration SU2WilsonCoordinates
open WilsonActionTaylor WilsonHaarSourceCost

lemma relativeScore_difference (u w b : SU2) :
    ‖relativeScore u b-relativeScore w b‖≤‖quaternion u-quaternion w‖ := by
  unfold relativeScore
  rw [←Quaternion.im_sub,←Kernel.right_chord u w b]
  exact norm_quaternion_im_le _

private lemma increment_difference (u w b : SU2) {θ : ℝ} (hθ : 0≤θ)
    (hu : ‖quaternion u-quaternion b‖≤θ) (hw : ‖quaternion w-quaternion b‖≤θ) :
    ‖(quaternion u-quaternion b-relativeScore u b*quaternion b)-
      (quaternion w-quaternion b-relativeScore w b*quaternion b)‖≤
      θ*‖quaternion u-quaternion w‖ := by
  rw [relative_increment_error,relative_increment_error,←sub_smul,norm_smul,norm_quaternion,mul_one,
    Real.norm_eq_abs,neg_sub_neg]
  rw [←Kernel.right_chord u w b]
  rw [abs_sub_comm]
  exact normal_potential_difference (u*b⁻¹) (w*b⁻¹) hθ
    (by rwa [Kernel.aligned_chord]) (by rwa [Kernel.aligned_chord])

def wordMovement {ι : Type*} (xs : List ι) (U W : ι→SU2) : ℝ :=
  (xs.map (fun i=>‖quaternion (U i)-quaternion (W i)‖)).sum

private lemma wordMovement_nonneg {ι : Type*} (xs : List ι) (U W : ι→SU2) :
    0≤wordMovement xs U W := by
  induction xs with
  | nil=>simp [wordMovement]
  | cons e xs ih=>exact add_nonneg (norm_nonneg _) ih

private lemma wordMovement_le_length {ι : Type*} (xs : List ι) (U W : ι→SU2) {θ : ℝ}
    (h : ∀i∈xs,‖quaternion (U i)-quaternion (W i)‖≤θ) :
    wordMovement xs U W≤xs.length*θ := by
  induction xs with
  | nil=>simp [wordMovement]
  | cons e xs ih=>
    have he:=h e (List.mem_cons_self)
    have ht:=ih (fun i hi=>h i (List.mem_cons_of_mem _ hi))
    simp only [wordMovement,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    linarith only [he,ht]

private lemma word_product_difference {ι : Type*} (xs : List ι) (U W : ι→SU2) :
    ‖quaternion ((xs.map U).prod)-quaternion ((xs.map W).prod)‖≤wordMovement xs U W := by
  simpa only [wordMovement,List.map_map,Function.comp_def] using
    norm_word_difference (xs.map (fun i=>(U i,W i)))

lemma wordScore_difference {ι : Type*} (xs : List ι) (U W B : ι→SU2) :
    ‖wordRelativeScore (xs.map (fun i=>(U i,B i)))-
      wordRelativeScore (xs.map (fun i=>(W i,B i)))‖≤wordMovement xs U W := by
  induction xs with
  | nil=>simp [wordMovement,wordRelativeScore]
  | cons e xs ih=>
    simp only [List.map_cons,wordRelativeScore]
    have h : ∀a b c d : ℍ, (a+quaternion (B e)*b*quaternion ((B e)⁻¹))-
        (c+quaternion (B e)*d*quaternion ((B e)⁻¹))=
        (a-c)+quaternion (B e)*(b-d)*quaternion ((B e)⁻¹) := by
      intros; noncomm_ring
    rw [h]
    exact (norm_add_le _ _).trans (by simpa only [norm_mul,norm_quaternion,one_mul,mul_one,wordMovement,List.map_cons,List.sum_cons] using
      (add_le_add (relativeScore_difference (U e) (W e) (B e)) ih))

/-- The remainder after the true ordered first response at the shared reference. -/
def wordRemainder {ι : Type*} (xs : List ι) (U B : ι→SU2) : ℍ :=
  quaternion ((xs.map U).prod)-quaternion ((xs.map B).prod)-
    wordRelativeScore (xs.map (fun i=>(U i,B i)))*quaternion ((xs.map B).prod)

private lemma wordRemainder_cons {ι : Type*} (e : ι) (xs : List ι) (U B : ι→SU2) :
    wordRemainder (e::xs) U B=
      (quaternion (U e)-quaternion (B e)-relativeScore (U e) (B e)*quaternion (B e))*
        quaternion ((xs.map B).prod)+
      (quaternion (U e)-quaternion (B e))*(quaternion ((xs.map U).prod)-quaternion ((xs.map B).prod))+
      quaternion (B e)*wordRemainder xs U B := by
  simp only [wordRemainder,List.map_cons]
  rw [←show (List.map (fun i=>(U i,B i)) xs).map Prod.snd=xs.map B from by
    simp only [List.map_map,Function.comp_def],wordRelativeScore_first]
  simp only [List.map_map,Function.comp_def,List.prod_cons,quaternion_mul]
  noncomm_ring

/-- The chord cost counts occurrences, even when an oriented link repeats. -/
theorem wordRemainder_difference {ι : Type*} (xs : List ι) (U W B : ι→SU2) {θ : ℝ}
    (hθ : 0≤θ) (hU : ∀i∈xs,‖quaternion (U i)-quaternion (B i)‖≤θ)
    (hW : ∀i∈xs,‖quaternion (W i)-quaternion (B i)‖≤θ) :
    ‖wordRemainder xs U B-wordRemainder xs W B‖≤xs.length*θ*wordMovement xs U W := by
  induction xs with
  | nil=>simp [wordRemainder,wordRelativeScore,wordMovement]
  | cons e xs ih=>
    let d:=‖quaternion (U e)-quaternion (W e)‖
    let D:=wordMovement xs U W
    let L:ℝ:=xs.length
    let p:=quaternion ((xs.map U).prod)
    let q:=quaternion ((xs.map W).prod)
    let r:=quaternion ((xs.map B).prod)
    let N (u : SU2) := quaternion u-quaternion (B e)-relativeScore u (B e)*quaternion (B e)
    have heU:=hU e List.mem_cons_self
    have heW:=hW e List.mem_cons_self
    have htU:=fun i hi=>hU i (List.mem_cons_of_mem e hi)
    have htW:=fun i hi=>hW i (List.mem_cons_of_mem e hi)
    have hp : ‖p-r‖≤L*θ := (word_product_difference xs U B).trans (wordMovement_le_length xs U B htU)
    have hq : ‖p-q‖≤D := word_product_difference xs U W
    have hN : ‖N (U e)-N (W e)‖≤θ*d := increment_difference _ _ _ hθ heU heW
    have hr : ‖r‖=1 := norm_quaternion _
    have htail : ‖wordRemainder xs U B-wordRemainder xs W B‖≤L*θ*D := ih htU htW
    rw [wordRemainder_cons,wordRemainder_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    change ‖(N (U e)*r+(quaternion (U e)-quaternion (B e))*(p-r)+
        quaternion (B e)*wordRemainder xs U B)-
      (N (W e)*r+(quaternion (W e)-quaternion (B e))*(q-r)+
        quaternion (B e)*wordRemainder xs W B)‖≤(L+1)*θ*(d+D)
    have hsplit : (N (U e)*r+(quaternion (U e)-quaternion (B e))*(p-r)+
        quaternion (B e)*wordRemainder xs U B)-
      (N (W e)*r+(quaternion (W e)-quaternion (B e))*(q-r)+
        quaternion (B e)*wordRemainder xs W B)=
      (N (U e)-N (W e))*r+(quaternion (U e)-quaternion (W e))*(p-r)+
        (quaternion (W e)-quaternion (B e))*(p-q)+
        quaternion (B e)*(wordRemainder xs U B-wordRemainder xs W B) := by noncomm_ring
    rw [hsplit]
    let a := (N (U e)-N (W e))*r
    let b := (quaternion (U e)-quaternion (W e))*(p-r)
    let c := (quaternion (W e)-quaternion (B e))*(p-q)
    let f := quaternion (B e)*(wordRemainder xs U B-wordRemainder xs W B)
    change ‖a+b+c+f‖≤_
    have hsum : ‖a+b+c+f‖≤‖a‖+‖b‖+‖c‖+‖f‖ :=
      (norm_add_le (a+b+c) f).trans (add_le_add
        ((norm_add_le (a+b) c).trans (add_le_add (norm_add_le a b) le_rfl)) le_rfl)
    simp only [a,b,c,f,norm_mul,hr,mul_one,norm_quaternion,one_mul] at hsum
    have hpd := mul_le_mul_of_nonneg_left hp (show 0≤d from norm_nonneg _)
    have hqd := mul_le_mul heW hq (norm_nonneg _) hθ
    exact hsum.trans ((add_le_add (add_le_add (add_le_add hN hpd) hqd) htail).trans_eq (by ring))

lemma wordImaginaryRemainder_eq {ι : Type*} (xs : List ι) (U B : ι→SU2) :
    (wordRemainder xs U B*quaternion (((xs.map B).prod)⁻¹)).im=
      relativeScore ((xs.map U).prod) ((xs.map B).prod)-wordRelativeScore (xs.map (fun i=>(U i,B i))) := by
  have hb : quaternion ((xs.map B).prod)*quaternion (((xs.map B).prod)⁻¹)=1 := by
    rw [←quaternion_mul,mul_inv_cancel,quaternion_one]
  have hi : (wordRelativeScore (xs.map (fun i=>(U i,B i)))).im=
      wordRelativeScore (xs.map (fun i=>(U i,B i))) := by
    apply Quaternion.ext <;> simp [wordRelativeScore_re]
  simp only [wordRemainder,sub_mul,mul_assoc,hb,mul_one,←quaternion_mul _ (((xs.map B).prod)⁻¹),
    Quaternion.im_sub,Quaternion.im_one,sub_zero,hi,relativeScore]

lemma wordImaginaryRemainder_difference {ι : Type*} (xs : List ι) (U W B : ι→SU2) {θ : ℝ}
    (hθ : 0≤θ) (hU : ∀i∈xs,‖quaternion (U i)-quaternion (B i)‖≤θ)
    (hW : ∀i∈xs,‖quaternion (W i)-quaternion (B i)‖≤θ) :
    ‖(relativeScore ((xs.map U).prod) ((xs.map B).prod)-wordRelativeScore (xs.map (fun i=>(U i,B i))))-
      (relativeScore ((xs.map W).prod) ((xs.map B).prod)-wordRelativeScore (xs.map (fun i=>(W i,B i))))‖≤
      xs.length*θ*wordMovement xs U W := by
  rw [←wordImaginaryRemainder_eq,←wordImaginaryRemainder_eq,←Quaternion.im_sub,←sub_mul]
  exact (norm_quaternion_im_le _).trans (by
    rw [norm_mul,norm_quaternion,mul_one]
    exact wordRemainder_difference xs U W B hθ hU hW)

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedPaths
open SU2WilsonAveragedCurvature SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedFiniteEnergy

private lemma length_walkLinks {n : ℕ} (x : Site 4 n) (ds : List (Fin 4)) :
    (walkLinks x ds).length=ds.length := by
  induction ds generalizing x with
  | nil=>rfl
  | cons a ds ih=>simp only [walkLinks,List.length_cons,ih]

lemma length_averagedPathWord_le {n : ℕ} (l : Link 4 n) (i : PathIndex) :
    (averagedPathWord l i).length≤10 := by
  simp only [averagedPathWord,List.length_append,List.length_map,List.length_reverse,length_walkLinks,
    List.length_cons,List.length_nil]
  have h:=SU2WilsonAveragedStability.directions_length i
  omega

private lemma path_wordMovement {n : ℕ} (U W : Link 4 (doubleIndex n)→SU2)
    (l : Link 4 n) (i : PathIndex) :
    wordMovement (averagedPathWord l i) (signedValue U) (signedValue W)=pathBudget (fieldChord U W) l i := by
  change _=pathBudget (fun e=>‖quaternion (U e)-quaternion (W e)‖) l i
  simpa only [wordMovement,averagedPathPairs,List.map_map,Function.comp_def] using
    averagedPathPairs_budget U W l i

private lemma signedValue_chord {n : ℕ} (U W : Link 4 n→SU2) (e : Link 4 n×Bool) :
    ‖quaternion (signedValue U e)-quaternion (signedValue W e)‖=fieldChord U W e.1 := by
  rcases e with ⟨e,b⟩
  cases b
  · rfl
  · simp only [signedValue_true,fieldChord,norm_quaternion_inv_difference]

lemma pathBudget_le_of_small {n : ℕ} (U A : Link 4 (doubleIndex n)→SU2)
    (l : Link 4 n) (i : PathIndex) {θ : ℝ} (hθ : 0≤θ)
    (h : ∀e∈averagedPathWord l i,fieldChord U A e.1≤θ) :
    pathBudget (fieldChord U A) l i≤10*θ := by
  rw [←path_wordMovement]
  exact (wordMovement_le_length _ _ _ (fun e he=>by rw [signedValue_chord];exact h e he)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast length_averagedPathWord_le l i) hθ)

lemma averagedPathFineScore_difference {n : ℕ} (U W A : Link 4 (doubleIndex n)→SU2)
    (l : Link 4 n) (i : PathIndex) :
    ‖averagedPathFineScore U A l i-averagedPathFineScore W A l i‖≤pathBudget (fieldChord U W) l i := by
  simpa only [averagedPathFineScore,averagedPathPairs,path_wordMovement] using
    wordScore_difference (averagedPathWord l i) (signedValue U) (signedValue W) (signedValue A)

private lemma wordScore_self {ι : Type*} (xs : List ι) (A : ι→SU2) :
    wordRelativeScore (xs.map (fun i=>(A i,A i)))=0 := by
  induction xs with
  | nil=>rfl
  | cons e xs ih=>
    simp only [List.map_cons,wordRelativeScore,ih,mul_zero,zero_mul,add_zero,relativeScore,
      mul_inv_cancel,quaternion_one,Quaternion.im_one]

lemma norm_averagedPathFineScore_le {n : ℕ} (U A : Link 4 (doubleIndex n)→SU2)
    (l : Link 4 n) (i : PathIndex) :
    ‖averagedPathFineScore U A l i‖≤pathBudget (fieldChord U A) l i := by
  simpa only [show averagedPathFineScore A A l i=0 from wordScore_self _ _,sub_zero] using
    averagedPathFineScore_difference U A A l i

/-- Two path evaluations share a fixed background word, retaining the order
and cost of each signed occurrence, including repeated fine links. -/
theorem averagedPathError_difference {n : ℕ} (U W A : Link 4 (doubleIndex n)→SU2)
    (l : Link 4 n) (i : PathIndex) {θ : ℝ} (hθ : 0≤θ)
    (hU : ∀e∈averagedPathWord l i,fieldChord U A e.1≤θ)
    (hW : ∀e∈averagedPathWord l i,fieldChord W A e.1≤θ) :
    ‖(relativeScore (path U l i) (path A l i)-averagedPathFineScore U A l i)-
      (relativeScore (path W l i) (path A l i)-averagedPathFineScore W A l i)‖≤
      10*θ*pathBudget (fieldChord U W) l i := by
  let xs:=averagedPathWord l i
  have h:=wordImaginaryRemainder_difference xs (signedValue U) (signedValue W) (signedValue A) hθ
    (fun e he=>by rw [signedValue_chord];exact hU e he)
    (fun e he=>by rw [signedValue_chord];exact hW e he)
  dsimp only [xs] at h
  simp only [averagedPathWord_value,path_wordMovement] at h
  have hlen : ((averagedPathWord l i).length : ℝ)≤10 := by exact_mod_cast length_averagedPathWord_le l i
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlen hθ)
    (by rw [←path_wordMovement];exact wordMovement_nonneg _ _ _))


private lemma norm_score_le (u b : SU2) : ‖relativeScore u b‖≤‖quaternion u-quaternion b‖ := by
  simpa only [relativeScore,mul_inv_cancel,quaternion_one,Quaternion.im_one,sub_zero] using
    relativeScore_difference u b b

private lemma average_im (P : PathIndex→ℍ) : (average P).im=average (fun i=>(P i).im) := by
  classical
  have h (t : Finset PathIndex) : (∑i∈t,P i).im=∑i∈t,(P i).im := by
    induction t using Finset.induction_on with
    | empty=>simp only [sum_empty,Quaternion.im_zero]
    | insert i t hi ih=>simp only [sum_insert hi,Quaternion.im_add,ih]
  simp only [average,Quaternion.im_smul,h]

private lemma norm_average_le_const (P : PathIndex→ℍ) {a : ℝ} (hP : ∀i,‖P i‖≤a) :
    ‖average P‖≤a := by
  calc
    _≤(1/16:ℝ)*∑i,‖P i‖ := average_norm_le P
    _≤(1/16:ℝ)*∑_i : PathIndex,a := by gcongr with i;exact hP i
    _=_ := by norm_num [PathIndex,MaxwellAveragedBlock.Cell];ring

/-- The ordered occurrence budget for the sixteen fine paths at a coarse link. -/
def pathMovement {n : ℕ} (U W : Link 4 (doubleIndex n)→SU2) (l : Link 4 n) : ℝ :=
  (1/16:ℝ)*∑i : PathIndex,pathBudget (fieldChord U W) l i

lemma pathMovement_nonneg {n : ℕ} (U W : Link 4 (doubleIndex n)→SU2) (l : Link 4 n) :
    0≤pathMovement U W l := by
  simp only [pathMovement,←path_wordMovement]
  exact mul_nonneg (by norm_num) (sum_nonneg (fun i _=>wordMovement_nonneg _ _ _))

lemma sum_pathMovement_le {n : ℕ} (U W : Link 4 (doubleIndex n)→SU2) :
    (∑l : Link 4 n,pathMovement U W l)≤(65/8:ℝ)*fieldChordDistance U W := by
  rw [show (∑l : Link 4 n,pathMovement U W l)=(1/16:ℝ)*∑l : Link 4 n,
      ∑i : PathIndex,pathBudget (fieldChord U W) l i by simp only [pathMovement,mul_sum]]
  exact (mul_le_mul_of_nonneg_left (sum_pathBudget_le (fieldChord U W) (fieldChord_nonneg U W))
    (by norm_num : (0:ℝ)≤1/16)).trans_eq (by unfold fieldChordDistance;ring)

/-- The actual imaginary path mismatch in the common coarse reference frame. -/
def actualMismatch {n : ℕ} (b v : SU2) (U : Link 4 (doubleIndex n)→SU2) (l : Link 4 n) : ℍ :=
  relativeScore v b-average (fun i=>relativeScore (path U l i) b)

/-- The retained link score minus the average of the true ordered fine-link
responses, with each inverse occurrence differentiated at its reference. -/
def linearMismatch {n : ℕ} (A U : Link 4 (doubleIndex n)→SU2)
    (b v : SU2) (l : Link 4 n) : ℍ :=
  relativeScore v b-average (averagedPathFineScore U A l)

lemma actualMismatch_eq {n : ℕ} (b v : SU2) (U : Link 4 (doubleIndex n)→SU2) (l : Link 4 n) :
    actualMismatch b v U l=(quaternion (v*b⁻¹)).im-(Kernel.center (Kernel.align (path U l) b)).im := by
  simp only [actualMismatch,relativeScore,Kernel.center,Kernel.align,average_im]

lemma actualMismatch_difference {n : ℕ} (b v w : SU2) (U W : Link 4 (doubleIndex n)→SU2)
    (l : Link 4 n) :
    ‖actualMismatch b v U l-actualMismatch b w W l‖≤
      pathMovement U W l+‖quaternion v-quaternion w‖ := by
  have hh : ‖average (fun i=>relativeScore (path U l i) b)-
      average (fun i=>relativeScore (path W l i) b)‖≤pathMovement U W l := by
    rw [←average_sub]
    refine (average_norm_le _).trans ?_
    unfold pathMovement
    gcongr with i
    exact (relativeScore_difference _ _ b).trans (norm_path_difference_le U W l i)
  unfold actualMismatch
  have he : (relativeScore v b-average (fun i=>relativeScore (path U l i) b))-
      (relativeScore w b-average (fun i=>relativeScore (path W l i) b))=
      (relativeScore v b-relativeScore w b)-
        (average (fun i=>relativeScore (path U l i) b)-average (fun i=>relativeScore (path W l i) b)) := by abel
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add (relativeScore_difference v w b) hh).trans_eq (by ring))

lemma linearMismatch_difference {n : ℕ} (A U W : Link 4 (doubleIndex n)→SU2)
    (b v w : SU2) (l : Link 4 n) :
    ‖linearMismatch A U b v l-linearMismatch A W b w l‖≤
      pathMovement U W l+‖quaternion v-quaternion w‖ := by
  have hh : ‖average (averagedPathFineScore U A l)-average (averagedPathFineScore W A l)‖≤
      pathMovement U W l := by
    rw [←average_sub]
    refine (average_norm_le _).trans ?_
    unfold pathMovement
    gcongr with i
    exact averagedPathFineScore_difference U W A l i
  unfold linearMismatch
  have he : (relativeScore v b-average (averagedPathFineScore U A l))-
      (relativeScore w b-average (averagedPathFineScore W A l))=
      (relativeScore v b-relativeScore w b)-
        (average (averagedPathFineScore U A l)-average (averagedPathFineScore W A l)) := by abel
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add (relativeScore_difference v w b) hh).trans_eq (by ring))

lemma path_chord_le_of_small {n : ℕ} (A U : Link 4 (doubleIndex n)→SU2) (l : Link 4 n)
    (i : PathIndex) {θ : ℝ} (hθ : 0≤θ)
    (hU : ∀e∈averagedPathWord l i,fieldChord U A e.1≤θ) :
    ‖quaternion (path U l i)-quaternion (path A l i)‖≤10*θ :=
  (norm_path_difference_le U A l i).trans (pathBudget_le_of_small U A l i hθ hU)

private lemma mismatch_bounds {n : ℕ} (A U : Link 4 (doubleIndex n)→SU2) (b v : SU2)
    (l : Link 4 n) {θ : ℝ} (hθ : 0≤θ) (hA : ∀i,path A l i=b)
    (hU : ∀i e,e∈averagedPathWord l i→fieldChord U A e.1≤θ)
    (hv : ‖quaternion v-quaternion b‖≤θ) :
    ‖actualMismatch b v U l‖≤11*θ ∧ ‖linearMismatch A U b v l‖≤11*θ ∧
      ‖actualMismatch b v U l-linearMismatch A U b v l‖≤50*θ^2 := by
  have hp (i : PathIndex) := pathBudget_le_of_small U A l i hθ (hU i)
  have hpa (i : PathIndex) : ‖relativeScore (path U l i) b‖≤10*θ := by
    rw [←hA i]
    exact (norm_score_le _ _).trans ((norm_path_difference_le U A l i).trans (hp i))
  have hpl (i : PathIndex) : ‖averagedPathFineScore U A l i‖≤10*θ :=
    (norm_averagedPathFineScore_le U A l i).trans (hp i)
  have he (i : PathIndex) : ‖relativeScore (path U l i) b-averagedPathFineScore U A l i‖≤50*θ^2 := by
    rw [←hA i]
    have hh := averagedPathFineScore_error U A l i
    change ‖relativeScore (path U l i) (path A l i)-averagedPathFineScore U A l i‖≤
      (pathBudget (fieldChord U A) l i)^2/2 at hh
    have h0 : 0≤pathBudget (fieldChord U A) l i := by rw [←path_wordMovement];exact wordMovement_nonneg _ _ _
    exact hh.trans (show _≤_ from calc
      _≤(10*θ)^2/2 := by gcongr;exact hp i
      _=_ := by ring)
  refine ⟨?_,?_,?_⟩
  · unfold actualMismatch
    exact (norm_sub_le _ _).trans ((add_le_add ((norm_score_le v b).trans hv)
      (norm_average_le_const _ hpa)).trans_eq (by ring))
  · unfold linearMismatch
    exact (norm_sub_le _ _).trans ((add_le_add ((norm_score_le v b).trans hv)
      (norm_average_le_const _ hpl)).trans_eq (by ring))
  · have h : actualMismatch b v U l-linearMismatch A U b v l=
        -average (fun i=>relativeScore (path U l i) b-averagedPathFineScore U A l i) := by
      rw [average_sub,actualMismatch,linearMismatch]
      abel
    rw [h,norm_neg]
    exact norm_average_le_const _ he

private lemma mismatch_error_difference {n : ℕ} (A U W : Link 4 (doubleIndex n)→SU2)
    (b v w : SU2) (l : Link 4 n) {θ : ℝ} (hθ : 0≤θ) (hA : ∀i,path A l i=b)
    (hU : ∀i e,e∈averagedPathWord l i→fieldChord U A e.1≤θ)
    (hW : ∀i e,e∈averagedPathWord l i→fieldChord W A e.1≤θ) :
    ‖(actualMismatch b v U l-linearMismatch A U b v l)-
      (actualMismatch b w W l-linearMismatch A W b w l)‖≤10*θ*pathMovement U W l := by
  have h : (actualMismatch b v U l-linearMismatch A U b v l)-
      (actualMismatch b w W l-linearMismatch A W b w l)=
      -average (fun i=>(relativeScore (path U l i) b-averagedPathFineScore U A l i)-
        (relativeScore (path W l i) b-averagedPathFineScore W A l i)) := by
    simp only [average_sub,actualMismatch,linearMismatch]
    abel
  rw [h,norm_neg]
  refine (average_norm_le _).trans ?_
  calc
    _≤(1/16:ℝ)*∑i : PathIndex,10*θ*pathBudget (fieldChord U W) l i := by
      gcongr with i
      rw [←hA i]
      exact averagedPathError_difference U W A l i hθ (hU i) (hW i)
    _=_ := by simp only [pathMovement,←mul_sum];ring

private lemma squared_error_as_inner (x y : ℍ) : ‖x‖^2-‖y‖^2=⟪x-y,x+y⟫_ℝ := by
  simp only [inner_sub_left,inner_add_right,real_inner_self_eq_norm_sq]
  rw [real_inner_comm y x]
  ring

/-- Comparing squared mismatches at two endpoints gains two powers of the
chart radius and charges only the moved ordered occurrences. -/
theorem squared_mismatch_error_difference {n : ℕ} (A U W : Link 4 (doubleIndex n)→SU2)
    (b v w : SU2) (l : Link 4 n) {θ : ℝ} (hθ : 0≤θ) (hA : ∀i,path A l i=b)
    (hU : ∀i e,e∈averagedPathWord l i→fieldChord U A e.1≤θ)
    (hW : ∀i e,e∈averagedPathWord l i→fieldChord W A e.1≤θ)
    (hv : ‖quaternion v-quaternion b‖≤θ) (hw : ‖quaternion w-quaternion b‖≤θ) :
    |(‖actualMismatch b v U l‖^2-‖linearMismatch A U b v l‖^2)-
      (‖actualMismatch b w W l‖^2-‖linearMismatch A W b w l‖^2)|≤
      320*θ^2*(pathMovement U W l+‖quaternion v-quaternion w‖) := by
  let x:=actualMismatch b v U l
  let y:=linearMismatch A U b v l
  let z:=actualMismatch b w W l
  let w':=linearMismatch A W b w l
  let D:=pathMovement U W l+‖quaternion v-quaternion w‖
  have hxs : ‖x+y‖≤22*θ := by
    have hh:=mismatch_bounds A U b v l hθ hA hU hv
    exact (norm_add_le _ _).trans ((add_le_add hh.1 hh.2.1).trans_eq (by ring))
  have hzw : ‖z-w'‖≤50*θ^2 := (mismatch_bounds A W b w l hθ hA hW hw).2.2
  have hd : ‖(x-y)-(z-w')‖≤10*θ*D := (mismatch_error_difference A U W b v w l hθ hA hU hW).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by positivity))
  have hs : ‖(x+y)-(z+w')‖≤2*D := by
    rw [show (x+y)-(z+w')=(x-z)+(y-w') by abel]
    exact (norm_add_le _ _).trans ((add_le_add (actualMismatch_difference b v w U W l)
      (linearMismatch_difference A U W b v w l)).trans_eq (by change D+D=2*D;ring))
  change |(‖x‖^2-‖y‖^2)-(‖z‖^2-‖w'‖^2)|≤320*θ^2*D
  rw [squared_error_as_inner,squared_error_as_inner]
  rw [show ⟪x-y,x+y⟫_ℝ-⟪z-w',z+w'⟫_ℝ=
      ⟪(x-y)-(z-w'),x+y⟫_ℝ+⟪z-w',(x+y)-(z+w')⟫_ℝ by
        simp only [inner_sub_left,inner_sub_right];ring]
  calc
    _≤‖(x-y)-(z-w')‖*‖x+y‖+‖z-w'‖*‖(x+y)-(z+w')‖ :=
      (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
    _≤(10*θ*D)*(22*θ)+(50*θ^2)*(2*D) :=
      add_le_add (mul_le_mul hd hxs (norm_nonneg _) (le_trans (norm_nonneg _) hd))
        (mul_le_mul hzw hs (norm_nonneg _) (by positivity))
    _=_ := by ring

open SU2WilsonAveragedClassical

/-- Coefficient for the normalized cell, with the quadratic written in
responses of the original fine links and the retained loop term exact. -/
def kernelErrorModulus (s θ : ℝ) : ℝ := 160*s*θ^2+(3*s+848)*(10*θ)^3

lemma kernelErrorModulus_nonneg {s θ : ℝ} (hs : 0≤s) (hθ : 0≤θ) :
    0≤kernelErrorModulus s θ := by unfold kernelErrorModulus;positivity

/-- The difference between the exact normalized cost and the extracted
quadratic and retained path loops, at a fixed common reference. -/
def kernelRemainder {n : ℕ} (s : ℝ) (A U : Link 4 (doubleIndex n)→SU2)
    (b v : SU2) (l : Link 4 n) : ℝ :=
  relativeKernelCost s (mean U l) v-(s/2)*‖linearMismatch A U b v l‖^2-
    WilsonFiniteKernelExtraction.retained s (mean U l)

lemma kernelRemainder_eq {n : ℕ} (s : ℝ) (A U : Link 4 (doubleIndex n)→SU2)
    (b v : SU2) (l : Link 4 n) :
    kernelRemainder s A U b v l=Kernel.residual s (Kernel.align (path U l) b) (v*b⁻¹)+
      (s/2)*(‖actualMismatch b v U l‖^2-‖linearMismatch A U b v l‖^2) := by
  rw [Kernel.aligned_residual_eq,actualMismatch_eq]
  change _=relativeKernelCost s (mean U l) v-_-
    WilsonFiniteKernelExtraction.retained s (mean U l)+_
  unfold kernelRemainder
  ring

/-- The local normalized cell estimate now subtracts the true fine-link
quadratic. All sixteen ordered paths and the exact normalizer are used. -/
theorem kernelRemainder_difference {n : ℕ} (A U W : Link 4 (doubleIndex n)→SU2)
    (b v w : SU2) (l : Link 4 n) {s θ : ℝ} (hs : 0≤s) (hθ : 0≤θ) (hθ1 : 10*θ≤1)
    (hA : ∀i,path A l i=b)
    (hU : ∀i e,e∈averagedPathWord l i→fieldChord U A e.1≤θ)
    (hW : ∀i e,e∈averagedPathWord l i→fieldChord W A e.1≤θ)
    (hv : ‖quaternion v-quaternion b‖≤θ) (hw : ‖quaternion w-quaternion b‖≤θ) :
    |kernelRemainder s A U b v l-kernelRemainder s A W b w l|≤
      kernelErrorModulus s θ*(pathMovement U W l+‖quaternion v-quaternion w‖) := by
  let D:=pathMovement U W l+‖quaternion v-quaternion w‖
  let R (X : Link 4 (doubleIndex n)→SU2) (q : SU2) := Kernel.residual s (Kernel.align (path X l) b) (q*b⁻¹)
  let E (X : Link 4 (doubleIndex n)→SU2) (q : SU2) :=
    ‖actualMismatch b q X l‖^2-‖linearMismatch A X b q l‖^2
  have hX {X : Link 4 (doubleIndex n)→SU2}
      (h : ∀i e,e∈averagedPathWord l i→fieldChord X A e.1≤θ) (i : PathIndex) :
      ‖quaternion (path X l i)-quaternion b‖≤10*θ := by
    rw [←hA i]
    exact path_chord_le_of_small A X l i hθ (h i)
  have hret : θ≤10*θ := by linarith only [hθ]
  have hpath : Kernel.movement (path U l) (path W l)≤pathMovement U W l := by
    unfold Kernel.movement pathMovement
    gcongr with i
    exact norm_path_difference_le U W l i
  have hr : |R U v-R W w|≤(3*s+848)*(10*θ)^3*D :=
    (Kernel.aligned_residual_difference (path U l) (path W l) v w b hs (by positivity) hθ1
      (hX hU) (hX hW) (hv.trans hret) (hw.trans hret)).trans
      (mul_le_mul_of_nonneg_left (add_le_add hpath le_rfl) (by positivity))
  have he : |(s/2)*(E U v-E W w)|≤160*s*θ^2*D := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hs (by norm_num))]
    exact (mul_le_mul_of_nonneg_left (squared_mismatch_error_difference A U W b v w l hθ hA hU hW hv hw)
      (div_nonneg hs (by norm_num))).trans_eq (by change (s/2)*(320*θ^2*D)=_;ring)
  rw [kernelRemainder_eq,kernelRemainder_eq]
  change |(R U v+(s/2)*E U v)-(R W w+(s/2)*E W w)|≤_
  rw [show (R U v+(s/2)*E U v)-(R W w+(s/2)*E W w)=(R U v-R W w)+(s/2)*(E U v-E W w) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hr he).trans_eq (by change _=kernelErrorModulus s θ*D;unfold kernelErrorModulus;ring))

private lemma kernelRemainder_eq_of_path_eq {n : ℕ} (s : ℝ) (A U W : Link 4 (doubleIndex n)→SU2)
    (b v : SU2) (l : Link 4 n) (h : ∀i e,e∈averagedPathWord l i→U e.1=W e.1) :
    kernelRemainder s A U b v l=kernelRemainder s A W b v l := by
  have hs (i : PathIndex) (e : Link 4 (doubleIndex n)×Bool) (he : e∈averagedPathWord l i) :
      signedValue U e=signedValue W e := by
    unfold signedValue
    rw [h i e he]
  have hp (i : PathIndex) : path U l i=path W l i := by
    rw [←averagedPathWord_value,←averagedPathWord_value]
    exact congrArg List.prod (List.map_congr_left (hs i))
  have hf (i : PathIndex) : averagedPathFineScore U A l i=averagedPathFineScore W A l i := by
    unfold averagedPathFineScore averagedPathPairs
    exact congrArg wordRelativeScore (List.map_congr_left (fun e he=>by rw [hs i e he]))
  have hm : mean U l=mean W l := by simp only [mean,hp]
  simp only [kernelRemainder,linearMismatch,hm,funext hf]

/-- The changed kernels may be any finite set. On its complement only
agreement on the ordered occurrences is required. -/
theorem local_kernelRemainder_difference {n : ℕ} (A U W : Link 4 (doubleIndex n)→SU2)
    (B V Z : Link 4 n→SU2) (K : Finset (Link 4 n)) {s θ : ℝ} (hs : 0≤s) (hθ : 0≤θ) (hθ1 : 10*θ≤1)
    (hA : ∀l∈K,∀i,path A l i=B l)
    (hU : ∀l∈K,∀i e,e∈averagedPathWord l i→fieldChord U A e.1≤θ)
    (hW : ∀l∈K,∀i e,e∈averagedPathWord l i→fieldChord W A e.1≤θ)
    (hV : ∀l∈K,fieldChord V B l≤θ) (hZ : ∀l∈K,fieldChord Z B l≤θ)
    (hfix : ∀l∉K,∀i e,e∈averagedPathWord l i→U e.1=W e.1)
    (hfixV : ∀l∉K,V l=Z l) :
    (∑l : Link 4 n,|kernelRemainder s A U (B l) (V l) l-kernelRemainder s A W (B l) (Z l) l|)≤
      kernelErrorModulus s θ*((65/8:ℝ)*fieldChordDistance U W+fieldChordDistance V Z) := by
  have hc:=kernelErrorModulus_nonneg hs hθ
  have hk (l : Link 4 n) :
      |kernelRemainder s A U (B l) (V l) l-kernelRemainder s A W (B l) (Z l) l|≤
        kernelErrorModulus s θ*(pathMovement U W l+fieldChord V Z l) := by
    by_cases hl : l∈K
    · exact kernelRemainder_difference A U W (B l) (V l) (Z l) l hs hθ hθ1
        (hA l hl) (hU l hl) (hW l hl) (hV l hl) (hZ l hl)
    · rw [hfixV l hl,kernelRemainder_eq_of_path_eq s A U W (B l) (Z l) l (hfix l hl),sub_self,abs_zero]
      exact mul_nonneg hc (add_nonneg (pathMovement_nonneg U W l) (fieldChord_nonneg V Z l))
  have hh:=sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>hk l)
  simp only [←mul_sum,sum_add_distrib] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add (sum_pathMovement_le U W) le_rfl) hc)

open WilsonFlatKineticComparison

/-- At a flat reference the exact left derivative of the implementing
averaged block is the ordered fine-link mean used in the comparison. -/
lemma blockDerivative_eq_pathScore {n : ℕ} (A U : Link 4 (doubleIndex n)→SU2)
    (hA : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) A=0) (l : Link 4 n) :
    blockDerivative A (fun e=>relativeScore (U e) (A e)) l=average (averagedPathFineScore U A l) := by
  let D:=fun e=>relativeScore (U e) (A e)
  have ha : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (leftVariation A D 0)=0 := by
    simpa only [leftVariation_zero] using hA
  unfold blockDerivative
  rw [leftJet_block_eq_average (leftVariation A D) (contDiffAt_leftVariation A D) ha]
  unfold average
  refine congrArg (fun q : ℍ => (1/16 : ℝ) • q) ?_
  apply sum_congr rfl
  intro i _
  unfold leftJet
  have h:= (hasDerivAt_averagedPathFineScore U A l i).deriv
  change deriv (fun t=>quaternion (path (leftVariation A D t) l i)) 0=_ at h
  dsimp only
  rw [h,leftVariation_zero,mul_assoc,quaternion_mul_star_unit,mul_one]


/-- At a flat plaquette, the relative-score expansion uses the same
covariant curl as the native quadratic model, with the two inverse
orientations in their actual reference frames. -/
lemma plaquetteLinear_eq_flatCurl (v w : Fin 4→SU2) (hw : holonomy w=1) :
    plaquetteLinear v w=relativeScore (v 0) (w 0)+adjointAction (w 0) (relativeScore (v 1) (w 1))-
      adjointAction (w 3) (relativeScore (v 2) (w 2))-relativeScore (v 3) (w 3) := by
  have hinv (i : Fin 4) : relativeScore (v i)⁻¹ (w i)⁻¹= -(adjointAction (w i)⁻¹ (relativeScore (v i) (w i))) := by
    rw [relativeScore_inv,adjointAction,←SU2WilsonAveragedLinearization.quaternion_inv_star,inv_inv]
  have hneg (g : SU2) (a : ℍ) : adjointAction g (-a)= -(adjointAction g a) := by
    simp only [adjointAction,mul_neg,neg_mul]
  have hh : ∀i, (quaternion (alignedFactors (orientedLinks v) (orientedLinks w) i)).im=
      adjointAction (loopPrefix (orientedLinks w) i)
        (relativeScore (orientedLinks v i) (orientedLinks w i)) := by
    intro i
    rw [alignedFactors,WilsonCovariantEnergy.quaternion_conjugate_im]
    rfl
  have hw3 : w 0*w 1*(w 2)⁻¹=w 3 := by
    have he : w 0*w 1*(w 2)⁻¹=holonomy w*w 3 := by unfold holonomy;group
    rw [he,hw,one_mul]
  simp only [plaquetteLinear,Fin.sum_univ_four,hh]
  change adjointAction 1 (relativeScore (v 0) (w 0)) + adjointAction (w 0) (relativeScore (v 1) (w 1))+
    adjointAction (w 0*w 1) (relativeScore (v 2)⁻¹ (w 2)⁻¹)+
    adjointAction (w 0*w 1*(w 2)⁻¹) (relativeScore (v 3)⁻¹ (w 3)⁻¹)=_
  rw [hinv 2,hinv 3,hneg,hneg,←adjointAction_mul,←adjointAction_mul,hw3,
    mul_inv_cancel,adjointAction_one,adjointAction_one]
  abel

/-- This is a score in the linear tangent space. The group-valued field is
represented there by the imaginary part of its relative quaternion. -/
def linkScore {n : ℕ} (U A : Link 4 n→SU2) : Link 4 n→ℍ := fun e=>relativeScore (U e) (A e)

lemma actionQuadratic_eq_fieldEnergy {n : ℕ} (A U : Link 4 n→SU2)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction n A=0) :
    actionQuadratic A U=(1/2:ℝ)*fieldEnergy A (linkScore U A) := by
  unfold actionQuadratic fieldEnergy
  refine congrArg (fun x : ℝ => (1/2 : ℝ) * x) ?_
  apply sum_congr rfl
  intro p _
  rw [plaquetteLinear_eq_flatCurl _ _ (flat_holonomy A hflat p)]
  rfl

/-- The kernel comparison at compatible flat references uses exactly the
covariant averaged block derivative. -/
lemma linearMismatch_eq_blockDerivative {n : ℕ} (A U : Link 4 (doubleIndex n)→SU2)
    (V : Link 4 n→SU2) (hflat : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) A=0)
    (l : Link 4 n) : linearMismatch A U (blockField A l) (V l) l=
      (linkScore V (blockField A)-blockDerivative A (linkScore U A)) l := by
  change linearMismatch A U (blockField A l) (V l) l=
    relativeScore (V l) (blockField A l)-blockDerivative A (fun e=>relativeScore (U e) (A e)) l
  rw [blockDerivative_eq_pathScore A U hflat l]
  rfl


open SU2WilsonAveragedLaplace
open SU2WilsonAveragedBlock (Field)

/-- The original relative link scores at all scales, including the fixed
retained field at level zero. -/
def historyScores (n : ℕ) (B : ∀k,Field (scaleIndex n k)) :
    (j : ℕ) → Field n → History n j → JetHistory n (j+1)
  | 0,V,h => (linkScore h (B 1),linkScore V (B 0))
  | j+1,V,h => (linkScore h.1 (B (j+2)),historyScores n B j V h.2)

lemma jetFinest_historyScores (n j : ℕ) (B : ∀k,Field (scaleIndex n k))
    (V : Field n) (h : History n j) :
    jetFinest n (j+1) (historyScores n B j V h)=linkScore (finestField n j h) (B (j+1)) := by
  cases j <;> rfl

/-- Every finite-width interaction from the exact normalized kernels. -/
def historyRetainedLoops (n : ℕ) (s : ℝ) : (j : ℕ) → History n j → ℝ
  | 0,h => ∑l : Link 4 n,WilsonFiniteKernelExtraction.retained s (mean h l)
  | j+1,h => historyRetainedLoops n s j h.2+
      ∑l : Link 4 (scaleIndex n (j+1)),WilsonFiniteKernelExtraction.retained s (mean h.1 l)

/-- Sum of the normalized kernel remainders, with the kinetic part and
retained finite-width loops already extracted. -/
def historyKernelRemainder (n : ℕ) (s : ℝ) (B : ∀k,Field (scaleIndex n k)) :
    (j : ℕ) → Field n → History n j → ℝ
  | 0,V,h => ∑l : Link 4 n,kernelRemainder s (B 1) h (B 0 l) (V l) l
  | j+1,V,h => historyKernelRemainder n s B j V h.2+
      ∑l : Link 4 (scaleIndex n (j+1)),kernelRemainder s (B (j+2)) h.1
        (B (j+1) l) (finestField n j h.2 l) l

/-- The matched covariant tangent terms and the exact retained path loops. -/
def historyPrincipal (n j : ℕ) (β α : ℝ) (B : ∀k,Field (scaleIndex n k))
    (V : Field n) (h : History n j) : ℝ :=
  (β/2)*fieldEnergy (B (j+1)) (linkScore (finestField n j h) (B (j+1)))+
  (α*β/2)*jetPenalty n B (j+1) (historyScores n B j V h)+historyRetainedLoops n (α*β) j h

private lemma kernel_sum_split {n : ℕ} (s : ℝ) (A U : Field (doubleIndex n))
    (B V : Field n) (hA : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) A=0)
    (hB : blockField A=B) :
    (∑l : Link 4 n,relativeKernelCost s (mean U l) (V l))=
      (s/2)*countingMass (linkScore V B-blockDerivative A (linkScore U A))+
      (∑l : Link 4 n,WilsonFiniteKernelExtraction.retained s (mean U l))+
      ∑l : Link 4 n,kernelRemainder s A U (B l) (V l) l := by
  have hm (l : Link 4 n) : linearMismatch A U (B l) (V l) l=
      (linkScore V B-blockDerivative A (linkScore U A)) l := by
    rw [←hB]
    exact linearMismatch_eq_blockDerivative A U V hA l
  simp only [kernelRemainder,hm,countingMass,sum_sub_distrib,←mul_sum]
  ring

/-- Exact pairing of the complete actual history cost with the existing
covariant tangent form. There is one original Wilson action, and every
finite-width interaction is retained. -/
theorem historyCost_sub_principal (n : ℕ) (β α : ℝ) (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) :
    ∀j (V : Field n) (h : History n j),
    historyCost n j β α (V,h)-historyPrincipal n j β α B V h=
      β*(SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j h)-
        actionQuadratic (B (j+1)) (finestField n j h))+
      historyKernelRemainder n (α*β) B j V h := by
  intro j
  induction j with
  | zero =>
    intro V h
    change Field (doubleIndex n) at h
    let A : Field (doubleIndex n):=B 1
    let S:=SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)
    have hk:=kernel_sum_split (α*β) A h (B 0) V (hflat 1) (hblock 0)
    rw [historyCost_zero]
    change β*S h+(∑l : Link 4 n,relativeKernelCost (α*β) (mean h l) (V l))-
      ((β/2)*fieldEnergy A (linkScore h A)+
        (α*β/2)*(0+countingMass (linkScore V (B 0)-blockDerivative A (linkScore h A)))+
        ∑l : Link 4 n,WilsonFiniteKernelExtraction.retained (α*β) (mean h l))=
      β*(S h-actionQuadratic A h)+(∑l : Link 4 n,kernelRemainder (α*β) A h (B 0 l) (V l) l)
    rw [hk,actionQuadratic_eq_fieldEnergy A h (hflat 1)]
    ring
  | succ j ih =>
    intro V h
    change Field (doubleIndex (scaleIndex n (j+1))) × History n j at h
    let U:=h.1
    let W:=finestField n j h.2
    let A : Field (doubleIndex (scaleIndex n (j+1))):=B (j+2)
    let C:=B (j+1)
    let S:=SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex (scaleIndex n (j+1)))
    let Sprev:=SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1))
    let P:=jetPenalty n B (j+1) (historyScores n B j V h.2)
    let Q:=countingMass (linkScore W C-blockDerivative A (linkScore U A))
    let R:=historyRetainedLoops n (α*β) j h.2
    let E:=historyKernelRemainder n (α*β) B j V h.2
    have hj:=kernel_sum_split (α*β) A U C W (hflat (j+2)) (hblock (j+1))
    have hj' : jointCost β α W U=β*S U+((α*β/2)*Q+
        (∑l : Link 4 (scaleIndex n (j+1)),WilsonFiniteKernelExtraction.retained (α*β) (mean U l))+
        ∑l : Link 4 (scaleIndex n (j+1)),kernelRemainder (α*β) A U (C l) (W l) l) := by
      exact congrArg (fun c=>β*S U+c) hj
    have prev := ih V h.2
    change historyCost n j β α (V,h.2)-((β/2)*fieldEnergy C (linkScore W C)+(α*β/2)*P+R)=
      β*(Sprev W-actionQuadratic C W)+E at prev
    rw [actionQuadratic_eq_fieldEnergy C W (hflat (j+1))] at prev
    have hP : jetPenalty n B (j+1+1) (historyScores n B (j+1) V h)=P+Q := by
      change P+countingMass (jetFinest n (j+1) (historyScores n B j V h.2)-
        blockDerivative A (linkScore U A))=P+Q
      rw [jetFinest_historyScores]
    rw [historyCost_succ]
    change jointCost β α W U+historyCost n j β α (V,h.2)-β*Sprev W-
      ((β/2)*fieldEnergy A (linkScore U A)+(α*β/2)*jetPenalty n B (j+1+1) (historyScores n B (j+1) V h)+
        (R+∑l : Link 4 (scaleIndex n (j+1)),WilsonFiniteKernelExtraction.retained (α*β) (mean U l)))=
      β*(S U-actionQuadratic A U)+(E+∑l : Link 4 (scaleIndex n (j+1)),kernelRemainder (α*β) A U (C l) (W l) l)
    rw [hj',hP,actionQuadratic_eq_fieldEnergy A U (hflat (j+2))]
    linear_combination prev

/-- Chart premises for exactly the changed kernels of one lattice step. -/
def LocalKernelCharts {n : ℕ} (θ : ℝ) (A U W : Field (doubleIndex n)) (B V Z : Field n) : Prop :=
  ∃ K : Finset (Link 4 n),
    (∀l∈K,∀i e,e∈averagedPathWord l i→fieldChord U A e.1≤θ) ∧
    (∀l∈K,∀i e,e∈averagedPathWord l i→fieldChord W A e.1≤θ) ∧
    (∀l∈K,fieldChord V B l≤θ) ∧ (∀l∈K,fieldChord Z B l≤θ) ∧
    (∀l∉K,∀i e,e∈averagedPathWord l i→U e.1=W e.1) ∧ (∀l∉K,V l=Z l)

/-- The same small radius is used for all changed kernel rows. No chart
condition is imposed at unchanged rows. -/
def LocalHistoryCharts (n : ℕ) (θ : ℝ) (B : ∀k,Field (scaleIndex n k)) :
    (j : ℕ) → Field n → Field n → History n j → History n j → Prop
  | 0,V,Z,h,k => LocalKernelCharts θ (B 1) h k (B 0) V Z
  | j+1,V,Z,h,k =>
      LocalKernelCharts θ (B (j+2)) h.1 k.1 (B (j+1)) (finestField n j h.2) (finestField n j k.2) ∧
      LocalHistoryCharts n θ B j V Z h.2 k.2

private lemma singleKernelSum_difference {n : ℕ} {s θ : ℝ} (hs : 0≤s) (hθ : 0≤θ) (hθ1 : 10*θ≤1)
    (A U W : Field (doubleIndex n)) (B V Z : Field n)
    (hA : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) A=0) (hB : blockField A=B)
    (hcharts : LocalKernelCharts θ A U W B V Z) :
    |(∑l : Link 4 n,kernelRemainder s A U (B l) (V l) l)-
      (∑l : Link 4 n,kernelRemainder s A W (B l) (Z l) l)|≤
      kernelErrorModulus s θ*((65/8:ℝ)*fieldChordDistance U W+fieldChordDistance V Z) := by
  obtain ⟨K,hU,hW,hV,hZ,hfix,hfixV⟩ := hcharts
  rw [←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (local_kernelRemainder_difference A U W B V Z K hs hθ hθ1
    (fun l _ i=>by rw [←hB];exact path_flat A hA l i) hU hW hV hZ hfix hfixV)

/-- Each intermediate field's movement is counted once as a fine field
and once as a retained field. There is no iterated numerical loss. -/
theorem historyKernelRemainder_difference (n : ℕ) {s θ : ℝ} (hs : 0≤s) (hθ : 0≤θ) (hθ1 : 10*θ≤1)
    (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) :
    ∀j (V Z : Field n) (h k : History n j), LocalHistoryCharts n θ B j V Z h k →
    |historyKernelRemainder n s B j V h-historyKernelRemainder n s B j Z k|≤
      kernelErrorModulus s θ*((73/8:ℝ)*historyChordDistance n j h k-
        fieldChordDistance (finestField n j h) (finestField n j k)+fieldChordDistance V Z) := by
  intro j
  induction j with
  | zero =>
    intro V Z h k hcharts
    have hstep:=singleKernelSum_difference hs hθ hθ1 (B 1) h k (B 0) V Z (hflat 1) (hblock 0) hcharts
    exact hstep.trans_eq (by simp only [historyChordDistance,finestField];ring)
  | succ j ih =>
    intro V Z h k hcharts
    have hprev := ih V Z h.2 k.2 hcharts.2
    have hstep := singleKernelSum_difference hs hθ hθ1 (B (j+2)) h.1 k.1 (B (j+1))
      (finestField n j h.2) (finestField n j k.2) (hflat (j+2)) (hblock (j+1)) hcharts.1
    unfold historyKernelRemainder
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add hprev hstep).trans_eq (by
      simp only [historyChordDistance,finestField];ring))

/-- Movement comparison for the actual normalized history relative to its
matched covariant kinetic part and retained path loops. Constants are
independent of volume and depth; the total history movement stays explicit. -/
theorem historyCost_defect_difference (n j : ℕ) {β α θ : ℝ} (hβ : 0≤β) (hs : 0≤α*β)
    (hθ : 0≤θ) (hθ1 : 10*θ≤1) (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k)
    (V Z : Field n) (h k : History n j)
    (hcharts : LocalHistoryCharts n θ B j V Z h k)
    (P : Finset (Plaquette 4 (scaleIndex n (j+1))))
    (hfix : ∀p∉P,∀i,finestField n j h (linkAt p i)=finestField n j k (linkAt p i))
    (hh : ∀p∈P,∀i,fieldChord (finestField n j h) (B (j+1)) (linkAt p i)≤θ)
    (hk : ∀p∈P,∀i,fieldChord (finestField n j k) (B (j+1)) (linkAt p i)≤θ) :
    |(historyCost n j β α (V,h)-historyPrincipal n j β α B V h)-
      (historyCost n j β α (Z,k)-historyPrincipal n j β α B Z k)|≤
      36*β*θ^2*fieldChordDistance (finestField n j h) (finestField n j k)+
      kernelErrorModulus (α*β) θ*((73/8:ℝ)*historyChordDistance n j h k-
        fieldChordDistance (finestField n j h) (finestField n j k)+fieldChordDistance V Z) := by
  let X:=finestField n j h
  let Y:=finestField n j k
  let S:=SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1))
  let Q:=actionQuadratic (B (j+1))
  let R:=historyKernelRemainder n (α*β) B j
  have hθ' : θ≤1 := by linarith only [hθ1,hθ]
  have ha := local_action_defect_difference (B (j+1)) X Y P hθ hθ' hfix
    (fun p _=>flat_holonomy _ (hflat _) p) hh hk
  have hA : |β*(S X-S Y-(Q X-Q Y))|≤36*β*θ^2*fieldChordDistance X Y := by
    rw [abs_mul,abs_of_nonneg hβ]
    exact (mul_le_mul_of_nonneg_left ha hβ).trans_eq (by unfold fieldChordDistance fieldChord;ring)
  have hR:=historyKernelRemainder_difference n hs hθ hθ1 B hflat hblock j V Z h k hcharts
  rw [historyCost_sub_principal n β α B hflat hblock,historyCost_sub_principal n β α B hflat hblock]
  change |β*(S X-Q X)+R V h-(β*(S Y-Q Y)+R Z k)|≤_
  rw [show β*(S X-Q X)+R V h-(β*(S Y-Q Y)+R Z k)=
    β*(S X-S Y-(Q X-Q Y))+(R V h-R Z k) by ring]
  exact (abs_add_le _ _).trans (add_le_add hA hR)


open SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory SU2WilsonAveragedHaarFrames
open SU2WilsonAveragedFixedRoot WilsonFlatKineticElimination WilsonConditionalCoercivity
open SU2WilsonAveragedHaarHistory (HistoryTangent)

private lemma relativeScore_mul_base (u b : SU2) : relativeScore (u*b) b=imaginary (vector u) := by
  rw [relativeScore,mul_assoc,mul_inv_cancel,mul_one,vector,imaginary_vectorL]

/-- Independent group variables enter the physical score as their three
imaginary coordinates. This is an exact value identity. -/
lemma linkScore_freeField (n : ℕ) (A : Field (doubleIndex n)) (u : RootConfig n) :
    linkScore (fun e=>extendNoise n u e*A e) A=rootJet n (fun i=>vector (u i)) := by
  funext e
  obtain ⟨c,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  simp only [linkScore,relativeScore_mul_base,rootJet,rootedExtension,extendNoise_index,Equiv.symm_apply_apply]
  have hzero : imaginary (vector (1:SU2))=0 := by
    apply Quaternion.ext <;> simp [vector,imaginary_vectorL,quaternion_one]
  rcases c with (l|l)|i
  · exact hzero
  · rfl
  · dsimp only
    split_ifs <;> simp only [hzero]

lemma historyScores_freeHistory (n : ℕ) (B : ∀k,Field (scaleIndex n k)) :
    ∀j (V : Field n) (u : NoiseConfig n j),
      historyScores n B j V (freeHistory n B j u)=
        historyJets n j (fun l=>vector (V l*(B 0 l)⁻¹),fun i=>vector (u i)) := by
  intro j
  induction j with
  | zero =>
    intro V u
    have hv : linkScore V (B 0)=(fun l=>imaginary (vector (V l*(B 0 l)⁻¹))) := by
      funext l
      unfold linkScore
      simpa only [inv_mul_cancel_right] using relativeScore_mul_base (V l*(B 0 l)⁻¹) (B 0 l)
    exact Prod.ext (linkScore_freeField n (B 1) u) hv
  | succ j ih =>
    intro V u
    exact Prod.ext (linkScore_freeField (scaleIndex n (j+1)) (B (j+2)) (fun i=>u (.inr i)))
      (ih V (fun i=>u (.inl i)))

/-- At the canonical compatible family of any flat coarse reference, the
extracted kinetic part is precisely the native real row energy evaluated
in relative imaginary coordinates, including a possibly nonflat retained V. -/
theorem historyPrincipal_referenceFamily (n j : ℕ) {β α : ℝ} (hα : 0≤α)
    (B V : Field n) (hB : SU2WilsonAssembly.ScaleTwo.totalAction n B=0) (u : NoiseConfig n j) :
    historyPrincipal n j β α (referenceFamily n B) V (freeHistory n (referenceFamily n B) j u)=
      (β/2)*‖rowL n j α B (fun l=>vector (V l*(B l)⁻¹),fun i=>vector (u i))‖^2+
      historyRetainedLoops n (α*β) j (freeHistory n (referenceFamily n B) j u) := by
  rw [rowL_norm_sq hα n j B hB]
  rw [historyPrincipal,←jetFinest_historyScores,historyScores_freeHistory]
  rw [show referenceFamily n B 0=B from rfl]
  ring

/-- This is the complete cost in the actual independent Haar variables. The
bound concerns the stated local charts and total free-link movement. -/
theorem historyGroupCost_defect_difference (n j : ℕ) {β α θ : ℝ} (hβ : 0≤β) (hs : 0≤α*β)
    (hθ : 0≤θ) (hθ1 : 10*θ≤1) (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) (V : Field n) (u v : NoiseConfig n j)
    (hcharts : LocalHistoryCharts n θ B j V V (freeHistory n B j u) (freeHistory n B j v))
    (P : Finset (Plaquette 4 (scaleIndex n (j+1))))
    (hfix : ∀p∉P,∀i,finestField n j (freeHistory n B j u) (linkAt p i)=
      finestField n j (freeHistory n B j v) (linkAt p i))
    (hu : ∀p∈P,∀i,fieldChord (finestField n j (freeHistory n B j u)) (B (j+1)) (linkAt p i)≤θ)
    (hv : ∀p∈P,∀i,fieldChord (finestField n j (freeHistory n B j v)) (B (j+1)) (linkAt p i)≤θ) :
    |(WilsonHaarSourceFlow.historyGroupCost n j β α V B u-
        historyPrincipal n j β α B V (freeHistory n B j u))-
      (WilsonHaarSourceFlow.historyGroupCost n j β α V B v-
        historyPrincipal n j β α B V (freeHistory n B j v))|≤
      (36*β*θ^2+(73/8:ℝ)*kernelErrorModulus (α*β) θ)*
        (∑i,WilsonRegionalMinimum.chordDistance (u i) (v i)) := by
  let h:=freeHistory n B j u
  let k:=freeHistory n B j v
  let D:=historyChordDistance n j h k
  let F:=fieldChordDistance (finestField n j h) (finestField n j k)
  have hh:=historyCost_defect_difference n j hβ hs hθ hθ1 B hflat hblock V V h k hcharts P hfix hu hv
  rw [fieldChordDistance_self,add_zero] at hh
  have hF : F≤D:=finestChordDistance_le n j h k
  have hF0 : 0≤F:=fieldChordDistance_nonneg _ _
  have hmul:=mul_le_mul_of_nonneg_left hF (by positivity : 0≤36*β*θ^2)
  have hsub:=mul_le_mul_of_nonneg_left (sub_le_self ((73/8:ℝ)*D) hF0) (kernelErrorModulus_nonneg hs hθ)
  change |(historyCost n j β α (V,h)-historyPrincipal n j β α B V h)-
    (historyCost n j β α (V,k)-historyPrincipal n j β α B V k)|≤_
  apply hh.trans
  calc
    _≤36*β*θ^2*D+kernelErrorModulus (α*β) θ*((73/8:ℝ)*D) := add_le_add hmul hsub
    _=(36*β*θ^2+(73/8:ℝ)*kernelErrorModulus (α*β) θ)*D := by ring
    _=_ := by dsimp only [D,h,k];rw [freeHistory_chord_sum]


/-- Thermal specialization of the complete-history error coefficient.
The parameter β is only the thermal normalization for the chart. The bare
Wilson parameter in the history cost is βStart, and the width is 4*βStart. -/
theorem history_modulus_thermal {βStart β p K D : ℝ} (hStart : 0≤βStart)
    (hβ : 1≤β) (hwindow : βStart≤2*β) (hp : 0≤p) (hK : 0≤K)
    (hmove : D≤K*(p/Real.sqrt β)) :
    let θ:=p/Real.sqrt β
    (36*βStart*θ^2+(73/8:ℝ)*kernelErrorModulus (4*βStart) θ)*D≤
      11752*K*p^3/Real.sqrt β+7957000*K*p^4/β := by
  intro θ
  have hβ0 : 0<β := by linarith only [hβ]
  have hs : 0<Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hs2 := Real.sq_sqrt hβ0.le
  have hθ : 0≤θ := div_nonneg hp hs.le
  have hc : 0≤36*βStart*θ^2+(73/8:ℝ)*kernelErrorModulus (4*βStart) θ := by
    unfold kernelErrorModulus
    positivity
  have hkernel : kernelErrorModulus (4*βStart) θ≤160*(8*β)*θ^2+(872*β)*(10*θ)^3 := by
    unfold kernelErrorModulus
    have hs8 : 4*βStart≤8*β := by linarith only [hwindow]
    have hs872 : 3*(4*βStart)+848≤872*β := by linarith only [hwindow,hβ]
    gcongr
  have hcoef : 36*βStart*θ^2+(73/8:ℝ)*kernelErrorModulus (4*βStart) θ≤
      11752*β*θ^2+7957000*β*θ^3 := by
    calc
      _≤36*(2*β)*θ^2+(73/8:ℝ)*(160*(8*β)*θ^2+(872*β)*(10*θ)^3) := by gcongr
      _=_ := by ring
  have hs3 : β*θ^3=p^3/Real.sqrt β := by
    dsimp only [θ]
    rw [div_pow,show (Real.sqrt β)^3=β*Real.sqrt β from calc
      _=(Real.sqrt β)^2*Real.sqrt β := by ring
      _=_ := by rw [hs2]]
    field_simp [hs.ne',hβ0.ne']
  have hs4 : β*θ^4=p^4/β := by
    dsimp only [θ]
    rw [div_pow,show (Real.sqrt β)^4=β^2 from calc
      _=((Real.sqrt β)^2)^2 := by ring
      _=_ := by rw [hs2]]
    field_simp [hβ0.ne']
  calc
    _≤(36*βStart*θ^2+(73/8:ℝ)*kernelErrorModulus (4*βStart) θ)*(K*θ) :=
      mul_le_mul_of_nonneg_left hmove hc
    _≤(11752*β*θ^2+7957000*β*θ^3)*(K*θ) := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hK hθ)
    _=11752*K*(β*θ^3)+7957000*K*(β*θ^4) := by ring
    _=_ := by rw [hs3,hs4];ring

end Mettapedia.QuantumTheory.YangMills.WilsonHaarSourceQuadratic
