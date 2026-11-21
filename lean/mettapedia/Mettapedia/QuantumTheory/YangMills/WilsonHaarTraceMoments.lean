/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonHaarCorrectionMoments

/-!
# Full-Haar correction moments with coefficient derivative contacts

The coefficient family need not annihilate inputs of the differentiated
colour. Write c_i(B)=(C_k B)_i, m_ij=partial_(j,k)c_i, a_i for the actual
normalized SU(2) Haar amplitude, and

`g_i=2*(partial_i a_i)^2-a_i*partial_i^2 a_i`.

For every smooth H and finite root set, under the unchanged normalized
Haar law tilted by exp(-H), two exact integrations by parts give

`E U_k^2 = E (D2H[a*c,a*c] + sum_i g_i*c_i^2
  + 2*sum_i a_i*(partial_i a_i)*c_i*m_ii
  + sum_i sum_j a_i*a_j*m_ij*m_ji)`.

There is no division by a_i, including at the logarithmic boundary.
Every term is integrable. The last sum is signed: it is not a sum of
squares. Its absolute value is at most sum_ij m_ij^2. On roots of radius
r, the diagonal contact has absolute value at most
`208*exp(4*r)*c_i^2+m_ii^2`. On the full principal domain this gives

`E U_k^2 <= E D2H[a*c,a*c]
  +208*exp(4*pi)*E sum_i c_i^2+2*sum_ij m_ij^2`.

The constants precede all finite index sets, H and coefficient families.
Also `U_k(0)=-sum_i m_ii`; a general coefficient need not preserve zero
value at the origin, although its actual Haar mean is still zero.
When the same-colour input block vanishes, both new contacts vanish and
the existing colour-independent formula is recovered exactly.

The identity is instantiated with the actual complete Wilson history
cost on arbitrary selected-coordinate fibres: every real beta,alpha,
every retained field, selected value, finite volume and depth. Every
finer history and field-dependent kernel normalizer remains in its law.
This does not construct a quantitative coefficient solve on curved or
winding backgrounds, bound its Hilbert--Schmidt norm, pay rare output
weights or current-law source ratios, or prove a positive signed reserve.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonHaarTraceMoments
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2HaarLaplace WilsonHaarCompensation
open WilsonHaarCorrectionMoments
open Mettapedia.ProbabilityTheory.LocalConvexity Mettapedia.ProbabilityTheory.LogConcave
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The full same-colour input block, with output index first. -/
def colourEntry (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) (i j : ι) : ℝ:=
  coefficient C k i (direction k j)

omit [Fintype ι] in
lemma coefficient_partial (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) (i j : ι) :
    coordDerivative (coefficient C k j) k i=fun _=>colourEntry C k j i :=by
  funext B
  exact congrArg (fun T=>T (direction k i)) (coefficient C k j).fderiv

omit [Fintype ι] in
lemma scoreCorrection_full (H : (ι→Vector)→ℝ)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) (j : ι) :
    scoreCorrection H (coefficient C k j) j (EuclideanSpace.basisFun (Fin 3) ℝ k)=
      fun B=>amplitude j B*coefficient C k j B*coordDerivative H k j B-
        2*coefficient C k j B*coordDerivative (amplitude j) k j B-
          amplitude j B*colourEntry C k j j :=by
  funext B
  change _-amplitude j B*coordDerivative (coefficient C k j) k j B=_
  rw [coefficient_partial]
  rfl

lemma scoreCorrection_derivative_full (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) (i j : ι) (B : ι→Vector) :
    coordDerivative (scoreCorrection H (coefficient C k j) j
      (EuclideanSpace.basisFun (Fin 3) ℝ k)) k i B=
      coordDerivative (amplitude j) k i B*coefficient C k j B*coordDerivative H k j B+
        amplitude j B*colourEntry C k j i*coordDerivative H k j B+
        amplitude j B*coefficient C k j B*coordDerivative (coordDerivative H k j) k i B-
        2*colourEntry C k j i*coordDerivative (amplitude j) k j B-
        2*coefficient C k j B*coordDerivative (coordDerivative (amplitude j) k j) k i B-
        coordDerivative (amplitude j) k i B*colourEntry C k j j :=by
  let a:=amplitude (ι:=ι) j
  let c:=(coefficient C k j : (ι→Vector)→ℝ)
  let h:=coordDerivative H k j
  let d:=coordDerivative a k j
  have ha : ContDiff ℝ 1 a:=(contDiff_amplitude j).of_le (by simp)
  have hc : ContDiff ℝ 1 c:=(coefficient C k j).contDiff
  have hh : ContDiff ℝ 1 h:=(smooth_partial H hH k j).of_le (by simp)
  have hd : ContDiff ℝ 1 d:=(smooth_partial a (contDiff_amplitude j) k j).of_le (by simp)
  rw [scoreCorrection_full]
  change fderiv ℝ (fun B=>a B*c B*h B-2*c B*d B-a B*colourEntry C k j j) B (direction k i)=_
  rw [fderiv_fun_sub (((ha.mul hc).mul hh).sub ((contDiff_const.mul hc).mul hd)
        |>.differentiable (by norm_num) B)
      ((ha.mul contDiff_const).differentiable (by norm_num) B),_root_.sub_apply,
    fderiv_fun_sub (((ha.mul hc).mul hh).differentiable (by norm_num) B)
      (((contDiff_const.mul hc).mul hd).differentiable (by norm_num) B),_root_.sub_apply,
    fderiv_mul_apply _ _ (ha.mul hc) hh,
    fderiv_mul_apply _ _ (contDiff_const.mul hc) hd,
    fderiv_mul_apply _ _ ha hc,
    fderiv_mul_apply _ _ contDiff_const hc,
    fderiv_mul_apply _ _ ha contDiff_const]
  have hz:=congrFun (coefficient_partial C k i j) B
  change fderiv ℝ c B (direction k i)=colourEntry C k j i at hz
  simp only [hz,fderiv_const_apply,_root_.zero_apply,mul_zero,zero_add,add_zero]
  change _=_
  dsimp only [coordDerivative,a,c,h,d]
  ring

/-- Signed product in the order m_ij times m_ji. -/
def traceContact (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) (i j : ι) (B : ι→Vector) : ℝ:=
  amplitude i B*amplitude j B*colourEntry C k i j*colourEntry C k j i

/-- Haar geometry and the additional diagonal coefficient contact. -/
def diagonalContact (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) (i : ι) (B : ι→Vector) : ℝ:=
  (coefficient C k i B)^2*haarGeometry k i B+
    2*amplitude i B*coordDerivative (amplitude i) k i B*coefficient C k i B*colourEntry C k i i

lemma smooth_traceContact (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) (i j : ι) :
    ContDiff ℝ ω (traceContact C k i j):=
  (((contDiff_amplitude i).mul (contDiff_amplitude j)).mul contDiff_const).mul contDiff_const

lemma smooth_diagonalContact (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) (i : ι) :
    ContDiff ℝ ω (diagonalContact C k i):=by
  have ha : ContDiff ℝ ω (amplitude (ι:=ι) i):=contDiff_amplitude i
  have hc : ContDiff ℝ ω (coefficient C k i):=(coefficient C k i).contDiff
  have hd:=smooth_partial _ ha k i
  exact ((hc.pow 2).mul ((contDiff_const.mul (hd.pow 2)).sub
    (ha.mul (smooth_partial _ hd k i)))).add
      (((((contDiff_const.mul ha).mul hd).mul hc).mul contDiff_const))

/-- The second integration-by-parts test retains its coefficient derivative. -/
lemma score_weighted_coefficient (H : (ι→Vector)→ℝ)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) (i j : ι) (B : ι→Vector) :
    scoreCorrection H (fun B=>amplitude i B*coefficient C k i B*colourEntry C k j i)
      j (EuclideanSpace.basisFun (Fin 3) ℝ k) B=
      amplitude i B*coefficient C k i B*amplitude j B*colourEntry C k j i*coordDerivative H k j B-
        2*amplitude i B*coefficient C k i B*colourEntry C k j i*coordDerivative (amplitude j) k j B-
        amplitude j B*colourEntry C k j i*(coordDerivative (amplitude i) k j B*coefficient C k i B+
          amplitude i B*colourEntry C k i j) :=by
  let a:=amplitude (ι:=ι) i
  let c:=(coefficient C k i : (ι→Vector)→ℝ)
  have ha : ContDiff ℝ 1 a:=(contDiff_amplitude i).of_le (by simp)
  have hc : ContDiff ℝ 1 c:=(coefficient C k i).contDiff
  have he:=congrFun (coefficient_partial C k j i) B
  change fderiv ℝ c B (direction k j)=colourEntry C k i j at he
  have hD : coordDerivative (fun B=>a B*c B*colourEntry C k j i) k j B=
      (coordDerivative a k j B*c B+a B*colourEntry C k i j)*colourEntry C k j i :=by
    unfold coordDerivative
    rw [fderiv_mul_apply _ _ (ha.mul hc) contDiff_const,
      fderiv_mul_apply _ _ ha hc]
    simp only [he,fderiv_const_apply,_root_.zero_apply,mul_zero]
    ring
  change amplitude j B*(a B*c B*colourEntry C k j i)*coordDerivative H k j B-
    2*(a B*c B*colourEntry C k j i)*coordDerivative (amplitude j) k j B-
      amplitude j B*coordDerivative (fun B=>a B*c B*colourEntry C k j i) k j B=_
  rw [hD]
  dsimp only [a,c]
  ring

/-- The diagonal test retains the derivative of the coefficient square. -/
lemma score_diagonal_square (H : (ι→Vector)→ℝ)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) (i : ι) (B : ι→Vector) :
    scoreCorrection H (fun B=>coordDerivative (amplitude i) k i B*(coefficient C k i B)^2)
      i (EuclideanSpace.basisFun (Fin 3) ℝ k) B=
      amplitude i B*(coefficient C k i B)^2*coordDerivative (amplitude i) k i B*coordDerivative H k i B-
        (coefficient C k i B)^2*(2*(coordDerivative (amplitude i) k i B)^2+
          amplitude i B*coordDerivative (coordDerivative (amplitude i) k i) k i B)-
            2*amplitude i B*coordDerivative (amplitude i) k i B*coefficient C k i B*colourEntry C k i i :=by
  let a:=amplitude (ι:=ι) i
  let c:=(coefficient C k i : (ι→Vector)→ℝ)
  let d:=coordDerivative a k i
  have ha : ContDiff ℝ ω a:=contDiff_amplitude i
  have hc : ContDiff ℝ ω c:=(coefficient C k i).contDiff
  have hd : ContDiff ℝ ω d:=smooth_partial a ha k i
  have he:=congrFun (coefficient_partial C k i i) B
  change fderiv ℝ c B (direction k i)=colourEntry C k i i at he
  have hD : coordDerivative (fun B=>d B*(c B)^2) k i B=
      coordDerivative d k i B*(c B)^2+2*d B*c B*colourEntry C k i i :=by
    unfold coordDerivative
    rw [fderiv_mul_apply _ _ (hd.of_le (by simp)) ((hc.pow 2).of_le (by simp)),
      fderiv_fun_pow 2 (hc.differentiable (by simp) B)]
    simp only [_root_.smul_apply,smul_eq_mul,he]
    ring
  change a B*(d B*(c B)^2)*coordDerivative H k i B-
    2*(d B*(c B)^2)*d B-a B*coordDerivative (fun B=>d B*(c B)^2) k i B=_
  rw [hD]
  dsimp only [a,c,d]
  ring

theorem pair_second_moment (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) (i j : ι) :
    (∫B,amplitude i B*coefficient C k i B*
      coordDerivative (scoreCorrection H (coefficient C k j) j
        (EuclideanSpace.basisFun (Fin 3) ℝ k)) k i B ∂law H)=
      ∫B,(amplitude i B*coefficient C k i B*amplitude j B*coefficient C k j B*
        coordDerivative (coordDerivative H k j) k i B+
          (if i=j then diagonalContact C k i B else 0)+traceContact C k i j B) ∂law H :=by
  let v : (ι→Vector)→ℝ:=fun B=>amplitude i B*coefficient C k i B*amplitude j B*coefficient C k j B*
    coordDerivative (coordDerivative H k j) k i B
  let w : (ι→Vector)→ℝ:=fun B=>amplitude i B*coefficient C k i B*colourEntry C k j i
  have hw : ContDiff ℝ ω w:=((contDiff_amplitude i).mul (coefficient C k i).contDiff).mul contDiff_const
  let W:=scoreCorrection H w j (EuclideanSpace.basisFun (Fin 3) ℝ k)
  have hW : ContDiff ℝ ω W:=contDiff_scoreCorrection_all H w hH hw j _
  have hW0 : (∫B,W B ∂law H)=0:=scoreCorrection_mean_zero H w (hH.of_le (by simp))
    (hw.of_le (by simp)) j _
  have hv : ContDiff ℝ ω v:=((((contDiff_amplitude i).mul (coefficient C k i).contDiff).mul
    (contDiff_amplitude j)).mul (coefficient C k j).contDiff).mul
      (smooth_partial _ (smooth_partial H hH k j) k i)
  by_cases hij : i=j
  · subst j
    let t : (ι→Vector)→ℝ:=fun B=>coordDerivative (amplitude i) k i B*(coefficient C k i B)^2
    have ht : ContDiff ℝ ω t:=(smooth_partial _ (contDiff_amplitude i) k i).mul ((coefficient C k i).contDiff.pow 2)
    let T:=scoreCorrection H t i (EuclideanSpace.basisFun (Fin 3) ℝ k)
    have hT : ContDiff ℝ ω T:=contDiff_scoreCorrection_all H t hH ht i _
    have hT0 : (∫B,T B ∂law H)=0:=scoreCorrection_mean_zero H t (hH.of_le (by simp))
      (ht.of_le (by simp)) i _
    have he : (fun B=>amplitude i B*coefficient C k i B*
        coordDerivative (scoreCorrection H (coefficient C k i) i
          (EuclideanSpace.basisFun (Fin 3) ℝ k)) k i B)=
        fun B=>(v B+diagonalContact C k i B+traceContact C k i i B)+W B+T B :=by
      funext B
      rw [scoreCorrection_derivative_full H hH]
      dsimp only [W,w,T,t]
      rw [score_weighted_coefficient,score_diagonal_square]
      dsimp only [v,diagonalContact,traceContact,haarGeometry]
      ring
    rw [he,integral_add,integral_add,hW0,hT0,add_zero,add_zero]
    · simp only [ite_true,v]
    · exact integrable_continuous H _ ((hv.add (smooth_diagonalContact C k i)).add (smooth_traceContact C k i i)).continuous
    · exact integrable_continuous H _ hW.continuous
    · exact (integrable_continuous H _ ((hv.add (smooth_diagonalContact C k i)).add (smooth_traceContact C k i i)).continuous).add
        (integrable_continuous H _ hW.continuous)
    · exact integrable_continuous H _ hT.continuous
  · have he : (fun B=>amplitude i B*coefficient C k i B*
        coordDerivative (scoreCorrection H (coefficient C k j) j
          (EuclideanSpace.basisFun (Fin 3) ℝ k)) k i B)=
        fun B=>(v B+traceContact C k i j B)+W B :=by
      funext B
      rw [scoreCorrection_derivative_full H hH,amplitude_partial_off k i j hij,
        amplitude_second_off k i j hij]
      dsimp only [W,w]
      rw [score_weighted_coefficient,amplitude_partial_off k j i (Ne.symm hij)]
      dsimp only [v,traceContact]
      simp only [Pi.zero_apply]
      ring
    rw [he,integral_add,hW0,add_zero]
    · simp only [ite_eq_right hij,add_zero,v]
    · exact integrable_continuous H _ (hv.add (smooth_traceContact C k i j)).continuous
    · exact integrable_continuous H _ hW.continuous

lemma colourCorrection_derivative_sum (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) (i : ι) (B : ι→Vector) :
    coordDerivative (colourCorrection H C k) k i B=
      ∑j : ι,coordDerivative (scoreCorrection H (coefficient C k j) j
        (EuclideanSpace.basisFun (Fin 3) ℝ k)) k i B :=by
  unfold coordDerivative colourCorrection
  rw [fderiv_fun_sum (fun j _=>
    ((contDiff_scoreCorrection_all H _ hH (coefficient C k j).contDiff _ _).differentiable (by simp) B))]
  exact _root_.sum_apply _ _ _

theorem colour_second_moment_full (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) :
    (∫B,(colourCorrection H C k B)^2 ∂law H)=
      ∫B,(fderiv ℝ (fderiv ℝ H) B (weightedAxis C k B) (weightedAxis C k B)+
        (∑i : ι,diagonalContact C k i B)+∑i : ι,∑j : ι,traceContact C k i j B) ∂law H :=by
  let q : ι→ι→(ι→Vector)→ℝ:=fun i j B=>amplitude i B*coefficient C k i B*
    coordDerivative (scoreCorrection H (coefficient C k j) j
      (EuclideanSpace.basisFun (Fin 3) ℝ k)) k i B
  let v : ι→ι→(ι→Vector)→ℝ:=fun i j B=>amplitude i B*coefficient C k i B*
    amplitude j B*coefficient C k j B*coordDerivative (coordDerivative H k j) k i B
  let z : ι→ι→(ι→Vector)→ℝ:=fun i j B=>
    v i j B+(if i=j then diagonalContact C k i B else 0)+traceContact C k i j B
  have hq (i j : ι) : ContDiff ℝ ω (q i j):=
    ((contDiff_amplitude i).mul (coefficient C k i).contDiff).mul
      (smooth_partial _ (contDiff_scoreCorrection_all H _ hH (coefficient C k j).contDiff _ _) k i)
  have hv (i j : ι) : ContDiff ℝ ω (v i j):=
    ((((contDiff_amplitude i).mul (coefficient C k i).contDiff).mul (contDiff_amplitude j)).mul
      (coefficient C k j).contDiff).mul (smooth_partial _ (smooth_partial H hH k j) k i)
  have hz (i j : ι) : ContDiff ℝ ω (z i j):=by
    dsimp only [z]
    by_cases hij : i=j
    · simp only [ite_eq_left hij]
      exact ((hv i j).add (smooth_diagonalContact C k i)).add (smooth_traceContact C k i j)
    · simp only [ite_eq_right hij,add_zero]
      exact (hv i j).add (smooth_traceContact C k i j)
  have hswap (f : ι→ι→(ι→Vector)→ℝ) (hf : ∀i j,Continuous (f i j)) :
      (∫B,(∑i : ι,∑j : ι,f i j B) ∂law H)=∑i : ι,∑j : ι,∫B,f i j B ∂law H :=by
    rw [integral_finsetSum univ (fun i _=>integrable_finsetSum univ (fun j _=>integrable_continuous H _ (hf i j)))]
    apply sum_congr rfl
    intro i _
    exact integral_finsetSum univ (fun j _=>integrable_continuous H _ (hf i j))
  calc
    _=∫B,(∑i : ι,∑j : ι,q i j B) ∂law H:=by
      rw [colour_second_moment_ibp H hH C k]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun B=>by
        apply sum_congr rfl
        intro i _
        rw [colourCorrection_derivative_sum H hH,mul_sum]
      )
    _=∑i : ι,∑j : ι,∫B,q i j B ∂law H:=hswap q (fun i j=>(hq i j).continuous)
    _=∑i : ι,∑j : ι,∫B,z i j B ∂law H:=by
      apply sum_congr rfl
      intro i _
      exact sum_congr rfl (fun j _=>pair_second_moment H hH C k i j)
    _=∫B,(∑i : ι,∑j : ι,z i j B) ∂law H:=(hswap z (fun i j=>(hz i j).continuous)).symm
    _=_:=by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun B=>by
        dsimp only [z]
        simp_rw [sum_add_distrib]
        rw [weightedAxis_hessian H hH C k B]
        have hd : (∑i : ι,∑j : ι,if i=j then diagonalContact C k i B else 0)=
            ∑i : ι,diagonalContact C k i B:=by simp
        rw [hd]
      )

omit [Fintype ι] in
lemma colourEntry_zero (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3)
    (hC : ∀b,C k (axisField k b)=0) (i j : ι) : colourEntry C k i j=0 :=by
  have hz:=congrFun (coefficient_partial_zero C k hC j i) 0
  rw [coefficient_partial] at hz
  simpa only [Pi.zero_apply] using hz

theorem second_moment_reduces (H : (ι→Vector)→ℝ)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3)
    (hC : ∀b,C k (axisField k b)=0) :
    (fun B=>fderiv ℝ (fderiv ℝ H) B (weightedAxis C k B) (weightedAxis C k B)+
      (∑i : ι,diagonalContact C k i B)+∑i : ι,∑j : ι,traceContact C k i j B)=
      fun B=>fderiv ℝ (fderiv ℝ H) B (weightedAxis C k B) (weightedAxis C k B)+
        ∑i : ι,(coefficient C k i B)^2*haarGeometry k i B :=by
  funext B
  simp only [diagonalContact,traceContact,colourEntry_zero C k hC,mul_zero,add_zero,sum_const_zero]

/-- Squared Hilbert--Schmidt norm of the same-colour coefficient block. -/
def colourHilbertSchmidt (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) : ℝ:=
  ∑i : ι,∑j : ι,(colourEntry C k i j)^2

theorem colourCorrection_origin (H : (ι→Vector)→ℝ)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) :
    colourCorrection H C k 0= -(∑i : ι,colourEntry C k i i) :=by
  unfold colourCorrection
  simp only [scoreCorrection_full,map_zero,zero_mul,mul_zero,amplitude_zero,one_mul,
    sub_zero,zero_sub,sum_neg_distrib]

lemma diagonal_le_hilbertSchmidt (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) :
    (∑i : ι,(colourEntry C k i i)^2)≤colourHilbertSchmidt C k:=
  sum_le_sum (fun i _=>single_le_sum (fun j _=>sq_nonneg (colourEntry C k i j)) (mem_univ i))

omit [Fintype ι] in
lemma abs_traceContact_le (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3)
    (i j : ι) (B : ι→Vector) :
    |traceContact C k i j B|≤((colourEntry C k i j)^2+(colourEntry C k j i)^2)/2 :=by
  let a:=amplitude i B*amplitude j B
  have ha0 : 0≤a:=mul_nonneg (amplitude_bounds i B).1 (amplitude_bounds j B).1
  have ha1 : a≤1:=mul_le_one₀ (amplitude_bounds i B).2 (amplitude_bounds j B).1 (amplitude_bounds j B).2
  have hh : |colourEntry C k i j*colourEntry C k j i|≤
      ((colourEntry C k i j)^2+(colourEntry C k j i)^2)/2:=by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|colourEntry C k i j|-|colourEntry C k j i|),sq_abs (colourEntry C k i j),sq_abs (colourEntry C k j i)]
  change |a*colourEntry C k i j*colourEntry C k j i|≤_
  rw [mul_assoc,abs_mul,abs_of_nonneg ha0]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha1).trans hh

theorem traceContact_hilbertSchmidt (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ))
    (k : Fin 3) (B : ι→Vector) :
    |∑i : ι,∑j : ι,traceContact C k i j B|≤colourHilbertSchmidt C k :=by
  have ht : (∑i : ι,∑j : ι,(colourEntry C k j i)^2)=
      ∑i : ι,∑j : ι,(colourEntry C k i j)^2:=sum_comm
  calc
    _≤∑i : ι,∑j : ι,|traceContact C k i j B|:=by
      apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum (fun i _=>abs_sum_le_sum_abs _ _)
    _≤∑i : ι,∑j : ι,((colourEntry C k i j)^2+(colourEntry C k j i)^2)/2:=
      sum_le_sum (fun i _=>sum_le_sum (fun j _=>abs_traceContact_le C k i j B))
    _=colourHilbertSchmidt C k:=by
      simp_rw [div_eq_mul_inv,add_mul,sum_add_distrib,←sum_mul]
      rw [ht]
      unfold colourHilbertSchmidt
      ring

theorem diagonalContact_bound (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ))
    (k : Fin 3) (i : ι) (B : ι→Vector) {r : ℝ} (hr : ‖B i‖≤r) :
    |diagonalContact C k i B|≤208*Real.exp (4*r)*(coefficient C k i B)^2+(colourEntry C k i i)^2 :=by
  let a:=amplitude i B
  let d:=coordDerivative (amplitude i) k i B
  let c:=coefficient C k i B
  let e:=colourEntry C k i i
  have ha : a^2≤1:=by
    nlinarith only [(amplitude_bounds i B).1,(amplitude_bounds i B).2]
  have hd:=amplitude_partial_bound k i B hr
  change |d|≤_ at hd
  have hd2 : d^2≤64*Real.exp (4*r):=by
    have hh:=pow_le_pow_left₀ (abs_nonneg d) hd 2
    rw [sq_abs] at hh
    have he : (8*Real.exp (2*r))^2=64*Real.exp (4*r):=by
      rw [show 4*r=2*r+2*r by ring,Real.exp_add]
      ring
    exact hh.trans_eq he
  have hmix : |2*a*d*c*e|≤64*Real.exp (4*r)*c^2+e^2:=by
    have hh : |2*a*d*c*e|≤(a*d*c)^2+e^2:=by
      rw [show 2*a*d*c*e=2*(a*d*c)*e by ring,abs_mul,abs_mul]
      norm_num only [abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
      nlinarith only [sq_nonneg (|a*d*c|-|e|),sq_abs (a*d*c),sq_abs e]
    have h1:=mul_le_mul_of_nonneg_right ha (mul_nonneg (sq_nonneg d) (sq_nonneg c))
    have h2:=mul_le_mul_of_nonneg_right hd2 (sq_nonneg c)
    nlinarith only [hh,h1,h2]
  have hg:=mul_le_mul_of_nonneg_left (haarGeometry_bound k i B hr) (sq_nonneg c)
  have hg' : |c^2*haarGeometry k i B|≤c^2*haarGeometryBudget r:=by
    rw [abs_mul,abs_of_nonneg (sq_nonneg c)]
    exact hg
  have hh:=abs_add_le (c^2*haarGeometry k i B) (2*a*d*c*e)
  change |c^2*haarGeometry k i B+2*a*d*c*e|≤_
  unfold haarGeometryBudget at hg'
  nlinarith only [hh,hg',hmix]

theorem joint_second_moment_full (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) :
    (∫B,(quadraticCorrection H C B)^2 ∂law H)≤
      3*(∑k : Fin 3,∫B,
        (fderiv ℝ (fderiv ℝ H) B (weightedAxis C k B) (weightedAxis C k B)+
          (∑i : ι,diagonalContact C k i B)+∑i : ι,∑j : ι,traceContact C k i j B) ∂law H) :=by
  have hh:=joint_colour_bound H hH C
  simp_rw [colour_second_moment_full H hH C] at hh
  exact hh

theorem colour_second_moment_bound (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) :
    (∫B,(colourCorrection H C k B)^2 ∂law H)≤
      (∫B,fderiv ℝ (fderiv ℝ H) B (weightedAxis C k B) (weightedAxis C k B) ∂law H)+
        208*Real.exp (4*Real.pi)*(∫B,∑i : ι,(coefficient C k i B)^2 ∂law H)+
          2*colourHilbertSchmidt C k :=by
  let _:=law_probability H hH.continuous
  let m : (ι→Vector)→ℝ:=fun B=>∑i : ι,(coefficient C k i B)^2
  let v : (ι→Vector)→ℝ:=fun B=>fderiv ℝ (fderiv ℝ H) B (weightedAxis C k B) (weightedAxis C k B)
  have hv : Integrable v (law H):=(energy_integrable H hH C k).1
  have hm : Integrable m (law H):=integrable_continuous H _
    (ContDiff.sum (fun i _=>(coefficient C k i).contDiff (n:=ω) |>.pow 2)).continuous
  have hd : Integrable (fun B=>∑i : ι,diagonalContact C k i B) (law H):=
    integrable_continuous H _ (ContDiff.sum (fun i _=>smooth_diagonalContact C k i)).continuous
  have ht : Integrable (fun B=>∑i : ι,∑j : ι,traceContact C k i j B) (law H):=
    integrable_continuous H _ (ContDiff.sum (fun i _=>ContDiff.sum (fun j _=>smooth_traceContact C k i j))).continuous
  have he:=integral_mono_ae ((hv.add hd).add ht)
    ((hv.add (hm.const_mul (208*Real.exp (4*Real.pi)))).add (integrable_const (2*colourHilbertSchmidt C k))) (by
      filter_upwards [law_root_bound H] with B hB
      have hb:=sum_le_sum (s:=univ) (fun i _=>
        (le_abs_self (diagonalContact C k i B)).trans (diagonalContact_bound C k i B (hB i)))
      rw [sum_add_distrib,←mul_sum] at hb
      have hh:=traceContact_hilbertSchmidt C k B
      have hh':=diagonal_le_hilbertSchmidt C k
      change v B+(∑i : ι,diagonalContact C k i B)+(∑i : ι,∑j : ι,traceContact C k i j B)≤
        v B+208*Real.exp (4*Real.pi)*(∑i : ι,(coefficient C k i B)^2)+2*colourHilbertSchmidt C k
      linarith only [hb,hh',hh,le_abs_self (∑i : ι,∑j : ι,traceContact C k i j B)])
  change (∫B,(v B+(∑i : ι,diagonalContact C k i B))+(∑i : ι,∑j : ι,traceContact C k i j B) ∂law H)≤
    ∫B,(v B+208*Real.exp (4*Real.pi)*m B)+2*colourHilbertSchmidt C k ∂law H at he
  have hsplit : (∫B,(v B+208*Real.exp (4*Real.pi)*m B)+2*colourHilbertSchmidt C k ∂law H)=
      (∫B,v B+208*Real.exp (4*Real.pi)*m B ∂law H)+(∫B,2*colourHilbertSchmidt C k ∂law H):=
    integral_add (hv.add (hm.const_mul _)) (integrable_const _)
  have hsplit' : (∫B,v B+208*Real.exp (4*Real.pi)*m B ∂law H)=
      (∫B,v B ∂law H)+(∫B,208*Real.exp (4*Real.pi)*m B ∂law H):=
    integral_add hv (hm.const_mul _)
  rw [hsplit,hsplit',integral_const_mul,integral_const,probReal_univ,one_smul] at he
  exact (colour_second_moment_full H hH C k).le.trans he

open StrongCouplingCrossing SU2WilsonAveragedBlock SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedRelativeEntropy
open SU2WilsonAveragedFixedRoot WilsonCurrentScoreNormalForm

theorem actual_history_fiber_second_moment (n j : ℕ) (β α : ℝ) (V : Field n)
    (S : Finset (NoiseIndex n j)) (a : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ)) (k : Fin 3) :
    let H : (Complement n j S→Vector)→ℝ:=fun B=>fixedChartCost n j β α V (joinSelectedLinear S (a,B))
    IsProbabilityMeasure (law H) ∧
      (∫B,(colourCorrection H C k B)^2 ∂law H)=
        ∫B,(fderiv ℝ (fderiv ℝ H) B (weightedAxis C k B) (weightedAxis C k B)+
          (∑i : Complement n j S,diagonalContact C k i B)+
            ∑i : Complement n j S,∑l : Complement n j S,traceContact C k i l B) ∂law H :=by
  dsimp only
  have hH : ContDiff ℝ ω (fun B : Complement n j S→Vector=>
      fixedChartCost n j β α V (joinSelectedLinear S (a,B))):=
    (contDiff_fixedChartCost n j β α V).comp
      ((joinSelectedLinear S).contDiff.comp (contDiff_const.prodMk contDiff_id))
  exact ⟨law_probability _ hH.continuous,colour_second_moment_full _ hH C k⟩

/-! ## Colour projection of the quadratic score germ

Four simultaneous colour rotations remove a quadratic noise contribution
whose same-colour blocks vanish. The square decomposition retains the
entire discarded orbit fluctuation. A translate of this quadratic germ
has unchanged mean under any conjugation-invariant full Haar reference.
The actual Wilson instance is at the identity retained field and zero
selected value. It concerns the score Hessian at the origin, evaluated
under the unchanged law; it does not replace the complete score by its
quadratic germ or identify a conditional law at nonzero current fields.
-/
namespace ColourProjection
open WilsonCycleResponse WilsonCurrentWard

omit [Fintype ι] [DecidableEq ι] in
lemma colour_orbit_bilinear (H : (ι→Vector)→L[ℝ] (ι→Vector)→L[ℝ] ℝ)
    (hH : ∀ (k : Fin 3) (b c : ι→ℝ), H (axisField k b) (axisField k c)=0)
    (M Z : ι→Vector) :
    H (M+Z) (M+Z)+(∑i : Fin 3,H (M+piHalfTurn i Z) (M+piHalfTurn i Z))=4*H M M :=by
  let b (k : Fin 3) := axisField k (fun l=>Z l k)
  have hb : Z=b 0+b 1+b 2 :=by
    simpa only [Fin.sum_univ_three,b] using (axisField_sum Z).symm
  have ht (k : Fin 3) : piHalfTurn k Z=∑i : Fin 3,axisSign k i • b i :=by
    calc
      piHalfTurn k Z=piHalfTurn k (∑i : Fin 3,b i):=by rw [show (∑i : Fin 3,b i)=Z from axisField_sum Z]
      _=∑i : Fin 3,axisSign k i • b i:=by rw [map_sum];simp only [b,axisField_halfTurn]
  have h0 : H (b 0) (b 0)=0:=hH 0 _ _
  have h1 : H (b 1) (b 1)=0:=hH 1 _ _
  have h2 : H (b 2) (b 2)=0:=hH 2 _ _
  simp only [Fin.sum_univ_three]
  rw [ht 0,ht 1,ht 2]
  simp only [Fin.sum_univ_three,axisSign]
  norm_num [Fin.ext_iff]
  rw [hb]
  simp only [map_add,_root_.add_apply,h0,h1,h2]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma colour_orbit_square_decomposition (H : (ι→Vector)→L[ℝ] (ι→Vector)→L[ℝ] ℝ)
    (hH : ∀ (k : Fin 3) (b c : ι→ℝ), H (axisField k b) (axisField k c)=0)
    (M Z : ι→Vector) :
    (H (M+Z) (M+Z))^2+(∑i : Fin 3,(H (M+piHalfTurn i Z) (M+piHalfTurn i Z))^2)=
      4*(H M M)^2+(H (M+Z) (M+Z)-H M M)^2+
        ∑i : Fin 3,(H (M+piHalfTurn i Z) (M+piHalfTurn i Z)-H M M)^2 :=by
  have he:=colour_orbit_bilinear H hH M Z
  have hx:=congrArg (fun t : ℝ=>t*H M M) he
  simp only [Fin.sum_univ_three] at *
  nlinarith only [hx]

omit [Fintype ι] [DecidableEq ι] in
lemma colour_orbit_square_le (H : (ι→Vector)→L[ℝ] (ι→Vector)→L[ℝ] ℝ)
    (hH : ∀ (k : Fin 3) (b c : ι→ℝ), H (axisField k b) (axisField k c)=0)
    (M Z : ι→Vector) :
    4*(H M M)^2≤(H (M+Z) (M+Z))^2+
      ∑i : Fin 3,(H (M+piHalfTurn i Z) (M+piHalfTurn i Z))^2 :=by
  rw [colour_orbit_square_decomposition H hH M Z]
  have hs : (0:ℝ)≤∑i : Fin 3,(H (M+piHalfTurn i Z) (M+piHalfTurn i Z)-H M M)^2:=
    sum_nonneg (fun _ _=>sq_nonneg _)
  nlinarith only [hs,sq_nonneg (H (M+Z) (M+Z)-H M M)]

omit [DecidableEq ι] in
lemma integral_law_halfTurn (K f : (ι→Vector)→ℝ)
    (hK : ∀ (k : Fin 3) B,K (piHalfTurn k B)=K B) (k : Fin 3) :
    (∫B,f (piHalfTurn k B) ∂law K)=∫B,f B ∂law K :=by
  rw [integral_law,integral_law]
  congr 1
  have hD : (piHalfTurn (ι:=ι) k) ⁻¹' SU2WilsonCoordinates.logDomain ι=SU2WilsonCoordinates.logDomain ι :=by
    ext B
    simp only [Set.mem_preimage,SU2WilsonCoordinates.logDomain,Set.mem_pi,Set.mem_univ,true_implies,
      Metric.mem_ball,dist_zero_right,piHalfTurn_apply,LinearIsometryEquiv.norm_map]
  have hm := (measurePreserving_piHalfTurn (ι:=ι) k).restrict_preimage_emb
    (piHalfTurn k).toHomeomorph.measurableEmbedding (SU2WilsonCoordinates.logDomain ι)
  rw [hD] at hm
  have he:=hm.integral_comp (piHalfTurn k).toHomeomorph.measurableEmbedding
    (fun B=>coordinateWeight K B*f B)
  simpa only [coordinateWeight,hK,SU2WilsonCoordinates.productJacobian,
    SU2WilsonCoordinates.haarJacobian,piHalfTurn_apply,LinearIsometryEquiv.norm_map] using he

omit [DecidableEq ι] in
lemma integral_bilinear_translate (K : (ι→Vector)→ℝ) (hK : Continuous K)
    (hinv : ∀ (k : Fin 3) B,K (piHalfTurn k B)=K B)
    (H : (ι→Vector)→L[ℝ] (ι→Vector)→L[ℝ] ℝ)
    (hH : ∀ (k : Fin 3) (b c : ι→ℝ), H (axisField k b) (axisField k c)=0)
    (M : ι→Vector) : (∫B,H (M+B) (M+B) ∂law K)=H M M :=by
  let _:=law_probability K hK
  let f : (ι→Vector)→ℝ:=fun B=>H (M+B) (M+B)
  have hf : Continuous f:=by fun_prop
  have hi : Integrable f (law K):=(law_memLp K f hf 1).integrable (by norm_num)
  have hit (k : Fin 3) : Integrable (fun B=>f (piHalfTurn k B)) (law K):=
    (law_memLp K _ (hf.comp (piHalfTurn k).continuous) 1).integrable (by norm_num)
  have he : (∫B,f B+(∑k : Fin 3,f (piHalfTurn k B)) ∂law K)=
      ∫_B,4*H M M ∂law K :=by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (colour_orbit_bilinear H hH M)
  rw [integral_add hi (integrable_finsetSum _ (fun k _=>hit k)),integral_finsetSum _ (fun k _=>hit k)] at he
  simp_rw [integral_law_halfTurn K f hinv] at he
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,integral_const,probReal_univ,
    one_smul] at he
  change (∫B,f B ∂law K)=H M M
  norm_num at he
  linarith only [he]

theorem current_score_quadratic_mean (n j : ℕ) (β α : ℝ)
    (S : Finset (SU2WilsonAveragedRootedHistory.NoiseIndex n j))
    (A : S→Vector) (m M : Complement n j S→Vector) :
    (∫B,fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A m)) 0 (M+B) (M+B)
      ∂SU2WilsonAveragedRelativeEntropy.freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)=
      fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A m)) 0 M M :=by
  rw [←law_fiberRawCost]
  exact integral_bilinear_translate _ (contDiff_fiberRawCost n j β α S).continuous
    (fiberRawCost_halfTurn n j β α S) _
    (compensatedScore_sameColour_hessian_zero n j β α S A m) M

end ColourProjection

end Mettapedia.QuantumTheory.YangMills.WilsonHaarTraceMoments
