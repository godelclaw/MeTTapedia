/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentScoreEnergy

/-!
# Full-Haar moments of the current Wilson correction

For a smooth action H relative to actual normalized product SU(2) Haar,
a linear colour coefficient C_c that annihilates all colour-c inputs is
independent of that colour. Two exact integrations by parts give

`E U_c^2 = E (D2H[B](a*C_c B,a*C_c B)
              + sum_i (2*(D_ic a_i)^2-a_i*D_ic^2 a_i)*(C_c B)_i^2)`.

Here a_i is the normalized one-link Haar amplitude, sinc(norm B_i)^2.
There is no division by a_i, even at the boundary of the logarithmic ball.
Integrability is proved under the original law, with every normalizer
retained. The local geometry equals 2/3 at the origin and has absolute
bound `144*exp(4*r)` when the local root radius is at most r. This is
separate from the auxiliary 4/3 in the coefficient equation.

The three-colour moment has a factor-three Cauchy bound. The second
contact MEAN is exactly the full correction second moment, and the first
contact mean has covariance-square and Young bounds. These do not bound
a mean absolute contact or a restricted bad-region contact.

For the SAME actual identity-background current Wilson coefficients,
choose 4<=alpha<=8,beta>=1 before volume, finite depth, selected coarsest
roots and arbitrary source frames. With W the existing local source/noise
profile, K=D2H(0)+4/3*mass and R_c the signed difference between the
nonlinear Hessian tested on a*C_c B and K tested on C_c B,

`E U^2 <= 3*sum_c E R_c + 9*beta*T*E W`,
`T = (67+(201/4)*144*exp(4*pi))*factorThirdBudget^2*twoLayerBudget`.

All expectations in this inequality use the actual complementary current
Haar law. The retained reference is identity and the complementary shift
is zero. Common raw beta,alpha and all finer histories remain. The local
profile and signed Hessian remainder still need source-mass estimates
under this law. Gaussian-reference profile/mass bounds do not supply
them. No actual kinetic-relative q, curved/winding comparison, normalized
bad-field reconstruction, positive signed reserve, additive running,
nonlinear RG gain or original-observable spatial decay is inferred.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonHaarCorrectionMoments
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2HaarLaplace WilsonHaarCompensation
open Mettapedia.ProbabilityTheory.LocalConvexity Mettapedia.ProbabilityTheory.LogConcave
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def direction (k : Fin 3) (i : ι) : ι→Vector:=Pi.single i (EuclideanSpace.basisFun (Fin 3) ℝ k)
def coordDerivative (f : (ι→Vector)→ℝ) (k : Fin 3) (i : ι) : (ι→Vector)→ℝ:=
  fun B=>fderiv ℝ f B (direction k i)
lemma smooth_partial (f : (ι→Vector)→ℝ) (hf : ContDiff ℝ ω f) (k : Fin 3) (i : ι) :
    ContDiff ℝ ω (coordDerivative f k i):=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const
lemma partial_partial (f : (ι→Vector)→ℝ) (hf : ContDiff ℝ ω f)
    (k : Fin 3) (i j : ι) (B : ι→Vector) :
    coordDerivative (coordDerivative f k j) k i B=
      fderiv ℝ (fderiv ℝ f) B (direction k i) (direction k j):=
  fderiv_directional f (hf.of_le (by simp)) B _ _
lemma partial_comm (f : (ι→Vector)→ℝ) (hf : ContDiff ℝ ω f)
    (k : Fin 3) (i j : ι) (B : ι→Vector) :
    coordDerivative (coordDerivative f k j) k i B=coordDerivative (coordDerivative f k i) k j B:=by
  rw [partial_partial f hf,partial_partial f hf]
  exact ((hf.of_le (by simp : (2:ℕ∞ω)≤ω)).contDiffAt.isSymmSndFDerivAt (by norm_num)).eq _ _
lemma amplitude_partial_off (k : Fin 3) (i j : ι) (hi : i≠j) :
    coordDerivative (amplitude j) k i=0 :=by
  let g : Vector→ℝ:=fun v=>(2*Real.pi^2)*haarJacobian v
  have hg : ContDiff ℝ ω g:=by
    unfold g haarJacobian
    exact contDiff_const.mul ((contDiff_sinc_norm.pow 2).div_const _)
  have he : amplitude (ι:=ι) j=g ∘ (ContinuousLinearMap.proj j : (ι→Vector)→L[ℝ] Vector):=rfl
  funext B
  unfold coordDerivative
  rw [he,fderiv_comp B (hg.differentiable (by simp) _)
    (ContinuousLinearMap.proj j).differentiableAt]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,ContinuousLinearMap.fderiv,direction,
    Pi.single_eq_of_ne (Ne.symm hi),map_zero,Pi.zero_apply]
lemma amplitude_second_off (k : Fin 3) (i j : ι) (hi : i≠j) :
    coordDerivative (coordDerivative (amplitude j) k j) k i=0 :=by
  funext B
  rw [partial_comm _ (contDiff_amplitude j),amplitude_partial_off k i j hi]
  simp [coordDerivative]
omit [Fintype ι] in
lemma coefficient_partial_zero (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ))
    (k : Fin 3) (hC : ∀b,C k (axisField k b)=0) (i j : ι) :
    coordDerivative (coefficient C k j) k i=0 :=by
  funext B
  change fderiv ℝ (coefficient C k j) B (direction k i)=0
  rw [(coefficient C k j).fderiv]
  have hh:=congrFun (hC (Pi.single i 1)) j
  have hd : direction k i=axisField k (Pi.single i 1):=by
    funext l
    by_cases hl : l=i
    · subst l;simp [direction,axisField]
    · simp [direction,axisField,Pi.single_eq_of_ne hl]
  simpa only [coefficient,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,Pi.zero_apply,hd] using hh

def colourCorrection (H : (ι→Vector)→ℝ)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) (B : ι→Vector) : ℝ:=
  ∑i : ι,scoreCorrection H (coefficient C k i) i (EuclideanSpace.basisFun (Fin 3) ℝ k) B
lemma smooth_colourCorrection (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) :
    ContDiff ℝ ω (colourCorrection H C k):=
  ContDiff.sum (fun i _=>contDiff_scoreCorrection_all H _ hH (coefficient C k i).contDiff _ _)
omit [Fintype ι] in
lemma scoreCorrection_eq (H : (ι→Vector)→ℝ)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3)
    (hC : ∀b,C k (axisField k b)=0) (j : ι) :
    scoreCorrection H (coefficient C k j) j (EuclideanSpace.basisFun (Fin 3) ℝ k)=
      fun B=>amplitude j B*coefficient C k j B*coordDerivative H k j B-
        2*coefficient C k j B*coordDerivative (amplitude j) k j B :=by
  funext B
  have hz:=congrFun (coefficient_partial_zero C k hC j j) B
  change coordDerivative (coefficient C k j) k j B=0 at hz
  change amplitude j B*coefficient C k j B*coordDerivative H k j B-
    2*coefficient C k j B*coordDerivative (amplitude j) k j B-
      amplitude j B*coordDerivative (coefficient C k j) k j B=_
  rw [hz,mul_zero,sub_zero]


lemma scoreCorrection_derivative (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3)
    (hC : ∀b,C k (axisField k b)=0) (i j : ι) (B : ι→Vector) :
    coordDerivative (scoreCorrection H (coefficient C k j) j
      (EuclideanSpace.basisFun (Fin 3) ℝ k)) k i B=
      coordDerivative (amplitude j) k i B*coefficient C k j B*coordDerivative H k j B+
        amplitude j B*coefficient C k j B*coordDerivative (coordDerivative H k j) k i B-
          2*coefficient C k j B*coordDerivative (coordDerivative (amplitude j) k j) k i B :=by
  let a:=amplitude (ι:=ι) j
  let c:=(coefficient C k j : (ι→Vector)→ℝ)
  let h:=coordDerivative H k j
  let d:=coordDerivative a k j
  have ha : ContDiff ℝ 1 a:=(contDiff_amplitude j).of_le (by simp)
  have hc : ContDiff ℝ 1 c:=(coefficient C k j).contDiff
  have hh : ContDiff ℝ 1 h:=(smooth_partial H hH k j).of_le (by simp)
  have hd : ContDiff ℝ 1 d:=(smooth_partial a (contDiff_amplitude j) k j).of_le (by simp)
  rw [scoreCorrection_eq H C k hC j]
  change fderiv ℝ (fun B=>a B*c B*h B-2*c B*d B) B (direction k i)=_
  rw [fderiv_fun_sub (((ha.mul hc).mul hh).differentiable (by norm_num) B)
      (((contDiff_const.mul hc).mul hd).differentiable (by norm_num) B),_root_.sub_apply,
    fderiv_mul_apply _ _ (ha.mul hc) hh,
    fderiv_mul_apply _ _ (contDiff_const.mul hc) hd,
    fderiv_mul_apply _ _ ha hc,
    fderiv_mul_apply _ _ contDiff_const hc]
  have hz:=congrFun (coefficient_partial_zero C k hC i j) B
  change fderiv ℝ c B (direction k i)=0 at hz
  simp only [hz,fderiv_const_apply,_root_.zero_apply,mul_zero,zero_add,add_zero]
  change a B*c B*coordDerivative h k i B+h B*(c B*coordDerivative a k i B)-
    2*c B*coordDerivative d k i B=_
  ring

lemma colourCorrection_derivative (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3)
    (hC : ∀b,C k (axisField k b)=0) (i : ι) (B : ι→Vector) :
    coordDerivative (colourCorrection H C k) k i B=
      coordDerivative (amplitude i) k i B*coefficient C k i B*coordDerivative H k i B+
        (∑j : ι,amplitude j B*coefficient C k j B*coordDerivative (coordDerivative H k j) k i B)-
          2*coefficient C k i B*coordDerivative (coordDerivative (amplitude i) k i) k i B :=by
  unfold coordDerivative colourCorrection
  rw [fderiv_fun_sum (fun j _=>
    ((contDiff_scoreCorrection_all H _ hH (coefficient C k j).contDiff _ _).differentiable (by simp) B))]
  rw [_root_.sum_apply]
  change (∑j : ι,coordDerivative (scoreCorrection H (coefficient C k j) j
    (EuclideanSpace.basisFun (Fin 3) ℝ k)) k i B)=_
  simp_rw [scoreCorrection_derivative H hH C k hC i]
  rw [sum_sub_distrib,sum_add_distrib]
  have hfirst : (∑j : ι,coordDerivative (amplitude j) k i B*coefficient C k j B*coordDerivative H k j B)=
      coordDerivative (amplitude i) k i B*coefficient C k i B*coordDerivative H k i B:=by
    apply sum_eq_single i
    · intro j _ hji
      rw [amplitude_partial_off k i j (Ne.symm hji),Pi.zero_apply,zero_mul,zero_mul]
    · simp
  have hlast : (∑j : ι,2*coefficient C k j B*coordDerivative (coordDerivative (amplitude j) k j) k i B)=
      2*coefficient C k i B*coordDerivative (coordDerivative (amplitude i) k i) k i B:=by
    apply sum_eq_single i
    · intro j _ hji
      rw [amplitude_second_off k i j (Ne.symm hji),Pi.zero_apply,mul_zero]
    · simp
  rw [hfirst,hlast]
  rfl


omit [DecidableEq ι] in
lemma integrable_continuous (H : (ι→Vector)→ℝ) (f : (ι→Vector)→ℝ) (hf : Continuous f) :
    Integrable f (law H):=memLp_one_iff_integrable.mp (law_memLp H f hf 1)

lemma colour_second_moment_ibp (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) :
    (∫B,(colourCorrection H C k B)^2 ∂law H)=
      ∫B,(∑i : ι,amplitude i B*coefficient C k i B*
        coordDerivative (colourCorrection H C k) k i B) ∂law H :=by
  let U:=colourCorrection H C k
  have hU : ContDiff ℝ ω U:=smooth_colourCorrection H hH C k
  have hf (i : ι) : ContDiff ℝ ω
      (scoreCorrection H (coefficient C k i) i (EuclideanSpace.basisFun (Fin 3) ℝ k)):=
    contDiff_scoreCorrection_all H _ hH (coefficient C k i).contDiff _ _
  have hg (i : ι) : Continuous (fun B=>amplitude i B*coefficient C k i B*coordDerivative U k i B):=
    (((contDiff_amplitude i).continuous.mul (coefficient C k i).continuous).mul
      (smooth_partial U hU k i).continuous)
  calc
    _=∫B,(∑i : ι,U B*scoreCorrection H (coefficient C k i) i
        (EuclideanSpace.basisFun (Fin 3) ℝ k) B) ∂law H:=by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun B=>by change U B^2=∑i : ι,U B*_; rw [←mul_sum,pow_two];rfl)
    _=∑i : ι,∫B,U B*scoreCorrection H (coefficient C k i) i
        (EuclideanSpace.basisFun (Fin 3) ℝ k) B ∂law H:=
      integral_finsetSum univ (fun i _=>integrable_continuous H _ (hU.continuous.mul (hf i).continuous))
    _=∑i : ι,∫B,amplitude i B*coefficient C k i B*coordDerivative U k i B ∂law H:=by
      apply sum_congr rfl
      intro i _
      exact (scoreCorrection_identity H (coefficient C k i) U
        (hH.of_le (by simp)) (coefficient C k i).contDiff (hU.of_le (by simp)) i _).symm
    _=_:=(integral_finsetSum univ (fun i _=>integrable_continuous H _ (hg i))).symm

lemma colour_diagonal_ibp (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3)
    (hC : ∀b,C k (axisField k b)=0) (i : ι) :
    (∫B,amplitude i B*(coefficient C k i B)^2*coordDerivative (amplitude i) k i B*
      coordDerivative H k i B ∂law H)=
      ∫B,(coefficient C k i B)^2*
        (2*(coordDerivative (amplitude i) k i B)^2+
          amplitude i B*coordDerivative (coordDerivative (amplitude i) k i) k i B) ∂law H :=by
  let a:=amplitude (ι:=ι) i
  let c:=(coefficient C k i : (ι→Vector)→ℝ)
  let d:=coordDerivative a k i
  let w : (ι→Vector)→ℝ:=fun B=>d B*(c B)^2
  have ha : ContDiff ℝ ω a:=contDiff_amplitude i
  have hc : ContDiff ℝ ω c:=(coefficient C k i).contDiff
  have hd : ContDiff ℝ ω d:=smooth_partial a ha k i
  have hw : ContDiff ℝ ω w:=hd.mul (hc.pow 2)
  have hD (B : ι→Vector) : coordDerivative w k i B=
      coordDerivative d k i B*(c B)^2 :=by
    have hz:=congrFun (coefficient_partial_zero C k hC i i) B
    change fderiv ℝ c B (direction k i)=0 at hz
    unfold coordDerivative w
    rw [fderiv_mul_apply _ _ (hd.of_le (by simp)) ((hc.pow 2).of_le (by simp)),
      fderiv_fun_pow 2 (hc.differentiable (by simp) B)]
    simp only [_root_.smul_apply,smul_eq_mul,hz,mul_zero]
    ring
  have he : scoreCorrection H w i (EuclideanSpace.basisFun (Fin 3) ℝ k)=
      fun B=>a B*(c B)^2*d B*coordDerivative H k i B-
        (c B)^2*(2*(d B)^2+a B*coordDerivative d k i B):=by
    funext B
    change a B*w B*coordDerivative H k i B-2*w B*d B-a B*coordDerivative w k i B=_
    rw [hD]
    dsimp [w]
    ring
  have hz:=scoreCorrection_mean_zero H w (hH.of_le (by simp)) (hw.of_le (by simp)) i
    (EuclideanSpace.basisFun (Fin 3) ℝ k)
  rw [he,integral_sub] at hz
  · change _=_
    linarith only [hz]
  · exact integrable_continuous H _ (((ha.mul (hc.pow 2)).mul hd).mul (smooth_partial H hH k i)).continuous
  · exact integrable_continuous H _ ((hc.pow 2).mul
      ((contDiff_const.mul (hd.pow 2)).add (ha.mul (smooth_partial d hd k i)))).continuous


lemma colour_balance (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3)
    (hC : ∀b,C k (axisField k b)=0) (i : ι) :
    (∫B,amplitude i B*coefficient C k i B*coordDerivative (colourCorrection H C k) k i B ∂law H)=
      (∑j : ι,∫B,amplitude i B*coefficient C k i B*amplitude j B*coefficient C k j B*
        coordDerivative (coordDerivative H k j) k i B ∂law H)+
      ∫B,(coefficient C k i B)^2*(2*(coordDerivative (amplitude i) k i B)^2-
        amplitude i B*coordDerivative (coordDerivative (amplitude i) k i) k i B) ∂law H :=by
  let a : ι→(ι→Vector)→ℝ:=fun i=>amplitude i
  let c : ι→(ι→Vector)→ℝ:=fun i=>coefficient C k i
  let d : ι→(ι→Vector)→ℝ:=fun i=>coordDerivative (a i) k i
  let dd : ι→(ι→Vector)→ℝ:=fun i=>coordDerivative (d i) k i
  let v : ι→(ι→Vector)→ℝ:=fun j=>fun B=>
    a i B*c i B*a j B*c j B*coordDerivative (coordDerivative H k j) k i B
  let g : (ι→Vector)→ℝ:=fun B=>a i B*(c i B)^2*d i B*coordDerivative H k i B
  let t : (ι→Vector)→ℝ:=fun B=>2*a i B*(c i B)^2*dd i B
  let z : (ι→Vector)→ℝ:=fun B=>(c i B)^2*(2*(d i B)^2+a i B*dd i B)
  have ha (j : ι) : ContDiff ℝ ω (a j):=contDiff_amplitude j
  have hc (j : ι) : ContDiff ℝ ω (c j):=(coefficient C k j).contDiff
  have hd (j : ι) : ContDiff ℝ ω (d j):=smooth_partial _ (ha j) k j
  have hdd (j : ι) : ContDiff ℝ ω (dd j):=smooth_partial _ (hd j) k j
  have hv (j : ι) : Integrable (v j) (law H):=
    integrable_continuous H _ (((((ha i).mul (hc i)).mul (ha j)).mul (hc j)).mul
      (smooth_partial _ (smooth_partial H hH k j) k i)).continuous
  have hg : Integrable g (law H):=integrable_continuous H _
    (((ha i).mul ((hc i).pow 2)).mul (hd i) |>.mul (smooth_partial H hH k i)).continuous
  have ht : Integrable t (law H):=integrable_continuous H _
    (((contDiff_const.mul (ha i)).mul ((hc i).pow 2)).mul (hdd i)).continuous
  have hz : Integrable z (law H):=integrable_continuous H _
    (((hc i).pow 2).mul ((contDiff_const.mul ((hd i).pow 2)).add ((ha i).mul (hdd i)))).continuous
  have he : (fun B=>amplitude i B*coefficient C k i B*coordDerivative (colourCorrection H C k) k i B)=
      fun B=>(∑j : ι,v j B)+g B-t B:=by
    funext B
    rw [colourCorrection_derivative H hH C k hC i]
    have hs : (∑j : ι,v j B)=(a i B*c i B)*
        (∑j : ι,a j B*c j B*coordDerivative (coordDerivative H k j) k i B):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      dsimp [v]
      ring
    rw [hs]
    dsimp [g,t,a,c,d,dd]
    ring
  rw [he]
  have hs : (∫B,((∑j : ι,v j B)+g B)-t B ∂law H)=
      ((∑j : ι,∫B,v j B ∂law H)+(∫B,g B ∂law H))-(∫B,t B ∂law H):=by
    calc
      _=(∫B,((∑j : ι,v j B)+g B) ∂law H)-(∫B,t B ∂law H):=
        integral_sub ((integrable_finsetSum univ (fun j _=>hv j)).add hg) ht
      _=_:=by rw [integral_add (integrable_finsetSum univ (fun j _=>hv j)) hg,
        integral_finsetSum univ (fun j _=>hv j)]
  rw [hs]
  have hdiag:=colour_diagonal_ibp H hH C k hC i
  change (∫B,g B ∂law H)=(∫B,z B ∂law H) at hdiag
  rw [hdiag,add_sub_assoc,←integral_sub hz ht]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun B=>by dsimp [z,t,c,d,dd,a];ring)

/-- The coefficient field is multiplied by the actual normalized one-link Haar amplitude. -/
def weightedAxis (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) (B : ι→Vector) : ι→Vector:=
  ∑i : ι,(amplitude i B*coefficient C k i B) • direction k i

def haarGeometry (k : Fin 3) (i : ι) (B : ι→Vector) : ℝ:=
  2*(coordDerivative (amplitude i) k i B)^2-
    amplitude i B*coordDerivative (coordDerivative (amplitude i) k i) k i B

lemma weightedAxis_hessian (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) (B : ι→Vector) :
    fderiv ℝ (fderiv ℝ H) B (weightedAxis C k B) (weightedAxis C k B)=
      ∑i : ι,∑j : ι,amplitude i B*coefficient C k i B*amplitude j B*coefficient C k j B*
        coordDerivative (coordDerivative H k j) k i B :=by
  unfold weightedAxis
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,
    coordDerivative,←partial_partial H hH]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  have hs:=partial_comm H hH k j i B
  change (fderiv ℝ (coordDerivative H k i) B) (direction k j)=
    (fderiv ℝ (coordDerivative H k j) B) (direction k i) at hs
  rw [hs]
  ring

/-- An exact full-law second moment: no action gradient or total fluctuation energy is charged. -/
theorem colour_second_moment (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3)
    (hC : ∀b,C k (axisField k b)=0) :
    (∫B,(colourCorrection H C k B)^2 ∂law H)=
      ∫B,(fderiv ℝ (fderiv ℝ H) B (weightedAxis C k B) (weightedAxis C k B)+
        ∑i : ι,(coefficient C k i B)^2*haarGeometry k i B) ∂law H :=by
  let v : ι→ι→(ι→Vector)→ℝ:=fun i j B=>
    amplitude i B*coefficient C k i B*amplitude j B*coefficient C k j B*
      coordDerivative (coordDerivative H k j) k i B
  let g : ι→(ι→Vector)→ℝ:=fun i B=>(coefficient C k i B)^2*haarGeometry k i B
  have ha (i : ι) : ContDiff ℝ ω (amplitude (ι:=ι) i):=contDiff_amplitude i
  have hc (i : ι) : ContDiff ℝ ω (coefficient C k i):=(coefficient C k i).contDiff
  have hd (i : ι) : ContDiff ℝ ω (coordDerivative (amplitude (ι:=ι) i) k i):=smooth_partial _ (ha i) k i
  have hv (i j : ι) : Integrable (v i j) (law H):=integrable_continuous H _
    (((((ha i).mul (hc i)).mul (ha j)).mul (hc j)).mul
      (smooth_partial _ (smooth_partial H hH k j) k i)).continuous
  have hg (i : ι) : Integrable (g i) (law H):=integrable_continuous H _
    (((hc i).pow 2).mul ((contDiff_const.mul ((hd i).pow 2)).sub
      ((ha i).mul (smooth_partial _ (hd i) k i)))).continuous
  have hU:=smooth_colourCorrection H hH C k
  rw [colour_second_moment_ibp H hH C k,integral_finsetSum univ (fun i _=>
    integrable_continuous H _ ((((ha i).mul (hc i)).mul (smooth_partial _ hU k i)).continuous))]
  simp_rw [colour_balance H hH C k hC]
  change (∑i : ι,((∑j : ι,∫B,v i j B ∂law H)+(∫B,g i B ∂law H)))=_
  rw [sum_add_distrib]
  have hev : (∑i : ι,∑j : ι,∫B,v i j B ∂law H)=∫B,(∑i : ι,∑j : ι,v i j B) ∂law H:=by
    rw [integral_finsetSum univ (fun i _=>integrable_finsetSum univ (fun j _=>hv i j))]
    apply sum_congr rfl
    intro i _
    exact (integral_finsetSum univ (fun j _=>hv i j)).symm
  rw [hev,←integral_finsetSum univ (fun i _=>hg i),←integral_add
    (integrable_finsetSum univ (fun i _=>integrable_finsetSum univ (fun j _=>hv i j)))
    (integrable_finsetSum univ (fun i _=>hg i))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun B=>by
    change (∑i : ι,∑j : ι,v i j B)+(∑i : ι,g i B)=_
    change _=fderiv ℝ (fderiv ℝ H) B (weightedAxis C k B) (weightedAxis C k B)+_
    rw [weightedAxis_hessian H hH C k])


lemma haarGeometry_zero (k : Fin 3) (i : ι) : haarGeometry (ι:=ι) k i 0=(2/3:ℝ) :=by
  unfold haarGeometry
  rw [partial_partial _ (contDiff_amplitude i)]
  unfold coordDerivative
  rw [amplitude_first_zero]
  simp only [_root_.zero_apply,zero_pow (by decide : (2:ℕ)≠0),mul_zero,amplitude_zero,
    amplitude_hessian,direction,Pi.single_eq_same,real_inner_self_eq_norm_sq]
  simp

lemma norm_direction (k : Fin 3) (i : ι) : ‖direction k i‖=1:=by
  simp [direction,Pi.norm_single]

omit [Fintype ι] [DecidableEq ι] in
lemma amplitude_eq_sinc (i : ι) : amplitude (ι:=ι) i=fun B=>(Real.sinc ‖B i‖)^2 :=by
  funext B
  unfold amplitude haarJacobian
  field_simp [Real.pi_ne_zero]

omit [DecidableEq ι] in
lemma amplitude_jet (i : ι) (B : ι→Vector) {r : ℝ} (hr : ‖B i‖≤r) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (amplitude (ι:=ι) i) B‖≤4*Real.exp (2*r)*2^k :=by
  let f : Vector→ℝ:=fun v=>Real.sinc ‖v‖
  let g : Vector→ℝ:=fun v=>f v*f v
  let L : (ι→Vector)→L[ℝ] Vector:=ContinuousLinearMap.proj i
  have hf : ContDiff ℝ ω f:=contDiff_sinc_norm
  have hb (t : ℕ) : ‖iteratedFDeriv ℝ t f (B i)‖≤(2*Real.exp r)*1^t:=by
    simpa only [one_pow,mul_one] using (norm_iteratedFDeriv_sinc_norm_le (B i) t).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr) (by norm_num : (0:ℝ)≤2))
  have he : amplitude (ι:=ι) i=g ∘ L:=by
    rw [amplitude_eq_sinc]
    funext X
    dsimp [g,f,L]
    ring
  have hL : ‖L‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro X
    simpa only [one_mul,L,ContinuousLinearMap.proj_apply] using norm_le_pi_norm X i
  rw [he]
  have hl:=WilsonCurrentScoreForcing.norm_jet_comp_linear_le g (hf.mul hf) L hL B k
  have hm:=norm_iteratedFDeriv_mul_le hf hf (B i) (by simp : (k:ℕ∞ω)≤ω)
  apply hl.trans
  change ‖iteratedFDeriv ℝ k g (B i)‖≤_
  have heq : (2*Real.exp r)*(2*Real.exp r)=4*Real.exp (2*r):=by
    rw [show 2*r=r+r by ring,Real.exp_add]
    ring
  apply hm.trans
  calc
    _≤∑t∈range (k+1),(k.choose t:ℝ)*((2*Real.exp r)*(2*Real.exp r)):=by
      apply sum_le_sum
      intro t ht
      have h1:=hb t
      have h2:=hb (k-t)
      simp only [one_pow,mul_one] at h1 h2
      have hh:=mul_le_mul h1 h2 (norm_nonneg _) (by positivity : 0≤2*Real.exp r)
      have hh':=mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (k.choose t))
      nlinarith only [hh']
    _=(∑t∈range (k+1),(k.choose t:ℝ))*(4*Real.exp (2*r)):=by rw [heq,sum_mul]
    _=4*Real.exp (2*r)*2^k:=by
      have hsum : (∑t∈range (k+1),(k.choose t:ℝ))=(2:ℝ)^k:=by exact_mod_cast Nat.sum_range_choose k
      rw [hsum];ring

lemma amplitude_partial_bound (k : Fin 3) (i : ι) (B : ι→Vector) {r : ℝ} (hr : ‖B i‖≤r) :
    |coordDerivative (amplitude i) k i B|≤8*Real.exp (2*r) :=by
  have hj:=amplitude_jet i B hr 1
  rw [norm_iteratedFDeriv_one] at hj
  have hh:=(fderiv ℝ (amplitude i) B).le_opNorm (direction k i)
  rw [norm_direction,mul_one,Real.norm_eq_abs] at hh
  exact hh.trans (by nlinarith only [hj])

lemma amplitude_second_bound (k : Fin 3) (i : ι) (B : ι→Vector) {r : ℝ} (hr : ‖B i‖≤r) :
    |coordDerivative (coordDerivative (amplitude i) k i) k i B|≤16*Real.exp (2*r) :=by
  rw [partial_partial _ (contDiff_amplitude i)]
  have hj:=amplitude_jet i B hr 2
  have hh:=(iteratedFDeriv ℝ 2 (amplitude (ι:=ι) i) B).le_opNorm ![direction k i,direction k i]
  simp only [Real.norm_eq_abs,Fin.prod_univ_two,norm_direction,mul_one,
    iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  exact hh.trans (by nlinarith only [hj])

def haarGeometryBudget (r : ℝ) : ℝ:=144*Real.exp (4*r)

lemma haarGeometry_bound (k : Fin 3) (i : ι) (B : ι→Vector) {r : ℝ} (hr : ‖B i‖≤r) :
    |haarGeometry k i B|≤haarGeometryBudget r :=by
  let d:=coordDerivative (amplitude (ι:=ι) i) k i B
  let e:=coordDerivative (coordDerivative (amplitude (ι:=ι) i) k i) k i B
  have ha : |amplitude i B|≤1:=by
    rw [amplitude_eq_sinc,abs_of_nonneg (sq_nonneg _)]
    have hh:=pow_le_pow_left₀ (abs_nonneg (Real.sinc ‖B i‖)) (Real.abs_sinc_le_one ‖B i‖) 2
    simpa only [sq_abs,one_pow] using hh
  have hd:=amplitude_partial_bound k i B hr
  have he:=amplitude_second_bound k i B hr
  change |d|≤_ at hd
  change |e|≤_ at he
  have hsq : d^2≤64*Real.exp (4*r):=by
    have hh:=pow_le_pow_left₀ (abs_nonneg d) hd 2
    rw [sq_abs] at hh
    have heq : (8*Real.exp (2*r))^2=64*Real.exp (4*r):=by
      rw [show 4*r=2*r+2*r by ring,Real.exp_add]
      ring
    rwa [heq] at hh
  have hprod : |amplitude i B| * |e|≤16*Real.exp (4*r):=by
    have hh:=mul_le_mul ha he (abs_nonneg e) zero_le_one
    rw [one_mul] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num : (0:ℝ)≤16)
    have hr0:=(norm_nonneg (B i)).trans hr
    linarith
  change |2*d^2-amplitude i B*e|≤haarGeometryBudget r
  calc
    _≤|2*d^2|+|amplitude i B*e|:=abs_sub _ _
    _=2*d^2+|amplitude i B| * |e|:=by rw [abs_of_nonneg (by positivity : (0:ℝ)≤2*d^2),abs_mul]
    _≤haarGeometryBudget r:=by unfold haarGeometryBudget;nlinarith only [hsq,hprod]


lemma weightedAxis_contDiff (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) :
    ContDiff ℝ ω (weightedAxis C k):=
  ContDiff.sum (fun i _=>((contDiff_amplitude i).mul (coefficient C k i).contDiff).smul contDiff_const)

omit [Fintype ι] [DecidableEq ι] in
/-- The normalized amplitude lies in [0,1]. -/
lemma amplitude_bounds (i : ι) (B : ι→Vector) : 0≤amplitude i B ∧ amplitude i B≤1 :=by
  have he : amplitude i B=(Real.sinc ‖B i‖)^2:=by unfold amplitude haarJacobian;field_simp
  rw [he]
  have hb:=Real.abs_sinc_le_one ‖B i‖
  exact ⟨sq_nonneg _,by nlinarith only [hb,sq_abs (Real.sinc ‖B i‖),abs_nonneg (Real.sinc ‖B i‖)]⟩

omit [Fintype ι] [DecidableEq ι] in
lemma amplitude_sub_one (i : ι) (B : ι→Vector) : |amplitude i B-1|≤‖B i‖^2/3 :=by
  have he : amplitude i B=(Real.sinc ‖B i‖)^2:=by unfold amplitude haarJacobian;field_simp
  have hlo : 1-‖B i‖^2/6≤Real.sinc ‖B i‖:=by
    by_cases hz : ‖B i‖=0
    · simp [hz]
    · have hp : 0<‖B i‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      rw [Real.sinc_of_ne_zero hz]
      apply (le_div_iff₀ hp).mpr
      have hb:=Real.sin_ge_sub_cube (norm_nonneg (B i))
      nlinarith only [hb]
  have hhi:=(amplitude_bounds i B).2
  rw [abs_of_nonpos (by linarith only [hhi]),he]
  nlinarith only [hlo,sq_nonneg (Real.sinc ‖B i‖-1)]

def amplitudeField (B Y : ι→Vector) : ι→Vector:=fun i=>amplitude i B • Y i

omit [Fintype ι] [DecidableEq ι] in
lemma amplitudeField_axis (B : ι→Vector) (c : Fin 3) (y : ι→ℝ) :
    amplitudeField B (axisField c y)=axisField c (fun i=>amplitude i B*y i):=by
  ext i k
  simp [amplitudeField,axisField,smul_smul]

omit [DecidableEq ι] in
lemma continuous_amplitudeField : Continuous (fun p : (ι→Vector)×(ι→Vector)=>amplitudeField p.1 p.2):=by
  apply continuous_pi
  intro i
  exact ((contDiff_amplitude i).continuous.comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)

lemma weightedAxis_eq_amplitudeField (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (c : Fin 3) (B : ι→Vector) :
    weightedAxis C c B=amplitudeField B (axisField c (C c B)) :=by
  funext i
  simp [weightedAxis,direction,coefficient,amplitudeField,axisField,Pi.single_apply,mul_smul]


lemma energy_integrable (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) :
    Integrable (fun B=>fderiv ℝ (fderiv ℝ H) B (weightedAxis C k B) (weightedAxis C k B)) (law H) ∧
      Integrable (fun B=>∑i : ι,(coefficient C k i B)^2*haarGeometry k i B) (law H) :=by
  have hw:=weightedAxis_contDiff C k
  have hD2 : ContDiff ℝ ω (fderiv ℝ (fderiv ℝ H)):=
    (hH.fderiv_right (n:=ω) (by simp)).fderiv_right (n:=ω) (by simp)
  refine ⟨integrable_continuous H _ ((hD2.clm_apply hw).clm_apply hw).continuous,?_⟩
  apply integrable_finsetSum univ
  intro i _
  have ha:=contDiff_amplitude (ι:=ι) i
  have hd:=smooth_partial _ ha k i
  exact integrable_continuous H _ (((coefficient C k i).contDiff.pow 2).mul
    ((contDiff_const.mul (hd.pow 2)).sub (ha.mul (smooth_partial _ hd k i)))).continuous

/-- The three-colour correction obeys the finite-colour Cauchy bound under the actual law. -/
lemma joint_colour_bound (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) :
    (∫B,(quadraticCorrection H C B)^2 ∂law H)≤
      3*(∑k : Fin 3,∫B,(colourCorrection H C k B)^2 ∂law H) :=by
  have hi (k : Fin 3) : Integrable (fun B=>(colourCorrection H C k B)^2) (law H):=
    integrable_continuous H _ ((smooth_colourCorrection H hH C k).pow 2).continuous
  have he : Integrable (fun B=>(quadraticCorrection H C B)^2) (law H):=
    integrable_continuous H _ ((contDiff_quadraticCorrection H hH C).pow 2).continuous
  have hp (B : ι→Vector) : (quadraticCorrection H C B)^2≤
      3*(∑k : Fin 3,(colourCorrection H C k B)^2):=by
    have hh:=sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 3=>(1:ℝ)) (fun k=>colourCorrection H C k B)
    norm_num only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at hh
    exact hh
  have hh:=integral_mono he ((integrable_finsetSum univ (fun k _=>hi k)).const_mul 3) hp
  rwa [integral_const_mul,integral_finsetSum univ (fun k _=>hi k)] at hh

/-- The full nonlinear joint correction is controlled by three explicit colour energies. -/
theorem joint_second_moment (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ))
    (hC : ∀k b,C k (axisField k b)=0) :
    (∫B,(quadraticCorrection H C B)^2 ∂law H)≤
      3*(∑k : Fin 3,∫B,
        (fderiv ℝ (fderiv ℝ H) B (weightedAxis C k B) (weightedAxis C k B)+
          ∑i : ι,(coefficient C k i B)^2*haarGeometry k i B) ∂law H) :=by
  have hh:=joint_colour_bound H hH C
  simp_rw [colour_second_moment H hH C _ (hC _)] at hh
  exact hh

omit [DecidableEq ι] in
/-- The actual Haar law stays in its complete logarithmic ball, without conditioning it. -/
lemma law_root_bound (H : (ι→Vector)→ℝ) : ∀ᵐ B ∂law H,∀i : ι,‖B i‖≤Real.pi :=by
  have hh : ∀ᵐ B ∂law H,B∈Metric.closedBall (0 : ι→Vector) Real.pi:=
    (tilted_absolutelyContinuous (Measure.pi (fun _ : ι=>logHaar)) (fun B=>-H B))
      SU2WilsonAveragedRelativeEntropy.pi_logHaar_ae_closedBall
  filter_upwards [hh] with B hB i
  have hn : ‖B‖≤Real.pi:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hB
  exact (norm_le_pi_norm B i).trans hn

/-- Only the explicit one-link geometry is bounded; the true nonlinear Hessian is retained. -/
theorem colour_second_moment_upper (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3)
    (hC : ∀b,C k (axisField k b)=0) :
    (∫B,(colourCorrection H C k B)^2 ∂law H)≤
      (∫B,fderiv ℝ (fderiv ℝ H) B (weightedAxis C k B) (weightedAxis C k B) ∂law H)+
      haarGeometryBudget Real.pi*(∫B,mass (axisField k (C k B)) ∂law H) :=by
  have hmass : (fun B=>mass (axisField k (C k B)))=fun B=>∑i : ι,(coefficient C k i B)^2:=by
    funext B
    have he : ‖EuclideanSpace.basisFun (Fin 3) ℝ k‖=1:=by simp
    simp only [mass,axisField,norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs]
    rfl
  have hm : Integrable (fun B=>mass (axisField k (C k B))) (law H):=by
    rw [hmass]
    exact integrable_continuous H _ (ContDiff.sum (fun i _=>(coefficient C k i).contDiff (n:=ω) |>.pow 2)).continuous
  have hbd : (∫B,(∑i : ι,(coefficient C k i B)^2*haarGeometry k i B) ∂law H)≤
      haarGeometryBudget Real.pi*(∫B,mass (axisField k (C k B)) ∂law H):=by
    rw [←integral_const_mul]
    apply integral_mono_ae (energy_integrable H hH C k).2 (hm.const_mul _)
    filter_upwards [law_root_bound H] with B hB
    rw [congrFun hmass B,mul_sum]
    apply sum_le_sum
    intro i _
    have hh:=(le_abs_self (haarGeometry k i B)).trans (haarGeometry_bound k i B (hB i))
    nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (coefficient C k i B))]
  rw [colour_second_moment H hH C k hC,integral_add
    (energy_integrable H hH C k).1 (energy_integrable H hH C k).2]
  linarith only [hbd]


/-- A joint full-law bound retaining the actual action Hessian, with an explicit Haar constant. -/
theorem joint_second_moment_upper (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (hC : ∀k b,C k (axisField k b)=0) :
    (∫B,(quadraticCorrection H C B)^2 ∂law H)≤
      3*(∑k : Fin 3,((∫B,fderiv ℝ (fderiv ℝ H) B (weightedAxis C k B) (weightedAxis C k B) ∂law H)+
        haarGeometryBudget Real.pi*(∫B,mass (axisField k (C k B)) ∂law H))) :=by
  exact (joint_colour_bound H hH C).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun k _=>colour_second_moment_upper H hH C k (hC k)))
      (by norm_num : (0:ℝ)≤3))

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedBlock SU2WilsonAveragedLaplace SU2WilsonAveragedClassical SU2WilsonAveragedKernel
open SU2WilsonAveragedNormalizer SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedFixedRoot
open SU2WilsonAveragedHaarHistory SU2WilsonAveragedRootedHistory SU2WilsonAveragedRelativeEntropy
open SU2WilsonAveragedRooted SU2WilsonAveragedPaths SU2WilsonAveragedRegional
open WilsonFlatKineticElimination WilsonFlatKineticComparison WilsonHaarCompensation
open SU2WilsonAveragedSmallFieldHessian WilsonHistoryNormalizerBudget WilsonConditionalThird SU2WilsonAveragedResolvent SU2WilsonAveragedHaarQuadratic
open WilsonBoundaryScoreForcing WilsonCurrentScoreForcing WilsonCurrentScoreRemainder
open WilsonConditionalCenter (logFactor)
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.LocalConvexity
open WilsonHaarSchurResponse (CoarseTangent)
open WilsonCurrentScoreNormalForm WilsonCurrentWard


/-- One actual mean-preserving current normal form has the full nonlinear moment identity. -/
theorem exists_current_correction_moments {α β : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector) :
    ∃C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ),
      (∀k b,C k (axisField k b)=0) ∧
      (∀k B c,regularizedForm (fiberRawCost n j β α S)
        (axisField k (C k B)) (axisField k c)=
          -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c)) ∧
      quadraticCorrection (fiberRawCost n j β α S) C 0=0 ∧
      fderiv ℝ (quadraticCorrection (fiberRawCost n j β α S) C) 0=0 ∧
      fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0+
        quadraticCorrection (fiberRawCost n j β α S) C)) 0=0 ∧
      (∫B,(compensatedScore n j β α S A 0+quadraticCorrection (fiberRawCost n j β α S) C) B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)=0 ∧
      (∀k : Fin 3,
        Integrable (fun B=>(colourCorrection (fiberRawCost n j β α S) C k B)^2)
          (freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0) ∧
        (∫B,(colourCorrection (fiberRawCost n j β α S) C k B)^2
          ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)=
        ∫B,(fderiv ℝ (fderiv ℝ (fiberRawCost n j β α S)) B (weightedAxis C k B) (weightedAxis C k B)+
          ∑i : Complement n j S,(coefficient C k i B)^2*haarGeometry k i B)
          ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0) :=by
  obtain ⟨C,hzero,hsolve,_hprofile,h0,h1,h2,hmean⟩:=
    WilsonCurrentScoreEnergy.exists_profile_bounded_current_normalForm hα hα8 hβ n j S hS A
  refine ⟨C,hzero,hsolve,h0,h1,h2,hmean,?_⟩
  intro k
  have hH:=contDiff_fiberRawCost n j β α S
  constructor
  · exact integrable_continuous _ _ ((smooth_colourCorrection _ hH C k).pow 2).continuous
  · exact colour_second_moment _ hH C k (hzero k)


/-- The second derivative-contact MEAN is the full correction second moment. -/
lemma second_contact_mean (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) :
    (∫B,fieldDerivative C (quadraticCorrection H C) B ∂law H)=
      ∫B,(quadraticCorrection H C B)^2 ∂law H :=by
  let _ := law_probability H hH.continuous
  have hU:=(contDiff_quadraticCorrection H hH C).of_le (by simp : (1:ℕ∞ω)≤ω)
  rw [←quadraticCorrection_covariance H _ hH hU C,
    _root_.ProbabilityTheory.covariance_self hU.continuous.aemeasurable,
    _root_.ProbabilityTheory.variance_eq_sub (law_memLp H _ hU.continuous 2),
    quadraticCorrection_mean_zero H hH C,zero_pow (by decide : (2:ℕ)≠0),sub_zero]
  rfl

/-- This bounds the absolute value of a contact MEAN, not the mean absolute contact. -/
lemma first_contact_sq (H f : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (hf : ContDiff ℝ 1 f) (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) :
    (∫B,fieldDerivative C f B ∂law H)^2≤
      _root_.ProbabilityTheory.variance f (law H)*(∫B,(quadraticCorrection H C B)^2 ∂law H) :=by
  let _ := law_probability H hH.continuous
  have hU:=(contDiff_quadraticCorrection H hH C).of_le (by simp : (1:ℕ∞ω)≤ω)
  have hh:=Mettapedia.ProbabilityTheory.ConditionalMoments.covariance_sq_le_variance_mul
    (law_memLp H f hf.continuous 2) (law_memLp H _ hU.continuous 2)
  rw [quadraticCorrection_covariance H f hH hf C,
    _root_.ProbabilityTheory.variance_eq_sub (law_memLp H _ hU.continuous 2),
    quadraticCorrection_mean_zero H hH C,zero_pow (by decide : (2:ℕ)≠0),sub_zero] at hh
  exact hh

lemma first_contact_young (H f : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (hf : ContDiff ℝ 1 f) (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) {ε : ℝ} (hε : 0<ε) :
    2*|∫B,fieldDerivative C f B ∂law H|≤
      ε*_root_.ProbabilityTheory.variance f (law H)+
        (∫B,(quadraticCorrection H C B)^2 ∂law H)/ε :=by
  let _ := law_probability H hH.continuous
  let U:=quadraticCorrection H C
  let v:=_root_.ProbabilityTheory.variance f (law H)
  let u:=∫B,(U B)^2 ∂law H
  let a:=_root_.ProbabilityTheory.covariance f U (law H)
  have hF:=law_memLp H f hf.continuous 2
  have hU:=law_memLp H U (contDiff_quadraticCorrection H hH C).continuous 2
  have hvar : _root_.ProbabilityTheory.variance U (law H)=u:=by
    rw [_root_.ProbabilityTheory.variance_eq_sub hU,quadraticCorrection_mean_zero H hH C]
    simp only [zero_pow (by decide : (2:ℕ)≠0),sub_zero]
    rfl
  have hp:=_root_.ProbabilityTheory.variance_nonneg (fun B=>ε*f B+U B) (law H)
  have hm:=_root_.ProbabilityTheory.variance_nonneg (fun B=>ε*f B-U B) (law H)
  rw [_root_.ProbabilityTheory.variance_fun_add (hF.const_mul ε) hU,
    _root_.ProbabilityTheory.variance_const_mul,
    _root_.ProbabilityTheory.covariance_const_mul_left,hvar] at hp
  rw [_root_.ProbabilityTheory.variance_fun_sub (hF.const_mul ε) hU,
    _root_.ProbabilityTheory.variance_const_mul,
    _root_.ProbabilityTheory.covariance_const_mul_left,hvar] at hm
  change 0≤ε^2*v+2*(ε*a)+u at hp
  change 0≤ε^2*v-2*(ε*a)+u at hm
  have hbound : |2*ε*a|≤ε^2*v+u:=abs_le.mpr ⟨by linarith only [hp],by linarith only [hm]⟩
  rw [abs_mul,abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) hε)] at hbound
  rw [←quadraticCorrection_covariance H f hH hf C]
  change 2*|a|≤ε*v+u/ε
  apply le_of_mul_le_mul_left (a:=ε) _ hε
  have hcancel : ε*(u/ε)=u:=mul_div_cancel₀ _ hε.ne'
  nlinarith only [hbound,hcancel]


open WilsonCurrentScoreEnergy

/-- The signed nonlinear Hessian mismatch, with every actual normalizer retained. -/
def hessianRemainder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : (ι→Vector)→ℝ) (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) (B : ι→Vector) : ℝ:=
  fderiv ℝ (fderiv ℝ H) B (weightedAxis C k B) (weightedAxis C k B)-
    regularizedForm H (axisField k (C k B)) (axisField k (C k B))

lemma smooth_hessianRemainder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) :
    ContDiff ℝ ω (hessianRemainder H C k):=by
  have hD : ContDiff ℝ ω (fderiv ℝ (fderiv ℝ H)):=
    (hH.fderiv_right (n:=ω) (by simp)).fderiv_right (n:=ω) (by simp)
  have hw:=weightedAxis_contDiff C k
  have hu : ContDiff ℝ ω (fun B=>axisField k (C k B)):=((axisFieldL k).comp (C k)).contDiff
  exact ((hD.clm_apply hw).clm_apply hw).sub
    (((regularizedForm H).contDiff.comp hu).clm_apply hu)

def currentMomentBudget : ℝ:=
  (67+(201/4:ℝ)*haarGeometryBudget Real.pi)*factorThirdBudget^2*twoLayerBudget

/-- A quantitative actual-law bound with only a source-local profile and a signed Hessian error. -/
theorem current_colour_moment_profile {α β : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hsolve : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c))
    (k : Fin 3) (hzero : ∀b,C k (axisField k b)=0) :
    (∫B,(colourCorrection (fiberRawCost n j β α S) C k B)^2
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      (∫B,hessianRemainder (fiberRawCost n j β α S) C k B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)+
      β*currentMomentBudget*(∫B,selectedProfile n j S A B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0) :=by
  let H:=fiberRawCost n j β α S
  let mu:=freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0
  let K:=regularizedForm H
  let U : (Complement n j S→Vector)→L[ℝ] (Complement n j S→Vector):=(axisFieldL k).comp (C k)
  let P:=selectedProfile n j S A
  have hH:=contDiff_fiberRawCost n j β α S
  have hPi : Integrable P mu:=integrable_continuous H _ (continuous_selectedProfile n j S A)
  have hKi : Integrable (fun B=>K (U B) (U B)) mu:=integrable_continuous H _
    ((K.continuous.comp U.continuous).clm_apply U.continuous)
  have hMi : Integrable (fun B=>mass (U B)) mu:=by
    apply integrable_continuous H
    unfold mass
    exact continuous_finsetSum _ (fun i _=>((continuous_apply i).comp U.continuous).norm.pow 2)
  have hRi : Integrable (hessianRemainder H C k) mu:=
    integrable_continuous H _ (smooth_hessianRemainder H hH C k).continuous
  have hK : (∫B,K (U B) (U B) ∂mu)≤
      (67*β*factorThirdBudget^2*twoLayerBudget)*(∫B,P B ∂mu):=by
    rw [←integral_const_mul]
    apply integral_mono hKi (hPi.const_mul _)
    intro B
    exact current_correction_regularized_profile hα hα8 hβ n j S hS A C hsolve k B
  have hM : (∫B,mass (U B) ∂mu)≤
      ((201/4:ℝ)*β*factorThirdBudget^2*twoLayerBudget)*(∫B,P B ∂mu):=by
    rw [←integral_const_mul]
    apply integral_mono hMi (hPi.const_mul _)
    intro B
    exact current_correction_mass_profile hα hα8 hβ n j S hS A C hsolve k B
  have hdecomp : (∫B,fderiv ℝ (fderiv ℝ H) B (weightedAxis C k B) (weightedAxis C k B) ∂mu)=
      (∫B,hessianRemainder H C k B ∂mu)+(∫B,K (U B) (U B) ∂mu):=by
    rw [←integral_add hRi hKi]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun B=>by dsimp [hessianRemainder,K,U];simp only [axisFieldL_apply];ring)
  have hh:=colour_second_moment_upper H hH C k hzero
  change (∫B,(colourCorrection H C k B)^2 ∂mu)≤
    (∫B,fderiv ℝ (fderiv ℝ H) B (weightedAxis C k B) (weightedAxis C k B) ∂mu)+
      haarGeometryBudget Real.pi*(∫B,mass (U B) ∂mu) at hh
  change (∫B,(colourCorrection H C k B)^2 ∂mu)≤
    (∫B,hessianRemainder H C k B ∂mu)+β*currentMomentBudget*(∫B,P B ∂mu)
  have ht:=mul_le_mul_of_nonneg_left hM
    (by unfold haarGeometryBudget;positivity : 0≤haarGeometryBudget Real.pi)
  rw [hdecomp] at hh
  unfold currentMomentBudget
  nlinarith only [hh,hK,ht]


lemma currentMomentBudget_pos : 0<currentMomentBudget:=by
  unfold currentMomentBudget haarGeometryBudget
  positivity [factorThirdBudget_pos,twoLayerBudget_pos]

/-- The complete correction keeps a signed remainder and one source-local expectation. -/
theorem current_joint_moment_profile {α β : ℝ} (hα : 4≤α) (hα8 : α≤8) (hβ : 1≤β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S) (A : S→Vector)
    (C : Fin 3→(Complement n j S→Vector)→L[ℝ] (Complement n j S→ℝ))
    (hsolve : ∀k B c,regularizedForm (fiberRawCost n j β α S)
      (axisField k (C k B)) (axisField k c)=
        -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (compensatedScore n j β α S A 0)) 0 B (axisField k c))
    (hzero : ∀k b,C k (axisField k b)=0) :
    (∫B,(quadraticCorrection (fiberRawCost n j β α S) C B)^2
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
      3*(∑k : Fin 3,∫B,hessianRemainder (fiberRawCost n j β α S) C k B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)+
      9*β*currentMomentBudget*(∫B,selectedProfile n j S A B
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0) :=by
  have hh:=joint_colour_bound (fiberRawCost n j β α S) (contDiff_fiberRawCost n j β α S) C
  change (∫B,(quadraticCorrection (fiberRawCost n j β α S) C B)^2
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0)≤
    3*(∑k : Fin 3,∫B,(colourCorrection (fiberRawCost n j β α S) C k B)^2
      ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0) at hh
  have hs:=sum_le_sum (s:=(univ : Finset (Fin 3))) (fun k _=>
    current_colour_moment_profile hα hα8 hβ n j S hS A C hsolve k (hzero k))
  have ht:=mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤3)
  norm_num only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at ht
  have htotal:=hh.trans ht
  nlinarith only [htotal]


end Mettapedia.QuantumTheory.YangMills.WilsonHaarCorrectionMoments
