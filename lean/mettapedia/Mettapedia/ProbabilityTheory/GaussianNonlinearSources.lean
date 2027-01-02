/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.GaussianQuadraticSources
import Mettapedia.Analysis.WeightedLipschitzExtension
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Nonlinear source comparison by Gaussian innovation coupling

Tilting a positive Gaussian precision by a dominated finite-row quadratic
source adds an independent Gaussian displacement in the source directions.
An exact Schur transport proves this coupling, including all normalizers.

A bounded nonlinear remainder is then compared by its change under that
localized displacement. The cost is proportional to the number of source
rows; its global bound is used for integrability and cancels from the final
estimate. No diagonal dominance or positive Hessian of the perturbed density
is required. Real-coordinate source expectations retain their attained
Gaussian minimum shift, their determinant ratio and the nonlinear correction.
A variational translation comparison also yields source entropy relative
to the perturbed potential's own infimum shift. The retained displacement
is paid twice, with no volume-dependent value price.

These statements concern the indicated Gaussian reference with a nonlinear
weight on the whole finite-dimensional space. Restriction to a physical
chart and reconstruction of additional sectors require their exact relative
normalizers. Neither a Gaussian completion nor an identity-background
precision is identified with a generated Haar density by these theorems.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ComplexOrder Matrix Topology
namespace Mettapedia.ProbabilityTheory.GaussianNonlinearSources
open Mettapedia.Analysis.WeightedLipschitzExtension
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination
open Mettapedia.ProbabilityTheory.GaussianMatrixIntegral
open Mettapedia.ProbabilityTheory.GaussianQuadraticMoments
open Mettapedia.ProbabilityTheory.GaussianQuadraticSources
open Mettapedia.ProbabilityTheory.GaussianSchurComplement

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Relabeling the full precision and field preserves the quadratic form. -/
lemma quadratic_comp_equiv (H : Matrix ι ι ℂ) (e : κ ≃ ι) (z : ι→ℂ) :
    quadratic (H.submatrix e e) (z ∘ e)=quadratic H z := by
  unfold quadratic
  rw [Matrix.submatrix_mulVec_equiv]
  have he : (z ∘ e) ∘ e.symm=z:=by funext i;simp
  rw [he]
  have hs : star (z ∘ e)=(star z) ∘ e:=rfl
  rw [hs,comp_equiv_dotProduct_comp_equiv]

omit [DecidableEq ι] [DecidableEq κ] in
private lemma density_comp_equiv (H : Matrix ι ι ℂ) (e : κ ≃ ι) (z : ι→ℂ) :
    density (H.submatrix e e) (z ∘ e)=density H z := by
  change Real.exp (-quadratic (H.submatrix e e) (z ∘ e)/2)=_
  rw [quadratic_comp_equiv]
  rfl

omit [DecidableEq ι] [DecidableEq κ] in
private lemma volume_comp_equiv (e : κ ≃ ι) :
    MeasurePreserving (fun z : ι→ℂ=>z ∘ e) volume volume := by
  convert volume_measurePreserving_piCongrLeft (fun _ : κ=>ℂ) e.symm using 1
  funext z i
  have hi:=MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : κ=>ℂ) e.symm z (e i)
  simpa only [Equiv.symm_apply_apply,Function.comp_apply] using hi.symm

omit [DecidableEq ι] [DecidableEq κ] in
private lemma partition_comp_equiv (H : Matrix ι ι ℂ) (e : κ ≃ ι) :
    partition (H.submatrix e e)=partition H := by
  have hme : MeasurableEmbedding (fun z : ι→ℂ=>z ∘ e) := by
    convert (MeasurableEquiv.piCongrLeft (fun _ : κ=>ℂ) e.symm).measurableEmbedding using 1
    funext z i
    have hi:=MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : κ=>ℂ) e.symm z (e i)
    simpa only [Equiv.symm_apply_apply,Function.comp_apply] using hi.symm
  change (∫z : κ→ℂ,density (H.submatrix e e) z)=∫z : ι→ℂ,density H z
  rw [←(volume_comp_equiv e).integral_comp hme]

  apply integral_congr_ae
  exact Filter.Eventually.of_forall (density_comp_equiv H e)

omit [DecidableEq ι] [DecidableEq κ] in
/-- Relabeling coordinates transports the normalized Gaussian law exactly. -/
lemma law_comp_equiv (H : Matrix ι ι ℂ) (e : κ ≃ ι) :
    MeasurePreserving (fun z : ι→ℂ=>z ∘ e) (law H) (law (H.submatrix e e)) := by
  have hm:=measurePreserving_density (volume_comp_equiv e) (density H)
    (density (H.submatrix e e)) (by unfold density;fun_prop)
    (fun z=>(density_comp_equiv H e z).symm)
  change MeasurePreserving _ ( _ • rawMeasure H) (_ • rawMeasure (H.submatrix e e))
  refine ⟨hm.measurable,?_⟩
  rw [Measure.map_smul (hf := hm.measurable.aemeasurable)]
  change _ • Measure.map _ (volume.withDensity _) = _
  rw [hm.map_eq,partition_comp_equiv]
  rfl

private def joint (H : Matrix ι ι ℂ) (D : Matrix κ ι ℂ) : Matrix (κ⊕ι) (κ⊕ι) ℂ :=
  Matrix.fromBlocks 1 (-D) (-D).conjTranspose H

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
private lemma joint_swap (H : Matrix ι ι ℂ) (D : Matrix κ ι ℂ) :
    (joint H D).submatrix (Equiv.sumComm ι κ) (Equiv.sumComm ι κ)=
      Matrix.fromBlocks H (-D).conjTranspose (-D) 1 := by
  ext i j
  cases i <;> cases j <;> rfl

omit [DecidableEq ι] in
private lemma joint_posDef (H : Matrix ι ι ℂ) (D : Matrix κ ι ℂ)
    (hH : H.PosDef) (hT : (H-D.conjTranspose*D).PosDef) : (joint H D).PosDef := by
  have hHerm : (joint H D).IsHermitian := by
    unfold joint
    simp only [Matrix.IsHermitian,Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_one,hH.isHermitian.eq]
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨hHerm,fun z hz=>?_⟩
  have he : quadratic (joint H D) z=
      (∑i,‖z (.inl i)-(D*ᵥ(z ∘ Sum.inr)) i‖^2)+
        quadratic (H-D.conjTranspose*D) (z ∘ Sum.inr) := by
    have hs:=quadratic_schur_split H (-D).conjTranspose 1
      (Matrix.PosDef.one : (1 : Matrix κ κ ℂ).PosDef) (z ∘ Sum.inr) (z ∘ Sum.inl)
    rw [Matrix.conjTranspose_conjTranspose,inv_one,Matrix.mul_one,
      Matrix.conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg] at hs
    have hez : Sum.elim (z ∘ Sum.inr) (z ∘ Sum.inl)=z ∘ Equiv.sumComm ι κ := by
      funext i;cases i <;>rfl
    have hjs:=joint_swap H D
    simp only [Matrix.conjTranspose_neg] at hjs
    rw [hez,←hjs,quadratic_comp_equiv] at hs
    rw [hs]
    have hone (v : κ→ℂ) : quadratic (1 : Matrix κ κ ℂ) v=∑i,‖v i‖^2 := by
      simp only [quadratic,Matrix.one_mulVec,←normSum_eq_dot,Complex.ofReal_re]
    rw [hone]
    simp only [Matrix.one_mulVec,Matrix.neg_mulVec,Pi.add_apply,Pi.neg_apply,←sub_eq_add_neg,Function.comp_apply]
    ring
  have hp : 0<quadratic (joint H D) z := by
    by_cases hy : z ∘ Sum.inr=0
    · have hx : ∃i,z (.inl i)≠0 := by
        by_contra hh
        apply hz
        funext i
        cases i with
        | inl i=>simpa using not_exists.mp hh i
        | inr i=>exact congrFun hy i
      obtain ⟨i,hi⟩:=hx
      rw [he,hy,Matrix.mulVec_zero]
      simp only [Pi.zero_apply,sub_zero,quadratic,star_zero,Matrix.mulVec_zero,dotProduct_zero,
        Complex.zero_re,add_zero]
      exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
        (single_le_sum (fun j _=>sq_nonneg ‖z (.inl j)‖) (mem_univ i))
    · have ht : 0<quadratic (H-D.conjTranspose*D) (z ∘ Sum.inr) :=
        (Complex.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hT).2 hy)).1
      rw [he]
      exact add_pos_of_nonneg_of_pos (sum_nonneg (fun _ _=>sq_nonneg _)) ht
  exact Complex.pos_iff.mpr ⟨hp,(quadratic_im_zero _ hHerm z).symm⟩


lemma source_noise_coupling (H : Matrix ι ι ℂ) (D : Matrix κ ι ℂ)
    (hH : H.PosDef) (hT : (H-D.conjTranspose*D).PosDef) :
    MeasurePreserving (fun p : (κ→ℂ)×(ι→ℂ)=>p.2+H⁻¹ *ᵥ (D.conjTranspose*ᵥp.1))
      ((law (1-D*H⁻¹*D.conjTranspose)).prod (law H))
      (law (H-D.conjTranspose*D)) := by
  have hM:=joint_posDef H D hH hT
  have hswap : (Matrix.fromBlocks H (-D).conjTranspose (-D) (1 : Matrix κ κ ℂ)).PosDef := by
    rw [←joint_swap]
    exact hM.submatrix (Equiv.sumComm ι κ).injective
  have hm0:=measurePreserving_schur_marginal H (-D).conjTranspose 1
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hswap) Matrix.PosDef.one
  have hmSwap:=law_comp_equiv (joint H D) (Equiv.sumComm ι κ)
  rw [joint_swap] at hmSwap
  simp only [Matrix.conjTranspose_conjTranspose] at hm0
  have hm1:=hm0.comp hmSwap
  have hm2:=measurePreserving_schur_law 1 (-D) H hM hH
  have hR : 1-(-D)*H⁻¹*(-D).conjTranspose=1-D*H⁻¹*D.conjTranspose := by
    simp only [Matrix.conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  have hTT : H-(-D).conjTranspose*(1 : Matrix κ κ ℂ)⁻¹*(-D)=
      H-D.conjTranspose*D := by
    simp only [Matrix.conjTranspose_neg,inv_one,
      Matrix.mul_one,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  rw [hR] at hm2
  have hm3:=hm1.comp (hm2.symm (schurCoordinates (-D) H))
  rw [hTT] at hm3
  convert hm3 using 1
  funext p i
  change p.2 i+(H⁻¹ *ᵥ (D.conjTranspose*ᵥp.1)) i=
    (p.2-H⁻¹ *ᵥ ((-D).conjTranspose*ᵥp.1)) i
  simp only [Matrix.conjTranspose_neg,Matrix.neg_mulVec,Matrix.mulVec_neg,Pi.sub_apply,
    Pi.neg_apply,sub_neg_eq_add]

def realAbsSum (z : κ→ℂ) : ℝ :=∑i,|(z i).re|
private def signVector (s : κ→Bool) : κ→ℂ:=fun i=>if s i then 1 else -1

omit [DecidableEq κ] in
private lemma source_signVector (s : κ→Bool) (z : κ→ℂ) :
    source (signVector s) z=∑i,(if s i then 1 else -1)*(z i).re := by
  simp only [source,dotProduct,Pi.star_apply,Complex.re_sum,signVector]
  apply sum_congr rfl
  intro i _
  cases s i <;> simp

private lemma realAbsSum_exp_le_sign_sum (a : ℝ) (z : κ→ℂ) :
    Real.exp (a*realAbsSum z)≤∑s : κ→Bool,Real.exp (a*source (signVector s) z) := by
  let s : κ→Bool:=fun i=>decide (0≤(z i).re)
  have he : source (signVector s) z=realAbsSum z := by
    rw [source_signVector]
    apply sum_congr rfl
    intro i _
    by_cases hi : 0≤(z i).re
    · simp [s,hi,abs_of_nonneg hi]
    · simp [s,hi,abs_of_neg (lt_of_not_ge hi)]
  rw [←he]
  exact single_le_sum (fun r _=>Real.exp_nonneg (a*source (signVector r) z)) (mem_univ s)

lemma integrable_exp_realAbsSum (H : Matrix κ κ ℂ) (hH : H.PosDef) (a : ℝ) :
    Integrable (fun z=>Real.exp (a*realAbsSum z)) (law H) := by
  apply (integrable_finsetSum _ (fun s _=>integrable_exp_source H hH (signVector s) a)).mono'
  · exact (show Continuous (fun z : κ→ℂ=>Real.exp (a*realAbsSum z)) from by
      unfold realAbsSum;fun_prop).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun z=>by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact realAbsSum_exp_le_sign_sum a z)

def noisePrice (δ a : ℝ) : ℝ:=3* |a|/(2*Real.sqrt δ)+a^2/(2*δ)

lemma integral_exp_realAbsSum_le (H : Matrix κ κ ℂ) (hH : H.PosDef) {δ a : ℝ}
    (hδ : 0<δ) (hbound : ∀v,δ*(∑i,‖v i‖^2)≤quadratic H v) :
    (∫z,Real.exp (a*realAbsSum z) ∂law H)≤
      Real.exp ((Fintype.card κ:ℝ)*noisePrice δ a) := by
  let :=isProbability_law H hH
  by_cases ha : a=0
  · subst a
    simp [noisePrice,realAbsSum]
  have hA : 0 < |a|:=abs_pos.mpr ha
  have hr : 0<Real.sqrt δ:=Real.sqrt_pos.mpr hδ
  let s : ℝ:=|a|/(Real.sqrt δ+|a|)
  have hs : 0<s:=div_pos hA (add_pos hr hA)
  have hs1 : s<1 := (div_lt_one (add_pos hr hA)).mpr (by linarith only [hr])
  have hu : 0<δ*s:=mul_pos hδ hs
  let C : Matrix κ κ ℂ:=Real.sqrt δ • (1 : Matrix κ κ ℂ)
  have hC (v : κ→ℂ) : (∑i,‖(C*ᵥv) i‖^2)≤quadratic H v := by
    simpa only [C,normSquare_scaled (1 : Matrix κ κ ℂ) hδ.le,Matrix.one_mulVec] using hbound v
  have hT:=tiltedPrecision_posDef H C hH hC hs.le hs1
  have hE:=sourceEnergy_exp_integrable H C hH s 0 hT
  have hQ (z : κ→ℂ) : s*sourceEnergy C 0 z=δ*s/2*(∑i,‖z i‖^2) := by
    dsimp only [C]
    rw [sourceEnergy_scaled _ hδ.le]
    simp only [sourceEnergy,add_zero,Matrix.one_mulVec]
    ring
  have hy (z : κ→ℂ) : a*realAbsSum z≤
      s*sourceEnergy C 0 z+a^2*(Fintype.card κ:ℝ)/(2*(δ*s)) := by
    have hone (i : κ) : a* |(z i).re|≤δ*s/2*‖z i‖^2+a^2/(2*(δ*s)) := by
      have hm : a* |(z i).re|≤|a| *‖z i‖ :=
        (mul_le_mul_of_nonneg_right (le_abs_self a) (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg a))
      apply hm.trans
      have hsq:=sq_nonneg ((δ*s)*‖z i‖-|a|)
      have hh : (|a| *‖z i‖)*(2*(δ*s))≤
          (δ*s/2*‖z i‖^2+a^2/(2*(δ*s)))*(2*(δ*s)) := by
        field_simp [hu.ne',hδ.ne',hs.ne']
        nlinarith only [hsq,sq_abs a]
      exact le_of_mul_le_mul_right hh (show 0<2*(δ*s) from by positivity)
    have hsum:=sum_le_sum (fun i (_ : i∈(univ : Finset κ))=>hone i)
    rw [hQ]
    simp only [realAbsSum,mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hsum ⊢
    rw [show a^2*(Fintype.card κ:ℝ)/(2*(δ*s))=
      (Fintype.card κ:ℝ)*(a^2/(2*(δ*s))) by ring]
    exact hsum
  have hupper : (∫z,Real.exp (a*realAbsSum z) ∂law H)≤
      Real.exp (a^2*(Fintype.card κ:ℝ)/(2*(δ*s)))*
        (∫z,Real.exp (s*sourceEnergy C 0 z) ∂law H) := by
    have h:=integral_mono (integrable_exp_realAbsSum H hH a)
      (hE.const_mul (Real.exp (a^2*(Fintype.card κ:ℝ)/(2*(δ*s)))))
      (fun z=>?_)
    · simpa only [integral_const_mul] using h
    · rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hy z]
  have hm0 : minimumShift H C s 0=0 := by
    simp [minimumShift,sourceVector,quadratic]
  have he0:=sourceEnergy_entropy H C hH hC hs.le hs1 0
  rw [hm0,sub_zero] at he0
  have hExp : (∫z,Real.exp (s*sourceEnergy C 0 z) ∂law H)≤
      Real.exp (-(Fintype.card κ:ℝ)*Real.log (1-s)) := by
    rw [←Real.exp_log (sourceEnergy_moment_pos H C hH s 0 hT)]
    exact Real.exp_le_exp.mpr he0.2
  have hlog : -Real.log (1-s)≤|a|/Real.sqrt δ := by
    have h1 : 1-s=(1+|a|/Real.sqrt δ)⁻¹ := by
      dsimp only [s]
      field_simp [hr.ne',(add_pos hr hA).ne']
      ring
    rw [h1,Real.log_inv,neg_neg]
    have h:=Real.log_le_sub_one_of_pos (show 0<1+|a|/Real.sqrt δ from by positivity)
    linarith only [h]
  have hyoung : a^2/(2*(δ*s))=|a|/(2*Real.sqrt δ)+a^2/(2*δ) := by
    dsimp only [s]
    have he:=Real.sq_sqrt hδ.le
    have ha2:=sq_abs a
    field_simp [hδ.ne',hr.ne',hA.ne',(add_pos hr hA).ne']
    nlinarith only [he,ha2]
  apply hupper.trans
  apply (mul_le_mul_of_nonneg_left hExp (Real.exp_nonneg _)).trans
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hcard : 0≤(Fintype.card κ:ℝ):=by positivity
  have hlog':=(mul_le_mul_of_nonneg_left hlog hcard)
  have hcoeff : a^2*(Fintype.card κ:ℝ)/(2*(δ*s))=
      (Fintype.card κ:ℝ)*(a^2/(2*(δ*s))) := by ring
  rw [hcoeff,hyoung]
  unfold noisePrice
  calc
    _≤(Fintype.card κ:ℝ)*(|a|/(2*Real.sqrt δ)+a^2/(2*δ))+
        (Fintype.card κ:ℝ)*(|a|/Real.sqrt δ) := by nlinarith only [hlog']
    _=_:=by ring


private lemma integrable_realAbsSum (H : Matrix κ κ ℂ) (hH : H.PosDef) :
    Integrable (realAbsSum : (κ→ℂ)→ℝ) (law H) := by
  let :=isProbability_law H hH
  have he (i : κ) : (fun z : κ→ℂ=>(z i).re)=source (Pi.single i (1:ℂ)) := by
    funext z
    simp [source,dotProduct,Pi.single_apply]
  unfold realAbsSum
  apply integrable_finsetSum
  intro i _
  have hi := (source_memLp H hH (Pi.single i (1:ℂ)) 1).integrable (by norm_num)
  rw [←he i] at hi
  exact hi.abs

lemma integral_exp_neg_realAbsSum_lower (H : Matrix κ κ ℂ) (hH : H.PosDef) {δ a : ℝ}
    (hδ : 0<δ) (hbound : ∀v,δ*(∑i,‖v i‖^2)≤quadratic H v) :
    (Real.exp ((Fintype.card κ:ℝ)*noisePrice δ a))⁻¹≤
      ∫z,Real.exp (-a*realAbsSum z) ∂law H := by
  let :=isProbability_law H hH
  let M : ℝ:=Real.exp ((Fintype.card κ:ℝ)*noisePrice δ a)
  have hM : 0<M:=by dsimp [M];positivity
  have hj:=convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall (fun _=>Set.mem_univ _))
    ((integrable_realAbsSum H hH).const_mul a) (integrable_exp_realAbsSum H hH a)
  have hb:=integral_exp_realAbsSum_le H hH hδ hbound (a:=a)
  have hm : (∫z,a*realAbsSum z ∂law H)≤Real.log M := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log hM]
    exact hj.trans hb
  have hneg:=convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall (fun _=>Set.mem_univ _))
    ((integrable_realAbsSum H hH).const_mul (-a)) (integrable_exp_realAbsSum H hH (-a))
  calc
    _=Real.exp (-Real.log M) := by rw [Real.exp_neg,Real.exp_log hM]
    _≤Real.exp (∫z,-a*realAbsSum z ∂law H) := by
      apply Real.exp_le_exp.mpr
      rw [show (fun z : κ→ℂ=>-a*realAbsSum z)=(fun z=>-(a*realAbsSum z)) by funext z;ring,
        integral_neg]
      linarith
    _≤_:=hneg

def remainderMass (H : Matrix ι ι ℂ) (R : (ι→ℂ)→ℝ) : ℝ :=
  ∫x,Real.exp (-R x) ∂law H

lemma integrable_exp_neg_remainder (H : Matrix ι ι ℂ) (hH : H.PosDef)
    (R : (ι→ℂ)→ℝ) (hR : Measurable R) {K : ℝ} (hb : ∀x,|R x|≤K) :
    Integrable (fun x=>Real.exp (-R x)) (law H) := by
  let :=isProbability_law H hH
  apply Integrable.mono' (integrable_const (Real.exp K)) (hR.neg.exp.aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun x=>by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    change -R x≤K
    linarith only [(abs_le.mp (hb x)).1])

lemma remainderMass_pos (H : Matrix ι ι ℂ) (hH : H.PosDef)
    (R : (ι→ℂ)→ℝ) (hR : Measurable R) {K : ℝ} (hb : ∀x,|R x|≤K) :
    0<remainderMass H R := by
  let :=isProbability_law H hH
  have hm : Real.exp (-K)≤remainderMass H R := by
    have h:=integral_mono (integrable_const (Real.exp (-K)))
      (integrable_exp_neg_remainder H hH R hR hb)
      (fun x=>Real.exp_le_exp.mpr (neg_le_neg (le_abs_self (R x) |>.trans (hb x))))
    simpa [remainderMass] using h
  exact (Real.exp_pos _).trans_le hm

lemma source_noise_remainder_bounds (H : Matrix ι ι ℂ) (D : Matrix κ ι ℂ)
    (hH : H.PosDef) (hT : (H-D.conjTranspose*D).PosDef)
    (R S : (ι→ℂ)→ℝ) (hR : Measurable R) (hS : Measurable S)
    {K J a b : ℝ} (hRb : ∀x,|R x|≤K) (hSb : ∀x,|S x|≤J)
    (hmove : ∀x y,|S (x+H⁻¹ *ᵥ (D.conjTranspose*ᵥy))-R x|≤b+a*realAbsSum y) :
    Real.exp (-b)*(∫y,Real.exp (-a*realAbsSum y) ∂law (1-D*H⁻¹*D.conjTranspose))*remainderMass H R≤
      remainderMass (H-D.conjTranspose*D) S ∧
    remainderMass (H-D.conjTranspose*D) S≤
      Real.exp b*(∫y,Real.exp (a*realAbsSum y) ∂law (1-D*H⁻¹*D.conjTranspose))*remainderMass H R := by
  let B : Matrix κ κ ℂ:=1-D*H⁻¹*D.conjTranspose
  have hB : B.PosDef := by
    have hb:=schur_posDef 1 (-D) H (joint_posDef H D hH hT) hH
    simpa only [Matrix.conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg] using hb
  let :=isProbability_law H hH
  let :=isProbability_law B hB
  let :=isProbability_law (H-D.conjTranspose*D) hT
  let f : (κ→ℂ)×(ι→ℂ)→ι→ℂ:=fun p=>p.2+H⁻¹ *ᵥ (D.conjTranspose*ᵥp.1)
  have hf:=source_noise_coupling H D hH hT
  have he : remainderMass (H-D.conjTranspose*D) S=
      ∫p,Real.exp (-S (f p)) ∂(law B).prod (law H) := by
    unfold remainderMass
    rw [←hf.map_eq]
    exact integral_map hf.measurable.aemeasurable (by rw [hf.map_eq];exact hS.neg.exp.aestronglyMeasurable)
  have hi : Integrable (fun p=>Real.exp (-S (f p))) ((law B).prod (law H)) := by
    exact (hf.integrable_comp hS.neg.exp.aestronglyMeasurable).mpr
      (integrable_exp_neg_remainder _ hT S hS hSb)
  have hprod (u : ℝ) : Integrable (fun p : (κ→ℂ)×(ι→ℂ)=>
      Real.exp (u*realAbsSum p.1)*Real.exp (-R p.2)) ((law B).prod (law H)) :=
    (integrable_exp_realAbsSum B hB u).mul_prod (integrable_exp_neg_remainder H hH R hR hRb)
  constructor
  · have h:=integral_mono ((hprod (-a)).const_mul (Real.exp (-b))) hi (fun p=>?_)
    · rw [integral_const_mul] at h
      have hp:=integral_prod_mul (μ:=law B) (ν:=law H)
        (fun y : κ→ℂ=>Real.exp (-a*realAbsSum y)) (fun x : ι→ℂ=>Real.exp (-R x))
      rw [hp] at h
      simpa only [B,remainderMass,mul_assoc] using h.trans_eq he.symm
    · have hm : -S (f p)≥-b-a*realAbsSum p.1-R p.2 := by
        have h:= (abs_le.mp (hmove p.2 p.1)).2
        dsimp [f]
        linarith
      calc
        _=Real.exp (-b-a*realAbsSum p.1-R p.2) := by
          rw [←Real.exp_add,←Real.exp_add];congr 1;ring
        _≤_:=Real.exp_le_exp.mpr hm
  · rw [he]
    have h:=integral_mono hi ((hprod a).const_mul (Real.exp b)) (fun p=>?_)
    · rw [integral_const_mul] at h
      have hp:=integral_prod_mul (μ:=law B) (ν:=law H)
        (fun y : κ→ℂ=>Real.exp (a*realAbsSum y)) (fun x : ι→ℂ=>Real.exp (-R x))
      rw [hp] at h
      simpa only [B,remainderMass,mul_assoc] using h
    · have hm : -S (f p)≤b+a*realAbsSum p.1-R p.2 := by
        have h:= (abs_le.mp (hmove p.2 p.1)).1
        dsimp [f]
        linarith
      calc
        _≤Real.exp (b+a*realAbsSum p.1-R p.2):=Real.exp_le_exp.mpr hm
        _=_ := by rw [←Real.exp_add,←Real.exp_add];congr 1;ring

theorem log_remainderMass_comparison (H : Matrix ι ι ℂ) (D : Matrix κ ι ℂ)
    (hH : H.PosDef) (hT : (H-D.conjTranspose*D).PosDef)
    {δ : ℝ} (hδ : 0<δ)
    (hnoise : ∀v,δ*(∑i,‖v i‖^2)≤quadratic (1-D*H⁻¹*D.conjTranspose) v)
    (R S : (ι→ℂ)→ℝ) (hR : Measurable R) (hS : Measurable S)
    {K J a b : ℝ} (hRb : ∀x,|R x|≤K) (hSb : ∀x,|S x|≤J)
    (hmove : ∀x y,|S (x+H⁻¹ *ᵥ (D.conjTranspose*ᵥy))-R x|≤b+a*realAbsSum y) :
    |Real.log (remainderMass (H-D.conjTranspose*D) S)-Real.log (remainderMass H R)|≤
      b+(Fintype.card κ:ℝ)*noisePrice δ a := by
  let B : Matrix κ κ ℂ:=1-D*H⁻¹*D.conjTranspose
  have hB : B.PosDef := by
    have hb:=schur_posDef 1 (-D) H (joint_posDef H D hH hT) hH
    simpa only [Matrix.conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg] using hb
  let M : ℝ:=Real.exp ((Fintype.card κ:ℝ)*noisePrice δ a)
  have hM : 0<M:=by dsimp [M];positivity
  have hQ:=remainderMass_pos H hH R hR hRb
  have hP:=remainderMass_pos _ hT S hS hSb
  obtain ⟨hlo,hhi⟩:=source_noise_remainder_bounds H D hH hT R S hR hS hRb hSb hmove
  have hu : remainderMass (H-D.conjTranspose*D) S≤
      Real.exp b*M*remainderMass H R := by
    apply hhi.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (integral_exp_realAbsSum_le B hB hδ hnoise) (Real.exp_nonneg _)) hQ.le
  have hl : Real.exp (-b)*M⁻¹*remainderMass H R≤remainderMass (H-D.conjTranspose*D) S := by
    apply le_trans _ hlo
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (integral_exp_neg_realAbsSum_lower B hB hδ hnoise)
        (Real.exp_nonneg _)) hQ.le
  have hlogM : Real.log M=(Fintype.card κ:ℝ)*noisePrice δ a := by
    exact Real.log_exp _

  have hlu:=Real.log_le_log hP hu
  have hll:=Real.log_le_log (show 0<Real.exp (-b)*M⁻¹*remainderMass H R from by positivity) hl
  rw [Real.log_mul (by positivity) hQ.ne',Real.log_mul (Real.exp_pos _).ne' hM.ne',Real.log_exp,hlogM] at hlu
  rw [Real.log_mul (by positivity) hQ.ne',Real.log_mul (Real.exp_pos _).ne' (inv_ne_zero hM.ne'),
    Real.log_exp,Real.log_inv,hlogM] at hll
  apply abs_le.mpr
  constructor <;> linarith

private def sourceRoot (C : Matrix κ ι ℂ) (t : ℝ) : Matrix κ ι ℂ :=(Real.sqrt t:ℂ) • C

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
private lemma sourceRoot_gram (C : Matrix κ ι ℂ) {t : ℝ} (ht : 0≤t) :
    (sourceRoot C t).conjTranspose*sourceRoot C t=(t:ℂ) • (C.conjTranspose*C) := by
  unfold sourceRoot
  rw [smul_gram]
  congr 1
  simp only [Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul,Real.mul_self_sqrt ht]

omit [Fintype κ] in
private lemma sourceRoot_noise (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ) {t : ℝ} (ht : 0≤t) :
    1-sourceRoot C t*H⁻¹*(sourceRoot C t).conjTranspose=sourcePrecision H C t := by
  unfold sourceRoot sourcePrecision sourceCovariance
  simp only [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,←Complex.ofReal_mul,Real.mul_self_sqrt ht]

omit [DecidableEq κ] in
private lemma sourceRoot_move (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ) (t : ℝ) (y : κ→ℂ) :
    H⁻¹ *ᵥ ((sourceRoot C t).conjTranspose*ᵥy)=
      (Real.sqrt t:ℂ) • (H⁻¹ *ᵥ (C.conjTranspose*ᵥy)) := by
  simp only [sourceRoot,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mulVec,Matrix.mulVec_smul]

theorem log_source_remainder_comparison (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hC : ∀v,(∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {t : ℝ} (ht : 0≤t) (ht1 : t<1)
    (R S : (ι→ℂ)→ℝ) (hR : Measurable R) (hS : Measurable S)
    {K J a b : ℝ} (hRb : ∀x,|R x|≤K) (hSb : ∀x,|S x|≤J)
    (hmove : ∀x y,|S (x+(Real.sqrt t:ℂ) • (H⁻¹ *ᵥ (C.conjTranspose*ᵥy)))-R x|≤b+a*realAbsSum y) :
    |Real.log (remainderMass (tiltedPrecision H C t) S)-Real.log (remainderMass H R)|≤
      b+(Fintype.card κ:ℝ)*noisePrice (1-t) a := by
  have hT:=tiltedPrecision_posDef H C hH hC ht ht1
  have hTeq : H-(sourceRoot C t).conjTranspose*sourceRoot C t=tiltedPrecision H C t := by
    rw [sourceRoot_gram C ht];rfl
  have h:=log_remainderMass_comparison H (sourceRoot C t) hH (by rwa [hTeq])
    (sub_pos.mpr ht1) (by
      intro v;rw [sourceRoot_noise H C ht]
      exact (sourcePrecision_bounds H C hH hC ht v).1)
    R S hR hS hRb hSb (by simpa only [sourceRoot_move] using hmove)
  rwa [hTeq] at h

def realRemainderMass (H : Matrix ι ι ℂ) (R : (ι→ℝ)→ℝ) : ℝ :=
  ∫x,Real.exp (-R x) ∂realLaw H

lemma realRemainderMass_eq (H : Matrix ι ι ℂ) (hH : H.PosDef)
    (hreal : ∀i j,(H i j).im=0) (R : (ι→ℝ)→ℝ) (hR : Measurable R) :
    realRemainderMass H R=remainderMass H (fun z=>R (fun i=>(z i).re)) := by
  unfold realRemainderMass remainderMass
  rw [←realLaw_eq_map_re H hH hreal]
  exact integral_map (show Measurable (fun z : ι→ℂ=>fun i=>(z i).re) from by fun_prop).aemeasurable hR.neg.exp.aestronglyMeasurable

omit [Fintype ι] [DecidableEq ι] in
private lemma re_mulVec {τ : Type*} [Fintype τ] (A : Matrix ι τ ℂ)
    (hreal : ∀i j,(A i j).im=0) (z : τ→ℂ) (i : ι) :
    ((A*ᵥz) i).re=∑j,(A i j).re*(z j).re := by
  simp only [Matrix.mulVec,dotProduct,Complex.re_sum,Complex.mul_re,hreal,zero_mul,sub_zero]

theorem log_real_source_remainder_comparison (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hHreal : ∀i j,(H i j).im=0) (hCreal : ∀i j,(C i j).im=0)
    (hC : ∀v,(∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {t : ℝ} (ht : 0≤t) (ht1 : t<1)
    (R S : (ι→ℝ)→ℝ) (hR : Measurable R) (hS : Measurable S)
    {K J a b : ℝ} (hRb : ∀x,|R x|≤K) (hSb : ∀x,|S x|≤J)

    (hmove : ∀(x : ι→ℝ) (y : κ→ℝ),
      |S (x+Real.sqrt t • ((H⁻¹*C.conjTranspose).map Complex.re*ᵥy))-R x|≤b+a*(∑i,|y i|)) :
    |Real.log (realRemainderMass (tiltedPrecision H C t) S)-Real.log (realRemainderMass H R)|≤
      b+(Fintype.card κ:ℝ)*noisePrice (1-t) a := by
  have hT:=tiltedPrecision_posDef H C hH hC ht ht1
  have hTr:=tiltedPrecision_real H C t hHreal hCreal
  rw [realRemainderMass_eq _ hT hTr S hS,realRemainderMass_eq H hH hHreal R hR]
  apply log_source_remainder_comparison H C hH hC ht ht1
    (fun z=>R (fun i=>(z i).re)) (fun z=>S (fun i=>(z i).re))
    (hR.comp (by fun_prop)) (hS.comp (by fun_prop))
    (fun z=>hRb _) (fun z=>hSb _)
  intro x y
  have hAr:=real_entries_mul H⁻¹ C.conjTranspose (real_entries_inv H hHreal)
    (real_entries_conjTranspose C hCreal)
  have he : (fun i=>((x+(Real.sqrt t:ℂ) • (H⁻¹ *ᵥ (C.conjTranspose*ᵥy))) i).re)=
      (fun i=>(x i).re)+Real.sqrt t • ((H⁻¹*C.conjTranspose).map Complex.re*ᵥ(fun i=>(y i).re)) := by
    funext i
    rw [Matrix.mulVec_mulVec]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Matrix.mulVec,dotProduct,
      Matrix.map_apply,Complex.re_sum,Complex.mul_re,hAr]
  simpa only [he,realAbsSum] using hmove (fun i=>(x i).re) (fun i=>(y i).re)

omit [DecidableEq κ] in
/-- The bounded nonlinear weight defines a genuine probability measure. -/
theorem nonlinear_real_law_probability (H : Matrix ι ι ℂ) (hH : H.PosDef)
    (hreal : ∀i j,(H i j).im=0) (R : (ι→ℝ)→ℝ) (hR : Measurable R)
    {K : ℝ} (hRb : ∀x,|R x|≤K) :
    IsProbabilityMeasure ((realLaw H).tilted (fun x=>-R x)) := by
  let :=isProbability_realLaw H hH hreal
  apply isProbabilityMeasure_tilted
  have hi:=integrable_exp_neg_remainder H hH (fun z=>R (fun i=>(z i).re))
    (hR.comp (by fun_prop)) (fun z=>hRb _)
  exact (measurePreserving_re H hH hreal).integrable_comp hR.neg.exp.aestronglyMeasurable |>.mp hi


omit [DecidableEq κ] in
lemma source_remainder_integral (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hHreal : ∀i j,(H i j).im=0) (hCreal : ∀i j,(C i j).im=0)
    (t : ℝ) (hT : (tiltedPrecision H C t).PosDef) (m : ι→ℝ) (R : (ι→ℝ)→ℝ) :
    (∫z,Real.exp (t*sourceEnergy C (realEmbed m) (realEmbed z)-R z) ∂realLaw H)=
      Real.exp (minimumShift H C t (realEmbed m))*
        (realPartition (tiltedPrecision H C t)/realPartition H)*
        realRemainderMass (tiltedPrecision H C t)
          (fun z=>R (z+fun i=>(shiftedCenter H C t (realEmbed m) i).re)) := by
  let b : ι→ℝ:=fun i=>(shiftedCenter H C t (realEmbed m) i).re
  have hb : realEmbed b=shiftedCenter H C t (realEmbed m) := by
    funext i
    apply Complex.ext
    · rfl
    · exact (shiftedCenter_real H C t hHreal hCreal m i).symm
  have he (z : ι→ℝ) : realEmbed z-shiftedCenter H C t (realEmbed m)=realEmbed (z-b) := by
    rw [←hb]
    ext i
    simp only [realEmbed,Pi.sub_apply,Complex.ofReal_sub]
  rw [integral_realLaw H hH hHreal]
  have hd (z : ι→ℝ) : realDensity H z*
      Real.exp (t*sourceEnergy C (realEmbed m) (realEmbed z)-R z)=
      Real.exp (minimumShift H C t (realEmbed m))*
        (realDensity (tiltedPrecision H C t) (z-b)*Real.exp (-R z)) := by
    rw [sub_eq_add_neg,Real.exp_add,←mul_assoc]
    change density H (realEmbed z)*Real.exp (t*sourceEnergy C (realEmbed m) (realEmbed z))*_= _
    rw [density_completed_source H C t (realEmbed m) _ hT,he]
    simp only [realDensity]
    ring
  simp_rw [hd]
  rw [integral_const_mul]
  have hshift : (∫z : ι→ℝ,realDensity (tiltedPrecision H C t) (z-b)*Real.exp (-R z))=
      ∫z : ι→ℝ,realDensity (tiltedPrecision H C t) z*Real.exp (-R (z+b)) := by
    have hfun : (fun z : ι→ℝ=>realDensity (tiltedPrecision H C t) (z-b)*Real.exp (-R z))=
        (fun z=>realDensity (tiltedPrecision H C t) z*Real.exp (-R (z+b))) ∘ (fun z=>z-b) := by
      funext z
      simp only [Function.comp_apply,sub_add_cancel]
    rw [hfun]
    simpa only [Function.comp_def] using integral_sub_right_eq_self (μ:=volume)
      (fun z : ι→ℝ=>realDensity (tiltedPrecision H C t) z*Real.exp (-R (z+b))) b
  rw [hshift]
  have hQ:=integral_realLaw (tiltedPrecision H C t) hT (tiltedPrecision_real H C t hHreal hCreal)
    (fun z=>Real.exp (-R (z+b)))
  change realRemainderMass (tiltedPrecision H C t) (fun z=>R (z+b))=_ at hQ
  dsimp only [b] at hQ
  rw [hQ]
  dsimp only [b]
  field_simp [(realPartition_pos _ hT (tiltedPrecision_real H C t hHreal hCreal)).ne',
    (realPartition_pos H hH hHreal).ne']


omit [DecidableEq κ] in
theorem nonlinear_real_source_expectation (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hHreal : ∀i j,(H i j).im=0) (hCreal : ∀i j,(C i j).im=0)
    (t : ℝ) (hT : (tiltedPrecision H C t).PosDef) (m : ι→ℝ) (R : (ι→ℝ)→ℝ) :
    (∫z,Real.exp (t*sourceEnergy C (realEmbed m) (realEmbed z))
      ∂(realLaw H).tilted (fun z=>-R z))=
      Real.exp (minimumShift H C t (realEmbed m))*
        (realPartition (tiltedPrecision H C t)/realPartition H)*
        (realRemainderMass (tiltedPrecision H C t)
          (fun z=>R (z+fun i=>(shiftedCenter H C t (realEmbed m) i).re))/realRemainderMass H R) := by
  rw [integral_exp_tilted]
  have he : (fun z : ι→ℝ=>Real.exp (((fun z=>-R z)+(fun z=>t*sourceEnergy C (realEmbed m) (realEmbed z))) z))=
      (fun z=>Real.exp (t*sourceEnergy C (realEmbed m) (realEmbed z)-R z)) := by
    funext z
    congr 1
    simp only [Pi.add_apply]
    ring
  rw [he,source_remainder_integral H C hH hHreal hCreal t hT m R]
  change (_*_*_)/realRemainderMass H R=_
  ring

theorem log_nonlinear_real_source_comparison (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hHreal : ∀i j,(H i j).im=0) (hCreal : ∀i j,(C i j).im=0)
    (hC : ∀v,(∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) (m : ι→ℝ)
    (R : (ι→ℝ)→ℝ) (hR : Measurable R) {K a b : ℝ} (hRb : ∀x,|R x|≤K)
    (hmove : ∀(x : ι→ℝ) (y : κ→ℝ),
      |R (x+Real.sqrt t • ((H⁻¹*C.conjTranspose).map Complex.re*ᵥy)+
        fun i=>(shiftedCenter H C t (realEmbed m) i).re)-R x|≤b+a*(∑i,|y i|)) :
    |Real.log (∫z,Real.exp (t*sourceEnergy C (realEmbed m) (realEmbed z))
      ∂(realLaw H).tilted (fun z=>-R z))-
      minimumShift H C t (realEmbed m)-Real.log (realPartition (tiltedPrecision H C t)/realPartition H)|≤
      b+(Fintype.card κ:ℝ)*noisePrice (1-t) a := by
  let T:=tiltedPrecision H C t
  have hT:=tiltedPrecision_posDef H C hH hC ht ht1
  have hTr:=tiltedPrecision_real H C t hHreal hCreal
  let d : ι→ℝ:=fun i=>(shiftedCenter H C t (realEmbed m) i).re
  let S : (ι→ℝ)→ℝ:=fun z=>R (z+d)
  have hS : Measurable S:=hR.comp (measurable_id.add measurable_const)
  have hSr : ∀x,|S x|≤K:=fun x=>hRb _
  have hMR : 0<realRemainderMass H R := by
    rw [realRemainderMass_eq H hH hHreal R hR]
    exact remainderMass_pos H hH _ (hR.comp (by fun_prop)) (fun z=>hRb _)
  have hMS : 0<realRemainderMass T S := by
    rw [realRemainderMass_eq T hT hTr S hS]
    exact remainderMass_pos T hT _ (hS.comp (by fun_prop)) (fun z=>hSr _)
  have hZ : 0<realPartition T/realPartition H :=
    div_pos (realPartition_pos T hT hTr) (realPartition_pos H hH hHreal)
  have he:=nonlinear_real_source_expectation H C hH hHreal hCreal t hT m R
  change _=Real.exp (minimumShift H C t (realEmbed m))*(realPartition T/realPartition H)*
    (realRemainderMass T S/realRemainderMass H R) at he
  rw [he,Real.log_mul (mul_pos (Real.exp_pos _) hZ).ne' (div_pos hMS hMR).ne',
    Real.log_mul (Real.exp_pos _).ne' hZ.ne',Real.log_exp,Real.log_div hMS.ne' hMR.ne']
  have h:=log_real_source_remainder_comparison H C hH hHreal hCreal hC ht ht1 R S hR hS hRb hSr hmove
  convert h using 1
  congr 1
  ring

theorem log_nonlinear_real_source_of_lipschitz (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hHreal : ∀i j,(H i j).im=0) (hCreal : ∀i j,(C i j).im=0)
    (hC : ∀v,(∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) (m : ι→ℝ)
    (R : (ι→ℝ)→ℝ) (hR : Measurable R) {K a : ℝ} (hRb : ∀x,|R x|≤K)
    (L : ι→ℝ) (hL : ∀i,0≤L i) (hlip : ∀x y,|R x-R y|≤weightedDistance L x y)
    (hcol : ∀j,∑i,L i*|((H⁻¹*C.conjTranspose) i j).re|≤a) :
    |Real.log (∫z,Real.exp (t*sourceEnergy C (realEmbed m) (realEmbed z))
      ∂(realLaw H).tilted (fun z=>-R z))-
      minimumShift H C t (realEmbed m)-Real.log (realPartition (tiltedPrecision H C t)/realPartition H)|≤
      (∑i,L i*|(shiftedCenter H C t (realEmbed m) i).re|)+
      (Fintype.card κ:ℝ)*noisePrice (1-t) (Real.sqrt t*a) := by
  have hmove (x : ι→ℝ) (y : κ→ℝ) :
      |R (x+Real.sqrt t • ((H⁻¹*C.conjTranspose).map Complex.re*ᵥy)+
        fun i=>(shiftedCenter H C t (realEmbed m) i).re)-R x|≤
      (∑i,L i*|(shiftedCenter H C t (realEmbed m) i).re|)+
        (Real.sqrt t*a)*(∑i,|y i|) := by
    let A : Matrix ι κ ℝ:=(H⁻¹*C.conjTranspose).map Complex.re
    let v:=Real.sqrt t • (A*ᵥy)
    let d : ι→ℝ:=fun i=>(shiftedCenter H C t (realEmbed m) i).re
    calc
      _=|R (x+v+d)-R (x+v)+(R (x+v)-R x)| := by dsimp [v,A,d];congr 1;ring
      _≤|R (x+v+d)-R (x+v)|+|R (x+v)-R x|:=abs_add_le _ _
      _≤(∑i,L i*|d i|)+(Real.sqrt t*a)*(∑i,|y i|) := by
        apply add_le_add (le_trans (hlip (x+v+d) (x+v)) (le_of_eq (by
          simp only [weightedDistance,Pi.add_apply,add_sub_cancel_left,Real.norm_eq_abs,d])))
        have h:=matrix_increment_le R L hL hlip
          (Real.sqrt t • A) (a:=Real.sqrt t*a) (fun j=>?_) x y
        · simpa only [Matrix.smul_mulVec,v] using h
        · simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg t)]
          calc
            _=Real.sqrt t*(∑i,L i*|A i j|) := by rw [mul_sum];apply sum_congr rfl;intro i _;ring
            _≤_:=mul_le_mul_of_nonneg_left (hcol j) (Real.sqrt_nonneg _)
  have h:=log_nonlinear_real_source_comparison H C hH hHreal hCreal hC ht ht1 m R
    hR hRb hmove
  exact h

theorem log_nonlinear_real_source_of_gradient (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hHreal : ∀i j,(H i j).im=0) (hCreal : ∀i j,(C i j).im=0)
    (hC : ∀v,(∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) (m : ι→ℝ)
    (R : (ι→ℝ)→ℝ) (hR : Differentiable ℝ R) {K a : ℝ} (hRb : ∀x,|R x|≤K)
    (L : ι→ℝ) (hL : ∀i,0≤L i) (hgrad : ∀x i,|fderiv ℝ R x (Pi.single i 1)|≤L i)
    (hcol : ∀j,∑i,L i*|((H⁻¹*C.conjTranspose) i j).re|≤a) :
    |Real.log (∫z,Real.exp (t*sourceEnergy C (realEmbed m) (realEmbed z))
      ∂(realLaw H).tilted (fun z=>-R z))-
      minimumShift H C t (realEmbed m)-Real.log (realPartition (tiltedPrecision H C t)/realPartition H)|≤
      (∑i,L i*|(shiftedCenter H C t (realEmbed m) i).re|)+
      (Fintype.card κ:ℝ)*noisePrice (1-t) (Real.sqrt t*a) := by
  apply log_nonlinear_real_source_of_lipschitz H C hH hHreal hCreal hC ht ht1 m R
    hR.continuous.measurable hRb L hL _ hcol
  intro x y
  have h:=coordinate_lipschitz R hR L hgrad y (x-y)
  simpa only [add_sub_cancel,weightedDistance,Pi.sub_apply,Real.norm_eq_abs] using h

/-- Difference of the actual perturbed quadratic infima. Additive vacuum
constants cancel. This is not a replacement by the Gaussian minimum. -/
def realMinimumShift (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ) (t : ℝ) (m : ι→ℝ)
    (R : (ι→ℝ)→ℝ) : ℝ:=
  sInf (Set.range (fun x : ι→ℝ=>quadratic H (realEmbed x)/2+R x))-
    sInf (Set.range (fun x : ι→ℝ=>quadratic H (realEmbed x)/2-
      t*sourceEnergy C (realEmbed m) (realEmbed x)+R x))

omit [DecidableEq κ] in
/-- Translate every trial point by the exact Gaussian source center.
The sourced quadratic decreases, while the nonlinear cost is charged only
for this displacement. No convexity of the nonlinear cost is required. -/
lemma realMinimumShift_ge_gaussian_of_translate (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hHreal : ∀i j,(H i j).im=0) (hCreal : ∀i j,(C i j).im=0)
    {t : ℝ} (ht : 0≤t) (m : ι→ℝ) (hT : (tiltedPrecision H C t).PosDef)
    (R : (ι→ℝ)→ℝ) {K b : ℝ} (hRb : ∀x,|R x|≤K)
    (hmove : ∀x,R (x+fun i=>(shiftedCenter H C t (realEmbed m) i).re)≤R x+b) :
    minimumShift H C t (realEmbed m)-b≤realMinimumShift H C t m R := by
  let f (x : ι→ℝ):=quadratic H (realEmbed x)/2+R x
  let g (x : ι→ℝ):=quadratic H (realEmbed x)/2-t*sourceEnergy C (realEmbed m) (realEmbed x)+R x
  let d : ι→ℝ:=fun i=>(shiftedCenter H C t (realEmbed m) i).re
  have hd : realEmbed d=shiftedCenter H C t (realEmbed m):=by
    ext i
    apply Complex.ext
    · rfl
    · exact (shiftedCenter_real H C t hHreal hCreal m i).symm
  have hbg : BddBelow (Set.range g):=by
    refine ⟨-minimumShift H C t (realEmbed m)-K,?_⟩
    rintro y ⟨x,rfl⟩
    have hq:=source_potential_lower H C t (realEmbed m) (realEmbed x) hT
    have hr : -K≤R x:=(abs_le.mp (hRb x)).1
    dsimp only [g]
    linarith only [hq,hr]
  have hpoint (x : ι→ℝ) : g (x+d)≤f x-minimumShift H C t (realEmbed m)+b:=by
    have he : realEmbed (x+d)-shiftedCenter H C t (realEmbed m)=realEmbed x:=by
      rw [←hd]
      ext i
      simp only [realEmbed,Pi.add_apply,Pi.sub_apply,Complex.ofReal_add,add_sub_cancel_right]
    have hc:=complete_source H C t (realEmbed m) (realEmbed (x+d)) hT
    rw [he] at hc
    have hq : quadratic (tiltedPrecision H C t) (realEmbed x)≤quadratic H (realEmbed x):=by
      rw [tiltedPrecision_quadratic]
      exact sub_le_self _ (mul_nonneg ht (sum_nonneg (fun i _=>sq_nonneg _)))
    have hr:=hmove x
    change R (x+d)≤R x+b at hr
    dsimp only [f,g]
    linarith only [hc,hq,hr]
  have hlower : sInf (Set.range g)+minimumShift H C t (realEmbed m)-b≤sInf (Set.range f):=by
    apply le_csInf (Set.range_nonempty f)
    rintro y ⟨x,rfl⟩
    have hh:=csInf_le hbg (Set.mem_range_self (x+d))
    have hp:=hpoint x
    linarith only [hh,hp]
  change minimumShift H C t (realEmbed m)-b≤sInf (Set.range f)-sInf (Set.range g)
  linarith only [hlower]

omit [DecidableEq κ] in
lemma realMinimumShift_ge_gaussian_of_lipschitz (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hHreal : ∀i j,(H i j).im=0) (hCreal : ∀i j,(C i j).im=0)
    {t : ℝ} (ht : 0≤t) (m : ι→ℝ) (hT : (tiltedPrecision H C t).PosDef)
    (R : (ι→ℝ)→ℝ) {K : ℝ} (hRb : ∀x,|R x|≤K)
    (L : ι→ℝ) (hlip : ∀x y,|R x-R y|≤weightedDistance L x y) :
    minimumShift H C t (realEmbed m)-(∑i,L i*|(shiftedCenter H C t (realEmbed m) i).re|)≤
      realMinimumShift H C t m R := by
  apply realMinimumShift_ge_gaussian_of_translate H C hHreal hCreal ht m hT R hRb
  intro x
  have hh:=(le_abs_self _).trans (hlip (x+fun i=>(shiftedCenter H C t (realEmbed m) i).re) x)
  simp only [weightedDistance,Pi.add_apply,add_sub_cancel_left,Real.norm_eq_abs] at hh
  linarith only [hh]

/-- Local source entropy relative to the perturbed potential's own infimum
shift. The general-mean displacement is paid twice; no extensive value
bound enters the price. -/
theorem log_nonlinear_real_source_at_minimum (H : Matrix ι ι ℂ) (C : Matrix κ ι ℂ)
    (hH : H.PosDef) (hHreal : ∀i j,(H i j).im=0) (hCreal : ∀i j,(C i j).im=0)
    (hC : ∀v,(∑i,‖(C*ᵥv) i‖^2)≤quadratic H v)
    {t : ℝ} (ht : 0≤t) (ht1 : t<1) (m : ι→ℝ)
    (R : (ι→ℝ)→ℝ) (hR : Measurable R) {K a : ℝ} (hRb : ∀x,|R x|≤K)
    (L : ι→ℝ) (hL : ∀i,0≤L i) (hlip : ∀x y,|R x-R y|≤weightedDistance L x y)
    (hcol : ∀j,∑i,L i*|((H⁻¹*C.conjTranspose) i j).re|≤a) :
    Real.log (∫z,Real.exp (t*sourceEnergy C (realEmbed m) (realEmbed z))
      ∂(realLaw H).tilted (fun z=>-R z))-realMinimumShift H C t m R≤
      Real.log (realPartition (tiltedPrecision H C t)/realPartition H)+
      2*(∑i,L i*|(shiftedCenter H C t (realEmbed m) i).re|)+
      (Fintype.card κ:ℝ)*noisePrice (1-t) (Real.sqrt t*a) := by
  have hg:=log_nonlinear_real_source_of_lipschitz H C hH hHreal hCreal hC ht ht1 m R hR hRb L hL hlip hcol
  have hm:=realMinimumShift_ge_gaussian_of_lipschitz H C hHreal hCreal ht m
    (tiltedPrecision_posDef H C hH hC ht ht1) R hRb L hlip
  have hh:=(abs_le.mp hg).2
  linarith only [hh,hm]

end Mettapedia.ProbabilityTheory.GaussianNonlinearSources
