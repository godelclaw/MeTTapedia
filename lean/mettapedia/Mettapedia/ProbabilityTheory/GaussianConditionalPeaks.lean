/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.GaussianRealRows

/-!
# Conditional peak moments of a real Gaussian

For a joint quadratic form in an integrated block and a varied block,
average the attained gain from optimizing the varied block under the
Gaussian law with that block pinned at zero. The result is a square-root
determinant ratio in the varied coordinates. In particular a uniform Schur
lower bound and a direct counting upper bound pay only the cardinality
of the varied block. A symmetric set also gives a lower bound for its
translate under the same Gaussian, with only the energy of the shift.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section

open Finset Matrix MeasureTheory
open scoped Classical ComplexOrder Matrix

namespace Mettapedia.ProbabilityTheory.GaussianConditionalPeaks

open GaussianMatrixIntegral GaussianQuadraticElimination GaussianQuadraticMoments
open GaussianQuadraticSources GaussianSchurComplement

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Log density at the optimized varied block, relative to the zero trial,
at unit inverse temperature. -/
def logPeakGain (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (D : Matrix κ κ ℂ)
    (x : ι → ℝ) : ℝ :=
  sSup (Set.range fun y : κ → ℝ =>
    (quadratic A (realEmbed x) -
      quadratic (Matrix.fromBlocks A B B.conjTranspose D) (realEmbed (Sum.elim x y)))/2)

omit [DecidableEq ι] in
lemma logPeakGain_eq (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (D : Matrix κ κ ℂ)
    (hD : D.PosDef) (hB : ∀ i j, (B i j).im = 0) (hDr : ∀ i j, (D i j).im = 0)
    (x : ι → ℝ) :
    logPeakGain A B D x =
      (quadratic A (realEmbed x) - quadratic (A-B*D⁻¹*B.conjTranspose) (realEmbed x))/2 := by
  let z := D⁻¹ *ᵥ (B.conjTranspose *ᵥ realEmbed x)
  have hz : ∀ i, (z i).im = 0 :=
    mulVec_im_zero _ (real_entries_inv D hDr) _
      (mulVec_im_zero _ (real_entries_conjTranspose B hB) _ (by simp [realEmbed]))
  let y₀ : κ → ℝ := fun i => -(z i).re
  have hy₀ : realEmbed y₀ = -z := by
    funext i
    apply Complex.ext
    · simp [realEmbed, y₀]
    · simp [realEmbed, hz]
  have he (y : κ → ℝ) : realEmbed (Sum.elim x y) = Sum.elim (realEmbed x) (realEmbed y) := by
    funext i
    cases i <;> rfl
  have hq (y : κ → ℝ) :=
    quadratic_schur_split A B D hD (realEmbed x) (realEmbed y)
  have hmax (y : κ → ℝ) :
      (quadratic A (realEmbed x) -
        quadratic (Matrix.fromBlocks A B B.conjTranspose D) (realEmbed (Sum.elim x y)))/2 ≤
      (quadratic A (realEmbed x) - quadratic (A-B*D⁻¹*B.conjTranspose) (realEmbed x))/2 := by
    rw [he, hq]
    have hp := (Complex.nonneg_iff.mp (hD.posSemidef.dotProduct_mulVec_nonneg
      (realEmbed y+z))).1
    change 0 ≤ quadratic D (realEmbed y+z) at hp
    change (_ - (_ + quadratic D (realEmbed y+z)))/2 ≤ _
    linarith only [hp]
  unfold logPeakGain
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨y,rfl⟩
    exact hmax y
  · have heq :
        (quadratic A (realEmbed x) -
          quadratic (Matrix.fromBlocks A B B.conjTranspose D) (realEmbed (Sum.elim x y₀)))/2 =
        (quadratic A (realEmbed x) - quadratic (A-B*D⁻¹*B.conjTranspose) (realEmbed x))/2 := by
      rw [he, hq, hy₀]
      change (_ - (_ + quadratic D (-z+z)))/2 = _
      simp [quadratic]
    have hb : BddAbove (Set.range fun y : κ → ℝ =>
        (quadratic A (realEmbed x) -
          quadratic (Matrix.fromBlocks A B B.conjTranspose D) (realEmbed (Sum.elim x y)))/2) := by
      refine ⟨(quadratic A (realEmbed x) -
        quadratic (A-B*D⁻¹*B.conjTranspose) (realEmbed x))/2, ?_⟩
      rintro _ ⟨y,rfl⟩
      exact hmax y
    rw [←heq]
    exact le_csSup hb ⟨y₀,rfl⟩

omit [DecidableEq ι] [DecidableEq κ] in
lemma swapped_quadratic (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (D : Matrix κ κ ℂ)
    (x : ι → ℂ) (y : κ → ℂ) :
    quadratic (Matrix.fromBlocks D B.conjTranspose B A) (Sum.elim y x) =
      quadratic (Matrix.fromBlocks A B B.conjTranspose D) (Sum.elim x y) := by
  have hs := quadratic_fromBlocks D B.conjTranspose A y x
  rw [Matrix.conjTranspose_conjTranspose] at hs
  rw [hs,quadratic_fromBlocks]
  have h := congrArg Complex.re (adjoint_dot B y x)
  rw [←h, real_dot_symm (B *ᵥ y) x]
  ring

omit [DecidableEq κ] in
lemma currentSchur_lower (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (D : Matrix κ κ ℂ)
    (hA : A.PosDef) {γ : ℝ}
    (hlower : ∀ (x : ι → ℂ) (y : κ → ℂ),
      γ*(∑ i, ‖y i‖^2) ≤ quadratic (Matrix.fromBlocks A B B.conjTranspose D) (Sum.elim x y))
    (y : κ → ℂ) :
    γ*(∑ i, ‖y i‖^2) ≤ quadratic (D-B.conjTranspose*A⁻¹*B) y := by
  let x := -(A⁻¹ *ᵥ (B *ᵥ y))
  refine (hlower x y).trans_eq ?_
  rw [←swapped_quadratic]
  have hs := quadratic_schur_split D B.conjTranspose A hA y x
  rw [Matrix.conjTranspose_conjTranspose] at hs
  rw [hs]
  simp [x, quadratic]

omit [DecidableEq ι] [DecidableEq κ] in
lemma joint_posDef (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (D : Matrix κ κ ℂ)
    (hA : A.PosDef) (hD : D.IsHermitian) {γ : ℝ} (hγ : 0 < γ)
    (hlower : ∀ (x : ι → ℂ) (y : κ → ℂ),
      γ*(∑ i, ‖y i‖^2) ≤ quadratic (Matrix.fromBlocks A B B.conjTranspose D) (Sum.elim x y)) :
    (Matrix.fromBlocks A B B.conjTranspose D).PosDef := by
  have hH := hA.isHermitian.fromBlocks (B:=B) rfl hD
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨hH, fun v hv => ?_⟩
  let x := v ∘ Sum.inl
  let y := v ∘ Sum.inr
  have hvxy : Sum.elim x y = v := by
    funext i
    cases i <;> rfl
  have hq : 0 < quadratic (Matrix.fromBlocks A B B.conjTranspose D) v := by
    by_cases hy : y = 0
    · have hx : x ≠ 0 := fun h => hv (by rw [←hvxy,h,hy]; ext i; cases i <;> rfl)
      have hax := (Complex.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hx)).1
      rw [←hvxy,hy,quadratic_fromBlocks]
      simpa [quadratic] using hax
    · have hyi : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy
      obtain ⟨i,hi⟩ := hyi
      have hmass : 0 < ∑ i, ‖y i‖^2 := sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, by positivity⟩
      rw [←hvxy]
      exact (mul_pos hγ hmass).trans_le (hlower x y)
  exact Complex.pos_iff.mpr ⟨hq,(quadratic_im_zero _ hH v).symm⟩

private lemma log_realPartition_ratio (A R : Matrix ι ι ℂ) (hA : A.PosDef) (hR : R.PosDef)
    (hAr : ∀ i j, (A i j).im = 0) (hRr : ∀ i j, (R i j).im = 0) {β : ℝ} (hβ : 0 < β) :
    2*Real.log (realPartition (β • R)/realPartition (β • A)) =
      Real.log A.det.re-Real.log R.det.re := by
  have hr := real_entries_real_smul R hRr β
  have ha := real_entries_real_smul A hAr β
  have hrp := realPartition_pos _ (hR.smul hβ) hr
  have hap := realPartition_pos _ (hA.smul hβ) ha
  have he := congrArg Real.log (partition_smul_ratio R A hR hA hβ)
  rw [partition_real_split _ hr, partition_real_split _ ha,
    Real.log_div (mul_ne_zero hrp.ne' hrp.ne') (mul_ne_zero hap.ne' hap.ne'),
    Real.log_mul hrp.ne' hrp.ne', Real.log_mul hap.ne' hap.ne',
    Real.log_div (Complex.pos_iff.mp hA.det_pos).1.ne'
      (Complex.pos_iff.mp hR.det_pos).1.ne'] at he
  rw [Real.log_div hrp.ne' hap.ne']
  linarith only [he]

omit [Fintype ι] [DecidableEq ι] in
private lemma olderSchur_real (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (D : Matrix κ κ ℂ)
    (hAr : ∀ i j, (A i j).im = 0) (hB : ∀ i j, (B i j).im = 0)
    (hDr : ∀ i j, (D i j).im = 0) :
    ∀ i j, ((A-B*D⁻¹*B.conjTranspose) i j).im = 0 := by
  intro i j
  simp only [Matrix.sub_apply, Complex.sub_im, hAr,
    real_entries_mul _ _ (real_entries_mul B _ hB (real_entries_inv D hDr))
      (real_entries_conjTranspose B hB), sub_zero]

/-- The attained conditional gain changes the older precision to its Schur precision. -/
lemma integral_realLaw_peak_gain (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (D : Matrix κ κ ℂ)
    (hA : A.PosDef) (hD : D.PosDef) (hAr : ∀ i j, (A i j).im = 0)
    (hB : ∀ i j, (B i j).im = 0) (hDr : ∀ i j, (D i j).im = 0)
    (hP : (A-B*D⁻¹*B.conjTranspose).PosDef) {β : ℝ} (hβ : 0 < β) (f : (ι → ℝ) → ℝ) :
    let P := A-B*D⁻¹*B.conjTranspose
    (∫ x, Real.exp (β*logPeakGain A B D x)*f x ∂realLaw (β • A)) =
      (realPartition (β • P)/realPartition (β • A))*(∫ x, f x ∂realLaw (β • P)) := by
  intro P
  have hPβ := hP.smul hβ
  have hPβr := real_entries_real_smul P (olderSchur_real A B D hAr hB hDr) β
  rw [integral_realLaw _ (hA.smul hβ) (real_entries_real_smul A hAr β),
    integral_realLaw _ hPβ hPβr]
  have hweight (x : ι → ℝ) :
      realDensity (β • A) x*(Real.exp (β*logPeakGain A B D x)*f x) =
        realDensity (β • P) x*f x := by
    rw [←mul_assoc]
    congr 1
    rw [logPeakGain_eq A B D hD hB hDr]
    change Real.exp (-quadratic (β • A) (realEmbed x)/2)*_ =
      Real.exp (-quadratic (β • P) (realEmbed x)/2)
    rw [←Real.exp_add, quadratic_real_scale, quadratic_real_scale]
    congr 1
    change -(β*quadratic A (realEmbed x))/2+β*((quadratic A (realEmbed x)-
      quadratic P (realEmbed x))/2)=-(β*quadratic P (realEmbed x))/2
    ring
  simp only [hweight]
  have hp : 0 < realPartition (β • P) := realPartition_pos _ hPβ hPβr
  dsimp only [P] at hp ⊢
  field_simp [hp.ne']

/-- Averaging a conditional peak uses the exact determinant ratio on the
varied block, with an upper bound paid per varied coordinate. The input
lower estimate applies to the complete joint form before elimination. -/
theorem log_average_peak_le (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (D : Matrix κ κ ℂ)
    (hA : A.PosDef) (hD : D.PosDef)
    (hAr : ∀ i j, (A i j).im = 0) (hB : ∀ i j, (B i j).im = 0)
    (hDr : ∀ i j, (D i j).im = 0)
    {γ C β : ℝ} (hγ : 0 < γ) (hC : 0 < C) (hβ : 0 < β)
    (hlower : ∀ (x : ι → ℂ) (y : κ → ℂ),
      γ*(∑ i, ‖y i‖^2) ≤ quadratic (Matrix.fromBlocks A B B.conjTranspose D) (Sum.elim x y))
    (hupper : ∀ y : κ → ℂ, quadratic D y ≤ C*(∑i, ‖y i‖^2)) :
    let I := ∫ x, Real.exp (β*logPeakGain A B D x) ∂realLaw (β • A)
    0 < I ∧
    2*Real.log I = Real.log D.det.re - Real.log (D-B.conjTranspose*A⁻¹*B).det.re ∧
    Real.log I ≤ (Fintype.card κ:ℝ)/2*Real.log (C/γ) := by
  let R := A-B*D⁻¹*B.conjTranspose
  let S := D-B.conjTranspose*A⁻¹*B
  have hM := joint_posDef A B D hA hD.isHermitian hγ hlower
  have hR : R.PosDef := schur_posDef A B D hM hD
  have hRr : ∀ i j, (R i j).im = 0 := olderSchur_real A B D hAr hB hDr
  have hSlo := currentSchur_lower A B D hA hlower
  have hDl (y : κ → ℂ) : γ*(∑i, ‖y i‖^2) ≤ quadratic D y := by
    have h := hlower 0 y
    rw [quadratic_fromBlocks] at h
    simpa [quadratic] using h
  have hSu (y : κ → ℂ) : quadratic S y ≤ C*(∑i,‖y i‖^2) := by
    have hn := sourceCovariance_nonneg A B.conjTranspose hA y
    simp only [sourceCovariance,Matrix.conjTranspose_conjTranspose] at hn
    change quadratic (D-B.conjTranspose*A⁻¹*B) y ≤ _
    simp only [quadratic,Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re] at hn ⊢
    have hu := hupper y
    unfold quadratic at hu
    linarith only [hn,hu]
  have hS : S.PosDef :=
    posDef_of_lower _ (hD.isHermitian.sub (by
      simpa [sourceCovariance] using sourceCovariance_isHermitian A B.conjTranspose hA.isHermitian))
      hγ hSlo
  have hdet : A.det.re*S.det.re = D.det.re*R.det.re := by
    have ha : (Matrix.fromBlocks A B B.conjTranspose D).det = A.det*S.det := by
      let _ := hA.isUnit.invertible
      simpa only [S, Matrix.invOf_eq_nonsing_inv] using
        (Matrix.det_fromBlocks₁₁ A B B.conjTranspose D)
    have hd := det_fromBlocks_inv A B D hD
    have he := congrArg Complex.re (ha.symm.trans hd)
    simpa only [Complex.mul_re,(Complex.pos_iff.mp hA.det_pos).2.symm,
      (Complex.pos_iff.mp hD.det_pos).2.symm,zero_mul,sub_zero,R] using he
  have hlogs := congrArg Real.log hdet
  rw [Real.log_mul (Complex.pos_iff.mp hA.det_pos).1.ne' (Complex.pos_iff.mp hS.det_pos).1.ne',
    Real.log_mul (Complex.pos_iff.mp hD.det_pos).1.ne' (Complex.pos_iff.mp hR.det_pos).1.ne'] at hlogs
  have hI :
      (∫ x, Real.exp (β*logPeakGain A B D x) ∂realLaw (β • A)) =
        realPartition (β • R)/realPartition (β • A) := by
    have hreal := real_entries_real_smul R hRr β
    have hOne : (∫ _ : ι → ℝ, (1:ℝ) ∂realLaw (β • R))=1 := by
      rw [integral_realLaw _ (hR.smul hβ) hreal]
      simp only [mul_one]
      exact div_self (realPartition_pos _ (hR.smul hβ) hreal).ne'
    have he := integral_realLaw_peak_gain A B D hA hD hAr hB hDr hR hβ (fun _ => 1)
    change (∫ x, Real.exp (β*logPeakGain A B D x)*1 ∂realLaw (β • A)) =
      (realPartition (β • R)/realPartition (β • A))*(∫ _ : ι → ℝ, (1:ℝ) ∂realLaw (β • R)) at he
    simpa only [mul_one,hOne] using he
  dsimp only
  rw [hI]
  have he := log_realPartition_ratio A R hA hR hAr hRr hβ
  refine ⟨div_pos (realPartition_pos _ (hR.smul hβ) (real_entries_real_smul R hRr β))
    (realPartition_pos _ (hA.smul hβ) (real_entries_real_smul A hAr β)), ?_, ?_⟩
  · linarith only [he,hlogs]
  have hd := FiniteRangeLogDet.eigenvalues_bounds D hD.isHermitian hDl hupper
  have hs := FiniteRangeLogDet.eigenvalues_bounds S hS.isHermitian hSlo hSu
  have hdu : Real.log D.det.re ≤ (Fintype.card κ:ℝ)*Real.log C := by
    rw [FiniteRangeLogDet.logdet_eq D hD]
    calc
      _ ≤ ∑ _i : κ, Real.log C := sum_le_sum
        (fun i _ => Real.log_le_log (hD.eigenvalues_pos i) (hd i).2)
      _ = _ := by simp
  have hsl : (Fintype.card κ:ℝ)*Real.log γ ≤ Real.log S.det.re := by
    rw [FiniteRangeLogDet.logdet_eq S hS]
    calc
      _ = ∑ _i : κ, Real.log γ := by simp
      _ ≤ _ := sum_le_sum (fun i _ => Real.log_le_log hγ (hs i).1)
  rw [Real.log_div hC.ne' hγ.ne']
  linarith only [he,hlogs,hdu,hsl]

section OlderSource

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The pointwise optimization at a fixed older variable depends on the
mixed and varied blocks only. -/
lemma logPeakGain_congr_old (A A' : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (D : Matrix κ κ ℂ) (x : ι → ℝ) :
    logPeakGain A B D x = logPeakGain A' B D x := by
  have he (y : κ → ℝ) : realEmbed (Sum.elim x y) = Sum.elim (realEmbed x) (realEmbed y) := by
    funext i
    cases i <;> rfl
  unfold logPeakGain
  congr 1
  apply congrArg Set.range
  funext y
  rw [he,quadratic_fromBlocks,quadratic_fromBlocks]
  ring

omit [DecidableEq ρ] in
/-- Inserting an older quadratic source changes its normalized law and
retains the exact ratio of the two older partition constants. -/
theorem integral_realLaw_older_tilt (A : Matrix ι ι ℂ) (R : Matrix ρ ι ℂ)
    (hA : A.PosDef) (hAr : ∀ i j, (A i j).im = 0) (hRr : ∀ i j, (R i j).im = 0)
    (r : ℝ) (hA' : (tiltedPrecision A R r).PosDef) {β : ℝ} (hβ : 0 < β)
    (f : (ι → ℝ) → ℝ) :
    (∫ x, Real.exp ((β*r/2)*(∑ i, ‖(R *ᵥ realEmbed x) i‖^2))*f x ∂realLaw (β • A)) =
      (realPartition (β • tiltedPrecision A R r)/realPartition (β • A))*
        (∫ x, f x ∂realLaw (β • tiltedPrecision A R r)) := by
  let A' := tiltedPrecision A R r
  have hAβ := hA.smul hβ
  have hA'β := hA'.smul hβ
  have hr := real_entries_real_smul A hAr β
  have hr' := real_entries_real_smul A' (tiltedPrecision_real A R r hAr hRr) β
  have hp' := realPartition_pos _ hA'β hr'
  rw [integral_realLaw _ hAβ hr,integral_realLaw _ hA'β hr']
  have hweight (x : ι → ℝ) :
      realDensity (β • A) x*(Real.exp ((β*r/2)*(∑ i, ‖(R *ᵥ realEmbed x) i‖^2))*f x) =
        realDensity (β • A') x*f x := by
    rw [←mul_assoc]
    congr 1
    change Real.exp (-quadratic (β • A) (realEmbed x)/2)*_ =
      Real.exp (-quadratic (β • A') (realEmbed x)/2)
    rw [←Real.exp_add,quadratic_real_scale,quadratic_real_scale,tiltedPrecision_quadratic]
    congr 1
    ring
  simp only [hweight]
  field_simp [hp'.ne']
  rfl

omit [DecidableEq ρ] in
/-- The older marked peak has one exact determinant ratio for the older
source and a second ratio in the varied coordinates. -/
theorem log_average_marked_peak_le (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (D : Matrix κ κ ℂ) (R : Matrix ρ ι ℂ) (hA : A.PosDef) (hD : D.PosDef)
    (hAr : ∀ i j, (A i j).im = 0) (hB : ∀ i j, (B i j).im = 0)
    (hDr : ∀ i j, (D i j).im = 0) (hRr : ∀ i j, (R i j).im = 0)
    (hR : ∀ x : ι → ℂ, (∑ i, ‖(R *ᵥ x) i‖^2) ≤ quadratic A x)
    {γ C β r : ℝ} (hγ : 0 < γ) (hC : 0 < C) (hβ : 0 < β) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hlower : ∀ (x : ι → ℂ) (y : κ → ℂ), γ*(∑ i, ‖y i‖^2) ≤
      quadratic (Matrix.fromBlocks (tiltedPrecision A R r) B B.conjTranspose D) (Sum.elim x y))
    (hupper : ∀ y : κ → ℂ, quadratic D y ≤ C*(∑ i, ‖y i‖^2)) :
    let A' := tiltedPrecision A R r
    let I := ∫ x, Real.exp (β*logPeakGain A B D x + (β*r/2)*(∑ i, ‖(R *ᵥ realEmbed x) i‖^2))
      ∂realLaw (β • A)
    0 < I ∧
    2*Real.log I = Real.log A.det.re - Real.log A'.det.re +
      (Real.log D.det.re - Real.log (D-B.conjTranspose*A'⁻¹*B).det.re) ∧
    Real.log I ≤ (Fintype.card κ:ℝ)/2*Real.log (C/γ) -
      (Fintype.card ρ:ℝ)/2*Real.log (1-r) := by
  intro A' I
  have hA' : A'.PosDef := tiltedPrecision_posDef A R hA hR hr hr₁
  have hA'r : ∀ i j, (A' i j).im = 0 := tiltedPrecision_real A R r hAr hRr
  let J := ∫ x, Real.exp (β*logPeakGain A' B D x) ∂realLaw (β • A')
  let Z := realPartition (β • A') / realPartition (β • A)
  have hJ := log_average_peak_le A' B D hA' hD hA'r hB hDr hγ hC hβ hlower hupper
  change 0 < J ∧ _ at hJ
  have hZ : 0 < Z := div_pos
    (realPartition_pos _ (hA'.smul hβ) (real_entries_real_smul A' hA'r β))
    (realPartition_pos _ (hA.smul hβ) (real_entries_real_smul A hAr β))
  have hprod : I = Z * J := by
    dsimp only [I,Z,J]
    simp_rw [add_comm (β*logPeakGain A B D _) _,Real.exp_add,
      logPeakGain_congr_old A A' B D]
    exact integral_realLaw_older_tilt A R hA hAr hRr r hA' hβ _
  have hratio := log_realPartition_ratio A A' hA hA' hAr hA'r hβ
  have hent := log_real_partition_tilt_bounds A R hA hAr hRr hR hr hr₁
  rw [show I = Z * J from hprod]
  refine ⟨mul_pos hZ hJ.1, ?_, ?_⟩
  · rw [Real.log_mul hZ.ne' hJ.1.ne']
    change 2*Real.log (realPartition (β • A')/realPartition (β • A)) = _ at hratio
    linarith only [hratio,hJ.2.1]
  · rw [Real.log_mul hZ.ne' hJ.1.ne']
    have he := log_realPartition_ratio A A' hA hA' hAr hA'r (β:=1) zero_lt_one
    simp only [one_smul] at he
    dsimp only [Z]
    linarith only [hent.2, hJ.2.2, hratio, he]

omit [DecidableEq ρ] in
/-- Translating to the actual unmarked minimum leaves an affine older
mark. Its required classical debit is the minimum shift in the *optimized*
older precision. Subtracting it leaves exactly the centered determinant cost. -/
theorem log_average_shifted_marked_peak_le (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (D : Matrix κ κ ℂ) (R : Matrix ρ ι ℂ) (hA : A.PosDef) (hD : D.PosDef)
    (hAr : ∀ i j, (A i j).im = 0) (hB : ∀ i j, (B i j).im = 0)
    (hDr : ∀ i j, (D i j).im = 0) (hRr : ∀ i j, (R i j).im = 0)
    (hR : ∀ x : ι → ℂ, (∑ i, ‖(R *ᵥ x) i‖^2) ≤ quadratic A x)
    {γ C β r : ℝ} (hγ : 0 < γ) (hC : 0 < C) (hβ : 0 < β) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hlower : ∀ (x : ι → ℂ) (y : κ → ℂ), γ*(∑ i, ‖y i‖^2) ≤
      quadratic (Matrix.fromBlocks (tiltedPrecision A R r) B B.conjTranspose D) (Sum.elim x y))
    (hupper : ∀ y : κ → ℂ, quadratic D y ≤ C*(∑ i, ‖y i‖^2))
    (m : ι → ℝ) :
    let A' := tiltedPrecision A R r
    let P := A-B*D⁻¹*B.conjTranspose
    let I := ∫ x, Real.exp (β*logPeakGain A B D x+r*β*sourceEnergy R (realEmbed m) (realEmbed x))
      ∂realLaw (β • A)
    let debit := β*minimumShift P R r (realEmbed m)
    0 < I ∧
    r*β*sourceEnergy R (realEmbed m) 0 ≤ debit ∧
    2*(Real.log I-debit) = Real.log A.det.re - Real.log A'.det.re +
      (Real.log D.det.re - Real.log (D-B.conjTranspose*A'⁻¹*B).det.re) ∧
    Real.log I-debit ≤ (Fintype.card κ:ℝ)/2*Real.log (C/γ) -
      (Fintype.card ρ:ℝ)/2*Real.log (1-r) := by
  intro A' P I debit
  have hA' : A'.PosDef := tiltedPrecision_posDef A R hA hR hr hr₁
  have hM' := joint_posDef A' B D hA' hD.isHermitian hγ hlower
  have hT : (tiltedPrecision P R r).PosDef := by
    have he : tiltedPrecision P R r = A'-B*D⁻¹*B.conjTranspose := by
      dsimp only [P, A', tiltedPrecision]
      abel
    rw [he]
    exact schur_posDef A' B D hM' hD
  have hlo x y :
      γ*(∑ i, ‖y i‖^2) ≤ quadratic (Matrix.fromBlocks A B B.conjTranspose D) (Sum.elim x y) := by
    have h := hlower x y
    rw [quadratic_fromBlocks,tiltedPrecision_quadratic] at h
    rw [quadratic_fromBlocks]
    linarith only [h,mul_nonneg hr (show 0 ≤ ∑ i, ‖(R *ᵥ x) i‖^2 by positivity)]
  have hP : P.PosDef := schur_posDef A B D (joint_posDef A B D hA hD.isHermitian hγ hlo) hD
  have hPr := olderSchur_real A B D hAr hB hDr
  have hTβ : (tiltedPrecision (β • P) (Real.sqrt β • R) r).PosDef := by
    rw [tiltedPrecision_scaled P R r hβ.le]
    exact hT.smul hβ
  have hmoment (b : ι → ℝ) :
      (∫ x, Real.exp (r*β*sourceEnergy R (realEmbed b) (realEmbed x)) ∂realLaw (β • P)) =
        Real.exp (β*minimumShift P R r (realEmbed b))*
          (realPartition (β • tiltedPrecision P R r)/realPartition (β • P)) := by
    have h := sourceEnergy_real_moment (β • P) (Real.sqrt β • R) (hP.smul hβ)
      (real_entries_real_smul P hPr β) (real_entries_real_smul R hRr (Real.sqrt β)) r b hTβ
    simpa only [sourceEnergy_scaled R hβ.le,minimumShift_scaled P R r hβ (realEmbed b) hT,
      tiltedPrecision_scaled P R r hβ.le,mul_assoc] using h
  let I₀ := ∫ x, Real.exp (β*logPeakGain A B D x+(β*r/2)*(∑ i, ‖(R *ᵥ realEmbed x) i‖^2))
    ∂realLaw (β • A)
  have hI₀ := log_average_marked_peak_le A B D R hA hD hAr hB hDr hRr hR
    hγ hC hβ hr hr₁ hlower hupper
  change 0 < I₀ ∧ _ at hI₀
  have he₀ : realEmbed (0 : ι → ℝ) = 0 := by funext i; simp [realEmbed]
  have hzero : (fun x : ι → ℝ => r*β*sourceEnergy R (realEmbed 0) (realEmbed x)) =
      (fun x => (β*r/2)*(∑ i, ‖(R *ᵥ realEmbed x) i‖^2)) := by
    funext x
    simp only [sourceEnergy,he₀,add_zero]
    ring
  have hZ := integral_realLaw_peak_gain A B D hA hD hAr hB hDr hP hβ
  have hI₀eq : I₀ = (realPartition (β • P)/realPartition (β • A))*
      (realPartition (β • tiltedPrecision P R r)/realPartition (β • P)) := by
    dsimp only [I₀]
    simp_rw [←congrFun hzero,Real.exp_add]
    rw [hZ,hmoment 0]
    have hmin : minimumShift P R r (realEmbed 0) = 0 := by
      simp [he₀,minimumShift,sourceVector,quadratic]
    rw [hmin,mul_zero,Real.exp_zero,one_mul]
  have hI : I = Real.exp debit * I₀ := by
    dsimp only [I,debit]
    simp_rw [Real.exp_add]
    rw [hZ,hmoment m,hI₀eq]
    ring
  have hdebit : r*β*sourceEnergy R (realEmbed m) 0 ≤ debit := by
    have h := source_potential_lower P R r (realEmbed m) 0 hT
    simp only [quadratic, Matrix.mulVec_zero,dotProduct_zero,Complex.zero_re,zero_div,zero_sub]
      at h
    have hp := mul_le_mul_of_nonneg_left (neg_le_neg h) hβ.le
    dsimp only [debit]
    linarith only [hp]
  have hlog : Real.log I-debit=Real.log I₀ := by
    rw [hI,Real.log_mul (Real.exp_pos _).ne' hI₀.1.ne',Real.log_exp,add_sub_cancel_left]
  refine ⟨hI ▸ mul_pos (Real.exp_pos _) hI₀.1,hdebit,?_⟩
  rw [hlog]
  exact hI₀.2

end OlderSource

section RowMaps

open GaussianRealRows
open scoped InnerProductSpace

variable {F τ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype τ]

/-- The cross precision of two real row maps into the same Hilbert space. -/
def mixedGram (N : (ι → ℝ) →ₗ[ℝ] F) (J : (κ → ℝ) →ₗ[ℝ] F) : Matrix ι κ ℂ :=
  fun i j => (⟪N (Pi.single i 1), J (Pi.single j 1)⟫_ℝ : ℂ)

omit [Fintype ι] [Fintype κ] in
lemma mixedGram_real (N : (ι → ℝ) →ₗ[ℝ] F) (J : (κ → ℝ) →ₗ[ℝ] F) (i : ι) (j : κ) :
    (mixedGram N J i j).im = 0 := rfl

omit [Fintype ι] [Fintype κ] in
lemma gram_joint (N : (ι → ℝ) →ₗ[ℝ] F) (J : (κ → ℝ) →ₗ[ℝ] F) :
    gram ((N.comp (LinearMap.pi fun i => LinearMap.proj (Sum.inl i))) +
      (J.comp (LinearMap.pi fun i => LinearMap.proj (Sum.inr i)))) =
      Matrix.fromBlocks (gram N) (mixedGram N J) (mixedGram N J).conjTranspose (gram J) := by
  have h₁ (i : ι) : (fun j : ι => (Pi.single (Sum.inl i) 1 : (ι ⊕ κ) → ℝ) (Sum.inl j)) =
      Pi.single i 1 := by
    funext j
    simp [Pi.single_apply]
  have h₂ (i : κ) : (fun j : κ => (Pi.single (Sum.inr i) 1 : (ι ⊕ κ) → ℝ) (Sum.inr j)) =
      Pi.single i 1 := by
    funext j
    simp [Pi.single_apply]
  have hleft (x : (ι ⊕ κ) → ℝ) :
      (LinearMap.pi fun i : ι => LinearMap.proj (R:=ℝ) (Sum.inl i)) x = fun i => x (Sum.inl i) := rfl
  have hright (x : (ι ⊕ κ) → ℝ) :
      (LinearMap.pi fun i : κ => LinearMap.proj (R:=ℝ) (Sum.inr i)) x = fun i => x (Sum.inr i) := rfl
  have hN₀ : N (fun _ => 0) = 0 := N.map_zero
  have hJ₀ : J (fun _ => 0) = 0 := J.map_zero
  ext (i|i) (j|j) <;>
    simp [GaussianRealRows.gram, mixedGram, hleft, hright, h₁, h₂, hN₀, hJ₀, real_inner_comm]

lemma quadratic_row_joint (N : (ι → ℝ) →ₗ[ℝ] F) (J : (κ → ℝ) →ₗ[ℝ] F)
    (C : (κ → ℝ) →ₗ[ℝ] (τ → ℝ)) (t : ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    quadratic (Matrix.fromBlocks (gram N) (mixedGram N J) (mixedGram N J).conjTranspose
      (tiltedPrecision (gram J) (rows C) t)) (Sum.elim (realEmbed x) (realEmbed y)) =
      ‖N x + J y‖^2 - t*(∑ i, (C y i)^2) := by
  let M := Matrix.fromBlocks (gram N) (mixedGram N J) (mixedGram N J).conjTranspose (gram J)
  have hM : quadratic M (Sum.elim (realEmbed x) (realEmbed y)) = ‖N x+J y‖^2 := by
    have he : (Sum.elim (realEmbed x) (realEmbed y)) = realEmbed (Sum.elim x y) := by
      funext i
      cases i <;> rfl
    dsimp only [M]
    rw [he, ←gram_joint, gram_real_quadratic]
    rfl
  rw [quadratic_fromBlocks] at hM
  rw [quadratic_fromBlocks,tiltedPrecision_quadratic, rows_real_mass]
  linarith only [hM]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
lemma fromBlocks_real (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (D : Matrix κ κ ℂ)
    (hAr : ∀ i j, (A i j).im = 0) (hB : ∀ i j, (B i j).im = 0)
    (hDr : ∀ i j, (D i j).im = 0) (i j : ι ⊕ κ) :
    ((Matrix.fromBlocks A B B.conjTranspose D) i j).im = 0 := by
  cases i <;> cases j <;> simp [Matrix.fromBlocks, hAr, hB, hDr]

omit [DecidableEq ι] [DecidableEq κ] in
lemma joint_lower_of_real (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (D : Matrix κ κ ℂ)
    (hAr : ∀ i j, (A i j).im = 0) (hB : ∀ i j, (B i j).im = 0)
    (hDr : ∀ i j, (D i j).im = 0) {γ : ℝ}
    (hlo : ∀ (x : ι → ℝ) (y : κ → ℝ), γ*(∑ i, (y i)^2) ≤
      quadratic (Matrix.fromBlocks A B B.conjTranspose D) (Sum.elim (realEmbed x) (realEmbed y)))
    (x : ι → ℂ) (y : κ → ℂ) : γ*(∑ i, ‖y i‖^2) ≤
      quadratic (Matrix.fromBlocks A B B.conjTranspose D) (Sum.elim x y) := by
  have hreal : (realEmbed fun i => ((Sum.elim x y) i).re) =
      Sum.elim (realEmbed fun i => (x i).re) (realEmbed fun i => (y i).re) := by
    funext i
    cases i <;> rfl
  have himag : (realEmbed fun i => ((Sum.elim x y) i).im) =
      Sum.elim (realEmbed fun i => (x i).im) (realEmbed fun i => (y i).im) := by
    funext i
    cases i <;> rfl
  rw [GaussianRealRows.complex_mass,quadratic_real_split _
    (fromBlocks_real A B D hAr hB hDr),hreal,himag,mul_add]
  exact add_le_add (hlo _ _) (hlo _ _)

lemma tilted_gram_upper (J : (κ → ℝ) →ₗ[ℝ] F)
    (C : (κ → ℝ) →ₗ[ℝ] (τ → ℝ)) {t M : ℝ} (ht : 0 ≤ t)
    (hhi : ∀ y : κ → ℝ, ‖J y‖^2 ≤ M*(∑ i,(y i)^2)) (y : κ → ℂ) :
    quadratic (tiltedPrecision (gram J) (rows C) t) y ≤ M*(∑ i, ‖y i‖^2) := by
  rw [tiltedPrecision_quadratic,GaussianRealRows.gram_quadratic,GaussianRealRows.complex_mass y,mul_add]
  exact (sub_le_self _ (mul_nonneg ht (sum_nonneg fun _ _ => sq_nonneg _))).trans
    (add_le_add (hhi _) (hhi _))

/-- A joint tilt acting on the varied coordinates preserves the local
entropy bound whenever its complete joint form retains the stated gap. -/
theorem log_average_row_peak_le (N : (ι → ℝ) →ₗ[ℝ] F) (J : (κ → ℝ) →ₗ[ℝ] F)
    (C : (κ → ℝ) →ₗ[ℝ] (τ → ℝ)) {t γ M β : ℝ}
    (hγ : 0 < γ) (hM : 0 < M) (hβ : 0 < β) (ht : 0 ≤ t) (hN : (gram N).PosDef)
    (hlo : ∀ (x : ι → ℝ) (y : κ → ℝ), γ*(∑ i, (y i)^2) ≤
      ‖N x+J y‖^2-t*(∑ i,(C y i)^2))
    (hhi : ∀ y : κ → ℝ, ‖J y‖^2 ≤ M*(∑ i,(y i)^2)) :
    let A := gram N
    let B := mixedGram N J
    let D := tiltedPrecision (gram J) (rows C) t
    let I := ∫ x, Real.exp (β*logPeakGain A B D x) ∂(GaussianRealRows.law N β)
    0 < I ∧
    2*Real.log I = Real.log D.det.re - Real.log (D-B.conjTranspose*A⁻¹*B).det.re ∧
    Real.log I ≤ (Fintype.card κ:ℝ)/2*Real.log (M/γ) := by
  intro A B D I
  have hDreal : ∀ i j, (D i j).im = 0 := tiltedPrecision_real _ _ _ (gram_real J) (rows_real C)
  have hDlo (y : κ → ℂ) : γ*(∑ i, ‖y i‖^2) ≤ quadratic D y := by
    rw [GaussianRealRows.complex_mass,quadratic_real_split D hDreal,mul_add]
    apply add_le_add
    all_goals
      rw [tiltedPrecision_quadratic,gram_real_quadratic,rows_real_mass]
      simpa only [map_zero,zero_add] using hlo 0 _
  have hd : D.PosDef := posDef_of_lower _ (tiltedPrecision_isHermitian _ _ _ (gram_isHermitian J))
    hγ hDlo
  refine log_average_peak_le A B D hN hd (gram_real N) (mixedGram_real N J) hDreal hγ hM hβ
    (joint_lower_of_real A B D (gram_real N) (mixedGram_real N J) hDreal ?_)
    (tilted_gram_upper J C ht hhi)
  intro x y
  rw [quadratic_row_joint]
  exact hlo x y

variable {ρ : Type*} [Fintype ρ]

/-- The finite-row bound retains the older mean at the unmarked optimum. -/
theorem log_average_shifted_marked_row_peak_le (N : (ι → ℝ) →ₗ[ℝ] F) (J : (κ → ℝ) →ₗ[ℝ] F)
    (C : (κ → ℝ) →ₗ[ℝ] (τ → ℝ)) (R : (ι → ℝ) →ₗ[ℝ] (ρ → ℝ))
    {r t γ M β : ℝ} (hγ : 0 < γ) (hM : 0 < M) (hβ : 0 < β)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hr₁ : r < 1) (hN : (gram N).PosDef)
    (hR : ∀ x : ι → ℝ, (∑ i,(R x i)^2) ≤ ‖N x‖^2)
    (hlo : ∀ (x : ι → ℝ) (y : κ → ℝ), γ*(∑ i, (y i)^2) ≤
      ‖N x+J y‖^2-t*(∑ i,(C y i)^2)-r*(∑ i,(R x i)^2))
    (hhi : ∀ y : κ → ℝ, ‖J y‖^2 ≤ M*(∑ i,(y i)^2)) (m : ι → ℝ) :
    let A := gram N
    let A' := tiltedPrecision A (rows R) r
    let B := mixedGram N J
    let D := tiltedPrecision (gram J) (rows C) t
    let P := A-B*D⁻¹*B.conjTranspose
    let I := ∫ x, Real.exp (β*logPeakGain A B D x + (β*r/2)*(∑ i,(R (x+m) i)^2))
      ∂(GaussianRealRows.law N β)
    let debit := β*minimumShift P (rows R) r (realEmbed m)
    0 < I ∧
    (β*r/2)*(∑ i,(R m i)^2) ≤ debit ∧
    2*(Real.log I-debit) = Real.log A.det.re - Real.log A'.det.re +
      (Real.log D.det.re - Real.log (D-B.conjTranspose*A'⁻¹*B).det.re) ∧
    Real.log I-debit ≤ (Fintype.card κ:ℝ)/2*Real.log (M/γ) -
      (Fintype.card ρ:ℝ)/2*Real.log (1-r) := by
  intro A A' B D P I debit
  have hDreal : ∀ i j, (D i j).im = 0 := tiltedPrecision_real _ _ _ (gram_real J) (rows_real C)
  have hA'real : ∀ i j, (A' i j).im = 0 := tiltedPrecision_real _ _ _ (gram_real N) (rows_real R)
  have hDlo (y : κ → ℂ) : γ*(∑ i, ‖y i‖^2) ≤ quadratic D y := by
    rw [GaussianRealRows.complex_mass, quadratic_real_split D hDreal, mul_add]
    apply add_le_add
    all_goals
      rw [tiltedPrecision_quadratic, gram_real_quadratic, rows_real_mass]
      simpa only [map_zero, zero_add, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), sum_const_zero,
        mul_zero, sub_zero] using hlo 0 _
  have hd : D.PosDef := posDef_of_lower _ (tiltedPrecision_isHermitian _ _ _ (gram_isHermitian J))
    hγ hDlo
  have hJ := log_average_shifted_marked_peak_le A B D (rows R) hN hd
    (gram_real N) (mixedGram_real N J) hDreal (rows_real R) (rows_domination N R hR)
    hγ hM hβ hr hr₁
    (joint_lower_of_real A' B D hA'real (mixedGram_real N J) hDreal (by
      intro x y
      have h := quadratic_row_joint N J C t x y
      rw [quadratic_fromBlocks] at h
      rw [quadratic_fromBlocks, tiltedPrecision_quadratic, rows_real_mass]
      exact (hlo x y).trans_eq (by linarith only [h])))
    (tilted_gram_upper J C ht hhi) m
  have he (x : ι → ℝ) :
      r*β*sourceEnergy (rows R) (realEmbed m) (realEmbed x)=
        (β*r/2)*(∑ i,(R (x+m) i)^2) := by
    have hadd : realEmbed x+realEmbed m=realEmbed (x+m) := by
      funext i
      simp [realEmbed]
    rw [sourceEnergy,hadd,rows_real_mass]
    ring
  have hbase : r*β*sourceEnergy (rows R) (realEmbed m) 0=(β*r/2)*(∑ i,(R m i)^2) := by
    rw [sourceEnergy,zero_add,rows_real_mass]
    ring
  dsimp only at hJ ⊢
  simpa only [I,A',P,debit,GaussianRealRows.law,he,hbase] using hJ

/-- Vary the collar after inserting a finite-row mark centered in the older field. -/
theorem log_average_marked_row_peak_le (N : (ι → ℝ) →ₗ[ℝ] F) (J : (κ → ℝ) →ₗ[ℝ] F)
    (C : (κ → ℝ) →ₗ[ℝ] (τ → ℝ)) (R : (ι → ℝ) →ₗ[ℝ] (ρ → ℝ))
    {r t γ M β : ℝ} (hγ : 0 < γ) (hM : 0 < M) (hβ : 0 < β)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hr₁ : r < 1) (hN : (gram N).PosDef)
    (hR : ∀ x : ι → ℝ, (∑ i,(R x i)^2) ≤ ‖N x‖^2)
    (hlo : ∀ (x : ι → ℝ) (y : κ → ℝ), γ*(∑ i, (y i)^2) ≤
      ‖N x+J y‖^2-t*(∑ i,(C y i)^2)-r*(∑ i,(R x i)^2))
    (hhi : ∀ y : κ → ℝ, ‖J y‖^2 ≤ M*(∑ i,(y i)^2)) :
    let A := gram N
    let A' := tiltedPrecision A (rows R) r
    let B := mixedGram N J
    let D := tiltedPrecision (gram J) (rows C) t
    let I := ∫ x, Real.exp (β*logPeakGain A B D x + (β*r/2)*(∑ i,(R x i)^2))
      ∂(GaussianRealRows.law N β)
    0 < I ∧
    2*Real.log I = Real.log A.det.re - Real.log A'.det.re +
      (Real.log D.det.re - Real.log (D-B.conjTranspose*A'⁻¹*B).det.re) ∧
    Real.log I ≤ (Fintype.card κ:ℝ)/2*Real.log (M/γ) -
      (Fintype.card ρ:ℝ)/2*Real.log (1-r) := by
  have h := log_average_shifted_marked_row_peak_le N J C R hγ hM hβ ht hr hr₁ hN hR hlo hhi 0
  dsimp only at h ⊢
  have he₀ : realEmbed (0 : ι → ℝ) = 0 := by funext i; simp [realEmbed]
  simp [he₀,minimumShift,sourceVector,quadratic] at h
  exact h

end RowMaps

omit [DecidableEq ι] in
private lemma realDensity_translate_average_ge (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (a x : ι → ℝ) :
    2 * (realDensity A a * realDensity A x) ≤
      realDensity A (x + a) + realDensity A (-x + a) := by
  have hplus : realEmbed (x + a) = realEmbed a + realEmbed x := by
    funext i
    simp [realEmbed, add_comm]
  have hminus : realEmbed (-x + a) = realEmbed a - realEmbed x := by
    funext i
    simp [realEmbed, sub_eq_neg_add]
  let c := (star (realEmbed a) ⬝ᵥ (A *ᵥ realEmbed x)).re
  change _ ≤ Real.exp (-quadratic A (realEmbed (x + a)) / 2) +
    Real.exp (-quadratic A (realEmbed (-x + a)) / 2)
  rw [hplus, hminus, quadratic_add A hA, quadratic_sub A hA]
  change _ ≤ Real.exp (-(quadratic A (realEmbed a) + quadratic A (realEmbed x) + 2*c) / 2) +
    Real.exp (-(quadratic A (realEmbed a) + quadratic A (realEmbed x) - 2*c) / 2)
  have he (t : ℝ) :
      Real.exp (-quadratic A (realEmbed a) / 2 - quadratic A (realEmbed x) / 2 + t) =
        (realDensity A a * realDensity A x) * Real.exp t := by
    rw [show -quadratic A (realEmbed a) / 2 - quadratic A (realEmbed x) / 2 + t =
        (-quadratic A (realEmbed a) / 2 + -quadratic A (realEmbed x) / 2) + t by ring,
      Real.exp_add, Real.exp_add]
    rfl
  rw [show -(quadratic A (realEmbed a) + quadratic A (realEmbed x) + 2*c) / 2 =
      -quadratic A (realEmbed a) / 2 - quadratic A (realEmbed x) / 2 - c by ring,
    show -(quadratic A (realEmbed a) + quadratic A (realEmbed x) - 2*c) / 2 =
      -quadratic A (realEmbed a) / 2 - quadratic A (realEmbed x) / 2 + c by ring,
    sub_eq_add_neg _ c, he (-c), he c, ← mul_add, mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  linarith only [Real.add_one_le_exp c, Real.add_one_le_exp (-c)]

/-- Translating a reflection-symmetric event under a centered Gaussian
costs at most the exponential of half the precision energy of the shift. -/
theorem realLaw_real_add_image_ge (A : Matrix ι ι ℂ) (hA : A.PosDef)
    (hAr : ∀ i j, (A i j).im = 0) (a : ι → ℝ) {S : Set (ι → ℝ)}
    (hS : MeasurableSet S) (hneg : (fun x : ι → ℝ => -x) ⁻¹' S = S) :
    realDensity A a * (realLaw A).real S ≤
      (realLaw A).real ((fun x => x + a) '' S) := by
  let μ : Measure (ι → ℝ) := volume
  have hpos := realPartition_pos A hA hAr
  have hI := integrable_realDensity A hA hAr
  have hAdd := measurePreserving_add_right μ a
  have hAddEmb : MeasurableEmbedding (fun x : ι → ℝ => x + a) :=
    (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding
  have hShift : Integrable (fun x => realDensity A (x + a)) μ :=
    (hAdd.integrable_comp_emb hAddEmb).mpr hI
  have hNeg := Measure.measurePreserving_neg μ
  have hBoth : Integrable (fun x => realDensity A (-x + a)) μ :=
    (hNeg.integrable_comp_emb measurableEmbedding_neg).mpr hShift
  have hReflect : (∫ x in S, realDensity A (-x + a) ∂μ) =
      ∫ x in S, realDensity A (x + a) ∂μ := by
    simpa only [hneg] using hNeg.setIntegral_preimage_emb measurableEmbedding_neg
      (fun x => realDensity A (x + a)) S
  have hAvg : realDensity A a * (∫ x in S, realDensity A x ∂μ) ≤
      ∫ x in S, realDensity A (x + a) ∂μ := by
    have h := integral_mono (μ := μ.restrict S)
      (hI.integrableOn.const_mul (2 * realDensity A a))
      (hShift.integrableOn.add hBoth.integrableOn) (fun x => by
        simpa only [Pi.add_apply, mul_assoc] using
          realDensity_translate_average_ge A hA.isHermitian a x)
    simp only [Pi.add_apply] at h
    rw [integral_const_mul, integral_add (μ := μ.restrict S)
      hShift.integrableOn hBoth.integrableOn, hReflect] at h
    linarith only [h]
  have hMeasure (T : Set (ι → ℝ)) (hT : MeasurableSet T) :
      (realLaw A).real T = (∫ x in T, realDensity A x ∂μ) / realPartition A := by
    have hnonneg : 0 ≤ ∫ x in T, realDensity A x ∂μ :=
      integral_nonneg (fun x => show 0 ≤ realDensity A x from Real.exp_nonneg _)
    rw [Measure.real, realLaw, Measure.smul_apply, smul_eq_mul, realRawMeasure,
      withDensity_apply _ hT, ← ofReal_integral_eq_lintegral_ofReal hI.integrableOn
        (Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _)),
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le,
      ENNReal.toReal_ofReal hnonneg]
    ring
  rw [hMeasure S hS, hMeasure _ (hAddEmb.measurableSet_image.mpr hS),
    hAdd.setIntegral_image_emb hAddEmb, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hAvg hpos.le

end Mettapedia.ProbabilityTheory.GaussianConditionalPeaks
