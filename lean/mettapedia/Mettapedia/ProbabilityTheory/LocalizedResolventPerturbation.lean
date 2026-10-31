/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.LocalizedResolvent
import Mettapedia.ProbabilityTheory.LocalConvexity
/-!
# Weighted inverse stability by finite resolvent absorption

For positive finite Hermitian matrices H=H0+E, a weighted row bound I0 for
H0 inverse and epsilon for E gives the same-rate bound 2*I0 for H inverse
when I0*epsilon<=1/2. The proof uses the exact resolvent identity and the
largest finite row, without an infinite series or a change of spatial rate.
A Hermitian weighted row bound also bounds the absolute quadratic form.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Matrix
open scoped Classical Topology ComplexOrder Matrix Matrix.Norms.L2Operator
namespace Mettapedia.ProbabilityTheory.LocalizedResolvent
open GaussianQuadraticElimination LocalConvexity
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]

omit [DecidableEq ι] in
lemma weightedRows_sub {A B : Matrix ι ι ℂ} {η C D : ℝ}
    (hA : WeightedRows A η C) (hB : WeightedRows B η D) :
    WeightedRows (A-B) η (C+D) := by
  intro i
  calc
    _≤∑ j,Real.exp (η*dist i j)*(‖A i j‖+‖B i j‖) :=
      sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le)
    _=(∑ j,Real.exp (η*dist i j)*‖A i j‖)+(∑ j,Real.exp (η*dist i j)*‖B i j‖) := by simp only [mul_add,sum_add_distrib]
    _≤_ := add_le_add (hA i) (hB i)

omit [PseudoMetricSpace ι] in
lemma inverse_perturbation_identity (H0 H E : Matrix ι ι ℂ) (h0 : H0.PosDef) (hH : H.PosDef)
    (he : H=H0+E) : H⁻¹=H0⁻¹-(H0⁻¹*E)*H⁻¹ := by
  have hinv0 : H0⁻¹*H0=1 := Matrix.nonsing_inv_mul H0 ((Matrix.isUnit_iff_isUnit_det H0).mp h0.isUnit)
  have hinvH : H*H⁻¹=1 := Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit)
  have he0 : H0=H-E := by rw [he];abel
  calc
    _=(H0⁻¹*H0)*H⁻¹ := by rw [hinv0,one_mul]
    _=(H0⁻¹*(H-E))*H⁻¹ := by rw [he0]
    _=(H0⁻¹*H)*H⁻¹-(H0⁻¹*E)*H⁻¹ := by noncomm_ring
    _=_ := by rw [Matrix.mul_assoc,hinvH,Matrix.mul_one]

lemma inverse_weighted_absorption (H0 H E : Matrix ι ι ℂ) (h0 : H0.PosDef) (hH : H.PosDef)
    (he : H=H0+E) {η I0 ε : ℝ} (hη : 0≤η) (hε : 0≤ε)
    (hI : WeightedRows H0⁻¹ η I0) (hE : WeightedRows E η ε) (hsmall : I0*ε≤1/2) :
    WeightedRows H⁻¹ η (2*I0) := by
  intro i
  let f (k : ι) := ∑ j : ι,Real.exp (η*dist k j)*‖H⁻¹ k j‖
  obtain ⟨k,_,hmax⟩ := exists_max_image univ f (⟨i,mem_univ i⟩ : (univ : Finset ι).Nonempty)
  have hR : 0≤f k := sum_nonneg (fun j _=>mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have hfull : WeightedRows H⁻¹ η (f k) := fun j=>hmax j (mem_univ j)
  have hp := weightedRows_mul hη (weightedRows_mul hη hI hE hε) hfull hR
  have hb := weightedRows_sub hI hp
  rw [←inverse_perturbation_identity H0 H E h0 hH he] at hb
  have hh : f k≤I0+(I0*ε)*f k := hb k
  have hs := mul_le_mul_of_nonneg_right hsmall hR
  have hm : f k≤2*I0 := by linarith only [hh,hs]
  exact (hmax i (mem_univ i)).trans hm

omit [DecidableEq ι] in
lemma abs_quadratic_le_of_weightedRows (E : Matrix ι ι ℂ) (hE : E.IsHermitian)
    {η ε : ℝ} (hη : 0≤η) (hw : WeightedRows E η ε) (z : ι → ℂ) :
    |quadratic E z|≤ε*∑ i : ι,‖z i‖^2 := by
  have hrow (i : ι) : (∑ j : ι,‖E i j‖)≤ε := by
    apply le_trans _ (hw i)
    exact sum_le_sum (fun j _=>le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hη dist_nonneg)))
  have hcol (j : ι) : (∑ i : ι,‖E i j‖)≤ε := by
    have hnorm (i : ι) : ‖E i j‖=‖E j i‖ := by
      have hh := congrArg norm (hE.apply i j)
      simpa only [norm_star] using hh.symm
    simpa only [hnorm] using hrow j
  have hq : quadratic E z=∑ i : ι,∑ j : ι,(star (z i)*E i j*z j).re := by
    simp only [quadratic,Matrix.mulVec,dotProduct,mul_sum,Complex.re_sum,mul_assoc]
    rfl
  rw [hq]
  calc
    _≤∑ i : ι,∑ j : ι,‖E i j‖*‖z i‖*‖z j‖ := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro i _
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro j _
      exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,norm_mul,norm_star];ring)
    _≤_ := by
      have hh := row_column_bound (fun i j=>‖E i j‖) (fun i=>‖z i‖) (fun _ _=>norm_nonneg _) hrow hcol
      simpa only [abs_of_nonneg (norm_nonneg _)] using hh

end Mettapedia.ProbabilityTheory.LocalizedResolvent
