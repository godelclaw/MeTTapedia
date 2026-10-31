/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonFlatGauge
import Mathlib.Analysis.Matrix.Spectrum
import Mettapedia.QuantumTheory.YangMills.WilsonFlatKineticComparison
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLimit

/-!
# Constant Cartan representatives of every flat SU(2) Wilson field

Any commuting SU(2) family has a common special-unitary Cartan frame.
A two-dimensional Hermitian spectral decomposition supplies the frame;
a diagonal unitary correction fixes its determinant without changing the
resulting diagonal matrices. This includes central and degenerate families.

Combining this with the based torus gauge normal form gives, at every
volume, a genuine SU(2) gauge transformation of any zero-action Wilson
field to constant Cartan links with angles bounded by pi/(n+3). The angles
are roots of the retained fundamental holonomies, which remain explicit.
The same gauge and angles are chosen before every generated depth and
coupling. The actual normalized-kernel generated density and free energy
then agree exactly at this Cartan field, with their normalizers unchanged.

These choices are pointwise in the retained field. Transferring root
Hessians and spatial inverse bounds requires the corresponding frame and
Gaussian operator identities. Curved generated-law comparisons and the
signed nonlinear reserve remain additional analytic obligations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate Quaternion
namespace Mettapedia.QuantumTheory.YangMills.SU2FlatGauge
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates
open SU2WilsonBlockPilot (SU2)
open SU2WilsonAveragedFlat SU2WilsonAveragedSeams SU2WilsonAveragedCartanJets
abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

private def determinantCorrection (Q : Matrix.unitaryGroup (Fin 2) ℂ) : M2 :=
  Matrix.diagonal ![star (Matrix.det Q.val),1]

private lemma determinantCorrection_unitary (Q : Matrix.unitaryGroup (Fin 2) ℂ) :
    determinantCorrection Q∈Matrix.unitaryGroup (Fin 2) ℂ := by
  have hd := Matrix.det_of_mem_unitary Q.property
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [determinantCorrection,Matrix.mul_apply,Fin.sum_univ_two]
  exact hd.1

private def normalizedUnitary (Q : Matrix.unitaryGroup (Fin 2) ℂ) : SU2 :=
  ⟨Q.val*determinantCorrection Q,by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨(Matrix.unitaryGroup (Fin 2) ℂ).mul_mem Q.property (determinantCorrection_unitary Q),?_⟩
    have hd := Matrix.det_of_mem_unitary Q.property
    simpa [Matrix.det_mul,determinantCorrection,Matrix.det_diagonal,Fin.prod_univ_two] using hd.2⟩

private lemma determinantCorrection_conjugate_diagonal (Q : Matrix.unitaryGroup (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    star (determinantCorrection Q)*Matrix.diagonal v*determinantCorrection Q=Matrix.diagonal v := by
  have hd := Matrix.det_of_mem_unitary Q.property
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [determinantCorrection,Matrix.mul_apply,Fin.sum_univ_two]
  calc
    _=v 0*(Q.val.det*star Q.val.det) := by simp only [starRingEnd_apply];ring
    _=v 0 := by rw [hd.2,mul_one]

/-- A Hermitian two-by-two matrix has a diagonalizer in SU(2). -/
lemma exists_su2_diagonalizer (A : M2) (hA : A.IsHermitian) :
    ∃q : SU2, ∃v : Fin 2 → ℂ,star q.val*A*q.val=Matrix.diagonal v := by
  let Q := hA.eigenvectorUnitary
  refine ⟨normalizedUnitary Q,((RCLike.ofReal : ℝ → ℂ) ∘ hA.eigenvalues),?_⟩
  have hQ : star Q.val*A*Q.val=Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hA.eigenvalues) := by
    have hh := hA.conjStarAlgAut_star_eigenvectorUnitary
    simpa only [Unitary.conjStarAlgAut_star_apply] using hh
  change star (Q.val*determinantCorrection Q)*A*(Q.val*determinantCorrection Q)=_
  rw [star_mul]
  calc
    _=star (determinantCorrection Q)*(star Q.val*A*Q.val)*determinantCorrection Q := by noncomm_ring
    _=_ := by rw [hQ,determinantCorrection_conjugate_diagonal]

/-- A diagonal SU(2) element is the actual circle-valued Cartan embedding. -/
lemma eq_cartanHom_of_upper_zero (U : SU2) (hU : U.val 0 1=0) :
    ∃u : Circle,U=cartanHom u := by
  have hz : ‖U.val 0 0‖^2=1 := by
    have hh := normSq_quaternion U
    rw [Complex.sq_norm,Complex.normSq_apply]
    simpa [Quaternion.normSq_def',quaternion,hU,Complex.sq_norm,Complex.normSq_apply,pow_two] using hh
  have hn : ‖U.val 0 0‖=1 := by nlinarith only [hz,norm_nonneg (U.val 0 0)]
  refine ⟨⟨U.val 0 0,mem_sphere_zero_iff_norm.mpr hn⟩,?_⟩
  apply quaternion_injective
  rw [quaternion_cartanHom]
  apply Quaternion.ext <;> simp [quaternion,hU]

private def conjugation (q : SU2) : M2 ≃⋆ₐ[ℂ] M2 :=
  Unitary.conjStarAlgAut ℂ M2 (star (⟨q.val,q.property.1⟩ : Matrix.unitaryGroup (Fin 2) ℂ))

private lemma conjugation_apply (q : SU2) (A : M2) : conjugation q A=star q.val*A*q.val := by
  exact Unitary.conjStarAlgAut_star_apply _ _

private lemma conjugation_su2 (q U : SU2) : conjugation q U.val=(q⁻¹*U*q).val := by
  rw [conjugation_apply]
  rfl

private def hermitianAxis (U : SU2) : M2 :=
  Complex.I • (U.val-((U.val 0 0).re : ℂ) • (1 : M2))

private lemma hermitianAxis_isHermitian (U : SU2) : (hermitianAxis U).IsHermitian := by
  have he := SU2WilsonBlockIntegration.Thermal.matrix_entries U
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  all_goals norm_num only [hermitianAxis,Matrix.conjTranspose_apply,Matrix.smul_apply,
    Matrix.sub_apply,Matrix.one_apply,smul_eq_mul,he.1,he.2,starRingEnd_apply]
  all_goals apply Complex.ext <;>
    simp only [Complex.star_def,map_mul,map_sub,Complex.conj_ofReal,
      Complex.conj_I,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.neg_re,
      Complex.neg_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.conj_re,Complex.conj_im]
  all_goals norm_num [he.1,he.2]

private lemma commute_hermitianAxis (U V : SU2) (hc : Commute U V) :
    Commute U.val (hermitianAxis V) := by
  have hh : U.val*V.val=V.val*U.val := congrArg (fun W : SU2 => W.val) hc.eq
  change U.val*(Complex.I • (V.val-((V.val 0 0).re : ℂ) • (1 : M2)))=
    (Complex.I • (V.val-((V.val 0 0).re : ℂ) • (1 : M2)))*U.val
  simp only [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,mul_one,one_mul]
  rw [hh]

/-- Any commuting SU(2) family has one common special-unitary Cartan frame. -/
theorem exists_common_cartan {ι : Type*} (h : ι → SU2) (hc : ∀i j,Commute (h i) (h j)) :
    ∃q : SU2, ∃u : ι → Circle, ∀i,q⁻¹*h i*q=cartanHom (u i) := by
  by_cases hdiag : ∀i,(h i).val 0 1=0
  · choose u hu using (fun i => eq_cartanHom_of_upper_zero (h i) (hdiag i))
    exact ⟨1,u,fun i => by simpa using hu i⟩
  obtain ⟨k,hk⟩ := not_forall.mp hdiag
  let A := hermitianAxis (h k)
  have hA : A.IsHermitian := hermitianAxis_isHermitian _
  have hnz : A 0 1≠0 := by simp [A,hermitianAxis,hk,Complex.I_ne_zero]
  obtain ⟨q,v,hq⟩ := exists_su2_diagonalizer A hA
  have hq' : conjugation q A=Matrix.diagonal v := by rw [conjugation_apply];exact hq
  have hv : v 0≠v 1 := by
    intro hh
    have hscalar : Matrix.diagonal v=v 0 • (1 : M2) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hh]
    have he : conjugation q A=conjugation q (v 0 • (1 : M2)) := by
      rw [hq',hscalar]
      simp
    have he' := (conjugation q).injective he
    have hz : A 0 1=0 := by rw [he'];simp
    exact hnz hz
  have hall (i : ι) : ∃u : Circle,q⁻¹*h i*q=cartanHom u := by
    have ha := commute_hermitianAxis (h i) (h k) (hc i k)
    have hh : conjugation q (h i).val*conjugation q A=
        conjugation q A*conjugation q (h i).val := by
      rw [←map_mul,←map_mul]
      exact congrArg (conjugation q) ha.eq
    rw [hq'] at hh
    have he := congrArg (fun M : M2 => M 0 1) hh
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul] at he
    have hz : (v 0-v 1)*(conjugation q (h i).val) 0 1=0 := by linear_combination -he
    have hz' : (conjugation q (h i).val) 0 1=0 :=
      (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hv)
    apply eq_cartanHom_of_upper_zero
    rwa [conjugation_su2] at hz'
  choose u hu using hall
  exact ⟨q,u,hu⟩

/-- The explicit fixed-point circle root preserves the full positive integer power. -/
lemma circle_root_pow (u : Circle) (N : ℕ) (hN : 0<N) :
    (Circle.exp (Complex.arg (u : ℂ)/(N : ℝ)))^N=u := by
  rw [←Circle.exp_natCast_mul]
  have hNr : (N : ℝ)≠0 := by exact_mod_cast ne_of_gt hN
  rw [mul_div_cancel₀ _ hNr]
  exact Circle.exp_arg u

/-- Every flat SU(2) field has constant Cartan links with angles at most pi divided by the side. -/
theorem exists_gauge_cartan (n : ℕ) (V : Link 4 n → SU2)
    (hV : ∀p : Plaquette 4 n,holonomy (fun i => V (linkAt p i))=1) :
    ∃g : Site 4 n → SU2, ∃θ : Fin 4 → ℝ,
      (∀μ,|θ μ|≤Real.pi/(n+3 : ℝ)) ∧
      gaugeAct g V=constantField n (fun μ => Circle.exp (θ μ)) := by
  obtain ⟨q,u,hu⟩ := exists_common_cartan (WilsonFlatGauge.fundamentalHolonomy V hV) (WilsonFlatGauge.fundamentalHolonomy_commute V hV)
  let θ : Fin 4 → ℝ := fun μ => Complex.arg (u μ : ℂ)/(n+3 : ℝ)
  let b : Fin 4 → Circle := fun μ => Circle.exp (θ μ)
  have hb (μ : Fin 4) : (b μ)^(n+3)=u μ := by
    simpa only [b,θ,Nat.cast_add,Nat.cast_ofNat] using circle_root_pow (u μ) (n+3) (by omega)
  have hconj : gaugeAct (fun _ : Site 4 n => q⁻¹) (WilsonFlatGauge.holonomySeam (WilsonFlatGauge.fundamentalHolonomy V hV))=
      WilsonFlatGauge.holonomySeam (fun μ => cartanHom (u μ)) := by
    funext l
    dsimp only [gaugeAct,WilsonFlatGauge.holonomySeam]
    split_ifs
    · simpa only [inv_inv] using hu l.2
    · group
  have hseam : WilsonFlatGauge.holonomySeam (fun μ => cartanHom (u μ))=seamField n b := by
    funext l
    simp only [WilsonFlatGauge.holonomySeam,seamField,seam]
    split_ifs
    · rw [hb]
    · exact (map_one cartanHom).symm
  refine ⟨seamFrame n b*((fun _ : Site 4 n => q⁻¹)*WilsonFlatGauge.gaugeFrame V hV),θ,?_,?_⟩
  · intro μ
    have hN : 0<(n+3 : ℝ) := by positivity
    dsimp only [θ]
    rw [abs_div,abs_of_pos hN]
    exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi (u μ : ℂ)) hN.le
  change gaugeAct (seamFrame n b*((fun _ : Site 4 n => q⁻¹)*WilsonFlatGauge.gaugeFrame V hV)) V=constantField n b
  rw [SU2WilsonAveragedHaarFrames.gaugeAct_comp,SU2WilsonAveragedHaarFrames.gaugeAct_comp,
    WilsonFlatGauge.gaugeAct_eq_holonomySeam,hconj,hseam,gauge_seamField]

/-- The flat Wilson action hypothesis supplies the full constant-Cartan gauge normal form. -/
theorem exists_gauge_cartan_of_zero_action (n : ℕ) (V : Link 4 n → SU2)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    ∃g : Site 4 n → SU2, ∃θ : Fin 4 → ℝ,
      (∀μ,|θ μ|≤Real.pi/(n+3 : ℝ)) ∧
      gaugeAct g V=constantField n (fun μ => Circle.exp (θ μ)) :=
  exists_gauge_cartan n V (WilsonFlatKineticComparison.flat_holonomy V hV)

/-- The complete generated relative density retains exact gauge symmetry and its normalizer. -/
lemma relativeDensity_gauge (n j : ℕ) (β α : ℝ) (g : Site 4 n → SU2) (V : Link 4 n → SU2) :
    SU2WilsonAveragedLaplace.relativeDensity n j β α (gaugeAct g V)=
      SU2WilsonAveragedLaplace.relativeDensity n j β α V := by
  have hh := SU2WilsonAveragedGauge.chain_density_gauge n (α*β) (j+1)
    (SU2WilsonAveragedBlock.wilsonDensity (scaleIndex n j) β)
    (fun gf U => SU2WilsonAssembly.ScaleTwo.fineDensity_gauge (scaleIndex n j) β gf U) g V
  dsimp only [SU2WilsonAveragedLaplace.relativeDensity,ContinuousMap.coe_mk]
  rw [hh]

/-- One background gauge and angles give exact generated values for every depth and coupling. -/
theorem exists_cartan_reduction (n : ℕ) (V : Link 4 n → SU2)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    ∃g : Site 4 n → SU2, ∃θ : Fin 4 → ℝ,
      (∀μ,|θ μ|≤Real.pi/(n+3 : ℝ)) ∧
      gaugeAct g V=constantField n (fun μ => Circle.exp (θ μ)) ∧
      (∀j β α,SU2WilsonAveragedLaplace.relativeDensity n j β α V=
        SU2WilsonAveragedLaplace.relativeDensity n j β α (constantField n (fun μ => Circle.exp (θ μ)))) ∧
      (∀j β α,SU2WilsonAveragedLaplace.generatedFreeEnergy n j β α V=
        SU2WilsonAveragedLaplace.generatedFreeEnergy n j β α (constantField n (fun μ => Circle.exp (θ μ)))) := by
  obtain ⟨g,θ,hθ,hg⟩ := exists_gauge_cartan_of_zero_action n V hV
  refine ⟨g,θ,hθ,hg,?_,?_⟩
  · intro j β α
    rw [←hg]
    exact (relativeDensity_gauge n j β α g V).symm
  · intro j β α
    rw [←hg]
    exact (SU2WilsonAveragedLimit.generatedFreeEnergy_gauge n j β α g V).symm

end Mettapedia.QuantumTheory.YangMills.SU2FlatGauge
