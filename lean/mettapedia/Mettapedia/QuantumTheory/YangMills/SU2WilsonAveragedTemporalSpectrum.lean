import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedTemporalBounds
import Mettapedia.ProbabilityTheory.GaussianStieltjesDeterminant
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Signed spectrum of the actual Wilson temporal determinant polynomial

The positive center residue and two rows per spatial alias give an explicit
cleared block matrix. At nonsingular constants its roots are those of a
finite Hermitian matrix. The complete fine Maxwell product and
coarse gauge factor equal the cleared block determinant with the exact
factor `2 * 4^(L^3)` on generic unit phases.

Four distinct actual spatial aliases provide nine pole coordinates below
`exp(32)` at every cell size `L >= 2`. The perturbation acts through three
coordinates. For `0 < alpha <= 1/(104*exp(32))`, fixed before cell size,
spatial phases, depth and temporal extent, the proved coercive interval
excludes roots in `[-exp(32),1)`. Every negative root has a positive partner
no farther from the physical interval. Signed cyclic products then give
periodic-reference norm comparison for the complete temporal polynomial.
Positive regularization and continuity remove any nonsingularity assumption
on the constant matrix. The actual accumulated Wilson noise coefficients
discharge the coefficient hypotheses at every positive dyadic depth.

The coarse phase components used for the residue coordinates are nontrivial.
The cyclic polynomial is defined at every temporal phase, including its
periodic endpoint. Its identification with the physical geometric-mean
profile at degenerate phases and with the full harmonic-corrected Wilson
determinant remains separate. No finite-temperature Haar entropy inequality
or nonlinear stability conclusion is asserted here.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
noncomputable section
open Finset Filter
open scoped Classical Matrix ComplexOrder Topology

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedTemporalSpectrum
open SU2WilsonAveragedTemporal SU2WilsonAveragedGaussianNoise
open Mettapedia.ProbabilityTheory.GaussianCyclicElimination
open Mettapedia.ProbabilityTheory.GaussianStieltjesDeterminant

abbrev PoleIndex (L : ℕ) := Unit ⊕ ((Fin 3 → AddChar (ZMod L) ℂ) × Fin 2)

def actualPoles (L : ℕ) [NeZero L] (z : Fin 4 → ℂ) : PoleIndex L → ℝ
  | .inl _=>1
  | .inr e=>(aliasPole L z e.1).re

def actualRows (L : ℕ) [NeZero L] (α A B : ℝ) (z : Fin 4 → ℂ) : Matrix (PoleIndex L) (Fin 3) ℂ
  | .inl _,μ=>(Real.sqrt (temporalCenterResidue L α A B z).re:ℂ)*star (spatialGradient L z μ)
  | .inr e,μ=>aliasScaledRows L z e.1 e.2 μ

lemma actualRows_inl (L : ℕ) [NeZero L] (α A B : ℝ) (z : Fin 4 → ℂ) (i : Unit) (μ : Fin 3) :
    actualRows L α A B z (.inl i) μ=
      (Real.sqrt (temporalCenterResidue L α A B z).re:ℂ)*star (spatialGradient L z μ) := rfl

lemma actualRows_inr (L : ℕ) [NeZero L] (α A B : ℝ) (z : Fin 4 → ℂ)
    (σ : Fin 3 → AddChar (ZMod L) ℂ) (k : Fin 2) (μ : Fin 3) :
    actualRows L α A B z (.inr (σ,k)) μ=aliasScaledRows L z σ k μ := rfl

lemma poleIndex_card (L : ℕ) [NeZero L] : Fintype.card (PoleIndex L)=1+2*L^3 := by
  simp only [PoleIndex,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,Fintype.card_pi,
    AddChar.card_eq,ZMod.card,prod_const,card_univ,Fintype.card_fin]
  ring

lemma aliasPole_eq_real (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hgeneric : ∀μ,1-(z μ)^L≠0) (σ : Fin 3 → AddChar (ZMod L) ℂ) :
    aliasPole L z σ=((aliasPole L z σ).re:ℂ) := by
  exact Complex.eq_re_of_ofReal_le (cyclePole_gt_one L _
    (massRadius_pos _ (spatialAliasMassReal_pos L z hgeneric σ))
    (massRadius_lt_one _ (spatialAliasMassReal_pos L z hgeneric σ))).le

lemma actualPoles_ge_one (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hgeneric : ∀μ,1-(z μ)^L≠0) (i : PoleIndex L) : 1≤actualPoles L z i := by
  cases i with
  | inl _=>exact le_rfl
  | inr e=>
    have h:=cyclePole_gt_one L _
      (massRadius_pos _ (spatialAliasMassReal_pos L z hgeneric e.1))
      (massRadius_lt_one _ (spatialAliasMassReal_pos L z hgeneric e.1))
    exact h.le.1

/-- The actual one-center/two-row residue representation is exactly the
finite resolvent matrix, with no unproved factor or rank hypothesis. -/
theorem actualRows_resolvent_gram (L : ℕ) [NeZero L] (α A B : ℝ) (hα : 0<α) (hAB : 0≤A+B)
    (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) (X : ℂ) :
    (actualRows L α A B z)ᴴ*Matrix.diagonal (fun i=>(((actualPoles L z i:ℝ):ℂ)-X)⁻¹)*
      actualRows L α A B z=
      (temporalCenterResidue L α A B z/(1-X)) • spatialRankOne L z+
      ∑σ : Fin 3 → AddChar (ZMod L) ℂ,
        (aliasResidueScale L z σ/(aliasPole L z σ-X)) • aliasResidueMatrix L z σ := by
  ext i j
  have hcenter :
      star ((Real.sqrt (temporalCenterResidue L α A B z).re:ℂ)*star (spatialGradient L z i))*
        (1-X)⁻¹*((Real.sqrt (temporalCenterResidue L α A B z).re:ℂ)*star (spatialGradient L z j))=
      (temporalCenterResidue L α A B z/(1-X))*spatialRankOne L z i j := by
    have hs:=nonnegative_complex_sqrt_square (temporalCenterResidue L α A B z)
      (temporalCenterResidue_pos L α A B hα hAB z hz hgeneric).le
    have hstar : star (Real.sqrt (temporalCenterResidue L α A B z).re:ℂ)=
        (Real.sqrt (temporalCenterResidue L α A B z).re:ℂ):=by simp
    calc
      _=(Real.sqrt (temporalCenterResidue L α A B z).re:ℂ)^2*
          (1-X)⁻¹*spatialGradient L z i*star (spatialGradient L z j) := by
        simp only [star_mul,star_star,hstar]
        ring
      _=_:=by rw [hs];simp only [spatialRankOne,Matrix.vecMulVec_apply,Pi.star_apply,div_eq_mul_inv];ring
  have halias (σ : Fin 3 → AddChar (ZMod L) ℂ) :
      (∑k : Fin 2,star (aliasScaledRows L z σ k i)*
        (aliasPole L z σ-X)⁻¹*aliasScaledRows L z σ k j)=
      (aliasResidueScale L z σ/(aliasPole L z σ-X))*aliasResidueMatrix L z σ i j := by
    calc
      _=(aliasPole L z σ-X)⁻¹*((aliasScaledRows L z σ)ᴴ*aliasScaledRows L z σ) i j := by
        rw [Matrix.mul_apply,mul_sum]
        apply sum_congr rfl
        intro k _
        rw [Matrix.conjTranspose_apply]
        ring
      _=_:=by rw [aliasScaledRows_gram L z hz hgeneric σ];simp only [Matrix.smul_apply,smul_eq_mul];ring
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Fintype.sum_sum_type,
    Fintype.sum_prod_type,actualRows_inl,actualRows_inr,actualPoles,Matrix.add_apply,Matrix.smul_apply,
    Matrix.sum_apply,smul_eq_mul]
  simp only [sum_const,card_univ,Fintype.card_unit,one_smul]
  simp_rw [←aliasPole_eq_real L z hgeneric,halias]
  simp only [Complex.ofReal_one]
  exact congrArg₂ (fun a b : ℂ=>a+b) hcenter rfl


lemma actual_resolvent_eq (L : ℕ) [NeZero L] (α A B : ℝ) (hα : 0<α) (hAB : 0≤A+B)
    (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (X : ℂ) (hX : 1-X≠0) :
    resolventMatrix (temporalStieltjesConstant L α A B z) (actualRows L α A B z) (actualPoles L z) X=
      temporalContinuation L α A B z X := by
  rw [resolventMatrix,actualRows_resolvent_gram L α A B hα hAB z hz hgeneric,
    temporalContinuation_stieltjes L α A B (ne_of_gt hα) z X hX]
  abel

lemma actualPole_product (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hgeneric : ∀μ,1-(z μ)^L≠0) (X : ℂ) :
    (∏i : PoleIndex L,(((actualPoles L z i:ℝ):ℂ)-X))=
      (1-X)*∏σ : Fin 3 → AddChar (ZMod L) ℂ,(aliasPole L z σ-X)^2 := by
  simp only [PoleIndex,Fintype.prod_sum_type,Fintype.prod_prod_type,actualPoles,
    prod_const,card_univ,Fintype.card_unit,Fintype.card_fin,pow_one,Complex.ofReal_one]
  simp_rw [←aliasPole_eq_real L z hgeneric]

lemma unit_cycleCos_lt_one (q : ℂ) (hq : ‖q‖=1) (h1 : 1-q≠0) : cycleCos q<1 := by
  have hp:=unit_cycleSymbol_pos hq h1
  rw [cycleSymbol_eq_cos,unit_cycleCos_eq_re q hq] at hp
  have hR : 0<2*(1-q.re):=by exact_mod_cast hp
  rw [unit_cycleCos_eq_re q hq]
  exact_mod_cast (show q.re<1 by linarith)

/-- The complete actual resolvent has this exact finite block determinant,
including its center pole and two copies of every spatial pole. -/
theorem actual_blockMatrix_det (L : ℕ) [NeZero L] (α A B : ℝ) (hα : 0<α) (hAB : 0≤A+B)
    (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) :
    (blockMatrix (temporalStieltjesConstant L α A B z) (actualRows L α A B z) (actualPoles L z)
      (cycleCos ((z 0)^L))).det=
      (1-cycleCos ((z 0)^L))*(∏σ : Fin 3 → AddChar (ZMod L) ℂ,
        (aliasPole L z σ-cycleCos ((z 0)^L))^2)*(cyclicTemporalMatrix L α A B z).det := by
  have hx : cycleCos ((z 0)^L)<1:=
    unit_cycleCos_lt_one _ (by rw [norm_pow,hz,one_pow]) (hgeneric 0)
  have hT (i : PoleIndex L) : ((actualPoles L z i:ℝ):ℂ)-cycleCos ((z 0)^L)≠0 := by
    have ht : (1:ℂ)≤(actualPoles L z i:ℝ):=by exact_mod_cast actualPoles_ge_one L z hgeneric i
    exact ne_of_gt (sub_pos.mpr (lt_of_lt_of_le hx ht))
  rw [blockMatrix_det_resolvent _ _ _ _ hT,
    actual_resolvent_eq L α A B hα hAB z hz hgeneric _ (ne_of_gt (sub_pos.mpr hx)),
    temporalContinuation_unit_phase L α A B z hz hgeneric,actualPole_product L z hgeneric]


lemma cyclic_prod_split (L : ℕ) [NeZero L] (f : (Fin 4 → AddChar (ZMod L) ℂ) → ℂ) :
    (∏ξ,f ξ)=∏σ : Fin 3 → AddChar (ZMod L) ℂ,∏χ : AddChar (ZMod L) ℂ,f (Fin.cons χ σ) := by
  rw [←Equiv.prod_comp (Fin.consEquiv (fun _ : Fin 4=>AddChar (ZMod L) ℂ)) f,
    Fintype.prod_prod_type,Finset.prod_comm]
  rfl

/-- Every finest Maxwell factor in one coarse alias fiber, retaining its
massive time-cycle factor and its square. -/
theorem actual_fineAlias_product (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) :
    (∏ξ : Fin 4 → AddChar (ZMod L) ℂ,
      (∑μ : Fin 4,cycleSymbol (z μ*ξ μ 1))^2)=
      (4:ℂ)^(L^3)*∏σ : Fin 3 → AddChar (ZMod L) ℂ,
        (aliasPole L z σ-cycleCos ((z 0)^L))^2 := by
  rw [cyclic_prod_split]
  have he (σ : Fin 3 → AddChar (ZMod L) ℂ) :
      (∏χ : AddChar (ZMod L) ℂ,
        (∑μ : Fin 4,cycleSymbol (z μ*(Fin.cons χ σ : Fin 4 → AddChar (ZMod L) ℂ) μ 1))^2)=
      4*(aliasPole L z σ-cycleCos ((z 0)^L))^2 := by
    have hsum (χ : AddChar (ZMod L) ℂ) :
        (∑μ : Fin 4,cycleSymbol (z μ*(Fin.cons χ σ : Fin 4 → AddChar (ZMod L) ℂ) μ 1))=
          cycleSymbol (z 0*χ 1)+spatialAliasMass L z σ := by
      rw [Fin.sum_univ_succ]
      rfl
    simp_rw [hsum]
    rw [prod_pow]
    have ha:=real_massive_character_product_pole L (spatialAliasMassReal L z σ)
      (spatialAliasMassReal_pos L z hgeneric σ) (z 0) (hz 0)
    have hr : spatialAliasMass L z σ=(spatialAliasMassReal L z σ:ℂ):=
      spatialAliasMass_eq_real L z hz σ
    simp_rw [hr,add_comm (cycleSymbol _) (spatialAliasMassReal L z σ:ℂ)]
    rw [ha]
    change (2*(aliasPole L z σ-cycleCos ((z 0)^L)))^2=_
    ring
  simp_rw [he]
  rw [prod_mul_distrib]
  simp only [prod_const,card_univ,Fintype.card_pi,AddChar.card_eq,ZMod.card,
    Fintype.card_fin]

/-- The scalar factor used by the actual Wilson conditional determinant is
exactly the cleared Hermitian block determinant, including all fine factors. -/
theorem actual_fineAlias_gauge_factor (L : ℕ) [NeZero L] (α A B : ℝ) (hα : 0<α) (hAB : 0≤A+B)
    (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) :
    (∏ξ : Fin 4 → AddChar (ZMod L) ℂ,
      (∑μ : Fin 4,cycleSymbol (z μ*ξ μ 1))^2)*
        SU2WilsonAveragedGaugePropagator.modeDetFactor (fun μ=>(z μ)^L-1) (cyclicPropagator L α A B z)=
      2*(4:ℂ)^(L^3)*(blockMatrix (temporalStieltjesConstant L α A B z)
        (actualRows L α A B z) (actualPoles L z) (cycleCos ((z 0)^L))).det := by
  rw [actual_fineAlias_product L z hz hgeneric,
    ←cyclicTemporalMatrix_det L α A B z hz hgeneric,
    actual_blockMatrix_det L α A B hα hAB z hz hgeneric,cycleSymbol_eq_cos]
  ring

lemma temporalNoiseContinuation_zero_hermitian (L : ℕ) (α A B : ℝ)
    (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) :
    (temporalNoiseContinuation L α A B z 0).IsHermitian := by
  apply Matrix.IsHermitian.add
  · apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    rw [unit_cycleCos_eq_re _ (by rw [norm_pow,hz,one_pow])]
    simp [isSelfAdjoint_iff]
  · apply (Matrix.posSemidef_vecMulVec_self_star (spatialGradient L z)).1.smul
    simp [isSelfAdjoint_iff]

/-- Hermiticity of the actual constant follows from the physical continued
matrix at zero minus the explicit positive-residue Gram matrix. -/
theorem actual_constant_hermitian (L : ℕ) [NeZero L] (α A B : ℝ) (hα : 0<α) (hAB : 0≤A+B)
    (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) :
    (temporalStieltjesConstant L α A B z).IsHermitian := by
  have hM : (temporalContinuation L α A B z 0).IsHermitian:=
    (bareTemporalContinuation_posSemidef L z hz hgeneric 0 (by norm_num) (by norm_num)).1.add
      (temporalNoiseContinuation_zero_hermitian L α A B z hz)
  have hG : ((actualRows L α A B z)ᴴ*
      Matrix.diagonal (fun i=>((actualPoles L z i:ℂ)-0)⁻¹)*actualRows L α A B z).IsHermitian := by
    apply Matrix.isHermitian_conjTranspose_mul_mul
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    simp [isSelfAdjoint_iff]
  have he : temporalStieltjesConstant L α A B z=temporalContinuation L α A B z 0-
      (actualRows L α A B z)ᴴ*Matrix.diagonal (fun i=>((actualPoles L z i:ℂ)-0)⁻¹)*
        actualRows L α A B z := by
    rw [←actual_resolvent_eq L α A B hα hAB z hz hgeneric 0 (by norm_num),resolventMatrix]
    abel
  rw [he]
  exact hM.sub hG

/-- At every actual cell size and depth the explicit spectral matrix has
at most three negative eigenvalues, counted with multiplicity. Identifying
these with the cleared polynomial uses a nonsingular constant; positivity
of that constant is not assumed. -/
theorem actual_negative_card_le_three (L : ℕ) [NeZero L] (α A B : ℝ) (hα : 0<α) (hAB : 0≤A+B)
    (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) :
    #{i : PoleIndex L | (spectralMatrix_hermitian _ (actual_constant_hermitian L α A B hα hAB z hz hgeneric)
      (actualRows L α A B z) (actualPoles L z)).eigenvalues i<0}≤3 := by
  simpa only [Fintype.card_fin] using spectralMatrix_negative_card_le
    (temporalStieltjesConstant L α A B z) (actual_constant_hermitian L α A B hα hAB z hz hgeneric)
    (actualRows L α A B z) (actualPoles L z) (fun i=>le_trans (by norm_num) (actualPoles_ge_one L z hgeneric i))


def principalFinePhase (L : ℕ) (q : ℂ) : ℂ:=Complex.exp (((q.arg/(L:ℝ):ℝ):ℂ)*Complex.I)

def cellPhaseRoot (L : ℕ) : ℂ:=Complex.exp (2*Real.pi*Complex.I/(L:ℂ))

def lowSpatialPhase (L : ℕ) (z : Fin 4 → ℂ) (e : Option (Fin 3)) (μ : Fin 3) : ℂ:=
  principalFinePhase L ((z μ.succ)^L)/(if e=some μ then cellPhaseRoot L else 1)

lemma principalFinePhase_norm (L : ℕ) (q : ℂ) : ‖principalFinePhase L q‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma principalFinePhase_ne_zero (L : ℕ) (q : ℂ) : principalFinePhase L q≠0 :=
  Complex.exp_ne_zero _

lemma principalFinePhase_power (L : ℕ) [NeZero L] (q : ℂ) (hq : ‖q‖=1) :
    (principalFinePhase L q)^L=q := by
  unfold principalFinePhase
  rw [←Complex.exp_nat_mul]
  have hL : (L:ℂ)≠0:=by exact_mod_cast NeZero.ne L
  have he : (L:ℂ)*(((q.arg/(L:ℝ):ℝ):ℂ)*Complex.I)=(q.arg:ℂ)*Complex.I:=by
    push_cast
    field_simp
  rw [he]
  have h:=Complex.norm_mul_exp_arg_mul_I q
  simpa only [hq,Complex.ofReal_one,one_mul] using h

lemma cellPhaseRoot_power (L : ℕ) [NeZero L] : (cellPhaseRoot L)^L=1 :=
  (Complex.isPrimitiveRoot_exp L (NeZero.ne L)).pow_eq_one

lemma cellPhaseRoot_ne_one (L : ℕ) (hL : 2≤L) : cellPhaseRoot L≠1 :=
  (Complex.isPrimitiveRoot_exp L (by omega)).ne_one (by omega)

lemma lowSpatialPhase_power (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (e : Option (Fin 3)) (μ : Fin 3) :
    (lowSpatialPhase L z e μ)^L=(z μ.succ)^L := by
  unfold lowSpatialPhase
  rw [div_pow,principalFinePhase_power L _ (by rw [norm_pow,hz,one_pow])]
  split_ifs <;> simp only [cellPhaseRoot_power,one_pow,div_one]

lemma nontrivial_shift_ne (L : ℕ) (hL : 2≤L) (q : ℂ) (hq : q≠0) :
    q/cellPhaseRoot L≠q := by
  intro he
  have hm : q=q*cellPhaseRoot L:=(div_eq_iff (Complex.exp_ne_zero _)).mp he
  apply cellPhaseRoot_ne_one L hL
  apply mul_left_cancel₀ hq
  simpa only [mul_one] using hm.symm

lemma lowSpatialPhase_injective (L : ℕ) (hL : 2≤L) (z : Fin 4 → ℂ) :
    Function.Injective (lowSpatialPhase L z) := by
  intro e f h
  cases e with
  | none=>
    cases f with
    | none=>rfl
    | some μ=>
      have he:=congrFun h μ
      have hp:=nontrivial_shift_ne L hL (principalFinePhase L ((z μ.succ)^L))
        (principalFinePhase_ne_zero L _)
      exact (hp (by simpa [lowSpatialPhase] using he.symm)).elim
  | some μ=>
    cases f with
    | none=>
      have he:=congrFun h μ
      have hp:=nontrivial_shift_ne L hL (principalFinePhase L ((z μ.succ)^L))
        (principalFinePhase_ne_zero L _)
      exact (hp (by simpa [lowSpatialPhase] using he)).elim
    | some ν=>
      by_cases hμν : μ=ν
      · exact congrArg some hμν
      · have he:=congrFun h μ
        have hp:=nontrivial_shift_ne L hL (principalFinePhase L ((z μ.succ)^L))
          (principalFinePhase_ne_zero L _)
        exact (hp (by simpa only [lowSpatialPhase,Option.some.injEq,Ne.symm hμν,ite_false,ite_true,div_one] using he)).elim


lemma lowSpatialPhase_eq_exp (L : ℕ) (z : Fin 4 → ℂ) (e : Option (Fin 3)) (μ : Fin 3) :
    lowSpatialPhase L z e μ=Complex.exp
      ((((((z μ.succ)^L).arg-(if e=some μ then 2*Real.pi else 0))/(L:ℝ):ℝ):ℂ)*Complex.I) := by
  unfold lowSpatialPhase principalFinePhase cellPhaseRoot
  by_cases he : e=some μ
  · simp only [he,ite_true]
    rw [←Complex.exp_sub]
    congr 1
    push_cast
    ring
  · simp only [he,ite_false,sub_zero,div_one]

lemma lowSpatialPhase_coordinate_bound (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (e : Option (Fin 3)) (μ : Fin 3) :
    ((L:ℝ)*‖lowSpatialPhase L z e μ-1‖)^2≤
      Real.pi^2+(if e=some μ then 8*Real.pi^2 else 0) := by
  have hL : 0<(L:ℝ):=by exact_mod_cast NeZero.pos L
  have harg:=Complex.abs_arg_le_pi ((z μ.succ)^L)
  have hn : (L:ℝ)*‖lowSpatialPhase L z e μ-1‖≤
      |((z μ.succ)^L).arg-(if e=some μ then 2*Real.pi else 0)| := by
    rw [lowSpatialPhase_eq_exp]
    have he:=Real.norm_exp_I_mul_ofReal_sub_one_le
      (x:=(((z μ.succ)^L).arg-(if e=some μ then 2*Real.pi else 0))/(L:ℝ))
    calc
      _≤(L:ℝ)*‖(((z μ.succ)^L).arg-(if e=some μ then 2*Real.pi else 0))/(L:ℝ)‖ := by
        apply mul_le_mul_of_nonneg_left _ hL.le
        rw [mul_comm _ Complex.I]
        exact he
      _=_:=by rw [Real.norm_eq_abs,abs_div,abs_of_pos hL];field_simp
  have hp : 0≤(L:ℝ)*‖lowSpatialPhase L z e μ-1‖:=by positivity
  by_cases he : e=some μ
  · simp only [he,ite_true] at hn hp ⊢
    have hb : |((z μ.succ)^L).arg-2*Real.pi|≤3*Real.pi := by
      have ht:=abs_sub ((z μ.succ)^L).arg (2*Real.pi)
      rw [abs_of_pos (by positivity : 0<2*Real.pi)] at ht
      linarith
    have hπ:=Real.pi_pos
    nlinarith
  · simp only [he,ite_false,sub_zero,add_zero] at hn hp ⊢
    have hπ:=Real.pi_pos
    nlinarith

lemma lowSpatialPhase_mass_bound (L : ℕ) [NeZero L] (z : Fin 4 → ℂ) (e : Option (Fin 3)) :
    (L:ℝ)^2*(∑μ : Fin 3,‖lowSpatialPhase L z e μ-1‖^2)≤11*Real.pi^2 := by
  calc
    _=∑μ : Fin 3,((L:ℝ)*‖lowSpatialPhase L z e μ-1‖)^2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro μ _
      ring
    _≤∑μ : Fin 3,(Real.pi^2+(if e=some μ then 8*Real.pi^2 else 0)):=
      sum_le_sum (fun μ _=>lowSpatialPhase_coordinate_bound L z e μ)
    _≤11*Real.pi^2 := by
      cases e with
      | none=>simp [sum_add_distrib] <;> nlinarith [sq_nonneg Real.pi]
      | some μ=>simp [sum_add_distrib] <;> nlinarith

lemma lowSpatialPhase_ratio_power (L : ℕ) [NeZero L] (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (e : Option (Fin 3)) (μ : Fin 3) :
    (lowSpatialPhase L z e μ/z μ.succ)^L=1 := by
  rw [div_pow,lowSpatialPhase_power L z hz]
  exact div_self (pow_ne_zero L (unit_phase_ne_zero (hz μ.succ)))

def lowSpatialAlias (L : ℕ) [NeZero L] (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1)
    (e : Option (Fin 3)) (μ : Fin 3) : AddChar (ZMod L) ℂ:=
  (characterRootEquiv L).symm
    ⟨lowSpatialPhase L z e μ/z μ.succ,lowSpatialPhase_ratio_power L z hz e μ⟩

lemma lowSpatialAlias_phase (L : ℕ) [NeZero L] (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1)
    (e : Option (Fin 3)) (μ : Fin 3) :
    z μ.succ*lowSpatialAlias L z hz e μ 1=lowSpatialPhase L z e μ := by
  rw [lowSpatialAlias,characterRootEquiv_symm_apply]
  field_simp [unit_phase_ne_zero (hz μ.succ)]

lemma lowSpatialAlias_injective (L : ℕ) [NeZero L] (hL : 2≤L)
    (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) : Function.Injective (lowSpatialAlias L z hz) := by
  intro e f hef
  apply lowSpatialPhase_injective L hL z
  funext μ
  rw [←lowSpatialAlias_phase L z hz e μ,←lowSpatialAlias_phase L z hz f μ,hef]

lemma lowSpatialAlias_pole_lt (L : ℕ) [NeZero L] (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1)
    (hgeneric : ∀μ,1-(z μ)^L≠0) (e : Option (Fin 3)) :
    (aliasPole L z (lowSpatialAlias L z hz e)).re<Real.exp 32 := by
  have hm : (L:ℝ)^2*spatialAliasMassReal L z (lowSpatialAlias L z hz e)≤11*Real.pi^2 := by
    simpa only [spatialAliasMassReal,lowSpatialAlias_phase] using lowSpatialPhase_mass_bound L z e
  have h:=cyclePole_bounded_mass L _ (spatialAliasMassReal_pos L z hgeneric _) hm
  have he : aliasPole L z (lowSpatialAlias L z hz e)=
      ((((massRadius (spatialAliasMassReal L z (lowSpatialAlias L z hz e)))^L+
        ((massRadius (spatialAliasMassReal L z (lowSpatialAlias L z hz e)))^L)⁻¹)/2:ℝ):ℂ) := by
    unfold aliasPole cyclePole
    push_cast
    rfl
  rw [he,Complex.ofReal_re]
  exact h


/-- The center pole and two copies of four distinct actual spatial aliases
provide nine pole coordinates below the fixed threshold. -/
theorem actual_pole_low_card_ge_nine (L : ℕ) [NeZero L] (hL : 2≤L)
    (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) :
    9≤#{i : PoleIndex L | actualPoles L z i≤Real.exp 32} := by
  let I:=Unit ⊕ (Option (Fin 3) × Fin 2)
  let f : I → PoleIndex L
    | .inl _=>.inl ()
    | .inr e=>.inr (lowSpatialAlias L z hz e.1,e.2)
  have hi : Function.Injective f := by
    intro a b hab
    cases a with
    | inl a=>
      cases b with
      | inl b=>exact congrArg Sum.inl (Subsingleton.elim _ _)
      | inr b=>simp [f] at hab
    | inr a=>
      cases b with
      | inl b=>simp [f] at hab
      | inr b=>
        have he : (lowSpatialAlias L z hz a.1,a.2)=(lowSpatialAlias L z hz b.1,b.2):=
          Sum.inr.inj hab
        apply congrArg Sum.inr
        apply Prod.ext
        · exact lowSpatialAlias_injective L hL z hz (congrArg Prod.fst he)
        · exact (Prod.mk.inj he).2
  have hl (i : I) : actualPoles L z (f i)≤Real.exp 32 := by
    cases i with
    | inl _=>exact (Real.one_lt_exp_iff.mpr (by norm_num)).le
    | inr e=>exact (lowSpatialAlias_pole_lt L z hz hgeneric e.1).le
  let g : I → {i // i∈univ.filter (fun i : PoleIndex L=>actualPoles L z i≤Real.exp 32)}:=
    fun i=>⟨f i,mem_filter.mpr ⟨mem_univ _,hl i⟩⟩
  have hg : Function.Injective g:=fun _ _ h=>hi (congrArg Subtype.val h)
  have hc:=Fintype.card_le_of_injective g hg
  simpa only [I,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_unit,
    Fintype.card_fin,Fintype.card_coe] using hc

/-- Positive regularization only changes the explicit constant matrix. -/
def regularizedConstant (L : ℕ) [NeZero L] (α A B ε : ℝ) (z : Fin 4 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ:=
  temporalStieltjesConstant L α A B z+(ε:ℂ) • 1

lemma regularizedConstant_hermitian (L : ℕ) [NeZero L] (α A B ε : ℝ) (hα : 0<α) (hAB : 0≤A+B)
    (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) :
    (regularizedConstant L α A B ε z).IsHermitian :=
  (actual_constant_hermitian L α A B hα hAB z hz hgeneric).add
    (Matrix.isHermitian_one.smul (by simp [isSelfAdjoint_iff]))

lemma regularized_resolvent_eq (L : ℕ) [NeZero L] (α A B ε : ℝ) (hα : 0<α) (hAB : 0≤A+B)
    (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0) (X : ℂ) (hX : 1-X≠0) :
    resolventMatrix (regularizedConstant L α A B ε z) (actualRows L α A B z) (actualPoles L z) X=
      temporalContinuation L α A B z X+(ε:ℂ) • 1 := by
  rw [←actual_resolvent_eq L α A B hα hAB z hz hgeneric X hX]
  unfold resolventMatrix regularizedConstant
  abel

/-- Actual coercivity excludes every regularized Hermitian eigenvalue in
[-R,1); singular regularized constants are explicitly excluded here. -/
theorem regularized_eigenvalue_exclusion (R α : ℝ) (hR : 0<R) (hα : 0<α)
    (hsmall : α≤1/(104*R)) (A B ε : ℝ) (hB : 0≤B) (hA : 14*B≤A) (hAB : 1≤A-B) (hε : 0≤ε)
    (L : ℕ) [NeZero L] (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (hunit : IsUnit (regularizedConstant L α A B ε z).det) (i : PoleIndex L) :
    let hC:=regularizedConstant_hermitian L α A B ε hα (by linarith) z hz hgeneric
    let hH:=spectralMatrix_hermitian _ hC (actualRows L α A B z) (actualPoles L z)
    hH.eigenvalues i < -R ∨ 1≤hH.eigenvalues i := by
  dsimp only
  let hC:=regularizedConstant_hermitian L α A B ε hα (show 0≤A+B by linarith) z hz hgeneric
  let H:=spectralMatrix (regularizedConstant L α A B ε z) (actualRows L α A B z) (actualPoles L z)
  let hH : H.IsHermitian:=spectralMatrix_hermitian _ hC (actualRows L α A B z) (actualPoles L z)
  change hH.eigenvalues i < -R ∨ 1≤hH.eigenvalues i
  by_contra hn
  have hx : -R≤hH.eigenvalues i:=le_of_not_gt (fun h=>hn (Or.inl h))
  have hx1 : hH.eigenvalues i<1:=lt_of_not_ge (fun h=>hn (Or.inr h))
  have hT (k : PoleIndex L) : (actualPoles L z k:ℂ)-(hH.eigenvalues i:ℂ)≠0 := by
    exact_mod_cast ne_of_gt (sub_pos.mpr (lt_of_lt_of_le hx1 (actualPoles_ge_one L z hgeneric k)))
  have hM:=temporalContinuation_posDef_interval R α hR hα hsmall A B hB hA hAB L z hz hgeneric _ hx hx1
  have hMe:=hM.add_posSemidef (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hε))
  have hnonzero : (blockMatrix (regularizedConstant L α A B ε z) (actualRows L α A B z)
      (actualPoles L z) (hH.eigenvalues i:ℂ)).det≠0 := by
    rw [blockMatrix_det_resolvent,regularized_resolvent_eq L α A B ε hα (by linarith) z hz hgeneric _
      (by exact_mod_cast ne_of_gt (sub_pos.mpr hx1))]
    · exact mul_ne_zero (prod_ne_zero_iff.mpr (fun k _=>hT k)) (ne_of_gt hMe.det_pos)
    · exact hT
  apply hnonzero
  rw [blockMatrix_det_spectral _ hunit,hermitian_shift_det _ hH]
  have hzprod : (∏k : PoleIndex L,((hH.eigenvalues k:ℂ)-(hH.eigenvalues i:ℂ)))=0:=
    prod_eq_zero (mem_univ i) (sub_self _)
  rw [hzprod,mul_zero]


/-- The explicit actual low poles and the coercive interval give a partner
for every negative root at every cell size, uniformly in positive depth. -/
theorem actual_signed_partner_count (α : ℝ) (hα : 0<α) (hsmall : α≤1/(104*Real.exp 32))
    (A B ε : ℝ) (hB : 0≤B) (hA : 14*B≤A) (hAB : 1≤A-B) (hε : 0≤ε)
    (L : ℕ) [NeZero L] (hL : 2≤L) (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (hunit : IsUnit (regularizedConstant L α A B ε z).det) :
    let hC:=regularizedConstant_hermitian L α A B ε hα (by linarith) z hz hgeneric
    let hH:=spectralMatrix_hermitian _ hC (actualRows L α A B z) (actualPoles L z)
    #{i : PoleIndex L | hH.eigenvalues i<0}≤
      #{i : PoleIndex L | 1≤hH.eigenvalues i ∧ hH.eigenvalues i≤Real.exp 32} := by
  dsimp only
  apply spectralMatrix_signed_card_le
    (regularizedConstant L α A B ε z)
    (regularizedConstant_hermitian L α A B ε hα (by linarith) z hz hgeneric)
    (actualRows L α A B z) (actualPoles L z) (Real.exp 32)
    (Real.one_lt_exp_iff.mpr (by norm_num)).le
    (fun i=>le_trans (by norm_num) (actualPoles_ge_one L z hgeneric i))
  · simpa only [Fintype.card_fin] using actual_pole_low_card_ge_nine L hL z hz hgeneric
  · exact regularized_eigenvalue_exclusion (Real.exp 32) α (Real.exp_pos _) hα hsmall
      A B ε hB hA hAB hε L z hz hgeneric hunit


/-- The complete actual temporal product is no smaller in absolute value
than its periodic reference, first at a nonsingular positive regularization. -/
theorem actual_regularized_cyclic_norm_mono (α : ℝ) (hα : 0<α) (hsmall : α≤1/(104*Real.exp 32))
    (A B ε : ℝ) (hB : 0≤B) (hA : 14*B≤A) (hAB : 1≤A-B) (hε : 0≤ε)
    (L : ℕ) [NeZero L] (hL : 2≤L) (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (hunit : IsUnit (regularizedConstant L α A B ε z).det)
    (N : ℕ) [NeZero N] (w : ℂ) (hw : ‖w‖=1) :
    ‖cyclicBlockProduct N (regularizedConstant L α A B ε z) (actualRows L α A B z) (actualPoles L z) 1‖≤
      ‖cyclicBlockProduct N (regularizedConstant L α A B ε z) (actualRows L α A B z) (actualPoles L z) w‖ := by
  apply cyclicBlockProduct_norm_mono N _ hunit
    (regularizedConstant_hermitian L α A B ε hα (by linarith) z hz hgeneric)
    (actualRows L α A B z) (actualPoles L z) (Real.exp 32)
    (Real.one_lt_exp_iff.mpr (by norm_num)).le
    (regularized_eigenvalue_exclusion (Real.exp 32) α (Real.exp_pos _) hα hsmall
      A B ε hB hA hAB hε L z hz hgeneric hunit)
    (actual_signed_partner_count α hα hsmall A B ε hB hA hAB hε L hL z hz hgeneric hunit) w hw


/-- Uniform temporal determinant comparison for the actual continued Wilson
matrix, with no nonsingularity hypothesis on its constant term. All pole
multiplicities and Maxwell factors remain in the cleared product. -/
theorem actual_cyclic_norm_mono (α : ℝ) (hα : 0<α) (hsmall : α≤1/(104*Real.exp 32))
    (A B : ℝ) (hB : 0≤B) (hA : 14*B≤A) (hAB : 1≤A-B)
    (L : ℕ) [NeZero L] (hL : 2≤L) (z : Fin 4 → ℂ)
    (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^L≠0)
    (N : ℕ) [NeZero N] (w : ℂ) (hw : ‖w‖=1) :
    ‖cyclicBlockProduct N (temporalStieltjesConstant L α A B z) (actualRows L α A B z) (actualPoles L z) 1‖≤
      ‖cyclicBlockProduct N (temporalStieltjesConstant L α A B z) (actualRows L α A B z) (actualPoles L z) w‖ := by
  let C:=temporalStieltjesConstant L α A B z
  let V:=actualRows L α A B z
  let t:=actualPoles L z
  have hC : C.IsHermitian:=actual_constant_hermitian L α A B hα (by linarith) z hz hgeneric
  have he : ∀ᶠε : ℝ in 𝓝[>] 0,
      ‖cyclicBlockProduct N (C+(ε:ℂ) • 1) V t 1‖≤‖cyclicBlockProduct N (C+(ε:ℂ) • 1) V t w‖ := by
    filter_upwards [eventually_isUnit_positive_regularization C hC,self_mem_nhdsWithin] with ε hunit hε
    exact actual_regularized_cyclic_norm_mono α hα hsmall A B ε hB hA hAB hε.le
      L hL z hz hgeneric hunit N w hw
  have hleft := ((continuous_cyclicBlockProduct_regularization N C V t 1).norm.continuousAt
    (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have hright := ((continuous_cyclicBlockProduct_regularization N C V t w).norm.continuousAt
    (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have h:=le_of_tendsto_of_tendsto hleft hright he
  simpa only [Complex.ofReal_zero,zero_smul,add_zero] using h


/-- The actual accumulated Wilson kernel coefficients discharge every
coefficient hypothesis at all positive dyadic depths. The threshold is
fixed before depth, spatial phases and temporal extent. -/
theorem actual_dyadic_cyclic_norm_mono (α : ℝ) (hα : 0<α) (hsmall : α≤1/(104*Real.exp 32))
    (j : ℕ) (z : Fin 4 → ℂ) (hz : ∀μ,‖z μ‖=1) (hgeneric : ∀μ,1-(z μ)^(2^(j+1))≠0)
    (N : ℕ) [NeZero N] (w : ℂ) (hw : ‖w‖=1) :
    ‖cyclicBlockProduct N (temporalStieltjesConstant (2^(j+1)) α (noiseA (j+1)) (noiseB (j+1)) z)
      (actualRows (2^(j+1)) α (noiseA (j+1)) (noiseB (j+1)) z) (actualPoles (2^(j+1)) z) 1‖≤
    ‖cyclicBlockProduct N (temporalStieltjesConstant (2^(j+1)) α (noiseA (j+1)) (noiseB (j+1)) z)
      (actualRows (2^(j+1)) α (noiseA (j+1)) (noiseB (j+1)) z) (actualPoles (2^(j+1)) z) w‖ := by
  have hL : 2≤2^(j+1) := by
    rw [pow_succ]
    have hp:=pow_pos (show (0:ℕ)<2 by decide) j
    omega
  exact actual_cyclic_norm_mono α hα hsmall _ _ (noiseCoefficients_nonneg (j+1)).2
    (noiseA_ge_fourteen_noiseB (j+1)) (noiseA_sub_noiseB_ge (j+1) (by omega))
    _ hL z hz hgeneric N w hw

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedTemporalSpectrum
