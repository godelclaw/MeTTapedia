/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonFlatKineticBounds
import Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingFlat
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedConditionalLocality
/-!
# Uniform polynomial inverses for the Wilson Gaussian conditionals

The finite geometric polynomial approximates a positive precision inverse
with tail q^N/gamma. The complete real current precision has
`gamma = 4*uniformConditionalRate 4`, scale `10+gamma` and
`q = 1-gamma/(10+gamma)` for alpha,delta in [4,8], every volume and depth,
and every flat retained SU(2) field.

At Gaussian penalty four, the actual 49-channel cell precision includes
the full generated prior at every compatible Cartan holonomy, including
resonances. It lies between Gamma and 5, where
`Gamma = uniformConditionalRate 4`. Its inverse polynomial has tail
`(1-Gamma/6)^N/Gamma` and intertwines with the actual physical modes.
The two precision normalizations remain distinct. Counting-norm inverse
approximation alone does not supply a curvature-relative Schur error.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Finset Matrix
open scoped Classical ComplexOrder Matrix Matrix.Norms.L2Operator
namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalPolynomial
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination
open Mettapedia.ProbabilityTheory.FiniteRangeResolvent
open Mettapedia.ProbabilityTheory.GaussianRealRows
open StrongCouplingCrossing SU2WilsonAveragedBlock WilsonFlatGaussianSources
open WilsonFlatKineticBounds SU2WilsonAveragedStiffness

def inversePolynomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (M : ℝ) (N : ℕ) : Matrix ι ι ℂ :=
  ((M⁻¹:ℝ):ℂ) • ∑k∈range N,(1-((M⁻¹:ℝ):ℂ) • H)^k

lemma inverse_sub_polynomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.PosDef) (M : ℝ) (N : ℕ) :
    H⁻¹-inversePolynomial H M N=(1-((M⁻¹:ℝ):ℂ) • H)^N*H⁻¹ := by
  let P : Matrix ι ι ℂ := 1-((M⁻¹:ℝ):ℂ) • H
  have hm : H*H⁻¹=1 := Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit)
  have hg : inversePolynomial H M N=H⁻¹-P^N*H⁻¹ := by
    calc
      _=(∑k∈range N,P^k)*(1-P)*H⁻¹ := by
        simp only [inversePolynomial,P,sub_sub_cancel,Matrix.mul_smul,Matrix.smul_mul,
          Matrix.mul_assoc,hm,Matrix.mul_one]
      _=_ := by rw [geom_sum_mul_neg,sub_mul,one_mul]
  rw [hg]
  abel

lemma inverse_polynomial_tail {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Matrix ι ι ℂ) (hH : H.PosDef) {γ M q : ℝ}
    (hγ : 0<γ) (hlo : ∀v : ι→ℂ,γ*(∑i,‖v i‖^2)≤quadratic H v)
    (hq : 0≤q) (hstep : ‖1-((M⁻¹:ℝ):ℂ) • H‖≤q) (N : ℕ) :
    ‖H⁻¹-inversePolynomial H M N‖≤q^N/γ := by
  rw [inverse_sub_polynomial H hH M N]
  calc
    _≤‖(1-((M⁻¹:ℝ):ℂ) • H)^N‖*‖H⁻¹‖ := norm_mul_le _ _
    _≤q^N*γ⁻¹ := mul_le_mul
      ((norm_pow_le _ N).trans (pow_le_pow_left₀ (norm_nonneg _) hstep N))
      (inverse_norm_le H hH hγ hlo) (norm_nonneg _) (pow_nonneg hq N)
    _=_ := by rw [div_eq_mul_inv]

def conditionalGap : ℝ := 4*uniformConditionalRate 4
lemma conditionalGap_pos : 0<conditionalGap :=
  mul_pos (by norm_num) (uniformConditionalRate_pos (by norm_num))
def conditionalScale : ℝ := 10+conditionalGap
def conditionalRatio : ℝ := 1-conditionalGap/conditionalScale
lemma conditionalRatio_bounds : 0<conditionalRatio ∧ conditionalRatio<1 := by
  have hg := conditionalGap_pos
  unfold conditionalRatio conditionalScale
  constructor
  · exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  · exact sub_lt_self _ (div_pos hg (by linarith))

lemma current_precision_polynomial_tail {α δ : ℝ} (hα : 4≤α) (hαu : α≤8)
    (hδ : 4≤δ) (hδu : δ≤8) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (N : ℕ) :
    ‖(gram (rawRows n j α δ V))⁻¹-
      inversePolynomial (gram (rawRows n j α δ V)) conditionalScale N‖≤
      conditionalRatio^N/conditionalGap := by
  have hlo (z : CoordinateIndex n→ℂ) :
      conditionalGap*(∑i,‖z i‖^2)≤quadratic (gram (rawRows n j α δ V)) z :=
    (current_precision_frozen_bounds hα hαu hδ hδu n j V hV z).1
  have hhi (z : CoordinateIndex n→ℂ) :
      quadratic (gram (rawRows n j α δ V)) z≤conditionalScale*(∑i,‖z i‖^2) := by
    apply (current_precision_frozen_bounds hα hαu hδ hδu n j V hV z).2.trans
    exact mul_le_mul_of_nonneg_right (by dsimp only [conditionalScale];linarith [conditionalGap_pos])
      (sum_nonneg (fun _ _=>sq_nonneg _))
  have hp := gram_posDef (rawRows n j α δ V) conditionalGap_pos (rawRows_gap hα hδ n j V hV)
  apply inverse_polynomial_tail _ hp conditionalGap_pos hlo conditionalRatio_bounds.1.le _ N
  exact step_norm_le _ hp.isHermitian conditionalGap_pos
    (by dsimp only [conditionalScale];linarith) hlo hhi


lemma exists_current_precision_polynomial_accuracy {ε : ℝ} (hε : 0<ε) :
    ∃N : ℕ,∀(α δ : ℝ),4≤α→α≤8→4≤δ→δ≤8→∀(n j : ℕ)(V : Field n),
      SU2WilsonAssembly.ScaleTwo.totalAction n V=0→
      ‖(gram (rawRows n j α δ V))⁻¹-
        inversePolynomial (gram (rawRows n j α δ V)) conditionalScale N‖<ε := by
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (mul_pos hε conditionalGap_pos) conditionalRatio_bounds.2
  refine ⟨N,fun α δ hα hαu hδ hδu n j V hV=>?_⟩
  exact (current_precision_polynomial_tail hα hαu hδ hδu n j V hV N).trans_lt
    ((div_lt_iff₀ conditionalGap_pos).mpr hN)

lemma current_precision_polynomial_action_tail {α δ : ℝ} (hα : 4≤α) (hαu : α≤8)
    (hδ : 4≤δ) (hδu : δ≤8) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (N : ℕ)
    (f : EuclideanSpace ℂ (CoordinateIndex n)) :
    ‖WithLp.toLp 2 (((gram (rawRows n j α δ V))⁻¹-
      inversePolynomial (gram (rawRows n j α δ V)) conditionalScale N).mulVec f)‖≤
      (conditionalRatio^N/conditionalGap)*‖f‖ := by
  exact (Matrix.l2_opNorm_mulVec _ f).trans
    (mul_le_mul_of_nonneg_right
      (current_precision_polynomial_tail hα hαu hδ hδu n j V hV N) (norm_nonneg _))


open SU2WilsonAveragedRooted SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open SU2WilsonAveragedSchur SU2WilsonAveragedGaussianPrecision
open SU2WilsonAveragedConditionalLocality WilsonDyadicGeometry WilsonKineticWinding

def currentCell (n j : ℕ) (b : ℕ→Fin 4→Circle) (ψ : AddChar (Site 4 n) ℂ) :
    Matrix FreeCell FreeCell ℂ :=
  cellConditional ψ 4 (fun μ=>(b 1 μ:ℂ)^2)
    (clearedPrecision (doubleIndex n) (fun k μ=>(b (k+1) μ:ℂ)) j)

lemma generatedConditional_eq_multiplier (n j : ℕ) (b : ℕ→Fin 4→Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) :
    generatedConditional n j 4 b=
      conditionalPrecision n 4 (fun μ=>(b 1 μ:ℂ)^2)
        (multiplier (doubleIndex n)
          (clearedPrecision (doubleIndex n) (fun k μ=>(b (k+1) μ:ℂ)) j)) := by
  unfold generatedConditional
  rw [generatedPrecision_eq_cleared_all (doubleIndex n) (fun k μ=>b (k+1) μ)
    (fun k μ=>hb (k+1) μ)]

lemma currentCell_mode (n j : ℕ) (b : ℕ→Fin 4→Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (ψ : AddChar (Site 4 n) ℂ) (v : FreeCell→ℂ) :
    generatedConditional n j 4 b *ᵥ modeNoise ψ v=modeNoise ψ (currentCell n j b ψ *ᵥ v) := by
  rw [generatedConditional_eq_multiplier n j b hb]
  exact conditionalPrecision_mode _ _ _ _ _ _

lemma modeNoise_mass {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (v : FreeCell→ℂ) :
    (∑i,‖modeNoise ψ v i‖^2)=(Fintype.card (Site 4 n):ℝ)*(∑e,‖v e‖^2) := by
  rw [←Equiv.sum_comp (rootCellEquiv n).symm,Fintype.sum_prod_type]
  simp only [modeNoise_rootCell,norm_mul,AddChar.norm_apply,one_mul,
    sum_const,card_univ,nsmul_eq_mul]

lemma currentCell_quadratic (n j : ℕ) (b : ℕ→Fin 4→Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (ψ : AddChar (Site 4 n) ℂ) (v : FreeCell→ℂ) :
    quadratic (generatedConditional n j 4 b) (modeNoise ψ v)=
      (Fintype.card (Site 4 n):ℝ)*quadratic (currentCell n j b ψ) v := by
  rw [quadratic,currentCell_mode n j b hb,rootMode_inner]
  simp only [ite_true,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,quadratic]

lemma currentCell_bounds (n j : ℕ) (b : ℕ→Fin 4→Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (ψ : AddChar (Site 4 n) ℂ) (v : FreeCell→ℂ) :
    uniformConditionalRate 4*(∑e,‖v e‖^2)≤quadratic (currentCell n j b ψ) v ∧
      quadratic (currentCell n j b ψ) v≤5*(∑e,‖v e‖^2) := by
  have hl := generated_conditional_lower (by norm_num : (0:ℝ)<4) n j b hb (modeNoise ψ v)
  change uniformConditionalRate 4*(∑i,‖modeNoise ψ v i‖^2)≤
    quadratic (generatedConditional n j 4 b) (modeNoise ψ v) at hl
  have hu := generatedConditional_upper (by norm_num : (0:ℝ)<4) n j b hb (modeNoise ψ v)
  rw [modeNoise_mass,currentCell_quadratic n j b hb] at hl hu
  have hc : (0:ℝ)<Fintype.card (Site 4 n) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · exact (mul_le_mul_iff_right₀ hc).mp (by nlinarith only [hl])
  · exact (mul_le_mul_iff_left₀ hc).mp (by nlinarith only [hu])

lemma currentCell_posDef (n j : ℕ) (b : ℕ→Fin 4→Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (ψ : AddChar (Site 4 n) ℂ) :
    (currentCell n j b ψ).PosDef := by
  apply cellConditional_posDef
  rw [←generatedConditional_eq_multiplier n j b hb]
  exact generatedConditional_posDef (by norm_num) n j b hb


lemma inversePolynomial_intertwine {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (H : Matrix ι ι ℂ) (K : Matrix κ κ ℂ)
    (X : Matrix ι κ ℂ) (hX : H*X=X*K) (M : ℝ) (N : ℕ) :
    inversePolynomial H M N*X=X*inversePolynomial K M N := by
  let P : Matrix ι ι ℂ := 1-((M⁻¹:ℝ):ℂ) • H
  let Q : Matrix κ κ ℂ := 1-((M⁻¹:ℝ):ℂ) • K
  have hPQ : P*X=X*Q := by
    simp only [P,Q,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,hX]
  have hp (k : ℕ) : P^k*X=X*Q^k := by
    induction k with
    | zero=>simp
    | succ k ih=>
      rw [pow_succ,pow_succ,Matrix.mul_assoc,hPQ,←Matrix.mul_assoc,ih,Matrix.mul_assoc]
  simp only [inversePolynomial,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum]
  change ((M⁻¹:ℝ):ℂ) • (∑k∈range N,P^k*X)=((M⁻¹:ℝ):ℂ) • (∑k∈range N,X*Q^k)
  simp only [hp]

lemma currentCell_polynomial_mode (n j : ℕ) (b : ℕ→Fin 4→Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (ψ : AddChar (Site 4 n) ℂ)
    (M : ℝ) (N : ℕ) (v : FreeCell→ℂ) :
    inversePolynomial (generatedConditional n j 4 b) M N *ᵥ modeNoise ψ v=
      modeNoise ψ (inversePolynomial (currentCell n j b ψ) M N *ᵥ v) := by
  have hx : generatedConditional n j 4 b*modeMatrix ψ=modeMatrix ψ*currentCell n j b ψ := by
    apply Matrix.ext_iff_mulVec.mpr
    intro a
    simp only [←Matrix.mulVec_mulVec,modeMatrix_mulVec,currentCell_mode n j b hb]
  have hh := congrArg (fun A : Matrix (RootIndex n) FreeCell ℂ=>A *ᵥ v)
    (inversePolynomial_intertwine _ _ _ hx M N)
  simpa only [←Matrix.mulVec_mulVec,modeMatrix_mulVec] using hh

lemma cellGap_lt_six : uniformConditionalRate 4<6 := by
  rw [uniformConditionalRate_eq (by norm_num : (0:ℝ)<4)]
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith [Real.pi_gt_three]

def cellRatio : ℝ := 1-uniformConditionalRate 4/6
lemma cellRatio_bounds : 0<cellRatio ∧ cellRatio<1 := by
  have hg := uniformConditionalRate_pos (by norm_num : (0:ℝ)<4)
  constructor
  · dsimp only [cellRatio]
    exact sub_pos.mpr ((div_lt_one (by norm_num)).mpr cellGap_lt_six)
  · dsimp only [cellRatio]
    exact sub_lt_self _ (div_pos hg (by norm_num))

lemma currentCell_polynomial_tail (n j : ℕ) (b : ℕ→Fin 4→Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (ψ : AddChar (Site 4 n) ℂ) (N : ℕ) :
    ‖(currentCell n j b ψ)⁻¹-inversePolynomial (currentCell n j b ψ) 6 N‖≤
      cellRatio^N/uniformConditionalRate 4 := by
  have : Nonempty FreeCell := Fintype.card_pos_iff.mp (by rw [freeCell_card];norm_num)
  have hp := currentCell_posDef n j b hb ψ
  have hg := uniformConditionalRate_pos (by norm_num : (0:ℝ)<4)
  have hlo (v : FreeCell→ℂ) := (currentCell_bounds n j b hb ψ v).1
  have hhi (v : FreeCell→ℂ) : quadratic (currentCell n j b ψ) v≤6*(∑e,‖v e‖^2) :=
    (currentCell_bounds n j b hb ψ v).2.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (sum_nonneg (fun _ _=>sq_nonneg _)))
  exact inverse_polynomial_tail _ hp hg hlo cellRatio_bounds.1.le
    (step_norm_le _ hp.isHermitian hg cellGap_lt_six hlo hhi) N

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalPolynomial
