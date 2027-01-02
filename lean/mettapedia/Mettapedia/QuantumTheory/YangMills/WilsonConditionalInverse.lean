/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalSymbol
import Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingProducts
import Mettapedia.Analysis.PeriodicFourierAlgebra
import Mathlib.Topology.Instances.Matrix

/-!
# Fourier coefficients and covariant inverse filters for the Wilson conditional

The full 49-channel Gaussian conditional at penalty four retains all sixteen
fine aliases and its generated prior. Both its symbol and its inverse have
real Fourier coefficients. Finite-torus kernel bounds pass to the continuous
symbol and give exponential decay, all weighted moments, and exact left and
right integer-convolution identities, uniformly in the elimination depth.

Write Gamma = uniformConditionalRate 4, a = precisionRowRate,
lambda = conditionalInverseRate, and Z(t) = ((1+exp(-t))/(1-exp(-t)))^4.
The entry budgets are B_H = conditionalRowConstant*Z(a/8) and
B_I = (2/Gamma)*Z(lambda/8). At eta <= a/16 or lambda/16 respectively,
the order-r moments are bounded by r!*B_H/(a/16)^r and
r!*B_I/(lambda/16)^r. Constants precede depth and sampling volume.

Lifting these actual coefficients along full integer ordered paths gives
covariant filters whose inverse-product error, for plaquette chord bound
theta, is at most 33614*B_H/(a/16)*B_I/(lambda/16)*theta in the exponential
root norm. The permitted positive rate is lambda/16 and includes the
smaller kinetic comparison rate. All winding paths and zero modes remain.

The covariant filters are not yet identified with the curved generated
conditional rows. These results therefore do not assert a nonlinear
Hessian estimate or the signed reserve under the full current Haar law.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency.types false
open Finset Matrix Filter
open scoped Classical Quaternion Topology ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalInverse
open StrongCouplingCrossing WilsonMaxwellBlock SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open SU2WilsonAveragedRooted SU2WilsonAveragedConditionalLocality WilsonDyadicGeometry
open SU2WilsonAveragedGaussianPrecision SU2WilsonAveragedGaussianAnalytic SU2WilsonAveragedStiffness
open WilsonConditionalPolynomial WilsonConditionalSymbol
open Mettapedia.Analysis.PeriodicFourierLocalization UnitAddTorus
open Mettapedia.Analysis.PeriodicFourierAlgebra

def inverseSymbol (j : ℕ) (p : Fin 4→ℝ) : Matrix FreeCell FreeCell ℂ :=
  (conditionalSymbol j 4 p)⁻¹

lemma continuous_inverseSymbol (j : ℕ) (e f : FreeCell) :
    Continuous (fun p=>inverseSymbol j p e f) := by
  have hH : Continuous (fun p=>conditionalSymbol j 4 p) :=
    continuous_pi (fun e=>continuous_pi (fun f=>continuous_conditionalSymbol j 4 e f))
  have hI : Continuous (fun p=>(conditionalSymbol j 4 p)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply (continuousAt_matrix_inv _ ?_).comp hH.continuousAt
    have hd : (conditionalSymbol j 4 p).det≠0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (conditionalSymbol_posDef j p).isUnit)
    simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ hd)
  exact (continuous_apply f).comp ((continuous_apply e).comp hI)

lemma inverseSymbol_periodic (j : ℕ) (p : Fin 4→ℝ) (i : Fin 4) :
    inverseSymbol j (Function.update p i (p i+2*Real.pi))=inverseSymbol j p := by
  unfold inverseSymbol
  rw [conditionalSymbol_periodic]

lemma inverseSymbol_phase_invariant (j : ℕ) (e f : FreeCell) (p q : Fin 4→ℝ)
    (h : torusQuotient p=torusQuotient q) :
    inverseSymbol j (fun i=>2*Real.pi*p i) e f=
      inverseSymbol j (fun i=>2*Real.pi*q i) e f :=
  angular_periodic_quotient_eq (fun p => inverseSymbol j p e f)
    (fun p i => congrFun (congrFun (inverseSymbol_periodic j p i) e) f) p q h

def torusInverse (j : ℕ) (e f : FreeCell) : C(UnitAddTorus (Fin 4),ℂ) :=
  torusDescend (fun p=>inverseSymbol j (fun i=>2*Real.pi*p i) e f)
    ((continuous_inverseSymbol j e f).comp (by fun_prop)) (inverseSymbol_phase_invariant j e f)

lemma realLift_torusInverse (j : ℕ) (e f : FreeCell) (p : Fin 4→ℝ) :
    realLift (torusInverse j e f) p=inverseSymbol j p e f := by
  unfold realLift torusInverse
  rw [show (fun i=>(p i/(2*Real.pi):UnitAddCircle))=
    torusQuotient (fun i=>p i/(2*Real.pi)) from rfl,torusDescend_coe]
  congr 2
  funext i
  field_simp

def inverseCoefficient (j : ℕ) (e f : FreeCell) (k : Fin 4→ℤ) : ℂ :=
  mFourierCoeff (torusInverse j e f) k

lemma inverseCoefficient_limit (j : ℕ) (e f : FreeCell) (k : Fin 4→ℤ) :
    Tendsto (fun n=>gridCoefficient n (torusInverse j e f) k) atTop
      (𝓝 (inverseCoefficient j e f k)) := tendsto_gridCoefficient _ _

lemma generatedInverse_mode (n j : ℕ) (b : ℕ→Fin 4→Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (ψ : AddChar (Site 4 n) ℂ) (v : FreeCell→ℂ) :
    (generatedConditional n j 4 b)⁻¹ *ᵥ modeNoise ψ v=
      modeNoise ψ ((currentCell n j b ψ)⁻¹ *ᵥ v) := by
  have hp := generatedConditional_posDef (by norm_num : (0:ℝ)<4) n j b hb
  rw [generatedConditional_eq_multiplier n j b hb] at hp ⊢
  exact conditionalInverse_mode _ _ _ _ hp _ _

lemma fourierEquiv_explicit (n : ℕ) (A : RootIndex n→ℂ)
    (ψ : AddChar (Site 4 n) ℂ) (e : FreeCell) :
    fourierEquiv n A (ψ,e)=(Fintype.card (Site 4 n):ℂ)⁻¹*
      ∑x : Site 4 n,star (ψ x)*A ((rootCellEquiv n).symm (x,e)) := by
  have hA (x : Site 4 n) : A ((rootCellEquiv n).symm (x,e))=
      ∑χ : AddChar (Site 4 n) ℂ,χ x*fourierEquiv n A (χ,e) := by
    simpa only [LinearEquiv.symm_apply_apply] using
      fourierInverse_apply n (fourierEquiv n A) x e
  have hs : (∑x : Site 4 n,star (ψ x)*A ((rootCellEquiv n).symm (x,e)))=
      (Fintype.card (Site 4 n):ℂ)*fourierEquiv n A (ψ,e) := by
    simp_rw [hA,mul_sum]
    rw [sum_comm]
    simp_rw [←mul_assoc,←sum_mul,sum_star_char,ite_mul,zero_mul]
    simp
  rw [hs]
  have hn : (Fintype.card (Site 4 n):ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [←mul_assoc,inv_mul_cancel₀ hn,one_mul]

lemma fourierEquiv_single (n : ℕ) (y : Site 4 n) (f : FreeCell)
    (ψ : AddChar (Site 4 n) ℂ) (e : FreeCell) :
    fourierEquiv n (Pi.single ((rootCellEquiv n).symm (y,f)) 1) (ψ,e)=
      (Fintype.card (Site 4 n):ℂ)⁻¹*star (ψ y)*(Pi.single f (1:ℂ) : FreeCell→ℂ) e := by
  rw [fourierEquiv_explicit]
  have he (x : Site 4 n) :
      (Pi.single ((rootCellEquiv n).symm (y,f)) (1:ℂ) : RootIndex n→ℂ) ((rootCellEquiv n).symm (x,e))=
        (Pi.single y (1:ℂ) : Site 4 n→ℂ) x*(Pi.single f (1:ℂ) : FreeCell→ℂ) e := by
    simp [Pi.single_apply, (rootCellEquiv n).symm.injective.eq_iff, Prod.mk.injEq]
    split_ifs <;> simp_all
  simp_rw [he]
  simp [Pi.single_apply,mul_ite]

lemma matrix_mulVec_fourier (n : ℕ) (H : Matrix (RootIndex n) (RootIndex n) ℂ)
    (K : AddChar (Site 4 n) ℂ→Matrix FreeCell FreeCell ℂ)
    (hm : ∀ψ v,H *ᵥ modeNoise ψ v=modeNoise ψ (K ψ *ᵥ v)) (A : RootIndex n→ℂ) :
    H *ᵥ A=∑ψ : AddChar (Site 4 n) ℂ,modeNoise ψ (K ψ *ᵥ (fun e=>fourierEquiv n A (ψ,e))) := by
  have he : A=∑ψ : AddChar (Site 4 n) ℂ,modeNoise ψ (fun e=>fourierEquiv n A (ψ,e)) := by
    simpa only [LinearEquiv.symm_apply_apply] using fourierInverse_eq_sum_mode n (fourierEquiv n A)
  conv_lhs => rw [he]
  rw [Matrix.mulVec_sum]
  exact sum_congr rfl (fun ψ _=>hm ψ _)

lemma matrix_entry_of_modes (n : ℕ) (H : Matrix (RootIndex n) (RootIndex n) ℂ)
    (K : AddChar (Site 4 n) ℂ→Matrix FreeCell FreeCell ℂ)
    (hm : ∀ψ v,H *ᵥ modeNoise ψ v=modeNoise ψ (K ψ *ᵥ v))
    (x y : Site 4 n) (e f : FreeCell) :
    H ((rootCellEquiv n).symm (x,e)) ((rootCellEquiv n).symm (y,f))=
      (Fintype.card (Site 4 n):ℂ)⁻¹*∑ψ : AddChar (Site 4 n) ℂ,
        ψ x*star (ψ y)*K ψ e f := by
  have hh := congrFun (matrix_mulVec_fourier n H K hm
    (Pi.single ((rootCellEquiv n).symm (y,f)) 1)) ((rootCellEquiv n).symm (x,e))
  simp only [Matrix.mulVec_single_one,Matrix.col_apply,Fintype.sum_apply,modeNoise_rootCell,
    fourierEquiv_single] at hh
  rw [hh,mul_sum]
  apply sum_congr rfl
  intro ψ _
  rw [show (fun e=> (Fintype.card (Site 4 n):ℂ)⁻¹*star (ψ y)*(Pi.single f (1:ℂ) : FreeCell→ℂ) e)=
    ((Fintype.card (Site 4 n):ℂ)⁻¹*star (ψ y)) • (Pi.single f (1:ℂ) : FreeCell→ℂ) from rfl]
  rw [Matrix.mulVec_smul,Matrix.mulVec_single_one]
  simp only [Pi.smul_apply,smul_eq_mul,Matrix.col_apply]
  ring

lemma generatedInverse_entry (n j : ℕ) (b : ℕ→Fin 4→Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (x y : Site 4 n) (e f : FreeCell) :
    (generatedConditional n j 4 b)⁻¹
      ((rootCellEquiv n).symm (x,e)) ((rootCellEquiv n).symm (y,f))=
      (Fintype.card (Site 4 n):ℂ)⁻¹*∑ψ : AddChar (Site 4 n) ℂ,
        ψ x*star (ψ y)*(currentCell n j b ψ)⁻¹ e f :=
  matrix_entry_of_modes n _ _ (generatedInverse_mode n j b hb) x y e f

open Mettapedia.Analysis.FiniteFourierLocalization
open WilsonKineticWinding WilsonKineticWindingOperators

lemma currentCell_identity (n j : ℕ) (p : Site 4 n) :
    currentCell n j (fun _ _=>1) (momentumChar n p)=conditionalSymbol j 4 (torusPoint n p) := by
  simpa only [currentCell,OneMemClass.coe_one,one_pow] using conditionalSymbol_torus n j 4 p

lemma generatedInverse_entry_multiCoefficient (n j : ℕ) (x y : Site 4 n) (e f : FreeCell) :
    (generatedConditional n j 4 (fun _ _=>1))⁻¹
      ((rootCellEquiv n).symm (x,e)) ((rootCellEquiv n).symm (y,f))=
      multiCoefficient (2*Real.pi) (n+3) 3 (fun i=>y i-x i)
        (fun p=>inverseSymbol j p e f) 0 := by
  rw [generatedInverse_entry n j (fun _ _=>1) (by intros;simp)]
  have hc : Fintype.card (Site 4 n)=(n+3)^4 := by simp [Site]
  unfold multiCoefficient
  rw [hc,Nat.cast_pow]
  rw [←Equiv.sum_comp (momentumEquiv n) (fun ψ : AddChar (Site 4 n) ℂ=>
    ψ x*star (ψ y)*(currentCell n j (fun _ _=>1) ψ)⁻¹ e f)]
  refine congrArg₂ (fun x y : ℂ => x * y) rfl ?_
  apply sum_congr rfl
  intro p _
  change momentumChar n p x*star (momentumChar n p y)*(currentCell n j (fun _ _=>1) (momentumChar n p))⁻¹ e f=_
  rw [momentumChar_pair,currentCell_identity]
  have he : (fun i : Fin 4=>(0:Fin 4→ℝ) i+mesh (2*Real.pi) (n+3)*(p i).val)=
      torusPoint n p := by
    funext i
    simp only [torusPoint,Pi.zero_apply,zero_add,mesh]
    push_cast
    ring
  rw [he]
  rfl

lemma gridCoefficient_eq_inverse_entry (n j : ℕ) (e f : FreeCell) (k : Fin 4→ℤ) :
    gridCoefficient n (torusInverse j e f) k=
      (generatedConditional n j 4 (fun _ _=>1))⁻¹
        ((rootCellEquiv n).symm (0,e)) ((rootCellEquiv n).symm (residue n k,f)) := by
  rw [gridCoefficient_eq_multi,generatedInverse_entry_multiCoefficient]
  simp only [Pi.zero_apply,sub_zero]
  have he : realLift (torusInverse j e f)=(fun p=>inverseSymbol j p e f) :=
    funext (realLift_torusInverse j e f)
  rw [he]
  rfl

lemma coordinate_le_link_dist (n : ℕ) (x y : Site 4 n) (μ ν i : Fin 4) :
    ((y i-x i).valMinAbs.natAbs:ℝ)≤dist ((x,μ):Link 4 n) (y,ν) := by
  have hh := dist_le_pi_dist (position ((y,ν):Link 4 n)) (position ((x,μ):Link 4 n)) i
  rw [dist_comm (position ((y,ν):Link 4 n))] at hh
  simpa only [dist_link_eq,position,dist_eq_norm,←map_sub,norm_coordinateCircle_eq] using hh

lemma gridCoefficient_exp_decay (n j : ℕ) (e f : FreeCell) (k : Fin 4→ℤ) (i : Fin 4) :
    ‖gridCoefficient n (torusInverse j e f) k‖≤(2/uniformConditionalRate 4)*
      Real.exp (-conditionalInverseRate*((k i:ZMod (n+3)).valMinAbs.natAbs:ℝ)) := by
  rw [gridCoefficient_eq_inverse_entry]
  have hh := generatedConditional_identity_inverse_exp_decay n j
    ((rootCellEquiv n).symm (0,e)) ((rootCellEquiv n).symm (residue n k,f))
  rw [rootOrigin_rootCell,rootOrigin_rootCell] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) (uniformConditionalRate_pos (by norm_num)).le)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr conditionalInverseRate_pos.le)
  simpa only [residue,Pi.zero_apply,sub_zero] using coordinate_le_link_dist n 0 (residue n k) e.val.2 f.val.2 i

lemma inverseCoefficient_exp_decay (j : ℕ) (e f : FreeCell) (k : Fin 4→ℤ) (i : Fin 4) :
    ‖inverseCoefficient j e f k‖≤(2/uniformConditionalRate 4)*
      Real.exp (-conditionalInverseRate*(k i).natAbs) := by
  apply le_of_tendsto (inverseCoefficient_limit j e f k).norm
  filter_upwards [eventually_natAbs_valMinAbs (k i)] with n hn
  simpa only [hn] using gridCoefficient_exp_decay n j e f k i

open Mettapedia.Analysis.ExponentialLattice
open Mettapedia.ProbabilityTheory.GaussianQuadraticMoments

lemma inverseCoefficient_real (j : ℕ) (e f : FreeCell) (k : Fin 4→ℤ) :
    (inverseCoefficient j e f k).im=0 := by
  have hh := Complex.continuous_im.continuousAt.tendsto.comp (inverseCoefficient_limit j e f k)
  have hz (n : ℕ) : (gridCoefficient n (torusInverse j e f) k).im=0 := by
    rw [gridCoefficient_eq_inverse_entry]
    exact real_entries_inv _ (generatedConditional_identity_real n j) _ _
  exact tendsto_nhds_unique hh (by simpa only [Function.comp_def,hz] using (tendsto_const_nhds :
    Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0)))

lemma inverseCoefficient_length_decay (j : ℕ) (e f : FreeCell) (k : Fin 4→ℤ) :
    ‖inverseCoefficient j e f k‖≤(2/uniformConditionalRate 4)*
      Real.exp (-(conditionalInverseRate/4)*(length k:ℝ)) :=
  coordinate_decay_to_length (by norm_num : 0<4) (inverseCoefficient j e f)
    (div_nonneg (by norm_num) (uniformConditionalRate_pos (by norm_num)).le)
    conditionalInverseRate_pos.le (inverseCoefficient_exp_decay j e f) k

def inverseBudget : ℝ := (2/uniformConditionalRate 4)*budget 4 (conditionalInverseRate/8)

lemma inverseBudget_pos : 0 < inverseBudget := by
  have hg := uniformConditionalRate_pos (by norm_num : (0:ℝ)<4)
  have hd : 0<1-Real.exp (-(conditionalInverseRate/8)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [conditionalInverseRate_pos]))
  unfold inverseBudget budget
  positivity

lemma summable_inverseCoefficient_weighted (j : ℕ) (e f : FreeCell) :
    Summable (fun k=>Real.exp ((conditionalInverseRate/8)*(length k:ℝ))*‖inverseCoefficient j e f k‖) := by
  apply summable_weighted _ (M:=2/uniformConditionalRate 4)
    (η:=conditionalInverseRate/8) (ζ:=conditionalInverseRate/8)
    (div_nonneg (by norm_num) (uniformConditionalRate_pos (by norm_num)).le)
    (by linarith [conditionalInverseRate_pos])
  intro k
  simpa only [show conditionalInverseRate/8+conditionalInverseRate/8=conditionalInverseRate/4 by ring]
    using inverseCoefficient_length_decay j e f k

lemma tsum_inverseCoefficient_weighted_le (j : ℕ) (e f : FreeCell) :
    (∑'k,Real.exp ((conditionalInverseRate/8)*(length k:ℝ))*‖inverseCoefficient j e f k‖)≤ inverseBudget := by
  apply tsum_weighted_le _ (M:=2/uniformConditionalRate 4)
    (η:=conditionalInverseRate/8) (ζ:=conditionalInverseRate/8)
    (div_nonneg (by norm_num) (uniformConditionalRate_pos (by norm_num)).le)
    (by linarith [conditionalInverseRate_pos])
  intro k
  simpa only [show conditionalInverseRate/8+conditionalInverseRate/8=conditionalInverseRate/4 by ring]
    using inverseCoefficient_length_decay j e f k

lemma summable_inverseCoefficient (j : ℕ) (e f : FreeCell) : Summable (inverseCoefficient j e f) := by
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (inverseCoefficient_length_decay j e f)
    ((summable_length_kernel (by linarith [conditionalInverseRate_pos] : 0<conditionalInverseRate/4) 4).mul_left _)

lemma hasSum_inverseSymbol (j : ℕ) (e f : FreeCell) (p : Fin 4→ℝ) :
    HasSum (fun k=>inverseCoefficient j e f k*mFourier k (fun i=>(p i/(2*Real.pi):UnitAddCircle)))
      (inverseSymbol j p e f) := by
  have hh := hasSum_mFourier_series_apply_of_summable (f:=torusInverse j e f)
    (summable_inverseCoefficient j e f) (fun i=>(p i/(2*Real.pi):UnitAddCircle))
  have he := realLift_torusInverse j e f p
  unfold realLift at he
  rw [he] at hh
  simpa only [inverseCoefficient,smul_eq_mul] using hh

lemma inverse_momentTerm_bound (j : ℕ) (e f : FreeCell)
    (η : ℝ) (hη : η≤conditionalInverseRate/16) (r : ℕ) (k : Fin 4→ℤ) :
    momentTerm (fun k=>(inverseCoefficient j e f k).re) η r k≤
      ((r.factorial:ℝ)/(conditionalInverseRate/16)^r)*
        (Real.exp ((conditionalInverseRate/8)*(length k:ℝ))*‖inverseCoefficient j e f k‖) := by
  have hρ : 0<conditionalInverseRate/16 := div_pos conditionalInverseRate_pos (by norm_num)
  have he : Real.exp ((η+conditionalInverseRate/16)*(WilsonCovariantFourierProduct.integerLength k:ℝ))≤
      Real.exp ((conditionalInverseRate/8)*(WilsonCovariantFourierProduct.integerLength k:ℝ)) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith
  calc
    _≤‖inverseCoefficient j e f k‖*Real.exp (η*(WilsonCovariantFourierProduct.integerLength k:ℝ))*
        ((r.factorial:ℝ)/(conditionalInverseRate/16)^r*
          Real.exp ((conditionalInverseRate/16)*(WilsonCovariantFourierProduct.integerLength k:ℝ))) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (Real.exp_pos _).le)
        (length_pow_le_exp hρ r k) (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    _=((r.factorial:ℝ)/(conditionalInverseRate/16)^r)*
        (Real.exp ((η+conditionalInverseRate/16)*(WilsonCovariantFourierProduct.integerLength k:ℝ))*
          ‖inverseCoefficient j e f k‖) := by
      rw [add_mul,Real.exp_add];ring
    _≤_ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (by positivity)

lemma summable_inverse_moment (j : ℕ) (e f : FreeCell)
    (η : ℝ) (hη : η≤conditionalInverseRate/16) (r : ℕ) :
    Summable (momentTerm (fun k=>(inverseCoefficient j e f k).re) η r) :=
  Summable.of_nonneg_of_le (momentTerm_nonneg _ _ _) (inverse_momentTerm_bound j e f η hη r)
    ((summable_inverseCoefficient_weighted j e f).mul_left _)

lemma inverse_coefficientMoment_le (j : ℕ) (e f : FreeCell)
    (η : ℝ) (hη : η≤conditionalInverseRate/16) (r : ℕ) :
    coefficientMoment (fun k=>(inverseCoefficient j e f k).re) η r≤
      ((r.factorial:ℝ)/(conditionalInverseRate/16)^r)*inverseBudget := by
  calc
    _≤∑'k,((r.factorial:ℝ)/(conditionalInverseRate/16)^r)*
        (Real.exp ((conditionalInverseRate/8)*(length k:ℝ))*‖inverseCoefficient j e f k‖) :=
      Summable.tsum_le_tsum (inverse_momentTerm_bound j e f η hη r)
        (summable_inverse_moment j e f η hη r)
        ((summable_inverseCoefficient_weighted j e f).mul_left _)
    _≤_ := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (tsum_inverseCoefficient_weighted_le j e f)
        (by positivity [conditionalInverseRate_pos])

lemma symbol_phase_invariant (j : ℕ) (e f : FreeCell) (p q : Fin 4→ℝ)
    (h : torusQuotient p=torusQuotient q) :
    conditionalSymbol j 4 (fun i=>2*Real.pi*p i) e f=
      conditionalSymbol j 4 (fun i=>2*Real.pi*q i) e f :=
  angular_periodic_quotient_eq (fun p => conditionalSymbol j 4 p e f)
    (fun p i => congrFun (congrFun (conditionalSymbol_periodic j 4 p i) e) f) p q h

def torusSymbol (j : ℕ) (e f : FreeCell) : C(UnitAddTorus (Fin 4),ℂ) :=
  torusDescend (fun p=>conditionalSymbol j 4 (fun i=>2*Real.pi*p i) e f)
    ((continuous_conditionalSymbol j 4 e f).comp (by fun_prop)) (symbol_phase_invariant j e f)

lemma realLift_torusSymbol (j : ℕ) (e f : FreeCell) (p : Fin 4→ℝ) :
    realLift (torusSymbol j e f) p=conditionalSymbol j 4 p e f := by
  unfold realLift torusSymbol
  rw [show (fun i=>(p i/(2*Real.pi):UnitAddCircle))=
    torusQuotient (fun i=>p i/(2*Real.pi)) from rfl,torusDescend_coe]
  congr 2
  funext i
  field_simp

def symbolCoefficient (j : ℕ) (e f : FreeCell) (k : Fin 4→ℤ) : ℂ :=
  mFourierCoeff (torusSymbol j e f) k

lemma symbolCoefficient_limit (j : ℕ) (e f : FreeCell) (k : Fin 4→ℤ) :
    Tendsto (fun n=>gridCoefficient n (torusSymbol j e f) k) atTop
      (𝓝 (symbolCoefficient j e f k)) := tendsto_gridCoefficient _ _

lemma generated_entry (n j : ℕ) (b : ℕ→Fin 4→Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (x y : Site 4 n) (e f : FreeCell) :
    generatedConditional n j 4 b
      ((rootCellEquiv n).symm (x,e)) ((rootCellEquiv n).symm (y,f))=
      (Fintype.card (Site 4 n):ℂ)⁻¹*∑ψ : AddChar (Site 4 n) ℂ,
        ψ x*star (ψ y)*currentCell n j b ψ e f :=
  matrix_entry_of_modes n _ _ (currentCell_mode n j b hb) x y e f

lemma generated_entry_multiCoefficient (n j : ℕ) (x y : Site 4 n) (e f : FreeCell) :
    (generatedConditional n j 4 (fun _ _=>1))
      ((rootCellEquiv n).symm (x,e)) ((rootCellEquiv n).symm (y,f))=
      multiCoefficient (2*Real.pi) (n+3) 3 (fun i=>y i-x i)
        (fun p=>conditionalSymbol j 4 p e f) 0 := by
  rw [generated_entry n j (fun _ _=>1) (by intros;simp)]
  have hc : Fintype.card (Site 4 n)=(n+3)^4 := by simp [Site]
  unfold multiCoefficient
  rw [hc,Nat.cast_pow]
  rw [←Equiv.sum_comp (momentumEquiv n) (fun ψ : AddChar (Site 4 n) ℂ=>
    ψ x*star (ψ y)*(currentCell n j (fun _ _=>1) ψ) e f)]
  refine congrArg₂ (fun x y : ℂ => x * y) rfl ?_
  apply sum_congr rfl
  intro p _
  change momentumChar n p x*star (momentumChar n p y)*(currentCell n j (fun _ _=>1) (momentumChar n p)) e f=_
  rw [momentumChar_pair,currentCell_identity]
  have he : (fun i : Fin 4=>(0:Fin 4→ℝ) i+mesh (2*Real.pi) (n+3)*(p i).val)=
      torusPoint n p := by
    funext i
    simp only [torusPoint,Pi.zero_apply,zero_add,mesh]
    push_cast
    ring
  rw [he]

lemma gridCoefficient_eq_entry (n j : ℕ) (e f : FreeCell) (k : Fin 4→ℤ) :
    gridCoefficient n (torusSymbol j e f) k=
      (generatedConditional n j 4 (fun _ _=>1))
        ((rootCellEquiv n).symm (0,e)) ((rootCellEquiv n).symm (residue n k,f)) := by
  rw [gridCoefficient_eq_multi,generated_entry_multiCoefficient]
  simp only [Pi.zero_apply,sub_zero]
  have he : realLift (torusSymbol j e f)=(fun p=>conditionalSymbol j 4 p e f) :=
    funext (realLift_torusSymbol j e f)
  rw [he]
  rfl

lemma generated_weighted_row (n j : ℕ) (i : RootIndex n) :
    (∑k,Real.exp (precisionRowRate*dist (rootOrigin n i) (rootOrigin n k))*
      ‖generatedConditional n j 4 (fun _ _=>1) i k‖)≤conditionalRowConstant := by
  have hA := generatedPrecision_weighted_row_le (doubleIndex n) (fun _ _=>1)
    (by intros;simp) j
  have hh := conditional_weighted_row n (fun _=>1) (by intros;norm_num) _ hA i
  simpa only [generatedConditional,Circle.coe_one,one_pow] using hh

lemma generated_entry_exp_decay (n j : ℕ) (i k : RootIndex n) :
    ‖generatedConditional n j 4 (fun _ _=>1) i k‖≤conditionalRowConstant*
      Real.exp (-precisionRowRate*dist (rootOrigin n i) (rootOrigin n k)) := by
  have hh := (single_le_sum (s:=univ)
    (f:=fun k=>Real.exp (precisionRowRate*dist (rootOrigin n i) (rootOrigin n k))*
      ‖generatedConditional n j 4 (fun _ _=>1) i k‖)
    (fun _ _=>by positivity) (mem_univ k)).trans (generated_weighted_row n j i)
  calc
    _=Real.exp (-precisionRowRate*dist (rootOrigin n i) (rootOrigin n k))*
      (Real.exp (precisionRowRate*dist (rootOrigin n i) (rootOrigin n k))*
        ‖generatedConditional n j 4 (fun _ _=>1) i k‖) := by
      rw [←mul_assoc,←Real.exp_add]
      simp
    _≤Real.exp (-precisionRowRate*dist (rootOrigin n i) (rootOrigin n k))*conditionalRowConstant :=
      mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
    _=_ := mul_comm _ _

lemma gridSymbolCoefficient_exp_decay (n j : ℕ) (e f : FreeCell) (k : Fin 4→ℤ) (i : Fin 4) :
    ‖gridCoefficient n (torusSymbol j e f) k‖≤conditionalRowConstant*
      Real.exp (-precisionRowRate*((k i:ZMod (n+3)).valMinAbs.natAbs:ℝ)) := by
  rw [gridCoefficient_eq_entry]
  have hh := generated_entry_exp_decay n j
    ((rootCellEquiv n).symm (0,e)) ((rootCellEquiv n).symm (residue n k,f))
  rw [rootOrigin_rootCell,rootOrigin_rootCell] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ conditionalRowConstant_nonneg
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr precisionRowRate_pos.le)
  simpa only [residue,Pi.zero_apply,sub_zero] using coordinate_le_link_dist n 0 (residue n k) e.val.2 f.val.2 i

lemma symbolCoefficient_exp_decay (j : ℕ) (e f : FreeCell) (k : Fin 4→ℤ) (i : Fin 4) :
    ‖symbolCoefficient j e f k‖≤conditionalRowConstant*
      Real.exp (-precisionRowRate*(k i).natAbs) := by
  apply le_of_tendsto (symbolCoefficient_limit j e f k).norm
  filter_upwards [eventually_natAbs_valMinAbs (k i)] with n hn
  simpa only [hn] using gridSymbolCoefficient_exp_decay n j e f k i

lemma symbolCoefficient_real (j : ℕ) (e f : FreeCell) (k : Fin 4→ℤ) :
    (symbolCoefficient j e f k).im=0 := by
  have hh := Complex.continuous_im.continuousAt.tendsto.comp (symbolCoefficient_limit j e f k)
  have hz (n : ℕ) : (gridCoefficient n (torusSymbol j e f) k).im=0 := by
    rw [gridCoefficient_eq_entry]
    exact generatedConditional_identity_real n j _ _
  exact tendsto_nhds_unique hh (by simpa only [Function.comp_def,hz] using (tendsto_const_nhds :
    Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0)))

lemma symbolCoefficient_length_decay (j : ℕ) (e f : FreeCell) (k : Fin 4→ℤ) :
    ‖symbolCoefficient j e f k‖≤conditionalRowConstant*
      Real.exp (-(precisionRowRate/4)*(length k:ℝ)) :=
  coordinate_decay_to_length (by norm_num : 0<4) (symbolCoefficient j e f)
    conditionalRowConstant_nonneg precisionRowRate_pos.le (symbolCoefficient_exp_decay j e f) k

lemma summable_symbolCoefficient (j : ℕ) (e f : FreeCell) : Summable (symbolCoefficient j e f) := by
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (symbolCoefficient_length_decay j e f)
    ((summable_length_kernel (by linarith [precisionRowRate_pos] : 0<precisionRowRate/4) 4).mul_left _)

open MeasureTheory Mettapedia.Analysis.UnitTorusContinuousFourier

lemma torusSymbol_mul_inverse (j : ℕ) (e g : FreeCell) :
    (∑f,torusSymbol j e f*torusInverse j f g)=
      (if e=g then 1 else 0 : C(UnitAddTorus (Fin 4),ℂ)) := by
  ext x
  obtain ⟨p,rfl⟩ := isOpenQuotientMap_torusQuotient.surjective x
  simp only [ContinuousMap.sum_apply,ContinuousMap.mul_apply,torusSymbol,torusInverse,
    torusDescend_coe]
  have hh := Matrix.mul_nonsing_inv (conditionalSymbol j 4 (fun i=>2*Real.pi*p i))
    ((Matrix.isUnit_iff_isUnit_det _).mp (conditionalSymbol_posDef j _).isUnit)
  have he := congrFun (congrFun hh e) g
  by_cases h : e=g
  · simpa only [Matrix.mul_apply,Matrix.one_apply,inverseSymbol,h,ite_true,ContinuousMap.one_apply] using he
  · simpa only [Matrix.mul_apply,Matrix.one_apply,inverseSymbol,h,ite_false,ContinuousMap.zero_apply] using he

lemma symbol_inverse_convolution (j : ℕ) (e g : FreeCell) (k : Fin 4→ℤ) :
    (∑f,∑'u,symbolCoefficient j e f u*inverseCoefficient j f g (k-u))=
      if e=g ∧ k=0 then 1 else 0 := by
  have hh := congrArg (coefficientCLM (E:=ℂ) k) (torusSymbol_mul_inverse j e g)
  simp only [map_sum,coefficientCLM_apply] at hh
  have he (f : FreeCell) : mFourierCoeff (torusSymbol j e f*torusInverse j f g) k=
      ∑'u,symbolCoefficient j e f u*inverseCoefficient j f g (k-u) :=
    (coefficient_mul_hasSum _ _ (summable_symbolCoefficient j e f) k).tsum_eq.symm
  simp_rw [he] at hh
  rw [hh]
  by_cases h : e=g
  · simp only [h,ite_true,true_and]
    change mFourierCoeff (fun _ : UnitAddTorus (Fin 4)=>(1:ℂ)) k=_
    have h1 := mFourierCoeff_monomial k (0:Fin 4→ℤ) (1:ℂ)
    simpa only [mFourier_zero,ContinuousMap.one_apply,one_smul] using h1
  · simp only [h,ite_false,false_and]
    simp [mFourierCoeff]

lemma symbol_inverse_real_convolution (j : ℕ) (e g : FreeCell) (k : Fin 4→ℤ) :
    (∑f,∑'u,(symbolCoefficient j e f u).re*(inverseCoefficient j f g (k-u)).re)=
      if e=g ∧ k=0 then 1 else 0 := by
  have he (f : FreeCell) :
      (∑'u,symbolCoefficient j e f u*inverseCoefficient j f g (k-u)).re=
        ∑'u,(symbolCoefficient j e f u).re*(inverseCoefficient j f g (k-u)).re := by
    have hs : Summable (fun u=>symbolCoefficient j e f u*inverseCoefficient j f g (k-u)) :=
      (coefficient_mul_hasSum (torusSymbol j e f) (torusInverse j f g)
        (summable_symbolCoefficient j e f) k).summable
    rw [Complex.re_tsum hs]
    simp only [Complex.mul_re,symbolCoefficient_real,zero_mul,sub_zero]
  have hh := congrArg Complex.re (symbol_inverse_convolution j e g k)
  rw [Complex.re_sum] at hh
  simp_rw [he] at hh
  simpa only [apply_ite,Complex.one_re,Complex.zero_re] using hh

def symbolBudget : ℝ := conditionalRowConstant*budget 4 (precisionRowRate/8)

lemma symbolBudget_nonneg : 0 ≤ symbolBudget := by
  unfold symbolBudget budget
  exact mul_nonneg conditionalRowConstant_nonneg (by positivity)

lemma summable_symbolCoefficient_weighted (j : ℕ) (e f : FreeCell) :
    Summable (fun k=>Real.exp ((precisionRowRate/8)*(length k:ℝ))*‖symbolCoefficient j e f k‖) := by
  apply summable_weighted _ (M:=conditionalRowConstant)
    (η:=precisionRowRate/8) (ζ:=precisionRowRate/8)
    conditionalRowConstant_nonneg
    (by linarith [precisionRowRate_pos])
  intro k
  simpa only [show precisionRowRate/8+precisionRowRate/8=precisionRowRate/4 by ring]
    using symbolCoefficient_length_decay j e f k

lemma tsum_symbolCoefficient_weighted_le (j : ℕ) (e f : FreeCell) :
    (∑'k,Real.exp ((precisionRowRate/8)*(length k:ℝ))*‖symbolCoefficient j e f k‖)≤ symbolBudget := by
  apply tsum_weighted_le _ (M:=conditionalRowConstant)
    (η:=precisionRowRate/8) (ζ:=precisionRowRate/8)
    conditionalRowConstant_nonneg
    (by linarith [precisionRowRate_pos])
  intro k
  simpa only [show precisionRowRate/8+precisionRowRate/8=precisionRowRate/4 by ring]
    using symbolCoefficient_length_decay j e f k

lemma symbol_momentTerm_bound (j : ℕ) (e f : FreeCell)
    (η : ℝ) (hη : η≤precisionRowRate/16) (r : ℕ) (k : Fin 4→ℤ) :
    momentTerm (fun k=>(symbolCoefficient j e f k).re) η r k≤
      ((r.factorial:ℝ)/(precisionRowRate/16)^r)*
        (Real.exp ((precisionRowRate/8)*(length k:ℝ))*‖symbolCoefficient j e f k‖) := by
  have hρ : 0<precisionRowRate/16 := div_pos precisionRowRate_pos (by norm_num)
  have he : Real.exp ((η+precisionRowRate/16)*(WilsonCovariantFourierProduct.integerLength k:ℝ))≤
      Real.exp ((precisionRowRate/8)*(WilsonCovariantFourierProduct.integerLength k:ℝ)) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith
  calc
    _≤‖symbolCoefficient j e f k‖*Real.exp (η*(WilsonCovariantFourierProduct.integerLength k:ℝ))*
        ((r.factorial:ℝ)/(precisionRowRate/16)^r*
          Real.exp ((precisionRowRate/16)*(WilsonCovariantFourierProduct.integerLength k:ℝ))) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (Real.exp_pos _).le)
        (length_pow_le_exp hρ r k) (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    _=((r.factorial:ℝ)/(precisionRowRate/16)^r)*
        (Real.exp ((η+precisionRowRate/16)*(WilsonCovariantFourierProduct.integerLength k:ℝ))*
          ‖symbolCoefficient j e f k‖) := by
      rw [add_mul,Real.exp_add];ring
    _≤_ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (by positivity)

lemma summable_symbol_moment (j : ℕ) (e f : FreeCell)
    (η : ℝ) (hη : η≤precisionRowRate/16) (r : ℕ) :
    Summable (momentTerm (fun k=>(symbolCoefficient j e f k).re) η r) :=
  Summable.of_nonneg_of_le (momentTerm_nonneg _ _ _) (symbol_momentTerm_bound j e f η hη r)
    ((summable_symbolCoefficient_weighted j e f).mul_left _)

lemma symbol_coefficientMoment_le (j : ℕ) (e f : FreeCell)
    (η : ℝ) (hη : η≤precisionRowRate/16) (r : ℕ) :
    coefficientMoment (fun k=>(symbolCoefficient j e f k).re) η r≤
      ((r.factorial:ℝ)/(precisionRowRate/16)^r)*symbolBudget := by
  calc
    _≤∑'k,((r.factorial:ℝ)/(precisionRowRate/16)^r)*
        (Real.exp ((precisionRowRate/8)*(length k:ℝ))*‖symbolCoefficient j e f k‖) :=
      Summable.tsum_le_tsum (symbol_momentTerm_bound j e f η hη r)
        (summable_symbol_moment j e f η hη r)
        ((summable_symbolCoefficient_weighted j e f).mul_left _)
    _≤_ := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (tsum_symbolCoefficient_weighted_le j e f)
        (by positivity [precisionRowRate_pos])

lemma torusInverse_mul_symbol (j : ℕ) (e g : FreeCell) :
    (∑f,torusInverse j e f*torusSymbol j f g)=
      (if e=g then 1 else 0 : C(UnitAddTorus (Fin 4),ℂ)) := by
  ext x
  obtain ⟨p,rfl⟩ := isOpenQuotientMap_torusQuotient.surjective x
  simp only [ContinuousMap.sum_apply,ContinuousMap.mul_apply,torusInverse,torusSymbol,
    torusDescend_coe]
  have hh := Matrix.nonsing_inv_mul (conditionalSymbol j 4 (fun i=>2*Real.pi*p i))
    ((Matrix.isUnit_iff_isUnit_det _).mp (conditionalSymbol_posDef j _).isUnit)
  have he := congrFun (congrFun hh e) g
  by_cases h : e=g
  · simpa only [Matrix.mul_apply,Matrix.one_apply,inverseSymbol,h,ite_true,ContinuousMap.one_apply] using he
  · simpa only [Matrix.mul_apply,Matrix.one_apply,inverseSymbol,h,ite_false,ContinuousMap.zero_apply] using he

lemma inverse_symbol_convolution (j : ℕ) (e g : FreeCell) (k : Fin 4→ℤ) :
    (∑f,∑'u,inverseCoefficient j e f u*symbolCoefficient j f g (k-u))=
      if e=g ∧ k=0 then 1 else 0 := by
  have hh := congrArg (coefficientCLM (E:=ℂ) k) (torusInverse_mul_symbol j e g)
  simp only [map_sum,coefficientCLM_apply] at hh
  have he (f : FreeCell) : mFourierCoeff (torusInverse j e f*torusSymbol j f g) k=
      ∑'u,inverseCoefficient j e f u*symbolCoefficient j f g (k-u) :=
    (coefficient_mul_hasSum _ _ (summable_inverseCoefficient j e f) k).tsum_eq.symm
  simp_rw [he] at hh
  rw [hh]
  by_cases h : e=g
  · simp only [h,ite_true,true_and]
    change mFourierCoeff (fun _ : UnitAddTorus (Fin 4)=>(1:ℂ)) k=_
    have h1 := mFourierCoeff_monomial k (0:Fin 4→ℤ) (1:ℂ)
    simpa only [mFourier_zero,ContinuousMap.one_apply,one_smul] using h1
  · simp only [h,ite_false,false_and]
    simp [mFourierCoeff]

lemma inverse_symbol_real_convolution (j : ℕ) (e g : FreeCell) (k : Fin 4→ℤ) :
    (∑f,∑'u,(inverseCoefficient j e f u).re*(symbolCoefficient j f g (k-u)).re)=
      if e=g ∧ k=0 then 1 else 0 := by
  have he (f : FreeCell) :
      (∑'u,inverseCoefficient j e f u*symbolCoefficient j f g (k-u)).re=
        ∑'u,(inverseCoefficient j e f u).re*(symbolCoefficient j f g (k-u)).re := by
    have hs : Summable (fun u=>inverseCoefficient j e f u*symbolCoefficient j f g (k-u)) :=
      (coefficient_mul_hasSum (torusInverse j e f) (torusSymbol j f g)
        (summable_inverseCoefficient j e f) k).summable
    rw [Complex.re_tsum hs]
    simp only [Complex.mul_re,inverseCoefficient_real,zero_mul,sub_zero]
  have hh := congrArg Complex.re (inverse_symbol_convolution j e g k)
  rw [Complex.re_sum] at hh
  simp_rw [he] at hh
  simpa only [apply_ite,Complex.one_re,Complex.zero_re] using hh

def realSymbolCoefficient (j : ℕ) (e f : FreeCell) (k : Fin 4→ℤ) : ℝ :=
  (symbolCoefficient j e f k).re

def realInverseCoefficient (j : ℕ) (e f : FreeCell) (k : Fin 4→ℤ) : ℝ :=
  (inverseCoefficient j e f k).re

lemma summable_realSymbol_abs (j : ℕ) (e f : FreeCell) :
    Summable (fun k=>|realSymbolCoefficient j e f k|) := by
  apply (summable_symbol_moment j e f 0 (div_nonneg precisionRowRate_pos.le (by norm_num)) 0).congr
  intro k
  simp [momentTerm,realSymbolCoefficient]

lemma summable_realInverse_abs (j : ℕ) (e f : FreeCell) :
    Summable (fun k=>|realInverseCoefficient j e f k|) := by
  apply (summable_inverse_moment j e f 0 (div_nonneg conditionalInverseRate_pos.le (by norm_num)) 0).congr
  intro k
  simp [momentTerm,realInverseCoefficient]

def filterRate : ℝ := min precisionRowRate conditionalInverseRate/16

lemma filterRate_pos : 0 < filterRate := by
  exact div_pos (lt_min precisionRowRate_pos conditionalInverseRate_pos) (by norm_num)

lemma filterRate_le : filterRate≤precisionRowRate/16 ∧ filterRate≤conditionalInverseRate/16 := by
  constructor
  · exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  · exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)

def forwardFirstMoment : ℝ := symbolBudget/(precisionRowRate/16)
def inverseFirstMoment : ℝ := inverseBudget/(conditionalInverseRate/16)
def inverseProductConstant : ℝ := 33614*forwardFirstMoment*inverseFirstMoment

lemma conditional_rootFilter_inverse_error {n : ℕ} (U : Link 4 n→SU2WilsonBlockPilot.SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : WilsonCovariantCommutator.Regular U θ)
    (j : ℕ) (η : ℝ) (hη : 0≤η) (hηu : η≤filterRate)
    (o : Site 4 n) (f : RootIndex n→ℍ[ℝ]) :
    rootWeightedNorm η o (rootFilter U (realInverseCoefficient j)
      (rootFilter U (realSymbolCoefficient j) f)-f)≤
      inverseProductConstant*θ*rootWeightedNorm η o f := by
  have ha := hηu.trans filterRate_le.1
  have hb := hηu.trans filterRate_le.2
  have hA : 0≤forwardFirstMoment := div_nonneg symbolBudget_nonneg (by linarith [precisionRowRate_pos])
  have hB : 0≤ inverseFirstMoment := div_nonneg inverseBudget_pos.le (by linarith [conditionalInverseRate_pos])
  have hAb (e g : FreeCell) : coefficientMoment (realSymbolCoefficient j e g) η 1≤forwardFirstMoment := by
    change coefficientMoment (fun k=>(symbolCoefficient j e g k).re) η 1≤forwardFirstMoment
    simpa only [forwardFirstMoment,Nat.factorial_one,Nat.cast_one,pow_one,one_div,div_eq_mul_inv,mul_comm,one_mul] using
      symbol_coefficientMoment_le j e g η ha 1
  have hBb (e g : FreeCell) : coefficientMoment (realInverseCoefficient j e g) η 1≤ inverseFirstMoment := by
    change coefficientMoment (fun k=>(inverseCoefficient j e g k).re) η 1≤ inverseFirstMoment
    simpa only [inverseFirstMoment,Nat.factorial_one,Nat.cast_one,pow_one,one_div,div_eq_mul_inv,mul_comm,one_mul] using
      inverse_coefficientMoment_le j e g η hb 1
  have hh := rootFilter_inverse_error U θ hθ hreg
    (realInverseCoefficient j) (realSymbolCoefficient j)
    (summable_realInverse_abs j) (summable_realSymbol_abs j)
    (inverse_symbol_real_convolution j) η hη
    (fun e g=>summable_inverse_moment j e g η hb 1)
    (fun e g=>summable_symbol_moment j e g η ha 1)
    inverseFirstMoment forwardFirstMoment hB hA hBb hAb o f
  exact hh.trans_eq (by unfold inverseProductConstant;ring)

lemma conditionalInverseRate_le_precisionRowRate : conditionalInverseRate≤precisionRowRate := by
  open Mettapedia.ProbabilityTheory.LocalizedResolvent in
  have hh := decayFraction_le_half cellRatio_bounds.1 cellRatio_bounds.2
    (show 1≤1+conditionalRowConstant/6 from le_add_of_nonneg_right (div_nonneg conditionalRowConstant_nonneg (by norm_num)))
  have hx := mul_le_mul_of_nonneg_right hh precisionRowRate_pos.le
  change conditionalInverseRate≤precisionRowRate
  unfold conditionalInverseRate Mettapedia.ProbabilityTheory.LocalizedResolvent.inverseDecayRate
  change (Mettapedia.ProbabilityTheory.LocalizedResolvent.decayFraction cellRatio
    (1+conditionalRowConstant/6))*precisionRowRate≤precisionRowRate
  linarith [precisionRowRate_pos]

lemma filterRate_eq : filterRate=conditionalInverseRate/16 := by
  unfold filterRate
  rw [min_eq_right conditionalInverseRate_le_precisionRowRate]

lemma frozen_rate_le_filterRate :
    min WilsonKineticReference.factorDecayRate conditionalInverseRate/1024≤filterRate := by
  rw [filterRate_eq]
  have hm := min_le_right WilsonKineticReference.factorDecayRate conditionalInverseRate
  have hp := conditionalInverseRate_pos
  linarith

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalInverse
