/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCovariantPrincipalBound
import Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingProducts
import Mettapedia.Analysis.PeriodicFourierAlgebra
import Mettapedia.Analysis.UnitTorusFourierReal

/-!
# Complementary factors for the full integer-path Wilson reference

The Wilson momentum factor and its positive complement have squared norms
summing to `1024 - wilsonReserve`. Their four real coefficient
correlations therefore cancel to a delta coefficient. The corresponding
covariant principal operators retain every integer path, including torus
windings, so this cancellation requires no lower bound on the torus side.

For `B = coefficientBudget` and `rho = factorDecayRate / 16`, each filter's
Gram error costs at most `6 * theta * B^2 / rho^2` times curl energy.
Discarding the nonnegative complementary filter energies proves

  integerQuadratic j U A <= (1024 + 24 * theta * B^2 / rho^2) * fieldEnergy U A.

In particular the coefficient is at most 1025 for
`theta <= rho^2 / (24 * B^2)`. This positive window and the upper coefficient
precede reference depth, volume, background and tangent. Regularity only
bounds plaquette chords; no trivial-holonomy assumption is made.

This is a quadratic comparison. Nonlinear contact terms, current conditional
measures, sourced partition normalizations and large-field reconstruction
require their separate estimates.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open Finset Filter
open scoped Classical Quaternion Topology ContDiff InnerProductSpace ComplexConjugate
namespace Mettapedia.QuantumTheory.YangMills.WilsonIntegerComplement
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonAveragedBlock SU2WilsonBlockPilot
open WilsonKineticReference WilsonKineticWinding WilsonKineticWindingOperators
open WilsonCovariantEnergy WilsonFlatKineticComparison
open WilsonCovariantPrincipalBound WilsonCovariantCommutator WilsonCovariantFourierProduct
open Mettapedia.Analysis PeriodicFourierLocalization PeriodicFourierAlgebra UnitAddTorus

lemma complementFactor_coordinate_lipschitz (j : ℕ) (μ ν : Fin 4) (p : Fin 4 → ℝ)
    (i : Fin 4) (s t : ℝ) :
    ‖complementFactor j (Function.update p i s) μ ν-complementFactor j (Function.update p i t) μ ν‖≤
      (40000/(factorRadius/2))*|s-t| := by
  have hd := contDiff_complementFactor_coordinate j p i μ ν
  have hb (x : ℝ) : ‖deriv (fun y : ℝ=>complementFactor j (Function.update p i y) μ ν) x‖≤40000/(factorRadius/2) := by
    simpa only [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,one_mul,pow_one] using
      complementFactor_iteratedDeriv_bound j p i μ ν 1 x
  have hh:=Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x (_ : x∈(Set.univ : Set ℝ))=>hd.differentiable (by simp) x)
    (fun x _=>hb x) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ t) (Set.mem_univ s)
  simpa only [Real.norm_eq_abs] using hh

lemma continuous_complementFactor (j : ℕ) (μ ν : Fin 4) :
    Continuous (fun p : Fin 4 → ℝ=>complementFactor j p μ ν) :=
  continuous_of_coordinate_lipschitz _ (C:=40000/(factorRadius/2)) (by positivity [factorRadius_pos])
    (complementFactor_coordinate_lipschitz j μ ν)

lemma complementFactor_phase_invariant (j : ℕ) (μ ν : Fin 4) (p q : Fin 4 → ℝ)
    (h : torusQuotient p=torusQuotient q) :
    complementFactor j (fun i=>2*Real.pi*p i) μ ν=complementFactor j (fun i=>2*Real.pi*q i) μ ν := by
  apply angular_periodic_quotient_eq (fun a=>complementFactor j a μ ν) _ p q h
  intro a i
  simpa only [Function.update_eq_self] using complementFactor_coordinate_periodic j a i μ ν (a i)

def torusComplement (j : ℕ) (μ ν : Fin 4) : C(UnitAddTorus (Fin 4),ℂ) :=
  torusDescend (fun p : Fin 4 → ℝ=>complementFactor j (fun i=>2*Real.pi*p i) μ ν)
    ((continuous_complementFactor j μ ν).comp (by fun_prop)) (complementFactor_phase_invariant j μ ν)

lemma realLift_torusComplement (j : ℕ) (μ ν : Fin 4) (p : Fin 4 → ℝ) :
    realLift (torusComplement j μ ν) p=complementFactor j p μ ν := by
  unfold realLift torusComplement
  rw [show (fun i=>(p i/(2*Real.pi):UnitAddCircle))=torusQuotient (fun i=>p i/(2*Real.pi)) from rfl,
    torusDescend_coe]
  congr 1
  funext i
  field_simp

def complementCoefficient (j : ℕ) (μ ν : Fin 4) (k : Fin 4 → ℤ) : ℂ :=
  mFourierCoeff (torusComplement j μ ν) k

theorem complementCoefficient_exp_decay (j : ℕ) (μ ν : Fin 4) (k : Fin 4 → ℤ) (i : Fin 4) :
    ‖complementCoefficient j μ ν k‖≤80000*Real.exp (-factorDecayRate*(k i).natAbs) := by
  change ‖mFourierCoeff (torusComplement j μ ν) k‖≤_
  have he : realLift (torusComplement j μ ν)=(fun p=>complementFactor j p μ ν) :=
    funext (realLift_torusComplement j μ ν)
  have hh := norm_mFourierCoeff_exp_decay 3 (torusComplement j μ ν) k i
    (R:=factorRadius) (B:=40000) factorRadius_pos
  rw [he] at hh
  have h1 : ∀b : Fin 3 → ℝ,ContDiff ℝ ∞ (fun x : ℝ=>complementFactor j (i.insertNth x b) μ ν) := by
    intro b
    simpa only [Fin.update_insertNth] using contDiff_complementFactor_coordinate j (i.insertNth 0 b) i μ ν
  have h2 : ∀b : Fin 3 → ℝ,Function.Periodic (fun x : ℝ=>complementFactor j (i.insertNth x b) μ ν) (2*Real.pi) := by
    intro b
    simpa only [Fin.update_insertNth] using complementFactor_coordinate_periodic j (i.insertNth 0 b) i μ ν
  have h3 : ∀b : Fin 3 → ℝ,∀m : ℕ,∀x : ℝ,‖iteratedDeriv m (fun y : ℝ=>complementFactor j (i.insertNth y b) μ ν) x‖≤(m.factorial:ℝ)*40000/(factorRadius/2)^m := by
    intro b m x
    simpa only [Fin.update_insertNth] using complementFactor_iteratedDeriv_bound j (i.insertNth 0 b) i μ ν m x
  simpa only [show (2:ℝ)*40000=80000 by norm_num,factorDecayRate] using hh h1 h2 h3

open Mettapedia.Analysis.ExponentialLattice
lemma complementCoefficient_length_decay (j : ℕ) (μ ν : Fin 4) (k : Fin 4 → ℤ) :
    ‖complementCoefficient j μ ν k‖≤80000*Real.exp (-(factorDecayRate/4)*(length k:ℝ)) :=
  coordinate_decay_to_length (by norm_num : 0<4) (complementCoefficient j μ ν)
    (by norm_num) factorDecayRate_pos.le (complementCoefficient_exp_decay j μ ν) k

lemma summable_complementCoefficient (j : ℕ) (μ ν : Fin 4) :
    Summable (complementCoefficient j μ ν) := by
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
    (complementCoefficient_length_decay j μ ν)
    ((summable_length_kernel (by linarith [factorDecayRate_pos] : 0<factorDecayRate/4) 4).mul_left 80000)

lemma torus_gram_sum (j : ℕ) (μ ν : Fin 4) :
    star (torusFactor j μ ν)*torusFactor j μ ν+
      star (torusComplement j μ ν)*torusComplement j μ ν=
      ContinuousMap.const _ ((1024-wilsonReserve:ℝ):ℂ) := by
  ext x
  obtain ⟨p,rfl⟩ := isOpenQuotientMap_torusQuotient.surjective x
  change star (torusFactor j μ ν (torusQuotient p))*torusFactor j μ ν (torusQuotient p)+
    star (torusComplement j μ ν (torusQuotient p))*torusComplement j μ ν (torusQuotient p)=_
  simp only [torusFactor,torusComplement,torusDescend_coe]
  simp only [Complex.star_def,Complex.conj_mul',ContinuousMap.const_apply]
  have h1:=momentumFactor_norm_sq j (fun i=>2*Real.pi*p i) μ ν
  have h2:=complementFactor_norm_sq j (fun i=>2*Real.pi*p i) μ ν
  have he : ‖momentumFactor j (fun i=>2*Real.pi*p i) μ ν‖^2+
      ‖complementFactor j (fun i=>2*Real.pi*p i) μ ν‖^2=1024-wilsonReserve := by linarith
  exact_mod_cast he

lemma coefficient_star {ι : Type*} [Fintype ι]
    (f : C(UnitAddTorus ι,ℂ)) (k : ι→ℤ) :
    mFourierCoeff (star f) k=star (mFourierCoeff f (-k)) := by
  exact UnitTorusFourierReal.mFourierCoeff_conj f k

lemma coefficient_autocorrelation {ι : Type*} [Fintype ι]
    (f : C(UnitAddTorus ι,ℂ)) (hf : Summable (mFourierCoeff f)) (r : ι→ℤ) :
    HasSum (fun k=>star (mFourierCoeff f k)*mFourierCoeff f (r+k))
      (mFourierCoeff (star f*f) r) := by
  have hstar : Summable (mFourierCoeff (star f)) := by
    have he : mFourierCoeff (star f)=(fun k=>star (mFourierCoeff f (-k))) :=
      funext (coefficient_star f)
    rw [he]
    exact (hf.comp_injective (Equiv.neg _).injective).star
  have h:=coefficient_mul_hasSum (star f) f hstar r
  have h':=((Equiv.neg (ι→ℤ)).hasSum_iff).mpr h
  change HasSum (fun k=>mFourierCoeff (star f) (-k)*mFourierCoeff f (r-(-k))) _ at h'
  simpa only [coefficient_star,neg_neg,sub_neg_eq_add] using h'


open Mettapedia.Analysis.UnitTorusContinuousFourier

def component (c : (Fin 4→ℤ)→ℂ) (b : Bool) (k : Fin 4→ℤ) : ℝ :=
  if b then (c k).im else (c k).re

lemma component_abs_le (c : (Fin 4→ℤ)→ℂ) (b : Bool) (k : Fin 4→ℤ) :
    |component c b k|≤‖c k‖ := by
  cases b
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

lemma component_summable (c : (Fin 4→ℤ)→ℂ) (hc : Summable c) (b : Bool) :
    Summable (fun k=>|component c b k|) :=
  Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (component_abs_le c b) hc.norm

def autocorrelation (a : (Fin 4→ℤ)→ℝ) (r : Fin 4→ℤ) : ℝ :=
  ∑'k,a k*a (r+k)

lemma autocorrelation_summable (a : (Fin 4→ℤ)→ℝ)
    (ha : Summable (fun k=>|a k|)) (r : Fin 4→ℤ) :
    Summable (fun k=>a k*a (r+k)) := by
  have hh:=(ha.mul_of_nonneg ha (fun _=>abs_nonneg _) (fun _=>abs_nonneg _)).comp_injective
    (show Function.Injective (fun k : Fin 4→ℤ=>(k,r+k)) from fun _ _ h=>congrArg Prod.fst h)
  change Summable (fun k=>|a k| * |a (r+k)|) at hh
  exact (hh.congr (fun k=>(abs_mul _ _).symm)).of_abs

lemma real_autocorrelation (f : C(UnitAddTorus (Fin 4),ℂ))
    (hf : Summable (mFourierCoeff f)) (r : Fin 4→ℤ) :
    autocorrelation (component (mFourierCoeff f) false) r+
      autocorrelation (component (mFourierCoeff f) true) r=
      (mFourierCoeff (star f*f) r).re := by
  have hh:=congrArg Complex.re (coefficient_autocorrelation f hf r).tsum_eq
  rw [Complex.re_tsum (coefficient_autocorrelation f hf r).summable] at hh
  simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add] at hh
  unfold autocorrelation
  rw [←Summable.tsum_add (autocorrelation_summable _ (component_summable _ hf false) r)
    (autocorrelation_summable _ (component_summable _ hf true) r)]
  exact hh

lemma complementary_autocorrelation (j : ℕ) (μ ν : Fin 4) (r : Fin 4→ℤ) :
    (autocorrelation (component (factorCoefficient j μ ν) false) r+
      autocorrelation (component (factorCoefficient j μ ν) true) r)+
    (autocorrelation (component (complementCoefficient j μ ν) false) r+
      autocorrelation (component (complementCoefficient j μ ν) true) r)=
      if r=0 then 1024-wilsonReserve else 0 := by
  unfold factorCoefficient complementCoefficient
  rw [real_autocorrelation _ (summable_factorCoefficient j μ ν),
    real_autocorrelation _ (summable_complementCoefficient j μ ν)]
  have hh:=congrArg (coefficientCLM (E:=ℂ) r) (torus_gram_sum j μ ν)
  simp only [map_add,coefficientCLM_apply] at hh
  rw [←Complex.add_re,hh]
  have hc:=mFourierCoeff_monomial r (0:Fin 4→ℤ) ((1024-wilsonReserve:ℝ):ℂ)
  have hfun : (fun x : UnitAddTorus (Fin 4)=>mFourier (0:Fin 4→ℤ) x • ((1024-wilsonReserve:ℝ):ℂ))=
      (ContinuousMap.const _ ((1024-wilsonReserve:ℝ):ℂ) : UnitAddTorus (Fin 4)→ℂ) := by
    funext x
    rw [mFourier_zero]
    change (1:ℂ)*((1024-wilsonReserve:ℝ):ℂ)=((1024-wilsonReserve:ℝ):ℂ)
    exact one_mul _
  rw [hfun] at hc
  simpa only [apply_ite,Complex.ofReal_re,Complex.zero_re] using congrArg Complex.re hc

def gramPairEquiv : ((Fin 4→ℤ)×(Fin 4→ℤ)) ≃ ((Fin 4→ℤ)×(Fin 4→ℤ)) where
  toFun k := (k.2,k.1+k.2)
  invFun k := (k.2-k.1,k.1)
  left_inv k := by ext <;> simp
  right_inv k := by ext <;> simp

lemma integerPrincipal_autocorrelation {n : ℕ} (U : Link 4 n→SU2)
    (a : (Fin 4→ℤ)→ℝ) (ha : Summable (fun k=>|a k|)) (f : WilsonCovariantEnergy.Field n) :
    integerPrincipal U a f=integerFilter U (autocorrelation a) f := by
  have hp:=summable_word_pairs U a ha (fun k=>coordinateWord (k.2-k.1)) f
  rw [integerPrincipal,←gramPairEquiv.tsum_eq]
  have he : (fun k : (Fin 4→ℤ)×(Fin 4→ℤ)=>
      (a (gramPairEquiv k).1*a (gramPairEquiv k).2) •
        word U (coordinateWord ((gramPairEquiv k).2-(gramPairEquiv k).1)) f)=
      (fun k : (Fin 4→ℤ)×(Fin 4→ℤ)=>
        (a k.2*a (k.1+k.2)) • word U (coordinateWord k.1) f) := by
    funext k
    simp only [gramPairEquiv,Equiv.coe_fn_mk,add_sub_cancel_right]
  rw [he]
  have hpair:=(hp.comp_injective gramPairEquiv.injective).congr (fun k=>congrFun he k)
  rw [hpair.tsum_prod,integerFilter]
  apply tsum_congr
  intro r
  exact (autocorrelation_summable a ha r).tsum_smul_const (word U (coordinateWord r) f)


lemma autocorrelation_abs_summable (a : (Fin 4→ℤ)→ℝ)
    (ha : Summable (fun k=>|a k|)) : Summable (fun r=>|autocorrelation a r|) := by
  have hp := ha.mul_of_nonneg ha (fun _=>abs_nonneg _) (fun _=>abs_nonneg _)
  have hs : Summable (fun k : (Fin 4→ℤ)×(Fin 4→ℤ)=>|a k.2| * |a (k.1+k.2)|) := by
    have h := hp.comp_injective gramPairEquiv.injective
    exact h
  apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) _ hs.prod
  intro r
  have ht : Summable (fun k=>‖a k*a (r+k)‖) := by
    simpa only [Real.norm_eq_abs,abs_mul] using hs.prod_factor r
  simpa only [Real.norm_eq_abs,autocorrelation,abs_mul] using norm_tsum_le_tsum_norm ht

lemma integerFilter_coefficient_add {n : ℕ} (U : Link 4 n→SU2)
    (a b : (Fin 4→ℤ)→ℝ) (ha : Summable (fun k=>|a k|))
    (hb : Summable (fun k=>|b k|)) (f : WilsonCovariantEnergy.Field n) :
    integerFilter U (a+b) f=integerFilter U a f+integerFilter U b f := by
  simp only [integerFilter,Pi.add_apply,add_smul]
  exact (summable_word_series U a ha coordinateWord f).tsum_add
    (summable_word_series U b hb coordinateWord f)

lemma complementary_principal {n : ℕ} (U : Link 4 n→SU2) (j : ℕ) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) :
    (integerPrincipal U (component (factorCoefficient j μ ν) false) f+
      integerPrincipal U (component (factorCoefficient j μ ν) true) f)+
    (integerPrincipal U (component (complementCoefficient j μ ν) false) f+
      integerPrincipal U (component (complementCoefficient j μ ν) true) f)=
      (1024-wilsonReserve) • f := by
  let a := component (factorCoefficient j μ ν)
  let b := component (complementCoefficient j μ ν)
  have ha (i : Bool) := component_summable _ (summable_factorCoefficient j μ ν) i
  have hb (i : Bool) := component_summable _ (summable_complementCoefficient j μ ν) i
  simp_rw [integerPrincipal_autocorrelation U _ (ha false),
    integerPrincipal_autocorrelation U _ (ha true),
    integerPrincipal_autocorrelation U _ (hb false),
    integerPrincipal_autocorrelation U _ (hb true)]
  rw [←integerFilter_coefficient_add U _ _ (autocorrelation_abs_summable _ (ha false))
      (autocorrelation_abs_summable _ (ha true)),
    ←integerFilter_coefficient_add U _ _ (autocorrelation_abs_summable _ (hb false))
      (autocorrelation_abs_summable _ (hb true))]
  have hac : Summable (fun r=>|autocorrelation (a false) r+autocorrelation (a true) r|) :=
    ((autocorrelation_abs_summable _ (ha false)).of_abs.add
      (autocorrelation_abs_summable _ (ha true)).of_abs).abs
  have hbc : Summable (fun r=>|autocorrelation (b false) r+autocorrelation (b true) r|) :=
    ((autocorrelation_abs_summable _ (hb false)).of_abs.add
      (autocorrelation_abs_summable _ (hb true)).of_abs).abs
  change integerFilter U (autocorrelation (a false)+autocorrelation (a true)) f+
    integerFilter U (autocorrelation (b false)+autocorrelation (b true)) f=_
  rw [←integerFilter_coefficient_add U (autocorrelation (a false)+autocorrelation (a true))
    (autocorrelation (b false)+autocorrelation (b true)) hac hbc]
  have he : (autocorrelation (a false)+autocorrelation (a true))+
      (autocorrelation (b false)+autocorrelation (b true))=
      (fun r=>if r=0 then 1024-wilsonReserve else 0) :=
    funext (complementary_autocorrelation j μ ν)
  change integerFilter U ((autocorrelation (a false)+autocorrelation (a true))+
      (autocorrelation (b false)+autocorrelation (b true))) f=_
  rw [he,integerFilter]
  simp only [ite_smul,zero_smul]
  rw [tsum_ite_eq]
  simp [coordinateWord,coordinateWords,axisWord,word]

theorem summable_complementCoefficient_weighted (j : ℕ) (μ ν : Fin 4) :
    Summable (fun k=>Real.exp ((factorDecayRate/8)*(length k:ℝ))*‖complementCoefficient j μ ν k‖) := by
  apply summable_weighted (complementCoefficient j μ ν) (M:=80000) (η:=factorDecayRate/8) (ζ:=factorDecayRate/8) (by norm_num) (by linarith [factorDecayRate_pos])
  intro k
  simpa only [show factorDecayRate/8+factorDecayRate/8=factorDecayRate/4 by ring] using complementCoefficient_length_decay j μ ν k

theorem tsum_complementCoefficient_weighted_le (j : ℕ) (μ ν : Fin 4) :
    (∑'k,Real.exp ((factorDecayRate/8)*(length k:ℝ))*‖complementCoefficient j μ ν k‖)≤coefficientBudget := by
  unfold coefficientBudget
  apply tsum_weighted_le (complementCoefficient j μ ν) (M:=80000) (η:=factorDecayRate/8) (ζ:=factorDecayRate/8) (by norm_num) (by linarith [factorDecayRate_pos])
  intro k
  simpa only [show factorDecayRate/8+factorDecayRate/8=factorDecayRate/4 by ring] using complementCoefficient_length_decay j μ ν k

lemma complement_momentTerm_bound (j : ℕ) (μ ν : Fin 4) (b : Bool)
    (η : ℝ) (hη : η≤factorDecayRate/16) (r : ℕ) (k : Fin 4→ℤ) :
    momentTerm (component (complementCoefficient j μ ν) b) η r k≤
      ((r.factorial:ℝ)/(factorDecayRate/16)^r)*
        (Real.exp ((factorDecayRate/8)*(Mettapedia.Analysis.ExponentialLattice.length k:ℝ))*
          ‖complementCoefficient j μ ν k‖) := by
  have hρ : 0<factorDecayRate/16 := div_pos factorDecayRate_pos (by norm_num)
  have he : Real.exp ((η+factorDecayRate/16)*(integerLength k:ℝ))≤
      Real.exp ((factorDecayRate/8)*(integerLength k:ℝ)) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith
  have hc : 0≤(r.factorial:ℝ)/(factorDecayRate/16)^r := by positivity
  calc
    _≤‖complementCoefficient j μ ν k‖*Real.exp (η*(integerLength k:ℝ))*
        ((r.factorial:ℝ)/(factorDecayRate/16)^r*Real.exp ((factorDecayRate/16)*(integerLength k:ℝ))) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (component_abs_le (complementCoefficient j μ ν) b k) (Real.exp_pos _).le)
        (length_pow_le_exp hρ r k) (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    _=((r.factorial:ℝ)/(factorDecayRate/16)^r)*
        (Real.exp ((η+factorDecayRate/16)*(integerLength k:ℝ))*‖complementCoefficient j μ ν k‖) := by
      rw [add_mul,Real.exp_add];ring
    _≤_ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right he (norm_nonneg _)) hc

lemma summable_complement_moment (j : ℕ) (μ ν : Fin 4) (b : Bool)
    (η : ℝ) (hη : η≤factorDecayRate/16) (r : ℕ) :
    Summable (momentTerm (component (complementCoefficient j μ ν) b) η r) := by
  exact Summable.of_nonneg_of_le (momentTerm_nonneg _ _ _) (complement_momentTerm_bound j μ ν b η hη r)
    ((summable_complementCoefficient_weighted j μ ν).mul_left ((r.factorial:ℝ)/(factorDecayRate/16)^r))

/-- Factorial moments of the positive complementary factor. -/
lemma complement_coefficientMoment_le (j : ℕ) (μ ν : Fin 4) (b : Bool)
    (η : ℝ) (hη : η≤factorDecayRate/16) (r : ℕ) :
    coefficientMoment (component (complementCoefficient j μ ν) b) η r≤
      ((r.factorial:ℝ)/(factorDecayRate/16)^r)*coefficientBudget := by
  calc
    _≤∑'k,((r.factorial:ℝ)/(factorDecayRate/16)^r)*
        (Real.exp ((factorDecayRate/8)*(Mettapedia.Analysis.ExponentialLattice.length k:ℝ))*
          ‖complementCoefficient j μ ν k‖) :=
      Summable.tsum_le_tsum (complement_momentTerm_bound j μ ν b η hη r)
        (summable_complement_moment j μ ν b η hη r)
        ((summable_complementCoefficient_weighted j μ ν).mul_left _)
    _≤_ := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (tsum_complementCoefficient_weighted_le j μ ν) (by positivity [factorDecayRate_pos])

/-- Weighted Gram error for the complementary coefficient families. -/
theorem complement_integerGramError_weighted {n : ℕ} (U : Link 4 n→SU2) (θ : ℝ)
    (hθ : 0≤θ) (hreg : Regular U θ) (j : ℕ) (μ ν : Fin 4) (b : Bool)
    (η : ℝ) (hη : 0≤η) (hηupper : η≤factorDecayRate/16)
    (o : Site 4 n) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (integerGramError U (component (complementCoefficient j μ ν) b) f)≤
      (6*θ*coefficientBudget^2/(factorDecayRate/16)^2)*weightedNorm η o f := by
  have h := integerGramError_weighted U θ hθ hreg (component (complementCoefficient j μ ν) b)
    (component_summable _ (summable_complementCoefficient j μ ν) b) η hη
    (summable_complement_moment j μ ν b η hηupper 0)
    (summable_complement_moment j μ ν b η hηupper 1)
    (summable_complement_moment j μ ν b η hηupper 2) o f
  have h0 := complement_coefficientMoment_le j μ ν b η hηupper 0
  have h1 := complement_coefficientMoment_le j μ ν b η hηupper 1
  have h2 := complement_coefficientMoment_le j μ ν b η hηupper 2
  norm_num only [Nat.factorial,pow_zero,pow_one,Nat.cast_one,Nat.cast_ofNat,div_one,one_mul] at h0 h1 h2
  have hn0 : 0≤coefficientMoment (component (complementCoefficient j μ ν) b) η 0 := tsum_nonneg (momentTerm_nonneg _ _ _)
  have hn1 : 0≤coefficientMoment (component (complementCoefficient j μ ν) b) η 1 := tsum_nonneg (momentTerm_nonneg _ _ _)
  have hh20 := mul_le_mul h2 h0 hn0 (by positivity [coefficientBudget_pos,factorDecayRate_pos])
  have hh11 := mul_self_le_mul_self hn1 h1
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hh20 hh11) (show 0≤2*θ by positivity))
    (weightedNorm_nonneg η o f)
  simp only [pow_two] at h
  apply h.trans (hh.trans_eq _)
  ring

lemma complement_integerFilter_energy_bound {n : ℕ} (U : Link 4 n→SU2) (θ : ℝ)
    (hθ : 0≤θ) (hreg : Regular U θ) (j : ℕ) (μ ν : Fin 4) (b : Bool)
    (f : WilsonCovariantEnergy.Field n) :
    |energy (integerFilter U (component (complementCoefficient j μ ν) b) f)-
      pairing f (integerPrincipal U (component (complementCoefficient j μ ν) b) f)|≤
      (6*θ*coefficientBudget^2/(factorDecayRate/16)^2)*energy f := by
  rw [integerFilter_energy U _ (component_summable _ (summable_complementCoefficient j μ ν) b) f,add_sub_cancel_left]
  have h := complement_integerGramError_weighted U θ hθ hreg j μ ν b 0 le_rfl
    (by positivity [factorDecayRate_pos]) 0 f
  simp only [weightedNorm_zero] at h
  calc
    _≤countingNorm f*countingNorm (integerGramError U (component (complementCoefficient j μ ν) b) f) :=
      pairing_countingNorm_le _ _
    _≤countingNorm f*((6*θ*coefficientBudget^2/(factorDecayRate/16)^2)*countingNorm f) :=
      mul_le_mul_of_nonneg_left h (countingNorm_nonneg f)
    _=_ := by rw [←countingNorm_sq];ring


/-- Complementary positive filters preserve the principal cancellation on every torus. -/
theorem filter_energy_upper {n : ℕ} (U : Link 4 n→SU2) (θ : ℝ)
    (hθ : 0≤θ) (hreg : Regular U θ) (j : ℕ) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) :
    wilsonReserve*energy f+
      energy (integerFilter U (WilsonKineticWinding.realCoefficient j μ ν false) f)+
      energy (integerFilter U (WilsonKineticWinding.realCoefficient j μ ν true) f)≤
      (1024+24*θ*coefficientBudget^2/(factorDecayRate/16)^2)*energy f := by
  have hp:=congrArg (pairing f) (complementary_principal U j μ ν f)
  simp only [pairing_add_right,pairing_smul_right,pairing_self] at hp
  have h0:=(abs_le.mp (wilson_integerFilter_energy_bound U θ hθ hreg j μ ν false f)).2
  have h1:=(abs_le.mp (wilson_integerFilter_energy_bound U θ hθ hreg j μ ν true f)).2
  have h2:=(abs_le.mp (complement_integerFilter_energy_bound U θ hθ hreg j μ ν false f)).2
  have h3:=(abs_le.mp (complement_integerFilter_energy_bound U θ hθ hreg j μ ν true f)).2
  have hn2:=energy_nonneg (integerFilter U (component (complementCoefficient j μ ν) false) f)
  have hn3:=energy_nonneg (integerFilter U (component (complementCoefficient j μ ν) true) f)
  change (pairing f (integerPrincipal U (WilsonKineticWinding.realCoefficient j μ ν false) f)+
    pairing f (integerPrincipal U (WilsonKineticWinding.realCoefficient j μ ν true) f))+
    (pairing f (integerPrincipal U (component (complementCoefficient j μ ν) false) f)+
    pairing f (integerPrincipal U (component (complementCoefficient j μ ν) true) f))=
    (1024-wilsonReserve)*energy f at hp
  ring_nf at hp h0 h1 h2 h3 ⊢
  linarith only [hp,h0,h1,h2,h3,hn2,hn3]

/-- Depth- and volume-uniform upper comparison, with no winding cutoff. -/
theorem integerQuadratic_upper {n : ℕ} (U : SU2WilsonAveragedBlock.Field n) (θ : ℝ)
    (hθ : 0≤θ) (hreg : Regular U θ) (j : ℕ) (A : WilsonKineticResponse.Tangent n) :
    integerQuadratic j U A≤(1024+24*θ*coefficientBudget^2/(factorDecayRate/16)^2)*
      fieldEnergy U (fun e=>imaginary (A e)) := by
  rw [integerQuadratic_filter_energy]
  calc
    _≤∑p : Plane 4,(1024+24*θ*coefficientBudget^2/(factorDecayRate/16)^2)*
        energy (fun x=>fieldCurl U (fun e=>imaginary (A e)) (x,p)) :=
      sum_le_sum (fun p _=>filter_energy_upper U θ hθ hreg j p.1.1 p.1.2 _)
    _=_ := by
      rw [←mul_sum]
      congr 1
      unfold fieldEnergy WilsonCovariantEnergy.energy
      rw [Fintype.sum_prod_type,Finset.sum_comm]

def curvatureWindow : ℝ := (factorDecayRate/16)^2/(24*coefficientBudget^2)

lemma curvatureWindow_pos : 0<curvatureWindow := by
  unfold curvatureWindow
  positivity [factorDecayRate_pos,coefficientBudget_pos]

theorem integerQuadratic_le_1025 {n : ℕ} (U : SU2WilsonAveragedBlock.Field n) (θ : ℝ)
    (hθ : 0≤θ) (hreg : Regular U θ) (hsmall : θ≤curvatureWindow)
    (j : ℕ) (A : WilsonKineticResponse.Tangent n) :
    integerQuadratic j U A≤1025*fieldEnergy U (fun e=>imaginary (A e)) := by
  apply (integerQuadratic_upper U θ hθ hreg j A).trans
  apply mul_le_mul_of_nonneg_right _ (fieldEnergy_nonneg _ _)
  have hb : 0<24*coefficientBudget^2 := by positivity [coefficientBudget_pos]
  have hr : 0<(factorDecayRate/16)^2 := by positivity [factorDecayRate_pos]
  have hh:=(le_div_iff₀ hb).mp hsmall
  have he : 24*θ*coefficientBudget^2/(factorDecayRate/16)^2≤1 := by
    apply (div_le_iff₀ hr).mpr
    nlinarith only [hh]
  linarith only [he]

end Mettapedia.QuantumTheory.YangMills.WilsonIntegerComplement
