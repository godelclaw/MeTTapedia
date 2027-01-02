/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingFlat
import Mettapedia.QuantumTheory.YangMills.WilsonCovariantFourierProduct

/-!
# Composition of the full integer-path Wilson kinetic filters

The actual signed integer transport is identified with the existing
`integerConnector`; no path is shortened modulo the torus side. Absolutely
summable Fourier coefficients define a filter whose counting adjoint uses
the reverse of each original ordered word. Its Gram operator splits exactly
into the integer-displacement principal operator and a curvature error.

For `M_r = sum_k |a_k| exp(eta |k|_1) |k|_1^r`, the error has weighted
counting-L2 norm at most

  2*theta*(M_2*M_0 + M_1^2)*weightedNorm(f).

For the real and imaginary coefficients of the actual Wilson factor, put
`rho = factorDecayRate/16` and `B = coefficientBudget`. At `0 <= eta <= rho`,
all finite coefficient moments satisfy `M_r <= r! B/rho^r`, and the error
bound becomes `6*theta*B^2/rho^2`. These constants precede reference depth,
volume, background, spatial center and input field. Regularity requires
plaquette chords at most theta; no global closeness to a flat field or
trivial holonomy is assumed.

The filter evaluated on covariant curls is the existing
`integerCovariantRow`. Summing both coefficient components gives

  abs(integerQuadratic - integerPrincipalQuadratic)
    <= (12*theta*B^2/rho^2)*fieldEnergy.

The Wilson reserve appears unchanged on both sides. This error is relative
to physical covariant curl energy. The principal form still retains the
full integer-displacement transports, including windings. It has not here
been identified with the curved quadratic form obtained by eliminating
fine variables. The nonlinear Hessian also has derivative contacts.
Neither a current generated-law reserve, a sourced partition estimate nor
repeated-scale control follows from this operator comparison. Coefficient
moments of every finite order do not assert higher nonlinear cumulant bounds.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
open Finset Filter Set
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingOperators
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot WilsonDyadicGeometry
open WilsonCovariantEnergy WilsonCovariantCommutator WilsonCovariantFourierProduct
open WilsonKineticWinding WilsonFlatKineticComparison WilsonKineticLocality WilsonKineticReference

lemma coordinateWord_apply {n : ℕ} (U : Link 4 n→SU2) (x : Site 4 n) (k : Fin 4→ℤ)
    (f : WilsonCovariantEnergy.Field n) :
    word U (coordinateWord k) f x=adjointAction (integerConnector U x k) (f (x+residue n k)) := by
  change word U (axisWord 0 (k 0) ++ (axisWord 1 (k 1) ++ (axisWord 2 (k 2) ++ (axisWord 3 (k 3) ++ [])))) f x=_
  simp only [List.append_nil,word_append]
  conv_lhs => rw [←integerPoint_zero x k]
  have h0 : integerPoint x k 0+k 0 • step 0=integerPoint x k 1 := integerPoint_step x k 0
  have h1 : integerPoint x k 1+k 1 • step 1=integerPoint x k 2 := integerPoint_step x k 1
  have h2 : integerPoint x k 2+k 2 • step 2=integerPoint x k 3 := integerPoint_step x k 2
  have h3 : integerPoint x k 3+k 3 • step 3=integerPoint x k 4 := integerPoint_step x k 3
  rw [axisWord_apply,h0,axisWord_apply,h1,
    axisWord_apply,h2,axisWord_apply,h3,integerPoint_four]
  simp only [integerConnector,adjointAction,quaternion_mul,star_mul]
  noncomm_ring

lemma word_norm_le_counting {n : ℕ} (U : Link 4 n→SU2) (as : List Letter)
    (f : WilsonCovariantEnergy.Field n) : ‖word U as f‖≤countingNorm f := by
  apply (pi_norm_le_iff_of_nonneg (countingNorm_nonneg f)).mpr
  intro x
  exact (norm_le_countingNorm (word U as f) x).trans_eq (countingNorm_word U as f)

lemma summable_word_series {n : ℕ} (U : Link 4 n→SU2) (a : (Fin 4→ℤ)→ℝ)
    (ha : Summable (fun k=>|a k|)) (w : (Fin 4→ℤ)→List Letter)
    (f : WilsonCovariantEnergy.Field n) : Summable (fun k=>a k • word U (w k) f) := by
  apply Summable.of_norm_bounded (ha.mul_right (countingNorm f))
  intro k
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (word_norm_le_counting U (w k) f) (abs_nonneg _)

/-- Absolutely summable coefficients act through the unreduced ordered integer paths. -/
def integerFilter {n : ℕ} (U : Link 4 n→SU2) (a : (Fin 4→ℤ)→ℝ)
    (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  ∑'k,a k • word U (coordinateWord k) f

lemma integerFilter_apply {n : ℕ} (U : Link 4 n→SU2) (a : (Fin 4→ℤ)→ℝ)
    (ha : Summable (fun k=>|a k|)) (f : WilsonCovariantEnergy.Field n) (x : Site 4 n) :
    integerFilter U a f x=∑'k,a k • adjointAction (integerConnector U x k) (f (x+residue n k)) := by
  rw [integerFilter,Pi.tsum_apply (summable_word_series U a ha coordinateWord f)]
  simp only [Pi.smul_apply,coordinateWord_apply]

lemma summable_realCoefficient_abs (j : ℕ) (μ ν : Fin 4) (b : Bool) :
    Summable (fun k=>|realCoefficient j μ ν b k|) := by
  apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (abs_realCoefficient_le j μ ν b)
    (summable_factorCoefficient_norm j μ ν)

lemma integerFilter_curvature {n : ℕ} (j : ℕ) (U : SU2WilsonAveragedBlock.Field n)
    (D : Link 4 n→ℍ) (p : Plaquette 4 n) (b : Bool) :
    integerFilter U (realCoefficient j p.2.1.1 p.2.1.2 b)
      (fun x=>fieldCurl U D (x,p.2)) p.1=integerCovariantRow j U D p b := by
  rw [integerFilter_apply U _ (summable_realCoefficient_abs j p.2.1.1 p.2.1.2 b)]
  rfl

def weightedMap {n : ℕ} (η : ℝ) (o : Site 4 n) :
    WilsonCovariantEnergy.Field n→L[ℝ] PiLp 2 (fun _ : Site 4 n=>ℍ) :=
  ({toFun := fun f=>WithLp.toLp 2 (fun x=>spatialWeight η o x • f x)
    map_add' := by
      intro f g
      ext x : 1
      change spatialWeight η o x • (f x+g x)=spatialWeight η o x • f x+spatialWeight η o x • g x
      exact smul_add _ _ _
    map_smul' := by
      intro r f
      ext x : 1
      change spatialWeight η o x • (r • f x)=r • (spatialWeight η o x • f x)
      simp only [smul_smul,mul_comm]} :
      WilsonCovariantEnergy.Field n→ₗ[ℝ] PiLp 2 (fun _ : Site 4 n=>ℍ)).toContinuousLinearMap

lemma weightedMap_norm {n : ℕ} (η : ℝ) (o : Site 4 n) (f : WilsonCovariantEnergy.Field n) :
    ‖weightedMap η o f‖=weightedNorm η o f := rfl

lemma weightedNorm_tsum_le {n : ℕ} {ι : Type*} (η : ℝ) (o : Site 4 n)
    (f : ι→WilsonCovariantEnergy.Field n) (hf : Summable f) :
    weightedNorm η o (∑'i,f i)≤∑'i,weightedNorm η o (f i) := by
  rw [←weightedMap_norm,ContinuousLinearMap.map_tsum _ hf]
  exact norm_tsum_le_tsum_norm ((weightedMap η o).summable hf).norm

def wordMap {n : ℕ} (U : Link 4 n→SU2) (as : List Letter) :
    WilsonCovariantEnergy.Field n→L[ℝ] WilsonCovariantEnergy.Field n :=
  ({toFun := word U as
    map_add' := word_add U as
    map_smul' := fun r f=>by simpa only [RingHom.id_apply] using word_smul U as r f} :
      WilsonCovariantEnergy.Field n→ₗ[ℝ] WilsonCovariantEnergy.Field n).toContinuousLinearMap

lemma word_tsum {n : ℕ} {ι : Type*} (U : Link 4 n→SU2) (as : List Letter)
    (f : ι→WilsonCovariantEnergy.Field n) (hf : Summable f) :
    word U as (∑'i,f i)=∑'i,word U as (f i) := (wordMap U as).map_tsum hf

lemma summable_word_pairs {n : ℕ} (U : Link 4 n→SU2) (a : (Fin 4→ℤ)→ℝ)
    (ha : Summable (fun k=>|a k|)) (w : ((Fin 4→ℤ)×(Fin 4→ℤ))→List Letter)
    (f : WilsonCovariantEnergy.Field n) :
    Summable (fun k : (Fin 4→ℤ)×(Fin 4→ℤ)=>(a k.1*a k.2) • word U (w k) f) := by
  apply Summable.of_norm_bounded
    ((ha.mul_of_nonneg ha (fun _=>abs_nonneg _) (fun _=>abs_nonneg _)).mul_right (countingNorm f))
  intro k
  rw [norm_smul,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (word_norm_le_counting U (w k) f)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- The counting adjoint reverses the original words and their orientations. -/
def integerAdjointFilter {n : ℕ} (U : Link 4 n→SU2) (a : (Fin 4→ℤ)→ℝ)
    (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  ∑'k,a k • word U (reverseWord (coordinateWord k)) f

/-- The displacement principal operator retains all integer winding transports. -/
def integerPrincipal {n : ℕ} (U : Link 4 n→SU2) (a : (Fin 4→ℤ)→ℝ)
    (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  ∑'k : (Fin 4→ℤ)×(Fin 4→ℤ),(a k.1*a k.2) • word U (coordinateWord (k.2-k.1)) f

/-- Exact difference between composed words and their ordered integer displacement. -/
def integerGramError {n : ℕ} (U : Link 4 n→SU2) (a : (Fin 4→ℤ)→ℝ)
    (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  ∑'k : (Fin 4→ℤ)×(Fin 4→ℤ),(a k.1*a k.2) •
    (word U (reverseWord (coordinateWord k.1)++coordinateWord k.2) f-
      word U (coordinateWord (k.2-k.1)) f)

lemma integerGram_pairs {n : ℕ} (U : Link 4 n→SU2) (a : (Fin 4→ℤ)→ℝ)
    (ha : Summable (fun k=>|a k|)) (f : WilsonCovariantEnergy.Field n) :
    integerAdjointFilter U a (integerFilter U a f)=
      ∑'k : (Fin 4→ℤ)×(Fin 4→ℤ),(a k.1*a k.2) •
        word U (reverseWord (coordinateWord k.1)++coordinateWord k.2) f := by
  rw [(summable_word_pairs U a ha _ f).tsum_prod]
  unfold integerAdjointFilter integerFilter
  apply tsum_congr
  intro k
  rw [word_tsum U _ _ (summable_word_series U a ha coordinateWord f)]
  rw [←tsum_const_smul'']
  apply tsum_congr
  intro h
  simp only [word_smul,smul_smul,word_append]

/-- Exact Gram decomposition; absolute summability justifies the double series. -/
lemma integerGram_decomposition {n : ℕ} (U : Link 4 n→SU2) (a : (Fin 4→ℤ)→ℝ)
    (ha : Summable (fun k=>|a k|)) (f : WilsonCovariantEnergy.Field n) :
    integerAdjointFilter U a (integerFilter U a f)=integerPrincipal U a f+integerGramError U a f := by
  have hg := summable_word_pairs U a ha (fun k=>reverseWord (coordinateWord k.1)++coordinateWord k.2) f
  have hp := summable_word_pairs U a ha (fun k=>coordinateWord (k.2-k.1)) f
  rw [integerGram_pairs U a ha f,integerGramError]
  simp only [smul_sub]
  rw [hg.tsum_sub hp]
  unfold integerPrincipal
  abel

def momentTerm (a : (Fin 4→ℤ)→ℝ) (η : ℝ) (r : ℕ) (k : Fin 4→ℤ) : ℝ :=
  |a k| * Real.exp (η*(integerLength k:ℝ))*(integerLength k:ℝ)^r

def coefficientMoment (a : (Fin 4→ℤ)→ℝ) (η : ℝ) (r : ℕ) : ℝ :=
  ∑'k,momentTerm a η r k

lemma momentTerm_nonneg (a : (Fin 4→ℤ)→ℝ) (η : ℝ) (r : ℕ) (k : Fin 4→ℤ) :
    0≤momentTerm a η r k := by unfold momentTerm;positivity

lemma summable_gram_error {n : ℕ} (U : Link 4 n→SU2) (a : (Fin 4→ℤ)→ℝ)
    (ha : Summable (fun k=>|a k|)) (f : WilsonCovariantEnergy.Field n) :
    Summable (fun k : (Fin 4→ℤ)×(Fin 4→ℤ)=>(a k.1*a k.2) •
      (word U (reverseWord (coordinateWord k.1)++coordinateWord k.2) f-
        word U (coordinateWord (k.2-k.1)) f)) := by
  simp only [smul_sub]
  exact (summable_word_pairs U a ha _ f).sub (summable_word_pairs U a ha _ f)

/-- A curvature-sized composition error in an exponential spatial norm. -/
theorem integerGramError_weighted {n : ℕ} (U : Link 4 n→SU2) (θ : ℝ)
    (hθ : 0≤θ) (hreg : Regular U θ) (a : (Fin 4→ℤ)→ℝ)
    (ha : Summable (fun k=>|a k|)) (η : ℝ) (hη : 0≤η)
    (h0 : Summable (momentTerm a η 0)) (h1 : Summable (momentTerm a η 1))
    (h2 : Summable (momentTerm a η 2)) (o : Site 4 n) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (integerGramError U a f)≤
      2*θ*(coefficientMoment a η 2*coefficientMoment a η 0+(coefficientMoment a η 1)^2)*
        weightedNorm η o f := by
  let T (k : (Fin 4→ℤ)×(Fin 4→ℤ)) : ℝ :=
    momentTerm a η 2 k.1*momentTerm a η 0 k.2+
      momentTerm a η 1 k.1*momentTerm a η 1 k.2
  have h20 := h2.mul_of_nonneg h0 (momentTerm_nonneg a η 2) (momentTerm_nonneg a η 0)
  have h11 := h1.mul_of_nonneg h1 (momentTerm_nonneg a η 1) (momentTerm_nonneg a η 1)
  have hT : Summable T := h20.add h11
  have hsum : ∑'k,T k=coefficientMoment a η 2*coefficientMoment a η 0+(coefficientMoment a η 1)^2 := by
    dsimp only [T]
    rw [h20.tsum_add h11]
    rw [←h2.tsum_mul_tsum h0 h20,←h1.tsum_mul_tsum h1 h11]
    simp only [coefficientMoment,pow_two]
  let E (k : (Fin 4→ℤ)×(Fin 4→ℤ)) : WilsonCovariantEnergy.Field n :=
    (a k.1*a k.2) • (word U (reverseWord (coordinateWord k.1)++coordinateWord k.2) f-
      word U (coordinateWord (k.2-k.1)) f)
  have hE : Summable E := summable_gram_error U a ha f
  have hb (k : (Fin 4→ℤ)×(Fin 4→ℤ)) :
      weightedNorm η o (E k)≤2*θ*T k*weightedNorm η o f := by
    dsimp only [E]
    rw [weightedNorm_smul,abs_mul,word_append]
    have h := mul_le_mul_of_nonneg_left
      (coordinateWord_gram_weighted U θ hθ hreg k.1 k.2 η hη o f)
      (mul_nonneg (abs_nonneg (a k.1)) (abs_nonneg (a k.2)))
    apply h.trans_eq
    dsimp only [T,momentTerm]
    simp only [mul_add,Real.exp_add]
    ring
  calc
    _≤∑'k,weightedNorm η o (E k) := weightedNorm_tsum_le η o E hE
    _≤∑'k,2*θ*T k*weightedNorm η o f :=
      Summable.tsum_le_tsum hb ((weightedMap η o).summable hE).norm
        ((hT.mul_left (2*θ)).mul_right (weightedNorm η o f))
    _=_ := by rw [tsum_mul_right,tsum_mul_left,hsum]

lemma length_pow_le_exp {ρ : ℝ} (hρ : 0<ρ) (r : ℕ) (k : Fin 4→ℤ) :
    (integerLength k:ℝ)^r≤(r.factorial:ℝ)/ρ^r*Real.exp (ρ*(integerLength k:ℝ)) := by
  have hf : (0:ℝ)<(r.factorial:ℝ) := by positivity
  have he := (div_le_iff₀ hf).mp
    (Real.pow_div_factorial_le_exp _ (mul_nonneg hρ.le (Nat.cast_nonneg (integerLength k))) r)
  rw [mul_pow] at he
  calc
    _=(ρ^r*(integerLength k:ℝ)^r)/ρ^r := by field_simp
    _≤(Real.exp (ρ*(integerLength k:ℝ))*(r.factorial:ℝ))/ρ^r :=
      div_le_div_of_nonneg_right he (pow_nonneg hρ.le _)
    _=_ := by ring

lemma wilson_momentTerm_bound (j : ℕ) (μ ν : Fin 4) (b : Bool)
    (η : ℝ) (hη : η≤factorDecayRate/16) (r : ℕ) (k : Fin 4→ℤ) :
    momentTerm (realCoefficient j μ ν b) η r k≤
      ((r.factorial:ℝ)/(factorDecayRate/16)^r)*
        (Real.exp ((factorDecayRate/8)*(Mettapedia.Analysis.ExponentialLattice.length k:ℝ))*
          ‖factorCoefficient j μ ν k‖) := by
  have hρ : 0<factorDecayRate/16 := div_pos factorDecayRate_pos (by norm_num)
  have he : Real.exp ((η+factorDecayRate/16)*(integerLength k:ℝ))≤
      Real.exp ((factorDecayRate/8)*(integerLength k:ℝ)) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith
  have hc : 0≤(r.factorial:ℝ)/(factorDecayRate/16)^r := by positivity
  calc
    _≤‖factorCoefficient j μ ν k‖*Real.exp (η*(integerLength k:ℝ))*
        ((r.factorial:ℝ)/(factorDecayRate/16)^r*Real.exp ((factorDecayRate/16)*(integerLength k:ℝ))) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (abs_realCoefficient_le j μ ν b k) (Real.exp_pos _).le)
        (length_pow_le_exp hρ r k) (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    _=((r.factorial:ℝ)/(factorDecayRate/16)^r)*
        (Real.exp ((η+factorDecayRate/16)*(integerLength k:ℝ))*‖factorCoefficient j μ ν k‖) := by
      rw [add_mul,Real.exp_add];ring
    _≤_ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right he (norm_nonneg _)) hc

lemma summable_wilson_moment (j : ℕ) (μ ν : Fin 4) (b : Bool)
    (η : ℝ) (hη : η≤factorDecayRate/16) (r : ℕ) :
    Summable (momentTerm (realCoefficient j μ ν b) η r) := by
  exact Summable.of_nonneg_of_le (momentTerm_nonneg _ _ _) (wilson_momentTerm_bound j μ ν b η hη r)
    ((summable_factorCoefficient_weighted j μ ν).mul_left ((r.factorial:ℝ)/(factorDecayRate/16)^r))

/-- Explicit factorial moments for the actual Wilson Fourier coefficients. -/
lemma wilson_coefficientMoment_le (j : ℕ) (μ ν : Fin 4) (b : Bool)
    (η : ℝ) (hη : η≤factorDecayRate/16) (r : ℕ) :
    coefficientMoment (realCoefficient j μ ν b) η r≤
      ((r.factorial:ℝ)/(factorDecayRate/16)^r)*coefficientBudget := by
  calc
    _≤∑'k,((r.factorial:ℝ)/(factorDecayRate/16)^r)*
        (Real.exp ((factorDecayRate/8)*(Mettapedia.Analysis.ExponentialLattice.length k:ℝ))*
          ‖factorCoefficient j μ ν k‖) :=
      Summable.tsum_le_tsum (wilson_momentTerm_bound j μ ν b η hη r)
        (summable_wilson_moment j μ ν b η hη r)
        ((summable_factorCoefficient_weighted j μ ν).mul_left _)
    _≤_ := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (tsum_factorCoefficient_weighted_le j μ ν) (by positivity [factorDecayRate_pos])

/-- Uniform weighted composition bound for the actual Wilson coefficient families. -/
theorem wilson_integerGramError_weighted {n : ℕ} (U : Link 4 n→SU2) (θ : ℝ)
    (hθ : 0≤θ) (hreg : Regular U θ) (j : ℕ) (μ ν : Fin 4) (b : Bool)
    (η : ℝ) (hη : 0≤η) (hηupper : η≤factorDecayRate/16)
    (o : Site 4 n) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (integerGramError U (realCoefficient j μ ν b) f)≤
      (6*θ*coefficientBudget^2/(factorDecayRate/16)^2)*weightedNorm η o f := by
  have h := integerGramError_weighted U θ hθ hreg (realCoefficient j μ ν b)
    (summable_realCoefficient_abs j μ ν b) η hη
    (summable_wilson_moment j μ ν b η hηupper 0)
    (summable_wilson_moment j μ ν b η hηupper 1)
    (summable_wilson_moment j μ ν b η hηupper 2) o f
  have h0 := wilson_coefficientMoment_le j μ ν b η hηupper 0
  have h1 := wilson_coefficientMoment_le j μ ν b η hηupper 1
  have h2 := wilson_coefficientMoment_le j μ ν b η hηupper 2
  norm_num only [Nat.factorial,pow_zero,pow_one,Nat.cast_one,Nat.cast_ofNat,div_one,one_mul] at h0 h1 h2
  have hn0 : 0≤coefficientMoment (realCoefficient j μ ν b) η 0 := tsum_nonneg (momentTerm_nonneg _ _ _)
  have hn1 : 0≤coefficientMoment (realCoefficient j μ ν b) η 1 := tsum_nonneg (momentTerm_nonneg _ _ _)
  have hh20 := mul_le_mul h2 h0 hn0 (by positivity [coefficientBudget_pos,factorDecayRate_pos])
  have hh11 := mul_self_le_mul_self hn1 h1
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hh20 hh11) (show 0≤2*θ by positivity))
    (weightedNorm_nonneg η o f)
  simp only [pow_two] at h
  apply h.trans (hh.trans_eq _)
  ring

def pairingMap {n : ℕ} (g : WilsonCovariantEnergy.Field n) :
    WilsonCovariantEnergy.Field n→L[ℝ] ℝ :=
  ({toFun := fun f=>pairing f g
    map_add' := fun f h=>pairing_add_left f h g
    map_smul' := fun r f=>by simpa only [RingHom.id_apply,smul_eq_mul] using pairing_smul_left r f g} :
      WilsonCovariantEnergy.Field n→ₗ[ℝ] ℝ).toContinuousLinearMap

lemma pairing_tsum_left {n : ℕ} {ι : Type*} (f : ι→WilsonCovariantEnergy.Field n)
    (hf : Summable f) (g : WilsonCovariantEnergy.Field n) :
    pairing (∑'i,f i) g=∑'i,pairing (f i) g := (pairingMap g).map_tsum hf

lemma pairing_tsum_right {n : ℕ} {ι : Type*} (f : WilsonCovariantEnergy.Field n)
    (g : ι→WilsonCovariantEnergy.Field n) (hg : Summable g) :
    pairing f (∑'i,g i)=∑'i,pairing f (g i) := by
  rw [pairing_comm,pairing_tsum_left g hg]
  exact tsum_congr (fun i=>pairing_comm _ _)

/-- The reverse-word filter is the exact counting adjoint. -/
theorem integerFilter_adjoint {n : ℕ} (U : Link 4 n→SU2) (a : (Fin 4→ℤ)→ℝ)
    (ha : Summable (fun k=>|a k|)) (f g : WilsonCovariantEnergy.Field n) :
    pairing (integerFilter U a f) g=pairing f (integerAdjointFilter U a g) := by
  rw [integerFilter,integerAdjointFilter,
    pairing_tsum_left _ (summable_word_series U a ha _ f),
    pairing_tsum_right _ _ (summable_word_series U a ha _ g)]
  simp only [pairing_smul_left,pairing_smul_right,pairing_word]

lemma integerFilter_energy {n : ℕ} (U : Link 4 n→SU2) (a : (Fin 4→ℤ)→ℝ)
    (ha : Summable (fun k=>|a k|)) (f : WilsonCovariantEnergy.Field n) :
    energy (integerFilter U a f)=pairing f (integerPrincipal U a f)+
      pairing f (integerGramError U a f) := by
  rw [←pairing_self,integerFilter_adjoint U a ha,integerGram_decomposition U a ha f,pairing_add_right]

lemma wilson_integerFilter_energy_bound {n : ℕ} (U : Link 4 n→SU2) (θ : ℝ)
    (hθ : 0≤θ) (hreg : Regular U θ) (j : ℕ) (μ ν : Fin 4) (b : Bool)
    (f : WilsonCovariantEnergy.Field n) :
    |energy (integerFilter U (realCoefficient j μ ν b) f)-
      pairing f (integerPrincipal U (realCoefficient j μ ν b) f)|≤
      (6*θ*coefficientBudget^2/(factorDecayRate/16)^2)*energy f := by
  rw [integerFilter_energy U _ (summable_realCoefficient_abs j μ ν b) f,add_sub_cancel_left]
  have h := wilson_integerGramError_weighted U θ hθ hreg j μ ν b 0 le_rfl
    (by positivity [factorDecayRate_pos]) 0 f
  simp only [weightedNorm_zero] at h
  calc
    _≤countingNorm f*countingNorm (integerGramError U (realCoefficient j μ ν b) f) :=
      pairing_countingNorm_le _ _
    _≤countingNorm f*((6*θ*coefficientBudget^2/(factorDecayRate/16)^2)*countingNorm f) :=
      mul_le_mul_of_nonneg_left h (countingNorm_nonneg f)
    _=_ := by rw [←countingNorm_sq];ring

/-- The Wilson reserve plus the two full integer principal filter forms. -/
def integerPrincipalQuadratic {n : ℕ} (j : ℕ) (U : SU2WilsonAveragedBlock.Field n)
    (A : WilsonKineticResponse.Tangent n) : ℝ :=
  ∑p : Plane 4,
    let f : WilsonCovariantEnergy.Field n := fun x=>fieldCurl U (fun e=>imaginary (A e)) (x,p)
    wilsonReserve*energy f+
      pairing f (integerPrincipal U (realCoefficient j p.1.1 p.1.2 false) f)+
      pairing f (integerPrincipal U (realCoefficient j p.1.1 p.1.2 true) f)

lemma integerQuadratic_filter_energy {n : ℕ} (j : ℕ) (U : SU2WilsonAveragedBlock.Field n)
    (A : WilsonKineticResponse.Tangent n) :
    integerQuadratic j U A=
      ∑p : Plane 4,
        let f : WilsonCovariantEnergy.Field n := fun x=>fieldCurl U (fun e=>imaginary (A e)) (x,p)
        wilsonReserve*energy f+
          energy (integerFilter U (realCoefficient j p.1.1 p.1.2 false) f)+
          energy (integerFilter U (realCoefficient j p.1.1 p.1.2 true) f) := by
  unfold integerQuadratic
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply sum_congr rfl
  intro p _
  simp_rw [←integerFilter_curvature j U (fun e=>imaginary (A e))]
  simp only [sum_add_distrib,←mul_sum,WilsonCovariantEnergy.energy]

/-- The complete integer quadratic reference has a curl-energy-relative principal error. -/
theorem integerQuadratic_principal_bound {n : ℕ} (U : SU2WilsonAveragedBlock.Field n)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (j : ℕ)
    (A : WilsonKineticResponse.Tangent n) :
    |integerQuadratic j U A-integerPrincipalQuadratic j U A|≤
      (12*θ*coefficientBudget^2/(factorDecayRate/16)^2)*
        fieldEnergy U (fun e=>imaginary (A e)) := by
  rw [integerQuadratic_filter_energy,integerPrincipalQuadratic,←sum_sub_distrib]
  have hp (p : Plane 4) :
      |(let f : WilsonCovariantEnergy.Field n := fun x=>fieldCurl U (fun e=>imaginary (A e)) (x,p)
        wilsonReserve*energy f+
          energy (integerFilter U (realCoefficient j p.1.1 p.1.2 false) f)+
          energy (integerFilter U (realCoefficient j p.1.1 p.1.2 true) f))-
       (let f : WilsonCovariantEnergy.Field n := fun x=>fieldCurl U (fun e=>imaginary (A e)) (x,p)
        wilsonReserve*energy f+
          pairing f (integerPrincipal U (realCoefficient j p.1.1 p.1.2 false) f)+
          pairing f (integerPrincipal U (realCoefficient j p.1.1 p.1.2 true) f))|≤
        (12*θ*coefficientBudget^2/(factorDecayRate/16)^2)*
          energy (fun x=>fieldCurl U (fun e=>imaginary (A e)) (x,p)) := by
    dsimp only
    have h0 := wilson_integerFilter_energy_bound U θ hθ hreg j p.1.1 p.1.2 false
      (fun x=>fieldCurl U (fun e=>imaginary (A e)) (x,p))
    have h1 := wilson_integerFilter_energy_bound U θ hθ hreg j p.1.1 p.1.2 true
      (fun x=>fieldCurl U (fun e=>imaginary (A e)) (x,p))
    rw [show ∀a b c d e : ℝ,(a+b+c)-(a+d+e)=(b-d)+(c-e) by intros;ring]
    exact (abs_add_le _ _).trans ((add_le_add h0 h1).trans_eq (by ring))
  calc
    _≤∑p : Plane 4,|_| := abs_sum_le_sum_abs _ _
    _≤∑p : Plane 4,(12*θ*coefficientBudget^2/(factorDecayRate/16)^2)*
        energy (fun x=>fieldCurl U (fun e=>imaginary (A e)) (x,p)) := sum_le_sum (fun p _=>hp p)
    _=_ := by
      rw [←mul_sum]
      congr 1
      unfold fieldEnergy WilsonCovariantEnergy.energy
      rw [Fintype.sum_prod_type,Finset.sum_comm]

end Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingOperators
