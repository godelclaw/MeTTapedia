/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCovariantTransport
import Mettapedia.QuantumTheory.YangMills.WilsonKineticLocality
import Mettapedia.QuantumTheory.YangMills.WilsonGaussianSourceLocality
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferenceCoercivity
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Polynomial commutators for the actual covariant Wilson reference

Forward and backward link transports are counting-L² isometries. Their
commutator is an actual transported plaquette adjoint action. On a field
whose plaquette chords are bounded by theta, two ordered signed words
have commutator norm at most `2 theta length(a) length(b)` times the input
norm. Negative steps are retained directly, without a long path around
the torus or a reduction of winding transporters to the identity.

This bound extends to exponential spatial weights. For every rate between
zero and `responseRate/4`, the real and imaginary Fourier filters defining
`WilsonKineticReference.row` have commutator bound
`theta (responseBudget 1)^2 / 2`. The existing fixed source rate lies in
this interval. The same bound holds for the filter and its exact counting
adjoint, which reverses both link orientations and their order. The actual
rooted chart has fine curvature bounded by the retained curvature plus
12 times its radius. Constants precede volume, reference indices,
backgrounds, spatial centers and input fields.

At theta = p / sqrt(beta), the explicit threshold
`beta >= (commutatorBudget * p / epsilon)^2`, together with beta >= 1,
makes this operator error at most epsilon. This is a regular-field
commutator estimate. It does not identify the full generated Hessian,
remove its leading winding interaction, or estimate unrestricted
bad-region corrections or the current inverse.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
open scoped Classical Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCovariantCommutator
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates
open SU2WilsonBlockPilot SU2WilsonAveragedPaths SU2WilsonAveragedDissipation
open SU2WilsonBlockIntegration WilsonCovariantEnergy

/-- Counting L² norm, without a volume normalization. -/
def countingNorm {n : ℕ} (f : WilsonCovariantEnergy.Field n) : ℝ :=
  ‖(WithLp.toLp 2 f : PiLp 2 (fun _ : Site 4 n => ℍ))‖

lemma countingNorm_nonneg {n : ℕ} (f : WilsonCovariantEnergy.Field n) : 0 ≤ countingNorm f := norm_nonneg _

lemma countingNorm_sq {n : ℕ} (f : WilsonCovariantEnergy.Field n) :
    countingNorm f ^ 2 = energy f := by
  exact PiLp.norm_sq_eq_of_L2 _ _

lemma countingNorm_add_le {n : ℕ} (f g : WilsonCovariantEnergy.Field n) :
    countingNorm (f+g) ≤ countingNorm f + countingNorm g := by
  exact norm_add_le (WithLp.toLp 2 f : PiLp 2 (fun _ : Site 4 n => ℍ)) (WithLp.toLp 2 g)

lemma countingNorm_neg {n : ℕ} (f : WilsonCovariantEnergy.Field n) :
    countingNorm (-f) = countingNorm f := norm_neg _

lemma countingNorm_forward {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4)
    (f : WilsonCovariantEnergy.Field n) : countingNorm (forward U μ f) = countingNorm f := by
  have h := energy_forward U μ f
  rw [←countingNorm_sq,←countingNorm_sq] at h
  nlinarith only [h,countingNorm_nonneg f,countingNorm_nonneg (forward U μ f)]

lemma countingNorm_backward {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4)
    (f : WilsonCovariantEnergy.Field n) : countingNorm (backward U μ f) = countingNorm f := by
  have h := energy_backward U μ f
  rw [←countingNorm_sq,←countingNorm_sq] at h
  nlinarith only [h,countingNorm_nonneg f,countingNorm_nonneg (backward U μ f)]

/-- A positive direction uses the forward link, a negative direction its inverse. -/
abbrev Letter := Fin 4 × Bool

def shift {n : ℕ} (U : Link 4 n → SU2) (a : Letter)
    (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  if a.2 then forward U a.1 f else backward U a.1 f

lemma shift_sub {n : ℕ} (U : Link 4 n → SU2) (a : Letter)
    (f g : WilsonCovariantEnergy.Field n) : shift U a (f-g)=shift U a f-shift U a g := by
  unfold shift
  split_ifs
  · exact forward_sub U _ f g
  · exact backward_sub U _ f g

lemma countingNorm_shift {n : ℕ} (U : Link 4 n → SU2) (a : Letter)
    (f : WilsonCovariantEnergy.Field n) : countingNorm (shift U a f)=countingNorm f := by
  unfold shift
  split_ifs
  · exact countingNorm_forward U _ f
  · exact countingNorm_backward U _ f

lemma fourthEnergy_shift {n : ℕ} (U : Link 4 n → SU2) (a : Letter)
    (f : WilsonCovariantEnergy.Field n) : fourthEnergy (shift U a f)=fourthEnergy f := by
  unfold shift
  split_ifs
  · exact fourthEnergy_forward U _ f
  · exact fourthEnergy_backward U _ f

/-- Ordered signed transport; it is not reduced modulo the side length. -/
def word {n : ℕ} (U : Link 4 n → SU2) : List Letter → WilsonCovariantEnergy.Field n → WilsonCovariantEnergy.Field n
  | [],f => f
  | a::as,f => shift U a (word U as f)

lemma word_sub {n : ℕ} (U : Link 4 n → SU2) (as : List Letter)
    (f g : WilsonCovariantEnergy.Field n) : word U as (f-g)=word U as f-word U as g := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [word,ih,shift_sub];rfl

lemma countingNorm_word {n : ℕ} (U : Link 4 n → SU2) (as : List Letter)
    (f : WilsonCovariantEnergy.Field n) : countingNorm (word U as f)=countingNorm f := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [word,countingNorm_shift,ih]

lemma fourthEnergy_word {n : ℕ} (U : Link 4 n → SU2) (as : List Letter)
    (f : WilsonCovariantEnergy.Field n) : fourthEnergy (word U as f)=fourthEnergy f := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [word,fourthEnergy_shift,ih]

lemma word_append {n : ℕ} (U : Link 4 n → SU2) (as bs : List Letter)
    (f : WilsonCovariantEnergy.Field n) : word U (as++bs) f=word U as (word U bs f) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append,word,ih]


/-- Every oriented plaquette chord is bounded in its own frame. -/
def Regular {n : ℕ} (U : Link 4 n → SU2) (θ : ℝ) : Prop :=
  ∀ (x : Site 4 n) (μ ν : Fin 4), ‖quaternion (faceAlong U x μ ν)-1‖ ≤ θ

lemma norm_backwardFace_chord {n : ℕ} (U : Link 4 n → SU2)
    (x : Site 4 n) (μ ν : Fin 4) :
    ‖quaternion (backwardFace U x μ ν)-1‖ =
      ‖quaternion (faceAlong U (x-step ν) μ ν)-1‖ := by
  have h : ‖quaternion (backwardFace U x μ ν)-1‖^2 =
      ‖quaternion (faceAlong U (x-step ν) μ ν)-1‖^2 := by
    rw [norm_quaternion_sub_one_sq,norm_quaternion_sub_one_sq,potential_backwardFace]
  nlinarith only [h,norm_nonneg (quaternion (backwardFace U x μ ν)-1),
    norm_nonneg (quaternion (faceAlong U (x-step ν) μ ν)-1)]

lemma backward_commutator_regular {n : ℕ} (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0 ≤ θ) (hreg : Regular U θ) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) :
    countingNorm (forward U μ (backward U ν f)-backward U ν (forward U μ f)) ≤
      2*θ*countingNorm f := by
  have hx (x : Site 4 n) :
      ‖forward U μ (backward U ν f) x-backward U ν (forward U μ f) x‖ ≤
        2*θ*‖backward U ν (forward U μ f) x‖ := by
    rw [transport_commutator]
    apply (norm_adjoint_error_le _ _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left
      (by rw [norm_backwardFace_chord];exact hreg _ _ _) (by norm_num)
  have hs := sum_le_sum (s := (univ : Finset (Site 4 n))) (fun x _ =>
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hx x))
  simp only [mul_pow,←mul_sum] at hs
  change energy (forward U μ (backward U ν f)-backward U ν (forward U μ f)) ≤
    2^2*θ^2*energy (backward U ν (forward U μ f)) at hs
  rw [energy_backward,energy_forward,←countingNorm_sq,←countingNorm_sq] at hs
  have hr : 0 ≤ 2*θ*countingNorm f := mul_nonneg (mul_nonneg (by norm_num) hθ) (countingNorm_nonneg f)
  exact (sq_le_sq₀ (countingNorm_nonneg _) hr).mp (by nlinarith only [hs])

lemma forward_commutator_regular {n : ℕ} (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0 ≤ θ) (hreg : Regular U θ) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) :
    countingNorm (forward U μ (forward U ν f)-forward U ν (forward U μ f)) ≤
      2*θ*countingNorm f := by
  have he : forward U μ (forward U ν f)-forward U ν (forward U μ f)=
      -forward U ν (forward U μ (backward U ν (forward U ν f))-
        backward U ν (forward U μ (forward U ν f))) := by
    rw [backward_forward,forward_sub,forward_backward]
    abel
  rw [he,countingNorm_neg,countingNorm_forward]
  simpa only [countingNorm_forward] using backward_commutator_regular U θ hθ hreg μ ν (forward U ν f)

lemma backward_backward_commutator {n : ℕ} (U : Link 4 n → SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) :
    backward U μ (backward U ν f)-backward U ν (backward U μ f)=
      backward U μ (backward U ν
        (forward U μ (forward U ν (backward U ν (backward U μ f)))-
         forward U ν (forward U μ (backward U ν (backward U μ f))))) := by
  rw [backward_sub,backward_sub,forward_backward,forward_backward,
    backward_forward,backward_forward]

/-- All four orientation choices have the same local curvature bound. -/
theorem shift_commutator_regular {n : ℕ} (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0 ≤ θ) (hreg : Regular U θ) (a b : Letter)
    (f : WilsonCovariantEnergy.Field n) :
    countingNorm (shift U a (shift U b f)-shift U b (shift U a f)) ≤
      2*θ*countingNorm f := by
  rcases a with ⟨μ,a⟩
  rcases b with ⟨ν,b⟩
  cases a <;> cases b <;> simp only [shift,Bool.false_eq_true,ite_false,ite_true]
  · rw [backward_backward_commutator,countingNorm_backward,countingNorm_backward]
    simpa only [countingNorm_backward] using
      forward_commutator_regular U θ hθ hreg μ ν (backward U ν (backward U μ f))
  · have he : backward U μ (forward U ν f)-forward U ν (backward U μ f)=
        -(forward U ν (backward U μ f)-backward U μ (forward U ν f)) := by abel
    rw [he,countingNorm_neg]
    exact backward_commutator_regular U θ hθ hreg ν μ f
  · exact backward_commutator_regular U θ hθ hreg μ ν f
  · exact forward_commutator_regular U θ hθ hreg μ ν f


/-- A derivative crosses an ordered word at linear cost in its length. -/
theorem shift_word_regular {n : ℕ} (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0 ≤ θ) (hreg : Regular U θ) (a : Letter) (bs : List Letter)
    (f : WilsonCovariantEnergy.Field n) :
    countingNorm (shift U a (word U bs f)-word U bs (shift U a f)) ≤
      2*θ*(bs.length:ℝ)*countingNorm f := by
  induction bs with
  | nil => simp [word,countingNorm]
  | cons b bs ih =>
    have he : shift U a (word U (b::bs) f)-word U (b::bs) (shift U a f)=
        (shift U a (shift U b (word U bs f))-shift U b (shift U a (word U bs f)))+
        shift U b (shift U a (word U bs f)-word U bs (shift U a f)) := by
      rw [shift_sub]
      simp only [word]
      abel
    rw [he]
    calc
      _ ≤ countingNorm (shift U a (shift U b (word U bs f))-shift U b (shift U a (word U bs f)))+
          countingNorm (shift U b (shift U a (word U bs f)-word U bs (shift U a f))) := countingNorm_add_le _ _
      _ ≤ 2*θ*countingNorm (word U bs f)+2*θ*(bs.length:ℝ)*countingNorm f :=
        add_le_add (shift_commutator_regular U θ hθ hreg a b _) (by rwa [countingNorm_shift])
      _ = _ := by rw [countingNorm_word];simp only [List.length_cons,Nat.cast_add,Nat.cast_one];ring

/-- Two ordered covariant words commute up to a curvature error proportional
 to the product of their lengths, for arbitrary volumes and backgrounds. -/
theorem word_word_regular {n : ℕ} (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0 ≤ θ) (hreg : Regular U θ) (as bs : List Letter)
    (f : WilsonCovariantEnergy.Field n) :
    countingNorm (word U as (word U bs f)-word U bs (word U as f)) ≤
      2*θ*(as.length:ℝ)*(bs.length:ℝ)*countingNorm f := by
  induction as with
  | nil => simp [word,countingNorm]
  | cons a as ih =>
    have he : word U (a::as) (word U bs f)-word U bs (word U (a::as) f)=
        shift U a (word U as (word U bs f)-word U bs (word U as f))+
        (shift U a (word U bs (word U as f))-word U bs (shift U a (word U as f))) := by
      rw [shift_sub]
      simp only [word]
      abel
    rw [he]
    calc
      _ ≤ countingNorm (shift U a (word U as (word U bs f)-word U bs (word U as f)))+
          countingNorm (shift U a (word U bs (word U as f))-word U bs (shift U a (word U as f))) := countingNorm_add_le _ _
      _ ≤ 2*θ*(as.length:ℝ)*(bs.length:ℝ)*countingNorm f+
          2*θ*(bs.length:ℝ)*countingNorm (word U as f) :=
        add_le_add (by rwa [countingNorm_shift]) (shift_word_regular U θ hθ hreg a bs _)
      _ = _ := by rw [countingNorm_word];simp only [List.length_cons,Nat.cast_add,Nat.cast_one];ring


lemma countingNorm_smul {n : ℕ} (r : ℝ) (f : WilsonCovariantEnergy.Field n) :
    countingNorm (r • f)=|r| *countingNorm f := by
  exact norm_smul r (WithLp.toLp 2 f : PiLp 2 (fun _ : Site 4 n => ℍ))

lemma countingNorm_sum_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → WilsonCovariantEnergy.Field n) :
    countingNorm (∑ i∈s,f i) ≤ ∑ i∈s,countingNorm (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [countingNorm]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (countingNorm_add_le _ _).trans (add_le_add le_rfl ih)

lemma shift_add {n : ℕ} (U : Link 4 n → SU2) (a : Letter)
    (f g : WilsonCovariantEnergy.Field n) : shift U a (f+g)=shift U a f+shift U a g := by
  unfold shift
  split_ifs
  · exact forward_add U _ f g
  · funext x;simp only [backward,Pi.add_apply,mul_add,add_mul]

lemma shift_smul {n : ℕ} (U : Link 4 n → SU2) (a : Letter)
    (r : ℝ) (f : WilsonCovariantEnergy.Field n) : shift U a (r • f)=r • shift U a f := by
  unfold shift
  split_ifs <;> funext x <;>
    simp only [forward,backward,Pi.smul_apply,mul_smul_comm,smul_mul_assoc]

lemma word_add {n : ℕ} (U : Link 4 n → SU2) (as : List Letter)
    (f g : WilsonCovariantEnergy.Field n) : word U as (f+g)=word U as f+word U as g := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [word,ih,shift_add];rfl

lemma word_smul {n : ℕ} (U : Link 4 n → SU2) (as : List Letter)
    (r : ℝ) (f : WilsonCovariantEnergy.Field n) : word U as (r • f)=r • word U as f := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [word,ih,shift_smul];rfl

lemma word_sum {n : ℕ} {ι : Type*} (U : Link 4 n → SU2) (as : List Letter)
    (s : Finset ι) (f : ι → WilsonCovariantEnergy.Field n) :
    word U as (∑ i∈s,f i)=∑ i∈s,word U as (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    have hz := word_sub U as (0 : WilsonCovariantEnergy.Field n) 0
    simpa only [sub_self] using hz
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,word_add,ih]

/-- First absolute word-length moment of a finite covariant filter. -/
def firstMoment {ι : Type*} (s : Finset ι) (a : ι → ℝ) (w : ι → List Letter) : ℝ :=
  ∑ i∈s,|a i| *(w i).length

/-- A finite filter of actual ordered covariant transports. -/
def filter {n : ℕ} {ι : Type*} (U : Link 4 n → SU2) (s : Finset ι)
    (a : ι → ℝ) (w : ι → List Letter) (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  ∑ i∈s,a i • word U (w i) f

lemma filter_smul {n : ℕ} {ι : Type*} (U : Link 4 n → SU2) (s : Finset ι)
    (a : ι → ℝ) (w : ι → List Letter) (r : ℝ) (f : WilsonCovariantEnergy.Field n) :
    filter U s a w (r • f)=r • filter U s a w f := by
  simp only [filter,word_smul,smul_sum,smul_smul]
  apply sum_congr rfl
  intro i _
  rw [mul_comm]

lemma filter_sum {n : ℕ} {ι κ : Type*} (U : Link 4 n → SU2) (s : Finset ι)
    (a : ι → ℝ) (w : ι → List Letter) (t : Finset κ)
    (f : κ → WilsonCovariantEnergy.Field n) :
    filter U s a w (∑ k∈t,f k)=∑ k∈t,filter U s a w (f k) := by
  simp only [filter,word_sum,smul_sum]
  exact sum_comm

/-- Signed displacement uses its actual number of steps, including negative
 steps, with no replacement by a long positive path around the torus. -/
def axisWord (μ : Fin 4) (z : ℤ) : List Letter :=
  List.replicate z.natAbs (μ,decide (0 ≤ z))

lemma length_axisWord (μ : Fin 4) (z : ℤ) : (axisWord μ z).length=z.natAbs := by
  simp [axisWord]

lemma word_positive {n : ℕ} (U : Link 4 n → SU2) (ds : List (Fin 4))
    (f : WilsonCovariantEnergy.Field n) :
    word U (ds.map (fun μ => (μ,true))) f=transport U ds f := by
  induction ds with
  | nil => rfl
  | cons μ ds ih => simpa only [List.map_cons,word,shift,ite_true,transport] using congrArg (forward U μ) ih

lemma word_forward_replicate {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (k : ℕ)
    (f : WilsonCovariantEnergy.Field n) :
    word U (List.replicate k (μ,true)) f=transport U (List.replicate k μ) f := by
  simpa only [List.map_replicate] using word_positive U (List.replicate k μ) f

lemma word_inverse_axis {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (k : ℕ)
    (f : WilsonCovariantEnergy.Field n) :
    word U (List.replicate k (μ,true)) (word U (List.replicate k (μ,false)) f)=f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ',word_append]
    change word U (List.replicate k (μ,true))
      (forward U μ (backward U μ (word U (List.replicate k (μ,false)) f)))=f
    rw [forward_backward,ih]

lemma axisWord_apply {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (z : ℤ)
    (f : WilsonCovariantEnergy.Field n) (x : Site 4 n) :
    word U (axisWord μ z) f x=
      quaternion (WilsonKineticReference.axisTransport U x μ z)*f (x+z • step μ)*
        star (quaternion (WilsonKineticReference.axisTransport U x μ z)) := by
  cases z with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast]
    have he : axisWord μ (k:ℤ)=List.replicate k (μ,true) := by simp [axisWord]
    rw [he,word_forward_replicate,transport_apply,WilsonKineticReference.endpoint_replicate,
      WilsonKineticReference.axisTransport,ite_eq_right (by omega)]
    simp only [Int.natAbs_natCast,Nat.cast_smul_eq_nsmul]
  | negSucc k =>
    have hz : Int.negSucc k<0 := by omega
    have hs : Int.negSucc k • (step μ : Site 4 n) = -((k+1) • step μ) := by
      simp [Int.negSucc_eq,neg_smul,add_smul,Nat.cast_smul_eq_nsmul]
    have h := congrFun (word_inverse_axis U μ (k+1) f) (x+Int.negSucc k • step μ)
    rw [word_forward_replicate,transport_apply,WilsonKineticReference.endpoint_replicate,hs] at h
    rw [show x + -((k+1) • step μ)+(k+1) • step μ=x by abel] at h
    let q : ℍ := quaternion (walk U (x + -((k+1) • step μ)) (List.replicate (k+1) μ))
    have hq : star q*q=1 := by
      simpa only [q,normSq_quaternion,Quaternion.coe_one] using
        Quaternion.star_mul_self (quaternion (walk U (x + -((k+1) • step μ)) (List.replicate (k+1) μ)))
    have hv : word U (List.replicate (k+1) (μ,false)) f x=
        star q*f (x + -((k+1) • step μ))*q := by
      calc
        _=(star q*q)*word U (List.replicate (k+1) (μ,false)) f x*(star q*q) := by rw [hq];simp
        _=star q*(q*word U (List.replicate (k+1) (μ,false)) f x*star q)*q := by noncomm_ring
        _=_ := by rw [h]
    simpa only [axisWord,Int.natAbs_negSucc,show ¬0≤Int.negSucc k by omega,decide_false,
      WilsonKineticReference.axisTransport,hz,ite_true,hs,
      SU2WilsonAveragedLinearization.quaternion_inv_star,star_star,q] using hv



/-- The signed word used by the reference's existing ordered connector. -/
def connectorWord {n : ℕ} (x y : Site 4 n) : List Letter :=
  axisWord 0 (y 0-x 0).valMinAbs ++ axisWord 1 (y 1-x 1).valMinAbs ++
  axisWord 2 (y 2-x 2).valMinAbs ++ axisWord 3 (y 3-x 3).valMinAbs

lemma length_connectorWord {n : ℕ} (x y : Site 4 n) :
    (connectorWord x y).length=WilsonKineticReference.connectorLength x y := by
  simp only [connectorWord,List.length_append,length_axisWord,
    WilsonKineticReference.connectorLength,Fin.sum_univ_four]

lemma connectorWord_translate {n : ℕ} (a x y : Site 4 n) :
    connectorWord (a+x) (a+y)=connectorWord x y := by
  simp only [connectorWord,Pi.add_apply,add_sub_add_left_eq_sub]

/-- Identification with the actual connector, not a commuting-coordinate
 surrogate. Periodic seam and nontrivial holonomy factors remain present. -/
theorem connectorWord_apply {n : ℕ} (U : Link 4 n → SU2) (x y : Site 4 n)
    (f : WilsonCovariantEnergy.Field n) :
    word U (connectorWord x y) f x=
      quaternion (WilsonKineticReference.connector U x y)*f y*
        star (quaternion (WilsonKineticReference.connector U x y)) := by
  unfold connectorWord
  rw [word_append,word_append,word_append]
  change word U (axisWord 0 (y 0-x 0).valMinAbs)
    (word U (axisWord 1 (y 1-x 1).valMinAbs)
      (word U (axisWord 2 (y 2-x 2).valMinAbs)
        (word U (axisWord 3 (y 3-x 3).valMinAbs) f)))
    (WilsonKineticReference.coordinatePoint x y 0)=_
  have h0 : WilsonKineticReference.coordinatePoint x y 0+(y 0-x 0).valMinAbs • step 0=WilsonKineticReference.coordinatePoint x y 1 := WilsonKineticReference.coordinatePoint_step x y 0
  have h1 : WilsonKineticReference.coordinatePoint x y 1+(y 1-x 1).valMinAbs • step 1=WilsonKineticReference.coordinatePoint x y 2 := WilsonKineticReference.coordinatePoint_step x y 1
  have h2 : WilsonKineticReference.coordinatePoint x y 2+(y 2-x 2).valMinAbs • step 2=WilsonKineticReference.coordinatePoint x y 3 := WilsonKineticReference.coordinatePoint_step x y 2
  have h3 : WilsonKineticReference.coordinatePoint x y 3+(y 3-x 3).valMinAbs • step 3=WilsonKineticReference.coordinatePoint x y 4 := WilsonKineticReference.coordinatePoint_step x y 3
  rw [axisWord_apply,h0,axisWord_apply,h1,axisWord_apply,h2,axisWord_apply,h3,WilsonKineticReference.coordinatePoint_four]
  simp only [WilsonKineticReference.connector,quaternion_mul,star_mul]
  noncomm_ring

open WilsonKineticReference WilsonKineticResponse WilsonKineticLocality

/-- Real or imaginary Fourier coefficient of the existing positive factor. -/
def referenceCoefficient (n j : ℕ) (μ ν : Fin 4) (b : Bool) (z : Site 4 n) : ℝ :=
  if b then (factorKernel n j μ ν 0 z).im else (factorKernel n j μ ν 0 z).re

def referenceFilter {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (b : Bool) (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  filter U univ (referenceCoefficient n j μ ν b) (connectorWord 0) f

/-- Applying the covariant filter to actual plaquette chords gives exactly
 the two quaternion rows of the existing kinetic reference. -/
theorem referenceFilter_chord {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (p : Plaquette 4 n) (b : Bool) :
    referenceFilter j U p.2.1.1 p.2.1.2 b
      (fun y => WilsonKineticCompletion.chord (holonomy (fun i => U (linkAt (y,p.2) i)))) p.1 =
      WilsonKineticReference.row j U p b := by
  have hp (z : Site 4 n) :
      referenceCoefficient n j p.2.1.1 p.2.1.2 b z •
        word U (connectorWord 0 z)
          (fun y => WilsonKineticCompletion.chord (holonomy (fun i => U (linkAt (y,p.2) i)))) p.1 =
      (if b then (factorKernel n j p.2.1.1 p.2.1.2 p.1 (p.1+z)).im
        else (factorKernel n j p.2.1.1 p.2.1.2 p.1 (p.1+z)).re) •
          WilsonKineticCompletion.chord (basedPlaquette U p.1 (p.1+z,p.2)) := by
    have hw : connectorWord (p.1) (p.1+z)=connectorWord 0 z := by
      simpa only [add_zero] using connectorWord_translate p.1 0 z
    have hk : factorKernel n j p.2.1.1 p.2.1.2 p.1 (p.1+z)=factorKernel n j p.2.1.1 p.2.1.2 0 z := by
      simpa only [add_zero] using factorKernel_translate n j p.2.1.1 p.2.1.2 p.1 0 z
    rw [←hw,connectorWord_apply]
    simp only [referenceCoefficient,hk,basedPlaquette,WilsonKineticCompletion.conjugate_chord,
      SU2WilsonAveragedKernel.frame_apply,SU2WilsonAveragedLinearization.quaternion_inv_star]
  simp only [referenceFilter,filter,Finset.sum_apply,Pi.smul_apply]
  simp_rw [hp]
  exact Equiv.sum_comp (Equiv.addLeft p.1) (fun y : Site 4 n =>
    (if b then (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).im else (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).re) •
      WilsonKineticCompletion.chord (basedPlaquette U p.1 (y,p.2)))


lemma reference_responseBudget_pos : 0 < responseBudget 1 := by
  unfold responseBudget
  exact mul_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (responseOrder_pos _))
    (by
      have he : Real.exp (-(factorDecayRate/2/4))<1 :=
        Real.exp_lt_one_iff.mpr (by have h:=factorDecayRate_pos;linarith)
      have hd : 0<1-Real.exp (-(factorDecayRate/2/4)) := sub_pos.mpr he
      unfold StrongCouplingCrossing.exponentialVolumeBound
      norm_num only [Nat.cast_ofNat]
      positivity)

/-- The regularity premise only asks for the ordinary increasing-direction
 Wilson plaquettes; inverse orientations and diagonal contacts add no premise. -/
theorem regular_of_plaquettes {n : ℕ} (U : Link 4 n → SU2) (θ : ℝ) (hθ : 0 ≤ θ)
    (hreg : ∀ p : Plaquette 4 n,‖WilsonKineticCompletion.chord
      (holonomy (fun i => U (linkAt p i)))‖ ≤ θ) : Regular U θ := by
  have hp (x : Site 4 n) (μ ν : Fin 4) (h : μ<ν) :
      ‖quaternion (faceAlong U x μ ν)-1‖ ≤ θ := by
    have hh := hreg (x,⟨(μ,ν),h⟩)
    rw [WilsonKineticCompletion.chord,←faceAlong_eq_holonomy] at hh
    exact hh
  intro x μ ν
  rcases lt_trichotomy μ ν with h|h|h
  · exact hp x μ ν h
  · subst ν;simp only [faceAlong_self,quaternion_one,sub_self,norm_zero];exact hθ
  · have he : ‖quaternion (faceAlong U x μ ν)-1‖ = ‖quaternion (faceAlong U x ν μ)-1‖ := by
      have hh : ‖quaternion (faceAlong U x μ ν)-1‖^2=‖quaternion (faceAlong U x ν μ)-1‖^2 := by
        rw [norm_quaternion_sub_one_sq,norm_quaternion_sub_one_sq,faceAlong_swap U x μ ν,
          WilsonBianchi.potential_inverse]
      nlinarith only [hh,norm_nonneg (quaternion (faceAlong U x μ ν)-1),norm_nonneg (quaternion (faceAlong U x ν μ)-1)]
    rw [he];exact hp x ν μ h


/-- Signed translations record the endpoint only. The transporter is still
 the original noncommutative ordered word. -/
def offset {n : ℕ} (a : Letter) : Site 4 n := if a.2 then step a.1 else -step a.1

def displacement {n : ℕ} (as : List Letter) : Site 4 n := (as.map offset).sum

lemma shift_congr_at {n : ℕ} (U : Link 4 n → SU2) (a : Letter)
    (f g : WilsonCovariantEnergy.Field n) (x : Site 4 n)
    (h : f (x+offset a)=g (x+offset a)) : shift U a f x=shift U a g x := by
  rcases a with ⟨μ,a⟩
  cases a <;> simp only [offset,Bool.false_eq_true,ite_false,ite_true] at h
  · simp only [shift,Bool.false_eq_true,ite_false,backward,sub_eq_add_neg,h]
  · simp only [shift,ite_true,forward,h]

lemma word_congr_at {n : ℕ} (U : Link 4 n → SU2) (as : List Letter)
    (f g : WilsonCovariantEnergy.Field n) (x : Site 4 n)
    (h : f (x+displacement as)=g (x+displacement as)) : word U as f x=word U as g x := by
  induction as generalizing x with
  | nil => simpa only [word,displacement,List.map_nil,List.sum_nil,add_zero] using h
  | cons a as ih =>
    apply shift_congr_at
    apply ih
    simpa only [displacement,List.map_cons,List.sum_cons,add_assoc] using h

lemma countingNorm_single {n : ℕ} (x : Site 4 n) (v : ℍ) :
    countingNorm (Pi.single x v)=‖v‖ := by
  have h : energy (Pi.single x v)=‖v‖^2 := by
    calc
      _ = ∑ y : Site 4 n,if y=x then ‖v‖^2 else 0 := by
        apply sum_congr rfl
        intro y _
        by_cases hy : y=x <;> simp [hy]
      _ = _ := by simp
  rw [←countingNorm_sq] at h
  nlinarith only [h,countingNorm_nonneg (Pi.single x v),norm_nonneg v]

lemma norm_le_countingNorm {n : ℕ} (f : WilsonCovariantEnergy.Field n) (x : Site 4 n) :
    ‖f x‖ ≤ countingNorm f := by
  have h := single_le_sum (s := (univ : Finset (Site 4 n)))
    (f := fun y => ‖f y‖^2) (fun _ _ => sq_nonneg _) (mem_univ x)
  change ‖f x‖^2 ≤ energy f at h
  rw [←countingNorm_sq] at h
  exact (sq_le_sq₀ (norm_nonneg _) (countingNorm_nonneg _)).mp h

/-- The pointwise word commutator only sees the shared endpoint. This also
 gives weighted estimates without repeatedly charging an L² triangle loss. -/
theorem word_word_pointwise {n : ℕ} (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0 ≤ θ) (hreg : Regular U θ) (as bs : List Letter)
    (f : WilsonCovariantEnergy.Field n) (x : Site 4 n) :
    ‖word U as (word U bs f) x-word U bs (word U as f) x‖ ≤
      2*θ*(as.length:ℝ)*(bs.length:ℝ)*‖f (x+displacement as+displacement bs)‖ := by
  let y := x+displacement as+displacement bs
  let g : WilsonCovariantEnergy.Field n := Pi.single y (f y)
  have hf : f y=g y := by simp [g]
  have hab : word U as (word U bs f) x=word U as (word U bs g) x := by
    apply word_congr_at
    apply word_congr_at
    exact hf
  have hba : word U bs (word U as f) x=word U bs (word U as g) x := by
    apply word_congr_at
    apply word_congr_at
    convert hf using 2 <;> dsimp [y] <;> abel
  rw [hab,hba]
  have h := (norm_le_countingNorm (word U as (word U bs g)-word U bs (word U as g)) x).trans
    (word_word_regular U θ hθ hreg as bs g)
  simp only [g,countingNorm_single] at h
  exact h

lemma countingNorm_pointwise_le {n : ℕ} (f g : WilsonCovariantEnergy.Field n)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ x,‖f x‖ ≤ C*‖g x‖) :
    countingNorm f ≤ C*countingNorm g := by
  have hs := sum_le_sum (s := (univ : Finset (Site 4 n))) (fun x _ =>
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr (h x))
  simp only [mul_pow,←mul_sum] at hs
  change energy f ≤ C^2*energy g at hs
  rw [←countingNorm_sq,←countingNorm_sq] at hs
  exact (sq_le_sq₀ (countingNorm_nonneg _) (mul_nonneg hC (countingNorm_nonneg _))).mp (by nlinarith only [hs])

lemma countingNorm_translate {n : ℕ} (f : WilsonCovariantEnergy.Field n) (z : Site 4 n) :
    countingNorm (fun x => f (x+z))=countingNorm f := by
  have he : energy (fun x => f (x+z))=energy f :=
    Equiv.sum_comp (Equiv.addRight z) (fun x => ‖f x‖^2)
  rw [←countingNorm_sq,←countingNorm_sq] at he
  nlinarith only [he,countingNorm_nonneg f,countingNorm_nonneg (fun x => f (x+z))]

lemma offset_distance_le {n : ℕ} (a : Letter) (x : Site 4 n) :
    dist (x+offset a,(0:Fin 4)) (x,(0:Fin 4)) ≤ 1 := by
  rcases a with ⟨μ,a⟩
  cases a
  · simpa only [offset,Bool.false_eq_true,ite_false,neg_one_smul,Int.natAbs_neg,Int.natAbs_one,Nat.cast_one] using
      dist_zstep_le x μ (-1)
  · simpa only [offset,ite_true,one_smul,Int.natAbs_one,Nat.cast_one] using dist_zstep_le x μ 1

lemma displacement_distance_le {n : ℕ} (as : List Letter) (x : Site 4 n) :
    dist (x+displacement as,(0:Fin 4)) (x,(0:Fin 4)) ≤ as.length := by
  induction as generalizing x with
  | nil => simp [displacement]
  | cons a as ih =>
    simp only [displacement,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,←add_assoc]
    exact (dist_triangle _ (x+offset a,(0:Fin 4)) _).trans
      ((add_le_add (ih (x+offset a)) (offset_distance_le a x)).trans_eq (by ring))

/-- Spatial weights refer to the same torus metric as the fixed spatial
 source rate, and are centered at an arbitrary site. -/
def spatialWeight {n : ℕ} (η : ℝ) (o x : Site 4 n) : ℝ :=
  Real.exp (η*dist (x,(0:Fin 4)) (o,(0:Fin 4)))

def weightedNorm {n : ℕ} (η : ℝ) (o : Site 4 n) (f : WilsonCovariantEnergy.Field n) : ℝ :=
  countingNorm (fun x => spatialWeight η o x • f x)

lemma weightedNorm_nonneg {n : ℕ} (η : ℝ) (o : Site 4 n) (f : WilsonCovariantEnergy.Field n) :
    0 ≤ weightedNorm η o f := countingNorm_nonneg _

lemma spatialWeight_ratio {n : ℕ} (η : ℝ) (hη : 0 ≤ η) (o x y : Site 4 n)
    (L : ℝ) (hL : dist (x,(0:Fin 4)) (y,(0:Fin 4)) ≤ L) :
    spatialWeight η o x ≤ Real.exp (η*L)*spatialWeight η o y := by
  rw [spatialWeight,spatialWeight,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := (dist_triangle (x,(0:Fin 4)) (y,(0:Fin 4)) (o,(0:Fin 4))).trans (add_le_add hL le_rfl)
  nlinarith only [mul_le_mul_of_nonneg_left h hη]

/-- Polynomial commutator control survives an exponential spatial weight.
 The extra factor is exactly the length travelled by the two words. -/
theorem word_word_weighted {n : ℕ} (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0 ≤ θ) (hreg : Regular U θ) (η : ℝ) (hη : 0 ≤ η)
    (o : Site 4 n) (as bs : List Letter) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (word U as (word U bs f)-word U bs (word U as f)) ≤
      2*θ*(as.length:ℝ)*(bs.length:ℝ)*Real.exp (η*((as.length:ℝ)+(bs.length:ℝ)))*weightedNorm η o f := by
  let z : Site 4 n := displacement as+displacement bs
  have hd (x : Site 4 n) : dist (x,(0:Fin 4)) (x+z,(0:Fin 4)) ≤ (as.length:ℝ)+(bs.length:ℝ) := by
    rw [dist_comm]
    have h := (dist_triangle (x+displacement as+displacement bs,(0:Fin 4)) (x+displacement as,(0:Fin 4))
      (x,(0:Fin 4))).trans (add_le_add (displacement_distance_le bs (x+displacement as)) (displacement_distance_le as x))
    dsimp only [z]
    rw [←add_assoc]
    exact h.trans_eq (by ring)
  have hp (x : Site 4 n) :
      ‖spatialWeight η o x • (word U as (word U bs f)-word U bs (word U as f)) x‖ ≤
        (2*θ*(as.length:ℝ)*(bs.length:ℝ)*Real.exp (η*((as.length:ℝ)+(bs.length:ℝ))))*
          ‖spatialWeight η o (x+z) • f (x+z)‖ := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (show 0<spatialWeight η o x from Real.exp_pos _),
      abs_of_pos (show 0<spatialWeight η o (x+z) from Real.exp_pos _)]
    change spatialWeight η o x*‖word U as (word U bs f) x-word U bs (word U as f) x‖ ≤ _
    have hc := word_word_pointwise U θ hθ hreg as bs f x
    have hw := spatialWeight_ratio η hη o x (x+z) _ (hd x)
    calc
      _ ≤ spatialWeight η o x*(2*θ*(as.length:ℝ)*(bs.length:ℝ)*‖f (x+z)‖) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        simpa only [z,add_assoc] using hc
      _ ≤ (Real.exp (η*((as.length:ℝ)+(bs.length:ℝ)))*spatialWeight η o (x+z))*
          (2*θ*(as.length:ℝ)*(bs.length:ℝ)*‖f (x+z)‖) :=
        mul_le_mul_of_nonneg_right hw (by positivity)
      _ = _ := by ring
  have h := countingNorm_pointwise_le
    (fun x => spatialWeight η o x • (word U as (word U bs f)-word U bs (word U as f)) x)
    (fun x => spatialWeight η o (x+z) • f (x+z))
    (2*θ*(as.length:ℝ)*(bs.length:ℝ)*Real.exp (η*((as.length:ℝ)+(bs.length:ℝ)))) (by positivity) hp
  rw [countingNorm_translate (fun x => spatialWeight η o x • f x) z] at h
  exact h


lemma weightedNorm_add_le {n : ℕ} (η : ℝ) (o : Site 4 n) (f g : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (f+g) ≤ weightedNorm η o f+weightedNorm η o g := by
  have he : (fun x => spatialWeight η o x • (f+g) x)=
      (fun x => spatialWeight η o x • f x)+(fun x => spatialWeight η o x • g x) := by
    funext x;exact smul_add _ _ _
  exact (congrArg countingNorm he).trans_le (countingNorm_add_le _ _)

lemma weightedNorm_smul {n : ℕ} (η : ℝ) (o : Site 4 n) (r : ℝ) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (r • f)=|r| *weightedNorm η o f := by
  have he : (fun x => spatialWeight η o x • (r • f) x)=r • (fun x => spatialWeight η o x • f x) := by
    funext x;exact smul_comm (spatialWeight η o x) r (f x)
  exact (congrArg countingNorm he).trans (countingNorm_smul _ _)

lemma weightedNorm_sum_le {n : ℕ} {ι : Type*} (η : ℝ) (o : Site 4 n)
    (s : Finset ι) (f : ι → WilsonCovariantEnergy.Field n) :
    weightedNorm η o (∑ i∈s,f i) ≤ ∑ i∈s,weightedNorm η o (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [weightedNorm,countingNorm];rfl
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (weightedNorm_add_le η o _ _).trans (add_le_add le_rfl ih)

def weightedFirstMoment {ι : Type*} (η : ℝ) (s : Finset ι) (a : ι → ℝ) (w : ι → List Letter) : ℝ :=
  ∑ i∈s,|a i| *((w i).length:ℝ)*Real.exp (η*(w i).length)

lemma weightedFirstMoment_nonneg {ι : Type*} (η : ℝ) (s : Finset ι) (a : ι → ℝ) (w : ι → List Letter) :
    0 ≤ weightedFirstMoment η s a w := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (Real.exp_nonneg _)

/-- Spatially weighted word/filter commutation with polynomial length cost. -/
theorem word_filter_weighted {n : ℕ} {ι : Type*} (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0 ≤ θ) (hreg : Regular U θ) (η : ℝ) (hη : 0 ≤ η) (o : Site 4 n)
    (as : List Letter) (s : Finset ι) (a : ι → ℝ) (w : ι → List Letter)
    (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (word U as (filter U s a w f)-filter U s a w (word U as f)) ≤
      2*θ*(as.length:ℝ)*Real.exp (η*as.length)*weightedFirstMoment η s a w*weightedNorm η o f := by
  have he : word U as (filter U s a w f)-filter U s a w (word U as f)=
      ∑ i∈s,a i • (word U as (word U (w i) f)-word U (w i) (word U as f)) := by
    simp only [filter,word_sum,word_smul,smul_sub,sum_sub_distrib]
  rw [he]
  apply (weightedNorm_sum_le η o s _).trans
  calc
    _ = ∑ i∈s, |a i| *weightedNorm η o
        (word U as (word U (w i) f)-word U (w i) (word U as f)) := by simp only [weightedNorm_smul]
    _ ≤ ∑ i∈s, |a i| *(2*θ*(as.length:ℝ)*((w i).length:ℝ)*
        Real.exp (η*((as.length:ℝ)+((w i).length:ℝ)))*weightedNorm η o f) :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (word_word_weighted U θ hθ hreg η hη o as (w i) f) (abs_nonneg _))
    _ = _ := by
      calc
        _ = ∑ i∈s, (|a i| *((w i).length:ℝ)*Real.exp (η*(w i).length))*
            (2*θ*(as.length:ℝ)*Real.exp (η*as.length)*weightedNorm η o f) := by
          apply sum_congr rfl;intro i _;rw [mul_add,Real.exp_add];ring
        _ = weightedFirstMoment η s a w*(2*θ*(as.length:ℝ)*Real.exp (η*as.length)*weightedNorm η o f) := by
          rw [←sum_mul];rfl
        _ = _ := by ring

/-- Curvature controls products of the actual ordered filters in the same
 spatially weighted L² space used for inverse comparison. -/
theorem filter_filter_weighted {n : ℕ} {ι κ : Type*} (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0 ≤ θ) (hreg : Regular U θ) (η : ℝ) (hη : 0 ≤ η) (o : Site 4 n)
    (s : Finset ι) (a : ι → ℝ) (w : ι → List Letter)
    (t : Finset κ) (b : κ → ℝ) (v : κ → List Letter) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (filter U s a w (filter U t b v f)-filter U t b v (filter U s a w f)) ≤
      2*θ*weightedFirstMoment η s a w*weightedFirstMoment η t b v*weightedNorm η o f := by
  have he : filter U s a w (filter U t b v f)-filter U t b v (filter U s a w f)=
      ∑ i∈s,a i • (word U (w i) (filter U t b v f)-filter U t b v (word U (w i) f)) := by
    change (∑ i∈s,a i • word U (w i) (filter U t b v f))-
      filter U t b v (∑ i∈s,a i • word U (w i) f)=_
    rw [filter_sum]
    simp only [filter_smul,smul_sub,sum_sub_distrib]
  rw [he]
  apply (weightedNorm_sum_le η o s _).trans
  calc
    _ = ∑ i∈s, |a i| *weightedNorm η o
        (word U (w i) (filter U t b v f)-filter U t b v (word U (w i) f)) := by simp only [weightedNorm_smul]
    _ ≤ ∑ i∈s, |a i| *(2*θ*((w i).length:ℝ)*Real.exp (η*(w i).length)*
        weightedFirstMoment η t b v*weightedNorm η o f) :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (word_filter_weighted U θ hθ hreg η hη o (w i) t b v f) (abs_nonneg _))
    _ = _ := by
      calc
        _ = ∑ i∈s, (|a i| *((w i).length:ℝ)*Real.exp (η*(w i).length))*
            (2*θ*weightedFirstMoment η t b v*weightedNorm η o f) := sum_congr rfl (fun i _ => by ring)
        _ = weightedFirstMoment η s a w*(2*θ*weightedFirstMoment η t b v*weightedNorm η o f) := by
          rw [←sum_mul];rfl
        _ = _ := by ring

/-- The same previously proved coefficient budget pays the spatial weight:
 its rate is fixed before reference depth and lattice volume. -/
theorem reference_weightedFirstMoment_le (η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ responseRate/4)
    (n j : ℕ) (μ ν : Fin 4) (b : Bool) :
    weightedFirstMoment η univ (referenceCoefficient n j μ ν b) (connectorWord 0) ≤ responseBudget 1/2 := by
  have hp (z : Site 4 n) :
      |referenceCoefficient n j μ ν b z| *((connectorWord 0 z).length:ℝ)*Real.exp (η*(connectorWord 0 z).length) ≤
        Real.exp (responseRate*dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4)))*
          ‖factorKernel n j μ ν 0 z‖*(2*(connectorLength 0 z:ℝ)+4)^1 := by
    have hc : |referenceCoefficient n j μ ν b z| ≤ ‖factorKernel n j μ ν 0 z‖ := by
      unfold referenceCoefficient
      split_ifs
      · exact Complex.abs_im_le_norm _
      · exact Complex.abs_re_le_norm _
    have he : η*(connectorLength 0 z:ℝ) ≤ responseRate*dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4)) := by
      have hl := mul_le_mul_of_nonneg_left (connectorLength_le (0:Site 4 n) z) hη
      have hr := mul_le_mul_of_nonneg_right hη' (dist_nonneg : 0≤dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4)))
      nlinarith only [hl,hr]
    rw [length_connectorWord,pow_one]
    calc
      _ ≤ (‖factorKernel n j μ ν 0 z‖*(2*(connectorLength 0 z:ℝ)+4))*
          Real.exp (responseRate*dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4))) := by
        apply mul_le_mul
        · apply mul_le_mul hc
          · have h := Nat.cast_nonneg (α:=ℝ) (connectorLength (0:Site 4 n) z);linarith only [h]
          · exact Nat.cast_nonneg _
          · exact norm_nonneg _
        · exact Real.exp_le_exp.mpr he
        · exact Real.exp_nonneg _
        · positivity
      _ = _ := by ring
  exact (sum_le_sum (fun z _ => hp z)).trans (factorKernel_connector_budget n j μ ν 0 1)

/-- The curvature commutator of both actual Fourier rows preserves a
 fixed exponential spatial rate, uniformly in both reference indices. -/
theorem referenceFilters_weighted {n : ℕ} (η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ responseRate/4)
    (o : Site 4 n) (j k : ℕ) (U : Link 4 n → SU2) (θ : ℝ) (hθ : 0 ≤ θ) (hreg : Regular U θ)
    (μ ν δ ε : Fin 4) (b c : Bool) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (referenceFilter j U μ ν b (referenceFilter k U δ ε c f)-
      referenceFilter k U δ ε c (referenceFilter j U μ ν b f)) ≤
      (θ/2)*(responseBudget 1)^2*weightedNorm η o f := by
  apply (filter_filter_weighted U θ hθ hreg η hη o univ (referenceCoefficient n j μ ν b) (connectorWord 0)
    univ (referenceCoefficient n k δ ε c) (connectorWord 0) f).trans
  calc
    _ ≤ 2*θ*(responseBudget 1/2)*(responseBudget 1/2)*weightedNorm η o f := by
      apply mul_le_mul_of_nonneg_right _ (weightedNorm_nonneg η o f)
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (reference_weightedFirstMoment_le η hη hη' n j μ ν b) (by positivity)
      · exact reference_weightedFirstMoment_le η hη hη' n k δ ε c
      · exact weightedFirstMoment_nonneg _ _ _ _
      · positivity [reference_responseBudget_pos]
    _ = _ := by ring

/-- The literal frozen rate lies inside the proved interval; no new rate
 is chosen after volume, background or scale. -/
lemma frozen_rate_le : WilsonGaussianSourceLocality.frozenSpatialRate ≤ responseRate/4 := by
  unfold WilsonGaussianSourceLocality.frozenSpatialRate responseRate
  have h := min_le_left factorDecayRate SU2WilsonAveragedConditionalLocality.conditionalInverseRate
  have hp := factorDecayRate_pos
  linarith

/-- The fixed-rate instantiation required for the current-law operator
 comparison. This bounds the actual covariant commutator, not the remaining
 generated-Hessian or winding comparison. -/
theorem referenceFilters_frozen {n : ℕ} (o : Site 4 n) (j k : ℕ) (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0 ≤ θ) (hreg : Regular U θ) (μ ν δ ε : Fin 4) (b c : Bool)
    (f : WilsonCovariantEnergy.Field n) :
    weightedNorm WilsonGaussianSourceLocality.frozenSpatialRate o
      (referenceFilter j U μ ν b (referenceFilter k U δ ε c f)-
        referenceFilter k U δ ε c (referenceFilter j U μ ν b f)) ≤
      (θ/2)*(responseBudget 1)^2*weightedNorm WilsonGaussianSourceLocality.frozenSpatialRate o f :=
  referenceFilters_weighted _ WilsonGaussianSourceLocality.frozenSpatialRate_pos.le frozen_rate_le o j k U θ hθ hreg μ ν δ ε b c f


/-- One constant for the actual frozen-rate commutator, fixed before volume
 and both reference indices. -/
def commutatorBudget : ℝ := (responseBudget 1)^2/2

lemma commutatorBudget_pos : 0<commutatorBudget := by
  unfold commutatorBudget
  positivity [reference_responseBudget_pos]

/-- The thermal threshold only depends on the chosen chart numerator and
 error tolerance. It has no factor compounded through the scale index. -/
def commutatorBetaFloor (p ε : ℝ) : ℝ := (commutatorBudget*p/ε)^2

/-- At the frozen rate the actual reference filters have arbitrarily small
 commutator on a thermal chart once this explicit beta threshold is met. -/
theorem referenceFilters_thermal {n : ℕ} (p ε β : ℝ) (hp : 0≤p) (hε : 0<ε)
    (hβ : 1≤β) (hfloor : commutatorBetaFloor p ε≤β) (o : Site 4 n)
    (j k : ℕ) (U : Link 4 n → SU2) (hreg : Regular U (p/Real.sqrt β))
    (μ ν δ ζ : Fin 4) (b c : Bool) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm WilsonGaussianSourceLocality.frozenSpatialRate o
      (referenceFilter j U μ ν b (referenceFilter k U δ ζ c f)-
        referenceFilter k U δ ζ c (referenceFilter j U μ ν b f)) ≤
      ε*weightedNorm WilsonGaussianSourceLocality.frozenSpatialRate o f := by
  have hβp : 0<β := by linarith
  have hs : 0<Real.sqrt β := Real.sqrt_pos.mpr hβp
  have hsq : commutatorBudget*p/ε≤Real.sqrt β := by
    apply (sq_le_sq₀ (div_nonneg (mul_nonneg commutatorBudget_pos.le hp) hε.le) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hβp.le]
    exact hfloor
  have hc : (p/Real.sqrt β/2)*(responseBudget 1)^2≤ε := by
    calc
      _ = (commutatorBudget*p)/Real.sqrt β := by unfold commutatorBudget;ring
      _ ≤ ε := (div_le_iff₀ hs).mpr (by simpa only [mul_comm] using (div_le_iff₀ hε).mp hsq)
  exact (referenceFilters_frozen o j k U (p/Real.sqrt β) (div_nonneg hp hs.le) hreg μ ν δ ζ b c f).trans
    (mul_le_mul_of_nonneg_right hc (weightedNorm_nonneg _ _ _))


lemma weightedNorm_zero {n : ℕ} (o : Site 4 n) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm 0 o f=countingNorm f := by simp [weightedNorm,spatialWeight]

lemma weightedFirstMoment_zero {ι : Type*} (s : Finset ι) (a : ι→ℝ) (w : ι→List Letter) :
    weightedFirstMoment 0 s a w=firstMoment s a w := by simp [weightedFirstMoment,firstMoment]

/-- The unweighted filter estimate is the zero-rate case of the spatial one. -/
theorem word_filter_regular {n : ℕ} {ι : Type*} (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0 ≤ θ) (hreg : Regular U θ) (as : List Letter)
    (s : Finset ι) (a : ι → ℝ) (w : ι → List Letter)
    (f : WilsonCovariantEnergy.Field n) :
    countingNorm (word U as (filter U s a w f)-filter U s a w (word U as f)) ≤
      2*θ*(as.length:ℝ)*firstMoment s a w*countingNorm f := by
  simpa only [weightedNorm_zero,weightedFirstMoment_zero,zero_mul,Real.exp_zero,mul_one] using
    word_filter_weighted U θ hθ hreg 0 le_rfl 0 as s a w f

/-- Both finite filters only charge first absolute word-length moments. -/
theorem filter_filter_regular {n : ℕ} {ι κ : Type*} (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0 ≤ θ) (hreg : Regular U θ)
    (s : Finset ι) (a : ι → ℝ) (w : ι → List Letter)
    (t : Finset κ) (b : κ → ℝ) (v : κ → List Letter)
    (f : WilsonCovariantEnergy.Field n) :
    countingNorm (filter U s a w (filter U t b v f)-filter U t b v (filter U s a w f)) ≤
      2*θ*firstMoment s a w*firstMoment t b v*countingNorm f := by
  simpa only [weightedNorm_zero,weightedFirstMoment_zero] using
    filter_filter_weighted U θ hθ hreg 0 le_rfl 0 s a w t b v f

/-- The existing coefficient budget also bounds the ordinary length moment. -/
theorem reference_firstMoment_le (n j : ℕ) (μ ν : Fin 4) (b : Bool) :
    firstMoment univ (referenceCoefficient n j μ ν b) (connectorWord 0) ≤ responseBudget 1/2 := by
  simpa only [weightedFirstMoment_zero] using
    reference_weightedFirstMoment_le 0 le_rfl (by have h:=responseRate_pos;positivity) n j μ ν b

/-- Fixed constants precede volume, depth, background, orientation and input. -/
theorem word_referenceFilter_regular {n : ℕ} (j : ℕ) (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0 ≤ θ) (hreg : Regular U θ) (as : List Letter)
    (μ ν : Fin 4) (b : Bool) (f : WilsonCovariantEnergy.Field n) :
    countingNorm (word U as (referenceFilter j U μ ν b f)-referenceFilter j U μ ν b (word U as f)) ≤
      θ*(as.length:ℝ)*responseBudget 1*countingNorm f := by
  apply (word_filter_regular U θ hθ hreg as univ (referenceCoefficient n j μ ν b) (connectorWord 0) f).trans
  calc
    _ ≤ 2*θ*(as.length:ℝ)*(responseBudget 1/2)*countingNorm f :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (reference_firstMoment_le n j μ ν b)
        (by positivity)) (countingNorm_nonneg f)
    _ = _ := by ring


/-- Actual real and imaginary reference filters almost commute uniformly
 in volume and both reference indices. -/
theorem referenceFilters_regular {n : ℕ} (j k : ℕ) (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0 ≤ θ) (hreg : Regular U θ)
    (μ ν δ ε : Fin 4) (b c : Bool) (f : WilsonCovariantEnergy.Field n) :
    countingNorm (referenceFilter j U μ ν b (referenceFilter k U δ ε c f)-
      referenceFilter k U δ ε c (referenceFilter j U μ ν b f)) ≤
      (θ/2)*(responseBudget 1)^2*countingNorm f := by
  simpa only [weightedNorm_zero] using referenceFilters_weighted 0 le_rfl
    (by have h:=responseRate_pos;positivity) 0 j k U θ hθ hreg μ ν δ ε b c f


/-- Adjoint transport reverses both the order and every link orientation. -/
def reverseWord (as : List Letter) : List Letter := as.reverse.map (fun a => (a.1,!a.2))

lemma length_reverseWord (as : List Letter) : (reverseWord as).length=as.length := by
  simp only [reverseWord,List.length_map,List.length_reverse]

lemma pairing_shift {n : ℕ} (U : Link 4 n → SU2) (a : Letter)
    (f g : WilsonCovariantEnergy.Field n) :
    pairing (shift U a f) g=pairing f (shift U (a.1,!a.2) g) := by
  rcases a with ⟨μ,a⟩
  cases a
  · exact pairing_backward U μ f g
  · exact pairing_forward U μ f g

/-- Exact counting adjoint of the full noncommutative transporter. -/
theorem pairing_word {n : ℕ} (U : Link 4 n → SU2) (as : List Letter)
    (f g : WilsonCovariantEnergy.Field n) :
    pairing (word U as f) g=pairing f (word U (reverseWord as) g) := by
  induction as generalizing g with
  | nil => rfl
  | cons a as ih =>
    rw [word,pairing_shift,ih]
    simp only [reverseWord,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,word_append,word]

lemma pairing_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → WilsonCovariantEnergy.Field n) (g : WilsonCovariantEnergy.Field n) :
    pairing (∑ i∈s,f i) g=∑ i∈s,pairing (f i) g := by
  simp only [pairing,Finset.sum_apply,sum_inner]
  exact sum_comm

lemma pairing_sum_right {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : WilsonCovariantEnergy.Field n) (g : ι → WilsonCovariantEnergy.Field n) :
    pairing f (∑ i∈s,g i)=∑ i∈s,pairing f (g i) := by
  rw [pairing_comm,pairing_sum_left]
  exact sum_congr rfl (fun i _ => pairing_comm _ _)

lemma pairing_smul_left {n : ℕ} (r : ℝ) (f g : WilsonCovariantEnergy.Field n) :
    pairing (r • f) g=r*pairing f g := by
  simp only [pairing,Pi.smul_apply,real_inner_smul_left,mul_sum]

lemma pairing_smul_right {n : ℕ} (r : ℝ) (f g : WilsonCovariantEnergy.Field n) :
    pairing f (r • g)=r*pairing f g := by
  rw [pairing_comm,pairing_smul_left,pairing_comm g f]

/-- The exact adjoint filter uses the reversed original connector words;
 it does not silently replace them by coordinate-ordered return paths. -/
theorem pairing_filter {n : ℕ} {ι : Type*} (U : Link 4 n → SU2) (s : Finset ι)
    (a : ι → ℝ) (w : ι → List Letter) (f g : WilsonCovariantEnergy.Field n) :
    pairing (filter U s a w f) g=pairing f (filter U s a (fun i => reverseWord (w i)) g) := by
  unfold filter
  rw [pairing_sum_left,pairing_sum_right]
  simp only [pairing_smul_left,pairing_smul_right,pairing_word]

lemma weightedFirstMoment_reverse {ι : Type*} (η : ℝ) (s : Finset ι)
    (a : ι → ℝ) (w : ι → List Letter) :
    weightedFirstMoment η s a (fun i => reverseWord (w i))=weightedFirstMoment η s a w := by
  simp only [weightedFirstMoment,length_reverseWord]

/-- The true counting adjoint of the existing reference filter. -/
def referenceAdjointFilter {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (b : Bool) (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  filter U univ (referenceCoefficient n j μ ν b) (fun z => reverseWord (connectorWord 0 z)) f

theorem referenceFilter_adjoint {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (b : Bool) (f g : WilsonCovariantEnergy.Field n) :
    pairing (referenceFilter j U μ ν b f) g=pairing f (referenceAdjointFilter j U μ ν b g) :=
  pairing_filter U _ _ _ f g

/-- The Gram product keeps the exact counting adjoint at every background. -/
theorem referenceFilter_gram {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (b : Bool) (f : WilsonCovariantEnergy.Field n) :
    pairing f (referenceAdjointFilter j U μ ν b (referenceFilter j U μ ν b f))=
      energy (referenceFilter j U μ ν b f) := by
  rw [←referenceFilter_adjoint,pairing_self]

/-- Nonlinear normality defect of the actual Fourier factor at the fixed
 spatial rate. The error is curvature-sized, and the winding factors
 and ordered return paths are retained. -/
theorem referenceGram_commutator_frozen {n : ℕ} (o : Site 4 n) (j : ℕ)
    (U : Link 4 n → SU2) (θ : ℝ) (hθ : 0 ≤ θ) (hreg : Regular U θ)
    (μ ν : Fin 4) (b : Bool) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm WilsonGaussianSourceLocality.frozenSpatialRate o
      (referenceAdjointFilter j U μ ν b (referenceFilter j U μ ν b f)-
        referenceFilter j U μ ν b (referenceAdjointFilter j U μ ν b f)) ≤
      θ*commutatorBudget*weightedNorm WilsonGaussianSourceLocality.frozenSpatialRate o f := by
  apply (filter_filter_weighted U θ hθ hreg _ WilsonGaussianSourceLocality.frozenSpatialRate_pos.le o
    univ (referenceCoefficient n j μ ν b) (fun z => reverseWord (connectorWord 0 z))
    univ (referenceCoefficient n j μ ν b) (connectorWord 0) f).trans
  rw [weightedFirstMoment_reverse]
  have hm := reference_weightedFirstMoment_le _ WilsonGaussianSourceLocality.frozenSpatialRate_pos.le frozen_rate_le n j μ ν b
  have hz := weightedFirstMoment_nonneg WilsonGaussianSourceLocality.frozenSpatialRate univ
    (referenceCoefficient n j μ ν b) (connectorWord 0)
  calc
    _ ≤ 2*θ*(responseBudget 1/2)*(responseBudget 1/2)*weightedNorm WilsonGaussianSourceLocality.frozenSpatialRate o f := by
      apply mul_le_mul_of_nonneg_right _ (weightedNorm_nonneg _ _ _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hm (by positivity)) hm hz (by positivity [reference_responseBudget_pos])
    _ = _ := by unfold commutatorBudget;ring

/-- Instantiation on the actual rooted SU(2) chart used by the reference
 conditional Hessian: fine curvature is the retained curvature plus 12r. -/
theorem rooted_referenceGram_commutator {n : ℕ} (j : ℕ) (V : Link 4 n → SU2)
    (θ r : ℝ) (hθ : 0≤θ) (hr : 0≤r) (hrs : r≤1)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤θ)
    (B : SU2WilsonAveragedRooted.Tangent n) (hB : ∀ i,‖B i‖≤r)
    (o : Site 4 (doubleIndex n)) (μ ν : Fin 4) (b : Bool)
    (f : WilsonCovariantEnergy.Field (doubleIndex n)) :
    weightedNorm WilsonGaussianSourceLocality.frozenSpatialRate o
      (referenceAdjointFilter j (SU2WilsonAveragedRooted.rootedChart n V B) μ ν b
        (referenceFilter j (SU2WilsonAveragedRooted.rootedChart n V B) μ ν b f)-
       referenceFilter j (SU2WilsonAveragedRooted.rootedChart n V B) μ ν b
        (referenceAdjointFilter j (SU2WilsonAveragedRooted.rootedChart n V B) μ ν b f)) ≤
      (θ+12*r)*commutatorBudget*weightedNorm WilsonGaussianSourceLocality.frozenSpatialRate o f := by
  apply referenceGram_commutator_frozen o j _ (θ+12*r) (by positivity)
  apply regular_of_plaquettes _ _ (by positivity)
  intro p
  exact WilsonConditionalReferenceCoercivity.fine_curvature_chart n V hθ hr hrs hV B hB p

end Mettapedia.QuantumTheory.YangMills.WilsonCovariantCommutator
