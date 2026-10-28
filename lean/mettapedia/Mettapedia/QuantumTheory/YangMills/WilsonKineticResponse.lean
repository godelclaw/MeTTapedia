import Mettapedia.QuantumTheory.YangMills.WilsonKineticReference
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLocalHistory

/-!
# Spatial responses of the positive Wilson kinetic reference

All responses use actual left exponential coordinates at an arbitrary
SU(2) background. Ordered shortest connectors are differentiated without
changing their order. Their polynomial derivative cost is absorbed by the
exponential decay of the factor kernel, uniformly in volume and depth.

These estimates concern the constructed nonlinear reference. They do not
bound the remainder of an actual generated logarithmic density or its
normalized source partition functions.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
noncomputable section
open Finset Metric
open scoped Classical Quaternion Topology ContDiff InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticResponse
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonAveragedBlock
open SU2WilsonAveragedPaths WilsonKineticReference
open SU2WilsonBlockIntegration SU2WilsonAveragedKernel

abbrev Tangent (n : ℕ) := Link 4 n → Vector

/-- Independent left exponential variations of every actual link. -/
def rotate {n : ℕ} (U : Field n) (A : Tangent n) : Field n :=
  fun e => expChart (A e)*U e

@[simp] lemma rotate_zero {n : ℕ} (U : Field n) : rotate U 0=U := by
  ext e
  simp [rotate]

private def JetBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℍ) (L : ℝ) : Prop :=
  ContDiff ℝ ω f ∧ ∀ k : ℕ, ‖iteratedFDeriv ℝ k f 0‖≤L^k

private lemma jet_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℍ} {L M : ℝ} (hL : 0≤L) (hM : 0≤M)
    (hf : JetBound f L) (hg : JetBound g M) : JetBound (fun A => f A*g A) (L+M) := by
  refine ⟨hf.1.mul hg.1, fun k => ?_⟩
  simpa only [mul_one, one_mul] using norm_iteratedFDeriv_mul_envelope hf.1 hg.1 hL hM
    zero_le_one zero_le_one 0 (by simpa only [mul_one] using hf.2)
      (by simpa only [mul_one] using hg.2) k

private lemma norm_star_response {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℍ} (hf : ContDiff ℝ ω f) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun A => star (f A)) 0‖≤‖iteratedFDeriv ℝ k f 0‖ := by
  let T : ℍ →L[ℝ] ℍ := (starL' ℝ).toContinuousLinearMap
  have hT : ‖T‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q
    simp [T]
  have h := T.norm_iteratedFDeriv_comp_left (x:=0) hf.contDiffAt (by simp : (k:ℕ∞ω)≤ω)
  exact h.trans ((mul_le_mul_of_nonneg_right hT (norm_nonneg _)).trans_eq (one_mul _))

private lemma jet_star {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℍ} {L : ℝ} (hf : JetBound f L) : JetBound (fun A => star (f A)) L := by
  refine ⟨(starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp hf.1, fun k => ?_⟩
  exact (norm_star_response hf.1 k).trans (hf.2 k)

private lemma jet_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    JetBound (fun _ : E => (1:ℍ)) 0 := by
  refine ⟨contDiff_const, ?_⟩
  intro k
  cases k with
  | zero => simp
  | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]

def tangentEvaluation {n : ℕ} (e : Link 4 n) : Tangent n →L[ℝ] ℍ :=
  imaginaryL.comp (ContinuousLinearMap.proj e)

lemma norm_tangentEvaluation_le {n : ℕ} (e : Link 4 n) : ‖tangentEvaluation e‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  simpa only [tangentEvaluation, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    imaginaryL_apply, norm_imaginary, one_mul] using norm_le_pi_norm A e

private lemma jet_link {n : ℕ} (U : Field n) (e : Link 4 n) :
    JetBound (fun A => quaternion (rotate U A e)) 1 := by
  let s := [(tangentEvaluation e, U e)]
  have he : (fun A => quaternion (rotate U A e))=orderedExpWord s := by
    funext A
    simp [s, rotate, orderedExpWord, quaternion_mul, quaternion_expChart, tangentEvaluation]
  rw [he]
  refine ⟨contDiff_orderedExpWord s, fun k => ?_⟩
  have h := norm_iteratedFDeriv_orderedExpWord s (by
    intro a ha
    simp only [s, List.mem_singleton] at ha
    subst a
    exact norm_tangentEvaluation_le e) (0:Tangent n) k
  simpa [s] using h

private lemma jet_walk {n : ℕ} (U : Field n) (x : Site 4 n) (ds : List (Fin 4)) :
    JetBound (fun A => quaternion (walk (rotate U A) x ds)) (ds.length:ℝ) := by
  induction ds generalizing x with
  | nil => simpa only [walk, quaternion_one, List.length_nil, Nat.cast_zero] using jet_one (E:=Tangent n)
  | cons μ ds ih =>
    have h := jet_mul zero_le_one (Nat.cast_nonneg ds.length) (jet_link U (x,μ)) (ih (x+step μ))
    simpa only [walk, quaternion_mul, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm] using h

private lemma jet_axis {n : ℕ} (U : Field n) (x : Site 4 n) (μ : Fin 4) (z : ℤ) :
    JetBound (fun A => quaternion (axisTransport (rotate U A) x μ z)) (z.natAbs:ℝ) := by
  unfold axisTransport
  split_ifs
  · simpa only [SU2WilsonAveragedLinearization.quaternion_inv_star, List.length_replicate] using
      jet_star (jet_walk U (x+z • step μ) (List.replicate z.natAbs μ))
  · simpa only [List.length_replicate] using jet_walk U x (List.replicate z.natAbs μ)

private lemma jet_connector {n : ℕ} (U : Field n) (x y : Site 4 n) :
    JetBound (fun A => quaternion (WilsonKineticReference.connector (rotate U A) x y))
      (connectorLength x y:ℝ) := by
  have h0 := jet_axis U (coordinatePoint x y 0) 0 (y 0-x 0).valMinAbs
  have h1 := jet_axis U (coordinatePoint x y 1) 1 (y 1-x 1).valMinAbs
  have h2 := jet_axis U (coordinatePoint x y 2) 2 (y 2-x 2).valMinAbs
  have h3 := jet_axis U (coordinatePoint x y 3) 3 (y 3-x 3).valMinAbs
  have h01 := jet_mul (by positivity) (by positivity) h0 h1
  have h012 := jet_mul (by positivity) (by positivity) h01 h2
  have h := jet_mul (by positivity) (by positivity) h012 h3
  simpa only [WilsonKineticReference.connector, quaternion_mul, connectorLength,
    Nat.cast_sum, Fin.sum_univ_four, Nat.cast_add] using h

private lemma jet_holonomy {n : ℕ} (U : Field n) (p : Plaquette 4 n) :
    JetBound (fun A => quaternion (holonomy (fun i => rotate U A (linkAt p i)))) 4 := by
  have h01 := jet_mul zero_le_one zero_le_one (jet_link U (linkAt p 0)) (jet_link U (linkAt p 1))
  have h012 := jet_mul (by norm_num) zero_le_one h01 (jet_star (jet_link U (linkAt p 2)))
  have h := jet_mul (by norm_num) zero_le_one h012 (jet_star (jet_link U (linkAt p 3)))
  simpa only [holonomy, quaternion_mul, SU2WilsonAveragedLinearization.quaternion_inv_star,
    show (1:ℝ)+1+1+1=4 by norm_num] using h

private lemma jet_basedPlaquette {n : ℕ} (U : Field n) (x : Site 4 n) (p : Plaquette 4 n) :
    JetBound (fun A => quaternion (basedPlaquette (rotate U A) x p))
      (2*(connectorLength x p.1:ℝ)+4) := by
  have hc := jet_connector U x p.1
  have h := jet_mul (by positivity) (by positivity)
    (jet_mul (by positivity) (by norm_num : (0:ℝ)≤4) hc (jet_holonomy U p)) (jet_star hc)
  convert h using 1
  · simp only [basedPlaquette, quaternion_mul, SU2WilsonAveragedLinearization.quaternion_inv_star]
  · ring

lemma contDiff_basedChord_rotation {n : ℕ} (U : Field n) (x : Site 4 n) (p : Plaquette 4 n) :
    ContDiff ℝ ω (fun A => WilsonKineticCompletion.chord (basedPlaquette (rotate U A) x p)) :=
  (jet_basedPlaquette U x p).1.sub contDiff_const

/-- Every derivative includes repeated links and every contact generated
by the ordered noncommutative connector product. -/
theorem basedChord_response {n : ℕ} (U : Field n) (x : Site 4 n) (p : Plaquette 4 n) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun A => WilsonKineticCompletion.chord (basedPlaquette (rotate U A) x p)) 0‖≤
      2*(2*(connectorLength x p.1:ℝ)+4)^k := by
  have h := jet_basedPlaquette U x p
  by_cases hk : k=0
  · subst k
    simp only [norm_iteratedFDeriv_zero, WilsonKineticCompletion.chord, rotate_zero, pow_zero, mul_one]
    exact (norm_sub_le _ _).trans (by simp only [norm_quaternion, norm_one]; norm_num)
  · rw [show (fun A => WilsonKineticCompletion.chord (basedPlaquette (rotate U A) x p))=
      (fun A => quaternion (basedPlaquette (rotate U A) x p))-(fun _ => (1:ℍ)) by rfl,
      iteratedFDeriv_sub_apply (h.1.of_le (by simp)).contDiffAt contDiffAt_const,
      iteratedFDeriv_const_of_ne hk, Pi.zero_apply, sub_zero]
    exact (h.2 k).trans (by nlinarith [pow_nonneg (show (0:ℝ)≤2*(connectorLength x p.1:ℝ)+4 by positivity) k])

def responseRate : ℝ := factorDecayRate/4
lemma responseRate_pos : 0<responseRate := by unfold responseRate; positivity [factorDecayRate_pos]

def responseOrder (k : ℕ) : ℝ := (k.factorial:ℝ)/(factorDecayRate/32)^k
lemma responseOrder_pos (k : ℕ) : 0<responseOrder k := by
  unfold responseOrder
  exact div_pos (Nat.cast_pos.mpr k.factorial_pos) (pow_pos (by have h:=factorDecayRate_pos; positivity) k)

/-- Constants are fixed before the volume, depth, background and row. -/
def responseBudget (k : ℕ) : ℝ :=
  160000*Real.exp (factorDecayRate/8)*responseOrder k*
    exponentialVolumeBound 4 (factorDecayRate/2)

private lemma power_responseOrder (L : ℝ) (hL : 0≤L) (k : ℕ) :
    L^k≤responseOrder k*Real.exp ((factorDecayRate/32)*L) := by
  let δ : ℝ := factorDecayRate/32
  have hδ : 0<δ := by dsimp [δ]; have h:=factorDecayRate_pos; positivity
  have hf : 0<(k.factorial:ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have hp := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (δ*L) (mul_nonneg hδ.le hL) k)
  rw [mul_pow] at hp
  change L^k≤((k.factorial:ℝ)/δ^k)*Real.exp (δ*L)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos hδ k)).mpr
  simpa only [mul_comm] using hp

lemma connector_power_le {n : ℕ} (x y : Site 4 n) (k : ℕ) :
    (2*(connectorLength x y:ℝ)+4)^k ≤
      responseOrder k*Real.exp (factorDecayRate/8)*
        Real.exp ((factorDecayRate/4)*dist (x,(0:Fin 4)) (y,(0:Fin 4))) := by
  let δ : ℝ := factorDecayRate/32
  let L : ℝ := 2*(connectorLength x y:ℝ)+4
  have hδ : 0<δ := by dsimp [δ]; have h:=factorDecayRate_pos; positivity
  have hL : 0≤L := by dsimp [L]; positivity
  have hb : L^k≤responseOrder k*Real.exp (δ*L) := power_responseOrder L hL k
  have hh := mul_le_mul_of_nonneg_left (connectorLength_le x y) (show (0:ℝ)≤factorDecayRate/16 by
    have h:=factorDecayRate_pos; positivity)
  rw [dist_link_eq] at hh
  have he : δ*L≤factorDecayRate/8+(factorDecayRate/4)*dist (x,(0:Fin 4)) (y,(0:Fin 4)) := by
    dsimp [δ, L]
    linarith
  have ht := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (responseOrder_pos k).le
  rw [Real.exp_add, ←mul_assoc] at ht
  exact hb.trans ht

lemma factorKernel_connector_budget (n j : ℕ) (μ ν : Fin 4) (x : Site 4 n) (k : ℕ) :
    (∑ y : Site 4 n, Real.exp (responseRate*dist (x,(0:Fin 4)) (y,(0:Fin 4)))*
      ‖factorKernel n j μ ν x y‖*(2*(connectorLength x y:ℝ)+4)^k) ≤ responseBudget k/2 := by
  have hp (y : Site 4 n) :
      Real.exp (responseRate*dist (x,(0:Fin 4)) (y,(0:Fin 4)))*
        ‖factorKernel n j μ ν x y‖*(2*(connectorLength x y:ℝ)+4)^k ≤
      (80000*Real.exp (factorDecayRate/8)*responseOrder k)*
        Real.exp (-(factorDecayRate/2)*dist (x,(0:Fin 4)) (y,(0:Fin 4))) := by
    calc
      _ ≤ Real.exp ((factorDecayRate/4)*dist (x,(0:Fin 4)) (y,(0:Fin 4)))*
          (80000*Real.exp (-factorDecayRate*dist (x,(0:Fin 4)) (y,(0:Fin 4))))*
          (responseOrder k*Real.exp (factorDecayRate/8)*
            Real.exp ((factorDecayRate/4)*dist (x,(0:Fin 4)) (y,(0:Fin 4)))) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (factorKernel_exp_decay n j μ ν x y) (Real.exp_nonneg _))
          (connector_power_le x y k) (by positivity) (by positivity)
      _ = (80000*Real.exp (factorDecayRate/8)*responseOrder k)*
          (Real.exp ((factorDecayRate/4)*dist (x,(0:Fin 4)) (y,(0:Fin 4)))*
            Real.exp (-factorDecayRate*dist (x,(0:Fin 4)) (y,(0:Fin 4)))*
              Real.exp ((factorDecayRate/4)*dist (x,(0:Fin 4)) (y,(0:Fin 4)))) := by ring
      _ = _ := by
        rw [←Real.exp_add, ←Real.exp_add]
        congr 2
        ring
  have hs : (∑ y : Site 4 n, Real.exp (-(factorDecayRate/2)*dist (x,(0:Fin 4)) (y,(0:Fin 4)))) ≤
      exponentialVolumeBound 4 (factorDecayRate/2) := by
    have h : (∑ y : Site 4 n, Real.exp (-(factorDecayRate/2)*dist (x,(0:Fin 4)) (y,(0:Fin 4)))) ≤
        ∑ e : Link 4 n, Real.exp (-(factorDecayRate/2)*dist (x,(0:Fin 4)) e) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum (fun y _ => single_le_sum (fun _ _ => Real.exp_nonneg _) (mem_univ (0:Fin 4)))
    exact h.trans (sum_exp_dist_le (by decide) (by have h:=factorDecayRate_pos; positivity) (x,(0:Fin 4)))
  calc
    _ ≤ ∑ y : Site 4 n, (80000*Real.exp (factorDecayRate/8)*responseOrder k)*
        Real.exp (-(factorDecayRate/2)*dist (x,(0:Fin 4)) (y,(0:Fin 4))) :=
      Finset.sum_le_sum (fun y _ => hp y)
    _ ≤ (80000*Real.exp (factorDecayRate/8)*responseOrder k)*
        exponentialVolumeBound 4 (factorDecayRate/2) := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hs (by have h:=responseOrder_pos k; positivity)
    _ = responseBudget k/2 := by unfold responseBudget; ring

/-- A spatially weighted, all-order bound for the actual nonlinear
plaquette chords transported to one factor-row base. -/
theorem weighted_basedChord_response (n j : ℕ) (U : Field n) (p : Plaquette 4 n) (k : ℕ) :
    (∑ y : Site 4 n, Real.exp (responseRate*dist (p.1,(0:Fin 4)) (y,(0:Fin 4)))*
      ‖factorKernel n j p.2.1.1 p.2.1.2 p.1 y‖*
      ‖iteratedFDeriv ℝ k (fun A => WilsonKineticCompletion.chord
        (basedPlaquette (rotate U A) p.1 (y,p.2))) 0‖) ≤ responseBudget k := by
  calc
    _ ≤ ∑ y : Site 4 n, Real.exp (responseRate*dist (p.1,(0:Fin 4)) (y,(0:Fin 4)))*
        ‖factorKernel n j p.2.1.1 p.2.1.2 p.1 y‖*(2*(2*(connectorLength p.1 y:ℝ)+4)^k) := by
      apply Finset.sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left (basedChord_response U p.1 (y,p.2) k) (by positivity)
    _ = 2*∑ y : Site 4 n, Real.exp (responseRate*dist (p.1,(0:Fin 4)) (y,(0:Fin 4)))*
        ‖factorKernel n j p.2.1.1 p.2.1.2 p.1 y‖*(2*(connectorLength p.1 y:ℝ)+4)^k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ ≤ responseBudget k := by
      have h := factorKernel_connector_budget n j p.2.1.1 p.2.1.2 p.1 k
      linarith

theorem contDiff_row_rotation {n : ℕ} (j : ℕ) (U : Field n)
    (p : Plaquette 4 n) (b : Bool) : ContDiff ℝ ω (fun A => row j (rotate U A) p b) := by
  unfold row
  apply ContDiff.sum
  intro y _
  exact ContDiff.const_smul (if b then (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).im
    else (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).re) (contDiff_basedChord_rotation U p.1 (y,p.2))

/-- The actual row, differentiated in all link variables at an arbitrary
background, has one fixed factorial response budget at every order. -/
theorem row_response (n j : ℕ) (U : Field n) (p : Plaquette 4 n) (b : Bool) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun A => row j (rotate U A) p b) 0‖≤responseBudget k := by
  unfold row
  have hs (y : Site 4 n) : ContDiff ℝ ω (fun A =>
      (if b then (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).im
        else (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).re) •
          WilsonKineticCompletion.chord (basedPlaquette (rotate U A) p.1 (y,p.2))) :=
    ContDiff.const_smul _ (contDiff_basedChord_rotation U p.1 (y,p.2))
  rw [iteratedFDeriv_fun_sum_apply (fun y _ => ((hs y).of_le (by simp)).contDiffAt)]
  calc
    _ ≤ ∑ y : Site 4 n, ‖iteratedFDeriv ℝ k (fun A =>
        (if b then (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).im
          else (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).re) •
            WilsonKineticCompletion.chord (basedPlaquette (rotate U A) p.1 (y,p.2))) 0‖ :=
      norm_sum_le _ _
    _ ≤ ∑ y : Site 4 n, Real.exp (responseRate*dist (p.1,(0:Fin 4)) (y,(0:Fin 4)))*
        ‖factorKernel n j p.2.1.1 p.2.1.2 p.1 y‖*
        ‖iteratedFDeriv ℝ k (fun A => WilsonKineticCompletion.chord
          (basedPlaquette (rotate U A) p.1 (y,p.2))) 0‖ := by
      apply Finset.sum_le_sum
      intro y _
      rw [iteratedFDeriv_const_smul_apply'
        ((contDiff_basedChord_rotation U p.1 (y,p.2)).of_le (by simp)).contDiffAt,
        norm_smul, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hc : |if b then (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).im
          else (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).re|≤
          ‖factorKernel n j p.2.1.1 p.2.1.2 p.1 y‖ := by
        cases b
        · exact Complex.abs_re_le_norm _
        · exact Complex.abs_im_le_norm _
      have he : 1≤Real.exp (responseRate*dist (p.1,(0:Fin 4)) (y,(0:Fin 4))) :=
        Real.one_le_exp (mul_nonneg responseRate_pos.le dist_nonneg)
      exact hc.trans (le_mul_of_one_le_left (norm_nonneg _) he)
    _ ≤ responseBudget k := weighted_basedChord_response n j U p k

/-- Coefficients of the exact gauge-invariant pair expansion. -/
def pairCoefficient {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (y z : Site 4 n) : ℝ :=
  (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).re*(factorKernel n j p.2.1.1 p.2.1.2 p.1 z).re+
    (factorKernel n j p.2.1.1 p.2.1.2 p.1 y).im*(factorKernel n j p.2.1.1 p.2.1.2 p.1 z).im

lemma abs_pairCoefficient_le {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (y z : Site 4 n) :
    |pairCoefficient j p y z|≤‖factorKernel n j p.2.1.1 p.2.1.2 p.1 y‖*
      ‖factorKernel n j p.2.1.1 p.2.1.2 p.1 z‖ := by
  have he : pairCoefficient j p y z=
      (factorKernel n j p.2.1.1 p.2.1.2 p.1 y*
        star (factorKernel n j p.2.1.1 p.2.1.2 p.1 z)).re := by
    simp [pairCoefficient, Complex.mul_re]
  rw [he]
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])

def pairTerm {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (y z : Site 4 n) (U : Field n) : ℝ :=
  (1/2:ℝ)*pairCoefficient j p y z*⟪WilsonKineticCompletion.chord (basedPlaquette U p.1 (y,p.2)),
    WilsonKineticCompletion.chord (basedPlaquette U p.1 (z,p.2))⟫_ℝ

theorem energyTerm_eq_pairs {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (U : Field n) :
    energyTerm j U p = wilsonReserve*potential (holonomy (fun i => U (linkAt p i)))+
      ∑ y : Site 4 n, ∑ z : Site 4 n, pairTerm j p y z U := by
  have hs (a : Site 4 n → ℝ) (v : Site 4 n → ℍ) :
      ‖∑ y, a y • v y‖^2=∑ y, ∑ z, a y*a z*⟪v y,v z⟫_ℝ := by
    rw [←real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    ring
  unfold energyTerm pairTerm pairCoefficient row
  simp only [hs, Bool.false_eq_true, ↓reduceIte, mul_add,
    Finset.mul_sum, Finset.sum_add_distrib, add_mul]
  congr 1
  congr 1 <;> (apply Finset.sum_congr rfl; intro y _; apply Finset.sum_congr rfl; intro z _; ring)

lemma pairTerm_gauge {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (y z : Site 4 n)
    (g : Site 4 n → SU2) (U : Field n) :
    pairTerm j p y z (gaugeAct g U)=pairTerm j p y z U := by
  simp only [pairTerm, basedPlaquette_gauge, WilsonKineticCompletion.conjugate_chord,
    (frame _ _).inner_map_map]

lemma contDiff_pairTerm_rotation {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n)
    (y z : Site 4 n) : ContDiff ℝ ω (fun A => pairTerm j p y z (rotate U A)) := by
  exact contDiff_const.mul ((contDiff_basedChord_rotation U p.1 (y,p.2)).inner ℝ
    (contDiff_basedChord_rotation U p.1 (z,p.2)))

/-- One exact supported interaction, including coincident endpoints,
obeys an all-order response bound in its actual ordered connectors. -/
theorem pairTerm_response {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n)
    (y z : Site 4 n) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun A => pairTerm j p y z (rotate U A)) 0‖ ≤
      2*‖factorKernel n j p.2.1.1 p.2.1.2 p.1 y‖*‖factorKernel n j p.2.1.1 p.2.1.2 p.1 z‖*
        (2*(connectorLength p.1 y:ℝ)+4+(2*(connectorLength p.1 z:ℝ)+4))^k := by
  let f := fun A : Tangent n => WilsonKineticCompletion.chord (basedPlaquette (rotate U A) p.1 (y,p.2))
  let g := fun A : Tangent n => WilsonKineticCompletion.chord (basedPlaquette (rotate U A) p.1 (z,p.2))
  have hf := contDiff_basedChord_rotation U p.1 (y,p.2)
  have hg := contDiff_basedChord_rotation U p.1 (z,p.2)
  have hgs : ContDiff ℝ ω (fun A => star (g A)) := (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp hg
  have hmul := norm_iteratedFDeriv_mul_envelope
    (a:=2*(connectorLength p.1 y:ℝ)+4) (b:=2*(connectorLength p.1 z:ℝ)+4) hf hgs (by positivity) (by positivity)
    (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤2) (0:Tangent n)
    (by intro i; simpa only [mul_comm] using basedChord_response U p.1 (y,p.2) i)
    (by intro i; exact (norm_star_response hg i).trans (by
      simpa only [mul_comm] using basedChord_response U p.1 (z,p.2) i)) k
  have hre := realCLM.norm_iteratedFDeriv_comp_left (x:=0) (hf.mul hgs).contDiffAt (by simp : (k:ℕ∞ω)≤ω)
  have hinner : ‖iteratedFDeriv ℝ k (fun A => ⟪f A,g A⟫_ℝ) 0‖≤
      4*(2*(connectorLength p.1 y:ℝ)+4+(2*(connectorLength p.1 z:ℝ)+4))^k := by
    change ‖iteratedFDeriv ℝ k (realCLM ∘ (fun A => f A*star (g A))) 0‖≤_
    exact hre.trans ((mul_le_mul_of_nonneg_right norm_realCLM_le (norm_nonneg _)).trans
      (by simpa only [one_mul, show (2:ℝ)*2=4 by norm_num, mul_comm] using hmul))
  have he : (fun A => pairTerm j p y z (rotate U A))=
      (fun A => ((1/2:ℝ)*pairCoefficient j p y z) • ⟪f A,g A⟫_ℝ) := rfl
  rw [he, iteratedFDeriv_const_smul_apply' ((hf.inner ℝ hg).of_le (by simp)).contDiffAt,
    norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have h := mul_le_mul (mul_le_mul_of_nonneg_left (abs_pairCoefficient_le j p y z) (by norm_num : (0:ℝ)≤1/2))
    hinner (norm_nonneg _) (by positivity)
  convert h using 1 <;> first | rfl | ring

def pairResponseBudget (k : ℕ) : ℝ :=
  12800000000*Real.exp (factorDecayRate/4)*responseOrder k*
    (exponentialVolumeBound 4 (factorDecayRate/2))^2

private lemma pair_power_le {n : ℕ} (x y z : Site 4 n) (k : ℕ) :
    (2*(connectorLength x y:ℝ)+4+(2*(connectorLength x z:ℝ)+4))^k ≤
      responseOrder k*Real.exp (factorDecayRate/4)*Real.exp ((factorDecayRate/4)*
        (dist (x,(0:Fin 4)) (y,(0:Fin 4))+dist (x,(0:Fin 4)) (z,(0:Fin 4)))) := by
  let L := 2*(connectorLength x y:ℝ)+4+(2*(connectorLength x z:ℝ)+4)
  have hb := power_responseOrder L (by dsimp [L]; positivity) k
  have hy := mul_le_mul_of_nonneg_left (connectorLength_le x y)
    (show (0:ℝ)≤factorDecayRate/16 by have h:=factorDecayRate_pos; positivity)
  have hz := mul_le_mul_of_nonneg_left (connectorLength_le x z)
    (show (0:ℝ)≤factorDecayRate/16 by have h:=factorDecayRate_pos; positivity)
  rw [dist_link_eq] at hy hz
  have he : (factorDecayRate/32)*L≤factorDecayRate/4+(factorDecayRate/4)*
      (dist (x,(0:Fin 4)) (y,(0:Fin 4))+dist (x,(0:Fin 4)) (z,(0:Fin 4))) := by
    dsimp [L]
    linarith
  have ht := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (responseOrder_pos k).le
  rw [Real.exp_add, ←mul_assoc] at ht
  exact hb.trans ht

private lemma sum_exp_sites_le (n : ℕ) (x : Site 4 n) :
    (∑ y : Site 4 n, Real.exp (-(factorDecayRate/2)*dist (x,(0:Fin 4)) (y,(0:Fin 4)))) ≤
      exponentialVolumeBound 4 (factorDecayRate/2) := by
  have h : (∑ y : Site 4 n, Real.exp (-(factorDecayRate/2)*dist (x,(0:Fin 4)) (y,(0:Fin 4)))) ≤
      ∑ e : Link 4 n, Real.exp (-(factorDecayRate/2)*dist (x,(0:Fin 4)) e) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum (fun y _ => single_le_sum (fun _ _ => Real.exp_nonneg _) (mem_univ (0:Fin 4)))
  exact h.trans (sum_exp_dist_le (by decide) (by have h:=factorDecayRate_pos; positivity) (x,(0:Fin 4)))

/-- A weighted absolute sum of the individual interaction responses.
The two endpoint distances are charged before the actual SU(2) background;
nearby and coincident plaquettes are included without exclusions. -/
theorem weighted_pair_response (n j : ℕ) (U : Field n) (p : Plaquette 4 n) (k : ℕ) :
    (∑ y : Site 4 n, ∑ z : Site 4 n,
      Real.exp (responseRate*(dist (p.1,(0:Fin 4)) (y,(0:Fin 4))+
        dist (p.1,(0:Fin 4)) (z,(0:Fin 4))))*
        ‖iteratedFDeriv ℝ k (fun A => pairTerm j p y z (rotate U A)) 0‖)≤pairResponseBudget k := by
  let d := fun y : Site 4 n => dist (p.1,(0:Fin 4)) (y,(0:Fin 4))
  let B := 12800000000*Real.exp (factorDecayRate/4)*responseOrder k
  have hB : 0≤B := by dsimp [B]; have h:=responseOrder_pos k; positivity
  have hp (y z : Site 4 n) :
      Real.exp (responseRate*(d y+d z))*
        ‖iteratedFDeriv ℝ k (fun A => pairTerm j p y z (rotate U A)) 0‖ ≤
      B*(Real.exp (-(factorDecayRate/2)*d y)*Real.exp (-(factorDecayRate/2)*d z)) := by
    have hG := mul_le_mul (factorKernel_exp_decay n j p.2.1.1 p.2.1.2 p.1 y)
      (factorKernel_exp_decay n j p.2.1.1 p.2.1.2 p.1 z) (norm_nonneg _) (by positivity)
    have hP := mul_le_mul
      (mul_le_mul_of_nonneg_left hG (by norm_num : (0:ℝ)≤2))
      (pair_power_le p.1 y z k) (by positivity) (by positivity)
    have hR := pairTerm_response j U p y z k
    rw [mul_assoc 2 ‖factorKernel n j p.2.1.1 p.2.1.2 p.1 y‖
      ‖factorKernel n j p.2.1.1 p.2.1.2 p.1 z‖] at hR
    have h := mul_le_mul_of_nonneg_left (hR.trans hP) (Real.exp_nonneg (responseRate*(d y+d z)))
    apply h.trans_eq
    dsimp [B, responseRate, d]
    calc
      _ = (12800000000*Real.exp (factorDecayRate/4)*responseOrder k)*
        (Real.exp ((factorDecayRate/4)*(dist (p.1,(0:Fin 4)) (y,(0:Fin 4))+
          dist (p.1,(0:Fin 4)) (z,(0:Fin 4))))*
         Real.exp (-factorDecayRate*dist (p.1,(0:Fin 4)) (y,(0:Fin 4)))*
         Real.exp (-factorDecayRate*dist (p.1,(0:Fin 4)) (z,(0:Fin 4)))*
         Real.exp ((factorDecayRate/4)*(dist (p.1,(0:Fin 4)) (y,(0:Fin 4))+
          dist (p.1,(0:Fin 4)) (z,(0:Fin 4))))) := by simp only [dist_link_eq]; ring
      _ = _ := by
        simp only [dist_link_eq]
        rw [←Real.exp_add, ←Real.exp_add, ←Real.exp_add, ←Real.exp_add]
        congr 2
        ring
  have hs := sum_exp_sites_le n p.1
  have hsq : (∑ y : Site 4 n, Real.exp (-(factorDecayRate/2)*d y))^2 ≤
      (exponentialVolumeBound 4 (factorDecayRate/2))^2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => Real.exp_nonneg _)) hs 2
  calc
    _ ≤ ∑ y : Site 4 n, ∑ z : Site 4 n,
        B*(Real.exp (-(factorDecayRate/2)*d y)*Real.exp (-(factorDecayRate/2)*d z)) :=
      Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun z _ => hp y z))
    _ = B*(∑ y : Site 4 n, Real.exp (-(factorDecayRate/2)*d y))^2 := by
      simp only [←Finset.mul_sum, ←Finset.sum_mul, pow_two]
    _ ≤ B*(exponentialVolumeBound 4 (factorDecayRate/2))^2 := mul_le_mul_of_nonneg_left hsq hB
    _ = pairResponseBudget k := rfl

private lemma potential_rotation_eq {n : ℕ} (U : Field n) (p : Plaquette 4 n) :
    (fun A => potential (holonomy (fun i => rotate U A (linkAt p i))))=
      (fun _ => (1:ℝ))-(realCLM ∘ (fun A => quaternion (holonomy (fun i => rotate U A (linkAt p i))))) := by
  funext A
  simp only [Pi.sub_apply, Function.comp_apply, Thermal.potential_eq,
    scalar_eq_quaternion_re, realCLM_apply]

lemma contDiff_potential_rotation {n : ℕ} (U : Field n) (p : Plaquette 4 n) :
    ContDiff ℝ ω (fun A => potential (holonomy (fun i => rotate U A (linkAt p i)))) := by
  rw [potential_rotation_eq]
  exact contDiff_const.sub (realCLM.contDiff.comp (jet_holonomy U p).1)

lemma potential_response {n : ℕ} (U : Field n) (p : Plaquette 4 n) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun A => potential (holonomy (fun i => rotate U A (linkAt p i)))) 0‖≤2*4^k := by
  by_cases hk : k=0
  · subst k
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one]
    exact (abs_of_nonneg (potential_bounds _).1).trans_le (potential_bounds _).2
  · rw [potential_rotation_eq,
      iteratedFDeriv_sub_apply contDiffAt_const
        (((realCLM.contDiff.comp (jet_holonomy U p).1).of_le (by simp)).contDiffAt),
      iteratedFDeriv_const_of_ne hk, Pi.zero_apply, zero_sub, norm_neg]
    have h := realCLM.norm_iteratedFDeriv_comp_left (x:=(0:Tangent n))
      (jet_holonomy U p).1.contDiffAt (by simp : (k:ℕ∞ω)≤ω)
    have h4 : (4:ℝ)^k≤2*4^k := by nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤4) k]
    exact h.trans ((mul_le_mul_of_nonneg_right norm_realCLM_le (norm_nonneg _)).trans
      (by simpa only [one_mul] using ((jet_holonomy U p).2 k).trans h4))

theorem contDiff_energyTerm_rotation {n : ℕ} (j : ℕ) (U : Field n) (p : Plaquette 4 n) :
    ContDiff ℝ ω (fun A => energyTerm j (rotate U A) p) := by
  exact (contDiff_const.mul (contDiff_potential_rotation U p)).add
    (contDiff_const.mul (((contDiff_row_rotation j U p false).norm_sq ℝ).add
      ((contDiff_row_rotation j U p true).norm_sq ℝ)))

def energyTermResponseBudget (k : ℕ) : ℝ := 2*wilsonReserve*4^k+pairResponseBudget k

/-- One anchor has a volume- and depth-independent all-order response
budget. This does not assert an interaction norm for a generated remainder. -/
theorem energyTerm_response (n j : ℕ) (U : Field n) (p : Plaquette 4 n) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun A => energyTerm j (rotate U A) p) 0‖≤energyTermResponseBudget k := by
  let W := fun A => potential (holonomy (fun i => rotate U A (linkAt p i)))
  let P := fun A => ∑ y : Site 4 n, ∑ z : Site 4 n, pairTerm j p y z (rotate U A)
  have hW : ContDiff ℝ ω W := contDiff_potential_rotation U p
  have hP : ContDiff ℝ ω P := ContDiff.sum (fun y _ => ContDiff.sum (fun z _ => contDiff_pairTerm_rotation j U p y z))
  have hdP : iteratedFDeriv ℝ k P 0=
      ∑ y : Site 4 n, ∑ z : Site 4 n, iteratedFDeriv ℝ k (fun A => pairTerm j p y z (rotate U A)) 0 := by
    unfold P
    rw [iteratedFDeriv_fun_sum_apply (fun y _ =>
      ((ContDiff.sum (fun z _ => contDiff_pairTerm_rotation j U p y z)).of_le (by simp)).contDiffAt)]
    apply Finset.sum_congr rfl
    intro y _
    exact iteratedFDeriv_fun_sum_apply (fun z _ =>
      ((contDiff_pairTerm_rotation j U p y z).of_le (by simp)).contDiffAt)
  have hPb : ‖iteratedFDeriv ℝ k P 0‖≤pairResponseBudget k := by
    rw [hdP]
    calc
      _ ≤ ∑ y : Site 4 n, ∑ z : Site 4 n,
          ‖iteratedFDeriv ℝ k (fun A => pairTerm j p y z (rotate U A)) 0‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun y _ => norm_sum_le _ _))
      _ ≤ ∑ y : Site 4 n, ∑ z : Site 4 n,
          Real.exp (responseRate*(dist (p.1,(0:Fin 4)) (y,(0:Fin 4))+
            dist (p.1,(0:Fin 4)) (z,(0:Fin 4))))*
            ‖iteratedFDeriv ℝ k (fun A => pairTerm j p y z (rotate U A)) 0‖ := by
        apply Finset.sum_le_sum
        intro y _
        apply Finset.sum_le_sum
        intro z _
        exact le_mul_of_one_le_left (norm_nonneg _)
          (Real.one_le_exp (mul_nonneg responseRate_pos.le (add_nonneg dist_nonneg dist_nonneg)))
      _ ≤ pairResponseBudget k := weighted_pair_response n j U p k
  have he : (fun A => energyTerm j (rotate U A) p)=(fun A => wilsonReserve • W A)+P := by
    funext A
    exact energyTerm_eq_pairs j p (rotate U A)
  rw [he, iteratedFDeriv_add_apply ((hW.const_smul wilsonReserve).of_le (by simp)).contDiffAt
    (hP.of_le (by simp)).contDiffAt,
    iteratedFDeriv_const_smul_apply' (hW.of_le (by simp)).contDiffAt]
  calc
    _ ≤ wilsonReserve*‖iteratedFDeriv ℝ k W 0‖+‖iteratedFDeriv ℝ k P 0‖ := by
      simpa only [norm_smul, Real.norm_of_nonneg wilsonReserve_pos.le] using norm_add_le
        (wilsonReserve • iteratedFDeriv ℝ k W 0) (iteratedFDeriv ℝ k P 0)
    _ ≤ wilsonReserve*(2*4^k)+pairResponseBudget k :=
      add_le_add (mul_le_mul_of_nonneg_left (potential_response U p k) wilsonReserve_pos.le) hPb
    _ = energyTermResponseBudget k := by unfold energyTermResponseBudget; ring

/-! ## Global energy comparison and classical positive tilts -/

def kernelBudget : ℝ := 80000*exponentialVolumeBound 4 (factorDecayRate/2)

lemma kernelBudget_nonneg : 0≤kernelBudget := by
  unfold kernelBudget exponentialVolumeBound
  positivity

lemma factorKernel_row_le (n j : ℕ) (μ ν : Fin 4) (x : Site 4 n) :
    (∑ y : Site 4 n, ‖factorKernel n j μ ν x y‖)≤kernelBudget := by
  apply le_trans _ (factorKernel_weighted_row_le n j μ ν x)
  apply Finset.sum_le_sum
  intro y _
  exact le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_exp (mul_nonneg (by have h:=factorDecayRate_pos; positivity) dist_nonneg))

lemma factorKernel_column_le (n j : ℕ) (μ ν : Fin 4) (y : Site 4 n) :
    (∑ x : Site 4 n, ‖factorKernel n j μ ν x y‖)≤kernelBudget := by
  have hp (x : Site 4 n) : ‖factorKernel n j μ ν x y‖≤
      80000*Real.exp (-(factorDecayRate/2)*dist (y,(0:Fin 4)) (x,(0:Fin 4))) := by
    apply (factorKernel_exp_decay n j μ ν x y).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤80000)
    apply Real.exp_le_exp.mpr
    rw [dist_comm]
    nlinarith [mul_nonneg factorDecayRate_pos.le
      (dist_nonneg (x:=(y,(0:Fin 4))) (y:=(x,(0:Fin 4))))]
  calc
    _ ≤ ∑ x : Site 4 n, 80000*Real.exp (-(factorDecayRate/2)*dist (y,(0:Fin 4)) (x,(0:Fin 4))) :=
      Finset.sum_le_sum (fun x _ => hp x)
    _ ≤ kernelBudget := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_exp_sites_le n y) (by norm_num)

lemma abs_pairTerm_le_action {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (y z : Site 4 n) (U : Field n) :
    |pairTerm j p y z U|≤(1/2:ℝ)*‖factorKernel n j p.2.1.1 p.2.1.2 p.1 y‖*
      ‖factorKernel n j p.2.1.1 p.2.1.2 p.1 z‖*
      (potential (holonomy (fun i => U (linkAt (y,p.2) i)))+
        potential (holonomy (fun i => U (linkAt (z,p.2) i)))) := by
  unfold pairTerm
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have hinner := WilsonKineticCompletion.abs_inner_chord_le
    (basedPlaquette U p.1 (y,p.2)) (basedPlaquette U p.1 (z,p.2))
  have hconj (w : Site 4 n) : potential (basedPlaquette U p.1 (w,p.2))=
      potential (holonomy (fun i => U (linkAt (w,p.2) i))) := by
    exact (specialUnitaryWilsonPotential (Fin 2)).conjugation_invariant
      (WilsonKineticReference.connector U p.1 w) (holonomy (fun i => U (linkAt (w,p.2) i)))
  rw [hconj y, hconj z] at hinner
  have h := mul_le_mul
    (mul_le_mul_of_nonneg_left (abs_pairCoefficient_le j p y z) (by norm_num : (0:ℝ)≤1/2))
    hinner (abs_nonneg _) (by positivity)
  simpa only [mul_assoc] using h

theorem energyTerm_upper {n : ℕ} (j : ℕ) (p : Plaquette 4 n) (U : Field n) :
    energyTerm j U p≤wilsonReserve*potential (holonomy (fun i => U (linkAt p i)))+
      kernelBudget*∑ y : Site 4 n, ‖factorKernel n j p.2.1.1 p.2.1.2 p.1 y‖*
        potential (holonomy (fun i => U (linkAt (y,p.2) i))) := by
  let g := fun y : Site 4 n => ‖factorKernel n j p.2.1.1 p.2.1.2 p.1 y‖
  let v := fun y : Site 4 n => potential (holonomy (fun i => U (linkAt (y,p.2) i)))
  have hs : (∑ y : Site 4 n, ∑ z : Site 4 n, (1/2:ℝ)*g y*g z*(v y+v z))=
      (∑ y, g y)*(∑ y, g y*v y) := by
    calc
      _=(1/2:ℝ)*((∑ y,g y*v y)*(∑ z,g z)+(∑ y,g y)*(∑ z,g z*v z)) := by
        simp only [mul_add, Finset.mul_sum, Finset.sum_mul, ←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro z _
        ring
      _=_ := by ring
  rw [energyTerm_eq_pairs]
  apply add_le_add le_rfl
  calc
    _≤∑ y : Site 4 n, ∑ z : Site 4 n, (1/2:ℝ)*g y*g z*(v y+v z) :=
      Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun z _ =>
        (le_abs_self _).trans (abs_pairTerm_le_action j p y z U)))
    _=(∑ y,g y)*(∑ y,g y*v y) := hs
    _≤kernelBudget*(∑ y,g y*v y) := mul_le_mul_of_nonneg_right
      (factorKernel_row_le _ _ _ _ _) (Finset.sum_nonneg (fun y _ => mul_nonneg (norm_nonneg _) (potential_bounds _).1))

def energyUpper : ℝ := wilsonReserve+kernelBudget^2
lemma energyUpper_pos : 0<energyUpper := by
  unfold energyUpper
  exact add_pos_of_pos_of_nonneg wilsonReserve_pos (sq_nonneg _)

/-- A global comparison for all group fields, including large curvature.
No small-field, Gaussian, or normalized-law premise is used. -/
theorem energy_upper (n j : ℕ) (U : Field n) :
    energy j univ U≤energyUpper*SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  have hp (p : Plane 4) :
      (∑ x : Site 4 n, ∑ y : Site 4 n, ‖factorKernel n j p.1.1 p.1.2 x y‖*
        potential (holonomy (fun i => U (linkAt (y,p) i)))) ≤
      kernelBudget*∑ y : Site 4 n, potential (holonomy (fun i => U (linkAt (y,p) i))) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (factorKernel_column_le n j p.1.1 p.1.2 y) (potential_bounds _).1
  have hsum : (∑ p : Plaquette 4 n, ∑ y : Site 4 n, ‖factorKernel n j p.2.1.1 p.2.1.2 p.1 y‖*
      potential (holonomy (fun i => U (linkAt (y,p.2) i)))) ≤
      kernelBudget*SU2WilsonAssembly.ScaleTwo.totalAction n U := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, SU2WilsonAssembly.ScaleTwo.totalAction_apply,
      Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum (fun p _ => hp p)
  calc
    _≤∑ p : Plaquette 4 n, (wilsonReserve*potential (holonomy (fun i => U (linkAt p i)))+
        kernelBudget*∑ y : Site 4 n, ‖factorKernel n j p.2.1.1 p.2.1.2 p.1 y‖*
          potential (holonomy (fun i => U (linkAt (y,p.2) i)))) :=
      Finset.sum_le_sum (fun p _ => energyTerm_upper j p U)
    _≤wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction n U+
        kernelBudget*(kernelBudget*SU2WilsonAssembly.ScaleTwo.totalAction n U) := by
      rw [Finset.sum_add_distrib, ←Finset.mul_sum, ←Finset.mul_sum,
        ←SU2WilsonAssembly.ScaleTwo.totalAction_apply]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum kernelBudget_nonneg)
    _=_ := by unfold energyUpper; ring

open SU2WilsonAveragedStability SU2WilsonAveragedLaplace SU2WilsonAveragedLimit

/-- One fixed calibration, inside the original Wilson source range and
small enough to protect the global nonlinear classical reserve. -/
def sourceRate : ℝ := min (1/16384) (localHistoryCoercivity 4/(16*energyUpper))

lemma sourceRate_pos : 0<sourceRate := by
  unfold sourceRate
  exact lt_min (by norm_num) (div_pos (localHistoryCoercivity_pos (by norm_num))
    (mul_pos (by norm_num) energyUpper_pos))

lemma sourceRate_le_seed : sourceRate≤1/16384 := min_le_left _ _

lemma sourceRate_le_wilsonSource : sourceRate≤SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale := by
  apply sourceRate_le_seed.trans
  norm_num [SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale,
    SU2WilsonAssembly.ScaleTwo.TreeGauge.thermalSourceScale]

def coherentRate : ℝ := sourceRate*sourceReserve/2
lemma coherentRate_pos : 0<coherentRate := div_pos (mul_pos sourceRate_pos sourceReserve_pos) (by norm_num)

/-- Initial selected-energy sources hold at exactly the calibrated rate
under the original full Wilson law, with its physical normalization. -/
theorem initial_source (n : ℕ) {β : ℝ} (hβ : 0<β)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫ U, Real.exp (sourceRate*β*(∑ p∈T, SU2WilsonAssembly.ScaleTwo.plaquetteAction p U))
      ∂SU2WilsonAssembly.ScaleTwo.fineLaw n β) ≤
        Real.exp ((T.card:ℝ)*SU2WilsonAssembly.Periodic.partitionCost) := by
  have hi : (∫ U, Real.exp (sourceRate*β*(∑ p∈T, SU2WilsonAssembly.ScaleTwo.plaquetteAction p U))
      ∂SU2WilsonAssembly.ScaleTwo.fineLaw n β) ≤
      ∫ U, Real.exp (SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale*β*
        (∑ p∈T, SU2WilsonAssembly.ScaleTwo.plaquetteAction p U))
        ∂SU2WilsonAssembly.ScaleTwo.fineLaw n β := by
    apply MeasureTheory.integral_mono
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
    intro U
    apply Real.exp_le_exp.mpr
    have hS : 0≤∑ p∈T, SU2WilsonAssembly.ScaleTwo.plaquetteAction p U := by
      apply Finset.sum_nonneg
      intro p _
      simpa only [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply] using (potential_bounds _).1
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right sourceRate_le_wilsonSource (mul_nonneg hβ.le hS)
  exact hi.trans (SU2WilsonAssembly.ScaleTwo.FullSource.plaquette_set_source_le n hβ T)

lemma sourceRate_mul_upper : sourceRate*energyUpper≤localHistoryCoercivity 4/16 := by
  have h : sourceRate≤localHistoryCoercivity 4/(16*energyUpper) := min_le_right _ _
  have he : localHistoryCoercivity 4/(16*energyUpper)=
      (localHistoryCoercivity 4/16)/energyUpper := by ring
  rw [he] at h
  exact (le_div_iff₀ energyUpper_pos).mp h

/-- The actual complete nonlinear history still pays a positive Wilson
barrier after the chosen positive reference source is inserted. This is
an unnormalized energy comparison, not a partition-ratio theorem. -/
theorem history_source_reserve (n j : ℕ) (p : Field n × History n j) :
    (15/16:ℝ)*localHistoryCoercivity 4*SU2WilsonAssembly.ScaleTwo.totalAction n p.1≤
      historyAction n j 4 p-sourceRate*energy j univ p.1 := by
  have hH := historyAction_extensive_lower (by norm_num : (0:ℝ)<4) n j p
  have hE := mul_le_mul_of_nonneg_left (energy_upper n j p.1) sourceRate_pos.le
  have hS : 0≤SU2WilsonAssembly.ScaleTwo.totalAction n p.1 := by
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
    exact Finset.sum_nonneg (fun _ _ => (potential_bounds _).1)
  have hc := mul_le_mul_of_nonneg_right sourceRate_mul_upper hS
  nlinarith

theorem minimum_source_reserve (n j : ℕ) (V : Field n) :
    (15/16:ℝ)*localHistoryCoercivity 4*SU2WilsonAssembly.ScaleTwo.totalAction n V≤
      minimumAction n j 4 V-sourceRate*energy j univ V :=
  history_source_reserve n j (V,minimizer n j 4 V)

/-- The finite-temperature cost is relative to the aligned-kernel
baseline. Its physical probability law still has its own partition
normalizer, which this pointwise inequality does not estimate. -/
theorem absoluteCost_source_reserve (n j : ℕ) {β : ℝ} (hβ : 0<β) (V : Field n) :
    (15/16:ℝ)*localHistoryCoercivity 4*SU2WilsonAssembly.ScaleTwo.totalAction n V≤
      absoluteCost n j β 4 V/β-sourceRate*energy j univ V := by
  have h := absoluteCost_ge n j hβ (by norm_num : (0:ℝ)≤4) V
  exact (minimum_source_reserve n j V).trans (sub_le_sub_right h _)

lemma selected_energy_le (n j : ℕ) (T : Finset (Plaquette 4 n)) (U : Field n) :
    energy j T U≤energy j univ U := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
    (fun p _ _ => energyTerm_nonneg j U p)

/-- The same source rate works for every selected plaquette set; the
extensive classical barrier is still not a local normalized entropy bound. -/
theorem selected_absoluteCost_source_reserve (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (T : Finset (Plaquette 4 n)) (V : Field n) :
    (15/16:ℝ)*localHistoryCoercivity 4*SU2WilsonAssembly.ScaleTwo.totalAction n V≤
      absoluteCost n j β 4 V/β-sourceRate*energy j T V := by
  have h := mul_le_mul_of_nonneg_left (selected_energy_le n j T V) sourceRate_pos.le
  exact (absoluteCost_source_reserve n j hβ V).trans (sub_le_sub_left h _)

#print axioms energy_upper
#print axioms history_source_reserve
#print axioms absoluteCost_source_reserve
#print axioms selected_absoluteCost_source_reserve
#print axioms initial_source
#print axioms basedChord_response
#print axioms weighted_basedChord_response
#print axioms row_response
#print axioms energyTerm_eq_pairs
#print axioms pairTerm_response
#print axioms weighted_pair_response
#print axioms energyTerm_response
end Mettapedia.QuantumTheory.YangMills.WilsonKineticResponse
