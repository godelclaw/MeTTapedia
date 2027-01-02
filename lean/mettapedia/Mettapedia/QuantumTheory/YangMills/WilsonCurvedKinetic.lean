/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonFlatKineticBounds
import Mettapedia.QuantumTheory.YangMills.WilsonCurvedHistoryHessian
/-!
# Curved holonomy derivatives and the covariant row form

For every twice differentiable SU(2) link curve, the true plaquette left
jet differs from the covariant curl by an explicit holonomy commutator.
At plaquette chord at most theta, its squared error is bounded by
8*theta^2 times the sum of the four link-jet squared norms. A direct
comparison of the squared jets retains the full leading coefficient:

  abs(curvatureJet - fieldEnergy) <= 96*theta*countingMass.

The constant uses exact four-dimensional link incidence. The earlier
half-coefficient bound with a quadratic curvature debit remains available.

For the actual rooted variation, this bounds its positive Wilson tangent
squares below by the covariant curl energy minus 96*theta times root
mass. No flatness or global closeness to a flat field is assumed.

At one integration the existing real row operator keeps the true rooted
path-mean derivative at every background. Its curl row is the covariant
curl, so the preceding comparison controls the difference from the true
joint derivative squares. The full coefficient-four row norm is bounded
above by the actual positive joint form plus the linear curvature debit
whenever the kernel coefficient is at least four.

These are local derivative and row-form estimates. They do not identify
the curved row Schur minimum with the frozen nonlinear kinetic/winding
reference, or establish a generated-law reserve or full-Haar comparison.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open Finset Filter Set
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurvedKinetic
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedBlock SU2WilsonAveragedPaths SU2WilsonAveragedHessian
open WilsonFlatKineticComparison WilsonFlatKineticElimination WilsonBlockGauge WilsonDyadicGeometry
open SU2WilsonAveragedRooted SU2WilsonAveragedFixedRoot

lemma norm_adjoint_sub (g : SU2) (q : ℍ) :
    ‖adjointAction g q-q‖≤2*‖quaternion g-1‖*‖q‖ := by
  have he : adjointAction g q-q=(quaternion g-1)*q*star (quaternion g)+q*(star (quaternion g)-1) := by
    unfold adjointAction
    noncomm_ring
  have hs : ‖star (quaternion g)-1‖=‖quaternion g-1‖ := by
    simpa only [star_sub, star_one] using norm_star (quaternion g - 1)
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul,hs,norm_star,norm_quaternion,mul_one]
  nlinarith

lemma leftJet_holonomy_curved {n : ℕ} (U : ℝ→Field n)
    (hU : ∀e,ContDiffAt ℝ 2 (fun t=>quaternion (U t e)) 0) (p : Plaquette 4 n) :
    leftJet (fun t=>holonomy (fun i=>U t (linkAt p i)))-
      fieldCurl (U 0) (fun e=>leftJet (fun t=>U t e)) p=
        (leftJet (fun t=>U t (linkAt p 3))+
          adjointAction (U 0 (linkAt p 3)) (leftJet (fun t=>U t (linkAt p 2))))-
        adjointAction (holonomy (fun i=>U 0 (linkAt p i)))
          (leftJet (fun t=>U t (linkAt p 3))+
            adjointAction (U 0 (linkAt p 3)) (leftJet (fun t=>U t (linkAt p 2)))) := by
  let H (t : ℝ) := holonomy (fun i=>U t (linkAt p i))
  have hH := contDiffAt_holonomy U hU p
  have hH3 : ContDiffAt ℝ 2 (fun t=>quaternion (H t*U t (linkAt p 3))) 0 := by
    simpa only [quaternion_mul] using hH.mul (hU (linkAt p 3))
  have heq : (fun t=>(H t*U t (linkAt p 3))*U t (linkAt p 2))=
      (fun t=>U t (linkAt p 0)*U t (linkAt p 1)) := by
    funext t
    dsimp [H,holonomy]
    group
  have hj := congrArg leftJet heq
  rw [leftJet_mul _ _ hH3 (hU (linkAt p 2)),
    leftJet_mul _ _ hH (hU (linkAt p 3)),
    leftJet_mul _ _ (hU (linkAt p 0)) (hU (linkAt p 1))] at hj
  have hh : leftJet H=leftJet (fun t=>U t (linkAt p 0))+
      adjointAction (U 0 (linkAt p 0)) (leftJet (fun t=>U t (linkAt p 1)))-
      (adjointAction (H 0) (leftJet (fun t=>U t (linkAt p 3)))+
        adjointAction (H 0*U 0 (linkAt p 3)) (leftJet (fun t=>U t (linkAt p 2)))) := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [add_assoc] using hj
  change leftJet H-_= _
  rw [hh]
  simp only [fieldCurl,adjointAction_add,adjointAction_mul,H]
  abel

lemma holonomy_curl_error {n : ℕ} (U : ℝ→Field n)
    (hU : ∀e,ContDiffAt ℝ 2 (fun t=>quaternion (U t e)) 0) (p : Plaquette 4 n) :
    ‖leftJet (fun t=>holonomy (fun i=>U t (linkAt p i)))-
      fieldCurl (U 0) (fun e=>leftJet (fun t=>U t e)) p‖≤
        2*‖quaternion (holonomy (fun i=>U 0 (linkAt p i)))-1‖*
          (‖leftJet (fun t=>U t (linkAt p 3))‖+‖leftJet (fun t=>U t (linkAt p 2))‖) := by
  rw [leftJet_holonomy_curved U hU p,norm_sub_rev]
  exact (norm_adjoint_sub _ _).trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans_eq (by rw [norm_adjointAction])) (by positivity))

lemma norm_add_square (u v : ℍ) : ‖u+v‖^2≤2*(‖u‖^2+‖v‖^2) := by
  have h := norm_sum_sq_le_card_mul_sum_norm_sq (univ : Finset (Fin 2))
    (fun i=>(![u,v] : Fin 2→ℍ) i)
  simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    card_univ,Fintype.card_fin,Nat.cast_ofNat] using h

lemma holonomy_curl_error_sq {n : ℕ} (U : ℝ→Field n)
    (hU : ∀e,ContDiffAt ℝ 2 (fun t=>quaternion (U t e)) 0) {θ : ℝ} (hθ : 0≤θ)
    (hcurv : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>U 0 (linkAt p i)))-1‖≤θ)
    (p : Plaquette 4 n) :
    ‖leftJet (fun t=>holonomy (fun i=>U t (linkAt p i)))-
      fieldCurl (U 0) (fun e=>leftJet (fun t=>U t e)) p‖^2≤
        8*θ^2*∑i : Fin 4,‖leftJet (fun t=>U t (linkAt p i))‖^2 := by
  have he := (holonomy_curl_error U hU p).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcurv p) (by norm_num)) (by positivity))
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr he
  have hsum : (‖leftJet (fun t=>U t (linkAt p 3))‖+
      ‖leftJet (fun t=>U t (linkAt p 2))‖)^2≤
        2*∑i : Fin 4,‖leftJet (fun t=>U t (linkAt p i))‖^2 := by
    rw [Fin.sum_univ_four]
    nlinarith only [sq_nonneg (‖leftJet (fun t=>U t (linkAt p 3))‖-
      ‖leftJet (fun t=>U t (linkAt p 2))‖),sq_nonneg ‖leftJet (fun t=>U t (linkAt p 0))‖,
      sq_nonneg ‖leftJet (fun t=>U t (linkAt p 1))‖]
  have hh := mul_le_mul_of_nonneg_left hsum (show 0≤4*θ^2 by positivity)
  nlinarith only [hs,hh]

lemma fieldEnergy_le_curvatureJet {n : ℕ} (U : ℝ→Field n)
    (hU : ∀e,ContDiffAt ℝ 2 (fun t=>quaternion (U t e)) 0) {θ : ℝ} (hθ : 0≤θ)
    (hcurv : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>U 0 (linkAt p i)))-1‖≤θ) :
    fieldEnergy (U 0) (fun e=>leftJet (fun t=>U t e))≤
      2*curvatureJet U+96*θ^2*countingMass (fun e=>leftJet (fun t=>U t e)) := by
  have hp (p : Plaquette 4 n) :
      ‖fieldCurl (U 0) (fun e=>leftJet (fun t=>U t e)) p‖^2≤
        2*‖deriv (fun t=>quaternion (holonomy (fun i=>U t (linkAt p i)))) 0‖^2+
          16*θ^2*∑i : Fin 4,‖leftJet (fun t=>U t (linkAt p i))‖^2 := by
    have he := holonomy_curl_error_sq U hU hθ hcurv p
    have hn := norm_add_square
      (leftJet (fun t=>holonomy (fun i=>U t (linkAt p i))))
      (fieldCurl (U 0) (fun e=>leftJet (fun t=>U t e)) p-
        leftJet (fun t=>holonomy (fun i=>U t (linkAt p i))))
    rw [add_sub_cancel,norm_sub_rev] at hn
    have hnorm : ‖leftJet (fun t=>holonomy (fun i=>U t (linkAt p i)))‖=
        ‖deriv (fun t=>quaternion (holonomy (fun i=>U t (linkAt p i)))) 0‖ := by
      simp only [leftJet,norm_mul,norm_star,norm_quaternion,mul_one]
    rw [hnorm] at hn
    nlinarith only [he,hn]
  have h := sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n)))=>hp p)
  simp only [sum_add_distrib,←mul_sum] at h
  rw [SU2WilsonAveragedCurvature.sum_linkAt_total (fun e=>‖leftJet (fun t=>U t e)‖^2)] at h
  change fieldEnergy (U 0) (fun e=>leftJet (fun t=>U t e))≤2*curvatureJet U+16*θ^2*(6*countingMass (fun e=>leftJet (fun t=>U t e))) at h
  nlinarith only [h]


lemma root_curvatureJet_lower (n : ℕ) (V : Field n) (X : Tangent n)
    {θ : ℝ} (hθ : 0≤θ)
    (hcurv : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ) :
    (1/2:ℝ)*fieldEnergy (referenceLift V) (rootJet n X)-
      48*θ^2*SU2HaarLaplace.coordinateMass X≤
        curvatureJet (fun t : ℝ=>rootedChart n V (t • X)) := by
  have hh (e : Link 4 (doubleIndex n)) :
      leftJet (fun t : ℝ=>rootedChart n V (t • X) e)=rootJet n X e := by
    simpa only [rootVariation_eq] using leftJet_leftVariation (referenceLift V)
      (rootJet n X) (rootJet_re_zero n X) e
  have h := fieldEnergy_le_curvatureJet (fun t : ℝ=>rootedChart n V (t • X))
    (fun e=>(contDiff_finest_fixedRay n 0 V X e).contDiffAt) hθ
    (fun p=>by simpa only [zero_smul,rootedChart_zero] using
      WilsonConditionalKinetic.fine_reference_chord V hθ hcurv p)
  simp only [zero_smul,rootedChart_zero,hh,rootJet_mass] at h
  nlinarith only [h]

/-- The one-step covariant row model retains the actual rooted block derivative
at arbitrary retained fields; only its curl row needs a curvature comparison. -/
lemma row_zero_norm_sq (n : ℕ) {α : ℝ} (hα : 0≤α) (V : Field n)
    (B : Link 4 n→Vector) (X : Tangent n) :
    ‖rowL n 0 α V (B,X)‖^2=fieldEnergy (referenceLift V) (rootJet n X)+
      α*countingMass ((fun l=>imaginary (B l))-rootBlockL n V X) := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type]
  change (∑p,‖fieldCurl (referenceLift V) (rootJet n X) p‖^2)+
    (∑l,‖Real.sqrt α • (imaginary (B l)-rootBlockL n V X l)‖^2)=_
  simp only [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt hα,←mul_sum]
  rfl

lemma half_row_le_joint_gram (n : ℕ) {α : ℝ} (hα : 4≤α) (V : Field n)
    (B : Link 4 n→Vector) (X : Tangent n) {θ : ℝ} (hθ : 0≤θ)
    (hcurv : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ) :
    (1/2:ℝ)*‖rowL n 0 4 V (B,X)‖^2-
      48*θ^2*SU2HaarLaplace.coordinateMass X≤
        curvatureJet (fun t : ℝ=>rootedChart n V (t • X))+
          α*countingMass ((fun l=>imaginary (B l))-rootBlockL n V X) := by
  rw [row_zero_norm_sq n (by norm_num : (0:ℝ)≤4)]
  have h := root_curvatureJet_lower n V X hθ hcurv
  have hn := countingMass_nonneg ((fun l=>imaginary (B l))-rootBlockL n V X)
  nlinarith only [h,hn,hα]

lemma leftJet_holonomy_ordered {n : ℕ} (U : ℝ→Field n)
    (hU : ∀e,ContDiffAt ℝ 2 (fun t=>quaternion (U t e)) 0) (p : Plaquette 4 n) :
    leftJet (fun t=>holonomy (fun i=>U t (linkAt p i)))=
      leftJet (fun t=>U t (linkAt p 0))+
      adjointAction (U 0 (linkAt p 0)) (leftJet (fun t=>U t (linkAt p 1)))-
      adjointAction (holonomy (fun i=>U 0 (linkAt p i)))
        (leftJet (fun t=>U t (linkAt p 3))+
          adjointAction (U 0 (linkAt p 3)) (leftJet (fun t=>U t (linkAt p 2)))) := by
  have h := leftJet_holonomy_curved U hU p
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  unfold fieldCurl
  abel

lemma fieldCurl_norm_le {n : ℕ} (V : Field n) (A : Link 4 n→ℍ) (p : Plaquette 4 n) :
    ‖fieldCurl V A p‖≤∑i : Fin 4,‖A (linkAt p i)‖ := by
  unfold fieldCurl
  have h1 := norm_add_le (A (linkAt p 0)) (adjointAction (V (linkAt p 0)) (A (linkAt p 1)))
  have h2 := norm_sub_le (A (linkAt p 0)+adjointAction (V (linkAt p 0)) (A (linkAt p 1)))
    (adjointAction (V (linkAt p 3)) (A (linkAt p 2)))
  have h3 := norm_sub_le (A (linkAt p 0)+adjointAction (V (linkAt p 0)) (A (linkAt p 1))-
    adjointAction (V (linkAt p 3)) (A (linkAt p 2))) (A (linkAt p 3))
  simp only [norm_adjointAction] at h1 h2 h3
  rw [Fin.sum_univ_four]
  linarith only [h1,h2,h3]

lemma leftJet_holonomy_norm_le {n : ℕ} (U : ℝ→Field n)
    (hU : ∀e,ContDiffAt ℝ 2 (fun t=>quaternion (U t e)) 0) (p : Plaquette 4 n) :
    ‖leftJet (fun t=>holonomy (fun i=>U t (linkAt p i)))‖≤
      ∑i : Fin 4,‖leftJet (fun t=>U t (linkAt p i))‖ := by
  rw [leftJet_holonomy_ordered U hU p]
  calc
    _≤‖leftJet (fun t=>U t (linkAt p 0))+adjointAction (U 0 (linkAt p 0))
        (leftJet (fun t=>U t (linkAt p 1)))‖+
      ‖adjointAction (holonomy (fun i=>U 0 (linkAt p i)))
        (leftJet (fun t=>U t (linkAt p 3))+adjointAction (U 0 (linkAt p 3))
          (leftJet (fun t=>U t (linkAt p 2))))‖ := norm_sub_le _ _
    _≤_ := by
      simp only [norm_adjointAction,Fin.sum_univ_four]
      have h1 := norm_add_le (leftJet (fun t=>U t (linkAt p 0)))
        (adjointAction (U 0 (linkAt p 0)) (leftJet (fun t=>U t (linkAt p 1))))
      have h2 := norm_add_le (leftJet (fun t=>U t (linkAt p 3)))
        (adjointAction (U 0 (linkAt p 3)) (leftJet (fun t=>U t (linkAt p 2))))
      simp only [norm_adjointAction] at h1 h2
      linarith

lemma holonomy_curl_square_difference {n : ℕ} (U : ℝ→Field n)
    (hU : ∀e,ContDiffAt ℝ 2 (fun t=>quaternion (U t e)) 0) {θ : ℝ} (hθ : 0≤θ)
    (hcurv : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>U 0 (linkAt p i)))-1‖≤θ)
    (p : Plaquette 4 n) :
    |‖leftJet (fun t=>holonomy (fun i=>U t (linkAt p i)))‖^2-
      ‖fieldCurl (U 0) (fun e=>leftJet (fun t=>U t e)) p‖^2|≤
        16*θ*(∑i : Fin 4,‖leftJet (fun t=>U t (linkAt p i))‖^2) := by
  let a (i : Fin 4) := ‖leftJet (fun t=>U t (linkAt p i))‖
  have ha : 0≤∑i,a i := sum_nonneg (fun _ _=>norm_nonneg _)
  have hs : a 3+a 2≤∑i,a i := by
    rw [Fin.sum_univ_four]
    dsimp [a]
    nlinarith only [norm_nonneg (leftJet (fun t=>U t (linkAt p 0))),norm_nonneg (leftJet (fun t=>U t (linkAt p 1)))]
  have hd := (holonomy_curl_error U hU p).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hcurv p) (by norm_num)) hs
      (by positivity) (by positivity))
  have hu := add_le_add (leftJet_holonomy_norm_le U hU p)
    (fieldCurl_norm_le (U 0) (fun e=>leftJet (fun t=>U t e)) p)
  have he (x y : ℍ) : |‖x‖^2-‖y‖^2|≤(‖x‖+‖y‖)*‖x-y‖ := by
    rw [show ‖x‖^2-‖y‖^2=(‖x‖+‖y‖)*(‖x‖-‖y‖) by ring,abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by positivity)
  have he := he
    (leftJet (fun t=>holonomy (fun i=>U t (linkAt p i))))
    (fieldCurl (U 0) (fun e=>leftJet (fun t=>U t e)) p)
  have hm := mul_le_mul hu hd (norm_nonneg _) (by positivity)
  have hsq := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 4)) (fun _ : Fin 4=>(1:ℝ)) a
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsq
  norm_num only [Nat.cast_ofNat] at hsq
  have hmul := mul_le_mul_of_nonneg_left hsq (show 0≤4*θ by positivity)
  dsimp only [a] at hm hmul
  nlinarith only [he,hm,hmul]

/-- Direct comparison retains coefficient one and pays only local curvature. -/
lemma curvatureJet_sub_fieldEnergy_bound {n : ℕ} (U : ℝ→Field n)
    (hU : ∀e,ContDiffAt ℝ 2 (fun t=>quaternion (U t e)) 0) {θ : ℝ} (hθ : 0≤θ)
    (hcurv : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>U 0 (linkAt p i)))-1‖≤θ) :
    |curvatureJet U-fieldEnergy (U 0) (fun e=>leftJet (fun t=>U t e))|≤
      96*θ*countingMass (fun e=>leftJet (fun t=>U t e)) := by
  have hnorm (p : Plaquette 4 n) :
      ‖deriv (fun t=>quaternion (holonomy (fun i=>U t (linkAt p i)))) 0‖=
      ‖leftJet (fun t=>holonomy (fun i=>U t (linkAt p i)))‖ := by
    simp only [leftJet,norm_mul,norm_star,norm_quaternion,mul_one]
  unfold curvatureJet fieldEnergy
  simp_rw [hnorm,←sum_sub_distrib]
  calc
    _≤∑p : Plaquette 4 n,|‖leftJet (fun t=>holonomy (fun i=>U t (linkAt p i)))‖^2-
        ‖fieldCurl (U 0) (fun e=>leftJet (fun t=>U t e)) p‖^2| := abs_sum_le_sum_abs _ _
    _≤∑p : Plaquette 4 n,16*θ*(∑i : Fin 4,‖leftJet (fun t=>U t (linkAt p i))‖^2) :=
      sum_le_sum (fun p _=>holonomy_curl_square_difference U hU hθ hcurv p)
    _=_ := by
      rw [←mul_sum,SU2WilsonAveragedCurvature.sum_linkAt_total (fun e=>‖leftJet (fun t=>U t e)‖^2)]
      unfold countingMass
      ring

lemma rooted_curvatureJet_sub_fieldEnergy_bound (n : ℕ) (V : Field n) (X : Tangent n)
    {θ : ℝ} (hθ : 0≤θ)
    (hcurv : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ) :
    |curvatureJet (fun t : ℝ=>rootedChart n V (t • X))-
      fieldEnergy (referenceLift V) (rootJet n X)|≤96*θ*SU2HaarLaplace.coordinateMass X := by
  have hh (e : Link 4 (doubleIndex n)) :
      leftJet (fun t : ℝ=>rootedChart n V (t • X) e)=rootJet n X e := by
    simpa only [rootVariation_eq] using leftJet_leftVariation (referenceLift V)
      (rootJet n X) (rootJet_re_zero n X) e
  have h := curvatureJet_sub_fieldEnergy_bound (fun t : ℝ=>rootedChart n V (t • X))
    (fun e=>(contDiff_finest_fixedRay n 0 V X e).contDiffAt) hθ
    (fun p=>by simpa only [zero_smul,rootedChart_zero] using
      WilsonConditionalKinetic.fine_reference_chord V hθ hcurv p)
  simpa only [zero_smul,rootedChart_zero,hh,rootJet_mass] using h

lemma row_le_joint_gram (n : ℕ) {α : ℝ} (hα : 4≤α) (V : Field n)
    (B : Link 4 n→Vector) (X : Tangent n) {θ : ℝ} (hθ : 0≤θ)
    (hcurv : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ) :
    ‖rowL n 0 4 V (B,X)‖^2-96*θ*SU2HaarLaplace.coordinateMass X≤
      curvatureJet (fun t : ℝ=>rootedChart n V (t • X))+
        α*countingMass ((fun l=>imaginary (B l))-rootBlockL n V X) := by
  rw [row_zero_norm_sq n (by norm_num : (0:ℝ)≤4)]
  have h := (abs_le.mp (rooted_curvatureJet_sub_fieldEnergy_bound n V X hθ hcurv)).1
  have hn := countingMass_nonneg ((fun l=>imaginary (B l))-rootBlockL n V X)
  nlinarith only [h,hn,hα]

end Mettapedia.QuantumTheory.YangMills.WilsonCurvedKinetic
