/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonMatchedKernelForce

/-!
# The primitive Wilson force at a common tangent reference

The ordered right-translation force of one plaquette admits a global
quadratic remainder about any reference. Reversed links retain their
left-sided velocity and the repeated insertion at a moving slot is
included in the first variation of the force.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Finset
open scoped Classical Quaternion InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonPrimitiveForceComparison
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (Vector quaternion quaternion_mul norm_quaternion imaginary norm_imaginary
  imaginary_vectorL vectorL expChart expChart_zero realCLM realCLM_apply
  scalar_eq_quaternion_re norm_quaternion_sub_one_sq)
open SU2WilsonAveragedCurvature (product4 oriented norm_oriented norm_oriented_sub product4_oriented)
open WilsonActionTaylor (linear4 linear4_sub norm_linear4_le norm_product4_linear_error_le
  abs_re_le_quaternion_norm relativeScore relativeScore_re norm_relative_increment_error)
open WilsonMatchedKernelForce (tangentChord)
open StrongCouplingCrossing (holonomy)
open SU2WilsonBlockIntegration (potential)

/-- The derivative map on an already oriented letter. Reversing a right
translation inserts the negative generator on the left. -/
private def slotVelocity (i : Fin 4) (a q : ℍ) : ℍ :=
  if i.val < 2 then q*a else -(a*q)

private theorem slotVelocity_sub (i : Fin 4) (a q r : ℍ) :
    slotVelocity i a (q-r)=slotVelocity i a q-slotVelocity i a r := by
  unfold slotVelocity
  split
  · exact sub_mul q r a
  · rw [mul_sub]
    abel

private theorem slotVelocity_smul (i : Fin 4) (a q : ℍ) (r : ℝ) :
    slotVelocity i (r • a) q=r • slotVelocity i a q := by
  unfold slotVelocity
  split <;> simp [smul_neg]

private theorem norm_slotVelocity (i : Fin 4) (a q : ℍ) :
    ‖slotVelocity i a q‖=‖a‖*‖q‖ := by
  unfold slotVelocity
  split <;> simp [norm_mul,mul_comm]

private def insertVelocity (q : Fin 4 → ℍ) (i : Fin 4) (a : ℍ) : Fin 4 → ℍ :=
  Function.update q i (slotVelocity i a (q i))

/-- The ordered derivative of a holonomy under physical right motions. -/
def orderedRightRate (q a : Fin 4 → ℍ) : ℍ :=
  ∑ i, product4 (insertVelocity q i (a i))

/-- The first variation of the ordered rate. This includes the change of
the inserted derivative at the same slot as the displacement. -/
def orderedRightRateLinear (q t a : Fin 4 → ℍ) : ℍ :=
  ∑ i, linear4 (insertVelocity q i (a i)) (insertVelocity t i (a i))

private theorem orderedRightRate_eq_linear4 (q a : Fin 4 → ℍ) :
    orderedRightRate q a=linear4 q (fun i => slotVelocity i (a i) (q i)) := by
  simp [orderedRightRate,Fin.sum_univ_four,insertVelocity,linear4,product4,Function.update_apply]

private theorem product4_smul_insert (q : Fin 4 → ℍ) (i : Fin 4) (a : ℍ) (r : ℝ) :
    product4 (insertVelocity q i (r • a))=r • product4 (insertVelocity q i a) := by
  fin_cases i <;>
    simp [product4,insertVelocity,slotVelocity_smul]

private theorem linear4_smul_insert (q t : Fin 4 → ℍ) (i : Fin 4) (a : ℍ) (r : ℝ) :
    linear4 (insertVelocity q i (r • a)) (insertVelocity t i (r • a)) =
      r • linear4 (insertVelocity q i a) (insertVelocity t i a) := by
  fin_cases i <;>
    simp [linear4,insertVelocity,slotVelocity_smul,smul_add]

private theorem norm_product4_tangent_error_le (q w t : Fin 4 → ℍ)
    (hq : ∀ i,‖q i‖=1) (hw : ∀ i,‖w i‖=1)
    (ht : ∀ i,‖q i-w i-t i‖ ≤ (1/2:ℝ)*‖q i-w i‖^2) :
    ‖product4 q-product4 w-linear4 w t‖ ≤ 2*∑ i,‖q i-w i‖^2 := by
  have he : product4 q-product4 w-linear4 w t =
      (product4 q-product4 w-linear4 w (q-w)) + linear4 w ((q-w)-t) := by
    rw [linear4_sub w (q-w) t]
    abel
  rw [he]
  have ht' : ‖linear4 w ((q-w)-t)‖ ≤ (1/2:ℝ)*∑ i,‖q i-w i‖^2 := by
    refine (norm_linear4_le _ _ hw).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun i _ => ht i
  exact ((norm_add_le _ _).trans
    (add_le_add (norm_product4_linear_error_le q w hq hw) ht')).trans_eq (by ring)

private theorem norm_insert_error_le (q w t : Fin 4 → ℍ)
    (hq : ∀ i,‖q i‖=1) (hw : ∀ i,‖w i‖=1)
    (ht : ∀ i,‖q i-w i-t i‖ ≤ (1/2:ℝ)*‖q i-w i‖^2)
    (i : Fin 4) (a : ℍ) :
    ‖product4 (insertVelocity q i a)-product4 (insertVelocity w i a)-
      linear4 (insertVelocity w i a) (insertVelocity t i a)‖ ≤ ‖a‖*(2*∑ j,‖q j-w j‖^2) := by
  by_cases ha : a=0
  · have hp (z : Fin 4 → ℍ) : product4 (insertVelocity z i a)=0 := by
      fin_cases i <;> simp [ha,product4,insertVelocity,slotVelocity]
    have hl : linear4 (insertVelocity w i a) (insertVelocity t i a)=0 := by
      fin_cases i <;> simp [ha,linear4,insertVelocity,slotVelocity]
    rw [hp,hp,hl,ha]
    simp
  have ha₀ : 0<‖a‖ := norm_pos_iff.mpr ha
  let u := ‖a‖⁻¹ • a
  have hu : ‖u‖=1 := by
    simp only [u,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ha₀.le)]
    exact inv_mul_cancel₀ ha₀.ne'
  have hscale : ‖a‖ • u=a := by simp [u,smul_smul,mul_inv_cancel₀ ha₀.ne']
  have hunit (z : Fin 4 → ℍ) (hz : ∀ j,‖z j‖=1) (j : Fin 4) :
      ‖insertVelocity z i u j‖=1 := by
    by_cases hj : j=i
    · subst j
      simp [insertVelocity,norm_slotVelocity,hu,hz]
    · simpa [insertVelocity,hj] using hz j
  have hd (z z' : Fin 4 → ℍ) (j : Fin 4) :
      ‖insertVelocity z i u j-insertVelocity z' i u j‖=‖z j-z' j‖ := by
    by_cases hj : j=i
    · subst j
      simp [insertVelocity,←slotVelocity_sub,norm_slotVelocity,hu]
    · simp [insertVelocity,hj]
  have hdt (j : Fin 4) :
      ‖insertVelocity q i u j-insertVelocity w i u j-insertVelocity t i u j‖ =
        ‖q j-w j-t j‖ := by
    by_cases hj : j=i
    · subst j
      simp [insertVelocity,←slotVelocity_sub,norm_slotVelocity,hu]
    · simp [insertVelocity,hj]
  have h := norm_product4_tangent_error_le (insertVelocity q i u) (insertVelocity w i u)
    (insertVelocity t i u) (hunit q hq) (hunit w hw) (fun j => by rw [hd,hdt]; exact ht j)
  simp only [hd] at h
  have hp (z : Fin 4 → ℍ) := product4_smul_insert z i u ‖a‖
  have hl := linear4_smul_insert w t i u ‖a‖
  simp only [hscale] at hp hl
  rw [hp q,hp w,hl,←smul_sub,←smul_sub,norm_smul,Real.norm_of_nonneg (norm_nonneg a)]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg a)

/-- Four unit letters and their projected displacements give a force
error quadratic in the chords, with the sum of the four speeds. -/
theorem norm_orderedRightRate_error_le (q w t a : Fin 4 → ℍ)
    (hq : ∀ i,‖q i‖=1) (hw : ∀ i,‖w i‖=1)
    (ht : ∀ i,‖q i-w i-t i‖ ≤ (1/2:ℝ)*‖q i-w i‖^2) :
    ‖orderedRightRate q a-orderedRightRate w a-orderedRightRateLinear w t a‖ ≤
      2*(∑ i,‖a i‖)*(∑ j,‖q j-w j‖^2) := by
  unfold orderedRightRate orderedRightRateLinear
  rw [←sum_sub_distrib,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => norm_insert_error_le q w t hq hw ht i
    (a i)).trans_eq ?_)
  rw [←sum_mul]
  ring

private theorem hasDerivAt_product4 (f : ℝ → Fin 4 → ℍ) (z : Fin 4 → ℍ) (x : ℝ)
    (h : ∀ i,HasDerivAt (fun t => f t i) (z i) x) :
    HasDerivAt (fun t => product4 (f t)) (linear4 (f x) z) x := by
  refine ((((h 0).fun_mul (h 1)).fun_mul (h 2)).fun_mul (h 3)).congr_deriv ?_
  unfold linear4
  noncomm_ring

private theorem hasDerivAt_insertVelocity (f : ℝ → Fin 4 → ℍ) (z : Fin 4 → ℍ)
    (i : Fin 4) (a : ℍ) (x : ℝ) (h : ∀ j,HasDerivAt (fun t => f t j) (z j) x) :
    ∀ j,HasDerivAt (fun t => insertVelocity (f t) i a j) (insertVelocity z i a j) x := by
  intro j
  by_cases hj : j=i
  · subst j
    simp only [insertVelocity,Function.update_self]
    unfold slotVelocity
    split
    · exact (h i).mul_const a
    · exact ((h i).const_mul a).neg
  · simpa only [insertVelocity,Function.update_of_ne hj] using h j

private theorem hasDerivAt_orderedRightRate (f : ℝ → Fin 4 → ℍ) (z a : Fin 4 → ℍ)
    (x : ℝ) (h : ∀ j,HasDerivAt (fun t => f t j) (z j) x) :
    HasDerivAt (fun t => orderedRightRate (f t) a) (orderedRightRateLinear (f x) z a) x :=
  HasDerivAt.fun_sum (u := (univ : Finset (Fin 4))) (fun i _ =>
    hasDerivAt_product4 (fun t => insertVelocity (f t) i (a i))
      (insertVelocity z i (a i)) x (hasDerivAt_insertVelocity f z i (a i) x h))

/-- The directional derivative of the primitive plaquette potential. -/
def plaquetteRightForce (v : Fin 4 → SU2) (a : Fin 4 → Vector) : ℝ :=
  -(orderedRightRate (oriented (fun i => quaternion (v i))) (fun i => imaginary (a i))).re

/-- The linear force at the reference, evaluated on the same projected
link chords as the retained and incoming kernels. -/
def plaquetteForceLinear (v w : Fin 4 → SU2) (a : Fin 4 → Vector) : ℝ :=
  -(orderedRightRateLinear (oriented (fun i => quaternion (w i)))
    (oriented (fun i => tangentChord (v i) (w i))) (fun i => imaginary (a i))).re

private theorem hasDerivAt_rightHolonomy (v : Fin 4 → SU2) (a : Fin 4 → Vector) :
    HasDerivAt (fun t : ℝ => quaternion (holonomy (fun i => v i*expChart (t • a i))))
      (orderedRightRate (oriented (fun i => quaternion (v i))) (fun i => imaginary (a i))) 0 := by
  let f (t : ℝ) := oriented (fun i => quaternion (v i*expChart (t • a i)))
  let q := oriented (fun i => quaternion (v i))
  let z (i : Fin 4) := slotVelocity i (imaginary (a i)) (q i)
  have h₀ : f 0=q := by simp only [f,q,zero_smul,expChart_zero,mul_one]
  have hr (i : Fin 4) : HasDerivAt (fun t : ℝ => quaternion (v i*expChart (t • a i)))
      (quaternion (v i)*imaginary (a i)) 0 := by
    simpa only [quaternion_mul] using
      (SU2WilsonAveragedHessian.hasDerivAt_expChart (a i)).const_mul (quaternion (v i))
  have hd (i : Fin 4) : HasDerivAt (fun t => f t i) (z i) 0 := by
    fin_cases i
    · exact hr 0
    · exact hr 1
    · simpa [f,z,q,oriented,slotVelocity,star_mul,SU2WilsonAveragedHessian.imaginary_star,neg_mul]
        using (hr 2).star
    · simpa [f,z,q,oriented,slotVelocity,star_mul,SU2WilsonAveragedHessian.imaginary_star,neg_mul]
        using (hr 3).star
  have h := hasDerivAt_product4 f z 0 hd
  rw [h₀,←orderedRightRate_eq_linear4] at h
  simpa only [f,product4_oriented] using h

theorem hasDerivAt_plaquetteRightForce (v : Fin 4 → SU2) (a : Fin 4 → Vector) :
    HasDerivAt (fun t : ℝ => potential (holonomy (fun i => v i*expChart (t • a i))))
      (plaquetteRightForce v a) 0 := by
  have h := realCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_rightHolonomy v a)
  simpa only [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,realCLM_apply,
    Function.comp_apply,zero_sub,plaquetteRightForce] using (hasDerivAt_const (0:ℝ) (1:ℝ)).fun_sub h

/-- The bound holds for arbitrary reference curvature. The reference
force itself and the ordered derivative of that force both stay in the
comparison. -/
theorem plaquetteRightForce_error_le (v w : Fin 4 → SU2) (a : Fin 4 → Vector) :
    |plaquetteRightForce v a-plaquetteRightForce w a-plaquetteForceLinear v w a| ≤
      2*(∑ i,‖a i‖)*(∑ j,‖quaternion (v j)-quaternion (w j)‖^2) := by
  let q := oriented (fun i => quaternion (v i))
  let r := oriented (fun i => quaternion (w i))
  let d := oriented (fun i => tangentChord (v i) (w i))
  let b (i : Fin 4) := imaginary (a i)
  have hd (i : Fin 4) : ‖q i-r i-d i‖ ≤ (1/2:ℝ)*‖q i-r i‖^2 := by
    have he : q-r-d = oriented
        (((fun j => quaternion (v j))-(fun j => quaternion (w j)))-
          (fun j => tangentChord (v j) (w j))) := by
      rw [WilsonActionTaylor.oriented_sub,WilsonActionTaylor.oriented_sub]
    change ‖(q-r-d) i‖ ≤ _
    rw [he,norm_oriented]
    simp only [q,r, norm_oriented_sub,Pi.sub_apply]
    exact (norm_relative_increment_error (v i) (w i)).le
  have h := norm_orderedRightRate_error_le q r d b
    (fun i => (norm_oriented _ i).trans (norm_quaternion _))
    (fun i => (norm_oriented _ i).trans (norm_quaternion _)) hd
  have he : plaquetteRightForce v a-plaquetteRightForce w a-plaquetteForceLinear v w a =
      -(orderedRightRate q b-orderedRightRate r b-orderedRightRateLinear r d b).re := by
    simp only [plaquetteRightForce,plaquetteForceLinear,q,r,d,b,Quaternion.re_sub]
    ring
  rw [he,abs_neg]
  exact (abs_re_le_quaternion_norm _).trans (by simpa only [q,r,b,norm_oriented_sub,norm_imaginary] using h)


/-- The left exponential ray through the reference with velocity equal
to the projected ambient displacement of each physical link. -/
def relativeRay (v w : Fin 4 → SU2) (t : ℝ) : Fin 4 → SU2 :=
  fun i => expChart (t • vectorL (relativeScore (v i) (w i)))*w i

@[simp] theorem relativeRay_zero (v w : Fin 4 → SU2) : relativeRay v w 0=w := by
  funext i
  simp only [relativeRay,zero_smul,expChart_zero,one_mul]

private theorem hasDerivAt_oriented_relativeRay (v w : Fin 4 → SU2) (i : Fin 4) :
    HasDerivAt (fun t => oriented (fun j => quaternion (relativeRay v w t j)) i)
      (oriented (fun j => tangentChord (v j) (w j)) i) 0 := by
  have un (j : Fin 4) : HasDerivAt (fun t => quaternion (relativeRay v w t j))
      (tangentChord (v j) (w j)) 0 := by
    have hi : imaginary (vectorL (relativeScore (v j) (w j))) = relativeScore (v j) (w j) := by
      rw [imaginary_vectorL,←Quaternion.sub_re_self,relativeScore_re,Quaternion.coe_zero,sub_zero]
    simpa only [relativeRay,quaternion_mul,tangentChord,hi] using
      (SU2WilsonAveragedHessian.hasDerivAt_expChart (vectorL (relativeScore (v j) (w j)))).mul_const
        (quaternion (w j))
  fin_cases i
  · exact un 0
  · exact un 1
  · exact (un 2).star
  · exact (un 3).star

/-- The comparison term is the derivative of the actual force as the
base field moves along the projected tangent. The right direction of the
force stays fixed. -/
theorem hasDerivAt_plaquetteForceLinear (v w : Fin 4 → SU2) (a : Fin 4 → Vector) :
    HasDerivAt (fun t => plaquetteRightForce (relativeRay v w t) a) (plaquetteForceLinear v w a) 0 := by
  let f (t : ℝ) := oriented (fun j => quaternion (relativeRay v w t j))
  let b (i : Fin 4) := imaginary (a i)
  let d := oriented (fun j => tangentChord (v j) (w j))
  have hf : f 0=oriented (fun i => quaternion (w i)) := by simp only [f,relativeRay_zero]
  have h := hasDerivAt_orderedRightRate f d b 0 (hasDerivAt_oriented_relativeRay v w)
  rw [hf] at h
  simpa only [plaquetteRightForce,plaquetteForceLinear,f,d,b,Function.comp_apply,
    Pi.neg_def,realCLM_apply] using (realCLM.hasFDerivAt.comp_hasDerivAt 0 h).neg

/-- The real Wilson potential is half the squared holonomy chord.
The exact score can therefore also be expressed by the chord paired
with the holonomy velocity. -/
theorem plaquetteRightForce_eq_inner (v : Fin 4 → SU2) (a : Fin 4 → Vector) :
    plaquetteRightForce v a = ⟪quaternion (holonomy v)-1,
      orderedRightRate (oriented (fun i => quaternion (v i))) (fun i => imaginary (a i))⟫_ℝ := by
  let g (t : ℝ) := quaternion (holonomy (fun i => v i*expChart (t • a i)))-1
  have hd := (hasDerivAt_rightHolonomy v a).sub_const (1:ℍ)
  have h := (hd.inner ℝ hd).const_mul (1/2:ℝ)
  have he (t : ℝ) : (1/2:ℝ)*⟪g t,g t⟫_ℝ =
      potential (holonomy (fun i => v i*expChart (t • a i))) := by
    rw [real_inner_self_eq_norm_sq]
    unfold g
    rw [norm_quaternion_sub_one_sq]
    ring
  change HasDerivAt (fun t => (1/2:ℝ)*⟪g t,g t⟫_ℝ) _ 0 at h
  rw [funext he] at h
  have huniq := (hasDerivAt_plaquetteRightForce v a).unique h
  simp only [zero_smul,expChart_zero,mul_one] at huniq
  rw [huniq,real_inner_comm
    (orderedRightRate (oriented (fun i => quaternion (v i))) (fun i => imaginary (a i)))]
  ring

/-- At a curved reference the derivative of the holonomy velocity pairs
with the nonzero reference chord. When the reference holonomy is one,
that contact vanishes and the force is the kinetic pairing. -/
theorem plaquetteForceLinear_eq_pairings (v w : Fin 4 → SU2) (a : Fin 4 → Vector) :
    let q := oriented (fun i => quaternion (w i))
    let d := oriented (fun i => tangentChord (v i) (w i))
    let b := fun i => imaginary (a i)
    plaquetteForceLinear v w a =
      ⟪linear4 q d,orderedRightRate q b⟫_ℝ +
        ⟪quaternion (holonomy w)-1,orderedRightRateLinear q d b⟫_ℝ := by
  intro q d b
  let f (t : ℝ) := oriented (fun j => quaternion (relativeRay v w t j))
  have hf : f 0=q := by simp only [f,q,relativeRay_zero]
  have hq := hasDerivAt_product4 f d 0 (hasDerivAt_oriented_relativeRay v w)
  have hr := hasDerivAt_orderedRightRate f d b 0 (hasDerivAt_oriented_relativeRay v w)
  rw [hf] at hq hr
  have h := (hq.sub_const (1:ℍ)).inner ℝ hr
  have he (t : ℝ) : ⟪product4 (f t)-1,orderedRightRate (f t) b⟫_ℝ =
      plaquetteRightForce (relativeRay v w t) a := by
    rw [plaquetteRightForce_eq_inner]
    simp only [f,b,product4_oriented]
  change HasDerivAt (fun t => ⟪product4 (f t)-1,orderedRightRate (f t) b⟫_ℝ) _ 0 at h
  rw [funext he, hf] at h
  exact (hasDerivAt_plaquetteForceLinear v w a).unique (by
    simpa only [q,product4_oriented,add_comm] using h)

open StrongCouplingCrossing (Link Plaquette linkAt)
open SU2WilsonAveragedBlock (Field)
open WilsonDyadicGeometry (doubleIndex)
open WilsonCrossingContact (translateField)
open SU2WilsonAssembly.ScaleTwo (totalAction_apply)
open WilsonRegionalMinimum (wilsonPrefix)
open WilsonCrossingPrior (wilsonPrefix_zero_apply)

/-- At the identity the projected force pairs exactly the two Maxwell
curls in the Wilson quadratic normalization. -/
theorem plaquetteForceLinear_identity {n : ℕ} (Y : Field n) (a : Link 4 n → Vector)
    (p : Plaquette 4 n) :
    plaquetteForceLinear (fun i => Y (linkAt p i)) 1 (fun i => a (linkAt p i)) =
      ⟪WilsonMaxwellBlock.curl (fun e => vectorL (quaternion (Y e))) p,
        WilsonMaxwellBlock.curl a p⟫_ℝ := by
  let x (i : Fin 4) := vectorL (quaternion (Y (linkAt p i)))
  let b (i : Fin 4) := a (linkAt p i)
  have h : oriented (fun _ : Fin 4 => quaternion (1:SU2)) = 1 := by
    funext i
    fin_cases i <;> simp [oriented]
  have ht (i : Fin 4) : tangentChord (Y (linkAt p i)) 1 = imaginary (x i) := by
    simp [tangentChord,relativeScore,x]
  have hc (z : Link 4 n → Vector) :
      linear4 1 (oriented (fun i => imaginary (z (linkAt p i)))) =
        imaginary (WilsonMaxwellBlock.curl z p) := by
    simp [linear4,oriented,WilsonMaxwellBlock.curl,WilsonMaxwellBlock.curlAt,linkAt,
      SU2WilsonAveragedHessian.imaginary_star,map_add,sub_eq_add_neg]
  have hr : orderedRightRate 1 (fun i => imaginary (b i)) =
      imaginary (WilsonMaxwellBlock.curl a p) := by
    rw [orderedRightRate_eq_linear4,←hc a]
    congr 1
    funext i
    fin_cases i <;> simp [slotVelocity,oriented,b,SU2WilsonAveragedHessian.imaginary_star]
  have hpair := plaquetteForceLinear_eq_pairings
    (fun i => Y (linkAt p i)) (1:Fin 4 → SU2) b
  dsimp only [Pi.one_apply] at hpair
  rw [h,hr] at hpair
  simp only [ht,holonomy,Pi.one_apply,inv_one,mul_one,SU2WilsonCoordinates.quaternion_one,
    sub_self,inner_zero_left,add_zero] at hpair
  have hx := hc (fun e => vectorL (quaternion (Y e)))
  change linear4 1 (oriented (fun i => imaginary (x i))) = _ at hx
  rw [hpair,hx]
  exact (⟨imaginary,norm_imaginary⟩ : Vector →ₗᵢ[ℝ] ℍ).inner_map_map _ _

/-- The force of the primitive Wilson prefix with its original inverse
coupling and each positively oriented plaquette counted once. -/
theorem hasDerivAt_primitivePrefixForce {n : ℕ} (β : ℝ)
    (Y : Field (doubleIndex (doubleIndex n))) (c : Link 4 (doubleIndex (doubleIndex n)) → Vector) :
    HasDerivAt (fun t => -Real.log (wilsonPrefix n 0 β (translateField Y c t)))
      (β*∑ p : Plaquette 4 (doubleIndex (doubleIndex n)),
        plaquetteRightForce (fun i => Y (linkAt p i)) (fun i => c (linkAt p i))) 0 := by
  have hh := (HasDerivAt.fun_sum
    (u := (univ : Finset (Plaquette 4 (doubleIndex (doubleIndex n))))) fun p _ =>
    hasDerivAt_plaquetteRightForce (fun i => Y (linkAt p i)) (fun i => c (linkAt p i))).const_mul β
  have he (t : ℝ) : -Real.log (wilsonPrefix n 0 β (translateField Y c t)) =
      β*∑ p : Plaquette 4 (doubleIndex (doubleIndex n)),
        potential (holonomy (fun i => Y (linkAt p i)*expChart (t • c (linkAt p i)))) := by
    rw [wilsonPrefix_zero_apply,Real.log_exp,neg_mul,neg_neg,totalAction_apply]
    rfl
  rw [funext he]
  exact hh


open MeasureTheory
open WilsonBlockGauge (referenceLift)
open SU2WilsonAveragedRegional (rootSupport card_rootSupport_le)
open SU2WilsonAveragedRooted (rootedSection RootIndex continuous_rootedSection)
open SU2WilsonAveragedLines (olderField olderIndex olderField_fixedRootMap)
open SU2WilsonAveragedFixedRoot (fixedRootMap)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig)
open WilsonHistoryCollarConcentration (selectedPotential pinnedLaw pinnedLaw_probability
  pinned_curved_local_exponential_moment curvedNoiseSourceRate curvedNoiseSourceRate_pos curvedShellBudget)
open WilsonMatchedKernelForce (sum_chord_sq_rootedSection_le selectedPotential_map
  integral_sq_le_of_local_source)

attribute [local fun_prop] Quaternion.continuous_im Quaternion.continuous_re

private theorem continuous_insertVelocity (i : Fin 4) (a : ℍ) :
    Continuous (fun q : Fin 4 → ℍ => insertVelocity q i a) := by
  apply continuous_pi
  intro j
  by_cases hji : j=i
  · subst j
    simp only [insertVelocity,Function.update_self]
    unfold slotVelocity
    split
    · exact (continuous_apply i).mul continuous_const
    · exact (continuous_const.mul (continuous_apply i)).neg
  · simp only [insertVelocity,Function.update_of_ne hji]
    exact continuous_apply _

@[local fun_prop] private theorem continuous_orderedRightRate (a : Fin 4 → ℍ) :
    Continuous (fun q : Fin 4 → ℍ => orderedRightRate q a) := by
  unfold orderedRightRate
  apply continuous_finsetSum
  intro i _
  have h (j : Fin 4) := (continuous_apply j).comp (continuous_insertVelocity i (a i))
  have hp := (((h 0).mul (h 1)).mul (h 2)).mul (h 3)
  exact hp

@[local fun_prop] private theorem continuous_orderedRightRateLinear (q a : Fin 4 → ℍ) :
    Continuous (fun t : Fin 4 → ℍ => orderedRightRateLinear q t a) := by
  unfold orderedRightRateLinear
  apply continuous_finsetSum
  intro i _
  let w := insertVelocity q i (a i)
  have hc (j : Fin 4) : Continuous (fun _ : Fin 4 → ℍ => w j) := continuous_const
  have h (j : Fin 4) := (continuous_apply j).comp (continuous_insertVelocity i (a i))
  have h0 := (((h 0).mul (hc 1)).mul (hc 2)).mul (hc 3)
  have h1 := (((hc 0).mul (h 1)).mul (hc 2)).mul (hc 3)
  have h2 := (((hc 0).mul (hc 1)).mul (h 2)).mul (hc 3)
  have h3 := (((hc 0).mul (hc 1)).mul (hc 2)).mul (h 3)
  have hh := ((h0.add h1).add h2).add h3
  exact hh

@[local fun_prop] private theorem continuous_oriented :
    Continuous (oriented : (Fin 4 → ℍ) → Fin 4 → ℍ) := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [oriented] <;> fun_prop

private theorem continuous_plaquetteForceError (w : Fin 4 → SU2) (a : Fin 4 → Vector) :
    Continuous (fun v : Fin 4 → SU2 =>
      plaquetteRightForce v a-plaquetteRightForce w a-plaquetteForceLinear v w a) := by
  unfold plaquetteForceLinear
  have hR : Continuous (fun v : Fin 4 → SU2 => plaquetteRightForce v a) := by
    unfold plaquetteRightForce
    fun_prop
  have hL : Continuous (fun v : Fin 4 → SU2 => oriented (fun i => tangentChord (v i) (w i))) := by
    have hp (i : Fin 4) : Continuous (fun v : Fin 4 → SU2 => tangentChord (v i) (w i)) := by
      have hv : Continuous (fun v : Fin 4 → SU2 => v i * (w i)⁻¹) :=
        (continuous_apply i).mul continuous_const
      have h := (Quaternion.continuous_im.comp
        (SU2WilsonCoordinates.continuous_quaternion.comp hv)).mul_const (quaternion (w i))
      exact h
    exact continuous_oriented.comp (continuous_pi hp)
  exact (hR.sub continuous_const).sub
    (Quaternion.continuous_re.comp ((continuous_orderedRightRateLinear _ _).comp hL)).neg

/-- The local primitive force comparison needs a source on only the four
root coordinates of its plaquette, with fewer roots on tree links. -/
theorem primitiveForce_mean_sq_of_source {n : ℕ} {ι : Type*} [Fintype ι]
    (μ : Measure (ι → SU2)) [IsProbabilityMeasure μ] (e : RootIndex n ↪ ι)
    (R : Field n) (c : Link 4 (doubleIndex n) → Vector) (p : Plaquette 4 (doubleIndex n))
    {β τ H : ℝ} (hβ : 0 ≤ β) (hτ : 0 < τ) (hH : 0 ≤ H)
    (hsource : ∀ S : Finset ι,
      (∫ w,Real.exp (τ*selectedPotential S w) ∂μ) ≤ Real.exp (H*S.card)) :
    let Y (w : ι → SU2) := rootedSection n R (fun i => w (e i))
    let u (w : ι → SU2) (i : Fin 4) := Y w (linkAt p i)
    let v (i : Fin 4) := referenceLift R (linkAt p i)
    let a (i : Fin 4) := c (linkAt p i)
    (∫ w,(β*(plaquetteRightForce (u w) a-plaquetteRightForce v a-plaquetteForceLinear (u w) v a))^2 ∂μ) ≤
      (4*β*(∑ i : Fin 4,‖a i‖)/τ)^2*((8*H)^2+8) := by
  intro Y u v a
  let E := (univ : Finset (Fin 4)).map ⟨linkAt p,StrongCouplingCrossing.linkAt_injective p⟩
  let S := (E.biUnion (rootSupport n)).map e
  let f (w : ι → SU2) :=
    β*(plaquetteRightForce (u w) a-plaquetteRightForce v a-plaquetteForceLinear (u w) v a)
  let K := 4*β*(∑ i : Fin 4,‖a i‖)
  have hS : (S.card:ℝ) ≤ 4 := by
    have h := card_biUnion_le_card_mul E (rootSupport n) 1 (fun l _ => card_rootSupport_le n l)
    have hc : S.card ≤ 4 := by simpa only [S,E,card_map,card_univ,Fintype.card_fin,mul_one] using h
    exact_mod_cast hc
  have hcoord : Continuous (fun w : ι → SU2 => fun i : RootIndex n => w (e i)) :=
    continuous_pi fun i => continuous_apply (e i)
  have hY : Continuous Y := (continuous_rootedSection n R).comp hcoord
  have hu : Continuous u := continuous_pi fun i =>
    (continuous_apply (linkAt p i)).comp hY
  have hf : Continuous f := continuous_const.mul ((continuous_plaquetteForceError v a).comp hu)
  have hbound (w) : |f w| ≤ K*selectedPotential S w := by
    have ht : (∑ j,‖quaternion (u w j)-quaternion (v j)‖^2) ≤ 2*selectedPotential S w := by
      unfold S
      rw [selectedPotential_map]
      have h := sum_chord_sq_rootedSection_le R (fun i => w (e i)) E
      simpa only [E,sum_map,Function.Embedding.coeFn_mk] using h
    have hb := plaquetteRightForce_error_le (u w) v a
    calc
      _ ≤ β*(2*(∑ i,‖a i‖)*(∑ j,‖quaternion (u w j)-quaternion (v j)‖^2)) := by
        simp only [f,abs_mul,abs_of_nonneg hβ]
        exact mul_le_mul_of_nonneg_left hb hβ
      _ = (2*β*(∑ i,‖a i‖))*(∑ j,‖quaternion (u w j)-quaternion (v j)‖^2) := by ring
      _ ≤ (2*β*(∑ i,‖a i‖))*(2*selectedPotential S w) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by dsimp only [K]; ring
  have h := integral_sq_le_of_local_source μ S hH hτ hS f hf hbound (hsource S)
  rw [show 2*H*(4:ℝ) = 8*H by ring] at h
  exact h

/-- The original Wilson force under the exact two-kernel pinned law.
Its reference is the older lift of the same retained field used for
both kernel forces. All unpinned variables are integrated. -/
theorem pinned_curved_primitive_force_mean_sq (n : ℕ) {β uV uP : ℝ}
    (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP)
    (V : Field n) (hV : ∀ p,β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ≤ uV)
    (P : Finset (NoiseIndex n 1)) (z : NoiseConfig n 1)
    (hpin : ∀ i∈P,β*potential (z i) ≤ uP)
    (c : Link 4 (doubleIndex (doubleIndex n)) → Vector)
    (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
    let τ := β*curvedNoiseSourceRate 4 1
    let H := max 0 (2*curvedShellBudget 4 1 uV uP+1)
    let μ := pinnedLaw n 1 β 4 V P z
    let Y (w : NoiseConfig n 1) := olderField n 0 (fixedRootMap n 1 V w)
    let u (w : NoiseConfig n 1) (i : Fin 4) := Y w (linkAt p i)
    let v (i : Fin 4) := referenceLift (referenceLift V) (linkAt p i)
    let a (i : Fin 4) := c (linkAt p i)
    (∫ w,(β*(plaquetteRightForce (u w) a-plaquetteRightForce v a-plaquetteForceLinear (u w) v a))^2 ∂μ) ≤
      (4*β*(∑ i : Fin 4,‖a i‖)/τ)^2*((8*H)^2+8) := by
  intro τ H μ Y u v a
  let : IsProbabilityMeasure μ := pinnedLaw_probability n 1 β 4 V P z
  have hτ : 0 < τ := mul_pos hβ (curvedNoiseSourceRate_pos (by norm_num : (0:ℝ)<4) 1)
  have hH : 0 ≤ H := le_max_left _ _
  have hsource (S : Finset (NoiseIndex n 1)) :
      (∫ w,Real.exp (τ*selectedPotential S w) ∂μ) ≤ Real.exp (H*S.card) :=
    (pinned_curved_local_exponential_moment (by norm_num : (0:ℝ)<4) 1 hβ huV huP n V hV P z hpin
      S).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  simp only [u,Y,olderField_fixedRootMap]
  exact primitiveForce_mean_sq_of_source μ (olderIndex n 0) (referenceLift V) c p hβ.le hτ hH hsource


open scoped ENNReal

private theorem norm_continuous_toLp_two {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [CompactSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (f : C(Ω,ℝ)) :
    ‖ContinuousMap.toLp (E := ℝ) (2:ℝ≥0∞) μ ℝ f‖ = Real.sqrt (∫ w,(f w)^2 ∂μ) := by
  have hf : MemLp f 2 μ := ContinuousMap.memLp μ ℝ f
  rw [Lp.norm_def,eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℝ) μ f),
    hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  rw [ENNReal.toReal_ofReal (by positivity)]
  norm_num [Real.norm_eq_abs,Real.rpow_two,sq_abs,Real.sqrt_eq_rpow]

private theorem sqrt_integral_sq_sum_le {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [CompactSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {ι : Type*} [Fintype ι] (f : ι → C(Ω,ℝ)) :
    Real.sqrt (∫ w,(∑ i,f i w)^2 ∂μ) ≤ ∑ i,Real.sqrt (∫ w,(f i w)^2 ∂μ) := by
  let T := ContinuousMap.toLp (E := ℝ) (2:ℝ≥0∞) μ ℝ
  have h := norm_sum_le (univ : Finset ι) (fun i => T (f i))
  rw [←map_sum] at h
  simpa only [T,norm_continuous_toLp_two,ContinuousMap.sum_apply] using h

/-- The complete bare Wilson score can be compared in the same full
pinned measure with a volume-independent counting ℓ¹ cost. -/
theorem pinned_curved_primitive_sum_force_L2 (n : ℕ) {β uV uP : ℝ}
    (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP)
    (V : Field n) (hV : ∀ p,β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ≤ uV)
    (P : Finset (NoiseIndex n 1)) (z : NoiseConfig n 1)
    (hpin : ∀ i∈P,β*potential (z i) ≤ uP)
    (c : Link 4 (doubleIndex (doubleIndex n)) → Vector) :
    let σ := curvedNoiseSourceRate 4 1
    let H := max 0 (2*curvedShellBudget 4 1 uV uP+1)
    let μ := pinnedLaw n 1 β 4 V P z
    let Y (w : NoiseConfig n 1) := olderField n 0 (fixedRootMap n 1 V w)
    let Y₀ := referenceLift (referenceLift V)
    let F (p : Plaquette 4 (doubleIndex (doubleIndex n))) (w : NoiseConfig n 1) :=
      β*(plaquetteRightForce (fun i => Y w (linkAt p i)) (fun i => c (linkAt p i))-
        plaquetteRightForce (fun i => Y₀ (linkAt p i)) (fun i => c (linkAt p i))-
        plaquetteForceLinear (fun i => Y w (linkAt p i)) (fun i => Y₀ (linkAt p i)) (fun i => c (linkAt p i)))
    Real.sqrt (∫ w,(∑ p,F p w)^2 ∂μ) ≤ (256/σ)*Real.sqrt ((8*H)^2+8)*(∑ e,‖c e‖) := by
  intro σ H μ Y Y₀ F
  let : IsProbabilityMeasure μ := pinnedLaw_probability n 1 β 4 V P z
  have hσ : 0 < σ := curvedNoiseSourceRate_pos (by norm_num : (0:ℝ)<4) 1
  have hY (w : NoiseConfig n 1) : Y w =
      rootedSection (doubleIndex n) (referenceLift V) (fun i => w (olderIndex n 0 i)) :=
    olderField_fixedRootMap n V 0 w
  have hcoord : Continuous (fun w : NoiseConfig n 1 => fun i : RootIndex (doubleIndex n) =>
      w (olderIndex n 0 i)) := continuous_pi fun i => continuous_apply _
  have hcont : Continuous Y := by
    rw [funext hY]
    exact (continuous_rootedSection _ _).comp hcoord
  have hF (p : Plaquette 4 (doubleIndex (doubleIndex n))) : Continuous (F p) := by
    have hv : Continuous (fun w : NoiseConfig n 1 => fun i : Fin 4 => Y w (linkAt p i)) :=
      continuous_pi fun i => (continuous_apply (linkAt p i)).comp hcont
    exact continuous_const.mul ((continuous_plaquetteForceError
      (fun i => Y₀ (linkAt p i)) (fun i => c (linkAt p i))).comp hv)
  have hS (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
      Real.sqrt (∫ w,(F p w)^2 ∂μ) ≤
        (4/σ)*Real.sqrt ((8*H)^2+8)*(∑ i : Fin 4,‖c (linkAt p i)‖) := by
    have h := pinned_curved_primitive_force_mean_sq n hβ huV huP V hV P z hpin c p
    change (∫ w,(F p w)^2 ∂μ) ≤
      (4*β*(∑ i : Fin 4,‖c (linkAt p i)‖)/(β*σ))^2*((8*H)^2+8) at h
    have he : 4*β*(∑ i : Fin 4,‖c (linkAt p i)‖)/(β*σ) =
        (4/σ)*(∑ i : Fin 4,‖c (linkAt p i)‖) := by field_simp
    rw [he] at h
    exact (Real.sqrt_le_sqrt h).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]; ring)
  have hinc : (∑ p : Plaquette 4 (doubleIndex (doubleIndex n)),∑ i : Fin 4,‖c (linkAt p i)‖) ≤
      64 * ∑ e,‖c e‖ := by
    rw [sum_comm]
    have hb (i : Fin 4) := StrongCouplingCrossing.sum_linkAt_weight_le
      (fun e => ‖c e‖) (fun _ => norm_nonneg _) i
    exact (sum_le_sum (fun i _ => hb i)).trans_eq (by norm_num [sum_const,nsmul_eq_mul]; ring)
  calc
    _ ≤ ∑ p,Real.sqrt (∫ w,(F p w)^2 ∂μ) :=
      sqrt_integral_sq_sum_le μ (fun p => ⟨F p,hF p⟩)
    _ ≤ ∑ p,(4/σ)*Real.sqrt ((8*H)^2+8)*(∑ i : Fin 4,‖c (linkAt p i)‖) :=
      sum_le_sum fun p _ => hS p
    _ ≤ _ := by
      rw [←mul_sum]
      exact (mul_le_mul_of_nonneg_left hinc (by positivity)).trans_eq (by ring)

/-- The derivative of the actual normalized held weight with the
primitive Wilson prefix, written in its three local score families.
The radial forces retain both kernel normalizations. -/
theorem primitiveHeldForce_eq {n : ℕ} (β : ℝ) (V : Field n)
    (X : Field (doubleIndex n)) (Y : Field (doubleIndex (doubleIndex n)))
    (hX : WilsonBlockGauge.gaugeFix X=X) (hY : WilsonBlockGauge.gaugeFix Y=Y)
    (b : Link 4 (doubleIndex n) → Vector) (c : Link 4 (doubleIndex (doubleIndex n)) → Vector)
    (hb : ∀ e,WilsonBlockGauge.IsTree e → b e=0) (hc : ∀ e,WilsonBlockGauge.IsTree e → c e=0) :
    let s := 4*β
    deriv (fun t => -Real.log (WilsonCrossingContact.heldWeight s V (wilsonPrefix n 0 β)
      (translateField X b t,translateField Y c t))) 0 =
      β*(∑ p : Plaquette 4 (doubleIndex (doubleIndex n)),
        plaquetteRightForce (fun i => Y (linkAt p i)) (fun i => c (linkAt p i))) +
      (∑ e : Link 4 (doubleIndex n),(WilsonMatchedKernelForce.rootedForceCore s X Y b c e +
        WilsonMatchedKernelForce.rootedRadialForce s Y c e)) +
      (∑ l : Link 4 n,(WilsonMatchedKernelForce.rootedForceCore s V X 0 b l +
        WilsonMatchedKernelForce.rootedRadialForce s X b l)) := by
  intro s
  have h := (WilsonKernelForceRemainder.hasDerivAt_wilsonHeldForce 0 β V X b Y c).deriv
  have hzero (t : ℝ) : translateField V 0 t=V := by
    funext l
    simp only [translateField,Pi.zero_apply,smul_zero,expChart_zero,mul_one]
  have hin (l : Link 4 n) : WilsonKernelForceRemainder.rowForce s (fun _ : ℝ => V l)
      (fun t => SU2WilsonAveragedPaths.mean (translateField X b t) l) 0 =
        WilsonMatchedKernelForce.rootedForceCore s V X 0 b l +
          WilsonMatchedKernelForce.rootedRadialForce s X b l := by
    rw [show (fun _ : ℝ => V l) = (fun t => translateField V 0 t l) from
      funext (fun t => congrArg (fun W : Field n => W l) (hzero t).symm)]
    exact WilsonMatchedKernelForce.rowForce_translate_eq s V X hX 0 b hb l
  rw [h,(hasDerivAt_primitivePrefixForce β Y c).deriv]
  have ho := sum_congr (rfl : (univ : Finset (Link 4 (doubleIndex n))) = univ)
    (fun e _ => WilsonMatchedKernelForce.rowForce_translate_eq (4*β) X Y hY b c hc e)
  have hi := sum_congr (rfl : (univ : Finset (Link 4 n)) = univ) (fun l _ => hin l)
  rw [ho]
  exact congrArg (fun r : ℝ => β*(∑ p : Plaquette 4 (doubleIndex (doubleIndex n)),
    plaquetteRightForce (fun i => Y (linkAt p i)) (fun i => c (linkAt p i))) +
    (∑ e : Link 4 (doubleIndex n),(WilsonMatchedKernelForce.rootedForceCore s X Y b c e +
      WilsonMatchedKernelForce.rootedRadialForce s Y c e)) + r) hi

end Mettapedia.QuantumTheory.YangMills.WilsonPrimitiveForceComparison
