/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonActionTaylor

/-!
# Global Wilson action comparison at curved backgrounds

Extend the ordered relative-factor calculus of `WilsonActionTaylor`. The
fluctuating links range over the entire group. If the background plaquette
chord is at most theta, the exact action difference minus its first Wilson
response differs from the positive relative-plaquette action by at most
`2*theta` times the four relative chord squares. Incidence six gives the
volume-independent lattice coefficient `12*theta`.

The first response uses the actual pure relative score
`im(quaternion(V*W^-1))`; this score is not a logarithm. Its identification
with the existing left-link Wilson force includes both reversed links.
Keeping the signed ordered cubic gives the lattice remainder

  12*theta*sum chord^2 + 216*sum chord^4.

At theta=p/sqrt(beta), thermal normalization gives coefficients
`12*p/sqrt(beta)` and `216/beta` against normalized second and fourth
moments. Every background and group fluctuation is allowed in the
plaquette identities; the displayed curvature hypothesis is retained in
the lattice estimates. The linear sum is not asserted to be affine in
logarithmic coordinates.

These estimates concern the Wilson action. The normalized block kernel,
Haar contacts, generated interactions and actual regional partition
functions still require their own comparison. No conditional center,
full-Haar bad-region price or signed reserve is inferred from this term.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Finset
open scoped Classical Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonActionTaylor
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedPaths SU2WilsonAveragedCurvature SU2WilsonAveragedDissipation
open WilsonCovariantEnergy

/-- Global unit-quaternion product error after its pure first increments. -/
lemma product4_im_remainder (w : Fin 4→SU2) :
    ‖product4 (fun i=>quaternion (w i))-1-(∑i,(quaternion (w i)).im)‖≤
      2*∑i,‖quaternion (w i)-1‖^2 := by
  let q : Fin 4→ℍ:=fun i=>quaternion (w i)
  let I : Fin 4→ℍ:=fun _=>1
  let a : Fin 4→ℍ:=fun i=>(q i).im
  have h₁:=norm_product4_linear_error_le q I (fun _=>norm_quaternion _) (fun _=>norm_one)
  have h₂:=norm_linear4_le I (q-I-a) (fun _=>norm_one)
  have he (i : Fin 4) : ‖(q-I-a) i‖=(1/2:ℝ)*‖q i-1‖^2:=norm_unit_normal_error (w i)
  simp only [he,←mul_sum] at h₂
  have hi : product4 I=1:=by simp [product4,I]
  have hl (h : Fin 4→ℍ) : linear4 I h=∑i,h i:=by simp [linear4,I,Fin.sum_univ_four]
  rw [hi,hl] at h₁
  rw [hl] at h₂
  have hx : product4 q-1-(∑i,a i)=
    (product4 q-1-(∑i,(q-I) i))+(∑i,(q-I-a) i) := by
    simp only [Pi.sub_apply,sum_sub_distrib]
    abel
  rw [show (∑i,(quaternion (w i)).im)=∑i,a i from rfl,hx]
  have ht:=norm_add_le (product4 q-1-(∑i,(q-I) i)) (∑i,(q-I-a) i)
  change _≤2*(∑i,‖q i-1‖^2)
  change ‖product4 q-1-(∑i,(q-I) i)‖≤(3/2:ℝ)*(∑i,‖q i-1‖^2) at h₁
  linarith only [ht,h₁,h₂]

lemma product4_curved_remainder (w : Fin 4→SU2) (h : SU2) :
    |potential (w 0*w 1*w 2*w 3*h)-potential h-
      potential (w 0*w 1*w 2*w 3)+((∑i,(quaternion (w i)).im)*quaternion h).re|≤
      2*‖quaternion h-1‖*(∑i,‖quaternion (w i)-1‖^2) := by
  let P : ℍ:=product4 (fun i=>quaternion (w i))
  let A : ℍ:=∑i,(quaternion (w i)).im
  let R : ℍ:=P-1-A
  have hA : A.re=0:=by simp [A,Fin.sum_univ_four]
  have he : potential (w 0*w 1*w 2*w 3*h)-potential h-
      potential (w 0*w 1*w 2*w 3)+(A*quaternion h).re= -(R*(quaternion h-1)).re := by
    simp only [Thermal.potential_eq,scalar_eq_quaternion_re,quaternion_mul]
    change _= -((P-1-A)*(quaternion h-1)).re
    simp only [sub_mul,mul_sub,mul_one,one_mul,Quaternion.re_sub,Quaternion.re_one,hA]
    simp only [P,product4]
    ring
  rw [he,abs_neg]
  apply (abs_re_le_quaternion_norm _).trans
  rw [norm_mul]
  have hr:=mul_le_mul_of_nonneg_right (product4_im_remainder w) (norm_nonneg (quaternion h-1))
  simpa only [R,P,A] using hr.trans_eq (by ring)

lemma relativeScore_inv (v w : SU2) :
    relativeScore v⁻¹ w⁻¹= -(quaternion w⁻¹*relativeScore v w*quaternion w) := by
  have hg : v⁻¹*(w⁻¹)⁻¹=w⁻¹*(v*w⁻¹)⁻¹*(w⁻¹)⁻¹:=by group
  unfold relativeScore
  rw [hg,quaternion_conjugate_im]
  simp only [SU2WilsonAveragedLinearization.quaternion_inv_star,Quaternion.im_star,star_star,
    mul_neg,neg_mul]

lemma aligned_score_inner (v w : Fin 4→SU2) (h : SU2) (i : Fin 4) :
    inner ℝ (quaternion (alignedFactors v w i)).im (quaternion h).im=
      inner ℝ (relativeScore (v i) (w i))
        (quaternion ((loopPrefix w i)⁻¹*h*loopPrefix w i)).im := by
  rw [alignedFactors,quaternion_conjugate_im,conjugate_inner]
  have hc:=quaternion_conjugate_im ((loopPrefix w i)⁻¹) h
  simp only [inv_inv,SU2WilsonAveragedLinearization.quaternion_inv_star,star_star] at hc
  rw [hc]
  rfl

lemma relativeScore_inv_inner (v w h : SU2) :
    inner ℝ (relativeScore v⁻¹ w⁻¹) (quaternion h).im=
      -inner ℝ (relativeScore v w) (quaternion (w*h*w⁻¹)).im := by
  rw [relativeScore_inv,inner_neg_left]
  simp only [SU2WilsonAveragedLinearization.quaternion_inv_star]
  have hc:=conjugate_inner (star (quaternion w)) (relativeScore v w) (quaternion h).im
  simp only [star_star] at hc
  rw [hc,quaternion_conjugate_im]

/-- The common-frame pure sum gives the exact four oriented Wilson scores. -/
lemma plaquetteLinear_first_response (v w : Fin 4→SU2) :
    -(plaquetteLinear v w*quaternion (holonomy w)).re=
      plaquetteLeftDerivative w (fun i=>relativeScore (v i) (w i)) := by
  have hpure : (plaquetteLinear v w).re=0 := by simp [plaquetteLinear,Fin.sum_univ_four]
  rw [neg_real_mul_pure _ _ hpure]
  unfold plaquetteLinear
  rw [Fin.sum_univ_four]
  simp only [inner_add_left]
  rw [aligned_score_inner,aligned_score_inner,aligned_score_inner,aligned_score_inner]
  simp only [orientedLinks,loopPrefix,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,
    Function.comp_apply,Matrix.cons_val_succ,inv_one,one_mul,mul_one]
  rw [relativeScore_inv_inner,relativeScore_inv_inner]
  have h₂ : w 2*((w 0*w 1)⁻¹*holonomy w*(w 0*w 1))*(w 2)⁻¹=
      (w 3)⁻¹*holonomy w*w 3 := by unfold holonomy;group
  have h₃ : w 3*((w 0*w 1*(w 2)⁻¹)⁻¹*holonomy w*(w 0*w 1*(w 2)⁻¹))*(w 3)⁻¹=
      holonomy w := by unfold holonomy;group
  rw [h₂,h₃]
  unfold plaquetteLeftDerivative
  ring

/-- A curvature-sized error about an arbitrary reference plaquette. -/
theorem plaquette_curved_comparison (v w : Fin 4→SU2) :
    |potential (holonomy v)-potential (holonomy w)-
      plaquetteLeftDerivative w (fun i=>relativeScore (v i) (w i))-
      potential (holonomy v*(holonomy w)⁻¹)|≤
      2*‖quaternion (holonomy w)-1‖*(∑i,‖quaternion (v i)-quaternion (w i)‖^2) := by
  let a:=alignedFactors (orientedLinks v) (orientedLinks w)
  have hp : a 0*a 1*a 2*a 3=holonomy v*(holonomy w)⁻¹ := by
    rw [alignedFactors_product]
    rfl
  have hm : a 0*a 1*a 2*a 3*holonomy w=holonomy v:=by rw [hp];group
  have hc (i : Fin 4) : ‖quaternion (a i)-1‖=‖quaternion (v i)-quaternion (w i)‖:=by
    rw [alignedFactors_chord,orientedLinks_chord]
  have h:=product4_curved_remainder a (holonomy w)
  rw [hm,hp] at h
  simp only [hc] at h
  have hf : ((∑i,(quaternion (a i)).im)*quaternion (holonomy w)).re=
      -plaquetteLeftDerivative w (fun i=>relativeScore (v i) (w i)) := by
    have hh:=plaquetteLinear_first_response v w
    change -((∑i,(quaternion (a i)).im)*quaternion (holonomy w)).re=_ at hh
    linarith only [hh]
  rw [hf] at h
  convert! h using 1
  congr 1
  ring

/-- Constants precede volume and all group fields; no chart is imposed. -/
theorem action_curved_comparison {n : ℕ} (V W : Link 4 n→SU2) {θ : ℝ}
    (hW : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>W (linkAt p i)))-1‖≤θ) :
    |SU2WilsonAssembly.ScaleTwo.totalAction n V-SU2WilsonAssembly.ScaleTwo.totalAction n W-
      (∑l : Link 4 n,inner ℝ (relativeScore (V l) (W l)) (wilsonForce W l))-
      (∑p : Plaquette 4 n,potential (holonomy (fun i=>V (linkAt p i))*(holonomy (fun i=>W (linkAt p i)))⁻¹))|≤
      12*θ*(∑l : Link 4 n,‖quaternion (V l)-quaternion (W l)‖^2) := by
  have hp (p : Plaquette 4 n) := plaquette_curved_comparison
    (fun i=>V (linkAt p i)) (fun i=>W (linkAt p i))
  have hb (p : Plaquette 4 n) :
      |potential (holonomy (fun i=>V (linkAt p i)))-potential (holonomy (fun i=>W (linkAt p i)))-
        plaquetteLeftDerivative (fun i=>W (linkAt p i)) (fun i=>relativeScore (V (linkAt p i)) (W (linkAt p i)))-
        potential (holonomy (fun i=>V (linkAt p i))*(holonomy (fun i=>W (linkAt p i)))⁻¹)|≤
      2*θ*(∑i : Fin 4,‖quaternion (V (linkAt p i))-quaternion (W (linkAt p i))‖^2) := by
    apply (hp p).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hW p) (by norm_num)) (sum_nonneg (fun _ _=>sq_nonneg _))
  have hh:=(abs_sum_le_sum_abs (s:=(univ : Finset (Plaquette 4 n))) _).trans
    (sum_le_sum (fun p _=>hb p))
  simp only [sum_sub_distrib,←mul_sum] at hh
  rw [sum_plaquetteLeftDerivative W (fun l=>relativeScore (V l) (W l)),
    sum_linkAt_total (fun l : Link 4 n=>‖quaternion (V l)-quaternion (W l)‖^2),
    ←SU2WilsonAssembly.ScaleTwo.totalAction_apply,←SU2WilsonAssembly.ScaleTwo.totalAction_apply] at hh
  exact hh.trans_eq (by ring)

lemma orientedLinks_involutive (v : Fin 4→SU2) : orientedLinks (orientedLinks v)=v := by
  funext i
  fin_cases i <;> simp [orientedLinks]

lemma alignedFactors_one (v : Fin 4→SU2) : alignedFactors v (fun _=>1)=v := by
  funext i
  fin_cases i <;> simp [alignedFactors,loopPrefix]

lemma orientedLinks_one : orientedLinks (fun _ : Fin 4=> (1:SU2))=(fun _=>1) := by
  funext i
  fin_cases i <;> simp [orientedLinks]

/-- The flat-word expansion applies to relative holonomies at any background. -/
theorem plaquette_relative_quartic_remainder (v w : Fin 4→SU2) :
    |potential (holonomy v*(holonomy w)⁻¹)-(1/2:ℝ)*‖plaquetteLinear v w‖^2-plaquetteCubic v w|≤
      36*∑i,‖quaternion (v i)-quaternion (w i)‖^4 := by
  let a:=alignedFactors (orientedLinks v) (orientedLinks w)
  have h:=plaquette_signed_quartic_remainder (orientedLinks a) (fun _=>1) (by simp [holonomy])
  have ho : holonomy (orientedLinks a)=holonomy v*(holonomy w)⁻¹ := by
    change a 0*a 1*((a 2)⁻¹)⁻¹*((a 3)⁻¹)⁻¹=_
    simp only [inv_inv]
    exact alignedFactors_product (orientedLinks v) (orientedLinks w)
  have hL : plaquetteLinear (orientedLinks a) (fun _=>1)=plaquetteLinear v w := by
    unfold plaquetteLinear
    rw [orientedLinks_involutive,orientedLinks_one,alignedFactors_one]
  have hC : plaquetteCubic (orientedLinks a) (fun _=>1)=plaquetteCubic v w := by
    unfold plaquetteCubic
    rw [orientedLinks_involutive,orientedLinks_one,alignedFactors_one]
  have hc (i : Fin 4) : ‖quaternion (orientedLinks a i)-quaternion (1:SU2)‖=
      ‖quaternion (v i)-quaternion (w i)‖ := by
    rw [←orientedLinks_chord (orientedLinks a) (fun _=>1) i,
      orientedLinks_involutive,orientedLinks_one]
    simp only [quaternion_one]
    exact (alignedFactors_chord (orientedLinks v) (orientedLinks w) i).trans (orientedLinks_chord v w i)
  simpa only [ho,hL,hC,hc] using h

/-- The curvature error and signed ordered cubic are both retained globally. -/
theorem plaquette_curved_quartic_remainder (v w : Fin 4→SU2) :
    |potential (holonomy v)-potential (holonomy w)-
      plaquetteLeftDerivative w (fun i=>relativeScore (v i) (w i))-
      (1/2:ℝ)*‖plaquetteLinear v w‖^2-plaquetteCubic v w|≤
      2*‖quaternion (holonomy w)-1‖*(∑i,‖quaternion (v i)-quaternion (w i)‖^2)+
      36*(∑i,‖quaternion (v i)-quaternion (w i)‖^4) := by
  have h₁:=plaquette_curved_comparison v w
  have h₂:=plaquette_relative_quartic_remainder v w
  have he : potential (holonomy v)-potential (holonomy w)-
      plaquetteLeftDerivative w (fun i=>relativeScore (v i) (w i))-
      (1/2:ℝ)*‖plaquetteLinear v w‖^2-plaquetteCubic v w=
    (potential (holonomy v)-potential (holonomy w)-
      plaquetteLeftDerivative w (fun i=>relativeScore (v i) (w i))-potential (holonomy v*(holonomy w)⁻¹))+
    (potential (holonomy v*(holonomy w)⁻¹)-(1/2:ℝ)*‖plaquetteLinear v w‖^2-plaquetteCubic v w) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem action_curved_quartic_remainder {n : ℕ} (V W : Link 4 n→SU2) {θ : ℝ}
    (hW : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>W (linkAt p i)))-1‖≤θ) :
    |SU2WilsonAssembly.ScaleTwo.totalAction n V-SU2WilsonAssembly.ScaleTwo.totalAction n W-
      (∑l : Link 4 n,inner ℝ (relativeScore (V l) (W l)) (wilsonForce W l))-
      (∑p : Plaquette 4 n,((1/2:ℝ)*‖plaquetteLinear (fun i=>V (linkAt p i)) (fun i=>W (linkAt p i))‖^2+
        plaquetteCubic (fun i=>V (linkAt p i)) (fun i=>W (linkAt p i))))|≤
      12*θ*(∑l : Link 4 n,‖quaternion (V l)-quaternion (W l)‖^2)+
      216*(∑l : Link 4 n,‖quaternion (V l)-quaternion (W l)‖^4) := by
  have hp (p : Plaquette 4 n) := plaquette_curved_quartic_remainder
    (fun i=>V (linkAt p i)) (fun i=>W (linkAt p i))
  have hb (p : Plaquette 4 n) :
      |potential (holonomy (fun i=>V (linkAt p i)))-potential (holonomy (fun i=>W (linkAt p i)))-
        plaquetteLeftDerivative (fun i=>W (linkAt p i)) (fun i=>relativeScore (V (linkAt p i)) (W (linkAt p i)))-
        ((1/2:ℝ)*‖plaquetteLinear (fun i=>V (linkAt p i)) (fun i=>W (linkAt p i))‖^2+
          plaquetteCubic (fun i=>V (linkAt p i)) (fun i=>W (linkAt p i)))|≤
      2*θ*(∑i : Fin 4,‖quaternion (V (linkAt p i))-quaternion (W (linkAt p i))‖^2)+
      36*(∑i : Fin 4,‖quaternion (V (linkAt p i))-quaternion (W (linkAt p i))‖^4) := by
    have he (a b c d e : ℝ) : a-b-c-(d+e)=a-b-c-d-e:=by ring
    rw [he]
    apply (hp p).trans
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hW p) (by norm_num))
      (sum_nonneg (fun _ _=>sq_nonneg _))) le_rfl
  have hh:=(abs_sum_le_sum_abs (s:=(univ : Finset (Plaquette 4 n))) _).trans
    (sum_le_sum (fun p _=>hb p))
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum] at hh
  rw [sum_plaquetteLeftDerivative W (fun l=>relativeScore (V l) (W l)),
    sum_linkAt_total (fun l : Link 4 n=>‖quaternion (V l)-quaternion (W l)‖^2),
    sum_linkAt_total (fun l : Link 4 n=>‖quaternion (V l)-quaternion (W l)‖^4),
    ←SU2WilsonAssembly.ScaleTwo.totalAction_apply,←SU2WilsonAssembly.ScaleTwo.totalAction_apply] at hh
  convert! hh using 1
  · congr 1
    rw [sum_add_distrib,←mul_sum]
  · ring

/-- Thermal normalization retains the exact force and ordered cubic. The
coefficients are independent of volume, fields and rotation frames. -/
theorem action_thermal_curved_remainder {n : ℕ} (V W : Link 4 n→SU2) {β p : ℝ} (hβ : 0<β)
    (hW : ∀q : Plaquette 4 n,‖quaternion (holonomy (fun i=>W (linkAt q i)))-1‖≤p/Real.sqrt β) :
    |β*(SU2WilsonAssembly.ScaleTwo.totalAction n V-SU2WilsonAssembly.ScaleTwo.totalAction n W-
      (∑l : Link 4 n,inner ℝ (relativeScore (V l) (W l)) (wilsonForce W l))-
      (∑q : Plaquette 4 n,((1/2:ℝ)*‖plaquetteLinear (fun i=>V (linkAt q i)) (fun i=>W (linkAt q i))‖^2+
        plaquetteCubic (fun i=>V (linkAt q i)) (fun i=>W (linkAt q i)))))|≤
      (12*p/Real.sqrt β)*(∑l : Link 4 n,β*‖quaternion (V l)-quaternion (W l)‖^2)+
      (216/β)*(∑l : Link 4 n,(β*‖quaternion (V l)-quaternion (W l)‖^2)^2) := by
  rw [abs_mul,abs_of_pos hβ]
  apply (mul_le_mul_of_nonneg_left (action_curved_quartic_remainder V W hW) hβ.le).trans_eq
  simp only [mul_pow,←mul_sum]
  field_simp

end Mettapedia.QuantumTheory.YangMills.WilsonActionTaylor
