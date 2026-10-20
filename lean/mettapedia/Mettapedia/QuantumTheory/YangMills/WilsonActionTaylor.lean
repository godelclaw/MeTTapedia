import Mettapedia.QuantumTheory.YangMills.WilsonCovariantTransport

/-!
# A finite Wilson action comparison with all ordered contacts

The actual SU(2) relative quaternion score is the imaginary part of
`V * W^-1`. The exact four-factor expansion separates its linear Wilson
force term from a quadratic chord error. The existing six-term product
remainder contributes `3/2` per plaquette, and the normal components of
the unit quaternions contribute `1/2`. Lattice incidence six gives

`S(V) <= S(W) + sum inner(relativeScore, force W) + 12 * sum chord^2`.

For every positive `K`, Young's inequality also gives
`S(V) <= S(W) + forceEnergy(W)/K + (K/4+12)*sum chord^2`.
Every field and torus volume is allowed. All four oriented contacts and
the normalized Wilson potential `1 - Re(holonomy)` are retained. This is
an exact finite estimate and requires no chosen logarithm or small-field
Taylor remainder assumption.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open Finset
open scoped Classical Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonActionTaylor
open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonAveragedPaths
open SU2WilsonAveragedCurvature SU2WilsonAveragedDissipation SU2WilsonBlockIntegration
open WilsonCovariantEnergy

def linear4 (w h : Fin 4 → ℍ) : ℍ :=
  h 0*w 1*w 2*w 3+w 0*h 1*w 2*w 3+w 0*w 1*h 2*w 3+w 0*w 1*w 2*h 3

lemma linear4_sub (w h k : Fin 4 → ℍ) :
    linear4 w (h-k)=linear4 w h-linear4 w k := by
  unfold linear4
  simp only [Pi.sub_apply]
  noncomm_ring

lemma norm_linear4_le (w h : Fin 4 → ℍ) (hw : ∀i,‖w i‖=1) :
    ‖linear4 w h‖≤∑i,‖h i‖ := by
  unfold linear4
  calc
    _≤‖h 0*w 1*w 2*w 3‖+‖w 0*h 1*w 2*w 3‖+
        ‖w 0*w 1*h 2*w 3‖+‖w 0*w 1*w 2*h 3‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact norm_add_le _ _
    _=_ := by simp only [norm_mul,hw,one_mul,mul_one,Fin.sum_univ_four]

lemma norm_product4_linear_error_le (v w : Fin 4 → ℍ) (hv : ∀i,‖v i‖=1) (hw : ∀i,‖w i‖=1) :
    ‖product4 v-product4 w-linear4 w (v-w)‖≤(3/2:ℝ)*∑i,‖v i-w i‖^2 := by
  have he : product4 v-product4 w-linear4 w (v-w)=centeredRemainder v w := by
    rw [ordered_centered_expansion]
    unfold linear4
    simp only [Pi.sub_apply]
    abel
  rw [he]
  exact norm_centeredRemainder_le v w (fun i=>(hv i).le) (fun i=>(hw i).le)

def relativeScore (v w : SU2) : ℍ := (quaternion (v*w⁻¹)).im

lemma relativeScore_re (v w : SU2) : (relativeScore v w).re=0 := Quaternion.re_im _

lemma relative_chord (v w : SU2) :
    quaternion (v*w⁻¹)-1=(quaternion v-quaternion w)*star (quaternion w) := by
  have hw := Quaternion.self_mul_star (quaternion w)
  rw [normSq_quaternion] at hw
  simp only [quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star,sub_mul]
  rw [hw]
  simp

lemma norm_relative_chord (v w : SU2) :
    ‖quaternion (v*w⁻¹)-1‖=‖quaternion v-quaternion w‖ := by
  rw [relative_chord,norm_mul,Quaternion.norm_star,norm_quaternion,mul_one]

lemma relativeScore_sq_le (v w : SU2) : ‖relativeScore v w‖^2≤‖quaternion v-quaternion w‖^2 := by
  have h := norm_sq_eq_real_im (quaternion (v*w⁻¹)-1)
  simp only [Quaternion.im_sub,Quaternion.im_one,sub_zero,norm_relative_chord] at h
  change ‖(quaternion (v*w⁻¹)).im‖^2≤‖quaternion v-quaternion w‖^2
  nlinarith only [h,sq_nonneg (quaternion (v*w⁻¹)-1).re]

lemma relative_increment_error (v w : SU2) :
    quaternion v-quaternion w-relativeScore v w*quaternion w=
      -(potential (v*w⁻¹)) • quaternion w := by
  have hr : quaternion (v*w⁻¹)*quaternion w=quaternion v := by
    rw [←quaternion_mul]
    congr 1
    group
  have hq : quaternion (v*w⁻¹)-relativeScore v w=
      (((quaternion (v*w⁻¹)).re : ℝ):ℍ) := by
    apply Quaternion.ext <;> simp [relativeScore,Quaternion.re_sub,Quaternion.imI_sub,
      Quaternion.imJ_sub,Quaternion.imK_sub]
  have he : quaternion v-quaternion w-relativeScore v w*quaternion w=
      (quaternion (v*w⁻¹)-relativeScore v w-1)*quaternion w := by rw [sub_mul,sub_mul,hr];noncomm_ring
  rw [he,hq]
  rw [←Quaternion.coe_one,←Quaternion.coe_sub,Quaternion.coe_mul_eq_smul]
  congr 1
  simp only [Thermal.potential_eq,scalar_eq_quaternion_re]
  ring

lemma norm_relative_increment_error (v w : SU2) :
    ‖quaternion v-quaternion w-relativeScore v w*quaternion w‖=
      (1/2:ℝ)*‖quaternion v-quaternion w‖^2 := by
  rw [relative_increment_error,norm_smul,norm_quaternion,mul_one,Real.norm_eq_abs,abs_neg,
    abs_of_nonneg (potential_bounds _).1]
  have h := norm_quaternion_sub_one_sq (v*w⁻¹)
  rw [norm_relative_chord] at h
  linarith only [h]

lemma oriented_sub (a b : Fin 4 → ℍ) : oriented (a-b)=oriented a-oriented b := by
  funext i
  fin_cases i <;> simp [oriented]

lemma plaquetteLeftDerivative_eq_linear4 (v : Fin 4 → SU2) (ξ : Fin 4 → ℍ) (hξ : ∀i,(ξ i).re=0) :
    plaquetteLeftDerivative v ξ=
      -(linear4 (oriented (fun i=>quaternion (v i))) (oriented (fun i=>ξ i*quaternion (v i)))).re := by
  rw [plaquetteLeftDerivative_eq v ξ hξ]
  congr 1
  congr 1
  simp only [linear4,oriented,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_succ]
  noncomm_ring

lemma neg_re_le_norm (q : ℍ) : -q.re≤‖q‖ := by
  have h := norm_sq_eq_real_im q
  have hs : |q.re|≤‖q‖ := by
    apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
    rw [sq_abs]
    nlinarith only [h,sq_nonneg ‖q.im‖]
  exact (neg_le_abs q.re).trans hs

lemma plaquette_action_comparison (v w : Fin 4 → SU2) :
    potential (holonomy v)≤potential (holonomy w)+
      plaquetteLeftDerivative w (fun i=>relativeScore (v i) (w i))+
        2*∑i,‖quaternion (v i)-quaternion (w i)‖^2 := by
  let q := oriented (fun i=>quaternion (v i))
  let r := oriented (fun i=>quaternion (w i))
  let ξ : Fin 4 → ℍ := fun i=>relativeScore (v i) (w i)
  let h := oriented (fun i=>ξ i*quaternion (w i))
  let E : ℝ := ∑i,‖quaternion (v i)-quaternion (w i)‖^2
  have hq (i : Fin 4) : ‖q i‖=1 := by rw [norm_oriented,norm_quaternion]
  have hr (i : Fin 4) : ‖r i‖=1 := by rw [norm_oriented,norm_quaternion]
  have hnorm (i : Fin 4) : ‖(q-r-h) i‖=(1/2:ℝ)*‖quaternion (v i)-quaternion (w i)‖^2 := by
    have he : q-r-h=oriented ((fun i=>quaternion (v i))-(fun i=>quaternion (w i))-
        (fun i=>ξ i*quaternion (w i))) := by
      simp only [oriented_sub]
      rfl
    rw [he,norm_oriented]
    exact norm_relative_increment_error (v i) (w i)
  have h1 : ‖product4 q-product4 r-linear4 r (q-r)‖≤(3/2:ℝ)*E := by
    have hh := norm_product4_linear_error_le q r hq hr
    simpa only [q,r,norm_oriented_sub] using hh
  have h2 : ‖linear4 r (q-r-h)‖≤(1/2:ℝ)*E := by
    have hh := norm_linear4_le r (q-r-h) hr
    simp only [hnorm,←mul_sum] at hh
    exact hh
  have he : product4 q-product4 r-linear4 r h=
      (product4 q-product4 r-linear4 r (q-r))+linear4 r (q-r-h) := by
    simp only [linear4_sub]
    abel
  have hbound : ‖product4 q-product4 r-linear4 r h‖≤2*E := by
    rw [he]
    have ht := norm_add_le (product4 q-product4 r-linear4 r (q-r)) (linear4 r (q-r-h))
    linarith only [ht,h1,h2]
  have hd : plaquetteLeftDerivative w ξ=-(linear4 r h).re :=
    plaquetteLeftDerivative_eq_linear4 w ξ (fun i=>relativeScore_re (v i) (w i))
  have hpq : product4 q=quaternion (holonomy v) := product4_oriented v
  have hpr : product4 r=quaternion (holonomy w) := product4_oriented w
  have hreal : potential (holonomy v)-potential (holonomy w)-plaquetteLeftDerivative w ξ=
      -(product4 q-product4 r-linear4 r h).re := by
    rw [hd]
    simp only [Thermal.potential_eq,scalar_eq_quaternion_re,←hpq,←hpr,Quaternion.re_sub]
    ring
  have hb := (neg_re_le_norm (product4 q-product4 r-linear4 r h)).trans hbound
  rw [←hreal] at hb
  change potential (holonomy v)≤potential (holonomy w)+plaquetteLeftDerivative w ξ+2*E
  linarith only [hb]

theorem action_comparison {n : ℕ} (V W : Link 4 n → SU2) :
    SU2WilsonAssembly.ScaleTwo.totalAction n V≤SU2WilsonAssembly.ScaleTwo.totalAction n W+
      (∑l : Link 4 n,inner ℝ (relativeScore (V l) (W l)) (wilsonForce W l))+
        12*∑l : Link 4 n,‖quaternion (V l)-quaternion (W l)‖^2 := by
  have h := sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n)))=>
    plaquette_action_comparison (fun i=>V (linkAt p i)) (fun i=>W (linkAt p i)))
  simp only [sum_add_distrib,←mul_sum] at h
  rw [sum_plaquetteLeftDerivative W (fun l=>relativeScore (V l) (W l)),
    sum_linkAt_total (fun l : Link 4 n=>‖quaternion (V l)-quaternion (W l)‖^2)] at h
  rw [←SU2WilsonAssembly.ScaleTwo.totalAction_apply,
    ←SU2WilsonAssembly.ScaleTwo.totalAction_apply] at h
  linarith only [h]

lemma young_product {K a b : ℝ} (hK : 0<K) :
    a*b≤b^2/K+(K/4)*a^2 := by
  have he : b^2/K+(K/4)*a^2-a*b=(b-(K/2)*a)^2/K := by
    field_simp [ne_of_gt hK]
    ring
  have hn := div_nonneg (sq_nonneg (b-(K/2)*a)) hK.le
  rw [←he] at hn
  linarith only [hn]

theorem action_comparison_force {n : ℕ} (V W : Link 4 n → SU2) {K : ℝ} (hK : 0<K) :
    SU2WilsonAssembly.ScaleTwo.totalAction n V≤SU2WilsonAssembly.ScaleTwo.totalAction n W+
      wilsonForceEnergy W/K+(K/4+12)*∑l : Link 4 n,‖quaternion (V l)-quaternion (W l)‖^2 := by
  have hp (l : Link 4 n) : inner ℝ (relativeScore (V l) (W l)) (wilsonForce W l)≤
      ‖wilsonForce W l‖^2/K+(K/4)*‖quaternion (V l)-quaternion (W l)‖^2 := by
    have hi := (le_abs_self (inner ℝ (relativeScore (V l) (W l)) (wilsonForce W l))).trans
      (abs_real_inner_le_norm _ _)
    have hy := young_product (a:=‖relativeScore (V l) (W l)‖) (b:=‖wilsonForce W l‖) hK
    have hs := mul_le_mul_of_nonneg_left (relativeScore_sq_le (V l) (W l))
      (div_nonneg hK.le (by norm_num : (0:ℝ)≤4))
    linarith only [hi,hy,hs]
  have h := sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>hp l)
  simp only [sum_add_distrib,←sum_div,←mul_sum] at h
  change (∑l : Link 4 n,inner ℝ (relativeScore (V l) (W l)) (wilsonForce W l))≤
    wilsonForceEnergy W/K+(K/4)*∑l : Link 4 n,‖quaternion (V l)-quaternion (W l)‖^2 at h
  have ha := action_comparison V W
  nlinarith only [h,ha]

end Mettapedia.QuantumTheory.YangMills.WilsonActionTaylor
