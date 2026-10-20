import Mettapedia.QuantumTheory.YangMills.WilsonActionTaylor
import Mettapedia.QuantumTheory.YangMills.WilsonCovariantCutoff
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSpatialWeights

/-!
# Weighted Wilson derivatives and a positive comparison action

For site plaquette weights in `[0,1]`, the actual weighted force includes
both backward scalar contacts. Its squared norm is at most 48 times the
weighted Wilson action, independently of the volume and the field.
Consequently `forceCorrectedAction = S_a - epsilon E_a` lies between
`S_a/2` and `S_a` when `0 <= epsilon <= 1/96`.

The two-sided ordered plaquette Taylor remainder permits comparison at
the retained field. With `epsilon = 1/K`, `K > 0`, its force cancels and
the remaining chord cost is `(K/4+12)` times the literal touched-link
energy. Squaring a cutoff retains every derivative contact and gives
`E_(w^2) <= 2 cutoffForceEnergy(w) + 288 boundaryEnergy(w)`.

The variational `localEnvelope` minimizes weighted action plus literal
touched-link chord cost. It lies between `S_a/2` and `S_a` for `K >= 96`,
and is monotone under enlargement of nonnegative weights. This permits
spatial buffers to grow without a fixed action loss at every scale.

These are pointwise comparison certificates. They change neither the
actual Wilson density nor any integration kernel.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open Finset
open scoped Classical Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonWeightedAction
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedClassical SU2WilsonAveragedPaths SU2WilsonAveragedCurvature SU2WilsonAveragedDissipation
open SU2WilsonBlockIntegration WilsonCovariantEnergy WilsonActionTaylor SU2WilsonAveragedStability

/-- Both scalar contacts of the actual weighted plaquette curvature. -/
def weightedBackwardCurvature {n : ℕ} (U : Link 4 n → SU2) (a : Site 4 n → ℝ)
    (x : Site 4 n) (μ ν δ : Fin 4) : ℍ :=
  a x • (quaternion (faceAlong U x μ ν)).im-
    a (x-step δ) • (quaternion ((U (x-step δ,δ))⁻¹*faceAlong U (x-step δ) μ ν*U (x-step δ,δ))).im

lemma weightedBackwardCurvature_swap {n : ℕ} (U : Link 4 n → SU2) (a : Site 4 n → ℝ)
    (x : Site 4 n) (μ ν δ : Fin 4) :
    weightedBackwardCurvature U a x ν μ δ= -weightedBackwardCurvature U a x μ ν δ := by
  have he : (U (x-step δ,δ))⁻¹*(faceAlong U (x-step δ) μ ν)⁻¹*U (x-step δ,δ)=
      ((U (x-step δ,δ))⁻¹*faceAlong U (x-step δ) μ ν*U (x-step δ,δ))⁻¹ := by group
  unfold weightedBackwardCurvature
  rw [faceAlong_swap U x μ ν,faceAlong_swap U (x-step δ) μ ν,he]
  simp only [SU2WilsonAveragedLinearization.quaternion_inv_star,Quaternion.im_star,smul_neg]
  abel

/-- Exact Wilson derivative with site-dependent plaquette weights. -/
def weightedWilsonForce {n : ℕ} (U : Link 4 n → SU2) (a : Site 4 n → ℝ) (l : Link 4 n) : ℍ :=
  ∑ν∈univ.erase l.2,weightedBackwardCurvature U a l.1 l.2 ν ν

lemma weightedBackwardCurvature_contact {n : ℕ} (U : Link 4 n → SU2) (a : Site 4 n → ℝ)
    (x : Site 4 n) (μ ν δ : Fin 4) :
    weightedBackwardCurvature U a x μ ν δ=
      a x • backwardCurvatureDifference U x μ ν δ+
        (a x-a (x-step δ)) •
          (quaternion ((U (x-step δ,δ))⁻¹*faceAlong U (x-step δ) μ ν*U (x-step δ,δ))).im := by
  unfold weightedBackwardCurvature backwardCurvatureDifference
  module

lemma sum_weighted_plaquetteDerivative_plane {n : ℕ} (U : Link 4 n → SU2)
    (a : Site 4 n → ℝ) (ξ : Link 4 n → ℍ) (p : Plane 4) :
    (∑x : Site 4 n,a x*plaquetteLeftDerivative (fun i=>U (linkAt (x,p) i))
      (fun i=>ξ (linkAt (x,p) i)))=
      (∑x : Site 4 n,inner ℝ (ξ (x,p.1.1)) (weightedBackwardCurvature U a x p.1.1 p.1.2 p.1.2))+
      (∑x : Site 4 n,inner ℝ (ξ (x,p.1.2)) (weightedBackwardCurvature U a x p.1.2 p.1.1 p.1.1)) := by
  have he (x : Site 4 n) : plaquetteLeftDerivative (fun i=>U (linkAt (x,p) i))
      (fun i=>ξ (linkAt (x,p) i))=
      inner ℝ (ξ (x,p.1.1)) (quaternion (faceAlong U x p.1.1 p.1.2)).im+
      inner ℝ (ξ (x+step p.1.1,p.1.2))
        (quaternion ((U (x,p.1.1))⁻¹*faceAlong U x p.1.1 p.1.2*U (x,p.1.1))).im-
      inner ℝ (ξ (x+step p.1.2,p.1.1))
        (quaternion ((U (x,p.1.2))⁻¹*faceAlong U x p.1.1 p.1.2*U (x,p.1.2))).im-
      inner ℝ (ξ (x,p.1.2)) (quaternion (faceAlong U x p.1.1 p.1.2)).im := rfl
  simp_rw [he,mul_sub,mul_add]
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,
    sum_shifted_pair (fun y x : Site 4 n=>a x*inner ℝ (ξ (y,p.1.2))
      (quaternion ((U (x,p.1.1))⁻¹*faceAlong U x p.1.1 p.1.2*U (x,p.1.1))).im) (step p.1.1),
    sum_shifted_pair (fun y x : Site 4 n=>a x*inner ℝ (ξ (y,p.1.1))
      (quaternion ((U (x,p.1.2))⁻¹*faceAlong U x p.1.1 p.1.2*U (x,p.1.2))).im) (step p.1.2)]
  simp_rw [weightedBackwardCurvature_swap U a _ p.1.1 p.1.2 p.1.1]
  simp only [weightedBackwardCurvature,inner_neg_right,inner_sub_right,real_inner_smul_right,
    sum_sub_distrib,sum_neg_distrib]
  ring

lemma sum_weighted_plaquetteDerivative {n : ℕ} (U : Link 4 n → SU2)
    (a : Site 4 n → ℝ) (ξ : Link 4 n → ℍ) :
    (∑p : Plaquette 4 n,a p.1*plaquetteLeftDerivative (fun i=>U (linkAt p i))
      (fun i=>ξ (linkAt p i)))=
      ∑l : Link 4 n,inner ℝ (ξ l) (weightedWilsonForce U a l) := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp_rw [sum_weighted_plaquetteDerivative_plane]
  have h:=sum_ordered_plane (fun μ ν=>∑x : Site 4 n,
    inner ℝ (ξ (x,μ)) (weightedBackwardCurvature U a x μ ν ν))
  rw [←h]
  simp only [weightedWilsonForce,Fintype.sum_prod_type,inner_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro μ _
  rw [sum_comm]

/-- The actual nonlinear weighted comparison before choosing a force payment. -/
theorem weighted_action_comparison {n : ℕ} (V W : Link 4 n → SU2) (a : Site 4 n → ℝ)
    (ha : ∀x,0≤a x) :
    weightedWilsonAction V (fun p=>a p.1)≤weightedWilsonAction W (fun p=>a p.1)+
      (∑l : Link 4 n,inner ℝ (relativeScore (V l) (W l)) (weightedWilsonForce W a l))+
      2*(∑p : Plaquette 4 n,a p.1*∑i : Fin 4,‖quaternion (V (linkAt p i))-quaternion (W (linkAt p i))‖^2) := by
  have h:=sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n)))=>
    mul_le_mul_of_nonneg_left
      (plaquette_action_comparison (fun i=>V (linkAt p i)) (fun i=>W (linkAt p i))) (ha p.1))
  simp only [mul_add,sum_add_distrib,weightedWilsonAction] at h ⊢
  rw [sum_weighted_plaquetteDerivative W a (fun l=>relativeScore (V l) (W l))] at h
  have he (a b : ℝ) : a*(2*b)=2*(a*b) := by ring
  simp_rw [he,←mul_sum] at h
  exact h

lemma abs_re_le_norm' (q : ℍ) : |q.re|≤‖q‖ := by
  have hneg:=neg_re_le_norm q
  have hpos : q.re≤‖q‖ := by
    simpa only [Quaternion.re_neg,neg_neg,norm_neg] using neg_re_le_norm (-q)
  exact abs_le.mpr ⟨by linarith only [hneg],hpos⟩

lemma plaquette_action_remainder_abs (v w : Fin 4 → SU2) :
    |potential (holonomy v)-potential (holonomy w)-
      plaquetteLeftDerivative w (fun i=>relativeScore (v i) (w i))|≤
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
  change |potential (holonomy v)-potential (holonomy w)-plaquetteLeftDerivative w ξ|≤2*E
  rw [hreal,abs_neg]
  exact (abs_re_le_norm' _).trans hbound

lemma plaquette_action_comparison_reverse (v w : Fin 4 → SU2) :
    potential (holonomy v)≤potential (holonomy w)-
      plaquetteLeftDerivative v (fun i=>relativeScore (w i) (v i))+
        2*∑i,‖quaternion (w i)-quaternion (v i)‖^2 := by
  have h:=(abs_le.mp (plaquette_action_remainder_abs w v)).1
  linarith only [h]

/-- The exact weighted comparison centered at the retained field. -/
theorem weighted_action_comparison_reverse {n : ℕ} (V W : Link 4 n → SU2) (a : Site 4 n → ℝ)
    (ha : ∀x,0≤a x) :
    weightedWilsonAction V (fun p=>a p.1)≤weightedWilsonAction W (fun p=>a p.1)-
      (∑l : Link 4 n,inner ℝ (relativeScore (W l) (V l)) (weightedWilsonForce V a l))+
      2*(∑p : Plaquette 4 n,a p.1*∑i : Fin 4,‖quaternion (W (linkAt p i))-quaternion (V (linkAt p i))‖^2) := by
  have h:=sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n)))=>
    mul_le_mul_of_nonneg_left
      (plaquette_action_comparison_reverse (fun i=>V (linkAt p i)) (fun i=>W (linkAt p i))) (ha p.1))
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,weightedWilsonAction] at h ⊢
  rw [sum_weighted_plaquetteDerivative V a (fun l=>relativeScore (W l) (V l))] at h
  have he (a b : ℝ) : a*(2*b)=2*(a*b) := by ring
  simp_rw [he,←mul_sum] at h
  exact h

def weightedCurvature {n : ℕ} (U : Link 4 n → SU2) (a : Site 4 n → ℝ) : Form n :=
  fun i x=>a x • curvature U i x

def weightedPlaquetteForceEnergy {n : ℕ} (U : Link 4 n → SU2) (a : Site 4 n → ℝ) : ℝ :=
  ∑l : Link 4 n,‖weightedWilsonForce U a l‖^2

lemma weightedBackwardCurvature_self {n : ℕ} (U : Link 4 n → SU2) (a : Site 4 n → ℝ)
    (x : Site 4 n) (μ δ : Fin 4) : weightedBackwardCurvature U a x μ μ δ=0 := by
  simp only [weightedBackwardCurvature,faceAlong_self,mul_one,inv_mul_cancel,
    quaternion_one,Quaternion.im_one,smul_zero,sub_zero]

lemma weightedWilsonForce_full {n : ℕ} (U : Link 4 n → SU2) (a : Site 4 n → ℝ)
    (x : Site 4 n) (μ : Fin 4) :
    weightedWilsonForce U a (x,μ)=∑ν : Fin 4,weightedBackwardCurvature U a x μ ν ν := by
  rw [weightedWilsonForce,sum_erase_eq_sub (mem_univ μ),weightedBackwardCurvature_self,sub_zero]

lemma minus_weighted_face {n : ℕ} (U : Link 4 n → SU2) (a : Site 4 n → ℝ)
    (x : Site 4 n) (μ ν δ : Fin 4) :
    minus U δ (fun y=>a y • (quaternion (faceAlong U y μ ν)).im) x=
      -weightedBackwardCurvature U a x μ ν δ := by
  have he : (U (x-step δ,δ))⁻¹*faceAlong U (x-step δ) μ ν*U (x-step δ,δ)=
      (U (x-step δ,δ))⁻¹*faceAlong U (x-step δ) μ ν*((U (x-step δ,δ))⁻¹)⁻¹ := by group
  simp only [minus,backward,Pi.sub_apply,weightedBackwardCurvature,he,
    quaternion_conjugate_im,SU2WilsonAveragedLinearization.quaternion_inv_star,star_star,
    smul_mul_assoc,mul_smul_comm]
  abel

lemma minus_weighted_curvature {n : ℕ} (U : Link 4 n → SU2) (a : Site 4 n → ℝ)
    (δ : Fin 4) (i : Fin 6) :
    minus U δ (weightedCurvature U a i)=fun x=>
      -weightedBackwardCurvature U a x (planeAxes i).1 (planeAxes i).2 δ := by
  funext x
  fin_cases i
  · convert! minus_weighted_face U a x 0 1 δ using 1
  · convert! minus_weighted_face U a x 0 2 δ using 1
  · convert! minus_weighted_face U a x 0 3 δ using 1
  · convert! minus_weighted_face U a x 1 2 δ using 1
  · convert! minus_weighted_face U a x 1 3 δ using 1
  · convert! minus_weighted_face U a x 2 3 δ using 1

lemma divergence_weighted_curvature {n : ℕ} (U : Link 4 n → SU2) (a : Site 4 n → ℝ)
    (μ : Fin 4) (x : Site 4 n) :
    divergence U (weightedCurvature U a) μ x=weightedWilsonForce U a (x,μ) := by
  fin_cases μ
  case' «0» => change divergence U (weightedCurvature U a) (0 : Fin 4) x=weightedWilsonForce U a (x,0)
  case' «1» => change divergence U (weightedCurvature U a) (1 : Fin 4) x=weightedWilsonForce U a (x,1)
  case' «2» => change divergence U (weightedCurvature U a) (2 : Fin 4) x=weightedWilsonForce U a (x,2)
  case' «3» => change divergence U (weightedCurvature U a) (3 : Fin 4) x=weightedWilsonForce U a (x,3)
  all_goals rw [weightedWilsonForce_full,Fin.sum_univ_four]
  all_goals simp only [divergence,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,
    Pi.neg_apply,Pi.add_apply,Pi.sub_apply,minus_weighted_curvature,planeAxes,
    weightedBackwardCurvature_self,zero_add,add_zero]
  all_goals
    try rw [weightedBackwardCurvature_swap U a x 0 1]
    try rw [weightedBackwardCurvature_swap U a x 0 2]
    try rw [weightedBackwardCurvature_swap U a x 0 3]
    try rw [weightedBackwardCurvature_swap U a x 1 2]
    try rw [weightedBackwardCurvature_swap U a x 1 3]
    try rw [weightedBackwardCurvature_swap U a x 2 3]
    abel_nf

lemma weightedPlaquetteForceEnergy_eq {n : ℕ} (U : Link 4 n → SU2) (a : Site 4 n → ℝ) :
    weightedPlaquetteForceEnergy U a=∑μ : Fin 4,energy (divergence U (weightedCurvature U a) μ) := by
  simp only [weightedPlaquetteForceEnergy,energy,divergence_weighted_curvature,Fintype.sum_prod_type]
  rw [sum_comm]

lemma energy_three_sum_le {n : ℕ} (f g h : Field n) :
    energy (f+g+h)≤3*(energy f+energy g+energy h) := by
  have hh:=energy_sum_le (![f,g,h] : Fin 3 → Field n)
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.vecHead,Matrix.vecTail,Fintype.card_fin] at hh
  change energy (f+g+h)≤3*(energy f+energy g+energy h) at hh
  exact hh

lemma divergence_energy_le_mass {n : ℕ} (U : Link 4 n → SU2) (F : Form n) :
    (∑μ : Fin 4,energy (divergence U F μ))≤24*formEnergy F := by
  have hm (μ : Fin 4) (i : Fin 6) : energy (minus U μ (F i))≤4*energy (F i) := by
    rw [energy_minus]
    exact energy_plus_le U μ (F i)
  have h0 : energy (divergence U F 0)≤12*(energy (F 0)+energy (F 1)+energy (F 2)) := by
    change energy (-(minus U 1 (F 0)+minus U 2 (F 1)+minus U 3 (F 2)))≤_
    rw [energy_neg]
    have h:=energy_three_sum_le (minus U 1 (F 0)) (minus U 2 (F 1)) (minus U 3 (F 2))
    linarith only [h,hm 1 0,hm 2 1,hm 3 2]
  have h1 : energy (divergence U F 1)≤12*(energy (F 0)+energy (F 3)+energy (F 4)) := by
    change energy (minus U 0 (F 0)-minus U 2 (F 3)-minus U 3 (F 4))≤_
    simp only [sub_eq_add_neg]
    have h:=energy_three_sum_le (minus U 0 (F 0)) (-(minus U 2 (F 3))) (-(minus U 3 (F 4)))
    rw [energy_neg,energy_neg] at h
    linarith only [h,hm 0 0,hm 2 3,hm 3 4]
  have h2 : energy (divergence U F 2)≤12*(energy (F 1)+energy (F 3)+energy (F 5)) := by
    change energy (minus U 0 (F 1)+minus U 1 (F 3)-minus U 3 (F 5))≤_
    simp only [sub_eq_add_neg]
    have h:=energy_three_sum_le (minus U 0 (F 1)) (minus U 1 (F 3)) (-(minus U 3 (F 5)))
    rw [energy_neg] at h
    linarith only [h,hm 0 1,hm 1 3,hm 3 5]
  have h3 : energy (divergence U F 3)≤12*(energy (F 2)+energy (F 4)+energy (F 5)) := by
    change energy (minus U 0 (F 2)+minus U 1 (F 4)+minus U 2 (F 5))≤_
    have h:=energy_three_sum_le (minus U 0 (F 2)) (minus U 1 (F 4)) (minus U 2 (F 5))
    linarith only [h,hm 0 2,hm 1 4,hm 2 5]
  have hs : (∑i : Fin 6,energy (F i))=
      energy (F 0)+energy (F 1)+energy (F 2)+energy (F 3)+energy (F 4)+energy (F 5) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [Fin.sum_univ_zero,add_zero,Fin.succ_zero_eq_one]
    change energy (F 0)+(energy (F 1)+(energy (F 2)+(energy (F 3)+(energy (F 4)+energy (F 5)))))=_
    ring
  rw [Fin.sum_univ_four,formEnergy,hs]
  linarith only [h0,h1,h2,h3]

lemma im_sq_le_twice_potential (q : SU2) : ‖(quaternion q).im‖^2≤2*potential q := by
  have h:=WilsonBianchi.norm_skew_potential q
  rw [skew_eq_im] at h
  nlinarith only [h,sq_nonneg (potential q)]

lemma weightedCurvature_mass_le {n : ℕ} (U : Link 4 n → SU2) (a : Site 4 n → ℝ)
    (ha0 : ∀x,0≤a x) (ha1 : ∀x,a x≤1) :
    formEnergy (weightedCurvature U a)≤2*weightedWilsonAction U (fun p=>a p.1) := by
  have he : formEnergy (weightedCurvature U a)=
      ∑p : Plaquette 4 n,(a p.1)^2*‖(quaternion (holonomy (fun i=>U (linkAt p i)))).im‖^2 := by
    simp only [formEnergy,energy,weightedCurvature,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,curvature_eq]
    simpa only [sub_zero] using sum_weighted_plane_value U a 0 (fun q=>‖(quaternion q).im‖^2)
  rw [he,weightedWilsonAction,mul_sum]
  apply sum_le_sum
  intro p _
  have ha : (a p.1)^2≤a p.1 := by nlinarith only [ha0 p.1,ha1 p.1]
  have h:=mul_le_mul ha (im_sq_le_twice_potential (holonomy (fun i=>U (linkAt p i))))
    (sq_nonneg _) (ha0 p.1)
  nlinarith only [h]

/-- A volume-uniform bound for the actual weighted Wilson derivative. -/
theorem weightedPlaquetteForceEnergy_le_action {n : ℕ} (U : Link 4 n → SU2) (a : Site 4 n → ℝ)
    (ha0 : ∀x,0≤a x) (ha1 : ∀x,a x≤1) :
    weightedPlaquetteForceEnergy U a≤48*weightedWilsonAction U (fun p=>a p.1) := by
  rw [weightedPlaquetteForceEnergy_eq]
  have h1:=divergence_energy_le_mass U (weightedCurvature U a)
  have h2:=weightedCurvature_mass_le U a ha0 ha1
  linarith only [h1,h2]

/-- A comparison certificate; the actual Wilson density is unchanged. -/
def forceCorrectedAction {n : ℕ} (U : Link 4 n → SU2) (a : Site 4 n → ℝ) (ε : ℝ) : ℝ :=
  weightedWilsonAction U (fun p=>a p.1)-ε*weightedPlaquetteForceEnergy U a

theorem forceCorrectedAction_bounds {n : ℕ} (U : Link 4 n → SU2) (a : Site 4 n → ℝ)
    (ha0 : ∀x,0≤a x) (ha1 : ∀x,a x≤1) {ε : ℝ} (hε0 : 0≤ε) (hε1 : ε≤1/96) :
    (1/2:ℝ)*weightedWilsonAction U (fun p=>a p.1)≤forceCorrectedAction U a ε ∧
      forceCorrectedAction U a ε≤weightedWilsonAction U (fun p=>a p.1) := by
  have hF:=weightedPlaquetteForceEnergy_le_action U a ha0 ha1
  have hnF : 0≤weightedPlaquetteForceEnergy U a := sum_nonneg (fun _ _=>sq_nonneg _)
  have hnS : 0≤weightedWilsonAction U (fun p=>a p.1) :=
    sum_nonneg (fun p _=>mul_nonneg (ha0 p.1) (potential_bounds _).1)
  have hpaid:=mul_le_mul_of_nonneg_left hF hε0
  have hcoef:=mul_le_mul_of_nonneg_right hε1 hnS
  unfold forceCorrectedAction
  constructor <;> nlinarith only [hpaid,hcoef,mul_nonneg hε0 hnF]

/-- The literal links touched by a nonzero weighted plaquette. -/
def weightedLinkSupport {n : ℕ} (a : Site 4 n → ℝ) : Finset (Link 4 n) :=
  univ.filter (fun l=>∃p : Plaquette 4 n,a p.1≠0 ∧ l∈StrongCouplingCrossing.support p)

def weightedChordEnergy {n : ℕ} (a : Site 4 n → ℝ) (V W : Link 4 n → SU2) : ℝ :=
  ∑l : Link 4 n,if l∈weightedLinkSupport a then ‖quaternion (V l)-quaternion (W l)‖^2 else 0

lemma weightedWilsonForce_eq_zero_of_not_mem {n : ℕ} (U : Link 4 n → SU2)
    (a : Site 4 n → ℝ) (l : Link 4 n) (hl : l∉weightedLinkSupport a) :
    weightedWilsonForce U a l=0 := by
  let ξ : Link 4 n → ℍ:=fun k=>if k=l then weightedWilsonForce U a l else 0
  have hleft : (∑p : Plaquette 4 n,a p.1*plaquetteLeftDerivative
      (fun i=>U (linkAt p i)) (fun i=>ξ (linkAt p i)))=0 := by
    apply sum_eq_zero
    intro p _
    by_cases ha : a p.1=0
    · rw [ha,zero_mul]
    · have hξ : (fun i : Fin 4=>ξ (linkAt p i))=fun _=>0 := by
        funext i
        have hn : linkAt p i≠l := by
          intro he
          apply hl
          refine mem_filter.mpr ⟨mem_univ _,p,ha,?_⟩
          rw [←he]
          exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
        exact ite_eq_right hn
      rw [hξ]
      simp only [plaquetteLeftDerivative,inner_zero_left,zero_add,sub_zero,mul_zero]
  have hright : (∑k : Link 4 n,inner ℝ (ξ k) (weightedWilsonForce U a k))=
      ‖weightedWilsonForce U a l‖^2 := by
    rw [sum_eq_single l]
    · simp only [ξ,ite_eq_left rfl,real_inner_self_eq_norm_sq]
    · intro k _ hkl
      simp only [ξ,ite_eq_right hkl,inner_zero_left]
    · intro hn
      exact (hn (mem_univ l)).elim
  have he:=sum_weighted_plaquetteDerivative U a ξ
  rw [hleft,hright] at he
  apply norm_eq_zero.mp
  nlinarith only [he,norm_nonneg (weightedWilsonForce U a l)]

lemma linkShare_eq_zero_of_not_mem {n : ℕ} (a : Site 4 n → ℝ)
    (ha : ∀x,0≤a x) (l : Link 4 n) (hl : l∉weightedLinkSupport a) :
    linkShare (fun p=>a p.1) l=0 := by
  apply le_antisymm _ (linkShare_nonneg (fun p=>ha p.1) l)
  by_contra hn
  have hp : 0<linkShare (fun p=>a p.1) l := lt_of_not_ge hn
  obtain ⟨p,i,hp,he⟩:=linkShare_pos_parent (fun p=>ha p.1) l hp
  apply hl
  refine mem_filter.mpr ⟨mem_univ _,p,ne_of_gt hp,?_⟩
  rw [←he]
  exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

lemma weighted_chord_contacts_le {n : ℕ} (a : Site 4 n → ℝ) (V W : Link 4 n → SU2)
    (ha0 : ∀x,0≤a x) (ha1 : ∀x,a x≤1) :
    (∑p : Plaquette 4 n,a p.1*∑i : Fin 4,‖quaternion (V (linkAt p i))-quaternion (W (linkAt p i))‖^2)≤
      6*weightedChordEnergy a V W := by
  let f : Link 4 n → ℝ:=fun l=>‖quaternion (V l)-quaternion (W l)‖^2
  have hp (l : Link 4 n) : linkShare (fun p=>a p.1) l*f l≤
      if l∈weightedLinkSupport a then f l else 0 := by
    by_cases hl : l∈weightedLinkSupport a
    · rw [ite_eq_left hl]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (linkShare_le_one (fun p=>ha1 p.1) l) (sq_nonneg _)
    · rw [ite_eq_right hl,linkShare_eq_zero_of_not_mem a ha0 l hl,zero_mul]
  have h:=sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>hp l)
  have he:=linkShare_pairing (fun p=>a p.1) f
  change (∑l,linkShare (fun p=>a p.1) l*f l)≤weightedChordEnergy a V W at h
  nlinarith only [he,h]

/-- Retained-field force is subtracted exactly; chord costs remain spatially local. -/
theorem forceCorrectedAction_comparison {n : ℕ} (V W : Link 4 n → SU2)
    (a : Site 4 n → ℝ) (ha0 : ∀x,0≤a x) (ha1 : ∀x,a x≤1) {K : ℝ} (hK : 0<K) :
    forceCorrectedAction V a (1/K)≤weightedWilsonAction W (fun p=>a p.1)+
      (K/4+12)*weightedChordEnergy a W V := by
  have hp (l : Link 4 n) : -inner ℝ (relativeScore (W l) (V l)) (weightedWilsonForce V a l)≤
      ‖weightedWilsonForce V a l‖^2/K+
        (K/4)*(if l∈weightedLinkSupport a then ‖quaternion (W l)-quaternion (V l)‖^2 else 0) := by
    by_cases hl : l∈weightedLinkSupport a
    · rw [ite_eq_left hl]
      have hi : -inner ℝ (relativeScore (W l) (V l)) (weightedWilsonForce V a l)≤
          ‖relativeScore (W l) (V l)‖*‖weightedWilsonForce V a l‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      have hy:=young_product (a:=‖relativeScore (W l) (V l)‖) (b:=‖weightedWilsonForce V a l‖) hK
      have hs:=mul_le_mul_of_nonneg_left (relativeScore_sq_le (W l) (V l))
        (div_nonneg hK.le (by norm_num : (0:ℝ)≤4))
      linarith only [hi,hy,hs]
    · rw [weightedWilsonForce_eq_zero_of_not_mem V a l hl,inner_zero_right,neg_zero,norm_zero,
        zero_pow (by decide : (2:ℕ)≠0),zero_div,ite_eq_right hl,mul_zero,add_zero]
  have h:=sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>hp l)
  simp only [sum_neg_distrib,sum_add_distrib,←sum_div,←mul_sum] at h
  change -(∑l : Link 4 n,inner ℝ (relativeScore (W l) (V l)) (weightedWilsonForce V a l))≤
    weightedPlaquetteForceEnergy V a/K+(K/4)*weightedChordEnergy a W V at h
  have ht:=weighted_action_comparison_reverse V W a ha0
  have hc:=weighted_chord_contacts_le a W V ha0 ha1
  unfold forceCorrectedAction
  rw [show (1/K)*weightedPlaquetteForceEnergy V a=weightedPlaquetteForceEnergy V a/K by ring]
  nlinarith only [h,ht,hc]

lemma boundaryEnergy_square_le {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (hw : ∀x,|w x|≤1) (c : Site 4 n) (F : Form n) :
    boundaryEnergy U (fun x=>(w x)^2) c F≤4*boundaryEnergy U w c F := by
  rw [boundaryEnergy_eq,boundaryEnergy_eq]
  simp only [mul_sum]
  apply sum_le_sum
  intro μ _
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro x _
  have hab : |w (x+step μ-c)+w (x-c)|≤2 :=
    (abs_add_le _ _).trans (by linarith only [hw (x+step μ-c),hw (x-c)])
  have hs : (w (x+step μ-c)+w (x-c))^2≤4 := by
    have hh:=(sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤2)).mpr hab
    simpa only [sq_abs,show (2:ℝ)^2=4 by norm_num] using hh
  have hm:=mul_le_mul_of_nonneg_left hs (sq_nonneg (w (x+step μ-c)-w (x-c)))
  have he : ((w (x+step μ-c))^2-(w (x-c))^2)^2=
      (w (x+step μ-c)-w (x-c))^2*(w (x+step μ-c)+w (x-c))^2 := by ring
  have hsq : ((w (x+step μ-c))^2-(w (x-c))^2)^2≤4*(w (x+step μ-c)-w (x-c))^2 := by
    rw [he]
    nlinarith only [hm]
  have h:=mul_le_mul_of_nonneg_right hsq (add_nonneg (sq_nonneg ‖F i (x+step μ)‖) (sq_nonneg ‖F i x‖))
  nlinarith only [h]

lemma cutoffForceEnergy_square_le {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (hw : ∀x,|w x|≤1) (c : Site 4 n) :
    cutoffForceEnergy U (fun x=>(w x)^2) c≤cutoffForceEnergy U w c := by
  apply sum_le_sum
  intro μ _
  apply sum_le_sum
  intro x _
  have hs : (w (x-c))^2≤1 := by
    have h:=(sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).mpr (hw (x-c))
    simpa only [sq_abs,one_pow] using h
  have hp:=mul_le_mul_of_nonneg_left hs (sq_nonneg (w (x-c)))
  have hpow : ((w (x-c))^2)^2≤(w (x-c))^2 := by nlinarith only [hp]
  exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)

/-- The actual weighted force includes every cutoff contact, without a Bianchi remainder. -/
theorem squared_cutoff_weighted_force_le {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (hw : ∀x,|w x|≤1) (c : Site 4 n) :
    weightedPlaquetteForceEnergy U (fun x=>(w (x-c))^2)≤
      2*cutoffForceEnergy U w c+288*boundaryEnergy U w c (curvature U) := by
  let z : Site 4 n → ℝ:=fun x=>(w x)^2
  have he : weightedCurvature U (fun x=>(w (x-c))^2)=cutoffForm z c (curvature U) := rfl
  have hE : weightedPlaquetteForceEnergy U (fun x=>(w (x-c))^2)≤
      2*cutoffForceEnergy U z c+72*backwardBoundaryEnergy U z c (curvature U) := by
    rw [weightedPlaquetteForceEnergy_eq,he]
    have hd (i : Fin 4) : energy (divergence U (cutoffForm z c (curvature U)) i)≤
        2*energy (cutoff z c (divergence U (curvature U) i))+
          18*backwardBoundaryEnergy U z c (curvature U) := by
      rw [divergence_cutoff_product]
      have h:=energy_add_le (cutoff z c (divergence U (curvature U) i))
        (divergenceCutoffError U z c (curvature U) i)
      have hb:=divergenceCutoffError_energy_le U z c (curvature U) i
      linarith only [h,hb]
    have h:=sum_le_sum (fun i (_ : i∈(univ : Finset (Fin 4)))=>hd i)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
    have hF : (∑i : Fin 4,energy (cutoff z c (divergence U (curvature U) i)))=cutoffForceEnergy U z c := by
      simp only [energy_cutoff_eq,divergence_curvature,cutoffForceEnergy]
    rw [hF] at h
    linarith only [h]
  have hF:=cutoffForceEnergy_square_le U w hw c
  have hB:=boundaryEnergy_square_le U w hw c (curvature U)
  have hforward:=forwardBoundaryEnergy_nonneg U z c (curvature U)
  have hback : backwardBoundaryEnergy U z c (curvature U)≤4*boundaryEnergy U w c (curvature U) := by
    change boundaryEnergy U z c (curvature U)≤_ at hB
    unfold boundaryEnergy at hB ⊢
    linarith only [hB,hforward]
  change cutoffForceEnergy U z c≤cutoffForceEnergy U w c at hF
  linarith only [hE,hF,hback]

lemma weightedLinkSupport_mono {n : ℕ} {a b : Site 4 n → ℝ}
    (ha : ∀x,0≤a x) (hab : ∀x,a x≤b x) : weightedLinkSupport a⊆weightedLinkSupport b := by
  intro l hl
  obtain ⟨_,p,hp,hlp⟩:=mem_filter.mp hl
  have hpos : 0<a p.1:=lt_of_le_of_ne (ha p.1) (Ne.symm hp)
  exact mem_filter.mpr ⟨mem_univ _,p,ne_of_gt (hpos.trans_le (hab p.1)),hlp⟩

lemma weightedChordEnergy_mono {n : ℕ} {a b : Site 4 n → ℝ}
    (ha : ∀x,0≤a x) (hab : ∀x,a x≤b x) (V W : Link 4 n → SU2) :
    weightedChordEnergy a V W≤weightedChordEnergy b V W := by
  apply sum_le_sum
  intro l _
  by_cases hl : l∈weightedLinkSupport a
  · rw [ite_eq_left hl,ite_eq_left (weightedLinkSupport_mono ha hab hl)]
  · rw [ite_eq_right hl]
    split_ifs <;> positivity

/-- The local variational comparison action; no density is modified. -/
def localEnvelope {n : ℕ} (K : ℝ) (a : Site 4 n → ℝ) (V : Link 4 n → SU2) : ℝ :=
  sInf (Set.range (fun W : Link 4 n → SU2=>
    weightedWilsonAction W (fun p=>a p.1)+(K/4+12)*weightedChordEnergy a W V))

lemma localEnvelope_bddBelow {n : ℕ} {K : ℝ} (hK : 0≤K) (a : Site 4 n → ℝ)
    (ha : ∀x,0≤a x) (V : Link 4 n → SU2) :
    BddBelow (Set.range (fun W : Link 4 n → SU2=>
      weightedWilsonAction W (fun p=>a p.1)+(K/4+12)*weightedChordEnergy a W V)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨W,rfl⟩
  exact add_nonneg (sum_nonneg (fun p _=>mul_nonneg (ha p.1) (potential_bounds _).1))
    (mul_nonneg (by linarith only [hK]) (sum_nonneg (fun _ _=>by split_ifs <;> positivity)))

lemma localEnvelope_le_competitor {n : ℕ} {K : ℝ} (hK : 0≤K)
    (a : Site 4 n → ℝ) (ha : ∀x,0≤a x) (V W : Link 4 n → SU2) :
    localEnvelope K a V≤weightedWilsonAction W (fun p=>a p.1)+(K/4+12)*weightedChordEnergy a W V := by
  exact csInf_le (localEnvelope_bddBelow hK a ha V) (Set.mem_range_self W)

lemma forceCorrectedAction_le_localEnvelope {n : ℕ} {K : ℝ} (hK : 0<K)
    (a : Site 4 n → ℝ) (ha0 : ∀x,0≤a x) (ha1 : ∀x,a x≤1) (V : Link 4 n → SU2) :
    forceCorrectedAction V a (1/K)≤localEnvelope K a V := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨W,rfl⟩
  exact forceCorrectedAction_comparison V W a ha0 ha1 hK

lemma localEnvelope_le_action {n : ℕ} {K : ℝ} (hK : 0≤K)
    (a : Site 4 n → ℝ) (ha : ∀x,0≤a x) (V : Link 4 n → SU2) :
    localEnvelope K a V≤weightedWilsonAction V (fun p=>a p.1) := by
  have h:=localEnvelope_le_competitor hK a ha V V
  simpa only [weightedChordEnergy,sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0),
    ite_self,sum_const_zero,mul_zero,add_zero] using h

theorem localEnvelope_bounds {n : ℕ} {K : ℝ} (hK : 96≤K)
    (a : Site 4 n → ℝ) (ha0 : ∀x,0≤a x) (ha1 : ∀x,a x≤1) (V : Link 4 n → SU2) :
    (1/2:ℝ)*weightedWilsonAction V (fun p=>a p.1)≤localEnvelope K a V ∧
      localEnvelope K a V≤weightedWilsonAction V (fun p=>a p.1) := by
  have hKpos : 0<K:=by linarith only [hK]
  have hε : 1/K≤1/96 := (div_le_div_iff₀ hKpos (by norm_num : (0:ℝ)<96)).mpr (by linarith only [hK])
  exact ⟨((forceCorrectedAction_bounds V a ha0 ha1 (by positivity) hε).1).trans
    (forceCorrectedAction_le_localEnvelope hKpos a ha0 ha1 V),localEnvelope_le_action hKpos.le a ha0 V⟩

/-- Enlarging the actual spatial weight can only increase the envelope. -/
theorem localEnvelope_mono {n : ℕ} {K : ℝ} (hK : 0≤K) {a b : Site 4 n → ℝ}
    (ha : ∀x,0≤a x) (hab : ∀x,a x≤b x) (V : Link 4 n → SU2) :
    localEnvelope K a V≤localEnvelope K b V := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨W,rfl⟩
  have h1:=localEnvelope_le_competitor hK a ha V W
  have h2 : weightedWilsonAction W (fun p=>a p.1)≤weightedWilsonAction W (fun p=>b p.1) :=
    sum_le_sum (fun p _=>mul_le_mul_of_nonneg_right (hab p.1) (potential_bounds _).1)
  have h3:=mul_le_mul_of_nonneg_left (weightedChordEnergy_mono ha hab W V)
    (by linarith only [hK] : 0≤K/4+12)
  exact h1.trans (add_le_add h2 h3)

end Mettapedia.QuantumTheory.YangMills.WilsonWeightedAction
