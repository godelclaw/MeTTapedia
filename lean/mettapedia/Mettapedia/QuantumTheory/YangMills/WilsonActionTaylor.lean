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

A separate signed expansion uses the four relative increments transported
to one reference vertex. If the reference plaquette holonomy is identity,
the actual potential is one half the squared imaginary linear sum plus
the signed ordered cubic, with error at most 36 times the sum of relative
chord fourth powers. No chart restriction is imposed. The cubic has an
exact linear-curl factor, is odd under simultaneous increment negation,
and is nonzero for actual unit-quaternion data. Its absolute value is at
most three halves times that linear norm and the four-link relative
quadratic mass. Hence one quarter of the squared linear norm is at most
the actual potential plus 45 times the relative chord fourth-power sum. Relative factors transform
by one common conjugation under loop gauges, and the coefficients preserve
that common frame. Squared beta-normalized errors are bounded by
5184/beta^2 times four normalized eighth moments. The imaginary linear
sum is not asserted to be affine in logarithmic coordinates, and no
smallness or parity of an actual generated measure is assumed.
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


/-! ## Signed cubic plaquette expansion with a quartic remainder -/

section SignedPlaquette
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
attribute [local fun_prop] Quaternion.continuous_im Quaternion.continuous_re

def orderedPairs (q : Fin 4 → ℍ) : ℍ:=
  q 0*q 1+q 0*q 2+q 0*q 3+q 1*q 2+q 1*q 3+q 2*q 3

def orderedTriples (q : Fin 4 → ℍ) : ℍ:=
  q 0*q 1*q 2+q 0*q 1*q 3+q 0*q 2*q 3+q 1*q 2*q 3

lemma ordered_product4_expansion (h : Fin 4 → ℍ) :
    product4 (fun i=>1+h i)=1+(∑i,h i)+orderedPairs h+orderedTriples h+product4 h :=by
  simp only [product4,orderedPairs,orderedTriples,Fin.sum_univ_four]
  noncomm_ring

lemma pure_inner_eq_neg_re (x y : ℍ) (hx : x.re=0) (hy : y.re=0) :
    inner ℝ x y=-(x*y).re :=by
  simp [Quaternion.inner_def,Quaternion.re_mul,hx,hy]
  ring

/-- The ordered cubic has a linear curl factor; all trace order is retained. -/
lemma ordered_cubic_eq_inner (q : Fin 4 → ℍ) (hq : ∀i,(q i).re=0) :
    -(orderedTriples q).re=inner ℝ (∑i,q i) (orderedPairs q).im :=by
  simp [orderedTriples,orderedPairs,Fin.sum_univ_four,Quaternion.inner_def,
    Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,hq]
  ring

lemma ordered_cubic_neg (q : Fin 4 → ℍ) :
    -(orderedTriples (fun i=>-q i)).re= -(-(orderedTriples q).re) :=by
  simp [orderedTriples]
  ring

lemma pure_sum_norm_sq (q : Fin 4 → ℍ) (hq : ∀i,(q i).re=0) :
    ‖∑i,q i‖^2=(∑i,‖q i‖^2)-2*(orderedPairs q).re :=by
  simp only [Fin.sum_univ_four,norm_add_sq_real,inner_add_left]
  simp_rw [pure_inner_eq_neg_re _ _ (hq _) (hq _)]
  simp only [orderedPairs,Quaternion.re_add]
  ring

lemma pair_chord_real (q : Fin 4 → ℍ) :
    (orderedPairs (fun i=>q i-1)).re=(orderedPairs (fun i=>(q i).im)).re+
      ((q 0).re-1)*((q 1).re-1)+((q 0).re-1)*((q 2).re-1)+((q 0).re-1)*((q 3).re-1)+
      ((q 1).re-1)*((q 2).re-1)+((q 1).re-1)*((q 3).re-1)+((q 2).re-1)*((q 3).re-1) :=by
  simp [orderedPairs,Quaternion.re_mul]
  ring

lemma unit_im_norm_sq (v : SU2) :
    ‖(quaternion v).im‖^2=2*potential v-(potential v)^2 :=by
  have h:=norm_sq_eq_real_im (quaternion v)
  rw [norm_quaternion] at h
  simp only [Thermal.potential_eq,scalar_eq_quaternion_re]
  nlinarith only [h]

lemma norm_im_le_chord (q : ℍ) : ‖q.im‖≤‖q-1‖ :=by
  have h:=norm_sq_eq_real_im (q-1)
  simp only [Quaternion.im_sub,Quaternion.im_one,sub_zero] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  nlinarith only [h,sq_nonneg (q-1).re]

lemma norm_unit_normal_error (v : SU2) :
    ‖quaternion v-1-(quaternion v).im‖=(1/2:ℝ)*‖quaternion v-1‖^2 :=by
  simpa [relativeScore] using norm_relative_increment_error v 1

lemma norm_product3_error (h x : Fin 3 → ℍ) {r : ℝ} (hr : 0≤r)
    (hh : ∀i,‖h i‖≤r) (hx : ∀i,‖x i‖≤r)
    (he : ∀i,‖h i-x i‖≤r^2/2) :
    ‖h 0*h 1*h 2-x 0*x 1*x 2‖≤(3/2:ℝ)*r^4 :=by
  have hid : h 0*h 1*h 2-x 0*x 1*x 2=
      (h 0-x 0)*h 1*h 2+x 0*(h 1-x 1)*h 2+x 0*x 1*(h 2-x 2) :=by noncomm_ring
  rw [hid]
  calc
    _≤‖(h 0-x 0)*h 1*h 2‖+‖x 0*(h 1-x 1)*h 2‖+‖x 0*x 1*(h 2-x 2)‖ :=by
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _≤(r^2/2)*r*r+r*(r^2/2)*r+r*r*(r^2/2) :=by
      simp only [norm_mul]
      gcongr
      all_goals with_reducible_and_instances first | exact he _ | exact hh _ | exact hx _
    _=_ :=by ring


lemma abs_re_le_quaternion_norm (q : ℍ) : |q.re|≤‖q‖ :=by
  have h:=norm_sq_eq_real_im q
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs]
  nlinarith only [h,sq_nonneg ‖q.im‖]

/-- A global quartic error for the actual ordered product, with the signed
cubic retained. There is no chart or small-field premise. -/
theorem ordered_wilson_quartic_remainder (w : Fin 4 → SU2) {r : ℝ} (hr : 0≤r)
    (hw : ∀i,‖quaternion (w i)-1‖≤r) :
    |potential (w 0*w 1*w 2*w 3)-(1/2:ℝ)*‖∑i,(quaternion (w i)).im‖^2+
      (orderedTriples (fun i=>(quaternion (w i)).im)).re|≤9*r^4 :=by
  let q : Fin 4 → ℍ:=fun i=>quaternion (w i)
  let h : Fin 4 → ℍ:=fun i=>q i-1
  let x : Fin 4 → ℍ:=fun i=>(q i).im
  let p : Fin 4 → ℝ:=fun i=>potential (w i)
  have hp (i : Fin 4) : (q i).re-1= -p i :=by
    simp only [q,p,Thermal.potential_eq,scalar_eq_quaternion_re]
    ring
  have hN (i : Fin 4) : ‖x i‖^2=2*p i-(p i)^2:=unit_im_norm_sq (w i)
  have hh (i : Fin 4) : ‖h i‖≤r:=hw i
  have hx (i : Fin 4) : ‖x i‖≤r:=(norm_im_le_chord (q i)).trans (hw i)
  have herr (i : Fin 4) : ‖h i-x i‖≤r^2/2 :=by
    rw [show h i-x i=quaternion (w i)-1-(quaternion (w i)).im from rfl,
      norm_unit_normal_error]
    have hs:=(sq_le_sq₀ (norm_nonneg _) hr).mpr (hw i)
    nlinarith only [hs]
  have hprod : product4 q=1+(∑i,h i)+orderedPairs h+orderedTriples h+product4 h :=by
    simpa only [h,add_sub_cancel] using ordered_product4_expansion h
  have hRe:=congrArg (fun q : ℍ=>q.re) hprod
  have hP:=pair_chord_real q
  have hL:=pure_sum_norm_sq x (fun _=>Quaternion.re_im _)
  have hsum : (∑i,h i).re= -(∑i,p i) :=by
    simp only [Fin.sum_univ_four,Quaternion.re_add,h,Quaternion.re_sub,Quaternion.re_one]
    simp_rw [hp]
    ring
  have he : potential (w 0*w 1*w 2*w 3)-(1/2:ℝ)*‖∑i,x i‖^2+(orderedTriples x).re=
      (1/2:ℝ)*(∑i,(p i)^2)-
        (p 0*p 1+p 0*p 2+p 0*p 3+p 1*p 2+p 1*p 3+p 2*p 3)-
        (orderedTriples h-orderedTriples x).re-(product4 h).re :=by
    have hv : potential (w 0*w 1*w 2*w 3)=1-(product4 q).re :=by
      simp only [Thermal.potential_eq,scalar_eq_quaternion_re,quaternion_mul,product4,q]
    rw [hv]
    simp only [Quaternion.re_add,Quaternion.re_one] at hRe
    rw [hsum] at hRe
    simp_rw [hp] at hP
    change (orderedPairs h).re=_ at hP
    simp only [Fin.sum_univ_four] at hRe hL ⊢
    simp only [Quaternion.re_sub]
    nlinarith only [hRe,hP,hL,hN 0,hN 1,hN 2,hN 3]
  have hpb (i : Fin 4) : p i≤r^2/2 :=by
    have heq:=norm_quaternion_sub_one_sq (w i)
    have hs:=(sq_le_sq₀ (norm_nonneg _) hr).mpr (hw i)
    nlinarith only [heq,hs]
  have hpn (i : Fin 4) : 0≤p i:=(potential_bounds (w i)).1
  have hpp (i k : Fin 4) : p i*p k≤r^4/4 :=by
    have he:=mul_le_mul (hpb i) (hpb k) (hpn k) (div_nonneg (sq_nonneg r) (by norm_num))
    nlinarith only [he]
  have hppn (i k : Fin 4) : 0≤p i*p k:=mul_nonneg (hpn i) (hpn k)
  have hE : |(1/2:ℝ)*(∑i,(p i)^2)-
      (p 0*p 1+p 0*p 2+p 0*p 3+p 1*p 2+p 1*p 3+p 2*p 3)|≤2*r^4 :=by
    simp only [Fin.sum_univ_four]
    apply abs_le.mpr
    constructor <;> nlinarith only [hpp 0 0,hpp 1 1,hpp 2 2,hpp 3 3,
      hpp 0 1,hpp 0 2,hpp 0 3,hpp 1 2,hpp 1 3,hpp 2 3,
      hppn 0 1,hppn 0 2,hppn 0 3,hppn 1 2,hppn 1 3,hppn 2 3,
      sq_nonneg (p 0),sq_nonneg (p 1),sq_nonneg (p 2),sq_nonneg (p 3)]
  have ht (i k l : Fin 4) : ‖h i*h k*h l-x i*x k*x l‖≤(3/2:ℝ)*r^4 :=by
    exact norm_product3_error ![h i,h k,h l] ![x i,x k,x l] hr
      (by intro j;fin_cases j <;> exact hh _)
      (by intro j;fin_cases j <;> exact hx _)
      (by intro j;fin_cases j <;> exact herr _)
  have hT : ‖orderedTriples h-orderedTriples x‖≤6*r^4 :=by
    calc
      _=‖(h 0*h 1*h 2-x 0*x 1*x 2)+(h 0*h 1*h 3-x 0*x 1*x 3)+
          (h 0*h 2*h 3-x 0*x 2*x 3)+(h 1*h 2*h 3-x 1*x 2*x 3)‖ :=by
        congr 1
        unfold orderedTriples
        abel
      _≤‖h 0*h 1*h 2-x 0*x 1*x 2‖+‖h 0*h 1*h 3-x 0*x 1*x 3‖+
          ‖h 0*h 2*h 3-x 0*x 2*x 3‖+‖h 1*h 2*h 3-x 1*x 2*x 3‖ :=by
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact norm_add_le _ _
      _≤_ :=by linarith only [ht 0 1 2,ht 0 1 3,ht 0 2 3,ht 1 2 3]
  have hQ : ‖product4 h‖≤r^4 :=by
    simp only [product4,norm_mul]
    calc
      _≤r*r*r*r :=by gcongr <;> exact hh _
      _=_ :=by ring
  change |potential (w 0*w 1*w 2*w 3)-(1/2:ℝ)*‖∑i,x i‖^2+(orderedTriples x).re|≤_
  rw [he]
  have ha (a b c : ℝ) : |a-b-c|≤|a|+|b|+|c| :=by
    have h1 : |a-b-c|≤|a-b|+|c|:=by simpa only [Real.norm_eq_abs] using norm_sub_le (a-b) c
    have h2 : |a-b|≤|a|+|b|:=by simpa only [Real.norm_eq_abs] using norm_sub_le a b
    linarith only [h1,h2]
  have hab:=ha ((1/2:ℝ)*(∑i,(p i)^2)-
    (p 0*p 1+p 0*p 2+p 0*p 3+p 1*p 2+p 1*p 3+p 2*p 3))
    (orderedTriples h-orderedTriples x).re (product4 h).re
  have hrT:=(abs_re_le_quaternion_norm (orderedTriples h-orderedTriples x)).trans hT
  have hrQ:=(abs_re_le_quaternion_norm (product4 h)).trans hQ
  linarith only [hab,hE,hrT,hrQ]



/-- Ordered reference transports to the initial vertex. -/
def loopPrefix (w : Fin 4 → SU2) : Fin 4 → SU2:=![1,w 0,w 0*w 1,w 0*w 1*w 2]

/-- Relative increments, all in the same initial-vertex frame. -/
def alignedFactors (v w : Fin 4 → SU2) (i : Fin 4) : SU2:=
  loopPrefix w i*(v i*(w i)⁻¹)*(loopPrefix w i)⁻¹

lemma alignedFactors_product (v w : Fin 4 → SU2) :
    alignedFactors v w 0*alignedFactors v w 1*alignedFactors v w 2*alignedFactors v w 3=
      (v 0*v 1*v 2*v 3)*(w 0*w 1*w 2*w 3)⁻¹ :=by
  simp [alignedFactors,loopPrefix]
  group

lemma alignedFactors_chord (v w : Fin 4 → SU2) (i : Fin 4) :
    ‖quaternion (alignedFactors v w i)-1‖=‖quaternion (v i)-quaternion (w i)‖ :=by
  rw [alignedFactors,quaternion_conjugate_chord,norm_mul,norm_mul,
    norm_quaternion,Quaternion.norm_star,norm_quaternion,one_mul,mul_one]
  exact norm_relative_chord _ _

/-- Gauge action on four oriented edges of a closed loop. -/
def loopGauge (g u : Fin 4 → SU2) (i : Fin 4) : SU2:=g i*u i*(g (i+1))⁻¹

lemma alignedFactors_gauge (g v w : Fin 4 → SU2) (i : Fin 4) :
    alignedFactors (loopGauge g v) (loopGauge g w) i=
      g 0*alignedFactors v w i*(g 0)⁻¹ :=by
  fin_cases i <;> simp [alignedFactors,loopPrefix,loopGauge] <;> group

/-- The original four links in plaquette order, with the last two reversed. -/
def orientedLinks (v : Fin 4 → SU2) : Fin 4 → SU2:=![v 0,v 1,(v 2)⁻¹,(v 3)⁻¹]

lemma orientedLinks_chord (v w : Fin 4 → SU2) (i : Fin 4) :
    ‖quaternion (orientedLinks v i)-quaternion (orientedLinks w i)‖=
      ‖quaternion (v i)-quaternion (w i)‖ :=by
  fin_cases i
  · rfl
  · rfl
  · change ‖quaternion ((v 2)⁻¹)-quaternion ((w 2)⁻¹)‖=_
    rw [SU2WilsonAveragedLinearization.quaternion_inv_star,SU2WilsonAveragedLinearization.quaternion_inv_star,←star_sub,norm_star]
    rfl
  · change ‖quaternion ((v 3)⁻¹)-quaternion ((w 3)⁻¹)‖=_
    rw [SU2WilsonAveragedLinearization.quaternion_inv_star,SU2WilsonAveragedLinearization.quaternion_inv_star,←star_sub,norm_star]
    rfl

def plaquetteLinear (v w : Fin 4 → SU2) : ℍ:=
  ∑i,(quaternion (alignedFactors (orientedLinks v) (orientedLinks w) i)).im

def plaquetteCubic (v w : Fin 4 → SU2) : ℝ:=
  -(orderedTriples (fun i=>(quaternion (alignedFactors (orientedLinks v) (orientedLinks w) i)).im)).re

lemma plaquetteCubic_eq_inner (v w : Fin 4 → SU2) :
    plaquetteCubic v w=inner ℝ (plaquetteLinear v w)
      (orderedPairs (fun i=>(quaternion (alignedFactors (orientedLinks v) (orientedLinks w) i)).im)).im :=
  ordered_cubic_eq_inner _ (fun _=>Quaternion.re_im _)

lemma plaquetteCubic_eq_zero_of_linear_eq_zero (v w : Fin 4 → SU2)
    (h : plaquetteLinear v w=0) : plaquetteCubic v w=0 :=by
  rw [plaquetteCubic_eq_inner,h,inner_zero_left]

/-- Global actual Wilson expansion about a flat reference plaquette.
The covariance-scale remainder is paid by four relative fourth moments. -/
theorem plaquette_signed_quartic_remainder (v w : Fin 4 → SU2) (hw : holonomy w=1) :
    |potential (holonomy v)-(1/2:ℝ)*‖plaquetteLinear v w‖^2-plaquetteCubic v w|≤
      36*∑i,‖quaternion (v i)-quaternion (w i)‖^4 :=by
  let a : Fin 4 → ℝ:=fun i=>‖quaternion (v i)-quaternion (w i)‖^2
  let r:=Real.sqrt (∑i,a i)
  have ha (i : Fin 4) : 0≤a i:=sq_nonneg _
  have hs : 0≤∑i,a i:=sum_nonneg (fun i _=>ha i)
  have hr : 0≤r:=Real.sqrt_nonneg _
  have hr2 : r^2=∑i,a i:=Real.sq_sqrt hs
  have hv (i : Fin 4) : ‖quaternion (alignedFactors (orientedLinks v) (orientedLinks w) i)-1‖≤r :=by
    rw [alignedFactors_chord,orientedLinks_chord]
    apply (sq_le_sq₀ (norm_nonneg _) hr).mp
    rw [hr2]
    exact single_le_sum (fun k _=>ha k) (mem_univ i)
  have ht:=ordered_wilson_quartic_remainder (alignedFactors (orientedLinks v) (orientedLinks w)) hr hv
  have hp : alignedFactors (orientedLinks v) (orientedLinks w) 0*
      alignedFactors (orientedLinks v) (orientedLinks w) 1*
      alignedFactors (orientedLinks v) (orientedLinks w) 2*
      alignedFactors (orientedLinks v) (orientedLinks w) 3=holonomy v :=by
    rw [alignedFactors_product]
    change holonomy v*(holonomy w)⁻¹=holonomy v
    rw [hw,inv_one,mul_one]
  rw [hp] at ht
  have hj:=pow_sum_le_card_mul_sum_pow (s:=univ) (f:=a) (fun i _=>ha i) 1
  norm_num only [card_univ,Fintype.card_fin,Nat.cast_ofNat,Nat.reduceAdd,pow_one] at hj
  have hr4 : r^4=(∑i,a i)^2:=by rw [←hr2];ring
  have hs4 : (∑i,(a i)^2)=∑i,‖quaternion (v i)-quaternion (w i)‖^4:=by
    apply sum_congr rfl
    intro i _
    dsimp [a]
    ring
  rw [hs4] at hj
  have hb : 9*r^4≤36*∑i,‖quaternion (v i)-quaternion (w i)‖^4 :=by
    rw [hr4]
    linarith only [hj]
  simpa only [plaquetteLinear,plaquetteCubic,sub_neg_eq_add] using ht.trans hb



/-- Squared normalized Wilson errors require actual eighth moments after the
signed cubic is retained. No expectation or Gaussian replacement is used. -/
theorem scaled_signed_remainder_sq_le_eighth (v w : Fin 4 → SU2) (hw : holonomy w=1)
    {β : ℝ} (hβ : 0<β) :
    (β*potential (holonomy v)-β*((1/2:ℝ)*‖plaquetteLinear v w‖^2+plaquetteCubic v w))^2≤
      (5184/β^2)*∑i,(β*‖quaternion (v i)-quaternion (w i)‖^2)^4 :=by
  have h:=plaquette_signed_quartic_remainder v w hw
  have hs : 0≤36*∑i,‖quaternion (v i)-quaternion (w i)‖^4:=by positivity
  have hsq:=(sq_le_sq₀ (abs_nonneg _) hs).mpr h
  rw [sq_abs] at hsq
  have hj:=pow_sum_le_card_mul_sum_pow (s:=univ)
    (f:=fun i : Fin 4=>‖quaternion (v i)-quaternion (w i)‖^4) (fun i _=>by positivity) 1
  norm_num only [card_univ,Fintype.card_fin,Nat.cast_ofNat,Nat.reduceAdd,pow_one] at hj
  have hh : (potential (holonomy v)-((1/2:ℝ)*‖plaquetteLinear v w‖^2+plaquetteCubic v w))^2≤
      5184*∑i,‖quaternion (v i)-quaternion (w i)‖^8 :=by
    have he (a b c : ℝ) : a-b-c=a-(b+c):=by ring
    rw [he] at hsq
    have he8 : (∑i : Fin 4,(‖quaternion (v i)-quaternion (w i)‖^4)^2)=
        ∑i,‖quaternion (v i)-quaternion (w i)‖^8:=by apply sum_congr rfl;intro i _;ring
    rw [he8] at hj
    nlinarith only [hsq,hj]
  calc
    _=β^2*(potential (holonomy v)-((1/2:ℝ)*‖plaquetteLinear v w‖^2+plaquetteCubic v w))^2 :=by ring
    _≤β^2*(5184*∑i,‖quaternion (v i)-quaternion (w i)‖^8) :=mul_le_mul_of_nonneg_left hh (sq_nonneg β)
    _=_ :=by
      simp only [mul_pow,←mul_sum]
      field_simp [hβ.ne']



/-- The signed coefficient is invariant under a change of the common frame. -/
lemma orderedTriples_conjugate_re (g : SU2) (q : Fin 4 → ℍ) :
    (orderedTriples (fun i=>quaternion g*q i*star (quaternion g))).re=(orderedTriples q).re :=by
  have hg : star (quaternion g)*quaternion g=1:=by
    rw [Quaternion.star_mul_self,normSq_quaternion]
    rfl
  have he : orderedTriples (fun i=>quaternion g*q i*star (quaternion g))=
      quaternion g*orderedTriples q*star (quaternion g) :=by
    have hc (x y : ℍ) : (quaternion g*x*star (quaternion g))*(quaternion g*y*star (quaternion g))=
        quaternion g*(x*y)*star (quaternion g) :=by
      calc
        _=quaternion g*x*(star (quaternion g)*quaternion g)*y*star (quaternion g) :=by noncomm_ring
        _=_ :=by rw [hg];noncomm_ring
    simp only [orderedTriples,hc]
    noncomm_ring
  rw [he,unit_conjugate_re]


lemma orderedLinear_conjugate_norm (g : SU2) (q : Fin 4 → ℍ) :
    ‖∑i,quaternion g*q i*star (quaternion g)‖=‖∑i,q i‖ :=by
  have he : (∑i,quaternion g*q i*star (quaternion g))=
      quaternion g*(∑i,q i)*star (quaternion g) :=by simp only [mul_sum,sum_mul]
  rw [he,norm_mul,norm_mul,norm_quaternion,Quaternion.norm_star,norm_quaternion,one_mul,mul_one]

private lemma continuous_alignedImag (i : Fin 4) :
    Continuous (fun p : (Fin 4 → SU2) × (Fin 4 → SU2) =>
      (quaternion (alignedFactors (orientedLinks p.1) (orientedLinks p.2) i)).im) := by
  have hc : Continuous (fun p : (Fin 4 → SU2) × (Fin 4 → SU2) =>
      alignedFactors (orientedLinks p.1) (orientedLinks p.2) i) := by
    have links (k : Fin 4) : Continuous (fun w : Fin 4 → SU2 => orientedLinks w k) := by
      fin_cases k
      · exact continuous_apply 0
      · exact continuous_apply 1
      · exact (continuous_apply 2).inv
      · exact (continuous_apply 3).inv
    have initial : Continuous (fun w : Fin 4 → SU2 => loopPrefix (orientedLinks w) i) := by
      fin_cases i
      · exact continuous_const
      · exact links 0
      · exact (links 0).mul (links 1)
      · exact ((links 0).mul (links 1)).mul (links 2)
    have hpre : Continuous (fun p : (Fin 4 → SU2) × (Fin 4 → SU2) =>
        loopPrefix (orientedLinks p.2) i) := initial.comp continuous_snd
    exact (hpre.mul (((links i).comp continuous_fst).mul
      ((links i).comp continuous_snd).inv)).mul hpre.inv
  have h := Quaternion.continuous_im.comp (continuous_quaternion.comp hc)
  exact h

@[fun_prop] lemma continuous_plaquetteLinear :
    Continuous (fun p : (Fin 4 → SU2) × (Fin 4 → SU2)=>plaquetteLinear p.1 p.2) :=by
  have h := continuous_finsetSum (Finset.univ : Finset (Fin 4)) fun i _ =>
    continuous_alignedImag i
  exact h

@[fun_prop] lemma continuous_plaquetteCubic :
    Continuous (fun p : (Fin 4 → SU2) × (Fin 4 → SU2)=>plaquetteCubic p.1 p.2) :=by
  have h (i j k : Fin 4) := ((continuous_alignedImag i).mul
    (continuous_alignedImag j)).mul (continuous_alignedImag k)
  have ht := (((h 0 1 2).add (h 0 1 3)).add (h 0 2 3)).add (h 1 2 3)
  have hc := (Quaternion.continuous_re.comp ht).neg
  exact hc


/-- This cubic term is nonzero for actual unit-quaternion plaquette data. -/
theorem exists_plaquetteCubic_ne_zero : ∃v : Fin 4 → SU2,plaquetteCubic v (fun _=>1)≠0 :=by
  have hunit (q : ℍ) (h : Quaternion.normSq q=1) : ‖q‖=1 :=by
    have hh:=Quaternion.normSq_eq_norm_mul_self q
    rw [h] at hh
    nlinarith only [hh,norm_nonneg q]
  let I : SU2:=⟨matrix (⟨0,1,0,0⟩ : ℍ),matrix_mem _ (hunit _ (by norm_num [Quaternion.normSq_def']))⟩
  let J : SU2:=⟨matrix (⟨0,0,1,0⟩ : ℍ),matrix_mem _ (hunit _ (by norm_num [Quaternion.normSq_def']))⟩
  let K : SU2:=⟨matrix (⟨0,0,0,1⟩ : ℍ),matrix_mem _ (hunit _ (by norm_num [Quaternion.normSq_def']))⟩
  refine ⟨![I,J,K⁻¹,1],?_⟩
  have he : plaquetteCubic ![I,J,K⁻¹,1] (fun _=>1)=1 :=by
    norm_num [plaquetteCubic,alignedFactors,loopPrefix,orientedLinks,orderedTriples,I,J,K,
      quaternion,matrix,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
  rw [he]
  norm_num



lemma orderedPairs_im_eq_half_commutators (q : Fin 4 → ℍ) (hq : ∀i,(q i).re=0) :
    (orderedPairs q).im=(1/2:ℝ) •
      ((q 0*q 1-q 1*q 0)+(q 0*q 2-q 2*q 0)+(q 0*q 3-q 3*q 0)+
        (q 1*q 2-q 2*q 1)+(q 1*q 3-q 3*q 1)+(q 2*q 3-q 3*q 2)) :=by
  apply Quaternion.ext <;>
    simp [orderedPairs,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,hq] <;> ring

lemma norm_orderedPairs_le (q : Fin 4 → ℍ) :
    ‖orderedPairs q‖≤(3/2:ℝ)*∑i,‖q i‖^2 :=by
  have hp (i k : Fin 4) : ‖q i‖*‖q k‖≤(‖q i‖^2+‖q k‖^2)/2 :=by
    nlinarith only [sq_nonneg (‖q i‖-‖q k‖)]
  calc
    _≤‖q 0*q 1‖+‖q 0*q 2‖+‖q 0*q 3‖+‖q 1*q 2‖+‖q 1*q 3‖+‖q 2*q 3‖ :=by
      unfold orderedPairs
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact norm_add_le _ _
    _≤_ :=by
      simp only [norm_mul,Fin.sum_univ_four]
      linarith only [hp 0 1,hp 0 2,hp 0 3,hp 1 2,hp 1 3,hp 2 3]

lemma norm_quaternion_im_le (q : ℍ) : ‖q.im‖≤‖q‖ :=by
  have h:=norm_sq_eq_real_im q
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  nlinarith only [h,sq_nonneg q.re]

/-- The actual ordered cubic has a curvature factor and three-halves of
the four-link relative quadratic mass. -/
theorem plaquetteCubic_abs_le (v w : Fin 4 → SU2) :
    |plaquetteCubic v w|≤(3/2:ℝ)*‖plaquetteLinear v w‖*
      ∑i,‖quaternion (v i)-quaternion (w i)‖^2 :=by
  let x : Fin 4 → ℍ:=fun i=>(quaternion (alignedFactors (orientedLinks v) (orientedLinks w) i)).im
  have hx (i : Fin 4) : ‖x i‖≤‖quaternion (v i)-quaternion (w i)‖:=by
    have h:=norm_im_le_chord (quaternion (alignedFactors (orientedLinks v) (orientedLinks w) i))
    rw [alignedFactors_chord,orientedLinks_chord] at h
    exact h
  have hs : (∑i,‖x i‖^2)≤∑i,‖quaternion (v i)-quaternion (w i)‖^2:=by
    apply sum_le_sum
    intro i _
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hx i)
  rw [plaquetteCubic_eq_inner]
  calc
    _≤‖plaquetteLinear v w‖*‖(orderedPairs x).im‖:=abs_real_inner_le_norm _ _
    _≤‖plaquetteLinear v w‖*((3/2:ℝ)*∑i,‖x i‖^2):=
      mul_le_mul_of_nonneg_left ((norm_quaternion_im_le _).trans (norm_orderedPairs_le x)) (norm_nonneg _)
    _≤‖plaquetteLinear v w‖*((3/2:ℝ)*∑i,‖quaternion (v i)-quaternion (w i)‖^2):=by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num)) (norm_nonneg _)
    _=_ :=by ring


/-- A local physical quadratic lower bound, with its actual quartic error.
It does not require the cubic expectation to vanish. -/
theorem plaquette_quadratic_lower (v w : Fin 4 → SU2) (hw : holonomy w=1) :
    (1/4:ℝ)*‖plaquetteLinear v w‖^2≤potential (holonomy v)+
      45*∑i,‖quaternion (v i)-quaternion (w i)‖^4 :=by
  have hc:=plaquetteCubic_abs_le v w
  have he:=(abs_le.mp (plaquette_signed_quartic_remainder v w hw)).1
  let E:=∑i,‖quaternion (v i)-quaternion (w i)‖^2
  have hj:=pow_sum_le_card_mul_sum_pow (s:=univ)
    (f:=fun i : Fin 4=>‖quaternion (v i)-quaternion (w i)‖^2) (fun i _=>sq_nonneg _) 1
  norm_num only [card_univ,Fintype.card_fin,Nat.cast_ofNat,Nat.reduceAdd,pow_one] at hj
  have he4 : (∑i : Fin 4,(‖quaternion (v i)-quaternion (w i)‖^2)^2)=
      ∑i,‖quaternion (v i)-quaternion (w i)‖^4:=by apply sum_congr rfl;intro i _;ring
  rw [he4] at hj
  have hs:=sq_nonneg (‖plaquetteLinear v w‖/2-(3/2:ℝ)*E)
  have hcn:=neg_abs_le (plaquetteCubic v w)
  change |plaquetteCubic v w|≤(3/2:ℝ)*‖plaquetteLinear v w‖*E at hc
  change E^2≤_ at hj
  nlinarith only [hc,he,hs,hcn,hj]



end SignedPlaquette

#print axioms plaquette_quadratic_lower
#print axioms plaquetteCubic_abs_le
#print axioms plaquette_signed_quartic_remainder
#print axioms scaled_signed_remainder_sq_le_eighth
#print axioms alignedFactors_gauge
#print axioms exists_plaquetteCubic_ne_zero

end Mettapedia.QuantumTheory.YangMills.WilsonActionTaylor
