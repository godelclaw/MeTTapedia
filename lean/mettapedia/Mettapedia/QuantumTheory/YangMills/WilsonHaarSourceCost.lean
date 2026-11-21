import Mettapedia.QuantumTheory.YangMills.WilsonHaarSourceFlow
import Mettapedia.QuantumTheory.YangMills.WilsonCurvedActionTaylor
import Mettapedia.QuantumTheory.YangMills.WilsonRegionalMinimum

/-!
# Local action remainders and complete-cost tails for Haar source changes

For a supplied reference B, actionQuadratic is one half the squared
common-frame imaginary plaquette curl. The actual Wilson action minus this
quadratic form has a movement-dependent remainder:

  abs((S(U)-S(W))-(Q_B(U)-Q_B(W))) <=36*theta^2*sum chord(U,W).

Only affected plaquettes require flat reference holonomy and link chords
at most theta<=1. Outside them U and W agree, with no small-field condition.
The proof keeps the ordered quaternion cubic and quartic terms. No factor
proportional to spatial volume is introduced. Movement K*theta and
 theta=p/sqrt(beta) give72*K*p^3/sqrt(beta) after multiplication by the
finest Wilson coupling betaStart<=2*beta.

A separate global bound keeps the complete normalized history cost:
for0<=beta<=betaStart and alpha*beta=4*betaStart its variation is at most
78*betaStart times the sum of all free-group chord movements. Independent
reference coordinates preserve that history L1 distance exactly. Thus a
supplied spatial tail controls truncation of the full source defect when
both transformations agree on the source mark. All means, including zero,
and all reference group fields are covered by the pointwise tail bound.

The distance sums over every history variable. No depth-uniform covariance
column tail is inferred. The local normalized-kernel remainder, reference
quadratic-gain identification, retained mean/source-minimum costs and actual
bad-field/reference payment remain separate obligations. These estimates do
not prove the signed reserve or a nonlinear RG contraction.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Quaternion InnerProductSpace Classical
namespace Mettapedia.QuantumTheory.YangMills.WilsonHaarSourceCost
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedCurvature WilsonActionTaylor Finset

lemma norm_mul_difference (a b c d : ℍ) :
    ‖a*b-c*d‖≤‖a-c‖*‖b‖+‖c‖*‖b-d‖ := by
  have he : a*b-c*d=(a-c)*b+c*(b-d) := by noncomm_ring
  rw [he]
  simpa only [norm_mul] using norm_add_le ((a-c)*b) (c*(b-d))

lemma norm_product3_difference (a b c A B C : ℍ) {r : ℝ} (hr : 0≤r)
    (_ha : ‖a‖≤r) (hb : ‖b‖≤r) (hc : ‖c‖≤r)
    (hA : ‖A‖≤r) (hB : ‖B‖≤r) (_hC : ‖C‖≤r) :
    ‖a*b*c-A*B*C‖≤r^2*(‖a-A‖+‖b-B‖+‖c-C‖) := by
  have h := norm_mul_difference (a*b) c (A*B) C
  have h2 := norm_mul_difference a b A B
  have h2' : ‖a*b-A*B‖≤r*(‖a-A‖+‖b-B‖) := by
    calc
      _≤‖a-A‖*r+r*‖b-B‖ := h2.trans (by gcongr)
      _=_ := by ring
  have hAB : ‖A*B‖≤r^2 := by rw [norm_mul,pow_two];gcongr
  calc
    _≤(r*(‖a-A‖+‖b-B‖))*r+r^2*‖c-C‖ := h.trans (by gcongr)
    _=_ := by ring

lemma norm_product4_difference (a b : Fin 4→ℍ) {r : ℝ} (hr : 0≤r)
    (ha : ∀i,‖a i‖≤r) (hb : ∀i,‖b i‖≤r) :
    ‖product4 a-product4 b‖≤r^3*(∑i,‖a i-b i‖) := by
  have h3 := norm_product3_difference (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) hr
    (ha 0) (ha 1) (ha 2) (hb 0) (hb 1) (hb 2)
  have hb3 : ‖b 0*b 1*b 2‖≤r^3 := by simp only [norm_mul];calc
    _≤r*r*r := by gcongr <;> exact hb _
    _=_ := by ring
  have h := norm_mul_difference (a 0*a 1*a 2) (a 3) (b 0*b 1*b 2) (b 3)
  change ‖product4 a-product4 b‖≤_ at h
  calc
    _≤(r^2*(‖a 0-b 0‖+‖a 1-b 1‖+‖a 2-b 2‖))*r+r^3*‖a 3-b 3‖ := h.trans (by gcongr;exact ha _)
    _=_ := by simp only [Fin.sum_univ_four];ring

lemma normal_potential_difference (u v : SU2) {r : ℝ} (_hr : 0≤r)
    (hu : ‖quaternion u-1‖≤r) (hv : ‖quaternion v-1‖≤r) :
    |potential u-potential v|≤r*‖quaternion u-quaternion v‖ := by
  have hd : |‖quaternion u-1‖-‖quaternion v-1‖|≤‖quaternion u-quaternion v‖ := by
    simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (quaternion u-1) (quaternion v-1)
  have he : |‖quaternion u-1‖^2-‖quaternion v-1‖^2|≤
      (2*r)*‖quaternion u-quaternion v‖ := by
    calc
      _=|‖quaternion u-1‖-‖quaternion v-1‖| *(‖quaternion u-1‖+‖quaternion v-1‖) := by
        rw [←abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),←abs_mul]
        congr 1;ring
      _≤‖quaternion u-quaternion v‖*(2*r) := by gcongr;linarith only [hu,hv]
      _=_ := by ring
  rw [norm_quaternion_sub_one_sq,norm_quaternion_sub_one_sq,←mul_sub,abs_mul] at he
  norm_num at he
  linarith only [he]

def normal4 (p : Fin 4→ℝ) : ℝ :=
  (1/2:ℝ)*∑i,∑j,(if i=j then 1 else -1)*p i*p j

lemma normal4_lipschitz (p q : Fin 4→ℝ) {r : ℝ} (_hr : 0≤r)
    (hp : ∀i,|p i|≤r) (hq : ∀i,|q i|≤r) :
    |normal4 p-normal4 q|≤4*r*(∑i,|p i-q i|) := by
  have hpair (i j : Fin 4) : |p i*p j-q i*q j|≤r*(|p i-q i|+|p j-q j|) := by
    have he : p i*p j-q i*q j=(p i-q i)*p j+q i*(p j-q j) := by ring
    rw [he]
    calc
      _≤|(p i-q i)*p j|+|q i*(p j-q j)| := abs_add_le _ _
      _≤|p i-q i| *r+r*|p j-q j| := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hp j) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hq i) (abs_nonneg _))
      _=_ := by ring
  have hcoef (i j : Fin 4) : |(if i=j then (1:ℝ) else -1)*(p i*p j-q i*q j)|≤
      r*(|p i-q i|+|p j-q j|) := by
    rw [abs_mul]
    split_ifs <;> simpa using hpair i j
  have he : normal4 p-normal4 q=(1/2:ℝ)*∑i,∑j,
      (if i=j then 1 else -1)*(p i*p j-q i*q j) := by
    simp only [normal4,mul_sub,sum_sub_distrib,mul_assoc]
  rw [he,abs_mul]
  rw [show |(1/2:ℝ)|=1/2 by norm_num]
  calc
    _≤(1/2:ℝ)*(∑i,∑j,|(if i=j then (1:ℝ) else -1)*(p i*p j-q i*q j)|) := by
      gcongr
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _=>abs_sum_le_sum_abs _ _))
    _≤(1/2:ℝ)*(∑i,∑j,r*(|p i-q i|+|p j-q j|)) := by gcongr with i j;exact hcoef i j
    _=_ := by simp only [Fin.sum_univ_four];ring

lemma ordered_remainder_identity (w : Fin 4→SU2) :
    potential (w 0*w 1*w 2*w 3)-(1/2:ℝ)*‖∑i,(quaternion (w i)).im‖^2=
      normal4 (fun i=>potential (w i))-
      (orderedTriples (fun i=>quaternion (w i)-1)).re-
      (product4 (fun i=>quaternion (w i)-1)).re := by
  let q : Fin 4→ℍ:=fun i=>quaternion (w i)
  let h : Fin 4→ℍ:=fun i=>q i-1
  let x : Fin 4→ℍ:=fun i=>(q i).im
  let p : Fin 4→ℝ:=fun i=>potential (w i)
  have hp (i : Fin 4) : (q i).re-1= -p i := by
    simp only [q,p,Thermal.potential_eq,scalar_eq_quaternion_re];ring
  have hN (i : Fin 4) : ‖x i‖^2=2*p i-(p i)^2 := unit_im_norm_sq (w i)
  have hprod : product4 q=1+(∑i,h i)+orderedPairs h+orderedTriples h+product4 h := by
    simpa only [h,add_sub_cancel] using ordered_product4_expansion h
  have hRe := congrArg (fun q : ℍ=>q.re) hprod
  have hP := pair_chord_real q
  have hL := pure_sum_norm_sq x (fun _=>Quaternion.re_im _)
  have hsum : (∑i,h i).re= -(∑i,p i) := by
    simp only [Fin.sum_univ_four,Quaternion.re_add,h,Quaternion.re_sub,Quaternion.re_one]
    simp_rw [hp];ring
  have hv : potential (w 0*w 1*w 2*w 3)=1-(product4 q).re := by
    simp only [Thermal.potential_eq,scalar_eq_quaternion_re,quaternion_mul,product4,q]
  rw [hv]
  simp only [Quaternion.re_add,Quaternion.re_one] at hRe
  rw [hsum] at hRe
  simp_rw [hp] at hP
  change (orderedPairs h).re=_ at hP
  change 1-(product4 q).re-(1/2:ℝ)*‖∑i,x i‖^2=normal4 p-(orderedTriples h).re-(product4 h).re
  change (orderedPairs h).re=(orderedPairs x).re+
    -p 0 * -p 1 + -p 0 * -p 2 + -p 0 * -p 3 + -p 1 * -p 2 + -p 1 * -p 3 + -p 2 * -p 3 at hP
  simp only [Fin.sum_univ_four,normal4] at hRe hL ⊢
  norm_num [Fin.ext_iff] at ⊢
  nlinarith only [hRe,hP,hL,hN 0,hN 1,hN 2,hN 3]

open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedCurvature WilsonActionTaylor Finset

lemma norm_orderedTriples_difference (a b : Fin 4→ℍ) {r : ℝ} (hr : 0≤r)
    (ha : ∀i,‖a i‖≤r) (hb : ∀i,‖b i‖≤r) :
    ‖orderedTriples a-orderedTriples b‖≤3*r^2*(∑i,‖a i-b i‖) := by
  have h0 := norm_product3_difference (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) hr
    (ha 0) (ha 1) (ha 2) (hb 0) (hb 1) (hb 2)
  have h1 := norm_product3_difference (a 0) (a 1) (a 3) (b 0) (b 1) (b 3) hr
    (ha 0) (ha 1) (ha 3) (hb 0) (hb 1) (hb 3)
  have h2 := norm_product3_difference (a 0) (a 2) (a 3) (b 0) (b 2) (b 3) hr
    (ha 0) (ha 2) (ha 3) (hb 0) (hb 2) (hb 3)
  have h3 := norm_product3_difference (a 1) (a 2) (a 3) (b 1) (b 2) (b 3) hr
    (ha 1) (ha 2) (ha 3) (hb 1) (hb 2) (hb 3)
  let D : Fin 4→ℍ:=![a 0*a 1*a 2-b 0*b 1*b 2,a 0*a 1*a 3-b 0*b 1*b 3,
    a 0*a 2*a 3-b 0*b 2*b 3,a 1*a 2*a 3-b 1*b 2*b 3]
  calc
    _=‖∑i,D i‖ := by congr 1;simp [D,orderedTriples,Fin.sum_univ_four];noncomm_ring
    _≤∑i,‖D i‖ := norm_sum_le _ _
    _≤_ := by simp [D,Fin.sum_univ_four];nlinarith only [h0,h1,h2,h3]

lemma potential_chord_small (u : SU2) {r : ℝ} (hr : 0≤r) (hu : ‖quaternion u-1‖≤r) :
    |potential u|≤r^2/2 := by
  have hp0 : 0≤potential u := by
    have h := norm_quaternion_sub_one_sq u
    nlinarith only [h,sq_nonneg ‖quaternion u-1‖]
  rw [abs_of_nonneg hp0]
  have h := (sq_le_sq₀ (norm_nonneg (quaternion u-1)) hr).mpr hu
  rw [norm_quaternion_sub_one_sq] at h
  linarith only [h]

lemma normal4_potential_difference (u v : Fin 4→SU2) {r : ℝ} (hr : 0≤r)
    (hu : ∀i,‖quaternion (u i)-1‖≤r) (hv : ∀i,‖quaternion (v i)-1‖≤r) :
    |normal4 (fun i=>potential (u i))-normal4 (fun i=>potential (v i))|≤
      2*r^3*(∑i,‖quaternion (u i)-quaternion (v i)‖) := by
  have h := normal4_lipschitz (fun i=>potential (u i)) (fun i=>potential (v i))
    (by positivity : 0≤r^2/2) (fun i=>potential_chord_small (u i) hr (hu i))
    (fun i=>potential_chord_small (v i) hr (hv i))
  have hm := sum_le_sum (s:=univ) (fun i _=>normal_potential_difference (u i) (v i) hr (hu i) (hv i))
  have hh := mul_le_mul_of_nonneg_left hm (by positivity : 0≤4*(r^2/2))
  apply h.trans (hh.trans_eq ?_)
  rw [←mul_sum]
  ring

lemma ordered_defect_difference (u v : Fin 4→SU2) {r : ℝ} (hr : 0≤r) (hr1 : r≤1)
    (hu : ∀i,‖quaternion (u i)-1‖≤r) (hv : ∀i,‖quaternion (v i)-1‖≤r) :
    |(potential (u 0*u 1*u 2*u 3)-(1/2:ℝ)*‖∑i,(quaternion (u i)).im‖^2)-
      (potential (v 0*v 1*v 2*v 3)-(1/2:ℝ)*‖∑i,(quaternion (v i)).im‖^2)|≤
      6*r^2*(∑i,‖quaternion (u i)-quaternion (v i)‖) := by
  let a : Fin 4→ℍ:=fun i=>quaternion (u i)-1
  let b : Fin 4→ℍ:=fun i=>quaternion (v i)-1
  let m := ∑i,‖quaternion (u i)-quaternion (v i)‖
  have he : (∑i,‖a i-b i‖)=m := by simp [a,b,m]
  have hN := normal4_potential_difference u v hr hu hv
  have hT := norm_orderedTriples_difference a b hr hu hv
  have hQ := norm_product4_difference a b hr hu hv
  rw [he] at hT hQ
  have hTR : |(orderedTriples a).re-(orderedTriples b).re|≤3*r^2*m :=
    (show |(orderedTriples a).re-(orderedTriples b).re|≤‖orderedTriples a-orderedTriples b‖ by
      simpa only [Quaternion.re_sub] using abs_re_le_quaternion_norm (orderedTriples a-orderedTriples b)).trans hT
  have hQR : |(product4 a).re-(product4 b).re|≤r^3*m :=
    (show |(product4 a).re-(product4 b).re|≤‖product4 a-product4 b‖ by
      simpa only [Quaternion.re_sub] using abs_re_le_quaternion_norm (product4 a-product4 b)).trans hQ
  rw [ordered_remainder_identity,ordered_remainder_identity]
  have hsplit :
      (normal4 (fun i=>potential (u i))-(orderedTriples a).re-(product4 a).re)-
      (normal4 (fun i=>potential (v i))-(orderedTriples b).re-(product4 b).re)=
      (normal4 (fun i=>potential (u i))-normal4 (fun i=>potential (v i)))-
      ((orderedTriples a).re-(orderedTriples b).re)-((product4 a).re-(product4 b).re) := by ring
  change |(normal4 (fun i=>potential (u i))-(orderedTriples a).re-(product4 a).re)-
      (normal4 (fun i=>potential (v i))-(orderedTriples b).re-(product4 b).re)|≤_
  rw [hsplit]
  have h : |(normal4 (fun i=>potential (u i))-normal4 (fun i=>potential (v i)))-
      ((orderedTriples a).re-(orderedTriples b).re)-((product4 a).re-(product4 b).re)|≤
      |normal4 (fun i=>potential (u i))-normal4 (fun i=>potential (v i))|+
      |(orderedTriples a).re-(orderedTriples b).re|+|(product4 a).re-(product4 b).re| :=
    (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have hm : 0≤m := sum_nonneg (fun _ _=>norm_nonneg _)
  have hp : r^3≤r^2 := by nlinarith only [mul_nonneg hr (sub_nonneg.mpr hr1),mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr1)]
  have hp' := mul_le_mul_of_nonneg_right hp hm
  change |normal4 (fun i=>potential (u i))-normal4 (fun i=>potential (v i))|≤2*r^3*m at hN
  change _≤6*r^2*m
  nlinarith only [h,hN,hTR,hQR,hp']

open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedCurvature WilsonActionTaylor Finset StrongCouplingCrossing

lemma alignedFactors_difference (u v b : Fin 4→SU2) (i : Fin 4) :
    ‖quaternion (alignedFactors u b i)-quaternion (alignedFactors v b i)‖=
      ‖quaternion (u i)-quaternion (v i)‖ := by
  rw [←norm_relative_chord]
  have he : alignedFactors u b i*(alignedFactors v b i)⁻¹=
      loopPrefix b i*(u i*(v i)⁻¹)*(loopPrefix b i)⁻¹ := by
    unfold alignedFactors;group
  rw [he,WilsonCovariantEnergy.quaternion_conjugate_chord,norm_mul,norm_mul,norm_quaternion,
    Quaternion.norm_star,norm_quaternion,one_mul,mul_one]
  exact norm_relative_chord _ _

lemma plaquette_defect_difference (u v b : Fin 4→SU2) (hb : holonomy b=1)
    {r : ℝ} (hr : 0≤r) (hr1 : r≤1)
    (hu : ∀i,‖quaternion (u i)-quaternion (b i)‖≤r)
    (hv : ∀i,‖quaternion (v i)-quaternion (b i)‖≤r) :
    |(potential (holonomy u)-(1/2:ℝ)*‖plaquetteLinear u b‖^2)-
      (potential (holonomy v)-(1/2:ℝ)*‖plaquetteLinear v b‖^2)|≤
      6*r^2*(∑i,‖quaternion (u i)-quaternion (v i)‖) := by
  let a:=alignedFactors (orientedLinks u) (orientedLinks b)
  let c:=alignedFactors (orientedLinks v) (orientedLinks b)
  have ha (i : Fin 4) : ‖quaternion (a i)-1‖≤r := by
    rw [show a i=alignedFactors (orientedLinks u) (orientedLinks b) i from rfl,
      alignedFactors_chord,orientedLinks_chord]
    exact hu i
  have hc (i : Fin 4) : ‖quaternion (c i)-1‖≤r := by
    rw [show c i=alignedFactors (orientedLinks v) (orientedLinks b) i from rfl,
      alignedFactors_chord,orientedLinks_chord]
    exact hv i
  have h := ordered_defect_difference a c hr hr1 ha hc
  have hau : a 0*a 1*a 2*a 3=holonomy u := by
    rw [alignedFactors_product]
    change holonomy u*(holonomy b)⁻¹=holonomy u
    rw [hb,inv_one,mul_one]
  have hcv : c 0*c 1*c 2*c 3=holonomy v := by
    rw [alignedFactors_product]
    change holonomy v*(holonomy b)⁻¹=holonomy v
    rw [hb,inv_one,mul_one]
  rw [hau,hcv] at h
  have hdiff (i : Fin 4) : ‖quaternion (a i)-quaternion (c i)‖=
      ‖quaternion (u i)-quaternion (v i)‖ := by
    rw [alignedFactors_difference,orientedLinks_chord]
  simpa only [hdiff,plaquetteLinear,a,c] using h

def actionQuadratic {n : ℕ} (B U : Link 4 n→SU2) : ℝ :=
  (1/2:ℝ)*∑p : Plaquette 4 n,
    ‖plaquetteLinear (fun i=>U (linkAt p i)) (fun i=>B (linkAt p i))‖^2

/-- Only affected plaquettes require a small chart or a flat background.
The movement sum, rather than lattice volume, controls the nonlinear error. -/
theorem local_action_defect_difference {n : ℕ} (B U W : Link 4 n→SU2)
    (P : Finset (Plaquette 4 n)) {r : ℝ} (hr : 0≤r) (hr1 : r≤1)
    (hfix : ∀p∉P,∀i,U (linkAt p i)=W (linkAt p i))
    (hB : ∀p∈P,holonomy (fun i=>B (linkAt p i))=1)
    (hU : ∀p∈P,∀i,‖quaternion (U (linkAt p i))-quaternion (B (linkAt p i))‖≤r)
    (hW : ∀p∈P,∀i,‖quaternion (W (linkAt p i))-quaternion (B (linkAt p i))‖≤r) :
    |SU2WilsonAssembly.ScaleTwo.totalAction n U-SU2WilsonAssembly.ScaleTwo.totalAction n W-
      (actionQuadratic B U-actionQuadratic B W)|≤
      36*r^2*(∑e : Link 4 n,‖quaternion (U e)-quaternion (W e)‖) := by
  let R (V : Link 4 n→SU2) (p : Plaquette 4 n) := potential (holonomy (fun i=>V (linkAt p i)))-
    (1/2:ℝ)*‖plaquetteLinear (fun i=>V (linkAt p i)) (fun i=>B (linkAt p i))‖^2
  have hlocal (p : Plaquette 4 n) : |R U p-R W p|≤
      6*r^2*(∑i : Fin 4,‖quaternion (U (linkAt p i))-quaternion (W (linkAt p i))‖) := by
    by_cases hp : p∈P
    · exact plaquette_defect_difference _ _ _ (hB p hp) hr hr1 (hU p hp) (hW p hp)
    · have he : (fun i=>U (linkAt p i))=(fun i=>W (linkAt p i)) := funext (hfix p hp)
      simp only [R,he,sub_self,abs_zero]
      positivity
  have h := (abs_sum_le_sum_abs (s:=(univ : Finset (Plaquette 4 n)))
      (fun p=>R U p-R W p)).trans (sum_le_sum (fun p _=>hlocal p))
  simp only [R,sum_sub_distrib,←mul_sum] at h
  rw [sum_linkAt_total (fun e : Link 4 n=>‖quaternion (U e)-quaternion (W e)‖)] at h
  rw [←SU2WilsonAssembly.ScaleTwo.totalAction_apply n U,
    ←SU2WilsonAssembly.ScaleTwo.totalAction_apply n W] at h
  change |SU2WilsonAssembly.ScaleTwo.totalAction n U-actionQuadratic B U-
    (SU2WilsonAssembly.ScaleTwo.totalAction n W-actionQuadratic B W)|≤
    6*r^2*(6*∑e : Link 4 n,‖quaternion (U e)-quaternion (W e)‖) at h
  calc
    _=|SU2WilsonAssembly.ScaleTwo.totalAction n U-actionQuadratic B U-
      (SU2WilsonAssembly.ScaleTwo.totalAction n W-actionQuadratic B W)| := by congr 1;ring
    _≤6*r^2*(6*∑e : Link 4 n,‖quaternion (U e)-quaternion (W e)‖) := h
    _=_ := by ring

open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedCurvature WilsonActionTaylor Finset StrongCouplingCrossing

/-- For movement K*theta and theta=p/sqrt(beta), the actual finest Wilson
nonlinear defect costs at most72*K*p^3/sqrt(beta) in the frozen window. -/
theorem thermal_action_defect_difference {n : ℕ} {βStart β p K : ℝ}
    (hStart : 0≤βStart) (hβ : 0<β) (hp : 0≤p) (_hK : 0≤K) (hwindow : βStart≤2*β)
    (hsmall : p≤Real.sqrt β) (B U W : Link 4 n→SU2) (P : Finset (Plaquette 4 n))
    (hfix : ∀q∉P,∀i,U (linkAt q i)=W (linkAt q i))
    (hB : ∀q∈P,holonomy (fun i=>B (linkAt q i))=1)
    (hU : ∀q∈P,∀i,‖quaternion (U (linkAt q i))-quaternion (B (linkAt q i))‖≤p/Real.sqrt β)
    (hW : ∀q∈P,∀i,‖quaternion (W (linkAt q i))-quaternion (B (linkAt q i))‖≤p/Real.sqrt β)
    (hmove : (∑e : Link 4 n,‖quaternion (U e)-quaternion (W e)‖)≤K*(p/Real.sqrt β)) :
    |βStart*(SU2WilsonAssembly.ScaleTwo.totalAction n U-SU2WilsonAssembly.ScaleTwo.totalAction n W-
      (actionQuadratic B U-actionQuadratic B W))|≤72*K*p^3/Real.sqrt β := by
  have hs : 0<Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hs2 : (Real.sqrt β)^2=β := Real.sq_sqrt hβ.le
  have hr : 0≤p/Real.sqrt β := div_nonneg hp hs.le
  have hr1 : p/Real.sqrt β≤1 := (div_le_one hs).mpr hsmall
  have h := local_action_defect_difference B U W P hr hr1 hfix hB hU hW
  rw [abs_mul,abs_of_nonneg hStart]
  calc
    _≤βStart*(36*(p/Real.sqrt β)^2*(∑e : Link 4 n,‖quaternion (U e)-quaternion (W e)‖)) :=
      mul_le_mul_of_nonneg_left h hStart
    _≤(2*β)*(36*(p/Real.sqrt β)^2*(K*(p/Real.sqrt β))) := by gcongr
    _=_ := by field_simp [hs.ne'];rw [hs2];ring

open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonAveragedBlock
open WilsonDyadicGeometry SU2WilsonAveragedPaths SU2WilsonAveragedClassical
open SU2WilsonAveragedLaplace SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedHaarFrames SU2WilsonAveragedRelativeEntropy SU2WilsonAveragedFiniteEnergy
open WilsonRegionalMinimum WilsonHaarSourceFlow StrongCouplingCrossing Finset

lemma freeField_chord_sum (n : ℕ) (B : Field (doubleIndex n)) (u v : RootConfig n) :
    fieldChordDistance (extendNoise n u*B) (extendNoise n v*B)=
      ∑i,chordDistance (u i) (v i) := by
  have h := rooted_chord_sum n 1 u v
  rw [rootedSection_eq_extendNoise,rootedSection_eq_extendNoise] at h
  simp only [Pi.mul_apply,chordDistance_mul_right] at h
  change (∑e : Link 4 (doubleIndex n),chordDistance (extendNoise n u e*B e) (extendNoise n v e*B e))=_
  simpa only [chordDistance_mul_right] using h

/-- The exact full-history movement is the sum of independent group
movements; the reference fields can have arbitrary curvature. -/
lemma freeHistory_chord_sum (n : ℕ) (B : ∀k,Field (scaleIndex n k)) : ∀j
    (u v : NoiseConfig n j),
    historyChordDistance n j (freeHistory n B j u) (freeHistory n B j v)=
      ∑i,chordDistance (u i) (v i) := by
  intro j
  induction j with
  | zero=>intro u v;exact freeField_chord_sum n (B 1) u v
  | succ j ih=>
    intro u v
    change (NoiseIndex n j ⊕ RootIndex (scaleIndex n (j+1))→SU2) at u v
    change fieldChordDistance
      (fun e=>extendNoise (scaleIndex n (j+1)) (fun i=>u (.inr i)) e*B (j+2) e)
      (fun e=>extendNoise (scaleIndex n (j+1)) (fun i=>v (.inr i)) e*B (j+2) e)+
      historyChordDistance n j (freeHistory n B j (fun i=>u (.inl i)))
        (freeHistory n B j (fun i=>v (.inl i)))=_
    erw [freeField_chord_sum,ih]
    change _=∑i : NoiseIndex n j ⊕ RootIndex (scaleIndex n (j+1)),chordDistance (u i) (v i)
    simp only [Fintype.sum_sum_type]
    ring

/-- A global bound for the complete normalized cost, including zero means.
The L1 movement remains explicit; no uniform column-tail estimate is assumed. -/
theorem historyGroupCost_global_modulus (n j : ℕ) {βStart β α : ℝ}
    (hStart : 0≤βStart) (hβ : 0≤β) (hβmax : β≤βStart) (hwidth : α*β=4*βStart)
    (V : Field n) (B : ∀k,Field (scaleIndex n k)) (u v : NoiseConfig n j) :
    |historyGroupCost n j β α V B u-historyGroupCost n j β α V B v|≤
      78*βStart*(∑i,chordDistance (u i) (v i)) := by
  have hs : 0≤α*β := by rw [hwidth];positivity
  have h := historyCost_difference_le n j hβ hs V V (freeHistory n B j u) (freeHistory n B j v)
  rw [fieldChordDistance_self,freeHistory_chord_sum,hwidth,mul_zero,add_zero] at h
  change |historyGroupCost n j β α V B u-historyGroupCost n j β α V B v|≤_ at h
  apply h.trans
  have hm := mul_le_mul_of_nonneg_right hβmax (show 0≤∑i,chordDistance (u i) (v i) from
    sum_nonneg (fun _ _=>norm_nonneg _))
  nlinarith only [hm]

open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonAveragedBlock
open WilsonDyadicGeometry SU2WilsonAveragedPaths SU2WilsonAveragedClassical
open SU2WilsonAveragedLaplace SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedHaarFrames SU2WilsonAveragedRelativeEntropy SU2WilsonAveragedFiniteEnergy
open WilsonRegionalMinimum WilsonHaarSourceFlow StrongCouplingCrossing Finset

/-- Complete-cost truncation comparison. The two changes must agree on the
actual source mark. The explicit L1 tail is not asserted to be uniform in depth. -/
theorem history_source_defect_tail (n j : ℕ) {βStart β α a R K θ : ℝ}
    (hStart : 0≤βStart) (hβ : 0≤β) (hβmax : β≤βStart) (hwidth : α*β=4*βStart)
    (V : Field n) (B : ∀k,Field (scaleIndex n k)) (J : NoiseConfig n j→ℝ)
    (u v w : NoiseConfig n j) (hJ : J v=J w)
    (htail : (∑i,chordDistance (v i) (w i))≤K*θ*Real.exp (-a*R)) :
    |(historyGroupCost n j β α V B v-historyGroupCost n j β α V B u-J v)-
      (historyGroupCost n j β α V B w-historyGroupCost n j β α V B u-J w)|≤
      78*βStart*K*θ*Real.exp (-a*R) := by
  rw [hJ]
  have he : (historyGroupCost n j β α V B v-historyGroupCost n j β α V B u-J w)-
      (historyGroupCost n j β α V B w-historyGroupCost n j β α V B u-J w)=
      historyGroupCost n j β α V B v-historyGroupCost n j β α V B w := by ring
  rw [he]
  apply (historyGroupCost_global_modulus n j hStart hβ hβmax hwidth V B v w).trans
  exact (mul_le_mul_of_nonneg_left htail (by positivity : 0≤78*βStart)).trans_eq (by ring)

end Mettapedia.QuantumTheory.YangMills.WilsonHaarSourceCost
