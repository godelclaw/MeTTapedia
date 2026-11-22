import Mettapedia.QuantumTheory.YangMills.WilsonHaarSourceFlow
import Mettapedia.QuantumTheory.YangMills.WilsonCurvedActionTaylor
import Mettapedia.QuantumTheory.YangMills.WilsonRegionalMinimum
import Mettapedia.QuantumTheory.YangMills.WilsonFiniteKernelExtraction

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

The normalized-kernel residual, after retaining its actual finite-width
path loops and its imaginary path-constraint quadratic, varies by at most
(3*s+848)*theta^3 times average path and retained-link movement. The bound
uses arbitrary common endpoint reference links. Charts are imposed only at
changed kernels. Exact ordered path incidence gives65/8 times fine-link
movement. In the frozen thermal window, movement K*theta yields the bound
872*K*p^4/beta. The actual normalized joint-cost comparison combines this
with the action estimate, keeping every normalizer and retained path loop.

These are quadratics in quaternion responses, not an asserted complete
Gaussian winding reference. The distance sums over every history variable;
no depth-uniform covariance column tail is inferred. Matching the reference
quadratic gain, retained mean/source-minimum costs and actual bad-field /
reference payment remain obligations. No signed reserve or nonlinear RG
contraction is inferred.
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

namespace Kernel

open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedCurvature WilsonActionTaylor WilsonHaarSourceCost Finset

abbrev Paths := PathIndex → SU2

def center (P : Paths) : ℍ := average (fun i=>quaternion (P i))
def movement (P Q : Paths) : ℝ := (1/16:ℝ)*∑i,‖quaternion (P i)-quaternion (Q i)‖

lemma movement_nonneg (P Q : Paths) : 0≤movement P Q := by
  unfold movement; positivity

lemma norm_square_difference {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    |‖x‖^2-‖y‖^2|≤(‖x‖+‖y‖)*‖x-y‖ := by
  calc
    _=|‖x‖-‖y‖| *(‖x‖+‖y‖) := by
      rw [←abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),←abs_mul]
      congr 1;ring
    _≤‖x-y‖*(‖x‖+‖y‖) := mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le x y)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _=_ := mul_comm _ _

lemma im_norm_le (q : ℍ) : ‖q.im‖≤‖q‖ := by
  have h:=WilsonCovariantEnergy.norm_sq_eq_real_im q
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  nlinarith only [h,sq_nonneg q.re]

lemma center_re (P : Paths) : (center P).re=(1/16:ℝ)*∑i,(quaternion (P i)).re := by
  unfold center average
  rw [Quaternion.re_smul]
  change (1/16:ℝ)*(QuaternionAlgebra.reₗ _ _ _ : ℍ →ₗ[ℝ] ℝ) (∑i,quaternion (P i))=_
  rw [map_sum]
  rfl

lemma center_real_defect (P : Paths) {θ : ℝ} (hθ : 0≤θ)
    (hP : ∀i,‖quaternion (P i)-1‖≤θ) :
    0≤1-(center P).re ∧ 1-(center P).re≤θ^2/2 := by
  have he : 1-(center P).re=(1/16:ℝ)*∑i,potential (P i) := by
    rw [center_re]
    simp only [Thermal.potential_eq,scalar_eq_quaternion_re,sum_sub_distrib,sum_const,card_univ]
    norm_num only [PathIndex,MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin,Nat.cast_ofNat,nsmul_eq_mul]
    ring
  rw [he]
  constructor
  · exact mul_nonneg (by norm_num) (sum_nonneg (fun i _=>(potential_bounds _).1))
  · calc
      _≤(1/16:ℝ)*∑_i : PathIndex,θ^2/2 := by
        gcongr with i;exact (le_abs_self _).trans (potential_chord_small (P i) hθ (hP i))
      _=_ := by norm_num [PathIndex,MaxwellAveragedBlock.Cell];ring

lemma center_chord (P : Paths) {θ : ℝ} (hP : ∀i,‖quaternion (P i)-1‖≤θ) :
    ‖center P-1‖≤θ := by
  rw [center,←average_const 1,←average_sub]
  calc
    _≤(1/16:ℝ)*∑i,‖quaternion (P i)-1‖ := average_norm_le _
    _≤(1/16:ℝ)*∑_i : PathIndex,θ := by gcongr with i;exact hP i
    _=_ := by norm_num [PathIndex,MaxwellAveragedBlock.Cell];ring

lemma center_norm_le_one (P : Paths) : ‖center P‖≤1 :=
  norm_average_le_one _ (fun i=>(norm_quaternion (P i)).le)

lemma center_radius (P : Paths) {θ : ℝ} (hθ : 0≤θ) (hθ1 : θ≤1)
    (hP : ∀i,‖quaternion (P i)-1‖≤θ) :
    (1/2:ℝ)≤‖center P‖ ∧ 1-‖center P‖≤θ^2/2 := by
  have h:=center_real_defect P hθ hP
  have hr : (center P).re≤‖center P‖:= (le_abs_self _).trans (abs_re_le_quaternion_norm _)
  have hsq : θ^2≤1 := by nlinarith only [sq_nonneg (1-θ),mul_nonneg hθ (sub_nonneg.mpr hθ1)]
  constructor <;> linarith only [h.2,hr,hsq]

lemma center_difference (P Q : Paths) : ‖center P-center Q‖≤movement P Q := by
  unfold center movement
  rw [←average_sub]
  exact average_norm_le _

lemma unit_real_difference (u v : SU2) {θ : ℝ} (hθ : 0≤θ)
    (hu : ‖quaternion u-1‖≤θ) (hv : ‖quaternion v-1‖≤θ) :
    |(quaternion u).re-(quaternion v).re|≤θ*‖quaternion u-quaternion v‖ := by
  have h:=normal_potential_difference u v hθ hu hv
  simpa only [Thermal.potential_eq,scalar_eq_quaternion_re,sub_sub_sub_cancel_left,abs_sub_comm] using h

lemma center_real_difference (P Q : Paths) {θ : ℝ} (hθ : 0≤θ)
    (hP : ∀i,‖quaternion (P i)-1‖≤θ) (hQ : ∀i,‖quaternion (Q i)-1‖≤θ) :
    |(center P).re-(center Q).re|≤θ*movement P Q := by
  rw [center_re,center_re,←mul_sub,←sum_sub_distrib,abs_mul]
  rw [abs_of_pos (by norm_num : (0:ℝ)<1/16)]
  calc
    _≤(1/16:ℝ)*∑i,|(quaternion (P i)).re-(quaternion (Q i)).re| := by
      gcongr;exact abs_sum_le_sum_abs _ _
    _≤(1/16:ℝ)*∑i,θ*‖quaternion (P i)-quaternion (Q i)‖ := by
      gcongr with i;exact unit_real_difference _ _ hθ (hP i) (hQ i)
    _=_ := by rw [←mul_sum];unfold movement;ring

lemma center_radius_difference (P Q : Paths) {θ : ℝ} (hθ : 0≤θ) (hθ1 : θ≤1)
    (hP : ∀i,‖quaternion (P i)-1‖≤θ) (hQ : ∀i,‖quaternion (Q i)-1‖≤θ) :
    |‖center P‖-‖center Q‖|≤4*θ*movement P Q := by
  have hreal:=center_real_difference P Q hθ hP hQ
  have hrealP : |(center P).re|≤1 := (abs_re_le_quaternion_norm _).trans (center_norm_le_one P)
  have hrealQ : |(center Q).re|≤1 := (abs_re_le_quaternion_norm _).trans (center_norm_le_one Q)
  have hrealSq : |(center P).re^2-(center Q).re^2|≤2*θ*movement P Q := by
    calc
      _=|(center P).re-(center Q).re| *|(center P).re+(center Q).re| := by rw [←abs_mul];congr 1;ring
      _≤(θ*movement P Q)*(2:ℝ) := mul_le_mul hreal
        ((abs_add_le _ _).trans ((add_le_add hrealP hrealQ).trans_eq (by norm_num)))
        (abs_nonneg _) (mul_nonneg hθ (movement_nonneg P Q))
      _=_ := by ring
  have himP : ‖(center P).im‖≤θ := (norm_im_le_chord _).trans (center_chord P hP)
  have himQ : ‖(center Q).im‖≤θ := (norm_im_le_chord _).trans (center_chord Q hQ)
  have himD : ‖(center P).im-(center Q).im‖≤movement P Q := by
    simpa only [Quaternion.im_sub] using (im_norm_le (center P-center Q)).trans (center_difference P Q)
  have himSq : |‖(center P).im‖^2-‖(center Q).im‖^2|≤2*θ*movement P Q := by
    exact (norm_square_difference _ _).trans (by gcongr;linarith only [himP,himQ])
  have hnormSq : |‖center P‖^2-‖center Q‖^2|≤4*θ*movement P Q := by
    rw [WilsonCovariantEnergy.norm_sq_eq_real_im (center P),WilsonCovariantEnergy.norm_sq_eq_real_im (center Q)]
    have he : (center P).re^2+‖(center P).im‖^2-((center Q).re^2+‖(center Q).im‖^2)=
        ((center P).re^2-(center Q).re^2)+(‖(center P).im‖^2-‖(center Q).im‖^2) := by ring
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add hrealSq himSq).trans_eq (by ring))
  have hP0:=(center_radius P hθ hθ1 hP).1
  have hQ0:=(center_radius Q hθ hθ1 hQ).1
  have he : |‖center P‖^2-‖center Q‖^2|=|‖center P‖-‖center Q‖| *(‖center P‖+‖center Q‖) := by
    rw [←abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),←abs_mul];congr 1;ring
  rw [he] at hnormSq
  nlinarith only [hnormSq,hP0,hQ0,abs_nonneg (‖center P‖-‖center Q‖)]

lemma radial_difference {s r r' θ : ℝ} (hs : 0≤s) (hr : (1/2:ℝ)≤r) (hr1 : r≤1)
    (hr' : (1/2:ℝ)≤r') (hr'1 : r'≤1)
    (hd : 1-r≤θ^2/2) (hd' : 1-r'≤θ^2/2) :
    |WilsonFiniteKernelExtraction.radial s r-WilsonFiniteKernelExtraction.radial s r'|≤
      ((s+424)*θ^2/2)*|r-r'| := by
  suffices h : ∀a b : ℝ,(1/2:ℝ)≤a→a≤b→b≤1→1-a≤θ^2/2→
      |WilsonFiniteKernelExtraction.radial s b-WilsonFiniteKernelExtraction.radial s a|≤((s+424)*θ^2/2)*(b-a) by
    rcases le_total r r' with hh|hh
    · simpa only [abs_sub_comm,abs_of_nonpos (sub_nonpos.mpr hh),neg_sub] using h r r' hr hh hr'1 hd
    · simpa only [abs_of_nonneg (sub_nonneg.mpr hh)] using h r' r hr' hh hr1 hd'
  intro a b ha hab hb hda
  have h:=norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=WilsonFiniteKernelExtraction.radial s) (f':=deriv (WilsonFiniteKernelExtraction.radial s))
    (a:=a) (b:=b) (C:=(s+424)*θ^2/2)
    (fun x _=>by simpa only [(WilsonFiniteKernelExtraction.hasDerivAt_radial s x).deriv] using
      (WilsonFiniteKernelExtraction.hasDerivAt_radial s x).hasDerivWithinAt)
    (fun x hx=>by
      rw [Real.norm_eq_abs]
      exact (WilsonFiniteKernelExtraction.abs_deriv_radial_le hs (ha.trans hx.1) (hx.2.le.trans hb)).trans
        (by have hxa : 1-x≤θ^2/2 := by linarith only [hx.1,hda]
            nlinarith only [hxa,hs]))
    b ⟨hab,le_rfl⟩
  simpa only [Real.norm_eq_abs] using h

lemma unit_real_defect (u : SU2) {θ : ℝ} (hθ : 0≤θ) (hu : ‖quaternion u-1‖≤θ) :
    0≤1-(quaternion u).re ∧ 1-(quaternion u).re≤θ^2/2 := by
  have h0:=(potential_bounds u).1
  have h1:=(le_abs_self _).trans (potential_chord_small u hθ hu)
  simpa only [Thermal.potential_eq,scalar_eq_quaternion_re] using And.intro h0 h1

lemma normal_constraint_difference (P Q : Paths) (v w : SU2) {θ : ℝ} (hθ : 0≤θ)
    (hP : ∀i,‖quaternion (P i)-1‖≤θ) (hQ : ∀i,‖quaternion (Q i)-1‖≤θ)
    (hv : ‖quaternion v-1‖≤θ) (hw : ‖quaternion w-1‖≤θ) :
    |((quaternion v).re-(center P).re)^2-((quaternion w).re-(center Q).re)^2|≤
      2*θ^3*(movement P Q+‖quaternion v-quaternion w‖) := by
  let x:=(quaternion v).re-(center P).re
  let y:=(quaternion w).re-(center Q).re
  have hp:=center_real_defect P hθ hP
  have hq:=center_real_defect Q hθ hQ
  have hv':=unit_real_defect v hθ hv
  have hw':=unit_real_defect w hθ hw
  have hx : |x|≤θ^2 := by dsimp [x];apply abs_le.mpr;constructor <;> linarith only [hp.1,hp.2,hv'.1,hv'.2,sq_nonneg θ]
  have hy : |y|≤θ^2 := by dsimp [y];apply abs_le.mpr;constructor <;> linarith only [hq.1,hq.2,hw'.1,hw'.2,sq_nonneg θ]
  have hxy : |x-y|≤θ*(movement P Q+‖quaternion v-quaternion w‖) := by
    have he : x-y=((quaternion v).re-(quaternion w).re)-((center P).re-(center Q).re) := by dsimp [x,y];ring
    rw [he]
    exact (abs_sub _ _).trans ((add_le_add (unit_real_difference v w hθ hv hw)
      (center_real_difference P Q hθ hP hQ)).trans_eq (by ring))
  change |x^2-y^2|≤_
  calc
    _=|x-y| * |x+y| := by rw [←abs_mul];congr 1;ring
    _≤(θ*(movement P Q+‖quaternion v-quaternion w‖))*(2*θ^2) := by
      exact mul_le_mul hxy ((abs_add_le _ _).trans ((add_le_add hx hy).trans_eq (by ring)))
        (abs_nonneg _) (mul_nonneg hθ (add_nonneg (movement_nonneg _ _) (norm_nonneg _)))
    _=_ := by ring

/-- The complete normalized kernel, after retaining its finite-width loops
and its imaginary path-constraint quadratic form. -/
def residual (s : ℝ) (P : Paths) (v : SU2) : ℝ :=
  SU2WilsonAveragedClassical.relativeKernelCost s (center P) v-
    (s/2)*‖(quaternion v).im-(center P).im‖^2-
    WilsonFiniteKernelExtraction.retained s (center P)

lemma residual_eq (s : ℝ) (P : Paths) (v : SU2) :
    residual s P v=(s/2)*((quaternion v).re-(center P).re)^2+
      WilsonFiniteKernelExtraction.radial s ‖center P‖ := by
  unfold residual
  rw [WilsonFiniteKernelExtraction.split,WilsonFiniteKernelExtraction.remainder_eq,
    WilsonCovariantEnergy.norm_sq_eq_real_im (quaternion v-center P)]
  simp only [Quaternion.re_sub,Quaternion.im_sub]
  ring

/-- Both exact normalizers are retained. The coefficient is fixed before
volume or path data; the path-loop interaction has not been discarded. -/
theorem residual_difference (P Q : Paths) (v w : SU2) {s θ : ℝ}
    (hs : 0≤s) (hθ : 0≤θ) (hθ1 : θ≤1)
    (hP : ∀i,‖quaternion (P i)-1‖≤θ) (hQ : ∀i,‖quaternion (Q i)-1‖≤θ)
    (hv : ‖quaternion v-1‖≤θ) (hw : ‖quaternion w-1‖≤θ) :
    |residual s P v-residual s Q w|≤
      (3*s+848)*θ^3*(movement P Q+‖quaternion v-quaternion w‖) := by
  have hP0:=center_radius P hθ hθ1 hP
  have hQ0:=center_radius Q hθ hθ1 hQ
  have hrad:=radial_difference hs hP0.1 (center_norm_le_one P) hQ0.1 (center_norm_le_one Q) hP0.2 hQ0.2
  have hrad' : |WilsonFiniteKernelExtraction.radial s ‖center P‖-
      WilsonFiniteKernelExtraction.radial s ‖center Q‖|≤2*(s+424)*θ^3*movement P Q := by
    exact hrad.trans ((mul_le_mul_of_nonneg_left (center_radius_difference P Q hθ hθ1 hP hQ)
      (by positivity)).trans_eq (by ring))
  rw [residual_eq,residual_eq]
  have he : s/2*((quaternion v).re-(center P).re)^2+WilsonFiniteKernelExtraction.radial s ‖center P‖-
      (s/2*((quaternion w).re-(center Q).re)^2+WilsonFiniteKernelExtraction.radial s ‖center Q‖)=
      (s/2)*(((quaternion v).re-(center P).re)^2-((quaternion w).re-(center Q).re)^2)+
      (WilsonFiniteKernelExtraction.radial s ‖center P‖-WilsonFiniteKernelExtraction.radial s ‖center Q‖) := by ring
  rw [he]
  have hnormal : |(s/2)*(((quaternion v).re-(center P).re)^2-((quaternion w).re-(center Q).re)^2)|≤
      s*θ^3*(movement P Q+‖quaternion v-quaternion w‖) := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hs (by norm_num))]
    exact (mul_le_mul_of_nonneg_left (normal_constraint_difference P Q v w hθ hP hQ hv hw)
      (div_nonneg hs (by norm_num))).trans_eq (by ring)
  calc
    _≤s*θ^3*(movement P Q+‖quaternion v-quaternion w‖)+2*(s+424)*θ^3*movement P Q :=
      (abs_add_le _ _).trans (add_le_add hnormal hrad')
    _≤s*θ^3*(movement P Q+‖quaternion v-quaternion w‖)+
      2*(s+424)*θ^3*(movement P Q+‖quaternion v-quaternion w‖) := by gcongr;exact le_add_of_nonneg_right (norm_nonneg _)
    _=_ := by ring


open SU2WilsonAveragedPaths SU2WilsonAveragedFiniteEnergy SU2WilsonAveragedClassical
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedNormalizerHessian

def align (P : Paths) (b : SU2) : Paths := fun i=>P i*b⁻¹

lemma center_align (P : Paths) (b : SU2) :
    center (align P b)=center P*quaternion b⁻¹ := by
  simp only [center,align,quaternion_mul]
  exact average_mul_const _ _

lemma right_chord (u v b : SU2) :
    ‖quaternion (u*b⁻¹)-quaternion (v*b⁻¹)‖=‖quaternion u-quaternion v‖ := by
  simp only [quaternion_mul,←sub_mul,norm_mul,norm_quaternion,mul_one]

lemma aligned_chord (u b : SU2) : ‖quaternion (u*b⁻¹)-1‖=‖quaternion u-quaternion b‖ := by
  simpa only [mul_inv_cancel,quaternion_one] using right_chord u b b

lemma movement_align (P Q : Paths) (b : SU2) : movement (align P b) (align Q b)=movement P Q := by
  simp only [movement,align,right_chord]

lemma center_align_norm (P : Paths) (b : SU2) : ‖center (align P b)‖=‖center P‖ := by
  rw [center_align,norm_mul,norm_quaternion,mul_one]

lemma relative_cost_align (s : ℝ) (P : Paths) (v b : SU2) :
    relativeKernelCost s (center (align P b)) (v*b⁻¹)=relativeKernelCost s (center P) v := by
  rw [WilsonFiniteKernelExtraction.split,WilsonFiniteKernelExtraction.split,
    WilsonFiniteKernelExtraction.remainder_eq,WilsonFiniteKernelExtraction.remainder_eq]
  have he : quaternion (v*b⁻¹)-center (align P b)=(quaternion v-center P)*quaternion b⁻¹ := by
    rw [quaternion_mul,center_align,sub_mul]
  rw [he,norm_mul,norm_quaternion,mul_one,center_align_norm]
  simp only [WilsonFiniteKernelExtraction.retained,center_align_norm]

/-- A common endpoint frame may be any group element; it is not assumed
flat or equal to identity. All sixteen ordered paths are kept. -/
lemma aligned_residual_eq (s : ℝ) (P : Paths) (v b : SU2) :
    residual s (align P b) (v*b⁻¹)=relativeKernelCost s (center P) v-
      (s/2)*‖(quaternion (v*b⁻¹)).im-(center (align P b)).im‖^2-
      WilsonFiniteKernelExtraction.retained s (center P) := by
  unfold residual
  rw [relative_cost_align]
  simp only [WilsonFiniteKernelExtraction.retained,center_align_norm]

lemma aligned_residual_difference (P Q : Paths) (v w b : SU2) {s θ : ℝ}
    (hs : 0≤s) (hθ : 0≤θ) (hθ1 : θ≤1)
    (hP : ∀i,‖quaternion (P i)-quaternion b‖≤θ)
    (hQ : ∀i,‖quaternion (Q i)-quaternion b‖≤θ)
    (hv : ‖quaternion v-quaternion b‖≤θ) (hw : ‖quaternion w-quaternion b‖≤θ) :
    |residual s (align P b) (v*b⁻¹)-residual s (align Q b) (w*b⁻¹)|≤
      (3*s+848)*θ^3*(movement P Q+‖quaternion v-quaternion w‖) := by
  have h:=residual_difference (align P b) (align Q b) (v*b⁻¹) (w*b⁻¹) hs hθ hθ1
    (fun i=>by simpa only [align,aligned_chord] using hP i)
    (fun i=>by simpa only [align,aligned_chord] using hQ i)
    (by simpa only [aligned_chord] using hv) (by simpa only [aligned_chord] using hw)
  simpa only [movement_align,right_chord] using h

lemma sum_path_movement_le {n : ℕ} (U W : Link 4 (doubleIndex n)→SU2) :
    (∑l : Link 4 n,movement (path U l) (path W l))≤(65/8:ℝ)*fieldChordDistance U W := by
  have hm (l : Link 4 n) : movement (path U l) (path W l)≤
      (1/16:ℝ)*∑i : PathIndex,pathBudget (fieldChord U W) l i := by
    unfold movement
    gcongr with i
    exact norm_path_difference_le U W l i
  have h:=sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>hm l)
  rw [←mul_sum] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (sum_pathBudget_le (fieldChord U W) (fieldChord_nonneg U W))
    (by norm_num : (0:ℝ)≤1/16)).trans_eq (by dsimp only [fieldChordDistance];ring))

/-- The residual of the actual normalized kernel at one coarse link. -/
def fieldResidual {n : ℕ} (s : ℝ) (B V : Link 4 n→SU2)
    (U : Link 4 (doubleIndex n)→SU2) (l : Link 4 n) : ℝ :=
  residual s (align (path U l) (B l)) (V l*(B l)⁻¹)

lemma fieldResidual_eq {n : ℕ} (s : ℝ) (B V : Link 4 n→SU2)
    (U : Link 4 (doubleIndex n)→SU2) (l : Link 4 n) :
    fieldResidual s B V U l=relativeKernelCost s (mean U l) (V l)-
      (s/2)*‖(quaternion (V l*(B l)⁻¹)).im-(center (align (path U l) (B l))).im‖^2-
      WilsonFiniteKernelExtraction.retained s (mean U l) := by
  exact aligned_residual_eq s (path U l) (V l) (B l)

/-- Charts are required only at changed kernels. Unchanged exterior fields
are unrestricted. The movement bound has no volume or affected-set factor. -/
theorem local_field_residual_difference {n : ℕ} {s θ : ℝ} (hs : 0≤s)
    (hθ : 0≤θ) (hθ1 : θ≤1) (B V Z : Link 4 n→SU2)
    (U W : Link 4 (doubleIndex n)→SU2) (K : Finset (Link 4 n))
    (hfixP : ∀l∉K,∀i,path U l i=path W l i) (hfixV : ∀l∉K,V l=Z l)
    (hU : ∀l∈K,∀i,‖quaternion (path U l i)-quaternion (B l)‖≤θ)
    (hW : ∀l∈K,∀i,‖quaternion (path W l i)-quaternion (B l)‖≤θ)
    (hV : ∀l∈K,‖quaternion (V l)-quaternion (B l)‖≤θ)
    (hZ : ∀l∈K,‖quaternion (Z l)-quaternion (B l)‖≤θ) :
    (∑l : Link 4 n,|fieldResidual s B V U l-fieldResidual s B Z W l|)≤
      (3*s+848)*θ^3*((65/8:ℝ)*fieldChordDistance U W+fieldChordDistance V Z) := by
  have hc : 0≤(3*s+848)*θ^3 := by positivity
  have hlocal (l : Link 4 n) : |fieldResidual s B V U l-fieldResidual s B Z W l|≤
      (3*s+848)*θ^3*(movement (path U l) (path W l)+‖quaternion (V l)-quaternion (Z l)‖) := by
    by_cases hl : l∈K
    · exact aligned_residual_difference _ _ _ _ _ hs hθ hθ1 (hU l hl) (hW l hl) (hV l hl) (hZ l hl)
    · have he : path U l=path W l := funext (hfixP l hl)
      simp only [fieldResidual,he,hfixV l hl,sub_self,abs_zero]
      exact mul_nonneg hc (add_nonneg (movement_nonneg _ _) (norm_nonneg _))
  have h:=sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>hlocal l)
  simp only [←mul_sum,sum_add_distrib] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add (sum_path_movement_le U W) le_rfl) hc)

lemma thermal_residual_difference (P Q : Paths) (v w b : SU2) {βStart β p K : ℝ}
    (hStart : 0≤βStart) (hβ : 1≤β) (hp : 0≤p) (hK : 0≤K)
    (hwindow : βStart≤2*β) (hsmall : p≤Real.sqrt β)
    (hP : ∀i,‖quaternion (P i)-quaternion b‖≤p/Real.sqrt β)
    (hQ : ∀i,‖quaternion (Q i)-quaternion b‖≤p/Real.sqrt β)
    (hv : ‖quaternion v-quaternion b‖≤p/Real.sqrt β)
    (hw : ‖quaternion w-quaternion b‖≤p/Real.sqrt β)
    (hmove : movement P Q+‖quaternion v-quaternion w‖≤K*(p/Real.sqrt β)) :
    |residual (4*βStart) (align P b) (v*b⁻¹)-residual (4*βStart) (align Q b) (w*b⁻¹)|≤
      872*K*p^4/β := by
  have hβ0 : 0<β := by linarith only [hβ]
  have hs : 0<Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hs2 : (Real.sqrt β)^2=β := Real.sq_sqrt hβ0.le
  have hr : 0≤p/Real.sqrt β := div_nonneg hp hs.le
  have hr1 : p/Real.sqrt β≤1 := (div_le_one hs).mpr hsmall
  have h:=aligned_residual_difference (s:=4*βStart) P Q v w b (by positivity) hr hr1 hP hQ hv hw
  have hcoef : 3*(4*βStart)+848≤872*β := by linarith only [hwindow,hβ]
  calc
    _≤(3*(4*βStart)+848)*(p/Real.sqrt β)^3*(K*(p/Real.sqrt β)) := h.trans (by gcongr)
    _≤(872*β)*(p/Real.sqrt β)^3*(K*(p/Real.sqrt β)) := by gcongr
    _=_ := by
      have hs4 : (Real.sqrt β)^4=β^2 := by calc
        _=((Real.sqrt β)^2)^2 := by ring
        _=_ := by rw [hs2]
      field_simp [hs.ne',hβ0.ne']
      rw [hs4]
      ring


/-- Extracted action and path-constraint quadratics together with the actual
finite-width retained interaction. These are quaternion response quadratics;
no identification with logarithmic or complete winding coordinates is made. -/
def extractedCost {n : ℕ} (β s : ℝ) (A : Link 4 (doubleIndex n)→SU2)
    (B V : Link 4 n→SU2) (U : Link 4 (doubleIndex n)→SU2) : ℝ :=
  β*actionQuadratic A U+∑l : Link 4 n,
    ((s/2)*‖(quaternion (V l*(B l)⁻¹)).im-(center (align (path U l) (B l))).im‖^2+
      WilsonFiniteKernelExtraction.retained s (mean U l))

lemma jointCost_defect_eq {n : ℕ} (β α : ℝ) (A : Link 4 (doubleIndex n)→SU2)
    (B V : Link 4 n→SU2) (U : Link 4 (doubleIndex n)→SU2) :
    jointCost β α V U-extractedCost β (α*β) A B V U=
      β*(SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U-actionQuadratic A U)+
      ∑l : Link 4 n,fieldResidual (α*β) B V U l := by
  simp only [jointCost,extractedCost,fieldResidual_eq,sum_sub_distrib,sum_add_distrib]
  ring

/-- A local estimate for the actual normalized one-step joint cost.
The two small-chart premises concern only changed plaquettes and kernels.
The retained path loops stay in extractedCost. -/
theorem local_jointCost_defect_difference {n : ℕ} {β α θ : ℝ}
    (hβ : 0≤β) (hs : 0≤α*β) (hθ : 0≤θ) (hθ1 : θ≤1)
    (A U W : Link 4 (doubleIndex n)→SU2) (B V Z : Link 4 n→SU2)
    (P : Finset (Plaquette 4 (doubleIndex n))) (K : Finset (Link 4 n))
    (hfix : ∀p∉P,∀i,U (linkAt p i)=W (linkAt p i))
    (hA : ∀p∈P,holonomy (fun i=>A (linkAt p i))=1)
    (hUa : ∀p∈P,∀i,‖quaternion (U (linkAt p i))-quaternion (A (linkAt p i))‖≤θ)
    (hWa : ∀p∈P,∀i,‖quaternion (W (linkAt p i))-quaternion (A (linkAt p i))‖≤θ)
    (hfixP : ∀l∉K,∀i,path U l i=path W l i) (hfixV : ∀l∉K,V l=Z l)
    (hU : ∀l∈K,∀i,‖quaternion (path U l i)-quaternion (B l)‖≤θ)
    (hW : ∀l∈K,∀i,‖quaternion (path W l i)-quaternion (B l)‖≤θ)
    (hV : ∀l∈K,‖quaternion (V l)-quaternion (B l)‖≤θ)
    (hZ : ∀l∈K,‖quaternion (Z l)-quaternion (B l)‖≤θ) :
    |(jointCost β α V U-extractedCost β (α*β) A B V U)-
      (jointCost β α Z W-extractedCost β (α*β) A B Z W)|≤
      36*β*θ^2*fieldChordDistance U W+
      (3*(α*β)+848)*θ^3*((65/8:ℝ)*fieldChordDistance U W+fieldChordDistance V Z) := by
  have ha:=local_action_defect_difference A U W P hθ hθ1 hfix hA hUa hWa
  have hk:=local_field_residual_difference hs hθ hθ1 B V Z U W K hfixP hfixV hU hW hV hZ
  rw [jointCost_defect_eq,jointCost_defect_eq]
  have he : β*(SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U-actionQuadratic A U)+
      (∑l : Link 4 n,fieldResidual (α*β) B V U l)-
      (β*(SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) W-actionQuadratic A W)+
      ∑l : Link 4 n,fieldResidual (α*β) B Z W l)=
      β*(SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U-
        SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) W-(actionQuadratic A U-actionQuadratic A W))+
        ∑l : Link 4 n,(fieldResidual (α*β) B V U l-fieldResidual (α*β) B Z W l) := by
    rw [sum_sub_distrib];ring
  rw [he]
  have ha' : |β*(SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U-
      SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) W-(actionQuadratic A U-actionQuadratic A W))|≤
      36*β*θ^2*fieldChordDistance U W := by
    rw [abs_mul,abs_of_nonneg hβ]
    exact (mul_le_mul_of_nonneg_left ha hβ).trans_eq (by dsimp only [fieldChordDistance,fieldChord];ring)
  exact (abs_add_le _ _).trans (add_le_add ha' ((abs_sum_le_sum_abs _ _).trans hk))

end Kernel

end Mettapedia.QuantumTheory.YangMills.WilsonHaarSourceCost
