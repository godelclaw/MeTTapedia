import Mettapedia.QuantumTheory.YangMills.WilsonFiniteKernelExtraction
import Mettapedia.Analysis.WeightedLipschitzExtension
import Mettapedia.QuantumTheory.YangMills.WilsonReferenceSourceComparison
/-!
# Bounded completions of the actual averaged-kernel residual

Exact unitary dispersion identities give a pairwise Lipschitz bound for
`WilsonFiniteKernelExtraction.remainder` on its nonconvex regular set.
The complete ordered-path occurrence budget is at most 2056 per fine link,
uniformly in volume. The actual rooted Haar section preserves the sum of
quaternion chord differences exactly. These facts give a bounded continuous
completion of the total kernel residual in the actual independent root
coordinates, with every retained field, root center and independent rotation
frame allowed. The completion agrees with the original residual on the
stated regular root chart; it is auxiliary outside that chart.

For the explicitly normalized real Gaussian completion with the existing
identity-background conditional precision, the zero-offset selected-source
price has no volume or Gaussian-depth factor. General retained source means
keep the Gaussian minimum, determinant and displacement explicit. One
completion is chosen before depth, source mean, source set and tilt. Its response parameter is at most
`7450694516736 * exp r * |p|^3 / beta` in the indicated thermal window.
For `p = p0 * (1 + log beta_start)^2`, its uniform smallness threshold can
be chosen before volume, backgrounds, frames and Gaussian depth.

The global value bound may grow with volume and is used only to justify
integrability. It does not enter the source price. The extension need not
be smooth, local or gauge invariant outside its agreement set. This is
one kernel contribution on a Gaussian reference. The full generated prior,
nonlinear constraint Taylor remainder, Haar-chart density, matched flat
kinetic data and sourced regional/bad-sector reconstruction remain explicit
application obligations; no current-law Haar source bound is inferred.
-/

noncomputable section
open Finset Set Filter
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Mettapedia.QuantumTheory.YangMills.WilsonKernelCompletion
open SU2WilsonAveragedCurvature
open SU2WilsonCoordinates SU2WilsonAveragedPaths
open WilsonFiniteKernelExtraction

lemma average_defect_le {P : PathIndex → ℍ} (hP : ∀i,‖P i‖=1) {ρ : ℝ}
    (_hρ : 0≤ρ) (hc : ∀i,‖P i-average P‖≤ρ) : 1-‖average P‖≤ρ^2 := by
  have hv:=average_centered_norm_sq P hP
  have hr:=norm_average_le_one P (fun i=>(hP i).le)
  have hu : (1/16:ℝ)*∑i,‖P i-average P‖^2≤ρ^2:=by
    calc
      _≤(1/16:ℝ)*∑_i : PathIndex,ρ^2:=mul_le_mul_of_nonneg_left
        (sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (hc i) 2)) (by norm_num)
      _= _ :=by norm_num [PathIndex,MaxwellAveragedBlock.Cell];ring
  have hp:=mul_nonneg (norm_nonneg (average P)) (sub_nonneg.mpr hr)
  linarith only [hv,hu,hp]

/-- Pairwise radial control holds on the nonconvex set of nearly aligned unitary paths. -/
lemma average_radius_pairwise (P Q : PathIndex → ℍ) (hP : ∀i,‖P i‖=1)
    (hQ : ∀i,‖Q i‖=1) {ρ : ℝ} (_hρ : 0≤ρ)
    (hcP : ∀i,‖P i-average P‖≤ρ) (hcQ : ∀i,‖Q i-average Q‖≤ρ)
    (hp : (1/2:ℝ)≤‖average P‖) (hq : (1/2:ℝ)≤‖average Q‖) :
    |‖average P‖-‖average Q‖|≤4*ρ*(∑i,‖P i-Q i‖) := by
  let A:=∑i,‖P i-Q i‖
  have hA : 0≤A:=sum_nonneg (fun _ _=>norm_nonneg _)
  have hpoint (i : PathIndex) : ‖P i-Q i‖≤A:=single_le_sum (f:=fun i=>‖P i-Q i‖) (fun _ _=>norm_nonneg _) (mem_univ i)
  have havg : ‖average P-average Q‖≤A:=by
    rw [←average_sub]
    apply (average_norm_le (fun i=>P i-Q i)).trans
    change (1/16:ℝ)*A≤A
    linarith only [hA]
  have hcenter (i : PathIndex) : ‖(P i-average P)-(Q i-average Q)‖≤2*A:=by
    have he : (P i-average P)-(Q i-average Q)=(P i-Q i)-(average P-average Q):=by abel
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith only [hpoint i,havg])
  have hsq (i : PathIndex) : |‖P i-average P‖^2-‖Q i-average Q‖^2|≤4*ρ*A:=by
    let u:=‖P i-average P‖
    let v:=‖Q i-average Q‖
    have huv : |u-v|≤2*A:=(abs_norm_sub_norm_le _ _).trans (hcenter i)
    have hsum : u+v≤2*ρ:=by dsimp [u,v];linarith only [hcP i,hcQ i]
    have hu0 : 0≤u+v:=add_nonneg (norm_nonneg _) (norm_nonneg _)
    calc
      _=|u-v| *(u+v):=by rw [←abs_of_nonneg hu0,←abs_mul];congr 1;ring
      _≤(2*A)*(2*ρ):=mul_le_mul huv hsum hu0 (mul_nonneg (by norm_num) hA)
      _= _ :=by ring
  have hvP:=average_centered_norm_sq P hP
  have hvQ:=average_centered_norm_sq Q hQ
  have he : ‖average P‖^2-‖average Q‖^2=
      -(1/16:ℝ)*∑i,(‖P i-average P‖^2-‖Q i-average Q‖^2):=by
    rw [sum_sub_distrib,mul_sub]
    linarith only [hvP,hvQ]
  have hdiff : |‖average P‖^2-‖average Q‖^2|≤4*ρ*A:=by
    rw [he,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/16)]
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)).trans
    calc
      _≤(1/16:ℝ)*∑_i : PathIndex,4*ρ*A:=mul_le_mul_of_nonneg_left
        (sum_le_sum (fun i _=>hsq i)) (by norm_num)
      _= _ :=by norm_num [PathIndex,MaxwellAveragedBlock.Cell];ring
  have hfactor : |‖average P‖^2-‖average Q‖^2|=
      |‖average P‖-‖average Q‖| *(‖average P‖+‖average Q‖):=by
    rw [←abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),←abs_mul]
    congr 1
    ring
  rw [hfactor] at hdiff
  have hh:=mul_nonneg (abs_nonneg (‖average P‖-‖average Q‖))
    (show 0≤‖average P‖+‖average Q‖-1 by linarith only [hp,hq])
  change |‖average P‖-‖average Q‖|≤4*ρ*A
  nlinarith only [hdiff,hh]

lemma radial_pairwise_ordered {s ρ r t : ℝ} (hs : 0≤s) (hr : (1/2:ℝ)≤r)
    (ht : t≤1) (hrt : r≤t) (hd : 1-r≤ρ^2) :
    |radial s t-radial s r|≤(s+424)*ρ^2*(t-r) := by
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=radial s) (f':=deriv (radial s)) (a:=r) (b:=t) (C:=(s+424)*ρ^2)
    (fun x _=>by simpa only [(hasDerivAt_radial s x).deriv] using
      (hasDerivAt_radial s x).hasDerivWithinAt)
    (fun x hx=>by
      have hb:=abs_deriv_radial_le hs (hr.trans hx.1) (hx.2.le.trans ht)
      have hxρ : 1-x≤ρ^2:=by linarith only [hd,hx.1]
      exact (show ‖deriv (radial s) x‖≤(s+424)*(1-x) by simpa using hb).trans
        (mul_le_mul_of_nonneg_left hxρ (by linarith only [hs])))
    t ⟨hrt,le_rfl⟩
  simpa only [Real.norm_eq_abs] using hh

/-- Cubic response size follows from the exact finite jet and path dispersion. -/
lemma remainder_pairwise (P Q : PathIndex → ℍ) (hP : ∀i,‖P i‖=1)
    (hQ : ∀i,‖Q i‖=1) {s ρ : ℝ} (hs : 0≤s) (hρ : 0≤ρ)
    (hcP : ∀i,‖P i-average P‖≤ρ) (hcQ : ∀i,‖Q i-average Q‖≤ρ)
    (hp : (1/2:ℝ)≤‖average P‖) (hq : (1/2:ℝ)≤‖average Q‖) :
    |remainder s (average P)-remainder s (average Q)|≤
      4*(s+424)*ρ^3*(∑i,‖P i-Q i‖) := by
  have hpr:=norm_average_le_one P (fun i=>(hP i).le)
  have hqr:=norm_average_le_one Q (fun i=>(hQ i).le)
  have hpd:=average_defect_le hP hρ hcP
  have hqd:=average_defect_le hQ hρ hcQ
  have hl : |radial s ‖average P‖-radial s ‖average Q‖|≤
      (s+424)*ρ^2*|‖average P‖-‖average Q‖|:=by
    rcases le_total ‖average P‖ ‖average Q‖ with h|h
    · have hh:=radial_pairwise_ordered hs hp hqr h hpd
      calc
        _=|radial s ‖average Q‖-radial s ‖average P‖|:=abs_sub_comm _ _
        _≤(s+424)*ρ^2*(‖average Q‖-‖average P‖):=hh
        _= _ :=by rw [abs_of_nonpos (sub_nonpos.mpr h)];ring
    · have hh:=radial_pairwise_ordered hs hq hpr h hqd
      simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using hh
  rw [remainder_eq,remainder_eq]
  exact hl.trans ((mul_le_mul_of_nonneg_left (average_radius_pairwise P Q hP hQ hρ hcP hcQ hp hq)
    (mul_nonneg (by linarith only [hs]) (sq_nonneg ρ))).trans_eq (by ring))


def regularPaths (ρ : ℝ) : Set (PathIndex → ℍ):={P | (∀i,‖P i‖=1) ∧
    (1/2:ℝ)≤‖average P‖ ∧ ∀i,‖P i-average P‖≤ρ}

/-- A single bounded path completion, with no convexity premise on its agreement set. -/
lemma exists_path_completion {s ρ : ℝ} (hs : 0≤s) (hρ : 0≤ρ) :
    ∃g : (PathIndex → ℍ)→ℝ, Continuous g ∧
      (∀P∈regularPaths ρ,g P=remainder s (average P)) ∧
      (∀P,|g P|≤(s/2+424)*ρ^4) ∧
      ∀P Q,|g P-g Q|≤4*(s+424)*ρ^3*(∑i,‖P i-Q i‖) := by
  have hK : 0≤(s/2+424)*ρ^4:=mul_nonneg (by linarith only [hs]) (pow_nonneg hρ _)
  have hL : 0≤4*(s+424)*ρ^3:=by positivity
  have hb : ∀P∈regularPaths ρ,|remainder s (average P)|≤(s/2+424)*ρ^4:=by
    intro P hP
    have hnorm:=norm_average_le_one P (fun i=>(hP.1 i).le)
    have hδ:=average_defect_le hP.1 hρ hP.2.2
    have hh:=remainder_regular hs (average P) hP.2.1 hnorm
    apply hh.trans
    have hp:=pow_le_pow_left₀ (sub_nonneg.mpr hnorm) hδ 2
    have he : (ρ^2)^2=ρ^4:=by ring
    rw [he] at hp
    exact mul_le_mul_of_nonneg_left hp (by linarith only [hs])
  obtain ⟨g,hg,he,hb,hgLip⟩:=Mettapedia.Analysis.WeightedLipschitzExtension.exists_continuous_bounded_extension
    (regularPaths ρ) (fun P=>remainder s (average P)) (fun _=>4*(s+424)*ρ^3)
    (fun _=>hL) hK hb (by
      intro P hP Q hQ
      simpa only [Mettapedia.Analysis.WeightedLipschitzExtension.weightedDistance,←mul_sum] using
        remainder_pairwise P Q hP.1 hQ.1 hs hρ hP.2.2 hQ.2.2 hP.2.1 hQ.2.1)
  refine ⟨g,hg,fun P hP=>(he hP).symm,hb,?_⟩
  intro P Q
  simpa only [Mettapedia.Analysis.WeightedLipschitzExtension.weightedDistance,←mul_sum] using hgLip P Q

open SU2WilsonBlockPilot SU2WilsonBlockIntegration StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAveragedBlock

lemma quaternion_chord_sq (u v : SU2) :
    ‖quaternion u-quaternion v‖^2=2*potential (u*v⁻¹) := by
  have he : (quaternion u-quaternion v)*quaternion (v⁻¹)=quaternion (u*v⁻¹)-1:=by
    rw [sub_mul,←quaternion_mul,←quaternion_mul,mul_inv_cancel,quaternion_one]
  have hn:=congrArg (fun q : ℍ=>‖q‖^2) he
  rw [norm_mul,norm_quaternion,mul_one,norm_quaternion_sub_one_sq] at hn
  exact hn

lemma centered_average_le (P : PathIndex → ℍ) (q : ℍ) {ρ : ℝ}
    (hc : ∀i,‖P i-q‖≤ρ) (i : PathIndex) : ‖P i-average P‖≤2*ρ := by
  have havg : ‖average P-q‖≤ρ:=by
    rw [←average_const q,←average_sub]
    apply (average_norm_le (fun i=>P i-q)).trans
    calc
      _≤(1/16:ℝ)*∑_i : PathIndex,ρ:=mul_le_mul_of_nonneg_left
        (sum_le_sum (fun i _=>hc i)) (by norm_num)
      _= _ :=by norm_num [PathIndex,MaxwellAveragedBlock.Cell];ring
  have he : P i-average P=(P i-q)+(q-average P):=by abel
  rw [he]
  exact (norm_add_le _ _).trans (by rw [norm_sub_rev q];linarith only [hc i,havg])

/-- Actual regular Wilson fields give the required dispersion radius before volume. -/
lemma regular_fine_paths {ε : ℝ} (hε : 0≤ε) (hε1 : ε≤1/4096) {n : ℕ}
    (U : Field (doubleIndex n))
    (hU : ∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i=>U (linkAt p i)))≤ε)
    (l : Link 4 n) : (fun b=>quaternion (path U l b))∈regularPaths (128*Real.sqrt ε) := by
  refine ⟨fun _=>norm_quaternion _,norm_mean_ge_half U hε hε1 hU l,?_⟩
  intro b
  have hc (b : PathIndex) : ‖quaternion (path U l b)-quaternion (blockField U l)‖≤64*Real.sqrt ε:=by
    have hh:=mul_le_mul_of_nonneg_left (path_potential_bound U hε hU l b) (by norm_num : (0:ℝ)≤2)
    rw [←quaternion_chord_sq] at hh
    have hsq:=Real.sq_sqrt hε
    have hn:=norm_nonneg (quaternion (path U l b)-quaternion (blockField U l))
    have hp:=Real.sqrt_nonneg ε
    nlinarith only [hh,hsq,hn,hp]
  have hh:=centered_average_le (fun b=>quaternion (path U l b)) (quaternion (blockField U l)) hc b
  convert hh using 1;ring

/-- The path completion is chosen before every torus and fine background. -/
lemma exists_regular_kernel_completion {s ε : ℝ} (hs : 0≤s) (hε : 0≤ε) (hε1 : ε≤1/4096) :
    ∃g : (PathIndex → ℍ)→ℝ, Continuous g ∧
      (∀n (U : Field (doubleIndex n)),
        (∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i=>U (linkAt p i)))≤ε)→
        ∀l : Link 4 n,g (fun b=>quaternion (path U l b))=remainder s (mean U l)) ∧
      (∀P,|g P|≤(s/2+424)*(128*Real.sqrt ε)^4) ∧
      ∀P Q,|g P-g Q|≤4*(s+424)*(128*Real.sqrt ε)^3*(∑i,‖P i-Q i‖) := by
  obtain ⟨g,hg,he,hb,hl⟩:=exists_path_completion (ρ:=128*Real.sqrt ε) hs (mul_nonneg (by norm_num) (Real.sqrt_nonneg ε))
  refine ⟨g,hg,?_,hb,hl⟩
  intro n U hU l
  exact he _ (regular_fine_paths hε hε1 U hU l)


open SU2WilsonAveragedLinearization (walkSum walkSum_map)
open SU2WilsonAveragedNormalizerHessian (pathBudget sum_pathBudget_sq_le)

lemma mul_chord_le (u u' v v' : SU2) :
    ‖quaternion (u*v)-quaternion (u'*v')‖≤
      ‖quaternion u-quaternion u'‖+‖quaternion v-quaternion v'‖ := by
  have he : quaternion (u*v)-quaternion (u'*v')=
      (quaternion u-quaternion u')*quaternion v+quaternion u'*(quaternion v-quaternion v'):=by
    simp only [quaternion_mul]
    noncomm_ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_quaternion,norm_quaternion,mul_one,one_mul]

lemma inv_chord (u v : SU2) :
    ‖quaternion u⁻¹-quaternion v⁻¹‖=‖quaternion u-quaternion v‖ := by
  have he (u : SU2) : quaternion u⁻¹=star (quaternion u):=by
    rw [quaternion_inv,Quaternion.inv_def,normSq_quaternion]
    simp
  rw [he,he,←star_sub,norm_star]

lemma walk_chord_le {n : ℕ} (U V : Field n) (a : Link 4 n → ℝ)
    (hd : ∀e,‖quaternion (U e)-quaternion (V e)‖≤a e) (x : Site 4 n) (ds : List (Fin 4)) :
    ‖quaternion (walk U x ds)-quaternion (walk V x ds)‖≤walkSum a x ds := by
  induction ds generalizing x with
  | nil => simp [walk,walkSum]
  | cons μ ds ih =>
    rw [walk,walk,walkSum]
    exact (mul_chord_le _ _ _ _).trans (add_le_add (hd _) (ih _))

/-- Noncommuting endpoint connectors and both translated links retain their order. -/
lemma path_chord_le {n : ℕ} (U V : Field (doubleIndex n)) (a : Link 4 (doubleIndex n) → ℝ)
    (hd : ∀e,‖quaternion (U e)-quaternion (V e)‖≤a e) (l : Link 4 n) (b : PathIndex) :
    ‖quaternion (path U l b)-quaternion (path V l b)‖≤pathBudget a l b := by
  have h0:=walk_chord_le U V a hd (doubleSite l.1) (directions b)
  have h3:=walk_chord_le U V a hd (doubleSite (l.1+step l.2)) (directions b)
  change ‖quaternion (connector U l.1 b)-quaternion (connector V l.1 b)‖≤_ at h0
  change ‖quaternion (connector U (l.1+step l.2) b)-quaternion (connector V (l.1+step l.2) b)‖≤_ at h3
  have hm0:=mul_chord_le (connector U l.1 b) (connector V l.1 b)
    (U (MaxwellAveragedBlock.cellPoint l.1 b,l.2)) (V (MaxwellAveragedBlock.cellPoint l.1 b,l.2))
  have hm1:=mul_chord_le (connector U l.1 b*U (MaxwellAveragedBlock.cellPoint l.1 b,l.2))
    (connector V l.1 b*V (MaxwellAveragedBlock.cellPoint l.1 b,l.2))
    (U (MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2))
    (V (MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2))
  have hm2:=mul_chord_le
    (connector U l.1 b*U (MaxwellAveragedBlock.cellPoint l.1 b,l.2)*
      U (MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2))
    (connector V l.1 b*V (MaxwellAveragedBlock.cellPoint l.1 b,l.2)*
      V (MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2))
    (connector U (l.1+step l.2) b)⁻¹ (connector V (l.1+step l.2) b)⁻¹
  rw [inv_chord] at hm2
  change _≤_ at hm2
  dsimp only [path,pathBudget]
  linarith only [hm0,hm1,hm2,h0,h3,hd (MaxwellAveragedBlock.cellPoint l.1 b,l.2),
    hd (MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2)]

private def walkLinear {n : ℕ} (x : Site 4 n) : List (Fin 4) → (Link 4 n → ℝ) →ₗ[ℝ] ℝ
  | [] => 0
  | μ::ds => LinearMap.proj (x,μ)+walkLinear (x+step μ) ds

private lemma walkLinear_apply {n : ℕ} (x : Site 4 n) (ds : List (Fin 4)) (a : Link 4 n → ℝ) :
    walkLinear x ds a=walkSum a x ds := by
  induction ds generalizing x with
  | nil => rfl
  | cons μ ds ih => simp only [walkLinear,LinearMap.add_apply,LinearMap.proj_apply,ih,walkSum]

private def pathLinear {n : ℕ} (l : Link 4 n) (b : PathIndex) :
    (Link 4 (doubleIndex n) → ℝ) →ₗ[ℝ] ℝ :=
  walkLinear (doubleSite l.1) (directions b)+LinearMap.proj (MaxwellAveragedBlock.cellPoint l.1 b,l.2)+
    LinearMap.proj (MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2)+
      walkLinear (doubleSite (l.1+step l.2)) (directions b)

private lemma pathLinear_apply {n : ℕ} (l : Link 4 n) (b : PathIndex)
    (a : Link 4 (doubleIndex n) → ℝ) : pathLinear l b a=pathBudget a l b := by
  simp only [pathLinear,LinearMap.add_apply,LinearMap.proj_apply,walkLinear_apply,pathBudget]

lemma pathBudget_basis {n : ℕ} (l : Link 4 n) (b : PathIndex) (a : Link 4 (doubleIndex n) → ℝ) :
    pathBudget a l b=∑e,pathBudget (Pi.single e 1) l b*a e := by
  classical
  have ha : a=∑e,a e • (Pi.single e (1:ℝ) : Link 4 (doubleIndex n)→ℝ):=by
    ext e
    simp [Pi.single_apply]
  calc
    _=pathLinear l b (∑e,a e • (Pi.single e (1:ℝ) : Link 4 (doubleIndex n)→ℝ)):=by
      rw [←ha,pathLinear_apply]
    _= _ :=by
      rw [map_sum]
      simp only [map_smul,smul_eq_mul,pathLinear_apply]
      apply sum_congr rfl
      intro e _
      ring

private lemma pathBudget_basis_integer {n : ℕ} (l : Link 4 n) (b : PathIndex)
    (e : Link 4 (doubleIndex n)) : ∃z : ℤ,pathBudget (Pi.single e 1) l b=(z:ℝ) := by
  classical
  let aZ : Link 4 (doubleIndex n)→ℤ:=Pi.single e 1
  have ha : (fun f=>(aZ f:ℝ))=Pi.single e (1:ℝ):=by
    ext f
    simp [aZ,Pi.single_apply]
  have hw (x : Site 4 (doubleIndex n)) (ds : List (Fin 4)) :
      walkSum (Pi.single e (1:ℝ)) x ds=((walkSum aZ x ds:ℤ):ℝ):=by
    have hh:=walkSum_map (Int.castAddHom ℝ) aZ x ds
    change walkSum (fun f=>(aZ f:ℝ)) x ds=((walkSum aZ x ds:ℤ):ℝ) at hh
    rw [ha] at hh
    exact hh
  let z:=walkSum aZ (doubleSite l.1) (directions b)+aZ (MaxwellAveragedBlock.cellPoint l.1 b,l.2)+
    aZ (MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2)+
      walkSum aZ (doubleSite (l.1+step l.2)) (directions b)
  refine ⟨z,?_⟩
  unfold pathBudget
  rw [hw,hw]
  dsimp [z]
  push_cast
  rw [←ha]

lemma pathBudget_basis_le_sq {n : ℕ} (l : Link 4 n) (b : PathIndex)
    (e : Link 4 (doubleIndex n)) : pathBudget (Pi.single e 1) l b≤(pathBudget (Pi.single e 1) l b)^2 := by
  obtain ⟨z,hz⟩:=pathBudget_basis_integer l b e
  rw [hz]
  have hh : z≤z^2:=by
    by_cases h : z≤0
    · exact h.trans (sq_nonneg z)
    · have hz1 : 1≤z:=by omega
      have hp:=mul_nonneg (by omega : 0≤z) (by omega : 0≤z-1)
      nlinarith only [hp]
  exact_mod_cast hh

lemma sum_pathBudget_basis_le {n : ℕ} (e : Link 4 (doubleIndex n)) :
    (∑l : Link 4 n,∑b : PathIndex,pathBudget (Pi.single e 1) l b)≤2056 := by
  classical
  have hh:=sum_pathBudget_sq_le (Pi.single e (1:ℝ))
  have hm : MaxwellAveragedGap.mass (Pi.single e (1:ℝ))=1:=by
    simp [MaxwellAveragedGap.mass,Pi.single_apply]
  rw [hm,mul_one] at hh
  exact (sum_le_sum (fun l _=>sum_le_sum (fun b _=>pathBudget_basis_le_sq l b e))).trans hh

/-- The integer path-incidence coefficients convert the existing quadratic budget to an L1 budget. -/
lemma sum_pathBudget_le {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ) (ha : ∀e,0≤a e) :
    (∑l : Link 4 n,∑b : PathIndex,pathBudget a l b)≤2056*∑e,a e := by
  classical
  calc
    _=∑l : Link 4 n,∑b : PathIndex,∑e,pathBudget (Pi.single e 1) l b*a e:=by
      apply sum_congr rfl
      intro l _
      apply sum_congr rfl
      intro b _
      exact pathBudget_basis l b a
    _=∑l : Link 4 n,∑e,∑b : PathIndex,pathBudget (Pi.single e 1) l b*a e:=by
      apply sum_congr rfl
      intro l _
      rw [sum_comm]
    _=∑e,∑l : Link 4 n,∑b : PathIndex,pathBudget (Pi.single e 1) l b*a e:=sum_comm
    _=∑e,(∑l : Link 4 n,∑b : PathIndex,pathBudget (Pi.single e 1) l b)*a e:=by simp only [sum_mul]
    _≤∑e,2056*a e:=sum_le_sum (fun e _=>mul_le_mul_of_nonneg_right (sum_pathBudget_basis_le e) (ha e))
    _= _ :=(mul_sum ..).symm


def pathLipschitzBudget (s ε : ℝ) : ℝ:=4*(s+424)*(128*Real.sqrt ε)^3

def linkLipschitzBudget (s ε : ℝ) : ℝ:=2056*pathLipschitzBudget s ε

lemma pathLipschitzBudget_nonneg {s : ℝ} (hs : 0≤s) (ε : ℝ) : 0≤pathLipschitzBudget s ε:=by
  unfold pathLipschitzBudget
  positivity

lemma linkLipschitzBudget_nonneg {s : ℝ} (hs : 0≤s) (ε : ℝ) : 0≤linkLipschitzBudget s ε:=
  mul_nonneg (by norm_num) (pathLipschitzBudget_nonneg hs ε)

def totalRemainder (s : ℝ) (n : ℕ) (U : Field (doubleIndex n)) : ℝ:=
  ∑l : Link 4 n,remainder s (mean U l)

/-- A complete-lattice pairwise bound with a volume-independent coefficient. -/
lemma total_remainder_pairwise {s ε : ℝ} (hs : 0≤s) (hε : 0≤ε) (hε1 : ε≤1/4096) {n : ℕ}
    (U V : Field (doubleIndex n))
    (hU : ∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i=>U (linkAt p i)))≤ε)
    (hV : ∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i=>V (linkAt p i)))≤ε) :
    |totalRemainder s n U-totalRemainder s n V|≤
      linkLipschitzBudget s ε*(∑e : Link 4 (doubleIndex n),‖quaternion (U e)-quaternion (V e)‖) := by
  let a : Link 4 (doubleIndex n)→ℝ:=fun e=>‖quaternion (U e)-quaternion (V e)‖
  have hL:=pathLipschitzBudget_nonneg hs ε
  have hlocal (l : Link 4 n) : |remainder s (mean U l)-remainder s (mean V l)|≤
      pathLipschitzBudget s ε*∑b : PathIndex,‖quaternion (path U l b)-quaternion (path V l b)‖:=by
    have hP:=regular_fine_paths hε hε1 U hU l
    have hQ:=regular_fine_paths hε hε1 V hV l
    exact remainder_pairwise _ _ hP.1 hQ.1 hs (mul_nonneg (by norm_num) (Real.sqrt_nonneg ε))
      hP.2.2 hQ.2.2 hP.2.1 hQ.2.1
  unfold totalRemainder
  rw [←sum_sub_distrib]
  calc
    _≤∑l : Link 4 n,|remainder s (mean U l)-remainder s (mean V l)|:=abs_sum_le_sum_abs _ _
    _≤∑l : Link 4 n,pathLipschitzBudget s ε*∑b : PathIndex,
      ‖quaternion (path U l b)-quaternion (path V l b)‖:=sum_le_sum (fun l _=>hlocal l)
    _=pathLipschitzBudget s ε*(∑l : Link 4 n,∑b : PathIndex,
      ‖quaternion (path U l b)-quaternion (path V l b)‖):=(mul_sum ..).symm
    _≤pathLipschitzBudget s ε*(∑l : Link 4 n,∑b : PathIndex,pathBudget a l b):=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun l _=>sum_le_sum (fun b _=>
        path_chord_le U V a (fun _=>le_rfl) l b))) hL
    _≤pathLipschitzBudget s ε*(2056*∑e,a e):=
      mul_le_mul_of_nonneg_left (sum_pathBudget_le a (fun _=>norm_nonneg _)) hL
    _= _ :=by unfold linkLipschitzBudget;ring

lemma expChart_chord_le {r : ℝ} {a b : Vector} (ha : ‖a‖≤r) (hb : ‖b‖≤r) :
    ‖quaternion (expChart a)-quaternion (expChart b)‖≤Real.exp r*‖a-b‖ := by
  let f : Vector→ℍ:=fun a=>NormedSpace.exp (imaginary a)
  have hf : ContDiff ℝ ω f:=contDiff_quaternion_exp.comp imaginaryL.contDiff
  have hd (x : Vector) (hx : x∈Metric.closedBall 0 r) : ‖fderiv ℝ f x‖≤Real.exp r:=by
    have hh:=norm_iteratedFDeriv_exp_comp_le imaginaryL norm_imaginaryL_le x 1
    simp only [norm_iteratedFDeriv_one,imaginaryL_apply,norm_imaginary] at hh
    exact hh.trans (Real.exp_le_exp.mpr (by simpa only [Metric.mem_closedBall,dist_zero_right] using hx))
  have hh:=Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _=>hf.differentiable (by simp) x) hd
    (convex_closedBall (0:Vector) r)
    (show b∈Metric.closedBall 0 r by simpa only [Metric.mem_closedBall,dist_zero_right] using hb)
    (show a∈Metric.closedBall 0 r by simpa only [Metric.mem_closedBall,dist_zero_right] using ha)
  simpa only [quaternion_expChart] using hh


lemma total_remainder_bound {s ε : ℝ} (hs : 0≤s) (hε : 0≤ε) (hε1 : ε≤1/4096) {n : ℕ}
    (U : Field (doubleIndex n))
    (hU : ∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i=>U (linkAt p i)))≤ε) :
    |totalRemainder s n U|≤(Fintype.card (Link 4 n):ℝ)*((s/2+424)*(2048*ε)^2) := by
  unfold totalRemainder
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun l _=>remainder_fine_regular hs hε hε1 U hU l)).trans
  simp only [sum_const,card_univ,nsmul_eq_mul]
  exact le_rfl

open SU2WilsonAveragedRooted (RootIndex RootConfig rootedSection rootedChart)

lemma mul_right_chord (u v w : SU2) :
    ‖quaternion (u*w)-quaternion (v*w)‖=‖quaternion u-quaternion v‖ := by
  rw [quaternion_mul,quaternion_mul,←sub_mul,norm_mul,norm_quaternion,mul_one]

lemma sum_section_chord (n : ℕ) (c d : Field n)
    (v w : SU2WilsonAssembly.ScaleTwo.TreeGauge.Field n) :
    (∑e : Link 4 (doubleIndex n),‖quaternion (SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n c v e)-
      quaternion (SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n d w e)‖)=
      (∑l : Link 4 n,‖quaternion (c l)-quaternion (d l)‖)+
      ∑j : SU2WilsonAssembly.ScaleTwo.TreeGauge.CoTreeLink n,‖quaternion (v j)-quaternion (w j)‖ := by
  classical
  rw [←(blockIndexEquiv 4 n).sum_comp (fun e=>
    ‖quaternion (SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n c v e)-
      quaternion (SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n d w e)‖)]
  simp only [Fintype.sum_sum_type,blockIndexEquiv_first,blockIndexEquiv_second,blockIndexEquiv_unused,
    SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_first,
    SU2WilsonAssembly.ScaleTwo.chart_second,SU2WilsonAssembly.ScaleTwo.chart_unused,
    SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,Pi.one_apply,inv_one,one_mul,
    sub_self,norm_zero,sum_const_zero,zero_add]
  congr 1
  rw [←Fintype.sum_subtype_add_sum_subtype
    (fun j : UnusedLink 4 n=>WilsonBlockGauge.IsTree j.val)
    (fun j=>‖quaternion ((SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin n ((1,1),v)).2 j)-
      quaternion ((SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin n ((1,1),w)).2 j)‖)]
  have ht (a : SU2WilsonAssembly.ScaleTwo.TreeGauge.Field n)
      (j : SU2WilsonAssembly.ScaleTwo.TreeGauge.TreeUnusedLink n) :
      (SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin n ((1,1),a)).2 j.val=1 := by
    rw [SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_tree n (1,1) a j.val j.property]
    rfl
  have hc (a : SU2WilsonAssembly.ScaleTwo.TreeGauge.Field n)
      (j : SU2WilsonAssembly.ScaleTwo.TreeGauge.CoTreeLink n) :
      (SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin n ((1,1),a)).2 j.val=a j :=
    SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_cotree n (1,1) a j.val j.property
  change (∑j : SU2WilsonAssembly.ScaleTwo.TreeGauge.TreeUnusedLink n,
    ‖quaternion ((SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin n ((1,1),v)).2 j.val)-
      quaternion ((SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin n ((1,1),w)).2 j.val)‖)+
    (∑j : SU2WilsonAssembly.ScaleTwo.TreeGauge.CoTreeLink n,
    ‖quaternion ((SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin n ((1,1),v)).2 j.val)-
      quaternion ((SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin n ((1,1),w)).2 j.val)‖)=_
  simp only [ht,hc,sub_self,norm_zero,sum_const_zero,zero_add]

/-- Every independent root variable occurs in exactly one nonfixed fine link. -/
lemma rootedSection_chord_sum (n : ℕ) (V : Field n) (u w : RootConfig n) :
    (∑e : Link 4 (doubleIndex n),‖quaternion (rootedSection n V u e)-
      quaternion (rootedSection n V w e)‖)=∑i : RootIndex n,‖quaternion (u i)-quaternion (w i)‖ := by
  rw [rootedSection,rootedSection,sum_section_chord]
  simp only [Pi.mul_apply,mul_right_chord,Fintype.sum_sum_type]


def relativeRootedChart (n : ℕ) (V : Field n) (w : RootConfig n) (A : RootIndex n→Vector) :
    Field (doubleIndex n):=rootedSection n V (fun i=>expChart (A i)*w i)

def regularRootedChart (n : ℕ) (V : Field n) (w : RootConfig n) (r ε : ℝ) : Set (RootIndex n→Vector):=
  {A | (∀i,‖A i‖≤r) ∧ ∀p : Plaquette 4 (doubleIndex n),
    potential (holonomy (fun i=>relativeRootedChart n V w A (linkAt p i)))≤ε}

lemma rooted_remainder_pairwise {s ε : ℝ} (hs : 0≤s) (hε : 0≤ε) (hε1 : ε≤1/4096)
    (r : ℝ) (n : ℕ) (V : Field n) (w : RootConfig n)
    (A B : RootIndex n→Vector) (hA : A∈regularRootedChart n V w r ε)
    (hB : B∈regularRootedChart n V w r ε) :
    |totalRemainder s n (relativeRootedChart n V w A)-totalRemainder s n (relativeRootedChart n V w B)|≤
      (linkLipschitzBudget s ε*Real.exp r)*(∑i,‖A i-B i‖) := by
  have hh:=total_remainder_pairwise hs hε hε1
    (relativeRootedChart n V w A) (relativeRootedChart n V w B) hA.2 hB.2
  change _≤linkLipschitzBudget s ε*(∑e : Link 4 (doubleIndex n),
    ‖quaternion (rootedSection n V (fun i=>expChart (A i)*w i) e)-
      quaternion (rootedSection n V (fun i=>expChart (B i)*w i) e)‖) at hh
  rw [rootedSection_chord_sum] at hh
  simp only [mul_right_chord] at hh
  apply hh.trans
  calc
    _≤linkLipschitzBudget s ε*(∑i,Real.exp r*‖A i-B i‖):=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun i _=>expChart_chord_le (hA.1 i) (hB.1 i)))
        (linkLipschitzBudget_nonneg hs ε)
    _= _ :=by rw [←mul_sum];ring

/-- The bounded root completion agrees on the actual fine-regular chart. -/
lemma exists_rooted_completion {s ε : ℝ} (hs : 0≤s) (hε : 0≤ε) (hε1 : ε≤1/4096)
    (r : ℝ) (n : ℕ) (V : Field n) (w : RootConfig n) :
    ∃g : (RootIndex n→Vector)→ℝ, Continuous g ∧
      (∀A∈regularRootedChart n V w r ε,g A=totalRemainder s n (relativeRootedChart n V w A)) ∧
      (∀A,|g A|≤(Fintype.card (Link 4 n):ℝ)*((s/2+424)*(2048*ε)^2)) ∧
      ∀A B,|g A-g B|≤(linkLipschitzBudget s ε*Real.exp r)*(∑i,‖A i-B i‖) := by
  have hL : 0≤linkLipschitzBudget s ε*Real.exp r:=
    mul_nonneg (linkLipschitzBudget_nonneg hs ε) (Real.exp_nonneg _)
  have hK : 0≤(Fintype.card (Link 4 n):ℝ)*((s/2+424)*(2048*ε)^2):=by positivity
  obtain ⟨g,hg,he,hb,hl⟩:=Mettapedia.Analysis.WeightedLipschitzExtension.exists_continuous_bounded_extension
    (regularRootedChart n V w r ε) (fun A=>totalRemainder s n (relativeRootedChart n V w A))
    (fun _=>linkLipschitzBudget s ε*Real.exp r) (fun _=>hL) hK
    (fun A hA=>total_remainder_bound hs hε hε1 (relativeRootedChart n V w A) hA.2) (by
      intro A hA B hB
      simpa only [Mettapedia.Analysis.WeightedLipschitzExtension.weightedDistance,←mul_sum] using
        rooted_remainder_pairwise hs hε hε1 r n V w A B hA hB)
  refine ⟨g,hg,fun A hA=>(he hA).symm,hb,?_⟩
  intro A B
  simpa only [Mettapedia.Analysis.WeightedLipschitzExtension.weightedDistance,←mul_sum] using hl A B

open WilsonReferenceSourceComparison (Noise)

def realTangent (n : ℕ) (x : Noise n→ℝ) : RootIndex n→Vector:=
  fun i=>WithLp.toLp 2 (fun a : Fin 3=>x (i,a))

@[fun_prop] lemma continuous_realTangent (n : ℕ) : Continuous (realTangent n) := by
  unfold realTangent
  fun_prop

lemma vector_norm_le_l1 (v : Vector) : ‖v‖≤∑a : Fin 3,|v a| := by
  have he : v=∑a : Fin 3,(PiLp.single 2 a (v a) : Vector):=by
    ext a
    simp
  calc
    _=‖∑a : Fin 3,(PiLp.single 2 a (v a) : Vector)‖:=congrArg norm he
    _≤∑a : Fin 3,‖(PiLp.single 2 a (v a) : Vector)‖:=norm_sum_le _ _
    _= _ :=by simp only [PiLp.norm_single,Real.norm_eq_abs]

lemma realTangent_l1 (n : ℕ) (x y : Noise n→ℝ) :
    (∑i : RootIndex n,‖realTangent n x i-realTangent n y i‖)≤∑i : Noise n,|x i-y i| := by
  rw [Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  exact vector_norm_le_l1 (realTangent n x i-realTangent n y i)

def framedRealTangent (n : ℕ) (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector) (x : Noise n→ℝ) : RootIndex n→Vector:=
  fun i=>O i (realTangent n x i)

@[fun_prop] lemma continuous_framedRealTangent (n : ℕ) (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector) :
    Continuous (framedRealTangent n O) := by
  unfold framedRealTangent
  fun_prop

lemma framedRealTangent_l1 (n : ℕ) (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector) (x y : Noise n→ℝ) :
    (∑i : RootIndex n,‖framedRealTangent n O x i-framedRealTangent n O y i‖)≤∑i : Noise n,|x i-y i| := by
  simpa only [framedRealTangent,←map_sub,LinearIsometryEquiv.norm_map] using realTangent_l1 n x y

/-- Independent isometric Lie frames preserve the scalar-coordinate response price. -/
lemma exists_real_completion {s ε : ℝ} (hs : 0≤s) (hε : 0≤ε) (hε1 : ε≤1/4096)
    (r : ℝ) (n : ℕ) (V : Field n) (w : RootConfig n)
    (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector) :
    ∃R : (Noise n→ℝ)→ℝ, Continuous R ∧
      (∀x,framedRealTangent n O x∈regularRootedChart n V w r ε→
        R x=totalRemainder s n (relativeRootedChart n V w (framedRealTangent n O x))) ∧
      (∀x,|R x|≤(Fintype.card (Link 4 n):ℝ)*((s/2+424)*(2048*ε)^2)) ∧
      ∀x y,|R x-R y|≤(linkLipschitzBudget s ε*Real.exp r)*(∑i,|x i-y i|) := by
  obtain ⟨g,hg,he,hb,hl⟩:=exists_rooted_completion hs hε hε1 r n V w
  refine ⟨fun x=>g (framedRealTangent n O x),hg.comp (continuous_framedRealTangent n O),?_,?_,?_⟩
  · intro x hx
    exact he _ hx
  · exact fun x=>hb _
  · intro x y
    exact (hl _ _).trans (mul_le_mul_of_nonneg_left (framedRealTangent_l1 n O x y)
      (mul_nonneg (linkLipschitzBudget_nonneg hs ε) (Real.exp_nonneg _)))

open Mettapedia.ProbabilityTheory.GaussianQuadraticMoments
open Mettapedia.ProbabilityTheory.GaussianQuadraticSources
open Mettapedia.ProbabilityTheory.GaussianNonlinearSources
open MeasureTheory

def completionEpsilon (s ε r β : ℝ) : ℝ:=linkLipschitzBudget s ε*Real.exp r/Real.sqrt β

/-- One auxiliary completion is selected before every Gaussian depth and selected source. -/
lemma exists_kernel_gaussian_source {s ε β : ℝ} (hs : 0≤s) (hε : 0≤ε) (hε1 : ε≤1/4096)
    (hβ : 0<β) (r : ℝ) (n : ℕ) (V : Field n) (w : RootConfig n)
    (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector) :
    ∃R : (Noise n→ℝ)→ℝ, Continuous R ∧
      (∀x,framedRealTangent n O x∈regularRootedChart n V w r ε→
        R x=totalRemainder s n (relativeRootedChart n V w (framedRealTangent n O x))) ∧
      (∀x,|R x|≤(Fintype.card (Link 4 n):ℝ)*((s/2+424)*(2048*ε)^2)) ∧
      (∀j (T : Finset (Plaquette 4 (doubleIndex n))) t (m : Noise n→ℝ),0≤t→t<1→
        |Real.log (∫z,Real.exp (t*β*WilsonReferenceSourceComparison.sourceEnergy3 n j T m z)
          ∂(realLaw (β • WilsonReferenceSourceComparison.precision n j)).tilted (fun z=>-R z))-
          β*WilsonReferenceSourceComparison.sourceMinimumShift n j T t m-
          Real.log (WilsonReferenceSourceComparison.entropyRatio n j T β t)|≤
          (linkLipschitzBudget s ε*Real.exp r)*(∑i,|WilsonReferenceSourceComparison.sourceCenter n j T t m i|)+
          (9*(T.card:ℝ))*noisePrice (1-t)
            (Real.sqrt t*(completionEpsilon s ε r β*WilsonReferenceSourceComparison.responseBudget))) ∧
      ∀j (T : Finset (Plaquette 4 (doubleIndex n))) t,0≤t→t<1→
        Real.log (∫z,Real.exp (t*β*WilsonReferenceSourceComparison.sourceEnergy3 n j T 0 z)
          ∂(realLaw (β • WilsonReferenceSourceComparison.precision n j)).tilted (fun z=>-R z))≤
          (9*(T.card:ℝ))*(-Real.log (1-t)/2+
            noisePrice (1-t) (Real.sqrt t*(completionEpsilon s ε r β*WilsonReferenceSourceComparison.responseBudget))) := by
  obtain ⟨R,hR,he,hb,hl⟩:=exists_real_completion hs hε hε1 r n V w O
  have hL : 0≤linkLipschitzBudget s ε*Real.exp r:=
    mul_nonneg (linkLipschitzBudget_nonneg hs ε) (Real.exp_nonneg _)
  have hE : 0≤completionEpsilon s ε r β:=div_nonneg hL (Real.sqrt_nonneg _)
  have heq : completionEpsilon s ε r β*Real.sqrt β=linkLipschitzBudget s ε*Real.exp r:=
    div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hβ))
  refine ⟨R,hR,he,hb,?_,?_⟩
  · intro j T t m ht ht1
    have hh:=WilsonReferenceSourceComparison.completion_source_comparison n j T hβ ht ht1 hE m R hR.measurable hb
      (fun x y=>by rw [heq];exact hl x y)
    simpa only [heq] using hh
  · intro j T t ht ht1
    apply WilsonReferenceSourceComparison.zero_mean_completion_source_le n j T hβ ht ht1 hE R hR.measurable hb
    intro x y
    rw [heq]
    exact hl x y


/-- The finite per-level coefficient is divided by beta, rather than iterated through the kernels. -/
lemma completionEpsilon_thermal {β₀ β p : ℝ} (_hβ₀ : 0≤β₀) (hβ : 1≤β) (hwindow : β₀≤2*β)
    (r : ℝ) : completionEpsilon (4*β₀) (p^2/β) r β≤
      (7450694516736:ℝ)*Real.exp r*|p|^3/β := by
  have hβpos : 0<β:=by linarith only [hβ]
  let u:=Real.sqrt β
  have hu : 0<u:=Real.sqrt_pos.mpr hβpos
  have hsq : u^2=β:=Real.sq_sqrt hβpos.le
  have hc : 4*β₀+424≤432*β:=by linarith only [hwindow,hβ]
  unfold completionEpsilon linkLipschitzBudget pathLipschitzBudget
  rw [Real.sqrt_div (sq_nonneg p) β,Real.sqrt_sq_eq_abs]
  change 2056*(4*(4*β₀+424)*(128*(|p|/u))^3)*Real.exp r/u≤_
  calc
    _≤2056*(4*(432*β)*(128*(|p|/u))^3)*Real.exp r/u:=by gcongr
    _= _ :=by
      rw [←hsq]
      field_simp
      ring


private lemma one_add_log_pow_div_tendsto (k : ℕ) :
    Tendsto (fun x : ℝ=>(1+Real.log x)^k/x) atTop (𝓝 0) := by
  let c:=Real.exp 1
  have hc : 0<c:=Real.exp_pos _
  have hx : Tendsto (fun x : ℝ=>c*x) atTop atTop:=(tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id
  have hh:=(Real.tendsto_pow_log_div_mul_add_atTop (1/c) 0 k (one_div_ne_zero hc.ne')).comp hx
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hden : (1/c)*(c*x)+0=x:=by field_simp;ring
  have hlog : Real.log (c*x)=1+Real.log x:=by
    rw [Real.log_mul hc.ne' (ne_of_gt hx)]
    exact congrArg (fun y : ℝ=>y+Real.log x) (Real.log_exp 1)
  change (Real.log (c*x))^k/((1/c)*(c*x)+0)=(1+Real.log x)^k/x
  rw [hden,hlog]

lemma completionEpsilon_window_bound {p₀ β₀ β : ℝ} (hp₀ : 0≤p₀) (hβ₀ : 2≤β₀)
    (hβ : β₀/2≤β) (r : ℝ) :
    completionEpsilon (4*β₀) ((p₀*(1+Real.log β₀)^2)^2/β) r β≤
      (2*7450694516736*Real.exp r*p₀^3)*((1+Real.log β₀)^6/β₀) := by
  have hβ1 : 1≤β:=by linarith only [hβ₀,hβ]
  have hb0 : 0<β₀/2:=by linarith only [hβ₀]
  have hc:=completionEpsilon_thermal (by linarith only [hβ₀]) hβ1 (by linarith only [hβ]) r
    (p:=p₀*(1+Real.log β₀)^2)
  apply hc.trans
  have hnum : 0≤(7450694516736:ℝ)*Real.exp r*|p₀*(1+Real.log β₀)^2|^3:=by positivity
  calc
    _≤(7450694516736:ℝ)*Real.exp r*|p₀*(1+Real.log β₀)^2|^3/(β₀/2):=
      div_le_div_of_nonneg_left hnum hb0 hβ
    _= _ :=by rw [abs_of_nonneg (mul_nonneg hp₀ (sq_nonneg _))];ring

/-- A fixed component threshold works at every current coupling above half the starting one. -/
lemma exists_thermal_completion_window {p₀ δ : ℝ} (hp₀ : 0≤p₀) (hδ : 0<δ) (r : ℝ) :
    ∃B : ℝ,2≤B ∧ ∀β₀, B≤β₀→∀β,β₀/2≤β→
      (p₀*(1+Real.log β₀)^2)^2/β≤1/4096 ∧
      completionEpsilon (4*β₀) ((p₀*(1+Real.log β₀)^2)^2/β) r β≤δ := by
  have h4 : Tendsto (fun x : ℝ=>(2*p₀^2)*((1+Real.log x)^4/x)) atTop (𝓝 0):=by
    simpa only [mul_zero] using tendsto_const_nhds.mul (one_add_log_pow_div_tendsto 4)
  have h6 : Tendsto (fun x : ℝ=>(2*7450694516736*Real.exp r*p₀^3)*((1+Real.log x)^6/x))
      atTop (𝓝 0):=by
    simpa only [mul_zero] using tendsto_const_nhds.mul (one_add_log_pow_div_tendsto 6)
  have he4 : ∀ᶠx : ℝ in atTop,(2*p₀^2)*((1+Real.log x)^4/x)<1/4096:=
    (tendsto_order.1 h4).2 _ (by norm_num)
  have he6 : ∀ᶠx : ℝ in atTop,(2*7450694516736*Real.exp r*p₀^3)*((1+Real.log x)^6/x)<δ:=
    (tendsto_order.1 h6).2 _ hδ
  obtain ⟨B,hB⟩:=eventually_atTop.1 (he4.and he6)
  refine ⟨max B 2,le_max_right _ _,?_⟩
  intro β₀ hβ₀ β hβ
  have hb0 : 2≤β₀:=(le_max_right _ _).trans hβ₀
  have hh:=hB β₀ ((le_max_left _ _).trans hβ₀)
  constructor
  · have hnum : 0≤(p₀*(1+Real.log β₀)^2)^2:=sq_nonneg _
    have hbpos : 0<β₀/2:=by linarith only [hb0]
    calc
      _≤(p₀*(1+Real.log β₀)^2)^2/(β₀/2):=div_le_div_of_nonneg_left hnum hbpos hβ
      _=(2*p₀^2)*((1+Real.log β₀)^4/β₀):=by ring
      _≤_:=hh.1.le
  · exact (completionEpsilon_window_bound hp₀ hb0 hβ r).trans hh.2.le

end Mettapedia.QuantumTheory.YangMills.WilsonKernelCompletion
