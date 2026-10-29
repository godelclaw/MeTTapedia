import Mettapedia.QuantumTheory.YangMills.WilsonConditionalProjection
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSpatialWeights
import Mettapedia.QuantumTheory.YangMills.WilsonFiniteKernelExtraction
import Mettapedia.Analysis.WeightedLipschitzExtension
import Mettapedia.QuantumTheory.YangMills.WilsonReferenceSourceComparison
import Mettapedia.QuantumTheory.YangMills.WilsonGaugeAverage
/-!
# Bounded completions of the actual averaged-kernel residual

Exact unitary dispersion identities give a pairwise Lipschitz bound for
`WilsonFiniteKernelExtraction.remainder` on its nonconvex regular set.
The actual rooted Haar section preserves the sum of quaternion chord
differences exactly. The SU(2) exponential is globally 1-Lipschitz in
quaternion chord distance, and the existing L1 path-overlap bound is 130.

One family of continuous gauge-invariant factors is chosen before volume,
retained fields, root centers, independent isometric Lie frames and source
data. Every factor retains its actual ordered-path support, of cardinality
at most 160, even outside its fine-regular agreement set. Its rooted sum
has response parameter at most `471104225280 * abs p ^ 3 / beta` in the
thermal window. The family has a strictly negative component on the
side-six regular witness when `s > 848` and the regular radius is positive.

For the explicitly normalized auxiliary law obtained by tilting the
complete identity-background Gaussian, the zero-offset source price has
no volume or Gaussian-depth factor. General source means retain their
Gaussian minimum, determinant and displacement. A common smallness
threshold for `p = p0 * (1 + log beta_start)^2` precedes volume,
backgrounds, frames and Gaussian depth. Global value bounds are used for
integrability and cancel from the source price.

The ordered supports of the local factors have radius at most six,
Steiner tree length at most 1920 and incidence at most 130. Regrouping equal
supports gives a spatially weighted value interaction norm at most
`130 * (s/2+424) * (2048*epsilon)^2 * exp(160*a+1920*eta)`.
Its thermal upper bound is `233371074560 * exp(160*a+1920*eta) * abs p^4/beta`,
with one smallness threshold before volume. The total residual is strictly
negative on an actual witness when `s>848` and the admissible regular
radius is positive. This value norm for the completed fine-space kernel
component is not a third/fourth response
bound or a generated coarse interaction estimate.

The generic bounded-completion APIs are also retained; their extensions
need not preserve locality or gauge invariance outside the agreement set.
Global smoothness is not asserted for either completion. The generated
prior, nonlinear block-constraint and inserted-source Taylor remainders,
complete matched flat kinetic data and sourced regional/bad normalizers
remain application obligations. `WilsonHaarCompletion` separately includes
the exact regular chart Haar factor. No full current-law Haar source bound
is inferred here.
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
      ‖quaternion u-quaternion u'‖+‖quaternion v-quaternion v'‖ :=
  SU2WilsonAveragedFiniteEnergy.norm_quaternion_mul_difference_le u v u' v'

lemma inv_chord (u v : SU2) :
    ‖quaternion u⁻¹-quaternion v⁻¹‖=‖quaternion u-quaternion v‖ :=
  SU2WilsonAveragedFiniteEnergy.norm_quaternion_inv_difference u v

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

/-- The existing sharper L1 estimate implies the compatibility envelope. -/
lemma sum_pathBudget_le {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ) (ha : ∀e,0≤a e) :
    (∑l : Link 4 n,∑b : PathIndex,pathBudget a l b)≤2056*∑e,a e := by
  exact (SU2WilsonAveragedFiniteEnergy.sum_pathBudget_le a ha).trans
    (mul_le_mul_of_nonneg_right (by norm_num : (130:ℝ)≤2056) (sum_nonneg (fun e _=>ha e)))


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

lemma quaternion_inner_coordinates (p q : ℍ) :
    inner ℝ p q=p.re*q.re+inner ℝ (vectorL p) (vectorL q) := by
  simp [Quaternion.inner_def,Quaternion.re_mul,vectorL,PiLp.inner_apply,Fin.sum_univ_three]
  ring

lemma inner_quaternion_expChart (a b : Vector) :
    inner ℝ (quaternion (expChart a)) (quaternion (expChart b))=
      Real.cos ‖a‖*Real.cos ‖b‖+(Real.sinc ‖a‖*Real.sinc ‖b‖)*inner ℝ a b := by
  rw [quaternion_inner_coordinates]
  rw [←scalar_eq_quaternion_re,←scalar_eq_quaternion_re,scalar_expChart,scalar_expChart]
  change _+inner ℝ (vector (expChart a)) (vector (expChart b))=_
  rw [vector_expChart,vector_expChart,real_inner_smul_left,real_inner_smul_right]
  ring

lemma expChart_chord_global (a b : Vector) :
    ‖quaternion (expChart a)-quaternion (expChart b)‖≤‖a-b‖ := by
  let r:=‖a‖
  let s:=‖b‖
  let k:=Real.sinc r*Real.sinc s
  have hk : k≤1:=by
    have hh : |k|≤1:=by
      rw [show k=Real.sinc r*Real.sinc s from rfl,abs_mul]
      exact (mul_le_mul (Real.abs_sinc_le_one r) (Real.abs_sinc_le_one s) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    exact (le_abs_self _).trans hh
  have hi : inner ℝ a b≤r*s:=real_inner_le_norm a b
  have hprod:=mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hi)
  have hsin (x : ℝ) : Real.sinc x*x=Real.sin x:=by
    by_cases hx : x=0
    · simp [hx]
    · rw [Real.sinc_of_ne_zero hx,div_mul_cancel₀ _ hx]
  have hsinprod : k*r*s=Real.sin r*Real.sin s:=by
    dsimp only [k]
    calc
      _=(Real.sinc r*r)*(Real.sinc s*s):=by ring
      _=_:=by rw [hsin,hsin]
  have hcos : 2*(1-Real.cos (r-s))≤(r-s)^2:=by
    have hh:=Real.cos_two_mul ((r-s)/2)
    have he : 2*((r-s)/2)=r-s:=by ring
    rw [he] at hh
    nlinarith only [Real.sin_sq_le_sq (x:=(r-s)/2),Real.sin_sq_add_cos_sq ((r-s)/2),hh]
  rw [Real.cos_sub] at hcos
  have hq : ‖quaternion (expChart a)-quaternion (expChart b)‖^2=
      2-2*(Real.cos r*Real.cos s+k*inner ℝ a b):=by
    rw [norm_sub_sq_real,norm_quaternion,norm_quaternion,inner_quaternion_expChart]
    dsimp [r,s,k]
    ring
  have ha : ‖a-b‖^2=r^2-2*inner ℝ a b+s^2:=norm_sub_sq_real a b
  have hsquare : ‖quaternion (expChart a)-quaternion (expChart b)‖^2≤‖a-b‖^2:=by
    have he : ‖a-b‖^2-‖quaternion (expChart a)-quaternion (expChart b)‖^2=
        ((r-s)^2-2*(1-(Real.cos r*Real.cos s+Real.sin r*Real.sin s)))+
          2*((1-k)*(r*s-inner ℝ a b)):=by
      rw [hq,ha]
      linear_combination 2*hsinprod
    apply sub_nonneg.mp
    rw [he]
    exact add_nonneg (sub_nonneg.mpr hcos) (mul_nonneg (by norm_num) hprod)
  nlinarith only [hsquare,norm_nonneg (quaternion (expChart a)-quaternion (expChart b)),norm_nonneg (a-b)]

/-- The radius envelope follows from the stronger global chord contraction. -/
lemma expChart_chord_le {r : ℝ} {a b : Vector} (ha : ‖a‖≤r) (_hb : ‖b‖≤r) :
    ‖quaternion (expChart a)-quaternion (expChart b)‖≤Real.exp r*‖a-b‖ := by
  have hr : 0≤r:=(norm_nonneg a).trans ha
  exact (expChart_chord_global a b).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.one_le_exp hr) (norm_nonneg (a-b)))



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

local instance : Measure.IsMulRightInvariant su2Haar:=su2VolumeIsMulRightInvariant

def pathSupport (n : ℕ) (l : Link 4 n) : Finset (Link 4 (doubleIndex n)):=
  univ.filter (fun e=>∃b : SU2WilsonAveragedCurvature.PathIndex,
    SU2WilsonAveragedNormalizerHessian.pathBudget (Pi.single e 1) l b≠0)

lemma pathSupport_depends (n : ℕ) (l : Link 4 n) (U V : Field (doubleIndex n))
    (hUV : ∀e∈pathSupport n l,U e=V e) (b : SU2WilsonAveragedCurvature.PathIndex) :
    quaternion (path U l b)=quaternion (path V l b) := by
  let a : Link 4 (doubleIndex n)→ℝ:=fun e=>‖quaternion (U e)-quaternion (V e)‖
  have hz : SU2WilsonAveragedNormalizerHessian.pathBudget a l b=0:=by
    rw [pathBudget_basis]
    apply sum_eq_zero
    intro e _
    by_cases he : e∈pathSupport n l
    · simp [a,hUV e he]
    · have h0 : SU2WilsonAveragedNormalizerHessian.pathBudget (Pi.single e 1) l b=0:=by
        by_contra hn
        exact he (mem_filter.mpr ⟨mem_univ e,⟨b,hn⟩⟩)
      rw [h0,zero_mul]
  have hh:=path_chord_le U V a (fun _=>le_rfl) l b
  rw [hz] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))

def clipPath (K : ℝ) (g : (SU2WilsonAveragedCurvature.PathIndex→ℍ)→ℝ)
    (P : SU2WilsonAveragedCurvature.PathIndex→ℍ) : ℝ:=max (-K) (min K (g P))

lemma clipPath_bound {K : ℝ} (hK : 0≤K) (g : (SU2WilsonAveragedCurvature.PathIndex→ℍ)→ℝ)
    (P : SU2WilsonAveragedCurvature.PathIndex→ℍ) : |clipPath K g P|≤K := by
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

lemma clipPath_agrees {K : ℝ} (g : (SU2WilsonAveragedCurvature.PathIndex→ℍ)→ℝ)
    (P : SU2WilsonAveragedCurvature.PathIndex→ℍ) (hP : |g P|≤K) : clipPath K g P=g P := by
  have hh:=abs_le.mp hP
  dsimp [clipPath]
  rw [min_eq_right hh.2,max_eq_right hh.1]

lemma clipPath_difference (K : ℝ) (g : (SU2WilsonAveragedCurvature.PathIndex→ℍ)→ℝ)
    (P Q : SU2WilsonAveragedCurvature.PathIndex→ℍ) :
    |clipPath K g P-clipPath K g Q|≤|g P-g Q| := by
  have hh:=((LipschitzWith.id.const_min K).const_max (-K)).dist_le_mul (g P) (g Q)
  simpa only [clipPath,Real.dist_eq,NNReal.coe_one,one_mul,id_eq] using hh

@[fun_prop] lemma continuous_clipPath (K : ℝ) (g : (SU2WilsonAveragedCurvature.PathIndex→ℍ)→ℝ)
    (hg : Continuous g) : Continuous (clipPath K g) := by unfold clipPath;fun_prop

def pathFactor (K : ℝ) (g : (SU2WilsonAveragedCurvature.PathIndex→ℍ)→ℝ) (hg : Continuous g)
    (n : ℕ) (l : Link 4 n) : C(Field (doubleIndex n),ℝ):=
  ⟨fun U=>clipPath K g (fun b=>quaternion (path U l b)),(continuous_clipPath K g hg).comp (by fun_prop)⟩

lemma pathFactor_local (K : ℝ) (g : (SU2WilsonAveragedCurvature.PathIndex→ℍ)→ℝ) (hg : Continuous g)
    (n : ℕ) (l : Link 4 n) : WilsonLocalResponse.DependsOn (pathSupport n l) (pathFactor K g hg n l) := by
  intro U V hUV
  change clipPath K g (fun b=>quaternion (path U l b))=clipPath K g (fun b=>quaternion (path V l b))
  exact congrArg (clipPath K g) (funext (fun b=>pathSupport_depends n l U V hUV b))

lemma path_gauge_chord (n : ℕ) (l : Link 4 n) (b : SU2WilsonAveragedCurvature.PathIndex)
    (G : Site 4 (doubleIndex n)→SU2) (U V : Field (doubleIndex n)) :
    ‖quaternion (path (gaugeAct G U) l b)-quaternion (path (gaugeAct G V) l b)‖=
      ‖quaternion (path U l b)-quaternion (path V l b)‖ := by
  rw [path_gauge,path_gauge,mul_right_chord]
  rw [quaternion_mul,quaternion_mul,←mul_sub,norm_mul,norm_quaternion,one_mul]



lemma pathFactor_average_bound {K : ℝ} (hK : 0≤K)
    (g : (SU2WilsonAveragedCurvature.PathIndex→ℍ)→ℝ) (hg : Continuous g)
    (n : ℕ) (l : Link 4 n) (U : Field (doubleIndex n)) :
    |WilsonGaugeAverage.average su2Haar (pathFactor K g hg n l) U|≤K := by
  change |∫G : Site 4 (doubleIndex n)→SU2,(pathFactor K g hg n l) (gaugeAct G U) ∂Measure.pi (fun _=>su2Haar)|≤K
  have hh:=norm_integral_le_of_norm_le_const (μ:=Measure.pi (fun _ : Site 4 (doubleIndex n)=>su2Haar))
    (f:=fun G=>(pathFactor K g hg n l) (gaugeAct G U)) (C:=K)
    (ae_of_all _ (fun G=>by simpa only [Real.norm_eq_abs,pathFactor,ContinuousMap.coe_mk] using clipPath_bound hK g (fun b=>quaternion (path (gaugeAct G U) l b))))
  simpa using hh

lemma pathFactor_average_pairwise {K L : ℝ}
    (g : (SU2WilsonAveragedCurvature.PathIndex→ℍ)→ℝ) (hg : Continuous g)
    (hL : ∀P Q,|g P-g Q|≤L*(∑b,‖P b-Q b‖))
    (n : ℕ) (l : Link 4 n) (U V : Field (doubleIndex n)) :
    |WilsonGaugeAverage.average su2Haar (pathFactor K g hg n l) U-
      WilsonGaugeAverage.average su2Haar (pathFactor K g hg n l) V|≤
      L*(∑b,‖quaternion (path U l b)-quaternion (path V l b)‖) := by
  let F:=pathFactor K g hg n l
  have hiU:=WilsonGaugeAverage.integrable_action su2Haar F U
  have hiV:=WilsonGaugeAverage.integrable_action su2Haar F V
  have hb (G : Site 4 (doubleIndex n)→SU2) :
      |F (gaugeAct G U)-F (gaugeAct G V)|≤
        L*(∑b,‖quaternion (path U l b)-quaternion (path V l b)‖):=by
    have hh:=(clipPath_difference K g (fun b=>quaternion (path (gaugeAct G U) l b))
      (fun b=>quaternion (path (gaugeAct G V) l b))).trans (hL _ _)
    simp only [path_gauge_chord] at hh
    exact hh
  change |(∫G,F (gaugeAct G U) ∂Measure.pi (fun _=>su2Haar))-(∫G,F (gaugeAct G V) ∂Measure.pi (fun _=>su2Haar))|≤_
  rw [←integral_sub hiU hiV]
  have hh:=norm_integral_le_of_norm_le_const (μ:=Measure.pi (fun _ : Site 4 (doubleIndex n)=>su2Haar))
    (f:=fun G=>F (gaugeAct G U)-F (gaugeAct G V))
    (C:=L*(∑b,‖quaternion (path U l b)-quaternion (path V l b)‖))
    (ae_of_all _ (fun G=>by simpa only [Real.norm_eq_abs] using hb G))
  simpa using hh

lemma exists_local_kernel_factors {s ε : ℝ} (hs : 0≤s) (hε : 0≤ε) (hε1 : ε≤1/4096) :
    ∃F : ∀n : ℕ,Link 4 n→C(Field (doubleIndex n),ℝ),
      (∀n l (G : Site 4 (doubleIndex n)→SU2) U,F n l (gaugeAct G U)=F n l U) ∧
      (∀n l U,|F n l U|≤(s/2+424)*(2048*ε)^2) ∧
      (∀n (U : Field (doubleIndex n)),
        (∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i=>U (linkAt p i)))≤ε)→
        ∀l : Link 4 n,F n l U=remainder s (mean U l)) ∧
      (∀n l U V,|F n l U-F n l V|≤pathLipschitzBudget s ε*
        (∑b,‖quaternion (path U l b)-quaternion (path V l b)‖)) ∧
      ∀n l,WilsonLocalResponse.DependsOn (pathSupport n l) (F n l) := by
  obtain ⟨g,hg,he,hb,hl⟩:=exists_regular_kernel_completion hs hε hε1
  let K:=(s/2+424)*(2048*ε)^2
  have hK : 0≤K:=by dsimp [K];positivity
  let F : ∀n : ℕ,Link 4 n→C(Field (doubleIndex n),ℝ):=
    fun n l=>WilsonGaugeAverage.average su2Haar (pathFactor K g hg n l)
  refine ⟨F,?_,?_,?_,?_,?_⟩
  · exact fun n l G U=>WilsonGaugeAverage.average_invariant su2Haar _ G U
  · exact fun n l U=>pathFactor_average_bound hK g hg n l U
  · intro n U hU l
    have hG (G : Site 4 (doubleIndex n)→SU2) :
        ∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i=>gaugeAct G U (linkAt p i)))≤ε:=by
      intro p
      have hh:=SU2WilsonAssembly.ScaleTwo.plaquetteAction_gauge p G U
      simp only [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply] at hh
      rw [hh]
      exact hU p
    have heG (G : Site 4 (doubleIndex n)→SU2) :
        pathFactor K g hg n l (gaugeAct G U)=remainder s (mean U l):=by
      change clipPath K g (fun b=>quaternion (path (gaugeAct G U) l b))=_
      rw [clipPath_agrees g _ (by rw [he n _ (hG G) l];exact remainder_fine_regular hs hε hε1 _ (hG G) l),
        he n _ (hG G) l,remainder_gauge]
    change (∫G : Site 4 (doubleIndex n)→SU2,pathFactor K g hg n l (gaugeAct G U) ∂Measure.pi (fun _=>su2Haar))=_
    simp [heG]
  · exact fun n l U V=>pathFactor_average_pairwise g hg hl n l U V
  · exact fun n l=>WilsonGaugeAverage.average_local su2Haar _ _ (pathFactor_local K g hg n l)



def totalLocalCompletion (F : ∀n : ℕ,Link 4 n→C(Field (doubleIndex n),ℝ)) (n : ℕ)
    (U : Field (doubleIndex n)) : ℝ:=∑l : Link 4 n,F n l U

lemma totalLocalCompletion_pairwise {L : ℝ} (hL0 : 0≤L)
    (F : ∀n : ℕ,Link 4 n→C(Field (doubleIndex n),ℝ))
    (hF : ∀n l U V,|F n l U-F n l V|≤L*
      (∑b : SU2WilsonAveragedCurvature.PathIndex,‖quaternion (path U l b)-quaternion (path V l b)‖))
    (n : ℕ) (U V : Field (doubleIndex n)) :
    |totalLocalCompletion F n U-totalLocalCompletion F n V|≤
      (130*L)*(∑e : Link 4 (doubleIndex n),‖quaternion (U e)-quaternion (V e)‖) := by
  let a : Link 4 (doubleIndex n)→ℝ:=fun e=>‖quaternion (U e)-quaternion (V e)‖
  unfold totalLocalCompletion
  rw [←sum_sub_distrib]
  calc
    _≤∑l : Link 4 n,|F n l U-F n l V|:=abs_sum_le_sum_abs _ _
    _≤∑l : Link 4 n,L*(∑b : SU2WilsonAveragedCurvature.PathIndex,‖quaternion (path U l b)-quaternion (path V l b)‖):=sum_le_sum (fun l _=>hF n l U V)
    _=L*(∑l : Link 4 n,∑b : SU2WilsonAveragedCurvature.PathIndex,
      ‖quaternion (path U l b)-quaternion (path V l b)‖):=(mul_sum ..).symm
    _≤L*(∑l : Link 4 n,∑b : SU2WilsonAveragedCurvature.PathIndex,
      SU2WilsonAveragedNormalizerHessian.pathBudget a l b):=
        mul_le_mul_of_nonneg_left (sum_le_sum (fun l _=>sum_le_sum (fun b _=>
          path_chord_le U V a (fun _=>le_rfl) l b))) hL0
    _≤L*(130*∑e,a e):=mul_le_mul_of_nonneg_left
      (SU2WilsonAveragedFiniteEnergy.sum_pathBudget_le a (fun _=>norm_nonneg _)) hL0
    _= _ :=by ring

open SU2WilsonAveragedRooted (RootIndex RootConfig)
open WilsonReferenceSourceComparison (Noise)

@[fun_prop] lemma continuous_relativeRootedChart (n : ℕ) (V : Field n) (w : RootConfig n) :
    Continuous (relativeRootedChart n V w) := by
  unfold relativeRootedChart
  apply (SU2WilsonAveragedRooted.continuous_rootedSection n V).comp
  fun_prop

lemma totalLocalCompletion_rooted_pairwise {L : ℝ} (hL0 : 0≤L)
    (F : ∀n : ℕ,Link 4 n→C(Field (doubleIndex n),ℝ))
    (hF : ∀n l U V,|F n l U-F n l V|≤L*
      (∑b : SU2WilsonAveragedCurvature.PathIndex,‖quaternion (path U l b)-quaternion (path V l b)‖))
    (n : ℕ) (V : Field n) (w : RootConfig n) (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector)
    (x y : Noise n→ℝ) :
    |totalLocalCompletion F n (relativeRootedChart n V w (framedRealTangent n O x))-
      totalLocalCompletion F n (relativeRootedChart n V w (framedRealTangent n O y))|≤
      (130*L)*(∑i : Noise n,|x i-y i|) := by
  have hh:=totalLocalCompletion_pairwise hL0 F hF n
    (relativeRootedChart n V w (framedRealTangent n O x))
    (relativeRootedChart n V w (framedRealTangent n O y))
  change _≤(130*L)*(∑e : Link 4 (doubleIndex n),
    ‖quaternion (SU2WilsonAveragedRooted.rootedSection n V (fun i=>expChart (framedRealTangent n O x i)*w i) e)-
      quaternion (SU2WilsonAveragedRooted.rootedSection n V (fun i=>expChart (framedRealTangent n O y i)*w i) e)‖) at hh
  rw [rootedSection_chord_sum] at hh
  simp only [mul_right_chord] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (sum_le_sum (fun i _=>expChart_chord_global _ _)).trans (framedRealTangent_l1 n O x y)



def realLocalCompletion (F : ∀n : ℕ,Link 4 n→C(Field (doubleIndex n),ℝ))
    (n : ℕ) (V : Field n) (w : RootConfig n) (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector)
    (x : Noise n→ℝ) : ℝ:=totalLocalCompletion F n (relativeRootedChart n V w (framedRealTangent n O x))

@[fun_prop] lemma continuous_realLocalCompletion
    (F : ∀n : ℕ,Link 4 n→C(Field (doubleIndex n),ℝ))
    (n : ℕ) (V : Field n) (w : RootConfig n) (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector) :
    Continuous (realLocalCompletion F n V w O) := by
  unfold realLocalCompletion totalLocalCompletion
  apply continuous_finsetSum
  intro l _
  exact (F n l).continuous.comp ((continuous_relativeRootedChart n V w).comp (continuous_framedRealTangent n O))

lemma realLocalCompletion_bound {K : ℝ}
    (F : ∀n : ℕ,Link 4 n→C(Field (doubleIndex n),ℝ))
    (hF : ∀n l U,|F n l U|≤K) (n : ℕ) (V : Field n) (w : RootConfig n)
    (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector) (x : Noise n→ℝ) :
    |realLocalCompletion F n V w O x|≤(Fintype.card (Link 4 n):ℝ)*K := by
  unfold realLocalCompletion totalLocalCompletion
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun l _=>hF n l _)).trans
  simp only [sum_const,card_univ,nsmul_eq_mul]
  exact le_rfl

lemma realLocalCompletion_agrees {s ε : ℝ}
    (F : ∀n : ℕ,Link 4 n→C(Field (doubleIndex n),ℝ))
    (hF : ∀n (U : Field (doubleIndex n)),
      (∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i=>U (linkAt p i)))≤ε)→
      ∀l : Link 4 n,F n l U=remainder s (mean U l))
    (n : ℕ) (V : Field n) (w : RootConfig n) (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector)
    (x : Noise n→ℝ)
    (hx : ∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i=>
      relativeRootedChart n V w (framedRealTangent n O x) (linkAt p i)))≤ε) :
    realLocalCompletion F n V w O x=
      totalRemainder s n (relativeRootedChart n V w (framedRealTangent n O x)) := by
  unfold realLocalCompletion totalLocalCompletion totalRemainder
  exact sum_congr rfl (fun l _=>hF n _ hx l)

open Mettapedia.ProbabilityTheory.GaussianQuadraticMoments
open Mettapedia.ProbabilityTheory.GaussianQuadraticSources
open Mettapedia.ProbabilityTheory.GaussianNonlinearSources

def localEpsilon (s ε β : ℝ) : ℝ:=130*pathLipschitzBudget s ε/Real.sqrt β

lemma local_source_comparison {s ε β : ℝ} (hs : 0≤s) (hβ : 0<β)
    (F : ∀n : ℕ,Link 4 n→C(Field (doubleIndex n),ℝ))
    (hFb : ∀n l U,|F n l U|≤(s/2+424)*(2048*ε)^2)
    (hFl : ∀n l U V,|F n l U-F n l V|≤pathLipschitzBudget s ε*
      (∑b : SU2WilsonAveragedCurvature.PathIndex,‖quaternion (path U l b)-quaternion (path V l b)‖))
    (n j : ℕ) (V : Field n) (w : RootConfig n) (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (m : Noise n→ℝ) (ht : 0≤t) (ht1 : t<1) :
    |Real.log (∫z,Real.exp (t*β*WilsonReferenceSourceComparison.sourceEnergy3 n j T m z)
      ∂(realLaw (β • WilsonReferenceSourceComparison.precision n j)).tilted
        (fun z=>-realLocalCompletion F n V w O z))-
      β*WilsonReferenceSourceComparison.sourceMinimumShift n j T t m-
      Real.log (WilsonReferenceSourceComparison.entropyRatio n j T β t)|≤
      (130*pathLipschitzBudget s ε)*(∑i,|WilsonReferenceSourceComparison.sourceCenter n j T t m i|)+
      (9*(T.card:ℝ))*noisePrice (1-t)
        (Real.sqrt t*(localEpsilon s ε β*WilsonReferenceSourceComparison.responseBudget)) := by
  have hL : 0≤130*pathLipschitzBudget s ε:=mul_nonneg (by norm_num) (pathLipschitzBudget_nonneg hs ε)
  have hE : 0≤localEpsilon s ε β:=div_nonneg hL (Real.sqrt_nonneg _)
  have heq : localEpsilon s ε β*Real.sqrt β=130*pathLipschitzBudget s ε:=
    div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hβ))
  have hh:=WilsonReferenceSourceComparison.completion_source_comparison n j T hβ ht ht1 hE m
    (realLocalCompletion F n V w O) (continuous_realLocalCompletion F n V w O).measurable
    (realLocalCompletion_bound F hFb n V w O)
    (fun x y=>by rw [heq];exact totalLocalCompletion_rooted_pairwise (pathLipschitzBudget_nonneg hs ε) F hFl n V w O x y)
  simpa only [heq] using hh

lemma local_zero_source_le {s ε β : ℝ} (hs : 0≤s) (hβ : 0<β)
    (F : ∀n : ℕ,Link 4 n→C(Field (doubleIndex n),ℝ))
    (hFb : ∀n l U,|F n l U|≤(s/2+424)*(2048*ε)^2)
    (hFl : ∀n l U V,|F n l U-F n l V|≤pathLipschitzBudget s ε*
      (∑b : SU2WilsonAveragedCurvature.PathIndex,‖quaternion (path U l b)-quaternion (path V l b)‖))
    (n j : ℕ) (V : Field n) (w : RootConfig n) (O : RootIndex n→Vector ≃ₗᵢ[ℝ] Vector)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (ht : 0≤t) (ht1 : t<1) :
    Real.log (∫z,Real.exp (t*β*WilsonReferenceSourceComparison.sourceEnergy3 n j T 0 z)
      ∂(realLaw (β • WilsonReferenceSourceComparison.precision n j)).tilted
        (fun z=>-realLocalCompletion F n V w O z))≤
      (9*(T.card:ℝ))*(-Real.log (1-t)/2+
        noisePrice (1-t) (Real.sqrt t*(localEpsilon s ε β*WilsonReferenceSourceComparison.responseBudget))) := by
  have hL : 0≤130*pathLipschitzBudget s ε:=mul_nonneg (by norm_num) (pathLipschitzBudget_nonneg hs ε)
  have hE : 0≤localEpsilon s ε β:=div_nonneg hL (Real.sqrt_nonneg _)
  have heq : localEpsilon s ε β*Real.sqrt β=130*pathLipschitzBudget s ε:=
    div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hβ))
  apply WilsonReferenceSourceComparison.zero_mean_completion_source_le n j T hβ ht ht1 hE
    (realLocalCompletion F n V w O) (continuous_realLocalCompletion F n V w O).measurable
    (realLocalCompletion_bound F hFb n V w O)
  intro x y
  rw [heq]
  exact totalLocalCompletion_rooted_pairwise (pathLipschitzBudget_nonneg hs ε) F hFl n V w O x y

lemma localEpsilon_thermal {β₀ β p : ℝ} (_hβ₀ : 0≤β₀) (hβ : 1≤β) (hwindow : β₀≤2*β) :
    localEpsilon (4*β₀) (p^2/β) β≤(471104225280:ℝ)*|p|^3/β := by
  have hβpos : 0<β:=by linarith only [hβ]
  let u:=Real.sqrt β
  have hu : 0<u:=Real.sqrt_pos.mpr hβpos
  have hsq : u^2=β:=Real.sq_sqrt hβpos.le
  have hc : 4*β₀+424≤432*β:=by linarith only [hwindow,hβ]
  unfold localEpsilon pathLipschitzBudget
  rw [Real.sqrt_div (sq_nonneg p) β,Real.sqrt_sq_eq_abs]
  change 130*(4*(4*β₀+424)*(128*(|p|/u))^3)/u≤_
  calc
    _≤130*(4*(432*β)*(128*(|p|/u))^3)/u:=by gcongr
    _= _ :=by rw [←hsq];field_simp;ring

lemma localEpsilon_le_completion {s : ℝ} (hs : 0≤s) (ε β : ℝ) :
    localEpsilon s ε β≤completionEpsilon s ε 0 β := by
  unfold localEpsilon completionEpsilon linkLipschitzBudget
  rw [Real.exp_zero,mul_one]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right (by norm_num : (130:ℝ)≤2056) (pathLipschitzBudget_nonneg hs ε)

lemma exists_thermal_local_window {p₀ δ : ℝ} (hp₀ : 0≤p₀) (hδ : 0<δ) :
    ∃B : ℝ,2≤B ∧ ∀β₀, B≤β₀→∀β,β₀/2≤β→
      (p₀*(1+Real.log β₀)^2)^2/β≤1/4096 ∧
      localEpsilon (4*β₀) ((p₀*(1+Real.log β₀)^2)^2/β) β≤δ := by
  obtain ⟨B,hB,hwindow⟩:=exists_thermal_completion_window hp₀ hδ 0
  refine ⟨B,hB,?_⟩
  intro β₀ hβ₀ β hβ
  have hh:=hwindow β₀ hβ₀ β hβ
  refine ⟨hh.1,?_⟩
  have hb0 : 0≤4*β₀:=by have h2:=hB.trans hβ₀;linarith only [h2]
  exact (localEpsilon_le_completion hb0 _ _).trans hh.2



private lemma walkSum_nonneg {n : ℕ} (a : Link 4 n→ℝ) (ha : ∀e,0≤a e)
    (x : Site 4 n) (ds : List (Fin 4)) : 0≤walkSum a x ds := by
  induction ds generalizing x with
  | nil=>rfl
  | cons μ ds ih=>exact add_nonneg (ha _) (ih _)

private lemma pathBudget_nonneg {n : ℕ} (a : Link 4 (doubleIndex n)→ℝ) (ha : ∀e,0≤a e)
    (l : Link 4 n) (b : SU2WilsonAveragedCurvature.PathIndex) : 0≤pathBudget a l b := by
  unfold pathBudget
  exact add_nonneg (add_nonneg (add_nonneg (walkSum_nonneg a ha _ _) (ha _)) (ha _)) (walkSum_nonneg a ha _ _)

private lemma basis_nonneg {n : ℕ} (l : Link 4 n) (b : SU2WilsonAveragedCurvature.PathIndex)
    (e : Link 4 (doubleIndex n)) : 0≤pathBudget (Pi.single e (1:ℝ)) l b := by
  apply pathBudget_nonneg
  intro f
  simp only [Pi.single_apply]
  split_ifs <;> norm_num

private lemma basis_one_le {n : ℕ} (l : Link 4 n) (b : SU2WilsonAveragedCurvature.PathIndex)
    (e : Link 4 (doubleIndex n)) (hne : pathBudget (Pi.single e (1:ℝ)) l b≠0) :
    (1:ℝ)≤pathBudget (Pi.single e 1) l b := by
  obtain ⟨z,hz⟩:=pathBudget_basis_integer l b e
  have h0 : 0≤(z:ℝ):=by rw [←hz];exact basis_nonneg l b e
  have hn : (z:ℝ)≠0:=by rw [←hz];exact hne
  have h0Z : 0≤z:=by exact_mod_cast h0
  have hnZ : z≠0:=by exact_mod_cast hn
  rw [hz]
  exact_mod_cast (show 1≤z by omega)

private lemma walkSum_one {n : ℕ} (x : Site 4 n) (ds : List (Fin 4)) :
    walkSum (fun _ : Link 4 n=>(1:ℝ)) x ds=(ds.length:ℝ) := by
  induction ds generalizing x with
  | nil=>simp [walkSum]
  | cons μ ds ih=>simp only [walkSum,ih,List.length_cons,Nat.cast_add,Nat.cast_one];ring

private lemma pathBudget_one_le {n : ℕ} (l : Link 4 n) (b : SU2WilsonAveragedCurvature.PathIndex) :
    pathBudget (fun _ : Link 4 (doubleIndex n)=>(1:ℝ)) l b≤10 := by
  unfold pathBudget
  rw [walkSum_one,walkSum_one]
  have hh : ((directions b).length:ℝ)≤4:=by exact_mod_cast SU2WilsonAveragedStability.directions_length b
  linarith only [hh]

lemma pathSupport_card_le (n : ℕ) (l : Link 4 n) : (pathSupport n l).card≤160 := by
  have hnonneg (e : Link 4 (doubleIndex n)) :
      0≤∑b : SU2WilsonAveragedCurvature.PathIndex,pathBudget (Pi.single e (1:ℝ)) l b:=
    sum_nonneg (fun b _=>basis_nonneg l b e)
  have hb (b : SU2WilsonAveragedCurvature.PathIndex) :
      (∑e : Link 4 (doubleIndex n),pathBudget (Pi.single e (1:ℝ)) l b)=
        pathBudget (fun _ : Link 4 (doubleIndex n)=>(1:ℝ)) l b := by
    simpa only [mul_one] using (pathBudget_basis l b (fun _=>1)).symm
  have hcard : ((pathSupport n l).card:ℝ)≤160 := by
    calc
      _=∑_e∈pathSupport n l,(1:ℝ):=by simp
      _≤∑e∈pathSupport n l,∑b : SU2WilsonAveragedCurvature.PathIndex,pathBudget (Pi.single e (1:ℝ)) l b:=by
        apply sum_le_sum
        intro e he
        obtain ⟨b,hb⟩:=(mem_filter.mp he).2
        exact (basis_one_le l b e hb).trans (single_le_sum (fun b _=>basis_nonneg l b e) (mem_univ b))
      _≤∑e : Link 4 (doubleIndex n),∑b : SU2WilsonAveragedCurvature.PathIndex,pathBudget (Pi.single e (1:ℝ)) l b:=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e _ _=>hnonneg e)
      _=∑b : SU2WilsonAveragedCurvature.PathIndex,∑e : Link 4 (doubleIndex n),pathBudget (Pi.single e (1:ℝ)) l b:=sum_comm
      _=∑b : SU2WilsonAveragedCurvature.PathIndex,pathBudget (fun _ : Link 4 (doubleIndex n)=>(1:ℝ)) l b:=sum_congr rfl (fun b _=>hb b)
      _≤∑_b : SU2WilsonAveragedCurvature.PathIndex,(10:ℝ):=sum_le_sum (fun b _=>pathBudget_one_le l b)
      _=160:=by norm_num [SU2WilsonAveragedCurvature.PathIndex,MaxwellAveragedBlock.Cell]
  exact_mod_cast hcard

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonAveragedBlock SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedPaths WilsonFiniteKernelExtraction

lemma local_factors_nonzero {s ε : ℝ} (hs : 848<s) (hε : 0<ε) (hε1 : ε≤1/4096)
    (F : ∀n : ℕ,Link 4 n→C(Field (doubleIndex n),ℝ))
    (hF : ∀n (U : Field (doubleIndex n)),
      (∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i=>U (linkAt p i)))≤ε)→
      ∀l : Link 4 n,F n l U=remainder s (mean U l)) :
    ∃U : Field (doubleIndex 0),
      (∀p : Plaquette 4 (doubleIndex 0),potential (holonomy (fun i=>U (linkAt p i)))≤ε) ∧
      F 0 ((0:Site 4 0),(3:Fin 4)) U<0 := by
  obtain ⟨U,hU,_hmean,hneg⟩:=nonzero_regular_remainder hs hε hε1
  refine ⟨U,hU,?_⟩
  rw [hF 0 U hU]
  exact hneg

lemma local_factor_eventuallyEq {s ε : ℝ}
    (F : ∀n : ℕ,Link 4 n→C(Field (doubleIndex n),ℝ))
    (hF : ∀n (U : Field (doubleIndex n)),
      (∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i=>U (linkAt p i)))≤ε)→
      ∀l : Link 4 n,F n l U=remainder s (mean U l))
    (n : ℕ) (U : Field (doubleIndex n))
    (hU : ∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i=>U (linkAt p i)))<ε)
    (l : Link 4 n) : (F n l : Field (doubleIndex n)→ℝ)=ᶠ[𝓝 U]
      (fun V=>remainder s (mean V l)) := by
  have hp (p : Plaquette 4 (doubleIndex n)) : ∀ᶠV : Field (doubleIndex n) in 𝓝 U,
      potential (holonomy (fun i=>V (linkAt p i)))≤ε:=by
    have hh : ∀ᶠV : Field (doubleIndex n) in 𝓝 U,SU2WilsonAssembly.ScaleTwo.plaquetteAction p V<ε:=isOpen_lt (SU2WilsonAssembly.ScaleTwo.plaquetteAction p).continuous continuous_const |>.mem_nhds
      (show SU2WilsonAssembly.ScaleTwo.plaquetteAction p U<ε by simpa only [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply] using hU p)
    exact hh.mono (fun V hV=>by simpa only [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply] using hV.le)
  filter_upwards [eventually_all.2 hp] with V hV
  exact hF n V hV l


private lemma walkSum_basis_eq_zero_of_far {n : ℕ} (e : Link 4 n) (x : Site 4 n)
    (ds : List (Fin 4)) (hfar : (ds.length:ℝ)<dist e ((x,0):Link 4 n)) :
    walkSum (Pi.single e (1:ℝ)) x ds=0 := by
  induction ds generalizing x with
  | nil=>rfl
  | cons μ ds ih=>
    have he : (x,μ)≠e:=by
      intro hh
      have hz : dist e ((x,0):Link 4 n)=0:=by rw [←hh,dist_link_eq];exact dist_self _
      rw [hz] at hfar
      have hn : (0:ℝ)≤((μ::ds).length:ℝ):=Nat.cast_nonneg _
      linarith only [hn,hfar]
    have ht:=dist_triangle e ((x+step μ,0):Link 4 n) ((x,0):Link 4 n)
    have hs:=SU2WilsonAveragedStability.step_base_dist_le x μ 0 0
    have hf : (ds.length:ℝ)<dist e ((x+step μ,0):Link 4 n):=by
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hfar
      linarith only [hfar,ht,hs]
    simp only [walkSum,Pi.single_apply,he,ite_false,zero_add]
    exact ih _ hf

lemma pathSupport_anchor_dist_le (n : ℕ) (l : Link 4 n) (e : Link 4 (doubleIndex n))
    (he : e∈pathSupport n l) : dist e ((doubleSite l.1,0):Link 4 (doubleIndex n))≤6 := by
  obtain ⟨b,hb⟩:=(mem_filter.mp he).2
  by_contra hn
  have hfar : 6<dist e ((doubleSite l.1,0):Link 4 (doubleIndex n)):=lt_of_not_ge hn
  have hlen : ((directions b).length:ℝ)≤4:=by exact_mod_cast SU2WilsonAveragedStability.directions_length b
  have hfirst:=walkSum_basis_eq_zero_of_far e (doubleSite l.1) (directions b) (by linarith only [hlen,hfar])
  have hstep : dist ((doubleSite (l.1+step l.2),0):Link 4 (doubleIndex n)) (doubleSite l.1,0)≤2:=by
    have hh:=dist_blockEdge_zero (((l.1+step l.2),0):Link 4 n) ((l.1,0):Link 4 n)
    simp only [blockEdge_zero] at hh
    rw [hh]
    exact (mul_le_mul_of_nonneg_left (SU2WilsonAveragedStability.step_base_dist_le l.1 l.2 0 0) (by norm_num)).trans_eq (by ring)
  have ht:=dist_triangle e (((doubleSite (l.1+step l.2)),0):Link 4 (doubleIndex n)) ((doubleSite l.1,0):Link 4 (doubleIndex n))
  have hlast:=walkSum_basis_eq_zero_of_far e (doubleSite (l.1+step l.2)) (directions b) (by linarith only [hlen,hfar,hstep,ht])
  have hc:=SU2WilsonAveragedStability.cellPoint_base_dist_le l.1 b l.2 0
  have hc2:=SU2WilsonAveragedStability.step_base_dist_le (MaxwellAveragedBlock.cellPoint l.1 b) l.2 l.2 l.2
  have hc3:=dist_triangle ((MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2):Link 4 (doubleIndex n))
    (MaxwellAveragedBlock.cellPoint l.1 b,l.2) (doubleSite l.1,0)
  have he0 : (MaxwellAveragedBlock.cellPoint l.1 b,l.2)≠e:=by intro h;rw [h] at hc;linarith only [hc,hfar]
  have he1 : (MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2)≠e:=by intro h;rw [h] at hc3 hc2;linarith only [hc3,hc,hc2,hfar]
  apply hb
  simp only [pathBudget,hfirst,hlast,Pi.single_apply,he0,he1,ite_false,add_zero]

lemma pathSupport_treeLength_le (n : ℕ) (l : Link 4 n) :
    Mettapedia.Combinatorics.PolymerGas.treeLength (pathSupport n l)≤1920 := by
  have hd : Mettapedia.Combinatorics.PolymerGas.polymerDiam (pathSupport n l)≤12:=by
    apply Metric.diam_le_of_forall_dist_le (by norm_num : (0:ℝ)≤12)
    intro e he f hf
    have hh:=dist_triangle e ((doubleSite l.1,0):Link 4 (doubleIndex n)) f
    rw [dist_comm ((doubleSite l.1,0):Link 4 (doubleIndex n)) f] at hh
    linarith only [hh,pathSupport_anchor_dist_le n l e he,pathSupport_anchor_dist_le n l f hf]
  have hc : ((pathSupport n l).card:ℝ)≤160:=by exact_mod_cast pathSupport_card_le n l
  exact (Mettapedia.Combinatorics.PolymerGas.treeLength_le_card_mul_diam _).trans
    ((mul_le_mul hc hd (Mettapedia.Combinatorics.PolymerGas.polymerDiam_nonneg _) (by norm_num)).trans_eq (by norm_num))

lemma pathSupport_incidence_le (n : ℕ) (e : Link 4 (doubleIndex n)) :
    (univ.filter (fun l : Link 4 n=>e∈pathSupport n l)).card≤130 := by
  let P:=univ.filter (fun l : Link 4 n=>e∈pathSupport n l)
  have hb (l : Link 4 n) : 0≤∑b : PathIndex,pathBudget (Pi.single e (1:ℝ)) l b:=
    sum_nonneg (fun b _=>basis_nonneg l b e)
  have hh:=SU2WilsonAveragedFiniteEnergy.sum_pathBudget_le (Pi.single e (1:ℝ)) (by intro f;simp only [Pi.single_apply];split_ifs <;> norm_num)
  have hsingle : (∑f : Link 4 (doubleIndex n),Pi.single e (1:ℝ) f)=1:=by simp
  rw [hsingle,mul_one] at hh
  have hc : (P.card:ℝ)≤130:=by
    calc
      _=∑_l∈P,(1:ℝ):=by simp
      _≤∑l∈P,∑b : PathIndex,pathBudget (Pi.single e (1:ℝ)) l b:=by
        apply sum_le_sum
        intro l hl
        obtain ⟨b,hb'⟩:=(mem_filter.mp ((mem_filter.mp hl).2)).2
        exact (basis_one_le l b e hb').trans (single_le_sum (fun b _=>basis_nonneg l b e) (mem_univ b))
      _≤∑l : Link 4 n,∑b : PathIndex,pathBudget (Pi.single e (1:ℝ)) l b:=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun l _ _=>hb l)
      _≤130:=hh
  exact_mod_cast hc

lemma local_kernel_spatial_norm {s ε a η : ℝ} (hs : 0≤s) (ha : 0≤a) (hη : 0≤η)
    (F : ∀n : ℕ,Link 4 n→C(Field (doubleIndex n),ℝ))
    (hFb : ∀n l U,|F n l U|≤(s/2+424)*(2048*ε)^2) (n : ℕ) :
    WilsonConditionalProjection.PairedHaar.spatialInteractionNorm a η
      (WilsonConditionalProjection.PairedHaar.regroupInteraction (pathSupport n) (F n))≤
      130*((s/2+424)*(2048*ε)^2)*Real.exp (160*a+1920*η) := by
  apply (WilsonConditionalProjection.PairedHaar.spatialInteractionNorm_regroup_le (pathSupport n) (F n)
    ha hη (by positivity : 0≤(s/2+424)*(2048*ε)^2) (pathSupport_card_le n)
    (pathSupport_treeLength_le n) (pathSupport_incidence_le n) ?_).trans_eq
    (by congr 2; ring)
  intro l
  exact (ContinuousMap.norm_le (F n l) (by positivity)).mpr (fun U=>by simpa only [Real.norm_eq_abs] using hFb n l U)

lemma local_kernel_spatial_norm_thermal {β₀ β p a η : ℝ} (hβ₀ : 0≤β₀) (hβ : 1≤β)
    (hwindow : β₀≤2*β) (ha : 0≤a) (hη : 0≤η)
    (F : ∀n : ℕ,Link 4 n→C(Field (doubleIndex n),ℝ))
    (hFb : ∀n l U,|F n l U|≤((4*β₀)/2+424)*(2048*(p^2/β))^2) (n : ℕ) :
    WilsonConditionalProjection.PairedHaar.spatialInteractionNorm a η
      (WilsonConditionalProjection.PairedHaar.regroupInteraction (pathSupport n) (F n))≤
      ((233371074560:ℝ)*|p|^4/β)*Real.exp (160*a+1920*η) := by
  have hβpos : 0<β:=by linarith only [hβ]
  have hs : 0≤4*β₀:=by linarith only [hβ₀]
  apply (local_kernel_spatial_norm hs ha hη F hFb n).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hc : (4*β₀)/2+424≤428*β:=by linarith only [hwindow,hβ]
  calc
    _≤130*(428*β*(2048*(p^2/β))^2):=by gcongr
    _= _ :=by
      have hp : |p|^4=p^4:=by
        calc
          _=(|p|^2)^2:=by ring
          _=(p^2)^2:=by rw [sq_abs]
          _=p^4:=by ring
      rw [hp];field_simp;ring

lemma local_interaction_sum_agrees {s ε : ℝ}
    (F : ∀n : ℕ,Link 4 n→C(Field (doubleIndex n),ℝ))
    (hF : ∀n (U : Field (doubleIndex n)),
      (∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i=>U (linkAt p i)))≤ε)→
      ∀l : Link 4 n,F n l U=remainder s (mean U l))
    (n : ℕ) (U : Field (doubleIndex n))
    (hU : ∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i=>U (linkAt p i)))≤ε) :
    (∑S : Finset (Link 4 (doubleIndex n)),
      WilsonConditionalProjection.PairedHaar.regroupInteraction (pathSupport n) (F n) S U)=totalRemainder s n U := by
  have hh:=congrArg (fun f : C(Field (doubleIndex n),ℝ)=>f U)
    (WilsonConditionalProjection.PairedHaar.sum_regroupInteraction (pathSupport n) (F n))
  simp only [ContinuousMap.sum_apply] at hh
  rw [hh]
  exact sum_congr rfl (fun l _=>hF n U hU l)

lemma exists_local_kernel_spatial_interaction {s ε : ℝ} (hs : 0≤s) (hε : 0≤ε) (hε1 : ε≤1/4096) :
    ∃F : ∀n : ℕ,Link 4 n→C(Field (doubleIndex n),ℝ),
      (∀n l (G : Site 4 (doubleIndex n)→SU2) U,F n l (gaugeAct G U)=F n l U) ∧
      (∀n l,WilsonLocalResponse.DependsOn (pathSupport n l) (F n l)) ∧
      (∀n (U : Field (doubleIndex n)),
        (∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i=>U (linkAt p i)))≤ε)→
        (∑S : Finset (Link 4 (doubleIndex n)),
          WilsonConditionalProjection.PairedHaar.regroupInteraction (pathSupport n) (F n) S U)=totalRemainder s n U) ∧
      ∀n (a η : ℝ),0≤a→0≤η→
        WilsonConditionalProjection.PairedHaar.spatialInteractionNorm a η
          (WilsonConditionalProjection.PairedHaar.regroupInteraction (pathSupport n) (F n))≤
          130*((s/2+424)*(2048*ε)^2)*Real.exp (160*a+1920*η) := by
  obtain ⟨F,hgi,hb,he,_hl,hsp⟩:=exists_local_kernel_factors hs hε hε1
  refine ⟨F,hgi,hsp,?_,?_⟩
  · intro n U hU
    exact local_interaction_sum_agrees F he n U hU
  · intro n a η ha hη
    exact local_kernel_spatial_norm hs ha hη F hb n

lemma exists_thermal_spatial_window {p₀ a η δ : ℝ} (hp₀ : 0≤p₀) (hδ : 0<δ) :
    ∃B : ℝ,2≤B ∧ ∀β₀, B≤β₀→∀β,β₀/2≤β→
      (p₀*(1+Real.log β₀)^2)^2/β≤1/4096 ∧
      ((233371074560:ℝ)*|p₀*(1+Real.log β₀)^2|^4/β)*Real.exp (160*a+1920*η)≤δ := by
  obtain ⟨B₁,hB₁,heps⟩:=exists_thermal_local_window hp₀ hδ
  have ht : Tendsto (fun x : ℝ=>(2*233371074560*p₀^4*Real.exp (160*a+1920*η))*
      ((1+Real.log x)^8/x)) atTop (𝓝 0):=by
    simpa only [mul_zero] using tendsto_const_nhds.mul (one_add_log_pow_div_tendsto 8)
  obtain ⟨B₂,hB₂⟩:=eventually_atTop.1 ((tendsto_order.1 ht).2 _ hδ)
  refine ⟨max B₁ B₂,hB₁.trans (le_max_left _ _),?_⟩
  intro β₀ hβ₀ β hβ
  have hb₁ : B₁≤β₀:=(le_max_left _ _).trans hβ₀
  have hb₂ : B₂≤β₀:=(le_max_right _ _).trans hβ₀
  have hbpos : 0<β₀/2:=by have hh:=hB₁.trans hb₁;linarith only [hh]
  refine ⟨(heps β₀ hb₁ β hβ).1,?_⟩
  calc
    _≤((233371074560:ℝ)*|p₀*(1+Real.log β₀)^2|^4/(β₀/2))*Real.exp (160*a+1920*η):=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hbpos hβ) (Real.exp_pos _).le
    _=(2*233371074560*p₀^4*Real.exp (160*a+1920*η))*((1+Real.log β₀)^8/β₀):=by
      rw [abs_of_nonneg (mul_nonneg hp₀ (sq_nonneg _))];ring
    _≤δ:=(hB₂ β₀ hb₂).le

set_option maxRecDepth 2048 in
lemma local_total_negative {s ε : ℝ} (hs : 848<s) (hε : 0<ε) (hε1 : ε≤1/4096)
    (F : ∀n : ℕ,Link 4 n→C(Field (doubleIndex n),ℝ))
    (hF : ∀n (U : Field (doubleIndex n)),
      (∀p : Plaquette 4 (doubleIndex n),potential (holonomy (fun i=>U (linkAt p i)))≤ε)→
      ∀l : Link 4 n,F n l U=remainder s (mean U l)) :
    ∃U : Field (doubleIndex 0),
      (∀p : Plaquette 4 (doubleIndex 0),potential (holonomy (fun i=>U (linkAt p i)))≤ε) ∧
      totalLocalCompletion F 0 U<0 := by
  obtain ⟨U,hU,hneg⟩:=local_factors_nonzero hs hε hε1 F hF
  have hn (l : Link 4 0) : F 0 l U≤0:=by
    rw [hF 0 U hU l,remainder_eq]
    exact (radial_bounds (by linarith only [hs]) (norm_mean_ge_half U hε.le hε1 hU l)
      (norm_mean_le U l)).2.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hs]) (sq_nonneg _))
  refine ⟨U,hU,?_⟩
  let l₀ : Link 4 0:=((0:Site 4 0),(3:Fin 4))
  have hh : -F 0 l₀ U≤∑l : Link 4 0,-F 0 l U:=
    single_le_sum (fun l _=>neg_nonneg.mpr (hn l)) (mem_univ l₀)
  rw [sum_neg_distrib] at hh
  change F 0 l₀ U<0 at hneg
  change (∑l : Link 4 0,F 0 l U)<0
  linarith only [hh,hneg]

end Mettapedia.QuantumTheory.YangMills.WilsonKernelCompletion
