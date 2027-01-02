/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonHistoryNormalizerBudget
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalThird

/-!
# Spatial forcing and a bounded Haar correction for retained Wilson scores

The actual retained-boundary score with zero history shift depends only on
its adjacent rooted link mean. Older kernels and normalizers cancel from
this source difference, while remaining in the original normalized law.

Each mean uses at most 32 roots and each root enters at most two means.
For source frames bounded by `a`, the quadratic forcing has spatial row sum
`2304 * exp (4 * eta) * |alpha * beta| * a` for every nonnegative `eta`,
volume, finite depth and retained field. Coincident and nearby roots are
included. The derivative is evaluated at the origin of the fixed rooted
chart; this is not a full-law moment estimate.

The complete flat-history row form controls its coarsest roots with rate
`Gamma = 1 / (147474 * pi^2)`, independently of depth, for `alpha >= 4`.
At the identity retained field and `beta > 0`, the actual Haar normal-form
coefficients can therefore be chosen with per-colour kinetic energy at most
`(36 * alpha * a / Gamma)^2` times the input energy. These same coefficients
cancel the complete quadratic score jet and have zero correction value and
first jet. All normalized history kernels are retained. The auxiliary
`4/3` form belongs to the existing divergence equation, not to the action.

The source here has zero compensating history shift. Bounds for nonzero
history shifts, a spatial norm of the solved
correction, curved or winding-background correction forms, and the actual
integrated signed reserve remain separate obligations. No running-coupling
or repeated nonlinear integration theorem follows from this origin bound.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonBoundaryScoreForcing
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedBlock SU2WilsonAveragedLaplace SU2WilsonAveragedClassical SU2WilsonAveragedKernel
open SU2WilsonAveragedNormalizer SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedFixedRoot
open SU2WilsonAveragedHaarHistory SU2WilsonAveragedRootedHistory SU2WilsonAveragedRelativeEntropy
open SU2WilsonAveragedRooted SU2WilsonAveragedPaths SU2WilsonAveragedRegional
open WilsonFlatKineticElimination WilsonFlatKineticComparison WilsonHaarCompensation
open SU2WilsonAveragedSmallFieldHessian WilsonHistoryNormalizerBudget WilsonConditionalThird SU2WilsonAveragedResolvent SU2WilsonAveragedHaarQuadratic
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.LocalConvexity

open WilsonHaarSchurResponse (CoarseTangent)

/-- The retained source contribution of one actual adjacent path mean. -/
def linkScore (n : ℕ) (s : ℝ) (V : Field n) (A : CoarseTangent n) (l : Link 4 n) (B : Tangent n) : ℝ:=
  -s*⟪imaginary (A l)*quaternion (V l),mean (rootedChart n V B) l⟫_ℝ

def boundaryScore (n : ℕ) (s : ℝ) (V : Field n) (A : CoarseTangent n) (B : Tangent n) : ℝ:=
  ∑l,linkScore n s V A l B

lemma contDiff_linkScore (n : ℕ) (s : ℝ) (V : Field n) (A : CoarseTangent n) (l : Link 4 n) :
    ContDiff ℝ ω (linkScore n s V A l) :=by
  exact contDiff_const.mul (contDiff_const.inner ℝ (contDiff_mean_rootedChart n V l))

lemma contDiff_boundaryScore (n : ℕ) (s : ℝ) (V : Field n) (A : CoarseTangent n) :
    ContDiff ℝ ω (boundaryScore n s V A) :=
  ContDiff.sum (fun l _=>contDiff_linkScore n s V A l)

attribute [local irreducible] rootedChart mean in
lemma linkScore_second_norm (n : ℕ) (s : ℝ) (V : Field n) (A : CoarseTangent n) (l : Link 4 n) :
    ‖iteratedFDeriv ℝ 2 (linkScore n s V A l) 0‖≤36*|s| *‖A l‖ :=by
  let L : ℍ→L[ℝ] ℝ:=(-s) • innerSL ℝ (imaginary (A l)*quaternion (V l))
  have hL : ‖L‖=|s| *‖A l‖ :=by
    change ‖(-s) • (innerSL ℝ (imaginary (A l)*quaternion (V l)))‖ = _
    rw [norm_smul, innerSL_apply_norm, norm_mul, norm_imaginary, norm_quaternion]
    simp
  have hf:=contDiff_mean_rootedChart n V l
  have hh:=L.norm_iteratedFDeriv_comp_left (x:=(0:Tangent n)) hf.contDiffAt (by simp : (2:ℕ∞ω)≤ω)
  have hm:=rooted_mean_jet_bound n V (0:Tangent n) (fun _=>by simp) l 2
  norm_num only [pow_succ,pow_zero,mul_one] at hm
  change ‖iteratedFDeriv ℝ 2 (linkScore n s V A l) 0‖≤
    ‖L‖*‖iteratedFDeriv ℝ 2 (fun B=>mean (rootedChart n V B) l) 0‖ at hh
  calc
    _≤‖L‖*‖iteratedFDeriv ℝ 2 (fun B=>mean (rootedChart n V B) l) 0‖:=hh
    _≤‖L‖*36:=mul_le_mul_of_nonneg_left hm (norm_nonneg L)
    _=_ :=by rw [hL];ring

lemma linkScore_depends (n : ℕ) (s : ℝ) (V : Field n) (A : CoarseTangent n) (l : Link 4 n) :
    _root_.DependsOn (linkScore n s V A l) {i : RootIndex n | i∈meanSupport n l} :=by
  intro B C h
  unfold linkScore rootedChart
  rw [mean_rootedSection_depends n V l (fun i=>expChart (B i)) (fun i=>expChart (C i))
    (fun i hi=>congrArg expChart (h i hi))]

lemma linkScore_project (n : ℕ) (s : ℝ) (V : Field n) (A : CoarseTangent n) (l : Link 4 n) :
    linkScore n s V A l=(linkScore n s V A l)∘(projectSupport n (meanSupport n l)) :=by
  funext B
  apply linkScore_depends n s V A l
  intro i hi
  change B i=projectSupport n (meanSupport n l) B i
  simp only [projectSupport_apply,Set.mem_ofPred_eq] at hi ⊢
  rw [ite_eq_left (by exact hi)]

lemma linkScore_second_local (n : ℕ) (s : ℝ) (V : Field n) (A : CoarseTangent n)
    (l : Link 4 n) (B C : Tangent n) :
    |fderiv ℝ (fderiv ℝ (linkScore n s V A l)) 0 B C|≤
      (36*|s| *‖A l‖)*‖projectSupport n (meanSupport n l) B‖*‖projectSupport n (meanSupport n l) C‖ :=by
  let P:=projectSupport n (meanSupport n l)
  have he:=linkScore_project n s V A l
  have hd:=hessian_comp_linear_apply (linkScore n s V A l)
    ((contDiff_linkScore n s V A l).of_le (by simp)) P 0 B C
  change fderiv ℝ (fderiv ℝ ((linkScore n s V A l)∘P)) 0 B C=_ at hd
  rw [←he,map_zero] at hd
  rw [hd]
  have hh:=(iteratedFDeriv ℝ 2 (linkScore n s V A l) 0).le_opNorm ![P B,P C]
  simp only [iteratedFDeriv_two_apply,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Real.norm_eq_abs] at hh
  change |fderiv ℝ (fderiv ℝ (linkScore n s V A l)) 0 (P B) (P C)|≤
    ‖iteratedFDeriv ℝ 2 (linkScore n s V A l) 0‖*(‖P B‖*‖P C‖) at hh
  have hb := mul_le_mul_of_nonneg_right (linkScore_second_norm n s V A l)
    (mul_nonneg (norm_nonneg (P B)) (norm_nonneg (P C)))
  exact hh.trans (by dsimp [P] at hb; nlinarith only [hb])

lemma meanSupport_sum_le (n : ℕ) (a : RootIndex n→ℝ) (ha : ∀i,0≤a i) :
    (∑l : Link 4 n,∑i∈meanSupport n l,a i)≤2*∑i,a i :=by
  have he : (∑l : Link 4 n,∑i∈meanSupport n l,a i)=
      ∑i : RootIndex n,∑l∈(univ : Finset (Link 4 n)).filter (fun l=>i∈meanSupport n l),a i :=by
    simp only [sum_filter]
    calc
      _=∑l : Link 4 n,∑i : RootIndex n,if i∈meanSupport n l then a i else 0:=by simp
      _=_:=sum_comm
  rw [he,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (ha i)
  have hh := (Nat.cast_le (α:=ℝ)).mpr (mean_incidence_le n i)
  convert hh using 1 <;> norm_num
  congr 1
  ext l
  simp

lemma sum_projectSupport_square (n : ℕ) (B : Tangent n) :
    (∑l : Link 4 n,‖projectSupport n (meanSupport n l) B‖^2)≤2*mass B :=by
  calc
    _≤∑l : Link 4 n,∑i∈meanSupport n l,‖B i‖^2:=sum_le_sum (fun l _=>projectSupport_square n _ B)
    _≤_:=meanSupport_sum_le n _ (fun _=>sq_nonneg _)

lemma boundaryScore_second_mass_sq (n : ℕ) (s : ℝ) (V : Field n) (A : CoarseTangent n)
    {a : ℝ} (ha : 0≤a) (hA : ∀l,‖A l‖≤a) (B C : Tangent n) :
    (fderiv ℝ (fderiv ℝ (boundaryScore n s V A)) 0 B C)^2≤
      (72*|s| *a)^2*mass B*mass C :=by
  let x : Link 4 n→ℝ:=fun l=>‖projectSupport n (meanSupport n l) B‖
  let y : Link 4 n→ℝ:=fun l=>‖projectSupport n (meanSupport n l) C‖
  have he : fderiv ℝ (fderiv ℝ (boundaryScore n s V A)) 0 B C=
      ∑l,fderiv ℝ (fderiv ℝ (linkScore n s V A l)) 0 B C :=
    hessian_sum _ (fun l=>(contDiff_linkScore n s V A l).of_le (by simp)) 0 B C
  have hbd : |fderiv ℝ (fderiv ℝ (boundaryScore n s V A)) 0 B C|≤
      (36*|s| *a)*(∑l,x l*y l) :=by
    rw [he,Finset.mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro l _
    have hh:=linkScore_second_local n s V A l B C
    change _≤(36*|s| *a)*(x l*y l)
    have hb := mul_le_mul_of_nonneg_right (hA l)
      (mul_nonneg (by positivity : 0≤36*|s|) (mul_nonneg (norm_nonneg (projectSupport n (meanSupport n l) B))
        (norm_nonneg (projectSupport n (meanSupport n l) C))))
    exact hh.trans (by dsimp [x,y]; nlinarith only [hb])
  have hxy : (∑l,x l*y l)^2≤(∑l,(x l)^2)*(∑l,(y l)^2):=sum_mul_sq_le_sq_mul_sq _ _ _
  have hx:=sum_projectSupport_square n B
  have hy:=sum_projectSupport_square n C
  have hmB : 0≤mass B:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hmC : 0≤mass C:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hpay:=mul_le_mul hx hy (sum_nonneg (fun _ _=>sq_nonneg _)) (by positivity : 0≤2*mass B)
  have hprod : 0≤(∑l,x l*y l):=sum_nonneg (fun _ _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hs : (fderiv ℝ (fderiv ℝ (boundaryScore n s V A)) 0 B C)^2≤
      ((36*|s| *a)*(∑l,x l*y l))^2 :=by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤(36*|s| *a)*(∑l,x l*y l))).mpr hbd
  have hh:=mul_le_mul_of_nonneg_left (hxy.trans hpay) (sq_nonneg (36*|s| *a))
  dsimp [x,y] at hh
  nlinarith only [hs,hh]

/-- Embed a coarsest root in the exact finite history. -/
def coarsestIndex (n : ℕ) : (j : ℕ) → RootIndex n → NoiseIndex n j
  | 0,i=>i
  | j+1,i=>.inl (coarsestIndex n j i)

def coarsestL (n j : ℕ) : HistoryTangent n j→L[ℝ] Tangent n :=
  ContinuousLinearMap.pi (fun i=>ContinuousLinearMap.proj (coarsestIndex n j i))

lemma coarsestL_apply (n j : ℕ) (B : HistoryTangent n j) (i : RootIndex n) :
    coarsestL n j B i=B (coarsestIndex n j i) :=rfl

lemma coarsest_fixedChart (n : ℕ) : ∀j (V : Field n) (B : HistoryTangent n j),
    coarsestField n j (fixedChart n j V B)=rootedChart n V (coarsestL n j B) :=by
  intro j
  induction j with
  | zero=>intro V B;rfl
  | succ j ih=>intro V B;exact ih V (fun i=>B (.inl i))

lemma coarsest_rebaseJets (n : ℕ) : ∀j (A : CoarseTangent n) (B : HistoryTangent n j),
    jetCoarse (doubleIndex n) j (rebaseJets n j (historyJets n j (A,B)))=
      rootJet n (coarsestL n j B) :=by
  intro j
  induction j with
  | zero=>intro A B;rfl
  | succ j ih=>intro A B;exact ih A (fun i=>B (.inl i))

/-- The adjacent penalty and finer suffix control coarsest root mass. No forward counting gap is assumed. -/
lemma coarsest_kinetic_gap {α : ℝ} (hα : 4≤α) (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (B : HistoryTangent n j) :
    (4*SU2WilsonAveragedStiffness.uniformConditionalRate 4)*mass (coarsestL n j B)≤
      ‖noiseRows n j α V B‖^2 :=by
  let H:=historyJets n j ((0 : CoarseTangent n),B)
  let R:=rebaseJets n j H
  let D:=coarsestL n j B
  have hp:=rebaseJets_pure n j H (historyJets_pure n j (0,B))
  have hc:=uniform_covariant_history_coercivity (by linarith : 0<α) (doubleIndex n)
    (shiftFamily (referenceFamily n V)) (shiftFamily_flat _ (WilsonFlatKineticElimination.referenceFamily_flat n V hV))
    (shiftFamily_block _ (fun k=>WilsonBlockGauge.blockField_referenceLift _)) j R hp
  have he : 0≤fieldEnergy (referenceLift V) (rootJet n D):=fieldEnergy_nonneg _ _
  have hr:=mul_le_mul_of_nonneg_right (softRate_four_le hα) he
  have hq:=coarsest_rebaseJets n j (0 : CoarseTangent n) B
  change jetCoarse (doubleIndex n) j R=rootJet n D at hq
  change MaxwellAveragedSoft.softRate α*fieldEnergy (referenceLift V) (jetCoarse (doubleIndex n) j R)≤
    jetCost (shiftFamily (referenceFamily n V)) α j R at hc
  rw [hq] at hc
  have hk:=root_classical_gap n V hV D
  have hm : firstMismatch (referenceFamily n V) j H= -rootBlockL n V D :=by
    unfold firstMismatch
    rw [hq]
    have hh:=historyJets_coarse n j ((0 : CoarseTangent n),B)
    change jetCoarse n (j+1) H=0 at hh
    rw [hh,zero_sub]
    change -blockDerivative (referenceLift V) (rootJet n D) = _
    rw [blockDerivative_rootJet n V hV]
  have heq:=rebaseJets_cost (referenceFamily n V) α j H
  rw [hm] at heq
  have hrow:=rowL_norm_sq (by linarith : 0≤α) n j V hV ((0 : CoarseTangent n),B)
  change ‖rowL n j α V (0,B)‖^2=jetCost (referenceFamily n V) α (j+1) H at hrow
  have hs : rowL n j α V (0,B)=noiseRows n j α V B :=by
    rw [rowL_split,map_zero,add_zero]
  rw [hs,heq] at hrow
  have hn:=countingMass_nonneg (rootBlockL n V D)
  have hb:=mul_le_mul_of_nonneg_right hα hn
  rw [←kineticRate_four_eq]
  change WilsonConditionalKinetic.kineticRate 4/9*SU2HaarLaplace.coordinateMass D≤_
  have hz : countingMass (-rootBlockL n V D)=countingMass (rootBlockL n V D):=by
    simp only [countingMass,Pi.neg_apply,norm_neg]
  rw [hz] at hrow
  nlinarith only [hc,hr,hk,hrow,hb,hn]

/-- Exact Wilson-source identification for every retained background, with the history shift fixed to zero. -/
lemma actual_score_eq (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (B : HistoryTangent n j) :
    WilsonHaarSchurResponse.score n j β α V A 0 B=
      boundaryScore n (α*β) V A (coarsestL n j B) :=by
  let h:=fixedChart n j V B
  have he (t : ℝ) : WilsonHaarSchurResponse.cost n j β α V A 0 (t,B)=
      historyCost n j β α (V,h)-retainedSource n j β α (WilsonHaarSchurResponse.coarseRay n V A t) V h :=by
    have hh:=historyCost_difference n β α j (WilsonHaarSchurResponse.coarseRay n V A t) V h
    have hz : WilsonHaarSchurResponse.shift n j (0 : HistoryTangent n j) t=1 :=by
      funext i;simp [WilsonHaarSchurResponse.shift]
    change historyCost n j β α (WilsonHaarSchurResponse.coarseRay n V A t,
      fixedRootMap n j V (WilsonHaarSchurResponse.shift n j 0 t*(fun i=>expChart (B i))))=_
    rw [hz,one_mul]
    change historyCost n j β α (WilsonHaarSchurResponse.coarseRay n V A t,h)=_
    linarith only [hh]
  have hd (l : Link 4 n) : HasDerivAt (fun t=>
      pairing (WilsonHaarSchurResponse.coarseRay n V A t l) (mean (coarsestField n j h) l)-
        pairing (V l) (mean (coarsestField n j h) l))
      ⟪imaginary (A l)*quaternion (V l),mean (coarsestField n j h) l⟫_ℝ 0 :=by
    have hh:=(SU2WilsonAveragedHessian.hasDerivAt_expChart (A l)).mul_const (quaternion (V l))
    have hp:=(hh.inner ℝ (hasDerivAt_const 0 (mean (coarsestField n j h) l))).sub_const
      (pairing (V l) (mean (coarsestField n j h) l))
    simpa only [WilsonHaarSchurResponse.coarseRay,WilsonFlatKineticComparison.leftVariation,
      vectorL_imaginary,quaternion_mul,pairing,inner_zero_right,add_zero,zero_add] using hp
  have hs:=(HasDerivAt.sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>hd l)).const_mul (α*β)
  have hh:=(hasDerivAt_const 0 (historyCost n j β α (V,h))).sub hs
  simp only [Finset.sum_apply] at hh
  change HasDerivAt (fun t=>historyCost n j β α (V,h)-
      retainedSource n j β α (WilsonHaarSchurResponse.coarseRay n V A t) V h)
    (0-α*β*∑l,⟪imaginary (A l)*quaternion (V l),mean (coarsestField n j h) l⟫_ℝ) 0 at hh
  have hr:=deriv_ray ((WilsonHaarSchurResponse.contDiff_cost n j β α V A 0).differentiable (by norm_num))
    ((0 : ℝ),B) ((1 : ℝ),0) 0
  have hc : (fun t : ℝ=>WilsonHaarSchurResponse.cost n j β α V A 0 (((0 : ℝ),B)+t • ((1 : ℝ),0)))=
      fun t=>historyCost n j β α (V,h)-retainedSource n j β α (WilsonHaarSchurResponse.coarseRay n V A t) V h :=by
    funext t
    simpa only [Prod.smul_mk,smul_eq_mul,mul_one,smul_zero,Prod.mk_add_mk,zero_add,add_zero] using he t
  rw [hc,hh.deriv] at hr
  simp only [zero_smul,add_zero] at hr
  change _=WilsonHaarSchurResponse.score n j β α V A 0 B at hr
  rw [←hr]
  dsimp [boundaryScore,linkScore]
  rw [←Finset.mul_sum,←coarsest_fixedChart]
  dsimp only [h]
  ring

lemma projectSupport_single (n : ℕ) (S : Finset (RootIndex n)) (i : RootIndex n) (a : Vector) :
    projectSupport n S (Pi.single i a)=if i∈S then Pi.single i a else 0 :=by
  ext k
  by_cases hi : i∈S <;> by_cases hk : k=i
  all_goals simp only [projectSupport_apply,Pi.single_apply,hi,ite_true,ite_false,Pi.zero_apply]
  all_goals split_ifs <;> simp_all

lemma meanSupport_distance (n : ℕ) (l : Link 4 n) (i k : RootIndex n)
    (hi : i∈meanSupport n l) (hk : k∈meanSupport n l) :
    dist (origin n 0 i) (origin n 0 k)≤4 :=by
  have hi':=WilsonConditionalCenter.root_factor_distance n (.inr l) i hi
  have hk':=WilsonConditionalCenter.root_factor_distance n (.inr l) k hk
  change dist (origin n 0 i) l≤2 at hi'
  change dist (origin n 0 k) l≤2 at hk'
  have ht:=dist_triangle (origin n 0 i) l (origin n 0 k)
  rw [dist_comm l] at ht
  linarith only [hi',hk',ht]

lemma linkScore_second_single (n : ℕ) (s : ℝ) (V : Field n) (A : CoarseTangent n)
    (l : Link 4 n) (i k : RootIndex n) (u v : Vector) (hu : ‖u‖≤1) (hv : ‖v‖≤1) :
    |fderiv ℝ (fderiv ℝ (linkScore n s V A l)) 0 (Pi.single i u) (Pi.single k v)|≤
      if i∈meanSupport n l ∧ k∈meanSupport n l then 36*|s| *‖A l‖ else 0 :=by
  have hh:=linkScore_second_local n s V A l (Pi.single i u) (Pi.single k v)
  rw [projectSupport_single,projectSupport_single] at hh
  by_cases hi : i∈meanSupport n l <;> by_cases hk : k∈meanSupport n l
  all_goals simp only [hi,hk,and_self,ite_true,ite_false,Pi.norm_single,norm_zero,mul_zero] at hh ⊢
  · apply hh.trans
    have h1:=mul_le_mul_of_nonneg_left hu (by positivity : 0≤36*|s| *‖A l‖)
    have h2:=mul_le_mul_of_nonneg_right hv (by positivity : 0≤36*|s| *‖A l‖)
    have h3:=mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
    nlinarith only [h2,h3]
  all_goals simpa using hh

/-- The actual adjacent source has finite-range quadratic forcing, including diagonal contacts. -/
lemma boundaryScore_second_weighted (n : ℕ) (s : ℝ) (V : Field n) (A : CoarseTangent n)
    {a η : ℝ} (ha : 0≤a) (hη : 0≤η) (hA : ∀l,‖A l‖≤a)
    (i : RootIndex n) (u v : RootIndex n→Vector) (hu : ∀k,‖u k‖≤1) (hv : ∀k,‖v k‖≤1) :
    (∑k : RootIndex n,Real.exp (η*dist (origin n 0 i) (origin n 0 k))*
      |fderiv ℝ (fderiv ℝ (boundaryScore n s V A)) 0 (Pi.single i (u k)) (Pi.single k (v k))|)≤
      2304*Real.exp (4*η)*|s| *a :=by
  let C:=36*|s| *a
  let W:=Real.exp (4*η)*C
  have hW : 0≤W:=by dsimp [W,C];positivity
  have hterm (k : RootIndex n) (l : Link 4 n) :
      Real.exp (η*dist (origin n 0 i) (origin n 0 k))*
        |fderiv ℝ (fderiv ℝ (linkScore n s V A l)) 0 (Pi.single i (u k)) (Pi.single k (v k))|≤
      if i∈meanSupport n l then if k∈meanSupport n l then W else 0 else 0 :=by
    have hh:=linkScore_second_single n s V A l i k (u k) (v k) (hu k) (hv k)
    by_cases hi : i∈meanSupport n l <;> by_cases hk : k∈meanSupport n l
    all_goals simp only [hi,hk,and_self,ite_true,ite_false] at hh ⊢
    · have he:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (meanSupport_distance n l i k hi hk) hη)
      have hc:=mul_le_mul_of_nonneg_left (hA l) (by positivity : 0≤36*|s|)
      rw [mul_comm η 4] at he
      exact mul_le_mul he (hh.trans hc) (abs_nonneg _) (Real.exp_pos _).le
    all_goals exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hh).trans le_rfl
  calc
    _≤∑k : RootIndex n,∑l : Link 4 n,if i∈meanSupport n l then if k∈meanSupport n l then W else 0 else 0:=by
      apply sum_le_sum
      intro k _
      have he:=hessian_sum (linkScore n s V A)
        (fun l=>(contDiff_linkScore n s V A l).of_le (by simp))
        0 (Pi.single i (u k)) (Pi.single k (v k))
      change fderiv ℝ (fderiv ℝ (boundaryScore n s V A)) 0 (Pi.single i (u k)) (Pi.single k (v k))=_ at he
      rw [he]
      apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Real.exp_pos _).le).trans
      rw [Finset.mul_sum]
      exact sum_le_sum (fun l _=>hterm k l)
    _=∑l : Link 4 n,if i∈meanSupport n l then (meanSupport n l).card*W else 0:=by
      rw [sum_comm]
      apply sum_congr rfl
      intro l _
      by_cases hi : i∈meanSupport n l
      · simp only [hi,ite_true]
        rw [←sum_filter]
        simp
      · simp [hi]
    _≤∑l : Link 4 n,if i∈meanSupport n l then 32*W else 0:=by
      apply sum_le_sum
      intro l _
      by_cases hi : i∈meanSupport n l
      · simp only [hi,ite_true]
        apply mul_le_mul_of_nonneg_right _ hW
        exact_mod_cast card_meanSupport_le n l
      · simp [hi]
    _≤2*(32*W):=by
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity : 0≤32*W)
      have hh := (Nat.cast_le (α:=ℝ)).mpr (mean_incidence_le n i)
      convert hh using 1 <;> norm_num
      congr 1
      ext l
      simp
    _=_:=by dsimp [W,C];ring

def currentRate : ℝ:=4*SU2WilsonAveragedStiffness.uniformConditionalRate 4

lemma currentRate_pos : 0<currentRate:=
  mul_pos (by norm_num) (SU2WilsonAveragedStiffness.uniformConditionalRate_pos (by norm_num))

/-- At every flat retained field the forcing is bounded relative to the complete history energy. -/
lemma actual_score_second_kinetic_sq {α : ℝ} (hα : 4≤α) (n j : ℕ) (β : ℝ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : CoarseTangent n)
    {a : ℝ} (ha : 0≤a) (hA : ∀l,‖A l‖≤a) (B C : HistoryTangent n j) :
    (fderiv ℝ (fderiv ℝ (WilsonHaarSchurResponse.score n j β α V A 0)) 0 B C)^2≤
      (72*|α*β| *a/currentRate)^2*‖noiseRows n j α V B‖^2*‖noiseRows n j α V C‖^2 :=by
  have he : WilsonHaarSchurResponse.score n j β α V A 0=
      (boundaryScore n (α*β) V A)∘(coarsestL n j):=funext (actual_score_eq n j β α V A)
  rw [he]
  have hd:=hessian_comp_linear_apply (boundaryScore n (α*β) V A)
    ((contDiff_boundaryScore n (α*β) V A).of_le (by simp)) (coarsestL n j) 0 B C
  change fderiv ℝ (fderiv ℝ ((boundaryScore n (α*β) V A)∘(coarsestL n j))) 0 B C=_ at hd
  rw [hd,map_zero]
  have hh:=boundaryScore_second_mass_sq n (α*β) V A ha hA (coarsestL n j B) (coarsestL n j C)
  have hB:=coarsest_kinetic_gap hα n j V hV B
  have hC:=coarsest_kinetic_gap hα n j V hV C
  change currentRate*mass (coarsestL n j B)≤_ at hB
  change currentRate*mass (coarsestL n j C)≤_ at hC
  have hmB : 0≤mass (coarsestL n j B):=sum_nonneg (fun _ _=>sq_nonneg _)
  have hmC : 0≤mass (coarsestL n j C):=sum_nonneg (fun _ _=>sq_nonneg _)
  have hpay:=mul_le_mul hB hC (mul_nonneg currentRate_pos.le hmC) (sq_nonneg _)
  have h1:=mul_le_mul_of_nonneg_left hh (sq_nonneg currentRate)
  have h2:=mul_le_mul_of_nonneg_left hpay (sq_nonneg (72*|α*β| *a))
  have ht : currentRate^2*(fderiv ℝ (fderiv ℝ (boundaryScore n (α*β) V A)) 0
      (coarsestL n j B) (coarsestL n j C))^2≤
        (72*|α*β| *a)^2*‖noiseRows n j α V B‖^2*‖noiseRows n j α V C‖^2:=by
    nlinarith only [h1,h2]
  have heq : (72*|α*β| *a/currentRate)^2*‖noiseRows n j α V B‖^2*‖noiseRows n j α V C‖^2=
      ((72*|α*β| *a)^2*‖noiseRows n j α V B‖^2*‖noiseRows n j α V C‖^2)/currentRate^2:=by
    ring
  rw [heq]
  exact (le_div_iff₀ (sq_pos_of_pos currentRate_pos)).mpr (by nlinarith only [ht])


def olderL (n j : ℕ) : HistoryTangent n (j+1)→L[ℝ] HistoryTangent n j:=
  ContinuousLinearMap.pi (fun i=>ContinuousLinearMap.proj (.inl i))

lemma olderL_single_inl (n j : ℕ) (i : NoiseIndex n j) (u : Vector) :
    olderL n j (Pi.single (.inl i) u)=Pi.single i u :=by
  funext k
  by_cases hk : k=i
  · subst k;simp [olderL]
  · have hh : (Sum.inl k : NoiseIndex n j ⊕ RootIndex (scaleIndex n (j+1)))≠Sum.inl i:=by
      intro h;exact hk (Sum.inl.inj h)
    simp [olderL,hk,hh]

lemma olderL_single_inr (n j : ℕ) (i : RootIndex (scaleIndex n (j+1))) (u : Vector) :
    olderL n j (Pi.single (.inr i) u)=0 :=by
  ext k
  simp [olderL]

lemma actual_score_succ (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n) :
    WilsonHaarSchurResponse.score n (j+1) β α V A 0=
      (WilsonHaarSchurResponse.score n j β α V A 0)∘(olderL n j) :=by
  funext B
  rw [actual_score_eq]
  change boundaryScore n (α*β) V A (coarsestL n j (olderL n j B))=_
  exact (actual_score_eq n j β α V A (olderL n j B)).symm

lemma actual_score_second_succ (n j : ℕ) (β α : ℝ) (V : Field n) (A : CoarseTangent n)
    (B C : HistoryTangent n (j+1)) :
    fderiv ℝ (fderiv ℝ (WilsonHaarSchurResponse.score n (j+1) β α V A 0)) 0 B C=
      fderiv ℝ (fderiv ℝ (WilsonHaarSchurResponse.score n j β α V A 0)) 0 (olderL n j B) (olderL n j C) :=by
  have hd:=hessian_comp_linear_apply (WilsonHaarSchurResponse.score n j β α V A 0)
    ((contDiff_score_all n j β α V A 0).of_le (by simp)) (olderL n j) 0 B C
  change fderiv ℝ (fderiv ℝ ((WilsonHaarSchurResponse.score n j β α V A 0)∘(olderL n j))) 0 B C=_ at hd
  rw [←actual_score_succ,map_zero] at hd
  exact hd

/-- The same spatial row bound holds over all history roots, with constants independent of finite depth. -/
theorem actual_score_second_weighted {a η : ℝ} (ha : 0≤a) (hη : 0≤η)
    (β α : ℝ) (n : ℕ) (V : Field n) (A : CoarseTangent n) (hA : ∀l,‖A l‖≤a) :
    ∀j (i : NoiseIndex n j) (u v : NoiseIndex n j→Vector),
    (∀k,‖u k‖≤1)→(∀k,‖v k‖≤1)→
    (∑k : NoiseIndex n j,Real.exp (η*dist (origin n j i) (origin n j k))*
      |fderiv ℝ (fderiv ℝ (WilsonHaarSchurResponse.score n j β α V A 0)) 0
        (Pi.single i (u k)) (Pi.single k (v k))|)≤2304*Real.exp (4*η)*|α*β| *a :=by
  intro j
  induction j with
  | zero=>
    intro i u v hu hv
    have he : WilsonHaarSchurResponse.score n 0 β α V A 0=boundaryScore n (α*β) V A:=
      funext (actual_score_eq n 0 β α V A)
    rw [he]
    convert boundaryScore_second_weighted n (α*β) V A ha hη hA i u v hu hv using 1
    congr 1
    funext k
    congr 3
    · apply congrArg (fderiv ℝ (fderiv ℝ (boundaryScore n (α*β) V A)) 0)
      funext x
      by_cases hx : x=i <;> simp [hx]
    · funext x
      by_cases hx : x=k <;> simp [hx]
  | succ j ih=>
    intro i u v hu hv
    cases i with
    | inl i=>
      have hh:=ih i (fun k=>u (.inl k)) (fun k=>v (.inl k))
        (fun k=>hu (.inl k)) (fun k=>hv (.inl k))
      change (∑k : NoiseIndex n j ⊕ RootIndex (scaleIndex n (j+1)),
        Real.exp (η*dist (origin n (j+1) (.inl i)) (origin n (j+1) k))*
          |fderiv ℝ (fderiv ℝ (WilsonHaarSchurResponse.score n (j+1) β α V A 0)) 0
            (Pi.single (.inl i) (u k)) (Pi.single k (v k))|)≤_
      rw [Fintype.sum_sum_type]
      simp_rw [actual_score_second_succ,olderL_single_inl,olderL_single_inr]
      simpa only [map_zero,abs_zero,mul_zero,Finset.sum_const_zero,add_zero,origin] using hh
    | inr i=>
      have hz (k : NoiseIndex n (j+1)) :
          fderiv ℝ (fderiv ℝ (WilsonHaarSchurResponse.score n (j+1) β α V A 0)) 0
            (Pi.single (.inr i) (u k)) (Pi.single k (v k))=0:=by
        rw [actual_score_second_succ,olderL_single_inr,map_zero]
        rfl
      simp_rw [hz,abs_zero,mul_zero,Finset.sum_const_zero]
      positivity

/-- A colour force balance gives the energy bound for the same chosen coefficients. -/
lemma force_energy_bound {β p r k f D : ℝ} (hβ : 0<β) (hp : 0≤p) (hr : 0≤r)
    (hk : β*r≤k) (hf : k= -(1/2:ℝ)*f) (hb : f^2≤4*β^2*D^2*p*r) :
    r≤D^2*p :=by
  have hk0:=mul_nonneg hβ.le hr
  have hs: (β*r)^2≤k^2:=(sq_le_sq₀ hk0 (hk0.trans hk)).mpr hk
  rw [hf] at hs
  have hsqr : β^2*(r*r)≤β^2*((D^2*p)*r):=by nlinarith only [hs,hb]
  have hcut: r*r≤(D^2*p)*r:=le_of_mul_le_mul_left hsqr (sq_pos_of_pos hβ)
  by_cases hz : r=0
  · rw [hz];exact mul_nonneg (sq_nonneg _) hp
  · exact le_of_mul_le_mul_right hcut (lt_of_le_of_ne hr (Ne.symm hz))

/-- Solve the actual identity-background divergence equation with a depth-uniform kinetic coefficient bound. -/
lemma exists_bounded_colour_correction {α β : ℝ} (hα : 4≤α) (hβ : 0<β)
    (n j : ℕ) (A : CoarseTangent n) {a : ℝ} (ha : 0≤a) (hA : ∀l,‖A l‖≤a) :
    ∃C : Fin 3→HistoryTangent n j→L[ℝ] (NoiseIndex n j→ℝ),
      (∀k b,C k (axisField k b)=0) ∧
      (∀k B c,regularizedForm (fixedChartCost n j β α 1)
        (axisField k (C k B)) (axisField k c)=
          -(1/2:ℝ)*fderiv ℝ (fderiv ℝ (WilsonHaarSchurResponse.score n j β α 1 A 0))
            0 B (axisField k c)) ∧
      (∀k B,‖noiseRows n j α 1 (axisField k (C k B))‖^2≤
        (36*α*a/currentRate)^2*‖noiseRows n j α 1 B‖^2) :=by
  let H:=fixedChartCost n j β α 1
  let Q:=fderiv ℝ (fderiv ℝ (WilsonHaarSchurResponse.score n j β α 1 A 0)) 0
  let K:=regularizedForm H
  have hflat : SU2WilsonAssembly.ScaleTwo.totalAction n (1 : Field n)=0 :=by
    simp [SU2WilsonAssembly.ScaleTwo.totalAction_apply,holonomy,
      SU2WilsonAssembly.Periodic.potential_one]
  have hα0 : 0≤α:=by linarith
  have hPSD (B : HistoryTangent n j) : 0≤fderiv ℝ (fderiv ℝ H) 0 B B :=
    (mul_nonneg hβ.le (sq_nonneg _)).trans (fixedChartCost_hessian_lower hα0 hβ.le n j 1 hflat B)
  have hpos:=regularizedForm_pos H hPSD
  have hQ : ∀k (b c : NoiseIndex n j→ℝ),Q (axisField k b) (axisField k c)=0:=
    score_sameColour_hessian_zero n j β α A 0
  choose C hC hzero using fun k=>exists_colour_correction K Q hpos hQ k
  refine ⟨C,hzero,hC,?_⟩
  intro k B
  let U:=axisField k (C k B)
  have hk : β*‖noiseRows n j α 1 U‖^2≤K U U:=by
    have hh:=fixedChartCost_hessian_lower hα0 hβ.le n j 1 hflat U
    have hm : 0≤mass U:=sum_nonneg (fun _ _=>sq_nonneg _)
    change _≤fderiv ℝ (fderiv ℝ H) 0 U U+(4/3:ℝ)*massPairL U U
    rw [massPairL_self]
    linarith only [hh,hm]
  have hf:=hC k B (C k B)
  change K U U= -(1/2:ℝ)*Q B U at hf
  have hb:=actual_score_second_kinetic_sq hα n j β 1 hflat A ha hA B U
  change (Q B U)^2≤_ at hb
  have heq : (72*|α*β| *a/currentRate)^2=
      4*β^2*(36*α*a/currentRate)^2:=by
    rw [abs_of_nonneg (mul_nonneg hα0 hβ.le)]
    ring
  rw [heq] at hb
  exact force_energy_bound hβ (sq_nonneg _) (sq_nonneg _) hk hf hb

lemma currentRate_eq : currentRate=1/(147474*Real.pi^2):=by
  unfold currentRate
  rw [SU2WilsonAveragedStiffness.uniformConditionalRate_eq (by norm_num : (0:ℝ)<4)]
  norm_num
  ring

/-- One set of quantitatively bounded coefficients cancels the complete quadratic retained-score jet. -/
theorem actual_bounded_score_normalForm {α β a : ℝ} (hα : 4≤α) (hβ : 0<β)
    (ha : 0≤a) (n j : ℕ) (A : CoarseTangent n) (hA : ∀l,‖A l‖≤a) :
    ∃C : Fin 3→HistoryTangent n j→L[ℝ] (NoiseIndex n j→ℝ),
      (∀k b,C k (axisField k b)=0) ∧
      (∀k B,‖noiseRows n j α 1 (axisField k (C k B))‖^2≤
        (36*α*a/currentRate)^2*‖noiseRows n j α 1 B‖^2) ∧
      quadraticCorrection (fixedChartCost n j β α 1) C 0=0 ∧
      fderiv ℝ (quadraticCorrection (fixedChartCost n j β α 1) C) 0=0 ∧
      fderiv ℝ (fderiv ℝ (WilsonHaarSchurResponse.score n j β α 1 A 0+
        quadraticCorrection (fixedChartCost n j β α 1) C)) 0=0 :=by
  obtain ⟨C,hzero,hC,hbound⟩:=exists_bounded_colour_correction hα hβ n j A ha hA
  let H:=fixedChartCost n j β α 1
  let f:=WilsonHaarSchurResponse.score n j β α 1 A 0
  have hH:=contDiff_fixedChartCost n j β α 1
  have hf:=contDiff_score_all n j β α 1 A 0
  have h2 : ContDiff ℝ 2 H:=hH.of_le (by simp)
  have hflat : SU2WilsonAssembly.ScaleTwo.totalAction n (1 : Field n)=0 :=by
    simp [SU2WilsonAssembly.ScaleTwo.totalAction_apply,holonomy,
      SU2WilsonAssembly.Periodic.potential_one]
  have hj (B : HistoryTangent n j):=quadraticCorrection_jets H hH
    (fixedChartCost_first_zero (by linarith : 0≤α) hβ.le n j 1 hflat) C hzero B
  refine ⟨C,hzero,hbound,(hj 0).1,(hj 0).2.1,?_⟩
  apply hessian_zero_of_diagonal _ ((hf.add (contDiff_quadraticCorrection H hH C)).of_le (by simp))
  intro B
  have he:=quadratic_correction_balance (regularizedForm H) (fderiv ℝ (fderiv ℝ f) 0)
    (regularizedForm_symm H h2) (regularizedForm_orthogonal_axes H h2 (fixedChartCost_halfTurn n j β α)) C hC B
  change fderiv ℝ (fderiv ℝ (fun x=>f x+quadraticCorrection H C x)) 0 B B=0
  rw [hessian_add _ _ (hf.of_le (by simp)) ((contDiff_quadraticCorrection H hH C).of_le (by simp)),(hj B).2.2]
  change fderiv ℝ (fderiv ℝ f) 0 B B+2*(∑k,regularizedForm H B (axisField k (C k B)))=0
  rw [he]
  ring

end Mettapedia.QuantumTheory.YangMills.WilsonBoundaryScoreForcing
