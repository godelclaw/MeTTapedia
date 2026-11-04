import Mettapedia.QuantumTheory.YangMills.WilsonCurvedHistoryHessian
import Mettapedia.QuantumTheory.YangMills.WilsonPhysicalConvexity

/-!
# Coherent reference histories and their signed curvature

The canonical lift is an integration reference; it need not be a conditional minimizer.
For a coherent history lifted from W, with the external retained field V fixed,
the exact Haar-relative cost is beta times 4^(j+1) S(W), plus a single
retained mismatch. Every radial kernel normalizer cancels because each path
mean has norm one. This is an identity for the actual normalized kernels.

If the entire coarsest eliminated field is fixed at its canonical lift,
coherently changing only finer fields costs a single interface mismatch
with factor 8. On the explicit constant two-colour background with angles
(a+t,a-t), the straight rooted-coordinate ray has exact Hessian

`beta * L^4 * (16*alpha - 8*4^(j+2)*sin(a)^2)`.

For every volume, beta>0, retained curvature threshold theta>0 and real
alpha, a sufficiently small nonzero a and finite depth give a negative
Hessian with all coarsest roots fixed. For alpha>=0 the signed curvature
contact then exceeds the nonnegative Gram form in absolute value.

This excludes depth-uniform convexity of the full finer-history cost at
the canonical lift, and excludes absorbing that contact by small retained
curvature alone. It does not give a negative Hessian of the integrated
current marginal, whose exact contact-minus-variance identity remains
separate. No obstruction to a centered adjacent-step estimate or the
nonlinear iteration is inferred. The cost is relative to product Haar;
coordinate-density Jacobians are not part of this Hessian.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
noncomputable section
open Finset Filter
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCoherentHistory
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open WilsonMaxwellBlock SU2WilsonAssembly.ScaleTwo SU2WilsonAveragedSmallFieldHessian
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedBlock SU2WilsonAveragedPaths SU2WilsonAveragedClassical
open SU2WilsonAveragedNormalizer SU2WilsonAveragedNormalizerHessian
open SU2WilsonAveragedLaplace SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedHaarHistory SU2WilsonAveragedFixedRoot
open WilsonPhysicalConvexity

lemma coherent_penalty (n : ℕ) : ∀j (V W : Field n),
    historyPenalty n j (V,historyRootMap n j W 1)=
      ∑l : Link 4 n,potential (W l*(V l)⁻¹) :=by
  intro j
  induction j with
  | zero=>
    intro V W
    change softPenalty V (rootedSection n W 1)=_
    rw [rootedSection_one]
    simp only [softPenalty,mean_referenceLift,norm_quaternion,pairing_quaternion]
    congr 1;funext l;ring
  | succ j ih=>
    intro V W
    change softPenalty (finestField n j (historyRootMap n j W 1))
      (rootedSection _ (finestField n j (historyRootMap n j W 1)) 1)+
        historyPenalty n j (V,historyRootMap n j W 1)=_
    rw [rootedSection_one,softPenalty_referenceLift,zero_add,ih]

lemma coherent_normalizer (n : ℕ) (s : ℝ) : ∀j (W : Field n),
    historyNormalizerRemainder n s j (historyRootMap n j W 1)=0 :=by
  have hz : radialRemainder s 1=0:=by unfold radialRemainder;ring
  intro j
  induction j with
  | zero=>
    intro W
    change (∑l : Link 4 n,radialRemainder s ‖mean (rootedSection n W 1) l‖)=0
    simp only [rootedSection_one,mean_referenceLift,norm_quaternion,hz,sum_const_zero]
  | succ j ih=>
    intro W
    change (∑l : Link 4 (scaleIndex n (j+1)),radialRemainder s
      ‖mean (rootedSection _ (finestField n j (historyRootMap n j W 1)) 1) l‖)+
        historyNormalizerRemainder n s j (historyRootMap n j W 1)=0
    simp only [rootedSection_one,mean_referenceLift,norm_quaternion,hz,sum_const_zero,ih,add_zero]

/-- All internal mismatches and all radial normalizers cancel exactly. -/
theorem coherent_cost (n j : ℕ) (β α : ℝ) (V W : Field n) :
    historyCost n j β α (V,historyRootMap n j W 1)=
      β*((4:ℝ)^(j+1)*SU2WilsonAssembly.ScaleTwo.totalAction n W+
        α*∑l : Link 4 n,potential (W l*(V l)⁻¹)) :=by
  have hh:=historyCost_sub_classical_eq_remainder n β α j V (historyRootMap n j W 1)
  rw [coherent_normalizer] at hh
  have ha : historyAction n j α (V,historyRootMap n j W 1)=
      (4:ℝ)^(j+1)*SU2WilsonAssembly.ScaleTwo.totalAction n W+
        α*∑l : Link 4 n,potential (W l*(V l)⁻¹):=by
    change SU2WilsonAssembly.ScaleTwo.totalAction _ (finestField n j (historyRootMap n j W 1))+
      α*historyPenalty n j (V,historyRootMap n j W 1)=_
    rw [finest_action_one,coherent_penalty]
  rw [ha] at hh
  linarith only [hh]

lemma constant_profile_action (n : ℕ) (a t : ℝ) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (profileField n a t (fun _=>1))=
      (n+3:ℝ)^4*(2*((Real.sin a)^2-(Real.sin t)^2)^2) :=by
  rw [profile_action]
  simp only [mul_one,sub_self,mul_zero,Real.cos_zero,sub_self,mul_zero,add_zero,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
  ring

lemma constant_profile_mismatch (n : ℕ) (a t : ℝ) :
    (∑l : Link 4 n,potential (profileField n a t (fun _=>1) l*
      (profileField n a 0 (fun _=>1) l)⁻¹))=(n+3:ℝ)^4*(2*(1-Real.cos t)) :=by
  rw [Fintype.sum_prod_type]
  have he (x : Site 4 n) :
      (∑μ : Fin 4,potential (profileField n a t (fun _=>1) (x,μ)*
        (profileField n a 0 (fun _=>1) (x,μ))⁻¹))=2*(1-Real.cos t):=by
    simp only [Fin.sum_univ_four,profileField,profileLogField]
    simp only [↓reduceIte,show (1:Fin 4)≠0 by decide,
      show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,
      show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,↓reduceIte]
    simp only [mul_one,add_zero,sub_zero,expChart_zero,mul_one,inv_one,
      potential_axis2_difference,potential_axis1_difference]
    rw [show a+t-a=t by ring,show a-t-a= -t by ring,Real.cos_neg]
    simp [Thermal.potential_eq]
    ring
  simp_rw [he]
  simp [Site,ZMod.card]

/-- The exact normalized cost on a coherent noncommuting two-colour curve. -/
theorem constant_profile_cost (n j : ℕ) (β α a t : ℝ) :
    historyCost n j β α (profileField n a 0 (fun _=>1),
      historyRootMap n j (profileField n a t (fun _=>1)) 1)=
      β*(n+3:ℝ)^4*((4:ℝ)^(j+1)*(2*((Real.sin a)^2-(Real.sin t)^2)^2)+
        2*α*(1-Real.cos t)) :=by
  rw [coherent_cost,constant_profile_action,constant_profile_mismatch]
  ring

lemma cosine_contact_second (α : ℝ) :
    deriv (deriv (fun t : ℝ=>2*α*(1-Real.cos t))) 0=2*α :=by
  have he : deriv (fun t : ℝ=>2*α*(1-Real.cos t))=fun t=>2*α*Real.sin t:=by
    funext t
    have hh:=(((hasDerivAt_const t (1:ℝ)).sub (Real.hasDerivAt_cos t)).const_mul (2*α)).deriv
    simpa only [Pi.sub_apply,neg_neg,mul_neg,sub_neg_eq_add,zero_add] using hh
  rw [he]
  exact ((Real.hasDerivAt_sin 0).const_mul (2*α)).deriv.trans (by simp)

/-- Signed curvature of the exact Haar-relative cost; j+1 is the number of kernels. -/
theorem constant_profile_second (n j : ℕ) (β α a : ℝ) :
    deriv (deriv (fun t : ℝ=>historyCost n j β α
      (profileField n a 0 (fun _=>1),historyRootMap n j (profileField n a t (fun _=>1)) 1))) 0=
      β*(n+3:ℝ)^4*(2*α-8*(4:ℝ)^(j+1)*(Real.sin a)^2) :=by
  simp_rw [constant_profile_cost]
  rw [SU2WilsonAveragedSmallFieldHessian.deriv2_const_mul]
  rw [SU2WilsonAveragedNormalizerHessian.deriv_deriv_add_of_contDiffAt
    (by fun_prop) (by fun_prop),SU2WilsonAveragedSmallFieldHessian.deriv2_const_mul,
    balanced_commutator_second,cosine_contact_second]
  ring

/-- A fixed current field is followed by coherently lifted finer fields. -/
def pinnedHistory (n : ℕ) : (j : ℕ)→Field n→Field n→History n (j+1)
  | 0,V,W=>(referenceLift (referenceLift W),referenceLift V)
  | j+1,V,W=>(referenceLift (finestField n (j+1) (pinnedHistory n j V W)),pinnedHistory n j V W)

lemma pinned_coarsest (n : ℕ) : ∀j (V W : Field n),
    SU2WilsonAveragedRelativeEntropy.coarsestField n (j+1) (pinnedHistory n j V W)=referenceLift V :=by
  intro j
  induction j with
  | zero=>intro V W;rfl
  | succ j ih=>intro V W;exact ih V W

lemma pinned_finest (n : ℕ) : ∀j (V W : Field n),
    finestField n (j+1) (pinnedHistory n j V W)=referenceFamily n W (j+2) :=by
  intro j
  induction j with
  | zero=>intro V W;rfl
  | succ j ih=>intro V W;change referenceLift _=referenceLift _;rw [ih]

lemma reference_action (n : ℕ) (W : Field n) (j : ℕ) :
    SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (referenceFamily n W (j+1))=
      (4:ℝ)^(j+1)*SU2WilsonAssembly.ScaleTwo.totalAction n W :=by
  rw [referenceFamily_eq_finest_one,finest_action_one]

lemma lifted_mismatch (n : ℕ) (V W : Field n) :
    (∑l : Link 4 (doubleIndex n),potential (referenceLift W l*(referenceLift V l)⁻¹))=
      8*∑l : Link 4 n,potential (W l*(V l)⁻¹) :=by
  have he : (fun l=>referenceLift W l*(referenceLift V l)⁻¹)=referenceLift (W*V⁻¹):=by
    rw [referenceLift_mul,referenceLift_inv];rfl
  simp_rw [congrFun he]
  rw [sum_referenceLift _ _ ((SU2WilsonAveragedEntropy.potential_zero_iff 1).mpr rfl)]
  rfl

lemma pinned_penalty (n : ℕ) : ∀j (V W : Field n),
    historyPenalty n (j+1) (V,pinnedHistory n j V W)=
      8*∑l : Link 4 n,potential (W l*(V l)⁻¹) :=by
  intro j
  induction j with
  | zero=>
    intro V W
    change softPenalty (referenceLift V) (referenceLift (referenceLift W))+
      softPenalty V (referenceLift V)=_
    rw [softPenalty_referenceLift,add_zero]
    simp only [softPenalty,mean_referenceLift,norm_quaternion,pairing_quaternion,
      sub_sub_cancel]
    exact lifted_mismatch n V W
  | succ j ih=>
    intro V W
    change softPenalty (finestField n (j+1) (pinnedHistory n j V W))
      (referenceLift (finestField n (j+1) (pinnedHistory n j V W)))+
        historyPenalty n (j+1) (V,pinnedHistory n j V W)=_
    rw [softPenalty_referenceLift,zero_add,ih]

lemma pinned_normalizer (n : ℕ) (s : ℝ) : ∀j (V W : Field n),
    historyNormalizerRemainder n s (j+1) (pinnedHistory n j V W)=0 :=by
  have hz : radialRemainder s 1=0:=by unfold radialRemainder;ring
  intro j
  induction j with
  | zero=>
    intro V W
    change (∑l : Link 4 (doubleIndex n),radialRemainder s ‖mean (referenceLift (referenceLift W)) l‖)+
      (∑l : Link 4 n,radialRemainder s ‖mean (referenceLift V) l‖)=0
    simp only [mean_referenceLift,norm_quaternion,hz,sum_const_zero,add_zero]
  | succ j ih=>
    intro V W
    change (∑l : Link 4 (scaleIndex n (j+2)),radialRemainder s ‖mean (referenceLift _) l‖)+
      historyNormalizerRemainder n s (j+1) (pinnedHistory n j V W)=0
    simp only [mean_referenceLift,norm_quaternion,hz,sum_const_zero,ih,add_zero]

/-- Even after the entire current field is fixed, only one interface mismatch
is paid on a coherent finer history. No kernel normalizer is omitted. -/
theorem pinned_cost (n j : ℕ) (β α : ℝ) (V W : Field n) :
    historyCost n (j+1) β α (V,pinnedHistory n j V W)=
      β*((4:ℝ)^(j+2)*SU2WilsonAssembly.ScaleTwo.totalAction n W+
        8*α*∑l : Link 4 n,potential (W l*(V l)⁻¹)) :=by
  have hh:=historyCost_sub_classical_eq_remainder n β α (j+1) V (pinnedHistory n j V W)
  rw [pinned_normalizer] at hh
  change historyCost n (j+1) β α (V,pinnedHistory n j V W)-
    β*(SU2WilsonAssembly.ScaleTwo.totalAction _ (finestField n (j+1) (pinnedHistory n j V W))+
      α*historyPenalty n (j+1) (V,pinnedHistory n j V W))=0 at hh
  rw [pinned_finest,reference_action,pinned_penalty] at hh
  linarith only [hh]

theorem pinned_profile_cost (n j : ℕ) (β α a t : ℝ) :
    historyCost n (j+1) β α (profileField n a 0 (fun _=>1),
      pinnedHistory n j (profileField n a 0 (fun _=>1)) (profileField n a t (fun _=>1)))=
      β*(n+3:ℝ)^4*((4:ℝ)^(j+2)*(2*((Real.sin a)^2-(Real.sin t)^2)^2)+
        16*α*(1-Real.cos t)) :=by
  rw [pinned_cost,constant_profile_action,constant_profile_mismatch]
  ring

theorem pinned_profile_second (n j : ℕ) (β α a : ℝ) :
    deriv (deriv (fun t : ℝ=>historyCost n (j+1) β α
      (profileField n a 0 (fun _=>1),
        pinnedHistory n j (profileField n a 0 (fun _=>1)) (profileField n a t (fun _=>1))))) 0=
      β*(n+3:ℝ)^4*(16*α-8*(4:ℝ)^(j+2)*(Real.sin a)^2) :=by
  simp_rw [pinned_profile_cost]
  rw [SU2WilsonAveragedSmallFieldHessian.deriv2_const_mul]
  rw [SU2WilsonAveragedNormalizerHessian.deriv_deriv_add_of_contDiffAt
    (by fun_prop) (by fun_prop),SU2WilsonAveragedSmallFieldHessian.deriv2_const_mul,balanced_commutator_second]
  have he : (fun t : ℝ=>16*α*(1-Real.cos t))=fun t=>2*(8*α)*(1-Real.cos t):=by funext t;ring
  rw [he,cosine_contact_second]
  ring

/-- Linear reference lift of a physical left tangent. -/
def liftVector {n : ℕ} (A : Link 4 n→Vector) (e : Link 4 (doubleIndex n)) : Vector:=
  if parity e.1 e.2=1 then A (lowerSite e.1,e.2) else 0

def vectorFamily (n : ℕ) (A : Link 4 n→Vector) : (j : ℕ)→Link 4 (scaleIndex n j)→Vector
  | 0=>A
  | j+1=>liftVector (vectorFamily n A j)

def linkRay {n : ℕ} (V : Field n) (A : Link 4 n→Vector) (t : ℝ) : Field n:=
  fun e=>expChart (t • A e)*V e

lemma reference_lift_ray {n : ℕ} (V : Field n) (A : Link 4 n→Vector) (t : ℝ) :
    referenceLift (linkRay V A t)=linkRay (referenceLift V) (liftVector A) t :=by
  funext e
  simp only [referenceLift,linkRay,liftVector]
  split_ifs <;> simp

lemma reference_family_ray (n : ℕ) (V : Field n) (A : Link 4 n→Vector) (t : ℝ) :
    ∀j,referenceFamily n (linkRay V A t) j=linkRay (referenceFamily n V j) (vectorFamily n A j) t :=by
  intro j
  induction j with
  | zero=>rfl
  | succ j ih=>change referenceLift _=_;rw [ih,reference_lift_ray];rfl

def rootLift (n : ℕ) (A : Link 4 n→Vector) : Tangent n:=
  Sum.elim A (fun e=>liftVector A e.val.val)

lemma rooted_lift_ray (n : ℕ) (V : Field n) (A : Link 4 n→Vector) (t : ℝ) :
    rootedChart n V (t • rootLift n A)=referenceLift (linkRay V A t) :=by
  have he : (fun e : SU2WilsonAssembly.ScaleTwo.TreeGauge.CoTreeLink n=>
      expChart (t • liftVector A e.val.val)*SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n V e)=
      SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n (linkRay V A t):=by
    funext e
    exact congrFun (reference_lift_ray V A t).symm e.val.val
  change SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n (linkRay V A t)
    (fun e=>expChart (t • liftVector A e.val.val)*SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n V e)=_
  rw [he,SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField_referenceField]

/-- Coherent tangent with the entire first independent root layer set to zero. -/
def pinnedTangent (n : ℕ) (A : Link 4 n→Vector) : (j : ℕ)→HistoryTangent n (j+1)
  | 0=>Sum.elim 0 (rootLift _ (vectorFamily n A 1))
  | j+1=>Sum.elim (pinnedTangent n A j) (rootLift _ (vectorFamily n A (j+2)))

lemma pinnedTangent_current_zero (n : ℕ) (A : Link 4 n→Vector) : ∀j,
    WilsonBoundaryScoreForcing.coarsestL n (j+1) (pinnedTangent n A j)=0 :=by
  intro j
  induction j with
  | zero=>rfl
  | succ j ih=>exact ih

/-- The coherent physical curve is exactly a straight ray in the independent
root coordinates used for the actual Haar correction estimates. -/
theorem fixedChart_pinned_ray (n : ℕ) (V : Field n) (A : Link 4 n→Vector) (t : ℝ) : ∀j,
    fixedChart n (j+1) V (t • pinnedTangent n A j)=pinnedHistory n j V (linkRay V A t) :=by
  intro j
  induction j with
  | zero=>
    have hz : (fun i : RootIndex n=>expChart ((t • pinnedTangent n A 0) (.inl i)))=1:=by
      funext i;simp [pinnedTangent]
    change (rootedChart (doubleIndex n) (referenceLift V) (t • rootLift _ (vectorFamily n A 1)),
      rootedSection n V (fun i=>expChart ((t • pinnedTangent n A 0) (.inl i))))=_
    rw [hz,rootedSection_one]
    change (rootedChart (doubleIndex n) (referenceLift V) (t • rootLift (doubleIndex n) (liftVector A)),referenceLift V)=_
    rw [rooted_lift_ray,←reference_lift_ray]
    rfl
  | succ j ih=>
    change (rootedChart (scaleIndex n (j+2)) (referenceFamily n V (j+2))
      (t • rootLift _ (vectorFamily n A (j+2))),fixedChart n (j+1) V (t • pinnedTangent n A j))=_
    rw [ih,rooted_lift_ray,←reference_family_ray]
    change (referenceLift (referenceFamily n (linkRay V A t) (j+2)),_)=
      (referenceLift (finestField n (j+1) (pinnedHistory n j V (linkRay V A t))),_)
    rw [pinned_finest]

lemma profile_linkRay (n : ℕ) (a t : ℝ) :
    linkRay (profileField n a 0 (fun _=>1)) (profileDirection n (fun _=>1)) t=
      profileField n a t (fun _=>1):=by
  funext e
  exact (profile_geodesic n a t (fun _=>1) e).symm

/-- Negative scalar curvature below is a genuine Hessian of the actual fixed
root cost, with all current roots fixed, rather than an acceleration artifact. -/
theorem pinned_chart_second (n j : ℕ) (β α a : ℝ) :
    let V:=profileField n a 0 (fun _=>1)
    let A:=pinnedTangent n (profileDirection n (fun _=>1)) j
    fderiv ℝ (fderiv ℝ (fixedChartCost n (j+1) β α V)) 0 A A=
      β*(n+3:ℝ)^4*(16*α-8*(4:ℝ)^(j+2)*(Real.sin a)^2) :=by
  dsimp only
  have hd:=SU2WilsonAveragedSmallFieldHessian.deriv2_ray_at (B:=0)
    ((WilsonHaarCompensation.contDiff_fixedChartCost n (j+1) β α (profileField n a 0 (fun _=>1))).of_le (by simp)).contDiffAt
    (pinnedTangent n (profileDirection n (fun _=>1)) j)
  simp only [zero_add] at hd
  rw [←hd]
  have he : (fun t : ℝ=>fixedChartCost n (j+1) β α (profileField n a 0 (fun _=>1))
      (t • pinnedTangent n (profileDirection n (fun _=>1)) j))=
      fun t=>historyCost n (j+1) β α (profileField n a 0 (fun _=>1),
        pinnedHistory n j (profileField n a 0 (fun _=>1)) (profileField n a t (fun _=>1))):=by
    funext t
    change historyCost n (j+1) β α (_,fixedChart n (j+1) _ (t • pinnedTangent n _ j))=_
    rw [fixedChart_pinned_ray,profile_linkRay]
  rw [he,pinned_profile_second]

/-- At every nonzero small colour angle, a sufficiently deep coherent
complement has negative cost curvature, despite its fixed current field. -/
theorem exists_pinned_negative (n : ℕ) {β : ℝ} (hβ : 0<β) (α a : ℝ)
    (ha : Real.sin a≠0) : ∃j : ℕ,
    deriv (deriv (fun t : ℝ=>historyCost n (j+1) β α
      (profileField n a 0 (fun _=>1),
        pinnedHistory n j (profileField n a 0 (fun _=>1)) (profileField n a t (fun _=>1))))) 0<0 :=by
  have hs : 0<(Real.sin a)^2:=sq_pos_of_ne_zero ha
  obtain ⟨j,hj⟩:=pow_unbounded_of_one_lt (2*α/(Real.sin a)^2) (by norm_num : (1:ℝ)<4)
  have hp : (4:ℝ)^j≤4^(j+2):=by
    rw [pow_add];nlinarith only [pow_nonneg (by norm_num : (0:ℝ)≤4) j]
  have hprod : 2*α<(4:ℝ)^(j+2)*(Real.sin a)^2:=
    (div_lt_iff₀ hs).mp (hj.trans_le hp)
  refine ⟨j,?_⟩
  rw [pinned_profile_second]
  exact mul_neg_of_pos_of_neg (mul_pos hβ (by positivity)) (by linarith only [hprod])

/-- Arbitrarily small retained plaquette chords do not restore convexity
of the complete coherent finer history at the canonical lift. -/
theorem exists_quiet_pinned_negative (n : ℕ) {β θ : ℝ} (hβ : 0<β) (hθ : 0<θ) (α : ℝ) :
    ∃(a : ℝ) (j : ℕ),0<a ∧
      (∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>profileField n a 0 (fun _=>1) (linkAt p i)))-1‖≤θ) ∧
      deriv (deriv (fun t : ℝ=>historyCost n (j+1) β α
        (profileField n a 0 (fun _=>1),
          pinnedHistory n j (profileField n a 0 (fun _=>1)) (profileField n a t (fun _=>1))))) 0<0 :=by
  let a:=min (Real.sqrt (θ/2)) (Real.pi/2)
  have ha : 0<a:=lt_min (Real.sqrt_pos.mpr (by positivity)) (half_pos Real.pi_pos)
  have hapi : a<Real.pi:=(min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have haθ : 2*a^2≤θ:=by
    have hh:=min_le_left (Real.sqrt (θ/2)) (Real.pi/2)
    have hs:=Real.sq_sqrt (show 0≤θ/2 by positivity)
    nlinarith only [hh,ha,Real.sqrt_nonneg (θ/2),hs]
  obtain ⟨j,hj⟩:=exists_pinned_negative n hβ α a (Real.sin_pos_of_pos_of_lt_pi ha hapi).ne'
  exact ⟨a,j,ha,fun p=>(profile_base_chord_le n a (fun _=>1) p).trans haθ,hj⟩

/-- The exact depth threshold for the straight complementary root ray. -/
theorem pinned_chart_second_neg_iff (n j : ℕ) {β : ℝ} (hβ : 0<β) (α a : ℝ) :
    let V:=profileField n a 0 (fun _=>1)
    let A:=pinnedTangent n (profileDirection n (fun _=>1)) j
    fderiv ℝ (fderiv ℝ (fixedChartCost n (j+1) β α V)) 0 A A<0 ↔
      2*α<(4:ℝ)^(j+2)*(Real.sin a)^2 :=by
  dsimp only
  rw [pinned_chart_second]
  have hp : 0<β*(n+3:ℝ)^4:=mul_pos hβ (by positivity)
  constructor <;> intro hh
  · have hn : 16*α-8*(4:ℝ)^(j+2)*(Real.sin a)^2<0 :=
      by nlinarith only [hh,hp]
    linarith only [hn]
  · exact mul_neg_of_pos_of_neg hp (by linarith only [hh])

/-- No depth-uniform convexity assertion at the canonical lift can hold
for the full finer conditional cost, even with every current root fixed. -/
theorem exists_quiet_negative_joint_hessian (n : ℕ) {β θ : ℝ}
    (hβ : 0<β) (hθ : 0<θ) (α : ℝ) :
    ∃(V : Field n) (j : ℕ) (A : HistoryTangent n (j+1)),
      (∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ) ∧
      WilsonBoundaryScoreForcing.coarsestL n (j+1) A=0 ∧
      fderiv ℝ (fderiv ℝ (fixedChartCost n (j+1) β α V)) 0 A A<0 :=by
  obtain ⟨a,j,_ha,hV,hj⟩:=exists_quiet_pinned_negative n hβ hθ α
  refine ⟨profileField n a 0 (fun _=>1),j,pinnedTangent n (profileDirection n (fun _=>1)) j,
    hV,pinnedTangent_current_zero n _ j,?_⟩
  rw [pinned_chart_second]
  rwa [pinned_profile_second] at hj

/-- Small retained curvature alone cannot absorb the signed contact into
the positive full-history Gram form at the canonical lift. -/
theorem exists_contact_exceeds_gram (n : ℕ) {α θ : ℝ} (hα : 0≤α) (hθ : 0<θ) :
    ∃(V : Field n) (j : ℕ) (A : HistoryTangent n (j+1)),
      (∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ) ∧
      WilsonBoundaryScoreForcing.coarsestL n (j+1) A=0 ∧
      WilsonCurvedHistoryHessian.gram n (j+1) α V A<
        |WilsonCurvedHistoryHessian.contact n (j+1) V A| :=by
  obtain ⟨V,j,A,hV,hA,hh⟩:=exists_quiet_negative_joint_hessian n (by norm_num : (0:ℝ)<1) hθ α
  rw [WilsonCurvedHistoryHessian.hessian_split] at hh
  have hn:=WilsonCurvedHistoryHessian.normalizerContact_nonneg n (j+1) (s:=α*1)
    (by simpa using hα) V A
  have hc : WilsonCurvedHistoryHessian.gram n (j+1) α V A<
      -WilsonCurvedHistoryHessian.contact n (j+1) V A:=by linarith only [hh,hn]
  exact ⟨V,j,A,hV,hA,hc.trans_le (neg_le_abs _)⟩

end Mettapedia.QuantumTheory.YangMills.WilsonCoherentHistory
