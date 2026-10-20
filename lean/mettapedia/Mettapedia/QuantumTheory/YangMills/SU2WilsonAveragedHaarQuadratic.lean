import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarHistory

/-!
# The actual coupled Wilson tangent in first derivatives

At any aligned unit background the classical soft-gap Hessian is exactly
`norm(v' - M')^2`. The direct path accelerations and the radial acceleration
cancel; this is not the full finite-parameter normalized-kernel Hessian.
The latter's normalizer correction is retained separately in the existing
Haar tangent theorem.

For the actual parent-relative finite history chart at every flat retained
field, `historyTangentAction_eq_firstJets` computes the genuine tangent as
one half of the sum of the finest Wilson curvature form and alpha times
every parent-child mismatch form. Only the finest bare Wilson action is counted;
all intermediate fields remain in their coupled soft terms. No special
exponential fine-field curve or constant Cartan background is assumed by
the supporting curve identities.

This identifies the actual quadratic action through its ordered-path first
derivatives and fixes its Wilson factor of one half. A Fourier/matrix
coordinate dictionary and any determinant-sign certificate remain separate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical Topology Quaternion InnerProductSpace ContDiff
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarQuadratic
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedHessian SU2WilsonAveragedKernel

/-- The classical soft mismatch depends on first derivatives only; every acceleration cancels. -/
lemma mean_soft_hessian (P : PathIndex → ℝ → ℍ) (hP : ∀ε,ContDiff ℝ 2 (P ε))
    (hunit : ∀ε t,‖P ε t‖=1) (h0 : ∀ε,P ε 0=1)
    (v : ℝ → SU2) (hv : ContDiff ℝ 2 (fun t=>quaternion (v t))) (hv0 : v 0=1) :
    HasDerivAt (deriv (fun t=>‖meanCurve P t‖-pairing (v t) (meanCurve P t)))
      (‖deriv (fun t=>quaternion (v t)) 0-deriv (meanCurve P) 0‖^2) 0 := by
  have hm:=contDiff_meanCurve P hP
  have hm0:=meanCurve_zero P h0
  have hn:=hasDerivAt_deriv_norm hm hm0 (meanCurve_tangent_re P hP hunit h0)
  have hi:=hasDerivAt_deriv_inner hv hm
  have hacc:=unit_curve_accel hv (fun t=>norm_quaternion (v t))
    (show quaternion (v 0)=1 by rw [hv0,quaternion_one])
  have h:=hn.sub hi
  have he : ‖deriv (meanCurve P) 0‖^2+(deriv (deriv (meanCurve P)) 0).re-
      (⟪quaternion (v 0),deriv (deriv (meanCurve P)) 0⟫_ℝ+
        2*⟪deriv (fun t=>quaternion (v t)) 0,deriv (meanCurve P) 0⟫_ℝ+
        ⟪deriv (deriv (fun t=>quaternion (v t))) 0,meanCurve P 0⟫_ℝ)=
      ‖deriv (fun t=>quaternion (v t)) 0-deriv (meanCurve P) 0‖^2 := by
    rw [hv0,quaternion_one,hm0,inner_one,inner_right_one,hacc,norm_sub_sq_real]
    ring
  rw [he] at h
  apply h.congr_of_eventuallyEq
  have hz : meanCurve P 0≠0:=by rw [hm0];exact one_ne_zero
  filter_upwards [hm.continuous.continuousAt.eventually_ne hz] with t ht
  have hd : DifferentiableAt ℝ (fun t=>‖meanCurve P t‖) t:=
    (SU2WilsonAveragedHessian.hasDerivAt_norm
      ((hm.differentiable (by norm_num)).differentiableAt.hasDerivAt) ht).differentiableAt
  have hid : DifferentiableAt ℝ (fun t=>pairing (v t) (meanCurve P t)) t:=
    ((hv.differentiable (by norm_num)).differentiableAt.inner ℝ
      ((hm.differentiable (by norm_num)).differentiableAt))
  exact deriv_sub hd hid


/-- Arbitrary aligned unit background, without prescribing a special exponential curve. -/
lemma path_soft_hessian (P : PathIndex → ℝ → SU2)
    (hP : ∀ε,ContDiff ℝ 2 (fun t=>quaternion (P ε t)))
    (v : ℝ → SU2) (hv : ContDiff ℝ 2 (fun t=>quaternion (v t)))
    (h0 : ∀ε,P ε 0=v 0) :
    HasDerivAt (deriv (fun t=>‖meanCurve (fun ε t=>quaternion (P ε t)) t‖-
      pairing (v t) (meanCurve (fun ε t=>quaternion (P ε t)) t)))
      (‖deriv (fun t=>quaternion (v t)) 0-
        deriv (meanCurve (fun ε t=>quaternion (P ε t))) 0‖^2) 0 := by
  let e:=frame 1 (v 0)
  let Pc (ε : PathIndex) (t : ℝ):=e (quaternion (P ε t))
  let vc (t : ℝ):=v t*(v 0)⁻¹
  let M:=meanCurve (fun ε t=>quaternion (P ε t))
  have hPc (ε : PathIndex) : ContDiff ℝ 2 (Pc ε):=
    e.toContinuousLinearEquiv.contDiff.comp (hP ε)
  have hvc : ContDiff ℝ 2 (fun t=>quaternion (vc t)):=by
    have h:=e.toContinuousLinearEquiv.contDiff.comp hv
    change ContDiff ℝ 2 (fun t=>e (quaternion (v t))) at h
    simpa only [e,frame_quaternion,one_mul,vc] using h
  have hPc0 (ε : PathIndex) : Pc ε 0=1:=by
    simp only [Pc,e,h0,frame_quaternion,one_mul,mul_inv_cancel,quaternion_one]
  have hMc (t : ℝ) : meanCurve Pc t=e (M t):=by
    simp only [meanCurve,M,Pc,map_smul,map_sum]
  have h:=mean_soft_hessian Pc hPc
    (fun ε t=>by simp only [Pc,e.norm_map,norm_quaternion]) hPc0 vc hvc (by simp only [vc,mul_inv_cancel])
  have hdv : deriv (fun t=>quaternion (vc t)) 0=e (deriv (fun t=>quaternion (v t)) 0):=by
    have hh:=e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      ((hv.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    have hr:=hh.deriv
    change deriv (fun t=>e (quaternion (v t))) 0=e (deriv (fun t=>quaternion (v t)) 0) at hr
    simpa only [e,frame_quaternion,one_mul,vc] using hr
  have hdM : deriv (meanCurve Pc) 0=e (deriv M 0):=by
    have hm:=contDiff_meanCurve (fun ε t=>quaternion (P ε t)) hP
    have hh:=e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      ((hm.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    have hr:=hh.deriv
    change deriv (fun t=>e (M t)) 0=e (deriv M 0) at hr
    simpa only [←hMc] using hr
  rw [hdv,hdM,←map_sub,e.norm_map] at h
  have heq (t : ℝ) : ‖meanCurve Pc t‖-pairing (vc t) (meanCurve Pc t)=‖M t‖-pairing (v t) (M t):=by
    rw [hMc,e.norm_map]
    have hp:=pairing_frame 1 (v 0) (v t) (M t)
    simpa only [one_mul,e,vc] using congrArg (fun z : ℝ=>‖M t‖-z) hp
  simpa only [heq,M] using h


open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedPaths
open SU2WilsonAveragedClassical SU2WilsonAveragedBlock

local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q:=by simpa only [star_trivial] using Quaternion.star_smul r q

lemma contDiff_holonomy_curve {n : ℕ} (U : ℝ → Field n)
    (hU : ∀e,ContDiff ℝ 2 (fun t=>quaternion (U t e))) (p : Plaquette 4 n) :
    ContDiff ℝ 2 (fun t=>quaternion (holonomy (fun i=>U t (linkAt p i)))) := by
  have h0:=hU (linkAt p 0)
  have h1:=hU (linkAt p 1)
  have h2 : ContDiff ℝ 2 (fun t : ℝ=>star (quaternion (U t (linkAt p 2)))):=
    (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (hU (linkAt p 2))
  have h3 : ContDiff ℝ 2 (fun t : ℝ=>star (quaternion (U t (linkAt p 3)))):=
    (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (hU (linkAt p 3))
  simpa only [holonomy,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star] using
    ((h0.mul h1).mul h2).mul h3

lemma wilson_hessian_of_flat_curve {n : ℕ} (U : ℝ → Field n)
    (hU : ∀e,ContDiff ℝ 2 (fun t=>quaternion (U t e)))
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction n (U 0)=0) :
    HasDerivAt (deriv (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction n (U t)))
      (∑p : Plaquette 4 n,‖deriv (fun t=>quaternion (holonomy (fun i=>U t (linkAt p i)))) 0‖^2) 0 := by
  have hp (p : Plaquette 4 n) : holonomy (fun i=>U 0 (linkAt p i))=1:=by
    apply (SU2WilsonAveragedEntropy.potential_zero_iff _).mp
    have h:=SU2WilsonAssembly.ScaleTwo.plaquette_potential_le_totalAction n (U 0) p
    rw [hflat] at h
    exact le_antisymm h (SU2WilsonBlockIntegration.potential_bounds _).1
  have hh (p : Plaquette 4 n):=contDiff_holonomy_curve U hU p
  have hd (p : Plaquette 4 n):=potential_hessian (fun t=>holonomy (fun i=>U t (linkAt p i))) (hh p) (hp p)
  simp only [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  exact hasDerivAt_deriv_sum _ _
    (fun p=>Filter.Eventually.of_forall (fun t=>
      ((contDiff_potential _ (hh p)).differentiable (by norm_num)).differentiableAt)) hd

lemma mean_aligned {n : ℕ} (U : Field (doubleIndex n)) (V : Field n) (l : Link 4 n)
    (h : ∀ε,path U l ε=V l) : mean U l=quaternion (V l) := by
  unfold mean
  simp only [h,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin]
  rw [←Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  norm_num

/-- The complete actual ordered-path mismatch Hessian, with no acceleration or variance remainder. -/
lemma softPenalty_hessian_of_aligned_curve {n : ℕ} (V : ℝ → Field n) (U : ℝ → Field (doubleIndex n))
    (hV : ∀l,ContDiff ℝ 2 (fun t=>quaternion (V t l)))
    (hU : ∀e,ContDiff ℝ 2 (fun t=>quaternion (U t e)))
    (h0 : ∀l ε,path (U 0) l ε=V 0 l) :
    HasDerivAt (deriv (fun t=>softPenalty (V t) (U t)))
      (∑l : Link 4 n,‖deriv (fun t=>quaternion (V t l)) 0-deriv (fun t=>mean (U t) l) 0‖^2) 0 := by
  let f (l : Link 4 n) (t : ℝ):=‖mean (U t) l‖-pairing (V t l) (mean (U t) l)
  have hM (l : Link 4 n) : ContDiff ℝ 2 (fun t=>mean (U t) l):=
    contDiff_meanCurve (fun ε t=>quaternion (path (U t) l ε)) (fun ε=>contDiff_path U hU l ε)
  have hd (l : Link 4 n) : HasDerivAt (deriv (f l))
      (‖deriv (fun t=>quaternion (V t l)) 0-deriv (fun t=>mean (U t) l) 0‖^2) 0:=
    path_soft_hessian (fun ε t=>path (U t) l ε) (fun ε=>contDiff_path U hU l ε)
      (fun t=>V t l) (hV l) (h0 l)
  have hf (l : Link 4 n) : ∀ᶠt : ℝ in 𝓝 (0:ℝ),DifferentiableAt ℝ (f l) t:=by
    have hz : mean (U 0) l≠0:=by
      rw [mean_aligned (U 0) (V 0) l (h0 l)]
      exact norm_ne_zero_iff.mp (by rw [norm_quaternion];norm_num)
    filter_upwards [(hM l).continuous.continuousAt.eventually_ne hz] with t ht
    exact ((hasDerivAt_norm (((hM l).differentiable (by norm_num)).differentiableAt.hasDerivAt) ht).differentiableAt).sub
      (((hV l).differentiable (by norm_num)).differentiableAt.inner ℝ
        (((hM l).differentiable (by norm_num)).differentiableAt))
  exact hasDerivAt_deriv_sum f _ hf hd

lemma contDiffAt_softPenalty_of_aligned_curve {n : ℕ} (V : ℝ → Field n) (U : ℝ → Field (doubleIndex n))
    (hV : ∀l,ContDiff ℝ 2 (fun t=>quaternion (V t l)))
    (hU : ∀e,ContDiff ℝ 2 (fun t=>quaternion (U t e)))
    (h0 : ∀l ε,path (U 0) l ε=V 0 l) :
    ContDiffAt ℝ 2 (fun t=>softPenalty (V t) (U t)) 0 := by
  have hM (l : Link 4 n) : ContDiff ℝ 2 (fun t=>mean (U t) l):=
    contDiff_meanCurve (fun ε t=>quaternion (path (U t) l ε)) (fun ε=>contDiff_path U hU l ε)
  have hz (l : Link 4 n) : mean (U 0) l≠0:=by
    rw [mean_aligned (U 0) (V 0) l (h0 l)]
    exact norm_ne_zero_iff.mp (by rw [norm_quaternion];norm_num)
  have hpp : ContDiffAt ℝ 2 (fun t=>softPenalty (V t) (U t)) 0:=by
    unfold softPenalty pairing
    apply ContDiffAt.sum
    intro l _
    exact ((hM l).contDiffAt.norm ℝ (hz l)).sub (((hV l).inner ℝ (hM l)).contDiffAt)
  exact hpp

lemma classical_hessian_of_flat_aligned_curve {n : ℕ} (α : ℝ)
    (V : ℝ → Field n) (U : ℝ → Field (doubleIndex n))
    (hV : ∀l,ContDiff ℝ 2 (fun t=>quaternion (V t l)))
    (hU : ∀e,ContDiff ℝ 2 (fun t=>quaternion (U t e)))
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (U 0)=0)
    (h0 : ∀l ε,path (U 0) l ε=V 0 l) :
    HasDerivAt (deriv (fun t=>classicalAction α (V t) (U t)))
      ((∑p : Plaquette 4 (doubleIndex n),‖deriv (fun t=>quaternion (holonomy (fun i=>U t (linkAt p i)))) 0‖^2)+
        α*(∑l : Link 4 n,‖deriv (fun t=>quaternion (V t l)) 0-deriv (fun t=>mean (U t) l) 0‖^2)) 0 := by
  have hs:=wilson_hessian_of_flat_curve U hU hflat
  have hp:=softPenalty_hessian_of_aligned_curve V U hV hU h0
  have hpp:=contDiffAt_softPenalty_of_aligned_curve V U hV hU h0
  have hfp : ∀ᶠt : ℝ in 𝓝 (0:ℝ),DifferentiableAt ℝ (fun t=>softPenalty (V t) (U t)) t:=
    (hpp.eventually (by simp)).mono (fun _ h=>h.differentiableAt (by norm_num))
  have hS : ContDiff ℝ 2 (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (U t)):=by
    simp only [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
    exact ContDiff.sum (fun p _=>contDiff_potential _ (contDiff_holonomy_curve U hU p))
  have hpc : HasDerivAt (deriv (fun t=>α*softPenalty (V t) (U t)))
      (α*(∑l : Link 4 n,‖deriv (fun t=>quaternion (V t l)) 0-deriv (fun t=>mean (U t) l) 0‖^2)) 0:=by
    simpa only [deriv_const_mul_field'] using hp.const_mul α
  exact hasDerivAt_deriv_add
    (Filter.Eventually.of_forall (fun t=>(hS.differentiable (by norm_num)).differentiableAt))
    (hfp.mono (fun _ h=>h.const_mul α)) hs hpc



open SU2WilsonAveragedLaplace SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedHaarHistory WilsonBlockGauge

/-- Squared mismatch of actual parent and actual ordered-path mean first derivatives. -/
def softJetEnergy {n : ℕ} (V : ℝ → Field n) (U : ℝ → Field (doubleIndex n)) : ℝ:=
  ∑l : Link 4 n,‖deriv (fun t=>quaternion (V t l)) 0-deriv (fun t=>mean (U t) l) 0‖^2

/-- Each intermediate parent is retained in the coupled first-derivative form. -/
def historyPenaltyJet (n : ℕ) : (j : ℕ) → (ℝ → Field n) → (ℝ → History n j) → ℝ
  | 0,V,h=>softJetEnergy V h
  | j+1,V,h=>softJetEnergy (fun t=>finestField n j (h t).2) (fun t=>(h t).1)+
      historyPenaltyJet n j V (fun t=>(h t).2)

/-- Only the finest bare Wilson action is in the history cost. -/
def historyWilsonJet (n j : ℕ) (h : ℝ → History n j) : ℝ:=
  ∑p : Plaquette 4 (scaleIndex n (j+1)),
    ‖deriv (fun t=>quaternion (holonomy (fun i=>finestField n j (h t) (linkAt p i)))) 0‖^2

/-- Linkwise C² regularity and exact parent alignment at zero, at every actual level. -/
def AlignedHistoryCurve (n : ℕ) : (j : ℕ) → (ℝ → Field n) → (ℝ → History n j) → Prop
  | 0,V,h=>(∀e,ContDiff ℝ 2 (fun t=>quaternion (h t e))) ∧
      ∀l ε,path (h 0) l ε=V 0 l
  | j+1,V,h=>(∀e,ContDiff ℝ 2 (fun t=>quaternion ((h t).1 e))) ∧
      (∀l ε,path (h 0).1 l ε=finestField n j (h 0).2 l) ∧
      AlignedHistoryCurve n j V (fun t=>(h t).2)

lemma AlignedHistoryCurve.finest {n j : ℕ} {V : ℝ → Field n} {h : ℝ → History n j}
    (hh : AlignedHistoryCurve n j V h) (e : Link 4 (scaleIndex n (j+1))) :
    ContDiff ℝ 2 (fun t=>quaternion (finestField n j (h t) e)) := by
  cases j with
  | zero=>exact hh.1 e
  | succ j=>exact hh.1 e

lemma contDiffAt_historyPenalty_of_alignedCurve (n : ℕ) : ∀j
    (V : ℝ → Field n) (h : ℝ → History n j)
    (hV : ∀l,ContDiff ℝ 2 (fun t=>quaternion (V t l))),AlignedHistoryCurve n j V h →
    ContDiffAt ℝ 2 (fun t=>historyPenalty n j (V t,h t)) 0 := by
  intro j
  induction j with
  | zero=>
    intro V h hV hh
    exact contDiffAt_softPenalty_of_aligned_curve V h hV hh.1 hh.2
  | succ j ih=>
    intro V h hV hh
    have hnew:=contDiffAt_softPenalty_of_aligned_curve
      (fun t=>finestField n j (h t).2) (fun t=>(h t).1) hh.2.2.finest hh.1 hh.2.1
    have hprev:=ih V (fun t=>(h t).2) hV hh.2.2
    exact hnew.add hprev

lemma historyPenalty_hessian_of_alignedCurve (n : ℕ) : ∀j
    (V : ℝ → Field n) (h : ℝ → History n j)
    (hV : ∀l,ContDiff ℝ 2 (fun t=>quaternion (V t l))),AlignedHistoryCurve n j V h →
    HasDerivAt (deriv (fun t=>historyPenalty n j (V t,h t))) (historyPenaltyJet n j V h) 0 := by
  intro j
  induction j with
  | zero=>
    intro V h hV hh
    exact softPenalty_hessian_of_aligned_curve V h hV hh.1 hh.2
  | succ j ih=>
    intro V h hV hh
    have hnew:=softPenalty_hessian_of_aligned_curve
      (fun t=>finestField n j (h t).2) (fun t=>(h t).1) hh.2.2.finest hh.1 hh.2.1
    have hprev:=ih V (fun t=>(h t).2) hV hh.2.2
    have hcnew:=contDiffAt_softPenalty_of_aligned_curve
      (fun t=>finestField n j (h t).2) (fun t=>(h t).1) hh.2.2.finest hh.1 hh.2.1
    have hcprev:=contDiffAt_historyPenalty_of_alignedCurve n j V (fun t=>(h t).2) hV hh.2.2
    exact hasDerivAt_deriv_add
      ((hcnew.eventually (by simp)).mono (fun _ h=>h.differentiableAt (by norm_num)))
      ((hcprev.eventually (by simp)).mono (fun _ h=>h.differentiableAt (by norm_num))) hnew hprev

/-- A curve identity for the actual action, with the finest bare term and every soft term. -/
theorem historyAction_hessian_of_alignedCurve {n j : ℕ} (α : ℝ)
    (V : ℝ → Field n) (h : ℝ → History n j)
    (hV : ∀l,ContDiff ℝ 2 (fun t=>quaternion (V t l))) (hh : AlignedHistoryCurve n j V h)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j (h 0))=0) :
    HasDerivAt (deriv (fun t=>historyAction n j α (V t,h t)))
      (historyWilsonJet n j h+α*historyPenaltyJet n j V h) 0 := by
  have hs:=wilson_hessian_of_flat_curve (fun t=>finestField n j (h t)) hh.finest hflat
  have hp:=historyPenalty_hessian_of_alignedCurve n j V h hV hh
  have hpc : HasDerivAt (deriv (fun t=>α*historyPenalty n j (V t,h t))) (α*historyPenaltyJet n j V h) 0:=by
    simpa only [deriv_const_mul_field'] using hp.const_mul α
  have hS : ContDiff ℝ 2 (fun t=>SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j (h t))):=by
    simp only [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
    exact ContDiff.sum (fun p _=>contDiff_potential _ (contDiff_holonomy_curve _ hh.finest p))
  have hcP:=contDiffAt_historyPenalty_of_alignedCurve n j V h hV hh
  exact hasDerivAt_deriv_add
    (Filter.Eventually.of_forall (fun t=>(hS.differentiable (by norm_num)).differentiableAt))
    ((hcP.eventually (by simp)).mono (fun _ h=>(h.differentiableAt (by norm_num)).const_mul α)) hs hpc


def historyRay (n j : ℕ) (V : Field n) (A : HistoryTangent n j) (t : ℝ) : History n j:=
  historyChart n j V (t • A)

lemma contDiff_finest_ray (n j : ℕ) (V : Field n) (A : HistoryTangent n j)
    (e : Link 4 (scaleIndex n (j+1))) :
    ContDiff ℝ 2 (fun t=>quaternion (finestField n j (historyRay n j V A t) e)) := by
  exact ((contDiff_finest_chart n j V e).comp (show ContDiff ℝ ω (fun t : ℝ=>t • A) by fun_prop)).of_le (by simp)

lemma contDiffAt_historyPenalty_ray (n j : ℕ) (V : Field n) (A : HistoryTangent n j) :
    ContDiffAt ℝ 2 (fun t=>historyPenalty n j (V,historyRay n j V A t)) 0 := by
  have h : ContDiffAt ℝ 2 (fun B : HistoryTangent n j=>historyPenalty n j (V,historyChart n j V B))
      ((fun t : ℝ=>t • A) 0):=by
    simpa only [zero_smul] using (contDiffAt_historyPenalty_chart n j V).of_le (show (2:ℕ∞ω)≤ω by simp)
  have hg : ContDiffAt ℝ 2 (fun t : ℝ=>t • A) 0:=by fun_prop
  have hr:=h.comp 0 hg
  exact hr

lemma path_referenceLift {n : ℕ} (V : Field n) (l : Link 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    path (referenceLift V) l ε=V l := by
  rw [path_eq_gaugeFix_pair,gaugeFix_referenceLift,referenceLift_pair]

lemma finest_ray_flat {n j : ℕ} (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (A : HistoryTangent n j) :
    SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j (historyRay n j V A 0))=0 := by
  simp only [historyRay,zero_smul,historyChart_zero,finest_action_one,hV,mul_zero]

lemma aligned_historyRay (n : ℕ) : ∀j (V : Field n) (A : HistoryTangent n j),
    AlignedHistoryCurve n j (fun _=>V) (historyRay n j V A) := by
  intro j
  induction j with
  | zero=>
    intro V A
    refine ⟨contDiff_finest_ray n 0 V A,?_⟩
    intro l ε
    change path (rootedChart n V ((0:ℝ) • A)) l ε=V l
    rw [zero_smul,rootedChart_zero,path_referenceLift]
  | succ j ih=>
    intro V A
    let Ao : HistoryTangent n j:=fun i=>A (.inl i)
    refine ⟨contDiff_finest_ray n (j+1) V A,?_,ih V Ao⟩
    intro l ε
    let P:=finestField n j (historyRay n j V Ao 0)
    change path (SU2WilsonAveragedRooted.rootedSection (scaleIndex n (j+1)) P
      (fun i=>SU2WilsonCoordinates.expChart ((0:ℝ) • A (.inr i)))) l ε=P l
    simp only [zero_smul,expChart_zero]
    change path (SU2WilsonAveragedRooted.rootedSection (scaleIndex n (j+1)) P 1) l ε=P l
    rw [SU2WilsonAveragedRooted.rootedSection_one,path_referenceLift]

lemma historyPenalty_hessian_firstJet (n : ℕ) : ∀j (V : Field n) (A : HistoryTangent n j),
    HasDerivAt (deriv (fun t=>historyPenalty n j (V,historyRay n j V A t)))
      (historyPenaltyJet n j (fun _=>V) (historyRay n j V A)) 0 := by
  intro j V A
  exact historyPenalty_hessian_of_alignedCurve n j (fun _=>V) (historyRay n j V A)
    (fun _=>contDiff_const) (aligned_historyRay n j V A)

/-- The exact history Hessian is the finest curvature form plus every parent-child mismatch. -/
theorem historyAction_hessian_firstJet {n j : ℕ} (α : ℝ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : HistoryTangent n j) :
    HasDerivAt (deriv (fun t=>historyAction n j α (V,historyRay n j V A t)))
      (historyWilsonJet n j (historyRay n j V A)+α*historyPenaltyJet n j (fun _=>V) (historyRay n j V A)) 0 := by
  exact historyAction_hessian_of_alignedCurve α (fun _=>V) (historyRay n j V A)
    (fun _=>contDiff_const) (aligned_historyRay n j V A) (finest_ray_flat V hV A)

/-- The Wilson Taylor normalization is one half, with every coupled mismatch retained. -/
theorem historyTangentAction_eq_firstJets {n j : ℕ} (α : ℝ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : HistoryTangent n j) :
    historyTangentAction n j α V A=(1/2:ℝ)*
      (historyWilsonJet n j (historyRay n j V A)+α*historyPenaltyJet n j (fun _=>V) (historyRay n j V A)) := by
  have h:=historyAction_hessian_firstJet α V hV A
  unfold historyTangentAction
  change deriv (deriv (fun t=>historyAction n j α (V,historyRay n j V A t))) 0/2=_
  rw [h.deriv]
  ring

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarQuadratic
