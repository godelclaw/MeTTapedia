/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.LogConcave
import Mettapedia.ProbabilityTheory.ConditionalMoments

/-!
# Differential influence of normalized Gibbs conditionals

The field is a finite product of three-dimensional real Euclidean blocks.
The single-coordinate update integrates the actual density `exp(-H)` on
one ball and retains the exterior field. Its derivative contains the
covariance with the Hamiltonian score. Strong convexity and mixed-Hessian
bounds control this term under the same normalized conditional law.

The random-scan update preserves two derivatives. Its derivative budgets
iterate under a specified nonnegative influence majorant. Exact conditional
orthogonality also bounds the covariance decrement under the original
interacting law. These facts do not assume diagonal dominance, finite
interaction range, or a relation to a physical Haar law.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset MeasureTheory Set
open scoped Classical Topology ContDiff InnerProductSpace
namespace Mettapedia.ProbabilityTheory.GibbsInfluence
open LogConcave
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Block := EuclideanSpace ℝ (Fin 3)
abbrev Configuration (ι : Type*) := ι → Block

def fiberLaw (r : ℝ) (H : Configuration ι→ℝ) (i : ι) (b : Configuration ι) :
    Measure (({i} : Finset ι)→Block) :=
  (volume.restrict (Metric.ball 0 r)).tilted
    (fun x=>-H (freezeCoordinates {i} b x))

def project (r : ℝ) (H F : Configuration ι→ℝ) (i : ι) (b : Configuration ι) : ℝ :=
  ∫x,F (freezeCoordinates {i} b x) ∂fiberLaw r H i b

omit [Fintype ι] in
private lemma insert_singleton (i : ι) (w : ({i} : Finset ι)→Block) :
    insertCoordinates {i} w=Pi.single i (w ⟨i,mem_singleton_self i⟩) := by
  ext k
  by_cases h : k=i
  · subst k
    simp
  · simp [insertCoordinates_apply,h]

private lemma frozen_fderiv (F : Configuration ι→ℝ) (hF : ContDiff ℝ 2 F)
    (s : Finset ι) (b : Configuration ι) (x : s→Block) :
    fderiv ℝ (fun y=>F (freezeCoordinates s b y)) x=
      (fderiv ℝ F (freezeCoordinates s b x)).comp (insertCoordinates s) := by
  have hd := ((hF.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp x
    ((insertCoordinates (V:=Block) s).hasFDerivAt.add_const
      (fun i=>if i∈s then 0 else b i))).fderiv
  change fderiv ℝ (fun y=>F (freezeCoordinates s b y)) x=_ at hd
  exact hd

lemma fiberLaw_probability {r : ℝ} (hr : 0<r) (H : Configuration ι→ℝ)
    (hH : Continuous H) (i : ι) (b : Configuration ι) : IsProbabilityMeasure (fiberLaw r H i b) :=
  ball_tilted_probability _ hr (hH.comp (contDiff_freezeCoordinates {i} b (k:=2)).continuous).continuousOn

lemma fiber_variance_le {r c L : ℝ} (hr : 0<r) (hc : 0<c) (hL : 0≤L)
    (H F : Configuration ι→ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F)
    (hcurv : ∀x,‖x‖≤2*r→∀w,c*(∑k,‖w k‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (i : ι) (b : Configuration ι) (hb : ∀k∉({i} : Finset ι),‖b k‖≤2*r)
    (hgrad : ∀x,‖x‖≤2*r→∀v : Block,|fderiv ℝ F x (Pi.single i v)|≤L*‖v‖) :
    _root_.ProbabilityTheory.variance (fun x=>F (freezeCoordinates {i} b x))
      (fiberLaw r H i b)≤L^2/c := by
  have :=fiberLaw_probability hr H hH.continuous i b
  have hF' : ContDiff ℝ 2 (fun x : ({i} : Finset ι)→Block=>F (freezeCoordinates {i} b x)) :=
    hF.comp (contDiff_freezeCoordinates {i} b)
  have hg (x : ({i} : Finset ι)→Block) (hx : ‖x‖≤2*r) :
      (∑p : ({i} : Finset ι)×Fin 3,
        (fderiv ℝ (fun y=>F (freezeCoordinates {i} b y)) x (blockCoordinates (Pi.single p 1)))^2)≤L^2 := by
    have hn : ‖freezeCoordinates {i} b x‖≤2*r := norm_freezeCoordinates_le _ _ _ (by linarith only [hr])
      hx hb
    have hop : ‖fderiv ℝ (fun y=>F (freezeCoordinates {i} b y)) x‖≤L := by
      apply ContinuousLinearMap.opNorm_le_bound _ hL
      intro w
      rw [frozen_fderiv F hF,ContinuousLinearMap.comp_apply,insert_singleton]
      change |fderiv ℝ F (freezeCoordinates {i} b x)
        (Pi.single i (w ⟨i,mem_singleton_self i⟩))|≤L*‖w‖
      exact (hgrad _ hn _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm w _) hL)
    exact (sum_blockBasis_sq_le_opNorm_sq _).trans (pow_le_pow_left₀ (norm_nonneg _) hop 2)
  have hv:=euclideanBlock_fiber_variance_le_of_exterior_le hr (by linarith only [hr] : 2*r<3*r)
    H (fun x _=>hH.contDiffAt) hc hcurv {i} b hb
    (fun x=>F (freezeCoordinates {i} b x)) (fun _=>L^2) hF' contDiff_const hg
  change _root_.ProbabilityTheory.variance (fun x=>F (freezeCoordinates {i} b x))
    (fiberLaw r H i b)≤(∫_x,L^2 ∂fiberLaw r H i b)/c at hv
  simpa only [integral_const,probReal_univ,one_smul] using hv

lemma fiber_covariance_le {r c L M : ℝ} (hr : 0<r) (hc : 0<c) (hL : 0≤L) (hM : 0≤M)
    (H F G : Configuration ι→ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hcurv : ∀x,‖x‖≤2*r→∀w,c*(∑k,‖w k‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (i : ι) (b : Configuration ι) (hb : ∀k∉({i} : Finset ι),‖b k‖≤2*r)
    (hFgrad : ∀x,‖x‖≤2*r→∀v : Block,|fderiv ℝ F x (Pi.single i v)|≤L*‖v‖)
    (hGgrad : ∀x,‖x‖≤2*r→∀v : Block,|fderiv ℝ G x (Pi.single i v)|≤M*‖v‖) :
    |_root_.ProbabilityTheory.covariance (fun x=>F (freezeCoordinates {i} b x))
      (fun x=>G (freezeCoordinates {i} b x)) (fiberLaw r H i b)|≤L*M/c := by
  have :=fiberLaw_probability hr H hH.continuous i b
  have hFmem:=memLp_tilted_ball r (fun x=>-H (freezeCoordinates {i} b x)) _
    (hF.continuous.comp (contDiff_freezeCoordinates {i} b (k:=2)).continuous) 2
  have hGmem:=memLp_tilted_ball r (fun x=>-H (freezeCoordinates {i} b x)) _
    (hG.continuous.comp (contDiff_freezeCoordinates {i} b (k:=2)).continuous) 2
  have hs:=ConditionalMoments.covariance_sq_le_variance_mul (μ:=fiberLaw r H i b) hFmem hGmem
  have hvF:=fiber_variance_le hr hc hL H F hH hF hcurv i b hb hFgrad
  have hvG:=fiber_variance_le hr hc hM H G hH hG hcurv i b hb hGgrad
  have hp:=mul_le_mul hvF hvG (_root_.ProbabilityTheory.variance_nonneg _ _)
    (div_nonneg (sq_nonneg L) hc.le)
  have hn : 0≤L*M/c:=by positivity
  apply (sq_le_sq₀ (abs_nonneg _) hn).mp
  rw [sq_abs]
  apply hs.trans (hp.trans_eq _)
  field_simp


omit [Fintype ι] in
private lemma freeze_single_outside (i j : ι) (hij : j≠i) (v : Block) :
    freezeCoordinates {i} (Pi.single j v) 0=Pi.single j v := by
  ext k
  by_cases hki : k=i
  · subst k
    simp [freezeCoordinates_apply,Ne.symm hij]
  · simp [freezeCoordinates_apply,hki]

omit [Fintype ι] in
private lemma freeze_single_inside (i : ι) (v : Block) :
    freezeCoordinates {i} (Pi.single i v) 0=0 := by
  ext k
  by_cases hki : k=i
  · subst k
    simp
  · simp [freezeCoordinates_apply,hki]

lemma contDiff_project {r : ℝ} (hr : 0<r) (H F : Configuration ι→ℝ)
    (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (i : ι) :
    ContDiff ℝ 2 (project r H F i) := by
  rw [contDiff_iff_contDiffAt]
  intro b
  have h:=smooth_frozen_tilted_marked_ball_of_local (R:=max r ‖b‖+1) (B:=‖b‖) hr
    (by linarith : max r ‖b‖<max r ‖b‖+1) H F (fun _ _=>hH.contDiffAt) hF
    {i} b (fun k _=>norm_le_pi_norm b k)
  exact h.1

omit [DecidableEq ι] in
private lemma fderiv_direction (H : Configuration ι→ℝ) (hH : ContDiff ℝ 3 H) (w x u : Configuration ι) :
    fderiv ℝ (fun y=>fderiv ℝ H y w) x u=fderiv ℝ (fderiv ℝ H) x u w := by
  have hD : ContDiff ℝ 2 (fderiv ℝ H) := hH.fderiv_right (by norm_num)
  rw [fderiv_clm_apply (hD.differentiable (by norm_num)).differentiableAt (differentiableAt_const _) ]
  simp

lemma project_derivative_outside {r : ℝ} (hr : 0<r) (H F : Configuration ι→ℝ)
    (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F)
    (i j : ι) (hij : j≠i) (b : Configuration ι)
    (hb : ∀k∉({i} : Finset ι),‖b k‖≤2*r) (v : Block) :
    fderiv ℝ (project r H F i) b (Pi.single j v)=
      (∫x,fderiv ℝ F (freezeCoordinates {i} b x) (Pi.single j v) ∂fiberLaw r H i b)-
      _root_.ProbabilityTheory.covariance (fun x=>F (freezeCoordinates {i} b x))
        (fun x=>fderiv ℝ H (freezeCoordinates {i} b x) (Pi.single j v)) (fiberLaw r H i b) := by
  have he:= (smooth_frozen_tilted_marked_ball_of_local (R:=3*r) (B:=2*r) hr
    (by rw [max_eq_right (by linarith : r≤2*r)];linarith) H F
    (fun _ _=>hH.contDiffAt) hF {i} b hb).2 (Pi.single j v)
  simp only [freeze_single_outside i j hij v] at he
  change fderiv ℝ (project r H F i) b (Pi.single j v)=_ at he
  exact he

lemma project_derivative_inside {r : ℝ} (hr : 0<r) (H F : Configuration ι→ℝ)
    (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (i : ι) (b : Configuration ι)
    (hb : ∀k∉({i} : Finset ι),‖b k‖≤2*r) (v : Block) :
    fderiv ℝ (project r H F i) b (Pi.single i v)=0 := by
  have he:= (smooth_frozen_tilted_marked_ball_of_local (R:=3*r) (B:=2*r) hr
    (by rw [max_eq_right (by linarith : r≤2*r)];linarith) H F
    (fun _ _=>hH.contDiffAt) hF {i} b hb).2 (Pi.single i v)
  simp only [freeze_single_inside,map_zero,integral_zero] at he
  have hz : _root_.ProbabilityTheory.covariance (fun x=>F (freezeCoordinates {i} b x))
    (fun _=>0) (fiberLaw r H i b)=0 := _root_.ProbabilityTheory.covariance_zero_right
  change fderiv ℝ (project r H F i) b (Pi.single i v)=0-_
    at he
  dsimp only [fiberLaw] at hz
  rw [hz,sub_zero] at he
  exact he

/-- The normalized conditional mean inherits its actual Hessian influence.
The covariance is estimated under the same conditional Gibbs density. -/
theorem project_derivative_le {r c L M N : ℝ} (hr : 0<r) (hc : 0<c)
    (hL : 0≤L) (hM : 0≤M) (H F : Configuration ι→ℝ)
    (hH : ContDiff ℝ 3 H) (hF : ContDiff ℝ 2 F)
    (hcurv : ∀x,‖x‖≤2*r→∀w,c*(∑k,‖w k‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (i j : ι) (hij : j≠i) (b : Configuration ι)
    (hb : ∀k∉({i} : Finset ι),‖b k‖≤2*r)
    (hFi : ∀x,‖x‖≤2*r→∀v : Block,|fderiv ℝ F x (Pi.single i v)|≤L*‖v‖)
    (hFj : ∀x,‖x‖≤2*r→∀v : Block,|fderiv ℝ F x (Pi.single j v)|≤N*‖v‖)
    (hHess : ∀x,‖x‖≤2*r→∀u v : Block,
      |fderiv ℝ (fderiv ℝ H) x (Pi.single i u) (Pi.single j v)|≤M*‖u‖*‖v‖)
    (v : Block) :
    |fderiv ℝ (project r H F i) b (Pi.single j v)|≤(N+L*M/c)*‖v‖ := by
  have hH2 : ContDiff ℝ 2 H:=hH.of_le (by norm_num)
  have :=fiberLaw_probability hr H hH.continuous i b
  let G : Configuration ι→ℝ:=fun x=>fderiv ℝ H x (Pi.single j v)
  have hG : ContDiff ℝ 2 G:=(hH.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hGgrad (x : Configuration ι) (hx : ‖x‖≤2*r) (u : Block) :
      |fderiv ℝ G x (Pi.single i u)|≤(M*‖v‖)*‖u‖ := by
    rw [show G=(fun x=>fderiv ℝ H x (Pi.single j v)) from rfl,fderiv_direction H hH]
    exact (hHess x hx u v).trans_eq (by ring)
  have hcov:=fiber_covariance_le hr hc hL (mul_nonneg hM (norm_nonneg v)) H F G hH2 hF hG
    hcurv i b hb hFi hGgrad
  have hcont : Continuous (fun x : ({i} : Finset ι)→Block=>
      fderiv ℝ F (freezeCoordinates {i} b x) (Pi.single j v)) :=
    ((hF.continuous_fderiv (by norm_num)).comp
      (contDiff_freezeCoordinates {i} b (k:=2)).continuous).clm_apply continuous_const
  have hi : Integrable (fun x : ({i} : Finset ι)→Block=>
      fderiv ℝ F (freezeCoordinates {i} b x) (Pi.single j v)) (fiberLaw r H i b) :=
    (memLp_tilted_ball r (fun x=>-H (freezeCoordinates {i} b x)) _ hcont 1).integrable le_rfl
  have hmean : |∫x,fderiv ℝ F (freezeCoordinates {i} b x) (Pi.single j v)
      ∂fiberLaw r H i b|≤N*‖v‖ := by
    apply le_trans (abs_integral_le_integral_abs) _
    have ha : ∀ᵐx ∂fiberLaw r H i b,
        |fderiv ℝ F (freezeCoordinates {i} b x) (Pi.single j v)|≤N*‖v‖ := by
      filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
        (ae_restrict_mem measurableSet_ball)] with x hx
      have hn : ‖x‖≤2*r := by
        have hh : ‖x‖<r:=by simpa only [Metric.mem_ball,dist_zero_right] using hx
        linarith only [hh,hr]
      exact hFj _ (norm_freezeCoordinates_le _ _ _ (by linarith only [hr]) hn hb) v
    calc
      _≤∫_x,N*‖v‖ ∂fiberLaw r H i b:=integral_mono_ae hi.abs (integrable_const _) ha
      _=_:=by simp
  rw [project_derivative_outside hr H F hH2 hF i j hij b hb v]
  apply (abs_sub _ _).trans ((add_le_add hmean hcov).trans_eq _)
  ring

def law (r : ℝ) (H : Configuration ι→ℝ) : Measure (Configuration ι) :=
  (volume.restrict (Metric.ball 0 r)).tilted (fun x=>-H x)

omit [DecidableEq ι] in
lemma law_probability {r : ℝ} (hr : 0<r) (H : Configuration ι→ℝ) (hH : Continuous H) :
    IsProbabilityMeasure (law r H) := ball_tilted_probability H hr hH.continuousOn

omit [DecidableEq ι] in
lemma memLp_law (r : ℝ) (H F : Configuration ι→ℝ) (hF : Continuous F) (p : ENNReal) :
    MemLp F p (law r H) := memLp_tilted_ball r (fun x=>-H x) F hF p

def Controls (r : ℝ) (F : Configuration ι→ℝ) (L : ι→ℝ) : Prop :=
  ∀x,‖x‖≤2*r→∀j v,|fderiv ℝ F x (Pi.single j v)|≤L j*‖v‖

def heatBath (r : ℝ) (H F : Configuration ι→ℝ) : Configuration ι→ℝ :=
  fun b=>(Fintype.card ι : ℝ)⁻¹*∑i,project r H F i b

lemma contDiff_heatBath {r : ℝ} (hr : 0<r) (H F : Configuration ι→ℝ)
    (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 2 (heatBath r H F) :=
  contDiff_const.mul (ContDiff.sum (fun i _=>contDiff_project hr H F hH hF i))

def update (c : ℝ) (M : ι→ι→ℝ) (L : ι→ℝ) (j : ι) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹*∑i,if i=j then 0 else L j+L i*M i j/c

lemma heatBath_controls {r c : ℝ} (hr : 0<r) (hc : 0<c)
    (H F : Configuration ι→ℝ) (hH : ContDiff ℝ 3 H) (hF : ContDiff ℝ 2 F)
    (hcurv : ∀x,‖x‖≤2*r→∀w,c*(∑k,‖w k‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (M : ι→ι→ℝ) (hM : ∀i j,0≤M i j)
    (hHess : ∀i j,i≠j→∀x,‖x‖≤2*r→∀u v : Block,
      |fderiv ℝ (fderiv ℝ H) x (Pi.single i u) (Pi.single j v)|≤M i j*‖u‖*‖v‖)
    (L : ι→ℝ) (hL : ∀i,0≤L i) (hFgrad : Controls r F L) :
    Controls r (heatBath r H F) (update c M L) := by
  intro b hb j v
  have hH2 : ContDiff ℝ 2 H:=hH.of_le (by norm_num)
  have hd : fderiv ℝ (heatBath r H F) b (Pi.single j v)=
      (Fintype.card ι : ℝ)⁻¹*∑i,fderiv ℝ (project r H F i) b (Pi.single j v) := by
    change fderiv ℝ (fun b=>(Fintype.card ι : ℝ)⁻¹*(∑i,project r H F i b)) b (Pi.single j v)=_
    rw [fderiv_const_mul]
    · rw [fderiv_fun_sum]
      · simp only [smul_apply,_root_.sum_apply,smul_eq_mul]
      · intro i _
        exact ((contDiff_project hr H F hH2 hF i).differentiable (by norm_num)).differentiableAt
    · exact ((ContDiff.sum (fun i _=>contDiff_project hr H F hH2 hF i)).differentiable (by norm_num)).differentiableAt
  rw [hd,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans
  have hi (i : ι) :
      |fderiv ℝ (project r H F i) b (Pi.single j v)|≤
        (if i=j then 0 else L j+L i*M i j/c)*‖v‖ := by
    have hbi (k : ι) (_ : k∉({i} : Finset ι)) : ‖b k‖≤2*r := (norm_le_pi_norm b k).trans hb
    by_cases hij : i=j
    · subst i
      simp only [ite_true,zero_mul,project_derivative_inside hr H F hH2 hF j b hbi v,abs_zero]
      exact le_rfl
    · rw [ite_eq_right hij]
      exact project_derivative_le hr hc (hL i) (hM i j) H F hH hF hcurv i j (Ne.symm hij) b hbi
        (fun x hx v=>hFgrad x hx i v) (fun x hx v=>hFgrad x hx j v) (hHess i j hij) v
  calc
    _≤(Fintype.card ι : ℝ)⁻¹*∑i,(if i=j then 0 else L j+L i*M i j/c)*‖v‖ :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun i _=>hi i)) (by positivity)
    _=update c M L j*‖v‖ := by rw [update,←sum_mul,mul_assoc]

lemma update_eq {c : ℝ} (M : ι→ι→ℝ) (hMdiag : ∀i,M i i=0) (L : ι→ℝ) (j : ι) :
    update c M L j=(Fintype.card ι : ℝ)⁻¹*
      (((Fintype.card ι : ℝ)-1)*L j+∑i,M i j/c*L i) := by
  unfold update
  congr 1
  have he (i : ι) : (if i=j then 0 else L j+L i*M i j/c)=
      (if i=j then 0 else L j)+M i j/c*L i := by
    by_cases hij : i=j
    · subst i
      simp [hMdiag]
    · rw [ite_eq_right hij,ite_eq_right hij]
      ring
  simp_rw [he]
  rw [sum_add_distrib]
  congr 1
  have he : (∑i : ι,if i=j then 0 else L j)=(∑i : ι,L j)-L j := by
    have ht (i : ι) : (if i=j then 0 else L j)=L j-(if i=j then L j else 0) := by
      split_ifs <;> ring
    simp_rw [ht]
    rw [sum_sub_distrib]
    simp
  rw [he]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  ring


lemma controls_mono {r : ℝ} (F : Configuration ι→ℝ) (L K : ι→ℝ)
    (hF : Controls r F L) (hLK : ∀i,L i≤K i) : Controls r F K := by
  intro x hx j v
  exact (hF x hx j v).trans (mul_le_mul_of_nonneg_right (hLK j) (norm_nonneg v))

lemma update_smul (c : ℝ) (M : ι→ι→ℝ) (L : ι→ℝ) (a : ℝ) :
    update c M (fun i=>a*L i)=fun j=>a*update c M L j := by
  funext j
  unfold update
  calc
    _=(Fintype.card ι : ℝ)⁻¹*(a*∑i,if i=j then 0 else L j+L i*M i j/c) := by
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      by_cases hij : i=j <;> simp only [hij,ite_true,ite_false] <;> ring
    _=_ := by ring

def relaxation (κ : ℝ) : ℝ:=
  (Fintype.card ι : ℝ)⁻¹*((Fintype.card ι : ℝ)-1+κ)

omit [DecidableEq ι] in
lemma relaxation_nonneg [Nonempty ι] {κ : ℝ} (hκ : 0≤κ) :
    0≤relaxation (ι:=ι) κ := by
  have hN : (1:ℝ)≤Fintype.card ι:=by exact_mod_cast Fintype.card_pos
  unfold relaxation
  positivity

omit [DecidableEq ι] in
lemma relaxation_lt_one [Nonempty ι] {κ : ℝ} (hκ : κ<1) :
    relaxation (ι:=ι) κ<1 := by
  have hN : (0:ℝ)<Fintype.card ι:=by exact_mod_cast Fintype.card_pos
  unfold relaxation
  rw [inv_mul_eq_div,div_lt_one hN]
  linarith

lemma update_le_relaxation (c : ℝ) (M : ι→ι→ℝ) (hMdiag : ∀i,M i i=0)
    (L : ι→ℝ) (κ : ℝ) (hML : ∀j,∑i,M i j/c*L i≤κ*L j) :
    ∀j,update c M L j≤relaxation (ι:=ι) κ*L j := by
  intro j
  rw [update_eq M hMdiag L j,relaxation]
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hML j)) (by positivity)).trans_eq
  ring

lemma contDiff_heatBath_iterate {r : ℝ} (hr : 0<r) (H F : Configuration ι→ℝ)
    (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (k : ℕ) :
    ContDiff ℝ 2 ((heatBath r H)^[k] F) := by
  induction k with
  | zero=>exact hF
  | succ k ih=>
    rw [Function.iterate_succ_apply']
    exact contDiff_heatBath hr H _ hH ih

lemma heatBath_iterate_controls {r c : ℝ} (hr : 0<r) (hc : 0<c)
    (H F : Configuration ι→ℝ) (hH : ContDiff ℝ 3 H) (hF : ContDiff ℝ 2 F)
    (hcurv : ∀x,‖x‖≤2*r→∀w,c*(∑k,‖w k‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (M : ι→ι→ℝ) (hM : ∀i j,0≤M i j) (hMdiag : ∀i,M i i=0)
    (hHess : ∀i j,i≠j→∀x,‖x‖≤2*r→∀u v : Block,
      |fderiv ℝ (fderiv ℝ H) x (Pi.single i u) (Pi.single j v)|≤M i j*‖u‖*‖v‖)
    (L : ι→ℝ) (hL : ∀i,0≤L i) (hFgrad : Controls r F L)
    {κ : ℝ} (hκ : 0≤relaxation (ι:=ι) κ)
    (hML : ∀j,∑i,M i j/c*L i≤κ*L j) (k : ℕ) :
    Controls r ((heatBath r H)^[k] F) (fun j=>relaxation (ι:=ι) κ^k*L j) := by
  induction k with
  | zero=>simpa using hFgrad
  | succ k ih=>
    rw [Function.iterate_succ_apply']
    have hf:=contDiff_heatBath_iterate hr H F (hH.of_le (by norm_num)) hF k
    have h:=heatBath_controls hr hc H _ hH hf hcurv M hM hHess
      (fun j=>relaxation (ι:=ι) κ^k*L j) (fun j=>mul_nonneg (pow_nonneg hκ k) (hL j)) ih
    apply controls_mono _ _ _ h
    intro j
    rw [update_smul]
    apply (mul_le_mul_of_nonneg_left (update_le_relaxation c M hMdiag L κ hML j)
      (pow_nonneg hκ k)).trans_eq
    rw [pow_succ]
    ring


open _root_.ProbabilityTheory ConditionalMoments

abbrev outside (i : ι) : MeasurableSpace (Configuration ι) :=
  MeasurableSpace.comap (fun b : Configuration ι=>fun k : {k : ι // k∉({i} : Finset ι)}=>b k) inferInstance

omit [Fintype ι] [DecidableEq ι] in
lemma outside_le (i : ι) : outside i≤(inferInstance : MeasurableSpace (Configuration ι)) :=
  (show Measurable (fun b : Configuration ι=>fun k : {k : ι // k∉({i} : Finset ι)}=>b k) by fun_prop).comap_le

lemma project_condExp {r : ℝ} (hr : 0<r) (H F : Configuration ι→ℝ)
    (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (i : ι) :
    project r H F i=ᵐ[law r H] (law r H)[F | outside i] :=
  euclideanBlock_integral_fiber_ae_condExp hr H F hH hF {i}

lemma project_covariance {r : ℝ} (hr : 0<r) (H F G : Configuration ι→ℝ)
    (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (i : ι) :
    covariance (project r H F i) G (law r H)=
      covariance (project r H F i) (project r H G i) (law r H) := by
  have :=law_probability hr H hH.continuous
  calc
    _=covariance ((law r H)[F | outside i]) G (law r H) :=
      covariance_congr_ae _ _ _ _ (project_condExp hr H F hH hF i) (Filter.EventuallyEq.refl _ _)
    _=covariance ((law r H)[F | outside i]) ((law r H)[G | outside i]) (law r H) :=
      covariance_condExp_eq (outside_le i) F G (memLp_law r H F hF.continuous 2)
        (memLp_law r H G hG.continuous 2)
    _=_ := covariance_congr_ae _ _ _ _ (project_condExp hr H F hH hF i).symm
      (project_condExp hr H G hH hG i).symm

lemma covariance_decrement {r : ℝ} (hr : 0<r) (H F G : Configuration ι→ℝ)
    (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (i : ι) :
    covariance F G (law r H)-covariance (project r H F i) G (law r H)=
      covariance (F-project r H F i) (G-project r H G i) (law r H) := by
  have :=law_probability hr H hH.continuous
  rw [covariance_sub_sub (memLp_law r H F hF.continuous 2)
    (memLp_law r H _ (contDiff_project hr H F hH hF i).continuous 2)
    (memLp_law r H G hG.continuous 2)
    (memLp_law r H _ (contDiff_project hr H G hH hG i).continuous 2),
    project_covariance hr H F G hH hF hG i,
    covariance_comm F (project r H G i),project_covariance hr H G F hH hG hF i,
    covariance_comm (project r H G i) (project r H F i)]
  ring

lemma residual_variance_le {r c L : ℝ} (hr : 0<r) (hc : 0<c) (hL : 0≤L)
    (H F : Configuration ι→ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F)
    (hcurv : ∀x,‖x‖≤2*r→∀w,c*(∑k,‖w k‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (i : ι)
    (hgrad : ∀x,‖x‖≤2*r→∀v : Block,|fderiv ℝ F x (Pi.single i v)|≤L*‖v‖) :
    variance (F-project r H F i) (law r H)≤L^2/c := by
  have :=law_probability hr H hH.continuous
  have he:=euclideanBlock_integral_variance_fiber hr H F hH hF {i}
  change (∫b,variance (fun x=>F (freezeCoordinates {i} b x)) (fiberLaw r H i b)
    ∂law r H)=variance (F-project r H F i) (law r H) at he
  rw [←he]
  have hi : Integrable (fun b=>variance (fun x=>F (freezeCoordinates {i} b x))
      (fiberLaw r H i b)) (law r H) :=
    (memLp_law r H _ (contDiff_two_variance_frozen hr H F hH hF {i}).continuous 1).integrable le_rfl
  have ha : ∀ᵐb ∂law r H,
      variance (fun x=>F (freezeCoordinates {i} b x)) (fiberLaw r H i b)≤L^2/c := by
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_ball)] with b hb
    have hn : ‖b‖≤2*r := by
      have hh : ‖b‖<r:=by simpa only [Metric.mem_ball,dist_zero_right] using hb
      linarith only [hh,hr]
    exact fiber_variance_le hr hc hL H F hH hF hcurv i b
      (fun k _=>(norm_le_pi_norm b k).trans hn) hgrad
  have h:=integral_mono_ae hi (integrable_const (L^2/c)) ha
  simpa only [integral_const,probReal_univ,one_smul] using h

lemma covariance_decrement_le {r c L K : ℝ} (hr : 0<r) (hc : 0<c) (hL : 0≤L) (hK : 0≤K)
    (H F G : Configuration ι→ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hcurv : ∀x,‖x‖≤2*r→∀w,c*(∑k,‖w k‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (i : ι)
    (hFgrad : ∀x,‖x‖≤2*r→∀v : Block,|fderiv ℝ F x (Pi.single i v)|≤L*‖v‖)
    (hGgrad : ∀x,‖x‖≤2*r→∀v : Block,|fderiv ℝ G x (Pi.single i v)|≤K*‖v‖) :
    |covariance F G (law r H)-covariance (project r H F i) G (law r H)|≤L*K/c := by
  have :=law_probability hr H hH.continuous
  rw [covariance_decrement hr H F G hH hF hG i]
  have hs:=covariance_sq_le_variance_mul
    ((memLp_law r H F hF.continuous 2).sub
      (memLp_law r H _ (contDiff_project hr H F hH hF i).continuous 2))
    ((memLp_law r H G hG.continuous 2).sub
      (memLp_law r H _ (contDiff_project hr H G hH hG i).continuous 2))
  have hvF:=residual_variance_le hr hc hL H F hH hF hcurv i hFgrad
  have hvG:=residual_variance_le hr hc hK H G hH hG hcurv i hGgrad
  have hp:=mul_le_mul hvF hvG (variance_nonneg _ _) (div_nonneg (sq_nonneg L) hc.le)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤L*K/c)).mp
  rw [sq_abs]
  apply hs.trans (hp.trans_eq _)
  field_simp

lemma derivative_sq_le_budget {r : ℝ} (F : Configuration ι→ℝ) (L : ι→ℝ) (hL : ∀i,0≤L i)
    (hF : Controls r F L) (x : Configuration ι) (hx : ‖x‖≤2*r) (w : Configuration ι) :
    (fderiv ℝ F x w)^2≤(∑i,L i^2)*(∑i,‖w i‖^2) := by
  have hd : fderiv ℝ F x w=∑i,fderiv ℝ F x (Pi.single i (w i)) := by
    rw [←map_sum,Finset.univ_sum_single]
  have hn : |fderiv ℝ F x w|≤∑i,L i*‖w i‖ := by
    rw [hd]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _=>hF x hx i (w i)))
  have hsq:=(sq_le_sq₀ (abs_nonneg _) (sum_nonneg (fun i _=>mul_nonneg (hL i) (norm_nonneg _)))).mpr hn
  rw [sq_abs] at hsq
  exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ L (fun i=>‖w i‖))

lemma variance_le_budget {r c : ℝ} (hr : 0<r) (hc : 0<c)
    (H F : Configuration ι→ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F)
    (hcurv : ∀x,‖x‖≤2*r→∀w,c*(∑k,‖w k‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (L : ι→ℝ) (hL : ∀i,0≤L i) (hFgrad : Controls r F L) :
    variance F (law r H)≤(∑i,L i^2)/c := by
  have :=law_probability hr H hH.continuous
  have hgrad (x : Configuration ι) (hx : ‖x‖≤2*r) :
      (∑p : ι×Fin 3,(fderiv ℝ F x (blockCoordinates (Pi.single p 1)))^2)≤∑i,L i^2 :=
    sum_blockBasis_sq_le_of_apply_sq_le _ (sum_nonneg (fun i _=>sq_nonneg _))
      (derivative_sq_le_budget F L hL hFgrad x hx)
  have h:=euclideanBlock_variance_le hr (by linarith only [hr] : 2*r<3*r)
    H F (fun _=>∑i,L i^2) (fun _ _=>hH.contDiffAt) hF contDiff_const hc hcurv hgrad
  change variance F (law r H)≤(∫_x,∑i,L i^2 ∂law r H)/c at h
  simpa only [integral_const,probReal_univ,one_smul] using h


lemma covariance_heatBath_decrement_le [Nonempty ι] {r c : ℝ} (hr : 0<r) (hc : 0<c)
    (H F G : Configuration ι→ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hcurv : ∀x,‖x‖≤2*r→∀w,c*(∑k,‖w k‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (L K : ι→ℝ) (hL : ∀i,0≤L i) (hK : ∀i,0≤K i)
    (hFgrad : Controls r F L) (hGgrad : Controls r G K) :
    |covariance F G (law r H)-covariance (heatBath r H F) G (law r H)|≤
      (Fintype.card ι : ℝ)⁻¹*(∑i,L i*K i)/c := by
  have :=law_probability hr H hH.continuous
  have hN : (Fintype.card ι : ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  have he : covariance F G (law r H)-covariance (heatBath r H F) G (law r H)=
      (Fintype.card ι : ℝ)⁻¹*∑i,(covariance F G (law r H)-covariance (project r H F i) G (law r H)) := by
    change covariance F G (law r H)-covariance
      (fun b=>(Fintype.card ι : ℝ)⁻¹*(∑i,project r H F i b)) G (law r H)=_
    rw [covariance_const_mul_left,covariance_fun_sum_left
      (fun i=>memLp_law r H _ (contDiff_project hr H F hH hF i).continuous 2)
      (memLp_law r H G hG.continuous 2),sum_sub_distrib]
    simp only [sum_const,card_univ,nsmul_eq_mul]
    field_simp
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0≤(Fintype.card ι : ℝ)⁻¹)]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans
  calc
    _≤(Fintype.card ι : ℝ)⁻¹*∑i,L i*K i/c := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro i _
      exact covariance_decrement_le hr hc (hL i) (hK i) H F G hH hF hG hcurv i
        (fun x hx v=>hFgrad x hx i v) (fun x hx v=>hGgrad x hx i v)
    _=_ := by rw [←sum_div,mul_div_assoc]


end Mettapedia.ProbabilityTheory.GibbsInfluence
