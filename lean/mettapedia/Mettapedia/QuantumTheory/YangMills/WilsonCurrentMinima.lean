/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentForces
import Mettapedia.Analysis.ParametricMinimum

/-!
# Source-dependent minima of the regular generated Wilson law

The potential is the actual next conditional Hamiltonian, with the first
regular generated prior, normalized kernel and logarithmic Haar factor.
Minima are taken on one unchanged compact product chart. They need not be
interior: constrained first-order inequalities suffice.

The source perturbation has a squared gradient bounded by its physical
energy. Combined with the current conditional reserve, this controls the
total squared displacement of the minimizing field by the number of
selected plaquettes, independently of the ambient volume. The exact
source-dependent minimum cost is retained.

Writing lambda=`WilsonCurvedReserve.conditionalRate`, m(t)=min H_t and
b_t for any minimizing field, the explicit bounds are

  mass(b_u-b_t) <= (1536/lambda^2)*(u-t)^2*card(T),
  0 <= m(t)-m(u)-(u-t)*beta*F_T(b_t)
    <= (96*beta/lambda)*(u-t)^2*F_T(b_t).

The second bound requires u in the fresh source interval; the first
requires t in that interval. For 0<=u<=lambda/38592, t=0 gives

  u*beta*F_T(b_0) <= m(0)-m(u) <= (403/402)*u*beta*F_T(b_0).

All constants precede volume, retained field and chosen source. The chart
radius obeys 0<=r<=p/sqrt(beta), and the curved-reserve threshold and all
first-prior hypotheses are retained. No extra enclosing box is needed for
these deterministic estimates. The factor 403/402 bounds one source
insertion; it is not multiplied along an integration chain.

This does not locate the unsourced minimum near the reference lift, prove
spatial decay of the displacement, pay an uncentered source expectation,
or reconstruct the full-Haar law. All inherited regular-chart hypotheses
remain explicit.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Finset MeasureTheory Set Filter
open scoped Classical Quaternion InnerProductSpace Topology ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurrentMinima
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted SU2WilsonAveragedSmallFieldHessian
open WilsonRegularCovariance WilsonRegularCurrent WilsonCurrentSources
open WilsonCurvedReserve (conditionalRate conditionalRate_pos thermalThreshold)
open WilsonConditionalSources (selectedEnergy contDiff_selectedEnergy)
open WilsonConditionalSourceVariance (selectedEnergy_nonneg selectedEnergy_gradient_square)
open Mettapedia.ProbabilityTheory LocalConvexity
open WilsonCurrentForces (source_fderiv)

private lemma min_direction_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E→ℝ) {K : Set E} (hK : Convex ℝ K) {b c : E}
    (hb : b∈K) (hc : c∈K) (hmin : IsMinOn H K b) (hH : DifferentiableAt ℝ H b) :
    0≤fderiv ℝ H b (c-b) := by
  exact hmin.localize.hasFDerivWithinAt_nonneg hH.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset (hK.segment_subset hb hc))

private lemma segment_quadratic_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E→ℝ) (b A : E) (k : ℝ)
    (hH : ∀v∈Icc (0:ℝ) 1,ContDiffAt ℝ 2 H (b+v • A))
    (hcurv : ∀v∈Icc (0:ℝ) 1,k≤fderiv ℝ (fderiv ℝ H) (b+v • A) A A) :
    H b+fderiv ℝ H b A+k/2≤H (b+A) := by
  let q (v : ℝ):=fderiv ℝ H (b+v • A) A-k*v
  have hd (v : ℝ) : HasDerivAt (fun u : ℝ=>b+u • A) A v := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id v).smul_const A).const_add b
  have hq (v : ℝ) (hv : v∈Icc (0:ℝ) 1) :
      HasDerivAt q (fderiv ℝ (fderiv ℝ H) (b+v • A) A A-k) v := by
    have hc : ContDiffAt ℝ 1 (fderiv ℝ H) (b+v • A):=(hH v hv).fderiv_right (by norm_num)
    have hh:=(hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt v (hd v)
    have he:=hh.clm_apply (hasDerivAt_const v A)
    convert! he.sub ((hasDerivAt_id v).const_mul k) using 1
    simp [Function.comp_apply]
  have hqge (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : 0≤q v-q 0 := by
    have hh:=(convex_Icc (0:ℝ) 1).mul_sub_le_image_sub_of_le_deriv
      (fun x hx=>(hq x hx).continuousAt.continuousWithinAt)
      (fun x hx=>(hq x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (C:=0) (fun x hx=>by rw [(hq x (interior_subset hx)).deriv];linarith [hcurv x (interior_subset hx)])
      0 (by simp) v hv hv.1
    simpa only [zero_mul] using hh
  let g (v : ℝ):=H (b+v • A)-v*fderiv ℝ H b A-(k/2)*v^2
  have hg (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : HasDerivAt g (q v-q 0) v := by
    have hh:=((hH v hv).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt v (hd v)
    have hraw:=(hh.sub ((hasDerivAt_id v).mul_const (fderiv ℝ H b A))).sub
      (((hasDerivAt_id v).pow 2).const_mul (k/2))
    convert! hraw using 1
    simp [q]
    ring
  have hh:=(convex_Icc (0:ℝ) 1).mul_sub_le_image_sub_of_le_deriv
    (fun x hx=>(hg x hx).continuousAt.continuousWithinAt)
    (fun x hx=>(hg x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (C:=0) (fun x hx=>by rw [(hg x (interior_subset hx)).deriv];exact hqge x (interior_subset hx))
    0 (by simp) 1 (by simp) (by norm_num)
  simp only [g,zero_smul,one_smul,add_zero,mul_zero,sub_zero,one_mul,zero_pow (by decide : 2≠0),one_pow,mul_one] at hh
  linarith only [hh]

lemma selectedEnergy_le_card (n : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Tangent n) :
    selectedEnergy n V T B≤2*(T.card:ℝ) := by
  calc
    _≤∑_q∈T,(2:ℝ):=sum_le_sum (fun q _=>(SU2WilsonBlockIntegration.potential_bounds _).2)
    _=_:=by simp;ring

lemma selectedEnergy_gradient_card (n : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) :
    (fderiv ℝ (selectedEnergy n V T) B A)^2≤96*(T.card:ℝ)*mass A := by
  have h:=selectedEnergy_gradient_square n V T B A
  have hM : 0≤mass A:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hh:=mul_le_mul_of_nonneg_right (selectedEnergy_le_card n V T B)
    (show 0≤48*mass A by positivity)
  nlinarith only [h,hh]

/-- The physical source has a volume-independent counting-mass Lipschitz
bound, even away from a regular background. -/
lemma selectedEnergy_difference_square (n : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b c : Tangent n) :
    (selectedEnergy n V T c-selectedEnergy n V T b)^2≤96*(T.card:ℝ)*mass (c-b) := by
  let A:=c-b
  let f (v : ℝ):=selectedEnergy n V T (b+v • A)
  have hd (v : ℝ) : HasDerivAt f
      (fderiv ℝ (selectedEnergy n V T) (b+v • A) A) v := by
    exact ((contDiff_selectedEnergy n V T).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt v
      (by simpa only [id_eq,one_smul] using ((hasDerivAt_id v).smul_const A).const_add b)
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun v _=>(hd v).hasDerivWithinAt)
    (fun v _=>show ‖fderiv ℝ (selectedEnergy n V T) (b+v • A) A‖≤
      Real.sqrt (96*(T.card:ℝ)*mass A) from by
        rw [Real.norm_eq_abs]
        apply Real.le_sqrt_of_sq_le
        simpa only [sq_abs] using selectedEnergy_gradient_card n V T (b+v • A) A)
  have hec : b+A=c:=by dsimp only [A];abel
  simp only [f,zero_smul,one_smul,add_zero,hec,Real.norm_eq_abs] at hh
  have hsq:=(sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr hh
  rw [sq_abs,Real.sq_sqrt (by positivity [show 0≤mass A from sum_nonneg (fun _ _=>sq_nonneg _)])] at hsq
  exact hsq

/-- A minimizing field exists without an interior-minimum assumption. -/
theorem exists_minimum (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (s : ℝ) (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) {r : ℝ} (hr : 0≤r) (hr1 : r<1) :
    ∃b∈Metric.closedBall (0:Tangent n) r,
      IsMinOn (sourceHamiltonian R hn s V T t) (Metric.closedBall 0 r) b := by
  apply (isCompact_closedBall (0:Tangent n) r).exists_isMinOn
    ⟨0,by simpa using hr⟩
  intro X hX
  apply (sourceHamiltonian_smooth_at R hn s V hbase T t X ?_).continuousAt.continuousWithinAt
  exact (show ‖X‖≤r by simpa using hX).trans_lt hr1

/-- The source change moves a constrained minimum by a source-sized
amount in total squared coordinate mass. No volume factor is present. -/
theorem minimum_displacement {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {δ : ℝ} (hδ4 : 4≤δ) (hδ8 : δ≤8)
    (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hbext : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (T : Finset (Plaquette 4 (doubleIndex n))) {t u r : ℝ}
    (ht0 : 0≤t) (ht : t≤sourceRate) (_hr : 0≤r) (hrwindow : r≤p/Real.sqrt R.β)
    (b c : Tangent n) (hb : b∈Metric.closedBall 0 r) (hc : c∈Metric.closedBall 0 r)
    (hminb : IsMinOn (sourceHamiltonian R hn (δ*R.β) V T t) (Metric.closedBall 0 r) b)
    (hminc : IsMinOn (sourceHamiltonian R hn (δ*R.β) V T u) (Metric.closedBall 0 r) c) :
    mass (c-b)≤(1536/conditionalRate^2)*(u-t)^2*(T.card:ℝ) := by
  let H:=sourceHamiltonian R hn (δ*R.β) V T t
  let A:=c-b
  have hw:=thermal_window_le hp R hβ
  have hr1 : r<1:=hrwindow.trans_lt (hw.trans_lt (by norm_num))
  have hbn : ‖b‖≤r:=by simpa using hb
  have hcn : ‖c‖≤r:=by simpa using hc
  have hseg (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : ‖b+v • A‖≤r :=
    LogConcave.norm_affine_segment_le hbn hcn hv
  have hs (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : ContDiffAt ℝ 2 H (b+v • A) :=
    sourceHamiltonian_smooth_at R hn _ V hbase T t _ ((hseg v hv).trans_lt hr1)
  have hone (a : Tangent n) : scale (fun _ : RootIndex n=>(1:ℝ)) a=a := by
    ext i
    simp [scale]
  have hg:=weighted_gradient_lower_from H (fun _=>1) b A hs (fun v hv=>by
    simpa only [one_pow,hone,H,mass,SU2HaarLaplace.coordinateMass] using source_curvature_lower hp R hn hδ4 hδ8 V hbase
      hparam hreg hβ hcutoff hradius hbext T ht0 ht (b+v • A) A
      (fun i=>(norm_le_pi_norm _ i).trans ((hseg v hv).trans hrwindow)))
  have hec : b+A=c:=by dsimp only [A];abel
  simp only [one_pow,hone,hec] at hg
  have hgb:=min_direction_nonneg H (convex_closedBall _ _) hb hc hminb
    ((sourceHamiltonian_smooth_at R hn _ V hbase T t b (hbn.trans_lt hr1)).differentiableAt (by norm_num))
  have hgc:=min_direction_nonneg (sourceHamiltonian R hn (δ*R.β) V T u)
    (convex_closedBall _ _) hc hb hminc
    ((sourceHamiltonian_smooth_at R hn _ V hbase T u c (hcn.trans_lt hr1)).differentiableAt (by norm_num))
  have hneg : b-c= -A := by dsimp only [A];abel
  rw [hneg,map_neg] at hgc
  have he := source_fderiv R hn (δ*R.β) V hbase T t c A (hcn.trans_lt hr1)
  have he' := source_fderiv R hn (δ*R.β) V hbase T u c A (hcn.trans_lt hr1)
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  have hM : 0≤mass A:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hineq : (conditionalRate/4)*mass A≤(u-t)*fderiv ℝ (selectedEnergy n V T) c A := by
    apply (mul_le_mul_iff_right₀ hβ0).mp
    change _≤_ at hg
    change 0≤fderiv ℝ H b A at hgb
    dsimp only [H] at hg hgb
    nlinarith only [hg,hgb,hgc,he,he']
  have hsquare:=sq_le_sq₀ (mul_nonneg (div_nonneg conditionalRate_pos.le (by norm_num)) hM)
    ((mul_nonneg (div_nonneg conditionalRate_pos.le (by norm_num)) hM).trans hineq) |>.mpr hineq
  have hbound:=mul_le_mul_of_nonneg_left (selectedEnergy_gradient_card n V T c A) (sq_nonneg (u-t))
  by_cases hz : mass A=0
  · rw [hz]
    positivity [conditionalRate_pos]
  · have hm : 0<mass A:=lt_of_le_of_ne hM (Ne.symm hz)
    have hmul : conditionalRate^2*mass A≤1536*(u-t)^2*(T.card:ℝ) := by
      apply (mul_le_mul_iff_right₀ hm).mp
      nlinarith only [hsquare,hbound]
    have hh : mass A≤(1536*(u-t)^2*(T.card:ℝ))/conditionalRate^2 :=
      (le_div_iff₀ (sq_pos_of_pos conditionalRate_pos)).mpr (by nlinarith only [hmul])
    exact hh.trans_eq (by ring)

/-- The source value along constrained minima changes with a source-sized
Lipschitz constant. The source's classical value is not set to zero. -/
theorem minimum_source_change {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {δ : ℝ} (hδ4 : 4≤δ) (hδ8 : δ≤8)
    (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hbext : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (T : Finset (Plaquette 4 (doubleIndex n))) {t u r : ℝ}
    (ht0 : 0≤t) (ht : t≤sourceRate) (hr : 0≤r) (hrwindow : r≤p/Real.sqrt R.β)
    (b c : Tangent n) (hb : b∈Metric.closedBall 0 r) (hc : c∈Metric.closedBall 0 r)
    (hminb : IsMinOn (sourceHamiltonian R hn (δ*R.β) V T t) (Metric.closedBall 0 r) b)
    (hminc : IsMinOn (sourceHamiltonian R hn (δ*R.β) V T u) (Metric.closedBall 0 r) c) :
    |selectedEnergy n V T c-selectedEnergy n V T b|≤
      (384/conditionalRate)*|u-t| *(T.card:ℝ) := by
  have hm:=minimum_displacement hp R hn hδ4 hδ8 V hbase hparam hreg hβ hcutoff hradius hbext T ht0 ht hr hrwindow b c hb hc hminb hminc
  have hf:=selectedEnergy_difference_square n V T b c
  have hmul:=mul_le_mul_of_nonneg_left hm (show 0≤96*(T.card:ℝ) by positivity)
  have he : (96*(T.card:ℝ))*((1536/conditionalRate^2)*(u-t)^2*(T.card:ℝ))=
      ((384/conditionalRate)*|u-t| *(T.card:ℝ))^2 := by
    rw [mul_pow,mul_pow,sq_abs]
    ring
  rw [he] at hmul
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity [conditionalRate_pos])).mp
    (by simpa only [sq_abs] using hf.trans hmul)

/-- A quadratic source-sized error for the exact change of minimum,
retaining the linear physical source at the initial minimizing field. -/
theorem minimum_value_remainder {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {δ : ℝ} (hδ4 : 4≤δ) (hδ8 : δ≤8)
    (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hbext : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (T : Finset (Plaquette 4 (doubleIndex n))) {t u r : ℝ}
    (ht0 : 0≤t) (ht : t≤sourceRate) (hr : 0≤r) (hrwindow : r≤p/Real.sqrt R.β)
    (b c : Tangent n) (hb : b∈Metric.closedBall 0 r) (hc : c∈Metric.closedBall 0 r)
    (hminb : IsMinOn (sourceHamiltonian R hn (δ*R.β) V T t) (Metric.closedBall 0 r) b)
    (hminc : IsMinOn (sourceHamiltonian R hn (δ*R.β) V T u) (Metric.closedBall 0 r) c) :
    |sourceHamiltonian R hn (δ*R.β) V T u c-
        sourceHamiltonian R hn (δ*R.β) V T t b+
        (u-t)*R.β*selectedEnergy n V T b|≤
      (384*R.β/conditionalRate)*(u-t)^2*(T.card:ℝ) := by
  have hβ0 : 0≤R.β:=by linarith [R.coupling]
  have hf:=minimum_source_change hp R hn hδ4 hδ8 V hbase hparam hreg hβ hcutoff hradius hbext T ht0 ht hr hrwindow b c hb hc hminb hminc
  have hh:=Mettapedia.Analysis.ParametricMinimum.minimum_remainder_le
    (hamiltonian R hn (δ*R.β) V) (selectedEnergy n V T)
    (Metric.closedBall (0:Tangent n) r) b c (u*R.β) (t*R.β) hb hc hminb hminc
  have he : u*R.β-t*R.β=(u-t)*R.β:=by ring
  rw [he,abs_mul,abs_of_nonneg hβ0] at hh
  have hl:=mul_le_mul_of_nonneg_left hf (mul_nonneg (abs_nonneg (u-t)) hβ0)
  have he' : |u-t| *R.β*((384/conditionalRate)*|u-t| *(T.card:ℝ))=
      (384*R.β/conditionalRate)*(u-t)^2*(T.card:ℝ) := by
    calc
      _=(384*R.β/conditionalRate)*|u-t|^2*(T.card:ℝ):=by ring
      _=_:=by rw [sq_abs]
  exact hh.trans (hl.trans_eq he')

/-- The exact change of minimum has a relative error controlled by the
physical source at the initial minimum. This retains the classical cost
instead of paying it with the ambient volume or a bare plaquette count. -/
theorem minimum_value_remainder_energy {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {δ : ℝ} (hδ4 : 4≤δ) (hδ8 : δ≤8)
    (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hbext : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (T : Finset (Plaquette 4 (doubleIndex n))) {t u r : ℝ}
    (hu0 : 0≤u) (hu : u≤sourceRate) (_hr : 0≤r) (hrwindow : r≤p/Real.sqrt R.β)
    (b c : Tangent n) (hb : b∈Metric.closedBall 0 r) (hc : c∈Metric.closedBall 0 r)
    (hminb : IsMinOn (sourceHamiltonian R hn (δ*R.β) V T t) (Metric.closedBall 0 r) b)
    (hminc : IsMinOn (sourceHamiltonian R hn (δ*R.β) V T u) (Metric.closedBall 0 r) c) :
    0≤sourceHamiltonian R hn (δ*R.β) V T t b-
        sourceHamiltonian R hn (δ*R.β) V T u c-
        (u-t)*R.β*selectedEnergy n V T b ∧
    sourceHamiltonian R hn (δ*R.β) V T t b-
        sourceHamiltonian R hn (δ*R.β) V T u c-
        (u-t)*R.β*selectedEnergy n V T b≤
      (96*R.β/conditionalRate)*(u-t)^2*selectedEnergy n V T b := by
  let H:=sourceHamiltonian R hn (δ*R.β) V T u
  let A:=c-b
  let F:=selectedEnergy n V T b
  let x:=fderiv ℝ (selectedEnergy n V T) b A
  have hβ0 : 0<R.β:=by linarith [R.coupling]
  have hF : 0≤F:=selectedEnergy_nonneg n V T b
  have hM : 0≤mass A:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hw:=thermal_window_le hp R hβ
  have hr1 : r<1:=hrwindow.trans_lt (hw.trans_lt (by norm_num))
  have hbn : ‖b‖≤r:=by simpa using hb
  have hcn : ‖c‖≤r:=by simpa using hc
  have hseg (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : ‖b+v • A‖≤r :=
    LogConcave.norm_affine_segment_le hbn hcn hv
  have hl:=segment_quadratic_lower H b A ((conditionalRate/4*R.β)*mass A)
    (fun v hv=>sourceHamiltonian_smooth_at R hn _ V hbase T u _ ((hseg v hv).trans_lt hr1))
    (fun v hv=>by
      simpa only [H,mass,SU2HaarLaplace.coordinateMass] using source_curvature_lower hp R hn hδ4 hδ8 V hbase
        hparam hreg hβ hcutoff hradius hbext T hu0 hu (b+v • A) A
        (fun i=>(norm_le_pi_norm _ i).trans ((hseg v hv).trans hrwindow)))
  have hec : b+A=c:=by dsimp only [A];abel
  rw [hec] at hl
  have hstat:=min_direction_nonneg (sourceHamiltonian R hn (δ*R.β) V T t)
    (convex_closedBall _ _) hb hc hminb
    ((sourceHamiltonian_smooth_at R hn _ V hbase T t b (hbn.trans_lt hr1)).differentiableAt (by norm_num))
  have hd:=source_fderiv R hn (δ*R.β) V hbase T t b A (hbn.trans_lt hr1)
  have hd':=source_fderiv R hn (δ*R.β) V hbase T u b A (hbn.trans_lt hr1)
  have hsq:=selectedEnergy_gradient_square n V T b A
  let a:=conditionalRate/8*mass A
  let e:=96/conditionalRate*(u-t)^2*F
  have ha : 0≤a:=by dsimp only [a];positivity [conditionalRate_pos]
  have he : 0≤e:=by dsimp only [e];positivity [conditionalRate_pos]
  have hae : 4*a*e=48*(u-t)^2*F*mass A := by
    dsimp only [a,e]
    field_simp [conditionalRate_pos.ne']
    ring
  have hscaled:=mul_le_mul_of_nonneg_left hsq (sq_nonneg (u-t))
  have hy : (u-t)*x≤a+e := by
    apply le_of_sq_le_sq ?_ (add_nonneg ha he)
    dsimp only [x,F] at *
    nlinarith only [hscaled,hae,sq_nonneg (a-e)]
  have hpay:=mul_le_mul_of_nonneg_left hy hβ0.le
  have hmin : H c≤H b:=hminc hb
  dsimp only [H,sourceHamiltonian,A,F,x,a,e] at hl hd hd' hstat hpay hmin ⊢
  simp only [div_eq_mul_inv] at hl hpay ⊢
  constructor <;> nlinarith only [hl,hd,hd',hstat,hpay,hmin]

/-- On the fixed source interval the complete change of minimum costs at
most 403/402 times its linear physical source at the unsourced minimum.
This factor concerns one source insertion, not a per-scale transport. -/
theorem minimum_drop_calibrated {p : ℝ} (hp : 0≤p)
    (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) {δ : ℝ} (hδ4 : 4≤δ) (hδ8 : δ≤8)
    (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hparam : R.p≤p) (hreg : WilsonCovariantCommutator.Regular V (p/Real.sqrt R.β))
    (hβ : thermalThreshold p≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hbext : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (T : Finset (Plaquette 4 (doubleIndex n))) {u r : ℝ}
    (hu0 : 0≤u) (hu : u≤sourceRate) (hr : 0≤r) (hrwindow : r≤p/Real.sqrt R.β)
    (b c : Tangent n) (hb : b∈Metric.closedBall 0 r) (hc : c∈Metric.closedBall 0 r)
    (hminb : IsMinOn (sourceHamiltonian R hn (δ*R.β) V T 0) (Metric.closedBall 0 r) b)
    (hminc : IsMinOn (sourceHamiltonian R hn (δ*R.β) V T u) (Metric.closedBall 0 r) c) :
    u*R.β*selectedEnergy n V T b≤
      sourceHamiltonian R hn (δ*R.β) V T 0 b-sourceHamiltonian R hn (δ*R.β) V T u c ∧
    sourceHamiltonian R hn (δ*R.β) V T 0 b-sourceHamiltonian R hn (δ*R.β) V T u c≤
      (403/402:ℝ)*(u*R.β*selectedEnergy n V T b) := by
  have hh:=minimum_value_remainder_energy hp R hn hδ4 hδ8 V hbase hparam hreg hβ
    hcutoff hradius hbext T hu0 hu hr hrwindow b c hb hc hminb hminc
  simp only [sub_zero] at hh
  have hβ0 : 0≤R.β:=by linarith [R.coupling]
  have hF:=selectedEnergy_nonneg n V T b
  have hrate : 96*u/conditionalRate≤1/402 := by
    calc
      _≤96*sourceRate/conditionalRate:=div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu (by norm_num)) conditionalRate_pos.le
      _=_:=by unfold sourceRate;field_simp [conditionalRate_pos.ne'];norm_num
  have hpay:=mul_le_mul_of_nonneg_right hrate (mul_nonneg (mul_nonneg hu0 hβ0) hF)
  have he : (96*R.β/conditionalRate)*u^2*selectedEnergy n V T b=
      (96*u/conditionalRate)*(u*R.β*selectedEnergy n V T b) := by ring
  rw [he] at hh
  constructor <;> linarith only [hh.1,hh.2,hpay]

end Mettapedia.QuantumTheory.YangMills.WilsonCurrentMinima
