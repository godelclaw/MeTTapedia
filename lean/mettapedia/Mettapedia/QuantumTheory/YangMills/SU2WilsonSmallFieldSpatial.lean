/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField
import Mettapedia.ProbabilityTheory.FiniteWitnesses
import Mettapedia.QuantumTheory.YangMills.WilsonPinnedIntegral

/-!
# Spatial fluctuations of the nonlinear Wilson chart law

Eight-colour approximate tensorization yields an explicit heat-bath variance
contraction. The continuous representatives are the existing normalized
weighted projections. Their one-link conditional laws include the nonlinear
Wilson action and the Haar Jacobian, factor exactly within each colour, and
see only neighbouring exterior coordinates. Finite propagation and exact
conditional factorization eliminate the early covariance corrections.

Combining these identities with the plaquette variance and lattice growth
bounds gives a spatially weighted covariance sum, uniformly in volume, coupling
above the fixed threshold, and chart radius below the fixed positive radius.
The estimates apply both to the full product-ball chart and to frozen regions
with admissible exterior data. Boundary differentiation retains its direct
contact and covariance correction, with shifted means explicit in the budgets.
Separated changes of the integrated region also have an additive spatial
log-normalizer bound at zero exterior, uniform in the intermediate region.
The joint two-scale chart uses the same finite-range Gibbs proof with sixteen
colours and propagation range ten in original fine-lattice units. Its local
covariance estimate retains both Haar Jacobians and two distinct variance
budgets. These local estimates alone do not reconstruct covariance under the
unconditioned generated law.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open MeasureTheory Finset
open scoped Classical Topology BigOperators ContDiff
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField.Spatial
open SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonDyadicGeometry StrongCouplingCrossing
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.ConditionalMoments
open _root_.ProbabilityTheory

/-! ## Compact coordinates and exact conditional expectations -/

/-- The independent links, each in the same compact logarithmic chart. -/
abbrev CompactField (n : ℕ) (r : ℝ) := CoTreeLink n → Metric.closedBall (0 : Vector) r

/-- The actual nonlinear Wilson chart density, including the Haar Jacobian. -/
def compactWeight (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) :
    C(CompactField n r,ℝ) :=
  ⟨fun A => Real.exp (-hamiltonian n β 1 (closedBallPiInclusion r A)),by
    apply Real.continuous_exp.comp
    apply Continuous.neg
    apply continuous_iff_continuousAt.mpr
    intro A
    apply (contDiffAt_hamiltonian_identity n β (fun l =>
      ((norm_le_pi_norm _ l).trans (closedBallPiInclusion_norm_le hr.le A)).trans_lt hrπ)).continuousAt.comp
    exact (continuous_closedBallPiInclusion r).continuousAt⟩

lemma compactWeight_pos (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (A : CompactField n r) : 0<compactWeight n β hr hrπ A := Real.exp_pos _

/-- The compact product-coordinate presentation of the same interacting law. -/
def compactLaw (n : ℕ) (β r : ℝ) : Measure (CompactField n r) :=
  (Measure.pi (fun _ : CoTreeLink n => closedBallProbability (E := Vector) r)).tilted
    (fun A => -hamiltonian n β 1 (closedBallPiInclusion r A))

lemma compactLaw_probability (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) :
    IsProbabilityMeasure (compactLaw n β r) := by
  have := closedBallProbability_probability (E := Vector) hr
  exact isProbabilityMeasure_tilted
    (integrable_continuous _ (compactWeight n β hr hrπ))

lemma compactLaw_eq_normalizedLaw (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) :
    compactLaw n β r=WilsonBlockElimination.normalizedLaw
      (Measure.pi (fun _ : CoTreeLink n => closedBallProbability (E := Vector) r))
      (compactWeight n β hr hrπ) := rfl

/-- No approximation of the density is involved in using compact coordinates. -/
lemma measurePreserving_compactLaw (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi) :
    MeasurePreserving (closedBallPiInclusion (ι := CoTreeLink n) (V := Vector) r)
      (compactLaw n β r) (smallFieldLaw n β r) := by
  rw [smallFieldLaw_eq_tilted n β hr hrπ]
  exact measurePreserving_closedBallPiInclusion_tilted hr (hamiltonian n β 1)

/-- The already established normalized weighted integration map on one colour. -/
def compactColourProject (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (c : Fin 4 × ZMod 2) (F : C(CompactField n r,ℝ)) : C(CompactField n r,ℝ) := by
  have := closedBallProbability_probability (E := Vector) hr
  exact WilsonPinnedIntegral.weightedProject (closedBallProbability (E := Vector) r)
    (compactWeight n β hr hrπ) (compactWeight_pos n β hr hrπ) (colourClass n c)ᶜ F

/-- One random-scan update, using the exact weighted projections. -/
def compactHeatBath (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (F : C(CompactField n r,ℝ)) : C(CompactField n r,ℝ) :=
  (8 : ℝ)⁻¹ • ∑c : Fin 4 × ZMod 2,compactColourProject n β hr hrπ c F

lemma compactColourProject_ae_condExp (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (c : Fin 4 × ZMod 2) (F : C(CompactField n r,ℝ)) :
    (compactColourProject n β hr hrπ c F : CompactField n r → ℝ)=ᵐ[compactLaw n β r]
      MeasureTheory.condExp (MeasurableSpace.comap
        (fun b (l : ↥((colourClass n c)ᶜ)) => b l) inferInstance) (compactLaw n β r) F := by
  have := closedBallProbability_probability (E := Vector) hr
  have h := WilsonPinnedIntegral.weightedProject_ae_condExp_tilted
    (closedBallProbability (E := Vector) r) (compactWeight n β hr hrπ)
    (compactWeight_pos n β hr hrπ) (colourClass n c)ᶜ F
  dsimp only at h
  simpa only [compactColourProject,compactLaw,compactWeight,ContinuousMap.coe_mk,Real.log_exp] using h


/-- Outside-colour information in the compact coordinate presentation. -/
abbrev compactOutside (n : ℕ) (r : ℝ) (c : Fin 4 × ZMod 2) : MeasurableSpace (CompactField n r) :=
  MeasurableSpace.comap (fun b (l : {l // l∉colourClass n c}) => b l) inferInstance

lemma comap_colourOutside (n : ℕ) (r : ℝ) (c : Fin 4 × ZMod 2) :
    MeasurableSpace.comap (closedBallPiInclusion (ι := CoTreeLink n) (V := Vector) r)
      (colourOutside n c)=compactOutside n r c :=
  comap_closedBallPiInclusion_subtype r (fun l => l∉colourClass n c)

lemma compactColourProject_ae_condExp_outside (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (c : Fin 4 × ZMod 2) (F : C(CompactField n r,ℝ)) :
    (compactColourProject n β hr hrπ c F : CompactField n r → ℝ)=ᵐ[compactLaw n β r]
      MeasureTheory.condExp (compactOutside n r c) (compactLaw n β r) F := by
  have h := compactColourProject_ae_condExp n β hr hrπ c F
  have hs := comap_subtype_restrict_congr (E := Metric.closedBall (0 : Vector) r)
    (fun l : CoTreeLink n => l∈(colourClass n c)ᶜ)
    (fun l => l∉colourClass n c) (fun _ => by simp)
  rw [hs] at h
  exact h

/-- Approximate tensorization for the existing weighted projections, with
exactly the same constant as the original Wilson product-ball law. -/
theorem compactLaw_variance_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius) (hrπ : r<Real.pi)
    (F : C(CompactField n r,ℝ)) :
    variance F (compactLaw n β r)≤tensorizationConstant*
      (∑c : Fin 4 × ZMod 2,variance
        (F-compactColourProject n β hr hrπ c F : C(CompactField n r,ℝ)) (compactLaw n β r)) := by
  have := compactLaw_probability n β hr hrπ
  have := smallFieldLaw_probability n β hr hrπ.le
  have hF : MemLp F 2 (compactLaw n β r) :=
    MemLp.of_bound F.continuous.aestronglyMeasurable ‖F‖ (ae_of_all _ F.norm_coe_le_norm)
  have h := variance_contract_pullback (measurePreserving_compactLaw n β hr hrπ.le)
    (measurableEmbedding_closedBallPiInclusion r) (colourOutside n) (colourOutside_le n)
    tensorizationConstant (fun G hG => smallFieldLaw_approximate_tensorization n hβ hr hrr G hG)
    F F.continuous.measurable hF
  simp_rw [comap_colourOutside] at h
  have he (c : Fin 4 × ZMod 2) :
      variance ((F : CompactField n r → ℝ)-MeasureTheory.condExp (compactOutside n r c) (compactLaw n β r) F) (compactLaw n β r)=
        variance (F-compactColourProject n β hr hrπ c F : C(CompactField n r,ℝ)) (compactLaw n β r) := by
    apply variance_congr
    filter_upwards [compactColourProject_ae_condExp_outside n β hr hrπ c F] with A hA
    simp only [Pi.sub_apply,ContinuousMap.sub_apply,hA]
  simpa only [he] using h


lemma compactOutside_le (n : ℕ) (r : ℝ) (c : Fin 4 × ZMod 2) :
    compactOutside n r c≤(inferInstance : MeasurableSpace (CompactField n r)) :=
  (show Measurable (fun (b : CompactField n r) (l : {l // l∉colourClass n c}) => b l) by fun_prop).comap_le

lemma compactLaw_memLp (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (F : C(CompactField n r,ℝ)) (p : ENNReal) : MemLp F p (compactLaw n β r) := by
  have := compactLaw_probability n β hr hrπ
  exact MemLp.of_bound F.continuous.aestronglyMeasurable ‖F‖ (ae_of_all _ F.norm_coe_le_norm)

lemma compactHeatBath_ae_averageCondExp (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (F : C(CompactField n r,ℝ)) :
    (compactHeatBath n β hr hrπ F : CompactField n r → ℝ)=ᵐ[compactLaw n β r]
      averageCondExp (μ := compactLaw n β r) (compactOutside n r) F := by
  filter_upwards [ae_all_iff.mpr (fun c => compactColourProject_ae_condExp_outside n β hr hrπ c F)] with A hA
  simp only [compactHeatBath,ContinuousMap.smul_apply,ContinuousMap.sum_apply,smul_eq_mul,
    averageCondExp,Fintype.card_prod,Fintype.card_fin,ZMod.card,Nat.cast_mul,Nat.cast_ofNat,hA]
  norm_num

lemma integral_compactHeatBath (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (F : C(CompactField n r,ℝ)) :
    (∫A,compactHeatBath n β hr hrπ F A ∂compactLaw n β r)=∫A,F A ∂compactLaw n β r := by
  have := compactLaw_probability n β hr hrπ
  rw [integral_congr_ae (compactHeatBath_ae_averageCondExp n β hr hrπ F)]
  exact integral_averageCondExp _ (compactOutside_le n r) F

lemma integral_compactHeatBath_mul_comm (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (F G : C(CompactField n r,ℝ)) :
    (∫A,compactHeatBath n β hr hrπ F A*G A ∂compactLaw n β r)=
      ∫A,F A*compactHeatBath n β hr hrπ G A ∂compactLaw n β r := by
  have := compactLaw_probability n β hr hrπ
  have h1 := integral_congr_ae ((compactHeatBath_ae_averageCondExp n β hr hrπ F).mul
    (Filter.EventuallyEq.refl _ (G : CompactField n r → ℝ)))
  have h2 := integral_congr_ae ((Filter.EventuallyEq.refl _ (F : CompactField n r → ℝ)).mul
    (compactHeatBath_ae_averageCondExp n β hr hrπ G))
  simp only [Pi.mul_apply] at h1 h2
  rw [h1,h2]
  exact integral_averageCondExp_mul_comm _ (compactOutside_le n r) F G
    (compactLaw_memLp n β hr hrπ F 2) (compactLaw_memLp n β hr hrπ G 2)

lemma integral_compactHeatBath_mul_self_nonneg (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (F : C(CompactField n r,ℝ)) :
    0≤∫A,compactHeatBath n β hr hrπ F A*F A ∂compactLaw n β r := by
  have := compactLaw_probability n β hr hrπ
  have h := integral_congr_ae ((compactHeatBath_ae_averageCondExp n β hr hrπ F).mul
    (Filter.EventuallyEq.refl _ (F : CompactField n r → ℝ)))
  simp only [Pi.mul_apply] at h
  rw [h]
  exact integral_averageCondExp_mul_self_nonneg _ (compactOutside_le n r) F
    (compactLaw_memLp n β hr hrπ F 2)


theorem variance_compactHeatBath_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius) (hrπ : r<Real.pi)
    (F : C(CompactField n r,ℝ)) :
    variance (compactHeatBath n β hr hrπ F) (compactLaw n β r)≤
      Real.exp (-1/(8*tensorizationConstant))*variance F (compactLaw n β r) := by
  have := compactLaw_probability n β hr hrπ
  have := smallFieldLaw_probability n β hr hrπ.le
  have hF := compactLaw_memLp n β hr hrπ F 2
  have hAT := variance_contract_pullback (measurePreserving_compactLaw n β hr hrπ.le)
    (measurableEmbedding_closedBallPiInclusion r) (colourOutside n) (colourOutside_le n)
    tensorizationConstant (fun G hG => smallFieldLaw_approximate_tensorization n hβ hr hrr G hG)
    F F.continuous.measurable hF
  simp_rw [comap_colourOutside] at hAT
  rw [variance_congr (compactHeatBath_ae_averageCondExp n β hr hrπ F)]
  have h := variance_averageCondExp_le_exp (compactOutside n r) (compactOutside_le n r)
    F hF tensorizationConstant_pos hAT
  norm_num only [Fintype.card_prod,Fintype.card_fin,ZMod.card,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h

lemma variance_compactHeatBath_iterate_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius) (hrπ : r<Real.pi)
    (F : C(CompactField n r,ℝ)) (k : ℕ) :
    variance ((compactHeatBath n β hr hrπ)^[k] F) (compactLaw n β r)≤
      Real.exp (-1/(8*tensorizationConstant)*k)*variance F (compactLaw n β r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    apply (variance_compactHeatBath_le n hβ hr hrr hrπ _).trans
    apply (mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)).trans_eq
    rw [←mul_assoc,←Real.exp_add]
    congr 2
    simp only [Nat.cast_add,Nat.cast_one]
    ring


/-! ## Exact product laws on colour classes -/

/-- The trivial link in the chosen compact chart. -/
def compactZero {r : ℝ} (hr : 0≤r) : Metric.closedBall (0 : Vector) r :=
  ⟨0,by simpa using hr⟩

lemma closedBallPiInclusion_compactZero {ι : Type*} {r : ℝ} (hr : 0≤r) :
    closedBallPiInclusion (ι := ι) r (fun _ => compactZero hr)=0 := rfl

lemma closedBallPiInclusion_update_compactZero {ι : Type*} [DecidableEq ι]
    {r : ℝ} (hr : 0≤r) (j : ι) (v : Metric.closedBall (0 : Vector) r) :
    closedBallPiInclusion r (Function.update (fun _ : ι => compactZero hr) j v)=Pi.single j v.val := by
  funext i
  by_cases hi : i=j <;> simp [closedBallPiInclusion,Function.update,compactZero,hi]

/-- The one-link laws inside a colour update. Their potentials are the exact
nonlinear energy increments of the Wilson Hamiltonian with Haar term. -/
def compactColourLaw (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (c : Fin 4 × ZMod 2) (b : CompactField n r) (j : colourClass n c) :
    Measure (Metric.closedBall (0 : Vector) r) :=
  WilsonPinnedIntegral.singleCoordinateLaw (closedBallProbability (E := Vector) r)
    (compactWeight n β hr hrπ) (colourClass n c) (compactZero hr.le) b j

lemma compactColourLaw_probability (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (c : Fin 4 × ZMod 2) (b : CompactField n r) (j : colourClass n c) :
    IsProbabilityMeasure (compactColourLaw n β hr hrπ c b j) := by
  have := closedBallProbability_probability (E := Vector) hr
  exact WilsonPinnedIntegral.singleCoordinateLaw_probability _ _ (compactWeight_pos n β hr hrπ) _ _ b j

lemma compactColourLaw_eq (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (c : Fin 4 × ZMod 2) (b : CompactField n r) (j : colourClass n c) :
    compactColourLaw n β hr hrπ c b j=(closedBallProbability (E := Vector) r).tilted (fun v =>
      -(hamiltonian n β 1 (freezeCoordinates (colourClass n c) (closedBallPiInclusion r b) (Pi.single j v.val))-
        hamiltonian n β 1 (freezeCoordinates (colourClass n c) (closedBallPiInclusion r b) 0))) := by
  unfold compactColourLaw WilsonPinnedIntegral.singleCoordinateLaw
  simp only [compactWeight,ContinuousMap.coe_mk,Real.log_exp,closedBallPiInclusion_updateFinset,
    closedBallPiInclusion_compactZero,closedBallPiInclusion_update_compactZero]
  congr 1
  funext v
  ring

/-- The existing weighted update is the product of the actual colour laws. -/
theorem compactColourProject_eq_pi (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (c : Fin 4 × ZMod 2) (F : C(CompactField n r,ℝ)) (b : CompactField n r) :
    compactColourProject n β hr hrπ c F b=
      ∫A,F (Function.updateFinset b (colourClass n c) A) ∂Measure.pi (compactColourLaw n β hr hrπ c b) := by
  have := closedBallProbability_probability (E := Vector) hr
  apply WilsonPinnedIntegral.weightedProject_eq_pi_of_increment _ _
    (compactWeight_pos n β hr hrπ) (colourClass n c) (compactZero hr.le) F b
  intro A
  simp only [compactWeight,ContinuousMap.coe_mk,Real.log_exp,closedBallPiInclusion_updateFinset,
    closedBallPiInclusion_compactZero,closedBallPiInclusion_update_compactZero]
  have h := hamiltonian_colour_increment n β (colourClass n c) (closedBallPiInclusion r b) c
    (by intro l hl;exact (Finset.mem_filter.mp hl).2) hr.le hrπ
    (fun l _ => (norm_le_pi_norm _ l).trans (closedBallPiInclusion_norm_le hr.le b))
    (closedBallPiInclusion r A) (closedBallPiInclusion_norm_le hr.le A)
  have hs := congrArg Neg.neg h
  simp only [←Finset.sum_neg_distrib,neg_sub] at hs
  simpa only [neg_sub_neg,closedBallPiInclusion] using hs


/-- A one-link conditional law sees only the distance-one exterior. -/
theorem compactColourLaw_local (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (c : Fin 4 × ZMod 2) (b b' : CompactField n r) (j : colourClass n c)
    (hnear : ∀k : CoTreeLink n,dist j.val.val.val k.val.val≤1→b k=b' k) :
    compactColourLaw n β hr hrπ c b j=compactColourLaw n β hr hrπ c b' j := by
  rw [compactColourLaw_eq,compactColourLaw_eq]
  apply tilted_congr
  apply ae_of_all
  intro v
  let s := colourClass n c
  let B := freezeCoordinates s (closedBallPiInclusion r b) 0
  let B' := freezeCoordinates s (closedBallPiInclusion r b') 0
  have hn (a : CompactField n r) : ‖freezeCoordinates s (closedBallPiInclusion r a) 0‖≤r :=
    norm_freezeCoordinates_le s _ _ hr.le (by simpa using hr.le)
      (fun k _ => (norm_le_pi_norm _ k).trans (closedBallPiInclusion_norm_le hr.le a))
  have hv : ‖v.val‖≤r := by simpa only [Metric.mem_closedBall,dist_zero_right] using v.property
  have he := frozen_hamiltonian_increment_local n β {j.val} B B' hr hrπ
    (fun k _ => (norm_le_pi_norm _ k).trans (hn b))
    (fun k _ => (norm_le_pi_norm _ k).trans (hn b'))
    (by
      intro l hl k _ hdist
      have hl' : l=j.val := by simpa using hl
      subst l
      by_cases hk : k∈s
      · simp only [B,B',freezeCoordinates_apply,dite_eq_left hk,Pi.zero_apply]
      · simp only [B,B',freezeCoordinates_apply,dite_eq_right hk,closedBallPiInclusion]
        exact congrArg Subtype.val (hnear k hdist))
    (fun _ => v.val) (by simpa using hv)
  have hs1 (a : CompactField n r) :
      freezeCoordinates {j.val} (freezeCoordinates s (closedBallPiInclusion r a) 0) (fun _ => v.val)=
        freezeCoordinates s (closedBallPiInclusion r a) (Pi.single j v.val) := by
    convert! freezeCoordinates_singleton_freeze s (closedBallPiInclusion r a) j v.val using 1
  have hs0 (a : CompactField n r) :
      freezeCoordinates {j.val} (freezeCoordinates s (closedBallPiInclusion r a) 0) 0=
        freezeCoordinates s (closedBallPiInclusion r a) 0 := by
    convert! freezeCoordinates_singleton_freeze_zero s (closedBallPiInclusion r a) j using 1
  dsimp only [B,B'] at he
  rw [hs1 b,hs0 b,hs1 b',hs0 b'] at he
  exact congrArg Neg.neg he


/-! ## Locality and finite propagation -/

/-- One update only adds neighbours of coordinates already used by its mark. -/
theorem compactColourProject_dependsOn (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (c : Fin 4 × ZMod 2) (S T : Finset (CoTreeLink n))
    (hST : ∀j∈S,∀k : CoTreeLink n,dist j.val.val k.val.val≤1→k∈T)
    (F : C(CompactField n r,ℝ)) (hF : WilsonLocalResponse.DependsOn S F) :
    WilsonLocalResponse.DependsOn T (compactColourProject n β hr hrπ c F) := by
  intro b b' hbb'
  rw [compactColourProject_eq_pi,compactColourProject_eq_pi]
  let s := colourClass n c
  let U : Finset s := Finset.univ.filter (fun j : s => j.val∈S)
  let ν := compactColourLaw n β hr hrπ c b
  let ν' := compactColourLaw n β hr hrπ c b'
  have (j : s) : IsProbabilityMeasure (ν j) := compactColourLaw_probability n β hr hrπ c b j
  have (j : s) : IsProbabilityMeasure (ν' j) := compactColourLaw_probability n β hr hrπ c b' j
  have he (A : s → Metric.closedBall (0 : Vector) r) :
      F (Function.updateFinset b s A)=F (Function.updateFinset b' s A) := by
    apply hF
    intro i hi
    by_cases hs : i∈s
    · simp only [Function.updateFinset,dite_eq_left hs]
    · simp only [Function.updateFinset,dite_eq_right hs]
      exact hbb' i (hST i hi i (by simp))
  calc
    _ = ∫A,F (Function.updateFinset b' s A) ∂Measure.pi ν := integral_congr_ae (ae_of_all _ he)
    _ = _ := integral_pi_congr_of_dependsOn ν ν' (compactZero hr.le) U
      (by
        intro j hj
        apply compactColourLaw_local n β hr hrπ c b b' j
        intro k hk
        exact hbb' k (hST j.val (Finset.mem_filter.mp hj).2 k hk))
      (fun A => F (Function.updateFinset b' s A))
      ((F.continuous.comp (WilsonPinnedIntegral.continuous_updateFinset b' s)).measurable)
      (by simpa only [U] using WilsonPinnedIntegral.dependsOn_updateFinset s S b' F hF)

/-- The co-tree coordinates in an original fine-lattice metric ball. -/
def coTreeBall (n : ℕ) (R : ℝ) (l : Link 4 (doubleIndex n)) : Finset (CoTreeLink n) :=
  Finset.univ.filter (fun j => dist l j.val.val≤R)

@[simp] lemma mem_coTreeBall (n : ℕ) (R : ℝ) (l : Link 4 (doubleIndex n)) (j : CoTreeLink n) :
    j∈coTreeBall n R l ↔ dist l j.val.val≤R := by simp [coTreeBall]

theorem compactColourProject_ball (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (c : Fin 4 × ZMod 2) (R : ℝ) (l : Link 4 (doubleIndex n))
    (F : C(CompactField n r,ℝ)) (hF : WilsonLocalResponse.DependsOn (coTreeBall n R l) F) :
    WilsonLocalResponse.DependsOn (coTreeBall n (R+1) l) (compactColourProject n β hr hrπ c F) := by
  apply compactColourProject_dependsOn n β hr hrπ c (coTreeBall n R l) (coTreeBall n (R+1) l) _ F hF
  intro j hj k hk
  apply (mem_coTreeBall _ _ _ _).mpr
  exact (dist_triangle l j.val.val k.val.val).trans (add_le_add ((mem_coTreeBall _ _ _ _).mp hj) hk)

theorem compactHeatBath_ball (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (R : ℝ) (l : Link 4 (doubleIndex n))
    (F : C(CompactField n r,ℝ)) (hF : WilsonLocalResponse.DependsOn (coTreeBall n R l) F) :
    WilsonLocalResponse.DependsOn (coTreeBall n (R+1) l) (compactHeatBath n β hr hrπ F) := by
  intro b b' hbb'
  simp only [compactHeatBath,ContinuousMap.smul_apply,ContinuousMap.sum_apply,smul_eq_mul]
  apply congrArg (fun x : ℝ => (8 : ℝ)⁻¹*x)
  apply Finset.sum_congr rfl
  intro c _
  exact compactColourProject_ball n β hr hrπ c R l F hF b b' hbb'

/-- Exact finite propagation under any number of updates. -/
theorem compactHeatBath_iterate_ball (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (R : ℝ) (l : Link 4 (doubleIndex n))
    (F : C(CompactField n r,ℝ)) (hF : WilsonLocalResponse.DependsOn (coTreeBall n R l) F) (k : ℕ) :
    WilsonLocalResponse.DependsOn (coTreeBall n (R+k) l) ((compactHeatBath n β hr hrπ)^[k] F) := by
  induction k with
  | zero => simpa using hF
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := compactHeatBath_ball n β hr hrπ (R+k) l _ ih
    simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using h

/-- On a colour update, marks with disjoint original supports factor exactly. -/
theorem compactColourProject_mul_of_disjoint (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (c : Fin 4 × ZMod 2) (S T : Finset (CoTreeLink n)) (hST : Disjoint S T)
    (F G : C(CompactField n r,ℝ)) (hF : WilsonLocalResponse.DependsOn S F)
    (hG : WilsonLocalResponse.DependsOn T G) :
    compactColourProject n β hr hrπ c (F*G)=
      compactColourProject n β hr hrπ c F*compactColourProject n β hr hrπ c G := by
  ext b
  simp only [ContinuousMap.mul_apply]
  rw [compactColourProject_eq_pi,compactColourProject_eq_pi,compactColourProject_eq_pi]
  let s := colourClass n c
  let ν := compactColourLaw n β hr hrπ c b
  have (j : s) : IsProbabilityMeasure (ν j) := compactColourLaw_probability n β hr hrπ c b j
  let U : Finset s := Finset.univ.filter (fun j : s => j.val∈S)
  let V : Finset s := Finset.univ.filter (fun j : s => j.val∈T)
  have hUV : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    exact Finset.disjoint_left.mp hST (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2
  have hf := F.continuous.comp (WilsonPinnedIntegral.continuous_updateFinset b s)
  have hg := G.continuous.comp (WilsonPinnedIntegral.continuous_updateFinset b s)
  have h := indepFun_pi_of_dependsOn ν (compactZero hr.le) U V hUV _ _ hf.measurable hg.measurable
    (by simpa only [U,Function.comp_def] using WilsonPinnedIntegral.dependsOn_updateFinset s S b F hF)
    (by simpa only [V,Function.comp_def] using WilsonPinnedIntegral.dependsOn_updateFinset s T b G hG)
  exact h.integral_mul_eq_mul_integral hf.aestronglyMeasurable hg.aestronglyMeasurable


/-! ## Early covariance cancellation -/

/-- The exact covariance correction vanishes for marks with disjoint supports. -/
theorem covariance_compactColourProject_of_disjoint (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (c : Fin 4 × ZMod 2) (S T : Finset (CoTreeLink n)) (hST : Disjoint S T)
    (F G : C(CompactField n r,ℝ)) (hF : WilsonLocalResponse.DependsOn S F)
    (hG : WilsonLocalResponse.DependsOn T G) :
    covariance F G (compactLaw n β r)=covariance (compactColourProject n β hr hrπ c F) G (compactLaw n β r) := by
  have := compactLaw_probability n β hr hrπ
  have hF₂ := compactLaw_memLp n β hr hrπ F 2
  have hG₂ := compactLaw_memLp n β hr hrπ G 2
  have hfactor : MeasureTheory.condExp (compactOutside n r c) (compactLaw n β r) ((F : CompactField n r → ℝ)*(G : CompactField n r → ℝ))=ᵐ[compactLaw n β r]
      MeasureTheory.condExp (compactOutside n r c) (compactLaw n β r) F*
        MeasureTheory.condExp (compactOutside n r c) (compactLaw n β r) G := by
    filter_upwards [compactColourProject_ae_condExp_outside n β hr hrπ c (F*G),
      compactColourProject_ae_condExp_outside n β hr hrπ c F,
      compactColourProject_ae_condExp_outside n β hr hrπ c G] with b hfg hf hg
    have h := congrArg (fun H : C(CompactField n r,ℝ) => H b)
      (compactColourProject_mul_of_disjoint n β hr hrπ c S T hST F G hF hG)
    simp only [ContinuousMap.mul_apply] at h
    rw [hfg,hf,hg] at h
    exact h
  apply (covariance_eq_covariance_condExp_of_factorization (compactOutside_le n r c) F G hF₂ hG₂ hfactor).trans
  exact covariance_congr_ae _ _ _ _ (compactColourProject_ae_condExp_outside n β hr hrπ c F).symm (Filter.EventuallyEq.refl _ _)

lemma covariance_compactHeatBath_of_disjoint (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (S T : Finset (CoTreeLink n)) (hST : Disjoint S T)
    (F G : C(CompactField n r,ℝ)) (hF : WilsonLocalResponse.DependsOn S F)
    (hG : WilsonLocalResponse.DependsOn T G) :
    covariance F G (compactLaw n β r)=covariance (compactHeatBath n β hr hrπ F) G (compactLaw n β r) := by
  have := compactLaw_probability n β hr hrπ
  rw [covariance_congr_ae _ _ _ _ (compactHeatBath_ae_averageCondExp n β hr hrπ F) (Filter.EventuallyEq.refl _ _)]
  rw [covariance_averageCondExp (compactOutside n r) F G
    (compactLaw_memLp n β hr hrπ F 2) (compactLaw_memLp n β hr hrπ G 2)]
  have he (c : Fin 4 × ZMod 2) :
      covariance (MeasureTheory.condExp (compactOutside n r c) (compactLaw n β r) F) G (compactLaw n β r)=
        covariance F G (compactLaw n β r) := by
    rw [covariance_congr_ae _ _ _ _ (compactColourProject_ae_condExp_outside n β hr hrπ c F).symm (Filter.EventuallyEq.refl _ _)]
    exact (covariance_compactColourProject_of_disjoint n β hr hrπ c S T hST F G hF hG).symm
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,ZMod.card]
  norm_num
  ring

lemma coTreeBall_disjoint (n : ℕ) (R S : ℝ) (l k : Link 4 (doubleIndex n))
    (h : R+S<dist l k) : Disjoint (coTreeBall n R l) (coTreeBall n S k) := by
  apply Finset.disjoint_left.mpr
  intro j hj hk
  have hj' := (mem_coTreeBall n R l j).mp hj
  have hk' := (mem_coTreeBall n S k j).mp hk
  have ht := dist_triangle l j.val.val k
  rw [dist_comm j.val.val k] at ht
  linarith

/-- Until the propagated support meets the other mark, all early covariance
corrections vanish under the actual conditional laws. -/
theorem covariance_compactHeatBath_iterate_early (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (R S : ℝ) (l k : Link 4 (doubleIndex n))
    (F G : C(CompactField n r,ℝ)) (hF : WilsonLocalResponse.DependsOn (coTreeBall n R l) F)
    (hG : WilsonLocalResponse.DependsOn (coTreeBall n S k) G) (j : ℕ)
    (hsep : ∀i : ℕ,i<j→R+i+S<dist l k) :
    covariance F G (compactLaw n β r)=covariance ((compactHeatBath n β hr hrπ)^[j] F) G (compactLaw n β r) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    apply (ih (fun i hi => hsep i (Nat.lt_trans hi (Nat.lt_succ_self _)))).trans
    exact covariance_compactHeatBath_of_disjoint n β hr hrπ _ _
      (coTreeBall_disjoint n (R+j) S l k (hsep j (Nat.lt_succ_self _))) _ G
      (compactHeatBath_iterate_ball n β hr hrπ R l F hF j) hG


/-! ## Volume-uniform spatial decay -/

/-- The variance rate of one random-scan update, fixed before all chart parameters. -/
def heatBathRate : ℝ := 1/(8*tensorizationConstant)
lemma heatBathRate_pos : 0<heatBathRate := one_div_pos.mpr (mul_pos (by norm_num) tensorizationConstant_pos)

/-- The spatial covariance rate after the support-propagation loss. -/
def covarianceRate : ℝ := heatBathRate/8
lemma covarianceRate_pos : 0<covarianceRate := div_pos heatBathRate_pos (by norm_num)

/-- Exponential covariance decay for any two local continuous marks with
a common variance budget. The geometry is the original fine-link metric. -/
theorem compact_covariance_decay (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius) (hrπ : r<Real.pi)
    (l k : Link 4 (doubleIndex n)) (F G : C(CompactField n r,ℝ))
    (hF : WilsonLocalResponse.DependsOn (coTreeBall n 1 l) F)
    (hG : WilsonLocalResponse.DependsOn (coTreeBall n 1 k) G)
    {C : ℝ} (hC : 0≤C) (hVF : variance F (compactLaw n β r)≤C)
    (hVG : variance G (compactLaw n β r)≤C) :
    |covariance F G (compactLaw n β r)|≤
      (C*Real.exp (heatBathRate/2))*Real.exp (-covarianceRate*dist l k) := by
  have := compactLaw_probability n β hr hrπ
  let j : ℕ := ⌊dist l k/4⌋₊
  have hj : (j : ℝ)≤dist l k/4 := Nat.floor_le (by positivity)
  have hj' : dist l k/4<(j : ℝ)+1 := Nat.lt_floor_add_one _
  have hearly := covariance_compactHeatBath_iterate_early n β hr hrπ 1 1 l k F G hF hG j
    (by
      intro i hi
      have hi' : (i : ℝ)+1≤j := by exact_mod_cast Nat.succ_le_of_lt hi
      have hi0 : (0 : ℝ) ≤ (i : ℝ) := by positivity
      linarith)
  have hv := variance_compactHeatBath_iterate_le n hβ hr hrr hrπ F j
  have hv' : variance ((compactHeatBath n β hr hrπ)^[j] F) (compactLaw n β r)≤
      Real.exp (-(heatBathRate*j))*C := by
    apply hv.trans
    convert mul_le_mul_of_nonneg_left hVF (Real.exp_nonneg (-heatBathRate*j)) using 1 <;>
      simp only [heatBathRate,neg_div,neg_mul]
  have hc := abs_covariance_le_exp_of_variance_le _ G
    (compactLaw_memLp n β hr hrπ _ 2) (compactLaw_memLp n β hr hrπ G 2) hC hv' hVG
  rw [hearly]
  apply hc.trans
  rw [mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  unfold covarianceRate
  have hm := mul_le_mul_of_nonneg_left hj'.le heatBathRate_pos.le
  nlinarith

/-- The actual beta-normalized Wilson plaquette in compact chart coordinates. -/
def compactPlaquette (n : ℕ) (β r : ℝ) (p : Plaquette 4 (doubleIndex n)) :
    C(CompactField n r,ℝ) :=
  ⟨fun A => β*plaquetteAction n p (closedBallPiInclusion r A),
    ((contDiff_plaquetteAction n p).continuous.comp (continuous_closedBallPiInclusion r)).const_mul β⟩

lemma compactPlaquette_ball (n : ℕ) (β r : ℝ) (p : Plaquette 4 (doubleIndex n)) :
    WilsonLocalResponse.DependsOn (coTreeBall n 1 (linkAt p 0)) (compactPlaquette n β r p) := by
  intro A B hAB
  change β*logarithmicPlaquette (plaquetteField n p (closedBallPiInclusion r A))=
    β*logarithmicPlaquette (plaquetteField n p (closedBallPiInclusion r B))
  apply congrArg (fun X : PlaquetteVector => β*logarithmicPlaquette X)
  apply plaquetteField_congr
  intro j hj
  apply congrArg Subtype.val
  apply hAB j
  apply (mem_coTreeBall _ _ _ _).mpr
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hj
  rw [←hi]
  exact WilsonMaxwellBlock.Spatial.dist_boundary_le p 0 i

lemma compactPlaquette_variance_le (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius) (p : Plaquette 4 (doubleIndex n)) :
    variance (compactPlaquette n β r p) (compactLaw n β r)≤plaquetteVarianceConstant := by
  have hrπ : r≤Real.pi := (hrr.trans fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi])
  have h := (measurePreserving_compactLaw n β hr hrπ).variance_fun_comp
    (((contDiff_plaquetteAction n p).continuous.const_mul β).aemeasurable)
  rw [show variance (compactPlaquette n β r p) (compactLaw n β r)=
    variance (fun A => β*plaquetteAction n p A) (smallFieldLaw n β r) from h]
  exact smallFieldLaw_plaquette_variance_le n hβ hr hrr p

/-- The pointwise covariance prefactor includes the cost of the integer propagation time. -/
def covarianceConstant : ℝ := plaquetteVarianceConstant*Real.exp (heatBathRate/2)
lemma covarianceConstant_pos : 0<covarianceConstant := mul_pos plaquetteVarianceConstant_pos (Real.exp_pos _)

/-- Spatial decay for the actual nonlinear Wilson energies, including the
coincident and nearby cases. -/
theorem plaquette_covariance_decay (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius) (p q : Plaquette 4 (doubleIndex n)) :
    |covariance (fun A => β*plaquetteAction n p A) (fun A => β*plaquetteAction n q A) (smallFieldLaw n β r)|≤
      covarianceConstant*Real.exp (-covarianceRate*WilsonMaxwellBlock.Spatial.separation p q) := by
  have hrπ : r<Real.pi := (hrr.trans fluctuationRadius_le_one).trans_lt (by linarith [Real.two_le_pi])
  have h := compact_covariance_decay n hβ hr hrr hrπ (linkAt p 0) (linkAt q 0)
    (compactPlaquette n β r p) (compactPlaquette n β r q)
    (compactPlaquette_ball n β r p) (compactPlaquette_ball n β r q)
    plaquetteVarianceConstant_pos.le (compactPlaquette_variance_le n hβ hr hrr p)
    (compactPlaquette_variance_le n hβ hr hrr q)
  have he := covariance_comp_embedding (measurePreserving_compactLaw n β hr hrπ.le)
    (measurableEmbedding_closedBallPiInclusion r)
    (fun A => β*plaquetteAction n p A) (fun A => β*plaquetteAction n q A)
  change covariance (compactPlaquette n β r p) (compactPlaquette n β r q) (compactLaw n β r)=_ at he
  rw [he] at h
  exact h

/-- A positive spatial weight independent of volume, coupling and chart radius. -/
def spatialRate : ℝ := covarianceRate/2
lemma spatialRate_pos : 0<spatialRate := div_pos covarianceRate_pos (by norm_num)

/-- The full lattice row budget, including all plaquette orientations. -/
def spatialConstant : ℝ := covarianceConstant*(16*exponentialVolumeBound 4 spatialRate)

/-- Volume-uniform spatial fluctuation budget for the actual nonlinear SU(2)
Wilson product-ball law. The constants precede n, beta, r and the marked plaquette. -/
theorem plaquette_covariance_weighted_sum (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius) (p : Plaquette 4 (doubleIndex n)) :
    (∑q : Plaquette 4 (doubleIndex n),Real.exp (spatialRate*WilsonMaxwellBlock.Spatial.separation p q)*
      |covariance (fun A => β*plaquetteAction n p A) (fun A => β*plaquetteAction n q A) (smallFieldLaw n β r)|)≤
        spatialConstant := by
  have hb (q : Plaquette 4 (doubleIndex n)) :
      Real.exp (spatialRate*WilsonMaxwellBlock.Spatial.separation p q)*
        |covariance (fun A => β*plaquetteAction n p A) (fun A => β*plaquetteAction n q A) (smallFieldLaw n β r)|≤
      covarianceConstant*Real.exp (-spatialRate*WilsonMaxwellBlock.Spatial.separation p q) := by
    apply (mul_le_mul_of_nonneg_left (plaquette_covariance_decay n hβ hr hrr p q) (Real.exp_nonneg _)).trans_eq
    rw [mul_left_comm,←Real.exp_add]
    congr 2
    unfold spatialRate
    ring
  apply (Finset.sum_le_sum (fun q _ => hb q)).trans
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (WilsonMaxwellBlock.Spatial.sum_exp_separation_le spatialRate_pos p)
    covarianceConstant_pos.le


/-! ## Uniform parameters and exact route transport -/

lemma spatialConstant_pos : 0<spatialConstant := by
  have h : Real.exp (-(spatialRate/4))<1 := Real.exp_lt_one_iff.mpr (by linarith [spatialRate_pos])
  unfold spatialConstant exponentialVolumeBound
  exact mul_pos covarianceConstant_pos (mul_pos (by norm_num)
    (mul_pos (by norm_num) (pow_pos (mul_pos (by norm_num) (inv_pos.mpr (by linarith))) _)))

/-- The constants are selected before coupling, radius, volume and plaquette. -/
theorem exists_uniform_plaquette_covariance :
    ∃ r₀ η C β₀ : ℝ, 0 < r₀ ∧ 0 < η ∧ 0 < C ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ n : ℕ, ∀ p : Plaquette 4 (doubleIndex n),
        (∑q : Plaquette 4 (doubleIndex n),Real.exp (η*WilsonMaxwellBlock.Spatial.separation p q)*
          |covariance (fun A => β*plaquetteAction n p A) (fun A => β*plaquetteAction n q A) (smallFieldLaw n β r)|)≤C := by
  exact ⟨fluctuationRadius,spatialRate,spatialConstant,couplingThreshold,
    fluctuationRadius_pos,spatialRate_pos,spatialConstant_pos,couplingThreshold_pos,
    fun _ hβ _ hr hrr n p => plaquette_covariance_weighted_sum n hβ hr hrr p⟩

/-- Nonzero fluctuations coexist with the uniform row budget at every volume. -/
theorem exists_nonconstant_plaquette_with_spatial_budget (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius) :
    ∃p : Plaquette 4 (doubleIndex n),(oddCornerCoTreeLink n).val.val∈support p ∧
      0<variance (fun A => β*plaquetteAction n p A) (smallFieldLaw n β r) ∧
      (∑q : Plaquette 4 (doubleIndex n),Real.exp (spatialRate*WilsonMaxwellBlock.Spatial.separation p q)*
        |covariance (fun A => β*plaquetteAction n p A) (fun A => β*plaquetteAction n q A) (smallFieldLaw n β r)|)≤spatialConstant := by
  obtain ⟨p,hp,hv⟩ := exists_plaquette_variance_pos n (couplingThreshold_pos.trans_le hβ) hr
    ((hrr.trans fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi]))
  exact ⟨p,hp,hv,plaquette_covariance_weighted_sum n hβ hr hrr p⟩

set_option synthInstance.maxSize 512 in
/-- Exact transport of the spatial budget through a selected chart integration.
The generated exterior covariance and the averaged conditional covariance
remain together; the theorem does not separately bound them. -/
theorem chart_plaquette_covariance_budget (n : ℕ) {β : ℝ} (hβ : couplingThreshold≤β)
    (s : Finset (CoTreeLink n)) {r : ℝ} (hr : 0<r) (hrr : r≤fluctuationRadius)
    (p : Plaquette 4 (doubleIndex n)) :
    let μ := closedBallProbability (E := {l : CoTreeLink n // l∉s} → Vector) r
    let ν := closedBallProbability (E := s → Vector) r
    letI := closedBallProbability_probability (E := {l : CoTreeLink n // l∉s} → Vector) hr
    letI := closedBallProbability_probability (E := s → Vector) hr
    let hrπ : r<Real.pi := (hrr.trans fluctuationRadius_le_one).trans_lt (by linarith [Real.two_le_pi])
    let W := chartWeight n β s hr hrπ
    let hW := chartWeight_pos n β s hr hrπ
    let f := fun q => chartObservable s r (fun A => β*plaquetteAction n q A)
      ((contDiff_plaquetteAction n q).continuous.const_mul β)
    (∑q : Plaquette 4 (doubleIndex n),Real.exp (spatialRate*WilsonMaxwellBlock.Spatial.separation p q)*
      |WilsonBlockElimination.covariance μ (WilsonBlockElimination.marginal ν W)
        (WilsonBlockElimination.project ν W hW (f p)) (WilsonBlockElimination.project ν W hW (f q))+
        WilsonBlockElimination.expectation μ (WilsonBlockElimination.marginal ν W)
          (WilsonBlockElimination.fiberCovariance ν W hW (f p) (f q))|)≤spatialConstant := by
  dsimp only
  have hrπ : r<Real.pi := (hrr.trans fluctuationRadius_le_one).trans_lt (by linarith [Real.two_le_pi])
  have he (q : Plaquette 4 (doubleIndex n)) := smallFieldLaw_covariance_decomposition n β s hr hrπ
    (fun A => β*plaquetteAction n p A) (fun A => β*plaquetteAction n q A)
    ((contDiff_plaquetteAction n p).continuous.const_mul β) ((contDiff_plaquetteAction n q).continuous.const_mul β)
  dsimp only at he
  simp_rw [←he]
  exact plaquette_covariance_weighted_sum n hβ hr hrr p


/-! ## Admissible local regions and their boundary scores -/

/-- A directional Hamiltonian score depends only on the distance-one link ball.
The diagonal Haar contribution is retained. -/
lemma hamiltonian_score_local (n : ℕ) (β : ℝ) (A B : LogField n)
    (hA : ∀l,‖A l‖<Real.pi) (hB : ∀l,‖B l‖<Real.pi)
    (j : CoTreeLink n) (v : Vector)
    (hne : ∀k : CoTreeLink n,dist j.val.val k.val.val≤1→A k=B k) :
    fderiv ℝ (hamiltonian n β 1) A (Pi.single j v)=
      fderiv ℝ (hamiltonian n β 1) B (Pi.single j v) := by
  have ha : fderiv ℝ (action n 1) A (Pi.single j v)=
      fderiv ℝ (action n 1) B (Pi.single j v) := by
    suffices hh : iteratedFDeriv ℝ 1 (action n 1) A (fun _ => Pi.single j v)=
        iteratedFDeriv ℝ 1 (action n 1) B (fun _ => Pi.single j v) by
      simpa only [iteratedFDeriv_one_apply] using hh
    rw [iteratedFDeriv_action_identity,iteratedFDeriv_action_identity]
    simp only [_root_.sum_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hj : j.val.val∈support p
    · rw [plaquetteField_congr n p A B (fun k hk => hne k (dist_coTree_le_of_common_plaquette n p j k hj hk))]
    · simp only [plaquetteField_single_zero n p j v hj,iteratedFDeriv_one_apply,map_zero]
  suffices hh : iteratedFDeriv ℝ 1 (hamiltonian n β 1) A (fun _ => Pi.single j v)=
      iteratedFDeriv ℝ 1 (hamiltonian n β 1) B (fun _ => Pi.single j v) by
    simpa only [iteratedFDeriv_one_apply] using hh
  rw [iteratedFDeriv_hamiltonian_identity n β A 1 hA,
    iteratedFDeriv_hamiltonian_identity n β B 1 hB]
  simp only [add_apply,smul_apply,smul_eq_mul,_root_.sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousLinearMap.proj_apply,
    iteratedFDeriv_one_apply,ha]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k=j
  · subst k
    rw [hne j (by simp)]
  · simp only [Pi.single_eq_of_ne hk,map_zero]

/-- Volume-uniform boundary Hessian constant after division by the coupling. -/
def boundaryPartitionRowConstant : ℝ :=
  512*(Real.exp covarianceRate+Real.exp (heatBathRate/2))*exponentialVolumeBound 4 spatialRate

lemma boundaryPartitionRowConstant_pos : 0<boundaryPartitionRowConstant := by
  have hη := spatialRate_pos
  have he : Real.exp (-(spatialRate/4))<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd : 0<1-Real.exp (-(spatialRate/4)) := by linarith
  unfold boundaryPartitionRowConstant exponentialVolumeBound
  norm_num only [Nat.cast_ofNat]
  positivity

/-- An actual compact product-coordinate density, with a colour map and spatial locations. -/
structure FiniteRangeGibbs (ι κ X : Type*) [Fintype ι] [Fintype κ] [Nonempty κ] [PseudoMetricSpace X] where
  r : ℝ
  radius_pos : 0<r
  colour : ι → κ
  position : ι → X
  range : ℝ
  range_pos : 0<range
  logWeight : C(ι → Metric.closedBall (0 : Vector) r,ℝ)

namespace FiniteRangeGibbs
variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] [PseudoMetricSpace X]
  [DecidableEq ι] [DecidableEq κ]
variable (R : FiniteRangeGibbs ι κ X)
abbrev Field := ι → Metric.closedBall (0 : Vector) R.r

def weight : C(R.Field,ℝ) :=
  ⟨fun A => Real.exp (R.logWeight A),Real.continuous_exp.comp R.logWeight.continuous⟩
omit [DecidableEq ι] [DecidableEq κ] in
lemma weight_pos (A : R.Field) : 0<R.weight A := Real.exp_pos _
def law : Measure R.Field :=
  (Measure.pi (fun _ : ι => closedBallProbability (E := Vector) R.r)).tilted R.logWeight
omit [DecidableEq ι] [DecidableEq κ] in
lemma probability : IsProbabilityMeasure R.law := by
  have := closedBallProbability_probability (E := Vector) R.radius_pos
  exact isProbabilityMeasure_tilted (integrable_continuous _ R.weight)
def colourClass (c : κ) : Finset ι :=
  Finset.univ.filter (fun l => R.colour l=c)
abbrev outside (c : κ) : MeasurableSpace R.Field :=
  MeasurableSpace.comap (fun A (l : {l : ι // R.colour l≠c}) => A l) inferInstance
omit [DecidableEq ι] [DecidableEq κ] in
lemma outside_le (c : κ) : R.outside c≤(inferInstance : MeasurableSpace R.Field) :=
  (show Measurable (fun (A : R.Field) (l : {l : ι // R.colour l≠c}) => A l) by fun_prop).comap_le

def project (c : κ) (F : C(R.Field,ℝ)) : C(R.Field,ℝ) := by
  have := closedBallProbability_probability (E := Vector) R.radius_pos
  exact WilsonPinnedIntegral.weightedProject (closedBallProbability (E := Vector) R.r)
    R.weight R.weight_pos (R.colourClass c)ᶜ F
lemma project_condExp (c : κ) (F : C(R.Field,ℝ)) :
    (R.project c F : R.Field → ℝ)=ᵐ[R.law] MeasureTheory.condExp (R.outside c) R.law F := by
  have := closedBallProbability_probability (E := Vector) R.radius_pos
  have h := WilsonPinnedIntegral.weightedProject_ae_condExp_tilted
    (closedBallProbability (E := Vector) R.r) R.weight R.weight_pos (R.colourClass c)ᶜ F
  dsimp only at h
  have hs := comap_subtype_restrict_congr (E := Metric.closedBall (0 : Vector) R.r)
    (fun l : ι => l∈(R.colourClass c)ᶜ) (fun l => R.colour l≠c)
    (fun _ => by simp [colourClass])
  rw [hs] at h
  simpa only [project,law,weight,ContinuousMap.coe_mk,Real.log_exp] using h
omit [DecidableEq ι] [DecidableEq κ] in
lemma memLp (F : C(R.Field,ℝ)) (p : ENNReal) : MemLp F p R.law := by
  have := R.probability
  exact MemLp.of_bound F.continuous.aestronglyMeasurable ‖F‖ (ae_of_all _ F.norm_coe_le_norm)

def heatBath (F : C(R.Field,ℝ)) : C(R.Field,ℝ) :=
  (Fintype.card κ : ℝ)⁻¹ • ∑c : κ,R.project c F
lemma heatBath_condExp (F : C(R.Field,ℝ)) :
    (R.heatBath F : R.Field → ℝ)=ᵐ[R.law] averageCondExp (μ := R.law) R.outside F := by
  filter_upwards [ae_all_iff.mpr (fun c => R.project_condExp c F)] with A hA
  simp only [heatBath,ContinuousMap.smul_apply,ContinuousMap.sum_apply,smul_eq_mul,
    averageCondExp,hA]
def colourLaw (c : κ) (B : R.Field) (j : R.colourClass c) :
    Measure (Metric.closedBall (0 : Vector) R.r) :=
  WilsonPinnedIntegral.singleCoordinateLaw (closedBallProbability (E := Vector) R.r)
    R.weight (R.colourClass c) (compactZero R.radius_pos.le) B j
lemma colourLaw_probability (c : κ) (B : R.Field) (j : R.colourClass c) :
    IsProbabilityMeasure (R.colourLaw c B j) := by
  have := closedBallProbability_probability (E := Vector) R.radius_pos
  exact WilsonPinnedIntegral.singleCoordinateLaw_probability _ _ R.weight_pos _ _ B j
lemma variance_iterate (γ : ℝ) (hV : ∀F : C(R.Field,ℝ), variance (R.heatBath F) R.law≤Real.exp (-γ)*variance F R.law)
    (F : C(R.Field,ℝ)) (k : ℕ) :
    variance (R.heatBath^[k] F) R.law≤Real.exp (-γ*k)*variance F R.law := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    apply (hV _).trans
    apply (mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)).trans_eq
    rw [←mul_assoc,←Real.exp_add]
    congr 2
    simp only [Nat.cast_add,Nat.cast_one]
    ring


/-- Exact colour factorization and finite-range conditional dependence. -/
structure Locality : Prop where
  factorization : ∀(c : κ) (F : C(R.Field,ℝ)) (B : R.Field),
    R.project c F B=∫A,F (Function.updateFinset B (R.colourClass c) A) ∂Measure.pi (R.colourLaw c B)
  conditional : ∀(c : κ) (B B' : R.Field) (j : R.colourClass c),
    (∀k : ι,dist (R.position j.val) (R.position k)≤R.range→B k=B' k) →
      R.colourLaw c B j=R.colourLaw c B' j


/-- One update only adds neighbours of coordinates already used by its mark. -/
theorem project_dependsOn (hR : R.Locality) (c : κ) (S T : Finset (ι))
    (hST : ∀j∈S,∀k : ι,dist (R.position j) (R.position k)≤R.range→k∈T)
    (F : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn S F) :
    WilsonLocalResponse.DependsOn T (project R c F) := by
  intro b b' hbb'
  rw [hR.factorization,hR.factorization]
  let s := colourClass R c
  let U : Finset s := Finset.univ.filter (fun j : s => j.val∈S)
  let ν := colourLaw R c b
  let ν' := colourLaw R c b'
  have (j : s) : IsProbabilityMeasure (ν j) := colourLaw_probability R c b j
  have (j : s) : IsProbabilityMeasure (ν' j) := colourLaw_probability R c b' j
  have he (A : s → Metric.closedBall (0 : Vector) R.r) :
      F (Function.updateFinset b s A)=F (Function.updateFinset b' s A) := by
    apply hF
    intro i hi
    by_cases hs : i∈s
    · simp only [Function.updateFinset,dite_eq_left hs]
    · simp only [Function.updateFinset,dite_eq_right hs]
      exact hbb' i (hST i hi i (by simpa using R.range_pos.le))
  calc
    _ = ∫A,F (Function.updateFinset b' s A) ∂Measure.pi ν := integral_congr_ae (ae_of_all _ he)
    _ = _ := integral_pi_congr_of_dependsOn ν ν' (compactZero R.radius_pos.le) U
      (by
        intro j hj
        apply hR.conditional c b b' j
        intro k hk
        exact hbb' k (hST j.val (Finset.mem_filter.mp hj).2 k hk))
      (fun A => F (Function.updateFinset b' s A))
      ((F.continuous.comp (WilsonPinnedIntegral.continuous_updateFinset b' s)).measurable)
      (by simpa only [U] using WilsonPinnedIntegral.dependsOn_updateFinset s S b' F hF)

/-- Coordinates whose assigned positions lie in the given metric ball. -/
def ball (radius : ℝ) (l : X) : Finset (ι) :=
  Finset.univ.filter (fun j => dist l (R.position j)≤radius)

omit [DecidableEq κ] in
@[simp] lemma mem_ball (radius : ℝ) (l : X) (j : ι) :
    j∈ball R radius l ↔ dist l (R.position j)≤radius := by simp [ball]

theorem project_ball (hR : R.Locality) (c : κ) (radius : ℝ) (l : X)
    (F : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn (ball R radius l) F) :
    WilsonLocalResponse.DependsOn (ball R (radius+R.range) l) (project R c F) := by
  apply project_dependsOn R hR c (ball R radius l) (ball R (radius+R.range) l) _ F hF
  intro j hj k hk
  apply (mem_ball _ _ _ _).mpr
  exact (dist_triangle l (R.position j) (R.position k)).trans (add_le_add ((mem_ball _ _ _ _).mp hj) hk)

theorem heatBath_ball (hR : R.Locality) (radius : ℝ) (l : X)
    (F : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn (ball R radius l) F) :
    WilsonLocalResponse.DependsOn (ball R (radius+R.range) l) (heatBath R F) := by
  intro b b' hbb'
  simp only [heatBath,ContinuousMap.smul_apply,ContinuousMap.sum_apply,smul_eq_mul]
  apply congrArg (fun x : ℝ => (Fintype.card κ : ℝ)⁻¹*x)
  apply Finset.sum_congr rfl
  intro c _
  exact project_ball R hR c radius l F hF b b' hbb'

/-- Exact finite propagation under any number of updates. -/
theorem heatBath_iterate_ball (hR : R.Locality) (radius : ℝ) (l : X)
    (F : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn (ball R radius l) F) (k : ℕ) :
    WilsonLocalResponse.DependsOn (ball R (radius+k*R.range) l) ((heatBath R)^[k] F) := by
  induction k with
  | zero => simpa using hF
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := heatBath_ball R hR (radius+k*R.range) l _ ih
    simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc] using h

/-- On a colour update, marks with disjoint original supports factor exactly. -/
theorem project_mul_of_disjoint (hR : R.Locality) (c : κ) (S T : Finset (ι)) (hST : Disjoint S T)
    (F G : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn S F)
    (hG : WilsonLocalResponse.DependsOn T G) :
    project R c (F*G)=
      project R c F*project R c G := by
  ext b
  simp only [ContinuousMap.mul_apply]
  rw [hR.factorization,hR.factorization,hR.factorization]
  let s := colourClass R c
  let ν := colourLaw R c b
  have (j : s) : IsProbabilityMeasure (ν j) := colourLaw_probability R c b j
  let U : Finset s := Finset.univ.filter (fun j : s => j.val∈S)
  let V : Finset s := Finset.univ.filter (fun j : s => j.val∈T)
  have hUV : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    exact Finset.disjoint_left.mp hST (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2
  have hf := F.continuous.comp (WilsonPinnedIntegral.continuous_updateFinset b s)
  have hg := G.continuous.comp (WilsonPinnedIntegral.continuous_updateFinset b s)
  have h := indepFun_pi_of_dependsOn ν (compactZero R.radius_pos.le) U V hUV _ _ hf.measurable hg.measurable
    (by simpa only [U,Function.comp_def] using WilsonPinnedIntegral.dependsOn_updateFinset s S b F hF)
    (by simpa only [V,Function.comp_def] using WilsonPinnedIntegral.dependsOn_updateFinset s T b G hG)
  exact h.integral_mul_eq_mul_integral hf.aestronglyMeasurable hg.aestronglyMeasurable


/-! ## Early covariance cancellation -/

/-- The exact covariance correction vanishes for marks with disjoint supports. -/
theorem covariance_project_of_disjoint (hR : R.Locality) (c : κ) (S T : Finset (ι)) (hST : Disjoint S T)
    (F G : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn S F)
    (hG : WilsonLocalResponse.DependsOn T G) :
    covariance F G (law R)=covariance (project R c F) G (law R) := by
  have := probability R
  have hF₂ := memLp R F 2
  have hG₂ := memLp R G 2
  have hfactor : MeasureTheory.condExp (outside R c) (law R) ((F : R.Field → ℝ)*(G : R.Field → ℝ))=ᵐ[law R]
      MeasureTheory.condExp (outside R c) (law R) F*
        MeasureTheory.condExp (outside R c) (law R) G := by
    filter_upwards [project_condExp R c (F*G),
      project_condExp R c F,
      project_condExp R c G] with b hfg hf hg
    have h := congrArg (fun H : C(R.Field,ℝ) => H b)
      (project_mul_of_disjoint R hR c S T hST F G hF hG)
    simp only [ContinuousMap.mul_apply] at h
    rw [hfg,hf,hg] at h
    exact h
  apply (covariance_eq_covariance_condExp_of_factorization (outside_le R c) F G hF₂ hG₂ hfactor).trans
  exact covariance_congr_ae _ _ _ _ (project_condExp R c F).symm (Filter.EventuallyEq.refl _ _)

lemma covariance_heatBath_of_disjoint (hR : R.Locality) (S T : Finset (ι)) (hST : Disjoint S T)
    (F G : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn S F)
    (hG : WilsonLocalResponse.DependsOn T G) :
    covariance F G (law R)=covariance (heatBath R F) G (law R) := by
  have := probability R
  rw [covariance_congr_ae _ _ _ _ (heatBath_condExp R F) (Filter.EventuallyEq.refl _ _)]
  rw [covariance_averageCondExp (outside R) F G
    (memLp R F 2) (memLp R G 2)]
  have he (c : κ) :
      covariance (MeasureTheory.condExp (outside R c) (law R) F) G (law R)=
        covariance F G (law R) := by
    rw [covariance_congr_ae _ _ _ _ (project_condExp R c F).symm (Filter.EventuallyEq.refl _ _)]
    exact (covariance_project_of_disjoint R hR c S T hST F G hF hG).symm
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hc : (Fintype.card κ : ℝ)≠0 :=by exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty κ)).ne'
  field_simp [hc]

omit [DecidableEq κ] in
lemma ball_disjoint (radius S : ℝ) (l k : X)
    (h : radius+S<dist l k) : Disjoint (ball R radius l) (ball R S k) := by
  apply Finset.disjoint_left.mpr
  intro j hj hk
  have hj' := (mem_ball R radius l j).mp hj
  have hk' := (mem_ball R S k j).mp hk
  have ht := dist_triangle l (R.position j) k
  rw [dist_comm (R.position j) k] at ht
  linarith

/-- Until the propagated support meets the other mark, all early covariance
corrections vanish under the actual conditional laws. -/
theorem covariance_iterate_early (hR : R.Locality) (radius S : ℝ) (l k : X)
    (F G : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn (ball R radius l) F)
    (hG : WilsonLocalResponse.DependsOn (ball R S k) G) (j : ℕ)
    (hsep : ∀i : ℕ,i < j → radius+i*R.range+S<dist l k) :
    covariance F G (law R)=covariance ((heatBath R)^[j] F) G (law R) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    apply (ih (fun i hi => hsep i (Nat.lt_trans hi (Nat.lt_succ_self _)))).trans
    exact covariance_heatBath_of_disjoint R hR _ _
      (ball_disjoint R (radius+j*R.range) S l k (hsep j (Nat.lt_succ_self _))) _ G
      (heatBath_iterate_ball R hR radius l F hF j) hG



/-- Finite propagation and variance contraction give spatial decay, with
the two actual observable variance budgets retained separately. -/
theorem covariance_decay_two_budgets (hR : R.Locality)
    (γ : ℝ) (hγ : 0<γ)
    (hV : ∀F : C(R.Field,ℝ), variance (R.heatBath F) R.law≤Real.exp (-γ)*variance F R.law)
    (l k : X) (F G : C(R.Field,ℝ))
    (hF : WilsonLocalResponse.DependsOn (R.ball R.range l) F)
    (hG : WilsonLocalResponse.DependsOn (R.ball R.range k) G)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B) (hVF : variance F R.law≤A)
    (hVG : variance G R.law≤B) :
    |covariance F G R.law|≤
      (Real.sqrt (A*B)*Real.exp (γ/2))*Real.exp (-(γ/(8*R.range))*dist l k) := by
  have := R.probability
  have hr0:=R.range_pos
  let j : ℕ := ⌊dist l k/(4*R.range)⌋₊
  have hj : (j : ℝ)≤dist l k/(4*R.range) := Nat.floor_le (by positivity)
  have hj' : dist l k/(4*R.range)<(j : ℝ)+1 := Nat.lt_floor_add_one _
  have hearly := R.covariance_iterate_early hR R.range R.range l k F G hF hG j
    (by
      intro i hi
      have hi' : (i : ℝ)+1≤j := by exact_mod_cast Nat.succ_le_of_lt hi
      have hi0 : (0 : ℝ)≤(i : ℝ) := by positivity
      have hjd : (j : ℝ)*(4*R.range)≤dist l k:=(le_div_iff₀ (by have :=R.range_pos;positivity)).mp hj
      have hmul:=mul_le_mul_of_nonneg_right hi' R.range_pos.le
      nlinarith [mul_nonneg hi0 R.range_pos.le])
  have hv := R.variance_iterate γ hV F j
  have hv' : variance (R.heatBath^[j] F) R.law≤Real.exp (-(γ*j))*A := by
    apply hv.trans
    simpa only [neg_mul] using mul_le_mul_of_nonneg_left hVF (Real.exp_nonneg (-γ*j))
  have hc := covariance_sq_le_variance_mul (R.memLp (R.heatBath^[j] F) 2) (R.memLp G 2)
  have hp := mul_le_mul hv' hVG (variance_nonneg G R.law) (mul_nonneg (Real.exp_nonneg _) hA)
  have he : (Real.sqrt (A*B)*Real.exp (-(γ*j)/2))^2=
      Real.exp (-(γ*j))*A*B := by
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hA hB),←Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*(-(γ*j)/2)=-(γ*j) by ring]
    ring
  have hb : |covariance (R.heatBath^[j] F) G R.law|≤Real.sqrt (A*B)*Real.exp (-(γ*j)/2) := by
    have hz : 0≤Real.sqrt (A*B)*Real.exp (-(γ*j)/2) := by positivity
    nlinarith [sq_abs (covariance (R.heatBath^[j] F) G R.law),abs_nonneg (covariance (R.heatBath^[j] F) G R.law)]
  rw [hearly]
  apply hb.trans
  rw [mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.exp_le_exp.mpr
  have hjd : dist l k<((j : ℝ)+1)*(4*R.range):=(div_lt_iff₀ (by have :=R.range_pos;positivity)).mp hj'
  have hm := mul_le_mul_of_nonneg_left hjd.le hγ.le
  apply (mul_le_mul_iff_right₀ (show 0<8*R.range by positivity)).mp
  field_simp [ne_of_gt R.range_pos]
  nlinarith

/-- Spatial decay for a compact Gibbs law satisfying the exact locality identities. -/
theorem covariance_decay (hR : R.Locality)
    (γ : ℝ) (hγ : 0<γ)
    (hV : ∀F : C(R.Field,ℝ), variance (R.heatBath F) R.law≤Real.exp (-γ)*variance F R.law)
    (l k : X) (F G : C(R.Field,ℝ))
    (hF : WilsonLocalResponse.DependsOn (R.ball R.range l) F)
    (hG : WilsonLocalResponse.DependsOn (R.ball R.range k) G)
    {C : ℝ} (hC : 0≤C) (hVF : variance F R.law≤C)
    (hVG : variance G R.law≤C) :
    |covariance F G R.law|≤
      (C*Real.exp (γ/2))*Real.exp (-(γ/(8*R.range))*dist l k) := by
  have h := R.covariance_decay_two_budgets hR γ hγ hV l k F G hF hG hC hC hVF hVG
  simpa only [←pow_two,Real.sqrt_sq hC] using h




omit [DecidableEq κ] in
lemma dependsOn_updateFinset_congr (s T : Finset ι) (f : R.Field → ℝ)
    (hf : WilsonLocalResponse.DependsOn T f) (b : R.Field)
    (A B : s → Metric.closedBall (0 : Vector) R.r)
    (hAB : ∀j : s,j.val∈T→A j=B j) :
    f (Function.updateFinset b s A)=f (Function.updateFinset b s B) :=by
  apply hf
  intro k hk
  by_cases hs : k∈s
  · simpa only [Function.updateFinset,dite_eq_left hs] using hAB ⟨k,hs⟩ hk
  · simp only [Function.updateFinset,dite_eq_right hs]

omit [DecidableEq κ] in
lemma local_increment_eq_sum (s T : Finset ι) (f : R.Field → ℝ)
    (hf : WilsonLocalResponse.DependsOn T f)
    (huniq : ∀i∈s,∀j∈s,i∈T→j∈T→i=j)
    (base : Metric.closedBall (0 : Vector) R.r) (b : R.Field)
    (A : s → Metric.closedBall (0 : Vector) R.r) :
    f (Function.updateFinset b s A)-f (Function.updateFinset b s (fun _=>base))=
      ∑j : s,(f (Function.updateFinset b s (Function.update (fun _=>base) j (A j)))-
        f (Function.updateFinset b s (fun _=>base))) :=by
  by_cases hex : ∃j : s,j.val∈T
  · obtain ⟨j,hj⟩:=hex
    have hk (k : s) (hk : k.val∈T) : k=j:=Subtype.ext (huniq k.val k.property j.val j.property hk hj)
    have hall : f (Function.updateFinset b s A)=
        f (Function.updateFinset b s (Function.update (fun _=>base) j (A j))) :=by
      apply R.dependsOn_updateFinset_congr s T f hf b
      intro k hkt
      rw [hk k hkt]
      simp
    have hz (i : s) (hi : i≠j) :
        f (Function.updateFinset b s (Function.update (fun _=>base) i (A i)))=
          f (Function.updateFinset b s (fun _=>base)) :=by
      apply R.dependsOn_updateFinset_congr s T f hf b
      intro k hkt
      rw [hk k hkt]
      simp [Ne.symm hi]
    rw [Finset.sum_eq_single j (fun i _ hi=>by rw [hz i hi,sub_self]) (by simp),hall]
  · have he (B : s → Metric.closedBall (0 : Vector) R.r) :
        f (Function.updateFinset b s B)=f (Function.updateFinset b s (fun _=>base)) :=by
      apply R.dependsOn_updateFinset_congr s T f hf b
      intro j hj
      exact (hex ⟨j,hj⟩).elim
    simp only [he,sub_self,Finset.sum_const_zero]

/-- A finite sum of actual local terms. The support and colour conditions are
verified from the action; they do not presume conditional independence. -/
structure Interactions (P : Type*) [Fintype P] where
  term : P → R.Field → ℝ
  support : P → Finset ι
  sum_eq : ∀A,R.logWeight A=∑p,term p A
  depends : ∀p,WilsonLocalResponse.DependsOn (support p) (term p)
  colour : ∀p,∀i∈support p,∀j∈support p,R.colour i=R.colour j→i=j
  spatial : ∀p,∀i∈support p,∀j∈support p,dist (R.position i) (R.position j)≤R.range

namespace Interactions
variable {R} {P : Type*} [Fintype P] (I : R.Interactions P)
include I

lemma log_increment (c : κ) (b : R.Field) (base : Metric.closedBall (0 : Vector) R.r)
    (A : R.colourClass c → Metric.closedBall (0 : Vector) R.r) :
    R.logWeight (Function.updateFinset b (R.colourClass c) A)-
      R.logWeight (Function.updateFinset b (R.colourClass c) (fun _=>base))=
      ∑j : R.colourClass c,(R.logWeight (Function.updateFinset b (R.colourClass c)
        (Function.update (fun _=>base) j (A j)))-
        R.logWeight (Function.updateFinset b (R.colourClass c) (fun _=>base))) :=by
  simp only [I.sum_eq,←Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  exact R.local_increment_eq_sum _ _ _ (I.depends p) (by
    intro i hi j hj hip hjp
    apply I.colour p i hip j hjp
    exact (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) base b A

lemma single_increment_local (c : κ) (b b' : R.Field) (j : R.colourClass c)
    (base a : Metric.closedBall (0 : Vector) R.r)
    (hne : ∀k : ι,dist (R.position j.val) (R.position k)≤R.range→b k=b' k) :
    R.logWeight (Function.updateFinset b (R.colourClass c) (Function.update (fun _=>base) j a))-
        R.logWeight (Function.updateFinset b (R.colourClass c) (fun _=>base))=
      R.logWeight (Function.updateFinset b' (R.colourClass c) (Function.update (fun _=>base) j a))-
        R.logWeight (Function.updateFinset b' (R.colourClass c) (fun _=>base)) :=by
  simp only [I.sum_eq,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hj : j.val∈I.support p
  · have he (A : R.colourClass c → Metric.closedBall (0 : Vector) R.r) :
        I.term p (Function.updateFinset b (R.colourClass c) A)=
          I.term p (Function.updateFinset b' (R.colourClass c) A) :=by
      apply I.depends p
      intro k hk
      by_cases hs : k∈R.colourClass c
      · simp only [Function.updateFinset,dite_eq_left hs]
      · simp only [Function.updateFinset,dite_eq_right hs]
        exact hne k (I.spatial p j.val hj k hk)
    rw [he,he]
  · have he (b : R.Field) :
        I.term p (Function.updateFinset b (R.colourClass c) (Function.update (fun _=>base) j a))=
          I.term p (Function.updateFinset b (R.colourClass c) (fun _=>base)) :=by
      apply R.dependsOn_updateFinset_congr _ _ _ (I.depends p) b
      intro k hk
      have hkj : k≠j:=by
        intro h
        apply hj
        simpa only [h] using hk
      simp [hkj]
    rw [he b,he b',sub_self,sub_self]

theorem locality : R.Locality :=by
  constructor
  · intro c F b
    have :=closedBallProbability_probability (E:=Vector) R.radius_pos
    apply WilsonPinnedIntegral.weightedProject_eq_pi_of_increment
      (closedBallProbability (E:=Vector) R.r) R.weight R.weight_pos (R.colourClass c)
      (compactZero R.radius_pos.le) F b
    intro A
    simpa only [weight,ContinuousMap.coe_mk,Real.log_exp] using I.log_increment c b (compactZero R.radius_pos.le) A
  · intro c b b' j hne
    unfold colourLaw WilsonPinnedIntegral.singleCoordinateLaw
    congr 1
    funext a
    simp only [weight,ContinuousMap.coe_mk,Real.log_exp]
    exact I.single_increment_local c b b' j (compactZero R.radius_pos.le) a hne

end Interactions

end FiniteRangeGibbs

/-- A one-step compact Wilson chart, using the common finite-range law. -/
structure CompactGibbsChart where
  n : ℕ
  r : ℝ
  links : Finset (CoTreeLink n)
  radius_pos : 0<r
  logWeight : C(links → Metric.closedBall (0 : Vector) r,ℝ)

namespace CompactGibbsChart
variable (R : CompactGibbsChart)
abbrev Field := R.links → Metric.closedBall (0 : Vector) R.r

/-- The one-step chart is the range-one specialization of the common Gibbs law. -/
def system : FiniteRangeGibbs R.links (Fin 4 × ZMod 2) (Link 4 (doubleIndex R.n)) where
  r:=R.r
  radius_pos:=R.radius_pos
  colour:=fun j=>linkColour j.val.val.val
  position:=fun j=>j.val.val.val
  range:=1
  range_pos:=by norm_num
  logWeight:=R.logWeight

def weight : C(R.Field,ℝ) := R.system.weight

lemma weight_pos (A : R.Field) : 0<R.weight A := Real.exp_pos _
def law : Measure R.Field := R.system.law

lemma system_law : R.system.law=R.law := rfl

lemma probability : IsProbabilityMeasure R.law := by
  exact R.system.probability

def colourClass (c : Fin 4 × ZMod 2) : Finset R.links := R.system.colourClass c

abbrev outside (c : Fin 4 × ZMod 2) : MeasurableSpace R.Field := R.system.outside c

lemma outside_le (c : Fin 4 × ZMod 2) : R.outside c≤(inferInstance : MeasurableSpace R.Field) := by
  exact R.system.outside_le c

def project (c : Fin 4 × ZMod 2) (F : C(R.Field,ℝ)) : C(R.Field,ℝ) := R.system.project c F

lemma project_condExp (c : Fin 4 × ZMod 2) (F : C(R.Field,ℝ)) :
    (R.project c F : R.Field → ℝ)=ᵐ[R.law] MeasureTheory.condExp (R.outside c) R.law F := by
  exact R.system.project_condExp c F

lemma memLp (F : C(R.Field,ℝ)) (p : ENNReal) : MemLp F p R.law := by
  exact R.system.memLp F p

def heatBath (F : C(R.Field,ℝ)) : C(R.Field,ℝ) :=
  (8 : ℝ)⁻¹ • ∑c : Fin 4 × ZMod 2,R.project c F
lemma system_heatBath : R.system.heatBath=R.heatBath :=by
  funext F
  change (Fintype.card (Fin 4 × ZMod 2) : ℝ)⁻¹ • (∑c,R.project c F)=_
  norm_num [heatBath,Fintype.card_prod]

lemma heatBath_condExp (F : C(R.Field,ℝ)) :
    (R.heatBath F : R.Field → ℝ)=ᵐ[R.law] averageCondExp (μ := R.law) R.outside F := by
  have h:=R.system.heatBath_condExp F
  rw [R.system_heatBath] at h
  exact h

def colourLaw (c : Fin 4 × ZMod 2) (B : R.Field) (j : R.colourClass c) :
    Measure (Metric.closedBall (0 : Vector) R.r) := R.system.colourLaw c B j

lemma colourLaw_probability (c : Fin 4 × ZMod 2) (B : R.Field) (j : R.colourClass c) :
    IsProbabilityMeasure (R.colourLaw c B j) := by
  exact R.system.colourLaw_probability c B j

lemma variance_iterate (γ : ℝ) (hV : ∀F : C(R.Field,ℝ), variance (R.heatBath F) R.law≤Real.exp (-γ)*variance F R.law)
    (F : C(R.Field,ℝ)) (k : ℕ) :
    variance (R.heatBath^[k] F) R.law≤Real.exp (-γ*k)*variance F R.law := by
  have h:=R.system.variance_iterate γ (by
    intro G
    rw [R.system_heatBath]
    exact hV G) F k
  rw [R.system_heatBath] at h
  exact h
/-- Exact colour factorization and finite-range conditional dependence. -/
abbrev Locality : Prop := R.system.Locality

/-- One update only adds neighbours of coordinates already used by its mark. -/
theorem project_dependsOn (hR : R.Locality) (c : Fin 4 × ZMod 2) (S T : Finset (R.links))
    (hST : ∀j∈S,∀k : R.links,dist j.val.val.val k.val.val.val≤1→k∈T)
    (F : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn S F) :
    WilsonLocalResponse.DependsOn T (project R c F) := by
  exact R.system.project_dependsOn hR c S T hST F hF
/-- The co-tree coordinates in an original fine-lattice metric ball. -/
def ball (radius : ℝ) (l : Link 4 (doubleIndex R.n)) : Finset (R.links) := R.system.ball radius l

@[simp] lemma mem_ball (radius : ℝ) (l : Link 4 (doubleIndex R.n)) (j : R.links) :
    j∈ball R radius l ↔ dist l j.val.val.val≤radius := by exact R.system.mem_ball radius l j

theorem project_ball (hR : R.Locality) (c : Fin 4 × ZMod 2) (radius : ℝ) (l : Link 4 (doubleIndex R.n))
    (F : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn (ball R radius l) F) :
    WilsonLocalResponse.DependsOn (ball R (radius+1) l) (project R c F) := by
  exact R.system.project_ball hR c radius l F hF

theorem heatBath_ball (hR : R.Locality) (radius : ℝ) (l : Link 4 (doubleIndex R.n))
    (F : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn (ball R radius l) F) :
    WilsonLocalResponse.DependsOn (ball R (radius+1) l) (heatBath R F) := by
  have h:=R.system.heatBath_ball hR radius l F hF
  rw [R.system_heatBath] at h
  exact h
/-- Exact finite propagation under any number of updates. -/
theorem heatBath_iterate_ball (hR : R.Locality) (radius : ℝ) (l : Link 4 (doubleIndex R.n))
    (F : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn (ball R radius l) F) (k : ℕ) :
    WilsonLocalResponse.DependsOn (ball R (radius+k) l) ((heatBath R)^[k] F) := by
  have h:=R.system.heatBath_iterate_ball hR radius l F hF k
  rw [R.system_heatBath] at h
  change WilsonLocalResponse.DependsOn (R.ball (radius+k*1) l) (R.heatBath^[k] F) at h
  simpa only [mul_one] using h
/-- On a colour update, marks with disjoint original supports factor exactly. -/
theorem project_mul_of_disjoint (hR : R.Locality) (c : Fin 4 × ZMod 2) (S T : Finset (R.links)) (hST : Disjoint S T)
    (F G : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn S F)
    (hG : WilsonLocalResponse.DependsOn T G) :
    project R c (F*G)=
      project R c F*project R c G := by
  exact R.system.project_mul_of_disjoint hR c S T hST F G hF hG
/-- The exact covariance correction vanishes for marks with disjoint supports. -/
theorem covariance_project_of_disjoint (hR : R.Locality) (c : Fin 4 × ZMod 2) (S T : Finset (R.links)) (hST : Disjoint S T)
    (F G : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn S F)
    (hG : WilsonLocalResponse.DependsOn T G) :
    covariance F G (law R)=covariance (project R c F) G (law R) := by
  exact R.system.covariance_project_of_disjoint hR c S T hST F G hF hG

lemma covariance_heatBath_of_disjoint (hR : R.Locality) (S T : Finset (R.links)) (hST : Disjoint S T)
    (F G : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn S F)
    (hG : WilsonLocalResponse.DependsOn T G) :
    covariance F G (law R)=covariance (heatBath R F) G (law R) := by
  have h:=R.system.covariance_heatBath_of_disjoint hR S T hST F G hF hG
  rw [R.system_heatBath] at h
  exact h

lemma ball_disjoint (radius S : ℝ) (l k : Link 4 (doubleIndex R.n))
    (h : radius+S<dist l k) : Disjoint (ball R radius l) (ball R S k) := by
  exact R.system.ball_disjoint radius S l k h
/-- Until the propagated support meets the other mark, all early covariance
corrections vanish under the actual conditional laws. -/
theorem covariance_iterate_early (hR : R.Locality) (radius S : ℝ) (l k : Link 4 (doubleIndex R.n))
    (F G : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn (ball R radius l) F)
    (hG : WilsonLocalResponse.DependsOn (ball R S k) G) (j : ℕ)
    (hsep : ∀i : ℕ,i < j → radius+i+S<dist l k) :
    covariance F G (law R)=covariance ((heatBath R)^[j] F) G (law R) := by
  have h:=R.system.covariance_iterate_early hR radius S l k F G hF hG j (by
    intro i hi
    change radius+i*1+S<dist l k
    simpa only [mul_one] using hsep i hi)
  rw [R.system_heatBath] at h
  exact h
/-- Finite propagation and variance contraction give spatial decay, with
the two actual observable variance budgets retained separately. -/
theorem covariance_decay_two_budgets (hR : R.Locality)
    (γ : ℝ) (hγ : 0<γ)
    (hV : ∀F : C(R.Field,ℝ), variance (R.heatBath F) R.law≤Real.exp (-γ)*variance F R.law)
    (l k : Link 4 (doubleIndex R.n)) (F G : C(R.Field,ℝ))
    (hF : WilsonLocalResponse.DependsOn (R.ball 1 l) F)
    (hG : WilsonLocalResponse.DependsOn (R.ball 1 k) G)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B) (hVF : variance F R.law≤A)
    (hVG : variance G R.law≤B) :
    |covariance F G R.law|≤
      (Real.sqrt (A*B)*Real.exp (γ/2))*Real.exp (-(γ/8)*dist l k) := by
  have h:=R.system.covariance_decay_two_budgets hR γ hγ (by
    intro H
    rw [R.system_heatBath]
    exact hV H) l k F G hF hG hA hB hVF hVG
  change |covariance F G R.law|≤(Real.sqrt (A*B)*Real.exp (γ/2))*Real.exp (-(γ/(8*1))*dist l k) at h
  simpa only [mul_one] using h
/-- Spatial decay for a compact Gibbs law satisfying the exact locality identities. -/
theorem covariance_decay (hR : R.Locality)
    (γ : ℝ) (hγ : 0<γ)
    (hV : ∀F : C(R.Field,ℝ), variance (R.heatBath F) R.law≤Real.exp (-γ)*variance F R.law)
    (l k : Link 4 (doubleIndex R.n)) (F G : C(R.Field,ℝ))
    (hF : WilsonLocalResponse.DependsOn (R.ball 1 l) F)
    (hG : WilsonLocalResponse.DependsOn (R.ball 1 k) G)
    {C : ℝ} (hC : 0≤C) (hVF : variance F R.law≤C)
    (hVG : variance G R.law≤C) :
    |covariance F G R.law|≤
      (C*Real.exp (γ/2))*Real.exp (-(γ/8)*dist l k) := by
  have h := R.covariance_decay_two_budgets hR γ hγ hV l k F G hF hG hC hC hVF hVG
  simpa only [←pow_two,Real.sqrt_sq hC] using h


end CompactGibbsChart

/-- A finite region with fixed admissible exterior, retaining all chart parameters. -/
structure FrozenChart where
  n : ℕ
  β : ℝ
  r : ℝ
  links : Finset (CoTreeLink n)
  exterior : LogField n
  coupling : couplingThreshold≤β
  radius_pos : 0<r
  radius_le : r≤fluctuationRadius
  exterior_le : ∀l∉links,‖exterior l‖≤2*r

namespace FrozenChart
variable (R : FrozenChart)
lemma radius_pi : R.r<Real.pi := (R.radius_le.trans fluctuationRadius_le_one).trans_lt (by linarith [Real.two_le_pi])
lemma twice_radius_pi : 2*R.r<Real.pi := by
  have h := R.radius_le.trans fluctuationRadius_le_one
  linarith [Real.two_le_pi]
abbrev Field := R.links → Metric.closedBall (0 : Vector) R.r

def field (A : R.Field) : LogField R.n :=
  freezeCoordinates R.links R.exterior (closedBallPiInclusion R.r A)
lemma continuous_field : Continuous R.field :=
  (contDiff_freezeCoordinates R.links R.exterior (k := 2)).continuous.comp (continuous_closedBallPiInclusion R.r)
lemma field_norm_le (A : R.Field) : ‖R.field A‖≤2*R.r :=
  norm_freezeCoordinates_le R.links R.exterior _ (by linarith [R.radius_pos])
    ((closedBallPiInclusion_norm_le R.radius_pos.le A).trans (by linarith [R.radius_pos])) R.exterior_le
lemma field_chart (A : R.Field) (l : CoTreeLink R.n) : ‖R.field A l‖<Real.pi :=
  ((norm_le_pi_norm _ l).trans (R.field_norm_le A)).trans_lt R.twice_radius_pi

/-- The actual frozen density, presented to the shared compact-kernel calculus. -/
def kernel : CompactGibbsChart where
  n := R.n
  r := R.r
  links := R.links
  radius_pos := R.radius_pos
  logWeight := ⟨fun A => -hamiltonian R.n R.β 1 (R.field A),by
    apply Continuous.neg
    apply continuous_iff_continuousAt.mpr
    intro A
    exact (contDiffAt_hamiltonian_identity R.n R.β (R.field_chart A)).continuousAt.comp R.continuous_field.continuousAt⟩

def weight : C(R.Field,ℝ) :=
  ⟨fun A => Real.exp (-hamiltonian R.n R.β 1 (R.field A)),by
    apply Real.continuous_exp.comp
    apply Continuous.neg
    apply continuous_iff_continuousAt.mpr
    intro A
    exact (contDiffAt_hamiltonian_identity R.n R.β (R.field_chart A)).continuousAt.comp R.continuous_field.continuousAt⟩
lemma weight_pos (A : R.Field) : 0<R.weight A := Real.exp_pos _
def law : Measure R.Field :=
  (Measure.pi (fun _ : R.links => closedBallProbability (E := Vector) R.r)).tilted
    (fun A => -hamiltonian R.n R.β 1 (R.field A))
lemma probability : IsProbabilityMeasure R.law := by
  exact R.kernel.probability

lemma measurePreserving_law :
    MeasurePreserving (closedBallPiInclusion (ι := R.links) (V := Vector) R.r)
      R.law (frozenSmallFieldLaw R.n R.β R.r R.links R.exterior) :=
  measurePreserving_closedBallPiInclusion_tilted R.radius_pos
    (fun A => hamiltonian R.n R.β 1 (freezeCoordinates R.links R.exterior A))

def colourClass (c : Fin 4 × ZMod 2) : Finset R.links :=
  Finset.univ.filter (fun l => linkColour l.val.val.val=c)
abbrev outside (c : Fin 4 × ZMod 2) : MeasurableSpace R.Field :=
  MeasurableSpace.comap (fun A (l : {l : R.links // linkColour l.val.val.val≠c}) => A l) inferInstance
lemma outside_le (c : Fin 4 × ZMod 2) : R.outside c≤(inferInstance : MeasurableSpace R.Field) :=
  (show Measurable (fun (A : R.Field) (l : {l : R.links // linkColour l.val.val.val≠c}) => A l) by fun_prop).comap_le

def project (c : Fin 4 × ZMod 2) (F : C(R.Field,ℝ)) : C(R.Field,ℝ) := by
  have := closedBallProbability_probability (E := Vector) R.radius_pos
  exact WilsonPinnedIntegral.weightedProject (closedBallProbability (E := Vector) R.r)
    R.weight R.weight_pos (R.colourClass c)ᶜ F
lemma project_condExp (c : Fin 4 × ZMod 2) (F : C(R.Field,ℝ)) :
    (R.project c F : R.Field → ℝ)=ᵐ[R.law] MeasureTheory.condExp (R.outside c) R.law F := by
  exact R.kernel.project_condExp c F

lemma memLp (F : C(R.Field,ℝ)) (p : ENNReal) : MemLp F p R.law := by
  exact R.kernel.memLp F p

def heatBath (F : C(R.Field,ℝ)) : C(R.Field,ℝ) :=
  (8 : ℝ)⁻¹ • ∑c : Fin 4 × ZMod 2,R.project c F
lemma heatBath_condExp (F : C(R.Field,ℝ)) :
    (R.heatBath F : R.Field → ℝ)=ᵐ[R.law] averageCondExp (μ := R.law) R.outside F := by
  exact R.kernel.heatBath_condExp F

lemma variance_heatBath (F : C(R.Field,ℝ)) :
    variance (R.heatBath F) R.law≤Real.exp (-heatBathRate)*variance F R.law := by
  have := R.probability
  have := frozenSmallFieldLaw_probability_of_exterior_le R.n R.β R.radius_pos R.radius_le R.links R.exterior R.exterior_le
  have hF := R.memLp F 2
  have hAT := variance_contract_pullback R.measurePreserving_law
    (measurableEmbedding_closedBallPiInclusion R.r) (frozenColourOutside R.n R.links)
    (frozenColourOutside_le R.n R.links) tensorizationConstant
    (fun G hG => frozenSmallFieldLaw_approximate_tensorization R.n R.coupling R.radius_pos R.radius_le R.links R.exterior R.exterior_le G hG)
    F F.continuous.measurable hF
  have he (c : Fin 4 × ZMod 2) : MeasurableSpace.comap (closedBallPiInclusion R.r)
      (frozenColourOutside R.n R.links c)=R.outside c :=
    comap_closedBallPiInclusion_subtype R.r (fun l : R.links => linkColour l.val.val.val≠c)
  simp_rw [he] at hAT
  rw [variance_congr (R.heatBath_condExp F)]
  have h := variance_averageCondExp_le_exp R.outside R.outside_le F hF tensorizationConstant_pos hAT
  norm_num only [Fintype.card_prod,Fintype.card_fin,ZMod.card,Nat.cast_mul,Nat.cast_ofNat] at h
  simpa only [heatBathRate,neg_div] using h
lemma variance_iterate (F : C(R.Field,ℝ)) (k : ℕ) :
    variance (R.heatBath^[k] F) R.law≤Real.exp (-heatBathRate*k)*variance F R.law := by
  exact R.kernel.variance_iterate heatBathRate R.variance_heatBath F k

/-- The exact Hamiltonian after fixing the specified exterior. -/
def energy (X : R.links → Vector) : ℝ :=
  hamiltonian R.n R.β 1 (freezeCoordinates R.links R.exterior X)

lemma colour_increment (c : Fin 4 × ZMod 2) (B : R.links → Vector) (hB : ‖B‖≤R.r)
    (A : R.colourClass c → Vector) (hA : ‖A‖≤R.r) :
    R.energy (freezeCoordinates (R.colourClass c) B A)-R.energy (freezeCoordinates (R.colourClass c) B 0)=
      ∑j : R.colourClass c,(R.energy (freezeCoordinates (R.colourClass c) B (Pi.single j (A j)))-
        R.energy (freezeCoordinates (R.colourClass c) B 0)) := by
  let t := R.colourClass c
  let t' := t.map (Function.Embedding.subtype (fun l : CoTreeLink R.n => l∈R.links))
  let e : t ≃ t' := Finset.equivMap (Function.Embedding.subtype _) t
  let E := MeasurableEquiv.piCongrLeft (fun _ : t' => Vector) e
  let b := freezeCoordinates R.links R.exterior B
  have hb : ‖b‖≤2*R.r := norm_freezeCoordinates_le R.links R.exterior B
    (by linarith [R.radius_pos]) (hB.trans (by linarith [R.radius_pos])) R.exterior_le
  have hcol (l : CoTreeLink R.n) (hl : l∈t') : linkColour l.val.val=c := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hl
    exact (Finset.mem_filter.mp hj).2
  have hEval (X : t → Vector) (j : t) : E X (e j)=X j :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : t' => Vector) e X j
  have hE0 : E 0=0 := by
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [hEval]
    rfl
  have hEs (j : t) (v : Vector) : E (Pi.single j v)=Pi.single (e j) v := by
    funext i
    obtain ⟨k,rfl⟩ := e.surjective i
    rw [hEval]
    by_cases hk : k=j
    · subst k
      simp
    · have he : e k≠e j := e.injective.ne hk
      simp [hk,he]
  have hEA : ‖E A‖≤2*R.r := by
    apply (pi_norm_le_iff_of_nonneg (by linarith [R.radius_pos] : 0≤2*R.r)).mpr
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [hEval]
    exact (norm_le_pi_norm A i).trans (hA.trans (by linarith [R.radius_pos]))
  have h := hamiltonian_colour_increment R.n R.β t' b c hcol
    (by linarith [R.radius_pos]) R.twice_radius_pi
    (fun l _ => (norm_le_pi_norm b l).trans hb) (E A) hEA
  have hfr (X : t → Vector) :
      freezeCoordinates R.links R.exterior (freezeCoordinates t B X)=freezeCoordinates t' b (E X) :=
    freezeCoordinates_nested R.links t R.exterior B X
  change hamiltonian R.n R.β 1 (freezeCoordinates R.links R.exterior (freezeCoordinates t B A))-
      hamiltonian R.n R.β 1 (freezeCoordinates R.links R.exterior (freezeCoordinates t B 0))=
    ∑j : t,(hamiltonian R.n R.β 1 (freezeCoordinates R.links R.exterior (freezeCoordinates t B (Pi.single j (A j))))-
      hamiltonian R.n R.β 1 (freezeCoordinates R.links R.exterior (freezeCoordinates t B 0)))
  simp_rw [hfr,hE0,hEs]
  rw [h]
  exact (e.sum_comp (fun j : t' => hamiltonian R.n R.β 1 (freezeCoordinates t' b (Pi.single j (E A j)))-
    hamiltonian R.n R.β 1 (freezeCoordinates t' b 0))).symm.trans (by simp only [hEval])

def colourLaw (c : Fin 4 × ZMod 2) (B : R.Field) (j : R.colourClass c) :
    Measure (Metric.closedBall (0 : Vector) R.r) :=
  WilsonPinnedIntegral.singleCoordinateLaw (closedBallProbability (E := Vector) R.r)
    R.weight (R.colourClass c) (compactZero R.radius_pos.le) B j
lemma colourLaw_probability (c : Fin 4 × ZMod 2) (B : R.Field) (j : R.colourClass c) :
    IsProbabilityMeasure (R.colourLaw c B j) := by
  exact R.kernel.colourLaw_probability c B j

lemma colourLaw_eq (c : Fin 4 × ZMod 2) (B : R.Field) (j : R.colourClass c) :
    R.colourLaw c B j=(closedBallProbability (E := Vector) R.r).tilted (fun v =>
      -(R.energy (freezeCoordinates (R.colourClass c) (closedBallPiInclusion R.r B) (Pi.single j v.val))-
        R.energy (freezeCoordinates (R.colourClass c) (closedBallPiInclusion R.r B) 0))) := by
  unfold colourLaw WilsonPinnedIntegral.singleCoordinateLaw
  simp only [weight,field,energy,ContinuousMap.coe_mk,Real.log_exp,closedBallPiInclusion_updateFinset,
    closedBallPiInclusion_compactZero,closedBallPiInclusion_update_compactZero]
  congr 1
  funext v
  ring
lemma project_eq_pi (c : Fin 4 × ZMod 2) (F : C(R.Field,ℝ)) (B : R.Field) :
    R.project c F B=∫A,F (Function.updateFinset B (R.colourClass c) A) ∂Measure.pi (R.colourLaw c B) := by
  have := closedBallProbability_probability (E := Vector) R.radius_pos
  apply WilsonPinnedIntegral.weightedProject_eq_pi_of_increment _ _ R.weight_pos
    (R.colourClass c) (compactZero R.radius_pos.le) F B
  intro A
  simp only [weight,field,ContinuousMap.coe_mk,Real.log_exp,closedBallPiInclusion_updateFinset,
    closedBallPiInclusion_compactZero,closedBallPiInclusion_update_compactZero]
  have h := R.colour_increment c (closedBallPiInclusion R.r B) (closedBallPiInclusion_norm_le R.radius_pos.le B)
    (closedBallPiInclusion R.r A) (closedBallPiInclusion_norm_le R.radius_pos.le A)
  have hs := congrArg Neg.neg h
  simp only [←Finset.sum_neg_distrib,neg_sub] at hs
  simpa only [neg_sub_neg,closedBallPiInclusion,energy] using hs

lemma frozen_singleton_nested (c : Fin 4 × ZMod 2) (B : R.links → Vector)
    (j : R.colourClass c) (v : Vector) :
    freezeCoordinates {j.val.val}
        (freezeCoordinates R.links R.exterior (freezeCoordinates (R.colourClass c) B 0)) (fun _ => v)=
      freezeCoordinates R.links R.exterior (freezeCoordinates (R.colourClass c) B (Pi.single j v)) := by
  funext k
  by_cases hk : k∈R.links
  · by_cases he : k=j.val.val
    · subst k
      simp [freezeCoordinates_apply,j.val.property,j.property]
    · have hne : (⟨k,hk⟩ : R.links)≠j.val := fun h => he (congrArg Subtype.val h)
      by_cases ht : (⟨k,hk⟩ : R.links)∈R.colourClass c
      · have hj : (⟨⟨k,hk⟩,ht⟩ : R.colourClass c)≠j := fun h => hne (congrArg Subtype.val h)
        simp [freezeCoordinates_apply,hk,he,ht,Pi.single_apply,hj]
      · simp [freezeCoordinates_apply,hk,he,ht]
  · have he : k≠j.val.val := fun h => hk (h ▸ j.val.property)
    simp [freezeCoordinates_apply,hk,he]

lemma frozen_singleton_nested_zero (c : Fin 4 × ZMod 2) (B : R.links → Vector)
    (j : R.colourClass c) :
    freezeCoordinates {j.val.val}
        (freezeCoordinates R.links R.exterior (freezeCoordinates (R.colourClass c) B 0)) 0=
      freezeCoordinates R.links R.exterior (freezeCoordinates (R.colourClass c) B 0) := by
  change freezeCoordinates {j.val.val}
    (freezeCoordinates R.links R.exterior (freezeCoordinates (R.colourClass c) B 0)) (fun _ => (0 : Vector))=_
  rw [R.frozen_singleton_nested c B j 0]
  simp only [Pi.single_zero]

lemma colourLaw_local (c : Fin 4 × ZMod 2) (B B' : R.Field) (j : R.colourClass c)
    (hnear : ∀k : R.links,dist j.val.val.val.val k.val.val.val≤1→B k=B' k) :
    R.colourLaw c B j=R.colourLaw c B' j := by
  rw [colourLaw_eq,colourLaw_eq]
  apply tilted_congr
  apply ae_of_all
  intro v
  let t := R.colourClass c
  let b := freezeCoordinates R.links R.exterior (freezeCoordinates t (closedBallPiInclusion R.r B) 0)
  let b' := freezeCoordinates R.links R.exterior (freezeCoordinates t (closedBallPiInclusion R.r B') 0)
  have hn (Y : R.Field) (l : CoTreeLink R.n) :
      ‖freezeCoordinates R.links R.exterior (freezeCoordinates t (closedBallPiInclusion R.r Y) 0) l‖<Real.pi := by
    have h := R.field_chart (Function.updateFinset Y t (fun _ => compactZero R.radius_pos.le)) l
    simpa only [field,closedBallPiInclusion_updateFinset,closedBallPiInclusion_compactZero] using h
  have he := frozen_hamiltonian_increment_local_of_chart R.n R.β {j.val.val} b b' R.radius_pos R.radius_pi
    (fun l _ => hn B l) (fun l _ => hn B' l)
    (by
      intro l hl k _ hdist
      have hl' : l=j.val.val := by simpa using hl
      subst l
      by_cases hk : k∈R.links
      · by_cases ht : (⟨k,hk⟩ : R.links)∈t
        · simp only [b,b',freezeCoordinates_apply,dite_eq_left hk,dite_eq_left ht,Pi.zero_apply]
        · simp only [b,b',freezeCoordinates_apply,dite_eq_left hk,dite_eq_right ht,closedBallPiInclusion]
          exact congrArg Subtype.val (hnear ⟨k,hk⟩ hdist)
      · simp only [b,b',freezeCoordinates_apply,dite_eq_right hk])
    (fun _ => v.val) (by simpa only [pi_norm_const] using
      (show ‖v.val‖≤R.r by simpa only [Metric.mem_closedBall,dist_zero_right] using v.property))
  dsimp only [b,b'] at he
  rw [R.frozen_singleton_nested c _ j v.val,R.frozen_singleton_nested_zero c _ j,
    R.frozen_singleton_nested c _ j v.val,R.frozen_singleton_nested_zero c _ j] at he
  exact congrArg Neg.neg he
/-- Exact locality is discharged from the actual Wilson action and Haar law. -/
lemma kernel_locality : R.kernel.Locality :=
  ⟨R.project_eq_pi,R.colourLaw_local⟩

/-- One update only adds neighbours of coordinates already used by its mark. -/
theorem project_dependsOn (c : Fin 4 × ZMod 2) (S T : Finset (R.links))
    (hST : ∀j∈S,∀k : R.links,dist j.val.val.val k.val.val.val≤1→k∈T)
    (F : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn S F) :
    WilsonLocalResponse.DependsOn T (project R c F) := by
  exact R.kernel.project_dependsOn R.kernel_locality c S T hST F hF

/-- The co-tree coordinates in an original fine-lattice metric ball. -/
def ball (radius : ℝ) (l : Link 4 (doubleIndex R.n)) : Finset (R.links) :=
  Finset.univ.filter (fun j => dist l j.val.val.val≤radius)

@[simp] lemma mem_ball (radius : ℝ) (l : Link 4 (doubleIndex R.n)) (j : R.links) :
    j∈ball R radius l ↔ dist l j.val.val.val≤radius := by simp [ball]

theorem project_ball (c : Fin 4 × ZMod 2) (radius : ℝ) (l : Link 4 (doubleIndex R.n))
    (F : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn (ball R radius l) F) :
    WilsonLocalResponse.DependsOn (ball R (radius+1) l) (project R c F) := by
  exact R.kernel.project_ball R.kernel_locality c radius l F hF

theorem heatBath_ball (radius : ℝ) (l : Link 4 (doubleIndex R.n))
    (F : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn (ball R radius l) F) :
    WilsonLocalResponse.DependsOn (ball R (radius+1) l) (heatBath R F) := by
  exact R.kernel.heatBath_ball R.kernel_locality radius l F hF

/-- Exact finite propagation under any number of updates. -/
theorem heatBath_iterate_ball (radius : ℝ) (l : Link 4 (doubleIndex R.n))
    (F : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn (ball R radius l) F) (k : ℕ) :
    WilsonLocalResponse.DependsOn (ball R (radius+k) l) ((heatBath R)^[k] F) := by
  exact R.kernel.heatBath_iterate_ball R.kernel_locality radius l F hF k

/-- On a colour update, marks with disjoint original supports factor exactly. -/
theorem project_mul_of_disjoint (c : Fin 4 × ZMod 2) (S T : Finset (R.links)) (hST : Disjoint S T)
    (F G : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn S F)
    (hG : WilsonLocalResponse.DependsOn T G) :
    project R c (F*G)=
      project R c F*project R c G := by
  exact R.kernel.project_mul_of_disjoint R.kernel_locality c S T hST F G hF hG

/-! ## Early covariance cancellation -/

/-- The exact covariance correction vanishes for marks with disjoint supports. -/
theorem covariance_project_of_disjoint (c : Fin 4 × ZMod 2) (S T : Finset (R.links)) (hST : Disjoint S T)
    (F G : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn S F)
    (hG : WilsonLocalResponse.DependsOn T G) :
    covariance F G (law R)=covariance (project R c F) G (law R) := by
  exact R.kernel.covariance_project_of_disjoint R.kernel_locality c S T hST F G hF hG

lemma covariance_heatBath_of_disjoint (S T : Finset (R.links)) (hST : Disjoint S T)
    (F G : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn S F)
    (hG : WilsonLocalResponse.DependsOn T G) :
    covariance F G (law R)=covariance (heatBath R F) G (law R) := by
  exact R.kernel.covariance_heatBath_of_disjoint R.kernel_locality S T hST F G hF hG

lemma ball_disjoint (radius S : ℝ) (l k : Link 4 (doubleIndex R.n))
    (h : radius+S<dist l k) : Disjoint (ball R radius l) (ball R S k) := by
  exact R.kernel.ball_disjoint radius S l k h

/-- Until the propagated support meets the other mark, all early covariance
corrections vanish under the actual conditional laws. -/
theorem covariance_iterate_early (radius S : ℝ) (l k : Link 4 (doubleIndex R.n))
    (F G : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn (ball R radius l) F)
    (hG : WilsonLocalResponse.DependsOn (ball R S k) G) (j : ℕ)
    (hsep : ∀i : ℕ,i < j → radius+i+S<dist l k) :
    covariance F G (law R)=covariance ((heatBath R)^[j] F) G (law R) := by
  exact R.kernel.covariance_iterate_early R.kernel_locality radius S l k F G hF hG j hsep

/-- Keeping two variance budgets separately preserves thermal scaling in
boundary response: the interior variance is O(1/beta), the score variance O(beta). -/
theorem covariance_decay_two_budgets
    (l k : Link 4 (doubleIndex R.n)) (F G : C(R.Field,ℝ))
    (hF : WilsonLocalResponse.DependsOn (R.ball 1 l) F)
    (hG : WilsonLocalResponse.DependsOn (R.ball 1 k) G)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B) (hVF : variance F R.law≤A)
    (hVG : variance G R.law≤B) :
    |covariance F G R.law|≤
      (Real.sqrt (A*B)*Real.exp (heatBathRate/2))*Real.exp (-covarianceRate*dist l k) := by
  exact R.kernel.covariance_decay_two_budgets R.kernel_locality heatBathRate heatBathRate_pos
    R.variance_heatBath l k F G hF hG hA hB hVF hVG

/-- Spatial decay for the exact frozen-region Wilson law. -/
theorem covariance_decay
    (l k : Link 4 (doubleIndex R.n)) (F G : C(R.Field,ℝ))
    (hF : WilsonLocalResponse.DependsOn (R.ball 1 l) F)
    (hG : WilsonLocalResponse.DependsOn (R.ball 1 k) G)
    {C : ℝ} (hC : 0≤C) (hVF : variance F R.law≤C)
    (hVG : variance G R.law≤C) :
    |covariance F G R.law|≤
      (C*Real.exp (heatBathRate/2))*Real.exp (-covarianceRate*dist l k) := by
  exact R.kernel.covariance_decay R.kernel_locality heatBathRate heatBathRate_pos
    R.variance_heatBath l k F G hF hG hC hVF hVG

/-- The actual beta-normalized Wilson plaquette, with the fixed exterior retained. -/
def plaquette (p : Plaquette 4 (doubleIndex R.n)) : C(R.Field,ℝ) :=
  ⟨fun A => R.β*plaquetteAction R.n p (R.field A),
    ((contDiff_plaquetteAction R.n p).continuous.comp R.continuous_field).const_mul R.β⟩
lemma plaquette_ball (p : Plaquette 4 (doubleIndex R.n)) :
    WilsonLocalResponse.DependsOn (R.ball 1 (linkAt p 0)) (R.plaquette p) := by
  intro A B hAB
  change R.β*logarithmicPlaquette (plaquetteField R.n p (R.field A))=
    R.β*logarithmicPlaquette (plaquetteField R.n p (R.field B))
  apply congrArg (fun X : PlaquetteVector => R.β*logarithmicPlaquette X)
  apply plaquetteField_congr
  intro j hj
  by_cases hs : j∈R.links
  · have hd : dist (linkAt p 0) j.val.val≤1 := by
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hj
      rw [←hi]
      exact WilsonMaxwellBlock.Spatial.dist_boundary_le p 0 i
    have he := hAB ⟨j,hs⟩ ((R.mem_ball 1 (linkAt p 0) ⟨j,hs⟩).mpr hd)
    simpa only [field,freezeCoordinates_apply,dite_eq_left hs,closedBallPiInclusion] using congrArg Subtype.val he
  · simp only [field,freezeCoordinates_apply,dite_eq_right hs]

/-- Shifted means remain in the observable budget; this is not a centred-law claim. -/
def plaquetteBudget (p : Plaquette 4 (doubleIndex R.n)) : ℝ :=
  frozenPlaquetteBudget R.n R.β R.r R.links R.exterior p
lemma plaquetteBudget_nonneg (p : Plaquette 4 (doubleIndex R.n)) : 0≤R.plaquetteBudget p := by
  have hβ : 0<R.β := couplingThreshold_pos.trans_le R.coupling
  have hg : 0≤plaquetteGradientMajorant R.n p (frozenMeanField R.n R.β R.r R.links R.exterior) := by
    unfold plaquetteGradientMajorant
    positivity
  exact add_nonneg plaquetteVarianceConstant_pos.le (mul_nonneg (mul_nonneg (by norm_num) hβ.le) hg)
lemma plaquette_variance_le (hb : ∀l∉R.links,‖R.exterior l‖≤R.r)
    (p : Plaquette 4 (doubleIndex R.n)) : variance (R.plaquette p) R.law≤R.plaquetteBudget p := by
  have h := R.measurePreserving_law.variance_fun_comp
    ((((contDiff_plaquetteAction R.n p).continuous.comp
      (contDiff_freezeCoordinates R.links R.exterior (k := 2)).continuous).const_mul R.β).aemeasurable)
  rw [show variance (R.plaquette p) R.law=
    variance (fun A => R.β*plaquetteAction R.n p (freezeCoordinates R.links R.exterior A))
      (frozenSmallFieldLaw R.n R.β R.r R.links R.exterior) from h]
  exact frozenSmallFieldLaw_plaquette_variance_le R.n R.coupling R.radius_pos R.radius_le
    R.links R.exterior hb p

/-- Local Wilson energy covariance, including coincident and nearby plaquettes. -/
theorem plaquette_covariance_decay (hb : ∀l∉R.links,‖R.exterior l‖≤R.r)
    (p q : Plaquette 4 (doubleIndex R.n)) :
    |covariance (R.plaquette p) (R.plaquette q) R.law|≤
      ((R.plaquetteBudget p+R.plaquetteBudget q)*Real.exp (heatBathRate/2))*
        Real.exp (-covarianceRate*WilsonMaxwellBlock.Spatial.separation p q) :=
  R.covariance_decay (linkAt p 0) (linkAt q 0) (R.plaquette p) (R.plaquette q)
    (R.plaquette_ball p) (R.plaquette_ball q)
    (add_nonneg (R.plaquetteBudget_nonneg p) (R.plaquetteBudget_nonneg q))
    ((R.plaquette_variance_le hb p).trans (le_add_of_nonneg_right (R.plaquetteBudget_nonneg q)))
    ((R.plaquette_variance_le hb q).trans (le_add_of_nonneg_left (R.plaquetteBudget_nonneg p)))

/-- The full Wilson Hamiltonian score at one link. -/
def score (j : CoTreeLink R.n) (v : Vector) : C(R.Field,ℝ) :=
  ⟨fun A => fderiv ℝ (hamiltonian R.n R.β 1) (R.field A) (Pi.single j v),by
    apply continuous_iff_continuousAt.mpr
    intro A
    have hc := (contDiffAt_hamiltonian_identity R.n R.β (R.field_chart A)).continuousAt_fderiv (by simp)
    exact ((hc.comp R.continuous_field.continuousAt).clm_apply continuousAt_const)⟩
lemma score_ball (j : CoTreeLink R.n) (v : Vector) :
    WilsonLocalResponse.DependsOn (R.ball 1 j.val.val) (R.score j v) := by
  intro A B hAB
  apply hamiltonian_score_local R.n R.β (R.field A) (R.field B) (R.field_chart A) (R.field_chart B) j v
  intro k hk
  by_cases hs : k∈R.links
  · have he := hAB ⟨k,hs⟩ ((R.mem_ball 1 j.val.val ⟨k,hs⟩).mpr hk)
    simpa only [field,freezeCoordinates_apply,dite_eq_left hs,closedBallPiInclusion] using congrArg Subtype.val he
  · simp only [field,freezeCoordinates_apply,dite_eq_right hs]
lemma score_variance_le (j : CoTreeLink R.n) (v : Vector) :
    variance (R.score j v) R.law≤512*R.β*‖v‖^2 := by
  have hscore : Measurable (fun A => fderiv ℝ (hamiltonian R.n R.β 1) (freezeCoordinates R.links R.exterior A) (Pi.single j v)) := by
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j v)).continuous.measurable.comp
      ((measurable_fderiv (𝕜 := ℝ) (f := hamiltonian R.n R.β 1)).comp
        (contDiff_freezeCoordinates R.links R.exterior (k := 2)).continuous.measurable)
  have hm := R.measurePreserving_law.variance_fun_comp hscore.aemeasurable
  rw [show variance (R.score j v) R.law=
    variance (fun A => fderiv ℝ (hamiltonian R.n R.β 1) (freezeCoordinates R.links R.exterior A) (Pi.single j v))
      (frozenSmallFieldLaw R.n R.β R.r R.links R.exterior) from hm]
  have h := frozenSmallFieldLaw_score_variance_le R.n R.coupling R.radius_pos R.radius_le
    R.links R.exterior R.exterior_le (Pi.single j v)
  have hs : (∑l : CoTreeLink R.n,‖(Pi.single j v : LogField R.n) l‖^2)=‖v‖^2 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  simpa only [hs] using h

/-- The conditional score covariance has the correct thermal scaling and
exponential spatial decay, including coincident links. -/
theorem score_covariance_decay (j k : CoTreeLink R.n) (v w : Vector) :
    |covariance (R.score j v) (R.score k w) R.law|≤
      ((512*R.β*‖v‖*‖w‖)*Real.exp (heatBathRate/2))*
        Real.exp (-covarianceRate*dist j.val.val k.val.val) := by
  have hβ := couplingThreshold_pos.trans_le R.coupling
  have h := R.covariance_decay_two_budgets j.val.val k.val.val (R.score j v) (R.score k w)
    (R.score_ball j v) (R.score_ball k w) (by positivity) (by positivity)
    (R.score_variance_le j v) (R.score_variance_le k w)
  have he : (512*R.β*‖v‖^2)*(512*R.β*‖w‖^2)=(512*R.β*‖v‖*‖w‖)^2 := by ring
  rw [he,Real.sqrt_sq (by positivity)] at h
  exact h

/-- Direct action curvature in the mixed logarithmic response. -/
def hessianContact (j k : CoTreeLink R.n) (v w : Vector) : C(R.Field,ℝ) :=
  ⟨fun A => fderiv ℝ (fderiv ℝ (hamiltonian R.n R.β 1)) (R.field A) (Pi.single j v) (Pi.single k w),by
    apply continuous_iff_continuousAt.mpr
    intro A
    have hc := ((contDiffAt_hamiltonian_identity R.n R.β (R.field_chart A)).fderiv_right
      (by simp : (2:ℕ∞ω)+1≤ω)).continuousAt_fderiv (by norm_num)
    exact (((hc.comp R.continuous_field.continuousAt).clm_apply continuousAt_const).clm_apply continuousAt_const)⟩

/-- Exact mixed boundary derivative: expected contact minus score covariance. -/
theorem hessian_frozenLogPartition (j k : CoTreeLink R.n)
    (hj : j∉R.links) (hk : k∉R.links) (v w : Vector) :
    fderiv ℝ (fderiv ℝ (frozenLogPartition R.n R.β R.r R.links)) R.exterior
      (Pi.single j v) (Pi.single k w)=
      (∫A,R.hessianContact j k v w A ∂R.law)-covariance (R.score j v) (R.score k w) R.law := by
  have hH : ∀A : LogField R.n,‖A‖<Real.pi→ContDiffAt ℝ 2 (hamiltonian R.n R.β 1) A := by
    intro A hA
    exact (contDiffAt_hamiltonian_identity R.n R.β (fun l =>
      (norm_le_pi_norm A l).trans_lt hA)).of_le (by simp)
  have hBR : max R.r (2*R.r)<Real.pi := by
    rw [max_eq_right (by linarith [R.radius_pos])]
    exact R.twice_radius_pi
  have h := hessian_frozen_log_partition_of_local R.radius_pos hBR
    (hamiltonian R.n R.β 1) hH R.links R.exterior R.exterior_le (Pi.single j v) (Pi.single k w)
  have he (l : CoTreeLink R.n) (hl : l∉R.links) (z : Vector) :
      freezeCoordinates R.links (Pi.single l z : LogField R.n) 0=Pi.single l z := by
    funext i
    by_cases hi : i∈R.links
    · have hil : i≠l := by rintro rfl;exact hl hi
      simp [freezeCoordinates_apply,hi,Pi.single_eq_of_ne hil]
    · simp [freezeCoordinates_apply,hi]
  simp only [he j hj v,he k hk w] at h
  have hi := R.measurePreserving_law.integral_comp
    (measurableEmbedding_closedBallPiInclusion R.r)
    (fun A => fderiv ℝ (fderiv ℝ (hamiltonian R.n R.β 1)) (freezeCoordinates R.links R.exterior A)
      (Pi.single j v) (Pi.single k w))
  have hc := covariance_comp_embedding R.measurePreserving_law
    (measurableEmbedding_closedBallPiInclusion R.r)
    (fun A => fderiv ℝ (hamiltonian R.n R.β 1) (freezeCoordinates R.links R.exterior A) (Pi.single j v))
    (fun A => fderiv ℝ (hamiltonian R.n R.β 1) (freezeCoordinates R.links R.exterior A) (Pi.single k w))
  change fderiv ℝ (fderiv ℝ (frozenLogPartition R.n R.β R.r R.links)) R.exterior
    (Pi.single j v) (Pi.single k w)=_ at h
  simp only [frozenSmallFieldLaw] at hi hc
  rw [←hi,←hc] at h
  exact h

lemma abs_hessianContact_le (j k : CoTreeLink R.n) (v w : Vector) (A : R.Field) :
    |R.hessianContact j k v w A|≤512*R.β*‖v‖*‖w‖ := by
  have hrr := R.radius_le
  have hA : ‖R.field A‖≤actionRadius := (R.field_norm_le A).trans (by
    unfold fluctuationRadius at hrr
    linarith [actionRadius_pos])
  simpa only [hessianContact,ContinuousMap.coe_mk,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one] using
    hamiltonian_hessian_mixed_bound R.n R.coupling hA j k v w

lemma hessianContact_eq_zero (j k : CoTreeLink R.n) (v w : Vector) (A : R.Field)
    (hjk : 1<dist j.val.val k.val.val) : R.hessianContact j k v w A=0 := by
  simpa only [hessianContact,ContinuousMap.coe_mk,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one] using
    hamiltonian_hessian_local R.n R.β (R.field A) (R.field_chart A) j k v w hjk

lemma abs_hessianContact_decay (j k : CoTreeLink R.n) (v w : Vector) (A : R.Field) :
    |R.hessianContact j k v w A|≤
      (512*R.β*‖v‖*‖w‖*Real.exp covarianceRate)*Real.exp (-covarianceRate*dist j.val.val k.val.val) := by
  have hβ := couplingThreshold_pos.trans_le R.coupling
  by_cases hdist : 1<dist j.val.val k.val.val
  · rw [R.hessianContact_eq_zero j k v w A hdist,abs_zero]
    positivity
  · apply (R.abs_hessianContact_le j k v w A).trans
    rw [mul_assoc (512*R.β*‖v‖*‖w‖),←Real.exp_add]
    have he : 1≤Real.exp (covarianceRate+-covarianceRate*dist j.val.val k.val.val) :=
      Real.one_le_exp_iff.mpr (by
        have h := covarianceRate_pos
        push Not at hdist
        nlinarith)
    exact le_mul_of_one_le_right (by positivity) he

/-- All near and diagonal contacts are included in this spatial envelope. -/
theorem abs_hessian_frozenLogPartition_le (j k : CoTreeLink R.n)
    (hj : j∉R.links) (hk : k∉R.links) (v w : Vector) :
    |fderiv ℝ (fderiv ℝ (frozenLogPartition R.n R.β R.r R.links)) R.exterior
      (Pi.single j v) (Pi.single k w)|≤
      (512*(Real.exp covarianceRate+Real.exp (heatBathRate/2))*R.β*‖v‖*‖w‖)*
        Real.exp (-covarianceRate*dist j.val.val k.val.val) := by
  have := R.probability
  rw [R.hessian_frozenLogPartition j k hj hk v w]
  have hi : |∫A,R.hessianContact j k v w A ∂R.law|≤
      (512*R.β*‖v‖*‖w‖*Real.exp covarianceRate)*Real.exp (-covarianceRate*dist j.val.val k.val.val) := by
    apply abs_integral_le_integral_abs.trans
    apply (integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) (integrable_const _)
      (ae_of_all _ (R.abs_hessianContact_decay j k v w))).trans_eq
    simp
  exact (abs_sub _ _).trans ((add_le_add hi (R.score_covariance_decay j k v w)).trans_eq (by ring))

/-- The boundary-response rate and beta-normalized row constant precede
volume, region, exterior data and all rotation frames. -/
theorem hessian_frozenLogPartition_weighted_sum (j : CoTreeLink R.n) (hj : j∉R.links)
    (v : Vector) (hv : ‖v‖≤1) (w : CoTreeLink R.n → Vector) (hw : ∀k,‖w k‖≤1) :
    (∑k∈R.linksᶜ,Real.exp (spatialRate*dist j.val.val k.val.val)*
      |fderiv ℝ (fderiv ℝ (frozenLogPartition R.n R.β R.r R.links)) R.exterior
        (Pi.single j v) (Pi.single k (w k))|)≤boundaryPartitionRowConstant*R.β := by
  have hβ := couplingThreshold_pos.trans_le R.coupling
  let C := 512*(Real.exp covarianceRate+Real.exp (heatBathRate/2))*R.β
  have hC : 0≤C := by dsimp only [C];positivity
  have hb (k : CoTreeLink R.n) (hk : k∈R.linksᶜ) :
      Real.exp (spatialRate*dist j.val.val k.val.val)*
        |fderiv ℝ (fderiv ℝ (frozenLogPartition R.n R.β R.r R.links)) R.exterior
          (Pi.single j v) (Pi.single k (w k))|≤C*Real.exp (-spatialRate*dist j.val.val k.val.val) := by
    have hp := R.abs_hessian_frozenLogPartition_le j k hj (Finset.mem_compl.mp hk) v (w k)
    have hp' : |fderiv ℝ (fderiv ℝ (frozenLogPartition R.n R.β R.r R.links)) R.exterior
        (Pi.single j v) (Pi.single k (w k))|≤C*Real.exp (-covarianceRate*dist j.val.val k.val.val) := by
      apply hp.trans
      dsimp only [C]
      calc
        _ ≤ (512*(Real.exp covarianceRate+Real.exp (heatBathRate/2))*R.β*1*1)*
            Real.exp (-covarianceRate*dist j.val.val k.val.val) := by gcongr;exact hw k
        _ = _ := by ring
    apply (mul_le_mul_of_nonneg_left hp' (Real.exp_nonneg _)).trans_eq
    rw [mul_left_comm,←Real.exp_add]
    congr 2
    unfold spatialRate
    ring
  apply (Finset.sum_le_sum (fun k hk => hb k hk)).trans
  rw [←Finset.mul_sum]
  have hs : (∑k∈R.linksᶜ,Real.exp (-spatialRate*dist j.val.val k.val.val))≤exponentialVolumeBound 4 spatialRate := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Real.exp_nonneg _)).trans
    exact sum_exp_coTree_dist_le R.n spatialRate_pos j
  exact (mul_le_mul_of_nonneg_left hs hC).trans_eq (by unfold C boundaryPartitionRowConstant;ring)

/-- The derivative of a conditional interior mean couples to this score.
This spatial estimate keeps the shifted-mean budget explicitly. -/
theorem plaquette_score_covariance_decay (hb : ∀l∉R.links,‖R.exterior l‖≤R.r)
    (p : Plaquette 4 (doubleIndex R.n)) (j : CoTreeLink R.n) (v : Vector) :
    |covariance (R.plaquette p) (R.score j v) R.law|≤
      ((R.plaquetteBudget p+512*R.β*‖v‖^2)*Real.exp (heatBathRate/2))*
        Real.exp (-covarianceRate*dist (linkAt p 0) j.val.val) := by
  have hC : 0≤512*R.β*‖v‖^2 := by have hβ := couplingThreshold_pos.trans_le R.coupling;positivity
  exact R.covariance_decay (linkAt p 0) j.val.val (R.plaquette p) (R.score j v)
    (R.plaquette_ball p) (R.score_ball j v) (add_nonneg (R.plaquetteBudget_nonneg p) hC)
    ((R.plaquette_variance_le hb p).trans (le_add_of_nonneg_right hC))
    ((R.score_variance_le j v).trans (le_add_of_nonneg_left (R.plaquetteBudget_nonneg p)))

/-- The normalized conditional mean of a field observable. -/
def mean (F : LogField R.n → ℝ) (b : LogField R.n) : ℝ :=
  ∫A,F (freezeCoordinates R.links b A) ∂frozenSmallFieldLaw R.n R.β R.r R.links b

def mark (F : LogField R.n → ℝ) (hF : Continuous F) : C(R.Field,ℝ) :=
  ⟨fun A => F (R.field A),hF.comp R.continuous_field⟩

theorem fderiv_mean (hb : ∀l∉R.links,‖R.exterior l‖≤R.r)
    (F : LogField R.n → ℝ) (hF : ContDiff ℝ 2 F)
    (j : CoTreeLink R.n) (hj : j∉R.links) (v : Vector) :
    fderiv ℝ (R.mean F) R.exterior (Pi.single j v)=
      (∫A,fderiv ℝ F (R.field A) (Pi.single j v) ∂R.law)-
      covariance (R.mark F hF.continuous) (R.score j v) R.law := by
  have hR : 2*R.r<1 := by have h := R.radius_le.trans fluctuationRadius_le_one;linarith
  have hH : ∀A : LogField R.n,‖A‖<1→ContDiffAt ℝ 2 (hamiltonian R.n R.β 1) A := by
    intro A hA
    exact (contDiffAt_hamiltonian_identity R.n R.β (fun l =>
      (norm_le_pi_norm A l).trans_lt (hA.trans (by linarith [Real.two_le_pi])))).of_le (by simp)
  have h := fderiv_frozen_tilted_marked_ball_of_local R.radius_pos hR
    (hamiltonian R.n R.β 1) F hH hF R.links R.exterior hb (Pi.single j v)
  have he : freezeCoordinates R.links (Pi.single j v : LogField R.n) 0=Pi.single j v := by
    funext k
    by_cases hk : k∈R.links
    · have hkj : k≠j := by rintro rfl;exact hj hk
      simp [freezeCoordinates_apply,hk,Pi.single_eq_of_ne hkj]
    · simp [freezeCoordinates_apply,hk]
  simp only [he] at h
  have hi := R.measurePreserving_law.integral_comp
    (measurableEmbedding_closedBallPiInclusion R.r)
    (fun A => fderiv ℝ F (freezeCoordinates R.links R.exterior A) (Pi.single j v))
  have hc := covariance_comp_embedding R.measurePreserving_law
    (measurableEmbedding_closedBallPiInclusion R.r)
    (fun A => F (freezeCoordinates R.links R.exterior A))
    (fun A => fderiv ℝ (hamiltonian R.n R.β 1) (freezeCoordinates R.links R.exterior A) (Pi.single j v))
  change fderiv ℝ (R.mean F) R.exterior (Pi.single j v)=_ at h
  simp only [frozenSmallFieldLaw] at hi hc
  rw [←hi,←hc] at h
  exact h


/-- The actual normalized conditional mean as the exterior varies. -/
def plaquetteMean (p : Plaquette 4 (doubleIndex R.n)) (b : LogField R.n) : ℝ :=
  ∫A,R.β*plaquetteAction R.n p (freezeCoordinates R.links b A)
    ∂frozenSmallFieldLaw R.n R.β R.r R.links b

/-- Exact boundary response includes both the direct contact and the covariance
with the Hamiltonian score, under the same normalized Wilson law. -/
theorem fderiv_plaquetteMean (hb : ∀l∉R.links,‖R.exterior l‖≤R.r)
    (p : Plaquette 4 (doubleIndex R.n)) (j : CoTreeLink R.n) (hj : j∉R.links) (v : Vector) :
    fderiv ℝ (R.plaquetteMean p) R.exterior (Pi.single j v)=
      (∫A,R.β*fderiv ℝ (plaquetteAction R.n p) (R.field A) (Pi.single j v) ∂R.law)-
      covariance (R.plaquette p) (R.score j v) R.law := by
  have hF : ContDiff ℝ 2 (fun A : LogField R.n => R.β*plaquetteAction R.n p A) :=
    (contDiff_const.mul (contDiff_plaquetteAction R.n p)).of_le (by simp)
  have h := R.fderiv_mean hb _ hF j hj v
  have hd (A : LogField R.n) :
      fderiv ℝ (fun B => R.β*plaquetteAction R.n p B) A=
      R.β • fderiv ℝ (plaquetteAction R.n p) A :=
    fderiv_const_mul ((contDiff_plaquetteAction R.n p).differentiable (by simp) A) R.β
  simp_rw [hd,smul_apply,smul_eq_mul] at h
  exact h

lemma plaquetteAction_fderiv_single_eq_zero (p : Plaquette 4 (doubleIndex R.n))
    (j : CoTreeLink R.n) (hj : j.val.val∉support p) (v : Vector) (A : LogField R.n) :
    fderiv ℝ (plaquetteAction R.n p) A (Pi.single j v)=0 := by
  have hd := ((contDiff_logarithmicPlaquette.differentiable (by simp) _).hasFDerivAt.comp A
    (plaquetteField R.n p).hasFDerivAt).fderiv
  change fderiv ℝ (plaquetteAction R.n p) A=_ at hd
  rw [hd,ContinuousLinearMap.coe_comp,Function.comp_apply,plaquetteField_single_zero R.n p j v hj,map_zero]

/-- Away from the plaquette support the contact is zero. The remaining
boundary response decays in the original fine-lattice distance. -/
theorem abs_fderiv_plaquetteMean_le (hb : ∀l∉R.links,‖R.exterior l‖≤R.r)
    (p : Plaquette 4 (doubleIndex R.n)) (j : CoTreeLink R.n) (hj : j∉R.links)
    (hp : j.val.val∉support p) (v : Vector) :
    |fderiv ℝ (R.plaquetteMean p) R.exterior (Pi.single j v)|≤
      ((R.plaquetteBudget p+512*R.β*‖v‖^2)*Real.exp (heatBathRate/2))*
        Real.exp (-covarianceRate*dist (linkAt p 0) j.val.val) := by
  rw [R.fderiv_plaquetteMean hb p j hj v]
  simp only [R.plaquetteAction_fderiv_single_eq_zero p j hp v,mul_zero,integral_zero,zero_sub,abs_neg]
  exact R.plaquette_score_covariance_decay hb p j v


def coordinate (l : R.links) (i : Fin 3) : C(R.Field,ℝ) :=
  ⟨fun A => (A l).val i,by fun_prop⟩
lemma coordinate_ball (l : R.links) (i : Fin 3) :
    WilsonLocalResponse.DependsOn (R.ball 1 l.val.val.val) (R.coordinate l i) := by
  intro A B hAB
  have h := hAB l ((R.mem_ball _ _ _).mpr (by simp))
  exact congrArg (fun u : Metric.closedBall (0:Vector) R.r => u.val i) h
lemma coordinate_variance_le (hb : ∀l∉R.links,‖R.exterior l‖≤R.r) (l : R.links) (i : Fin 3) :
    variance (R.coordinate l i) R.law≤16384/R.β := by
  have h := R.measurePreserving_law.variance_fun_comp
    (show Measurable (fun A : R.links → Vector => A l i) by fun_prop).aemeasurable
  change variance (R.coordinate l i) R.law=_ at h
  rw [h]
  exact frozenSmallFieldLaw_coordinate_variance_le R.n R.coupling R.radius_pos R.radius_le
    R.links R.exterior hb l i

/-- The beta factors cancel between the coordinate and score variances.
This influence constant is fixed before volume, coupling and exterior data. -/
theorem coordinate_score_covariance_le (hb : ∀l∉R.links,‖R.exterior l‖≤R.r)
    (l : R.links) (i : Fin 3) (j : CoTreeLink R.n) (v : Vector) :
    |covariance (R.coordinate l i) (R.score j v) R.law|≤
      (4096*‖v‖*Real.exp (heatBathRate/2))*Real.exp (-covarianceRate*dist l.val.val.val j.val.val) := by
  have hβ : 0<R.β := couplingThreshold_pos.trans_le R.coupling
  have h := R.covariance_decay_two_budgets l.val.val.val j.val.val
    (R.coordinate l i) (R.score j v) (R.coordinate_ball l i) (R.score_ball j v)
    (by positivity : 0≤16384/R.β) (by positivity : 0≤512*R.β*‖v‖^2)
    (R.coordinate_variance_le hb l i) (R.score_variance_le j v)
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  have he : (16384/R.β)*(512*R.β*‖v‖^2)=8388608*‖v‖^2 := by field_simp;ring
  rw [he,Real.sqrt_mul (by norm_num),Real.sqrt_sq (norm_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩

/-- True derivative of an interior coordinate mean with respect to one
exterior logarithmic coordinate. Its spatial envelope is uniform in beta. -/
theorem abs_fderiv_coordinateMean_le (hb : ∀l∉R.links,‖R.exterior l‖≤R.r)
    (l : R.links) (i : Fin 3) (j : CoTreeLink R.n) (hj : j∉R.links) (v : Vector) :
    |fderiv ℝ (R.mean (blockCoordinate l.val i)) R.exterior (Pi.single j v)|≤
      (4096*‖v‖*Real.exp (heatBathRate/2))*Real.exp (-covarianceRate*dist l.val.val.val j.val.val) := by
  rw [R.fderiv_mean hb _ (blockCoordinate l.val i).contDiff j hj v]
  have hjl : l.val≠j := by rintro he;exact hj (he ▸ l.property)
  have hz (A : R.Field) : fderiv ℝ (blockCoordinate l.val i) (R.field A) (Pi.single j v)=0 := by
    rw [ContinuousLinearMap.fderiv]
    simp [blockCoordinate,Pi.single_eq_of_ne hjl]
  have hm : R.mark (blockCoordinate l.val i) (blockCoordinate l.val i).continuous=R.coordinate l i := by
    ext A
    simp [mark,coordinate,field,blockCoordinate,freezeCoordinates_apply,l.property,closedBallPiInclusion]
  simp only [hz,integral_zero,zero_sub,abs_neg,hm]
  exact R.coordinate_score_covariance_le hb l i j v

lemma contDiffAt_mean (hb : ∀l∉R.links,‖R.exterior l‖≤R.r)
    (F : LogField R.n → ℝ) (hF : ContDiff ℝ 2 F) :
    ContDiffAt ℝ 2 (R.mean F) R.exterior := by
  have hR : max R.r R.r<1 := by
    have h := R.radius_le.trans fluctuationRadius_le_one
    rw [max_self]
    linarith [R.radius_pos]
  have hH : ∀A : LogField R.n,‖A‖<1→ContDiffAt ℝ 2 (hamiltonian R.n R.β 1) A := by
    intro A hA
    exact (contDiffAt_hamiltonian_identity R.n R.β (fun l =>
      (norm_le_pi_norm A l).trans_lt (hA.trans (by linarith [Real.two_le_pi])))).of_le (by simp)
  exact (smooth_frozen_tilted_marked_ball_of_local R.radius_pos hR
    (hamiltonian R.n R.β 1) F hH hF R.links R.exterior hb).1

lemma mean_eq_collar (b : LogField R.n) (hb : ∀k∉R.links,‖b k‖<Real.pi)
    (F : LogField R.n → ℝ)
    (hF : WilsonLocalResponse.DependsOn (R.links∪interactionCollar R.n R.links) F) :
    R.mean F b=R.mean F (collarExterior R.n R.links b) := by
  unfold mean
  rw [frozenSmallFieldLaw_eq_collar R.n R.β R.links b R.radius_pos R.radius_pi hb]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro A
  apply hF
  intro k hk
  by_cases hks : k∈R.links
  · simp only [freezeCoordinates_apply,dite_eq_left hks]
  · have hkc : k∈interactionCollar R.n R.links := (Finset.mem_union.mp hk).resolve_left hks
    simp only [freezeCoordinates_apply,dite_eq_right hks,collarExterior,ite_eq_left hkc]

/-- The complete derivative of a local normalized mark is unchanged by
removing distant exterior coordinates. A direction outside the collar has
zero response. -/
theorem fderiv_mean_eq_of_collar (b : LogField R.n)
    (hb : ∀k∉R.links,‖b k‖<Real.pi)
    (hcollar : collarExterior R.n R.links b=R.exterior)
    (hR : ∀k∉R.links,‖R.exterior k‖≤R.r)
    (F : LogField R.n → ℝ) (hF : ContDiff ℝ 2 F)
    (hlocal : WilsonLocalResponse.DependsOn (R.links∪interactionCollar R.n R.links) F)
    (j : CoTreeLink R.n) (v : Vector) :
    fderiv ℝ (R.mean F) b (Pi.single j v)=
      if j∈interactionCollar R.n R.links then fderiv ℝ (R.mean F) R.exterior (Pi.single j v) else 0 := by
  let P := collarProjection R.n R.links
  have he : R.mean F=ᶠ[𝓝 b] (R.mean F) ∘ P := by
    filter_upwards [exterior_chart_eventually R.n R.links b hb] with y hy
    simpa only [Function.comp_apply,P,collarProjection_apply] using R.mean_eq_collar y hy F hlocal
  have hpb : P b=R.exterior := (collarProjection_apply R.n R.links b).trans hcollar
  have hd : DifferentiableAt ℝ (R.mean F) (P b) := by
    rw [hpb]
    exact (R.contDiffAt_mean hR F hF).differentiableAt (by norm_num)
  rw [he.fderiv_eq,fderiv_comp b hd P.differentiableAt,ContinuousLinearMap.fderiv]
  simp only [ContinuousLinearMap.coe_comp,Function.comp_apply,hpb,P,collarProjection_single]
  split_ifs <;> simp

lemma plaquette_collar (p : StrongCouplingCrossing.Plaquette 4 (WilsonDyadicGeometry.doubleIndex R.n))
    (hp : ∃l∈R.links,l.val.val∈StrongCouplingCrossing.support p) :
    WilsonLocalResponse.DependsOn (R.links∪interactionCollar R.n R.links)
      (fun A => R.β*plaquetteAction R.n p A) := by
  obtain ⟨l,hl,hpl⟩ := hp
  intro A B hAB
  change R.β*logarithmicPlaquette (plaquetteField R.n p A)=R.β*logarithmicPlaquette (plaquetteField R.n p B)
  apply congrArg (fun X : PlaquetteVector => R.β*logarithmicPlaquette X)
  apply plaquetteField_congr
  intro k hk
  apply hAB k
  by_cases hks : k∈R.links
  · exact Finset.mem_union_left _ hks
  · apply Finset.mem_union_right
    apply (mem_interactionCollar R.n R.links k).mpr
    refine ⟨hks,l,hl,?_⟩
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hpl
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hk
    rw [←hi,←hj]
    exact WilsonMaxwellBlock.Spatial.dist_boundary_le p i j

/-- Wilson boundary differentiation retains the direct contact and score
covariance under the exact local conditional law. Distant large fields are
allowed; the collar alone must be small. -/
theorem fderiv_plaquetteMean_of_collar (b : LogField R.n)
    (hb : ∀k∉R.links,‖b k‖<Real.pi)
    (hcollar : collarExterior R.n R.links b=R.exterior)
    (hR : ∀k∉R.links,‖R.exterior k‖≤R.r)
    (p : StrongCouplingCrossing.Plaquette 4 (WilsonDyadicGeometry.doubleIndex R.n))
    (hp : ∃l∈R.links,l.val.val∈StrongCouplingCrossing.support p)
    (j : CoTreeLink R.n) (hj : j∉R.links) (v : Vector) :
    fderiv ℝ (R.plaquetteMean p) b (Pi.single j v)=
      if j∈interactionCollar R.n R.links then
        (∫A,R.β*fderiv ℝ (plaquetteAction R.n p) (R.field A) (Pi.single j v) ∂R.law)-
          _root_.ProbabilityTheory.covariance (R.plaquette p) (R.score j v) R.law
      else 0 := by
  have h := R.fderiv_mean_eq_of_collar b hb hcollar hR
    (fun A => R.β*plaquetteAction R.n p A)
    ((contDiff_const.mul (contDiff_plaquetteAction R.n p)).of_le (by simp)) (R.plaquette_collar p hp) j v
  change fderiv ℝ (R.plaquetteMean p) b (Pi.single j v)=
    if j∈interactionCollar R.n R.links then fderiv ℝ (R.plaquetteMean p) R.exterior (Pi.single j v) else 0 at h
  rw [R.fderiv_plaquetteMean hR p j hj v] at h
  exact h

theorem abs_fderiv_plaquetteMean_le_of_collar (b : LogField R.n)
    (hb : ∀k∉R.links,‖b k‖<Real.pi)
    (hcollar : collarExterior R.n R.links b=R.exterior)
    (hR : ∀k∉R.links,‖R.exterior k‖≤R.r)
    (p : StrongCouplingCrossing.Plaquette 4 (WilsonDyadicGeometry.doubleIndex R.n))
    (hp : ∃l∈R.links,l.val.val∈StrongCouplingCrossing.support p)
    (j : CoTreeLink R.n) (hj : j∉R.links)
    (hjp : j.val.val∉StrongCouplingCrossing.support p) (v : Vector) :
    |fderiv ℝ (R.plaquetteMean p) b (Pi.single j v)|≤
      ((R.plaquetteBudget p+512*R.β*‖v‖^2)*Real.exp (heatBathRate/2))*
        Real.exp (-covarianceRate*dist (StrongCouplingCrossing.linkAt p 0) j.val.val) := by
  have h := R.fderiv_mean_eq_of_collar b hb hcollar hR
    (fun A => R.β*plaquetteAction R.n p A)
    ((contDiff_const.mul (contDiff_plaquetteAction R.n p)).of_le (by simp)) (R.plaquette_collar p hp) j v
  change fderiv ℝ (R.plaquetteMean p) b (Pi.single j v)=
    if j∈interactionCollar R.n R.links then fderiv ℝ (R.plaquetteMean p) R.exterior (Pi.single j v) else 0 at h
  rw [h]
  split_ifs
  · exact R.abs_fderiv_plaquetteMean_le hR p j hj hjp v
  · have hβ := couplingThreshold_pos.trans_le R.coupling
    have hB := R.plaquetteBudget_nonneg p
    simp only [abs_zero]
    exact mul_nonneg (mul_nonneg (add_nonneg hB
      (mul_nonneg (mul_nonneg (by norm_num) hβ.le) (sq_nonneg _))) (Real.exp_nonneg _)) (Real.exp_nonneg _)

/-- The original exterior can contain distant large coordinates. Only its
interaction collar is required to satisfy the small-field response bound. -/
theorem abs_fderiv_coordinateMean_le_of_collar (b : LogField R.n)
    (hb : ∀k∉R.links,‖b k‖<Real.pi)
    (hcollar : collarExterior R.n R.links b=R.exterior)
    (hR : ∀k∉R.links,‖R.exterior k‖≤R.r)
    (l : R.links) (i : Fin 3) (j : CoTreeLink R.n) (hj : j∉R.links) (v : Vector) :
    |fderiv ℝ (R.mean (blockCoordinate l.val i)) b (Pi.single j v)|≤
      (4096*‖v‖*Real.exp (heatBathRate/2))*Real.exp (-covarianceRate*dist l.val.val.val j.val.val) := by
  have hlocal : WilsonLocalResponse.DependsOn (R.links∪interactionCollar R.n R.links) (blockCoordinate l.val i) := by
    intro A B hAB
    exact congrArg (fun w : Vector => w i) (hAB l.val (Finset.mem_union_left _ l.property))
  rw [R.fderiv_mean_eq_of_collar b hb hcollar hR _ (blockCoordinate l.val i).contDiff hlocal j v]
  split_ifs
  · exact R.abs_fderiv_coordinateMean_le hR l i j hj v
  · simp only [abs_zero]
    positivity


lemma plaquette_freeze_eq_of_disjoint (p : Plaquette 4 (doubleIndex R.n))
    (hp : ¬∃l∈R.links,l.val.val∈support p) (b : LogField R.n)
    (A B : R.links → Vector) :
    plaquetteAction R.n p (freezeCoordinates R.links b A)=
      plaquetteAction R.n p (freezeCoordinates R.links b B) := by
  change logarithmicPlaquette (plaquetteField R.n p (freezeCoordinates R.links b A))=
    logarithmicPlaquette (plaquetteField R.n p (freezeCoordinates R.links b B))
  apply congrArg logarithmicPlaquette
  apply plaquetteField_congr
  intro l hl
  have hls : l∉R.links := fun h => hp ⟨l,h,hl⟩
  simp only [freezeCoordinates_apply,dite_eq_right hls]

lemma plaquette_freeze_eq_collar (b : LogField R.n)
    (hcollar : collarExterior R.n R.links b=R.exterior)
    (p : Plaquette 4 (doubleIndex R.n))
    (hp : ∃l∈R.links,l.val.val∈support p) (A : R.links → Vector) :
    R.β*plaquetteAction R.n p (freezeCoordinates R.links b A)=
      R.β*plaquetteAction R.n p (freezeCoordinates R.links R.exterior A) := by
  apply R.plaquette_collar p hp
  intro l hl
  by_cases hls : l∈R.links
  · simp only [freezeCoordinates_apply,dite_eq_left hls]
  · have hlc : l∈interactionCollar R.n R.links := (Finset.mem_union.mp hl).resolve_left hls
    simp only [freezeCoordinates_apply,dite_eq_right hls]
    rw [←hcollar]
    simp only [collarExterior,ite_eq_left hlc]

/-- Distant exterior fields change outside-only plaquettes by constants, which
cancel in covariance. Thus the full frozen covariance depends only on the collar. -/
theorem plaquette_covariance_eq_collar (b : LogField R.n)
    (hb : ∀l∉R.links,‖b l‖<Real.pi)
    (hcollar : collarExterior R.n R.links b=R.exterior)
    (p q : Plaquette 4 (doubleIndex R.n)) :
    covariance (fun A => R.β*plaquetteAction R.n p (freezeCoordinates R.links b A))
      (fun A => R.β*plaquetteAction R.n q (freezeCoordinates R.links b A))
      (frozenSmallFieldLaw R.n R.β R.r R.links b)=
      covariance (R.plaquette p) (R.plaquette q) R.law := by
  rw [frozenSmallFieldLaw_eq_collar R.n R.β R.links b R.radius_pos R.radius_pi hb,hcollar]
  have := R.probability
  rw [←covariance_comp_embedding R.measurePreserving_law
    (measurableEmbedding_closedBallPiInclusion R.r)]
  by_cases hp : ∃l∈R.links,l.val.val∈support p
  · by_cases hq : ∃l∈R.links,l.val.val∈support q
    · apply covariance_congr_ae
      · exact ae_of_all _ (fun A => R.plaquette_freeze_eq_collar b hcollar p hp _)
      · exact ae_of_all _ (fun A => R.plaquette_freeze_eq_collar b hcollar q hq _)
    · have hleft : (fun A : R.Field => R.β*plaquetteAction R.n q
          (freezeCoordinates R.links b (closedBallPiInclusion R.r A)))=
        fun _ => R.β*plaquetteAction R.n q (freezeCoordinates R.links b 0) := by
        funext A
        exact congrArg (fun x => R.β*x) (R.plaquette_freeze_eq_of_disjoint q hq b _ 0)
      have hright : (R.plaquette q : R.Field → ℝ)=
        fun _ => R.β*plaquetteAction R.n q (freezeCoordinates R.links R.exterior 0) := by
        funext A
        exact congrArg (fun x => R.β*x) (R.plaquette_freeze_eq_of_disjoint q hq R.exterior _ 0)
      simp only [Function.comp_def,hleft,hright,covariance_const_right]
  · have hleft : (fun A : R.Field => R.β*plaquetteAction R.n p
        (freezeCoordinates R.links b (closedBallPiInclusion R.r A)))=
      fun _ => R.β*plaquetteAction R.n p (freezeCoordinates R.links b 0) := by
      funext A
      exact congrArg (fun x => R.β*x) (R.plaquette_freeze_eq_of_disjoint p hp b _ 0)
    have hright : (R.plaquette p : R.Field → ℝ)=
      fun _ => R.β*plaquetteAction R.n p (freezeCoordinates R.links R.exterior 0) := by
      funext A
      exact congrArg (fun x => R.β*x) (R.plaquette_freeze_eq_of_disjoint p hp R.exterior _ 0)
    simp only [Function.comp_def,hleft,hright,covariance_const_left]

/-- The actual frozen Wilson law allows arbitrary distant logarithmic fields;
only its interaction collar enters the shifted-mean covariance budget. -/
theorem abs_plaquette_covariance_le_of_collar (b : LogField R.n)
    (hb : ∀l∉R.links,‖b l‖<Real.pi)
    (hcollar : collarExterior R.n R.links b=R.exterior)
    (hR : ∀l∉R.links,‖R.exterior l‖≤R.r)
    (p q : Plaquette 4 (doubleIndex R.n)) :
    |covariance (fun A => R.β*plaquetteAction R.n p (freezeCoordinates R.links b A))
      (fun A => R.β*plaquetteAction R.n q (freezeCoordinates R.links b A))
      (frozenSmallFieldLaw R.n R.β R.r R.links b)|≤
      ((R.plaquetteBudget p+R.plaquetteBudget q)*Real.exp (heatBathRate/2))*
        Real.exp (-covarianceRate*WilsonMaxwellBlock.Spatial.separation p q) := by
  rw [R.plaquette_covariance_eq_collar b hb hcollar]
  exact R.plaquette_covariance_decay hR p q
lemma plaquetteBudget_le_uncapped (b : LogField R.n)
    (hb : ∀l∉R.links,‖b l‖<Real.pi)
    (hcollar : collarExterior R.n R.links b=R.exterior)
    (p : Plaquette 4 (doubleIndex R.n)) :
    R.plaquetteBudget p≤plaquetteVarianceConstant+16384*R.β*
      plaquetteGradientMajorant R.n p (frozenMeanField R.n R.β R.r R.links b) := by
  unfold plaquetteBudget frozenPlaquetteBudget
  rw [←hcollar]
  have hm := plaquetteGradientMajorant_mono R.n p _ _
    (norm_frozenMeanField_collar_le R.n R.β R.radius_pos R.radius_pi R.links b hb)
  have hβ : 0≤16384*R.β := mul_nonneg (by norm_num)
    (couplingThreshold_pos.trans_le R.coupling).le
  exact add_le_add_right (mul_le_mul_of_nonneg_left hm hβ) plaquetteVarianceConstant
end FrozenChart

end Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField.Spatial

/-! ## Finite changes of local boundary data -/

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField
open Set Filter
open SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.LogConcave

/-- The rectangular finite increment of the exact negative log normalizer. -/
def frozenBoundaryIncrement (n : ℕ) (β r : ℝ) (s : Finset (CoTreeLink n))
    (b : LogField n) (j k : CoTreeLink n) (v w : Vector) : ℝ :=
  frozenLogPartition n β r s (b+Pi.single j v+Pi.single k w)-
    frozenLogPartition n β r s (b+Pi.single j v)-
    frozenLogPartition n β r s (b+Pi.single k w)+frozenLogPartition n β r s b

theorem abs_frozenBoundaryIncrement_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius) (s : Finset (CoTreeLink n))
    (b : LogField n) (j k : CoTreeLink n) (hj : j∉s) (hk : k∉s) (v w : Vector)
    (hb : ∀a∈Icc (0:ℝ) 1,∀c∈Icc (0:ℝ) 1,∀l∉s,
      ‖(b+a•(Pi.single j v : LogField n)+c•(Pi.single k w : LogField n)) l‖≤2*r) :
    |frozenBoundaryIncrement n β r s b j k v w|≤
      (512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2))*β*‖v‖*‖w‖)*
        Real.exp (-Spatial.covarianceRate*dist j.val.val k.val.val) := by
  apply abs_four_point_increment_le (frozenLogPartition n β r s) b (Pi.single j v) (Pi.single k w)
  · intro a ha c hc
    exact contDiffAt_frozenLogPartition n β hr hrr s _ (hb a ha c hc)
  · intro a ha c hc
    let R : Spatial.FrozenChart := ⟨n,β,r,s,b+a•(Pi.single j v : LogField n)+c•(Pi.single k w : LogField n),hβ,hr,hrr,hb a ha c hc⟩
    have h := R.abs_hessian_frozenLogPartition_le j k hj hk v w
    dsimp only [R] at h
    exact h

lemma norm_two_link_rectangle_le (n : ℕ) {r : ℝ} (hr : 0≤r)
    (b : LogField n) (hb : ∀l,‖b l‖≤r) (j k : CoTreeLink n)
    {a c : ℝ} (ha : a∈Icc (0:ℝ) 1) (hc : c∈Icc (0:ℝ) 1) (l : CoTreeLink n) :
    ‖(freezeCoordinates {j,k} b 0+a•(Pi.single j (b j) : LogField n)+c•(Pi.single k (b k) : LogField n)) l‖≤2*r := by
  have hja : ‖a•b j‖≤r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1]
    exact (mul_le_mul ha.2 (hb j) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hkc : ‖c•b k‖≤r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc.1]
    exact (mul_le_mul hc.2 (hb k) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  by_cases hlj : l=j
  · subst l
    by_cases hjk : j=k
    · subst k
      simpa only [Pi.add_apply,Pi.smul_apply,freezeCoordinates_apply,Finset.mem_insert_self,
        dite_eq_left,Pi.zero_apply,Pi.single_eq_same,zero_add] using
        (norm_add_le (a•b j) (c•b j)).trans (by linarith)
    · simp only [Pi.add_apply,Pi.smul_apply,freezeCoordinates_apply,Finset.mem_insert_self,
        dite_eq_left,Pi.zero_apply,Pi.single_eq_same,Pi.single_eq_of_ne hjk,smul_zero,zero_add,add_zero]
      linarith
  · by_cases hlk : l=k
    · subst l
      have hk : k∈({j,k} : Finset (CoTreeLink n)) := by simp
      simp only [Pi.add_apply,Pi.smul_apply,freezeCoordinates_apply,dite_eq_left hk,Pi.zero_apply,
        Pi.single_eq_of_ne hlj,smul_zero,zero_add,Pi.single_eq_same]
      linarith
    · have hl : l∉({j,k} : Finset (CoTreeLink n)) := by simp [hlj,hlk]
      simp only [Pi.add_apply,Pi.smul_apply,freezeCoordinates_apply,dite_eq_right hl,
        Pi.single_eq_of_ne hlj,Pi.single_eq_of_ne hlk,smul_zero,add_zero]
      linarith [hb l]

/-- Delete the two selected exterior coordinates before taking their finite
increment. Coincident indices give the second increment at twice that coordinate. -/
def frozenBoundaryDifference (n : ℕ) (β r : ℝ) (s : Finset (CoTreeLink n))
    (b : LogField n) (j k : CoTreeLink n) : ℝ :=
  frozenBoundaryIncrement n β r s (freezeCoordinates {j,k} b 0) j k (b j) (b k)

theorem abs_frozenBoundaryDifference_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius) (s : Finset (CoTreeLink n))
    (b : LogField n) (hb : ∀l,‖b l‖≤r) (j k : CoTreeLink n) (hj : j∉s) (hk : k∉s) :
    |frozenBoundaryDifference n β r s b j k|≤
      (512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2))*β*‖b j‖*‖b k‖)*
        Real.exp (-Spatial.covarianceRate*dist j.val.val k.val.val) := by
  exact abs_frozenBoundaryIncrement_le n hβ hr hrr s _ j k hj hk (b j) (b k)
    (fun a ha c hc l _ => norm_two_link_rectangle_le n hr.le b hb j k ha hc l)
open WilsonPinnedIntegral

/-- Exact singleton mixed difference of the masked boundary function. -/
lemma frozenLogPartition_mask_difference (n : ℕ) (β r : ℝ) (s K : Finset (CoTreeLink n))
    (b : LogField n) (j k : CoTreeLink n) (hj : j∉K) (hk : k∉K) (hjk : j≠k) :
    frozenLogPartition n β r s (pin (insert k (insert j K)) b 0)-
      frozenLogPartition n β r s (pin (insert j K) b 0)-
      frozenLogPartition n β r s (pin (insert k K) b 0)+frozenLogPartition n β r s (pin K b 0)=
      frozenBoundaryDifference n β r s (pin (insert k (insert j K)) b 0) j k := by
  have hbase : freezeCoordinates {j,k} (pin (insert k (insert j K)) b 0) 0=pin K b 0 := by
    funext l
    by_cases hlj : l=j
    · subst l;simp [freezeCoordinates_apply,pin,hj]
    · by_cases hlk : l=k
      · subst l;simp [freezeCoordinates_apply,pin,hk]
      · by_cases hl : l∈K <;> simp [freezeCoordinates_apply,pin,hlj,hlk,hl]
  have hjb : pin (insert k (insert j K)) b (0 : LogField n) j=b j := by simp [pin]
  have hkb : pin (insert k (insert j K)) b (0 : LogField n) k=b k := by simp [pin]
  unfold frozenBoundaryDifference frozenBoundaryIncrement
  rw [hbase,hjb,hkb,←pin_insert_zero K b hj,←pin_insert_zero (insert j K) b
    (by simp only [Finset.mem_insert,not_or];exact ⟨hjk.symm,hk⟩),←pin_insert_zero K b hk]

@[fun_prop] lemma measurable_frozenBoundaryDifference (n : ℕ) (β r : ℝ)
    (s : Finset (CoTreeLink n)) (j k : CoTreeLink n) :
    Measurable (fun b => frozenBoundaryDifference n β r s b j k) := by
  have hz : Measurable (fun b : LogField n => freezeCoordinates ({j,k} : Finset (CoTreeLink n)) b 0) := by
    simpa only [Function.comp_def,freezeCoordinatesLinear_apply,id_eq] using
      (freezeCoordinatesLinear (V := Vector) ({j,k} : Finset (CoTreeLink n))).continuous.measurable.comp
        (measurable_id.prodMk (measurable_const (a := (0 : ({j,k} : Finset (CoTreeLink n)) → Vector))))
  have hj : Measurable (fun b : LogField n => Pi.single j (b j) : LogField n → LogField n) := by
    apply measurable_pi_lambda
    intro l
    by_cases h : l=j
    · subst l;simpa only [Pi.single_eq_same] using measurable_pi_apply j
    · simpa only [Pi.single_eq_of_ne h] using (measurable_const (a := (0 : Vector)))
  have hk : Measurable (fun b : LogField n => Pi.single k (b k) : LogField n → LogField n) := by
    apply measurable_pi_lambda
    intro l
    by_cases h : l=k
    · subst l;simpa only [Pi.single_eq_same] using measurable_pi_apply k
    · simpa only [Pi.single_eq_of_ne h] using (measurable_const (a := (0 : Vector)))
  unfold frozenBoundaryDifference frozenBoundaryIncrement
  exact ((((measurable_frozenLogPartition n β r s).comp ((hz.add hj).add hk)).sub
    ((measurable_frozenLogPartition n β r s).comp (hz.add hj))).sub
    ((measurable_frozenLogPartition n β r s).comp (hz.add hk))).add
    ((measurable_frozenLogPartition n β r s).comp hz)

lemma frozenBoundaryDifference_eq_zero_left (n : ℕ) (β r : ℝ) (s : Finset (CoTreeLink n))
    (b : LogField n) (j k : CoTreeLink n) (hj : b j=0) :
    frozenBoundaryDifference n β r s b j k=0 := by
  simp [frozenBoundaryDifference,frozenBoundaryIncrement,hj]

lemma frozenBoundaryDifference_eq_zero_right (n : ℕ) (β r : ℝ) (s : Finset (CoTreeLink n))
    (b : LogField n) (j k : CoTreeLink n) (hk : b k=0) :
    frozenBoundaryDifference n β r s b j k=0 := by
  simp [frozenBoundaryDifference,frozenBoundaryIncrement,hk]

open SU2WilsonCoordinates SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
lemma abs_frozenBoundaryDifference_collar_product_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius) (s : Finset (CoTreeLink n))
    (b : LogField n) (hc : ∀l∈interactionCollar n s,‖b l‖≤r) (j k : CoTreeLink n) :
    |frozenBoundaryDifference n β r s (collarExterior n s b) j k|≤
      (512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2))*β*
        ‖collarExterior n s b j‖*‖collarExterior n s b k‖)*
      Real.exp (-Spatial.covarianceRate*dist j.val.val k.val.val) := by
  by_cases hj : j∈s
  · have hjc : j∉interactionCollar n s := fun h => ((mem_interactionCollar n s j).mp h).1 hj
    have he : collarExterior n s b j=0 := by simp only [collarExterior,ite_eq_right hjc]
    rw [frozenBoundaryDifference_eq_zero_left n β r s _ j k he,he,norm_zero]
    simp
  by_cases hk : k∈s
  · have hkc : k∉interactionCollar n s := fun h => ((mem_interactionCollar n s k).mp h).1 hk
    have he : collarExterior n s b k=0 := by simp only [collarExterior,ite_eq_right hkc]
    rw [frozenBoundaryDifference_eq_zero_right n β r s _ j k he,he,norm_zero]
    simp
  exact abs_frozenBoundaryDifference_le n hβ hr hrr s _
    (collarExterior_norm_le n s b hr.le hc) j k hj hk

open SU2WilsonCoordinates SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
/-- A boundary pair is paid by the squared coordinates it touches. -/
lemma abs_frozenBoundaryDifference_source_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius) (s : Finset (CoTreeLink n))
    (b : LogField n) (hc : ∀l∈interactionCollar n s,‖b l‖≤r) (j k : CoTreeLink n) :
    |frozenBoundaryDifference n β r s (collarExterior n s b) j k|≤
      ((512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2)))*
        Real.exp (-Spatial.covarianceRate*dist j.val.val k.val.val))*(β*(∑l∈({j,k} : Finset (CoTreeLink n)),‖b l‖^2)) := by
  have hβ0 := (couplingThreshold_pos.trans_le hβ).le
  apply (abs_frozenBoundaryDifference_collar_product_le n hβ hr hrr s b hc j k).trans
  have hn (l : CoTreeLink n) : ‖collarExterior n s b l‖≤‖b l‖ := by
    unfold collarExterior
    split_ifs
    · exact le_rfl
    · simpa only [norm_zero] using norm_nonneg (b l)
  have hm := mul_le_mul (hn j) (hn k) (norm_nonneg _) (norm_nonneg _)
  have hpair : ‖b j‖*‖b k‖≤∑l∈({j,k} : Finset (CoTreeLink n)),‖b l‖^2 := by
    by_cases hjk : j=k
    · subst k;simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _),Finset.sum_singleton];nlinarith
    · rw [Finset.sum_pair hjk]
      nlinarith [sq_nonneg (‖b j‖-‖b k‖)]
  have h := mul_le_mul_of_nonneg_left (hm.trans hpair)
    (show 0≤(512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2)))*
      Real.exp (-Spatial.covarianceRate*dist j.val.val k.val.val)*β by positivity)
  convert h using 1 <;> ring

lemma abs_frozenBoundaryDifference_collar_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius) (s : Finset (CoTreeLink n))
    (b : LogField n) (hc : ∀l∈interactionCollar n s,‖b l‖≤r) (j k : CoTreeLink n) :
    |frozenBoundaryDifference n β r s (collarExterior n s b) j k|≤
      ((512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2)))*
        Real.exp (-Spatial.covarianceRate*dist j.val.val k.val.val)/2)*
      (β*‖frozenMeanField n β r s b j‖^2+β*‖frozenMeanField n β r s b k‖^2) := by
  have hβ0 := (couplingThreshold_pos.trans_le hβ).le
  apply (abs_frozenBoundaryDifference_collar_product_le n hβ hr hrr s b hc j k).trans
  have hm := mul_le_mul (norm_collarExterior_le_frozenMean n β r s b j)
    (norm_collarExterior_le_frozenMean n β r s b k) (norm_nonneg _) (norm_nonneg _)
  have hprod : β*‖collarExterior n s b j‖*‖collarExterior n s b k‖≤
      (β*‖frozenMeanField n β r s b j‖^2+β*‖frozenMeanField n β r s b k‖^2)/2 := by
    have h := sq_nonneg (‖frozenMeanField n β r s b j‖-‖frozenMeanField n β r s b k‖)
    have hm' := mul_le_mul_of_nonneg_left hm hβ0
    nlinarith
  have hm' := mul_le_mul_of_nonneg_left hprod
    (show 0≤512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2))*
      Real.exp (-Spatial.covarianceRate*dist j.val.val k.val.val) by positivity)
  convert hm' using 1 <;> ring
/-! ## Finite boundary patches -/

open SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.LogConcave

lemma Spatial.FrozenChart.abs_hessian_frozenLogPartition_patch_le (R : Spatial.FrozenChart)
    (A B : Finset (CoTreeLink R.n)) (hA : A⊆R.linksᶜ) (hB : B⊆R.linksᶜ)
    (v w : LogField R.n) (hv : ∀l∉A,v l=0) (hw : ∀l∉B,w l=0) :
    |fderiv ℝ (fderiv ℝ (frozenLogPartition R.n R.β R.r R.links)) R.exterior v w|≤
      ∑j∈A,∑k∈B,(512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2))*R.β*‖v j‖*‖w k‖)*
        Real.exp (-Spatial.covarianceRate*dist j.val.val k.val.val) := by
  have hsum (S : Finset (CoTreeLink R.n)) (u : LogField R.n)
      (hu : ∀l∉S,u l=0) : (∑l∈S,Pi.single l (u l))=u := by
    calc
      _ =∑l : CoTreeLink R.n,Pi.single l (u l) :=
        Finset.sum_subset (Finset.subset_univ S) (fun l _ hl => by rw [hu l hl,Pi.single_zero])
      _ =_ := Finset.univ_sum_single u
  let L := fderiv ℝ (fderiv ℝ (frozenLogPartition R.n R.β R.r R.links)) R.exterior
  have he : L v w=∑j∈A,∑k∈B,L (Pi.single j (v j)) (Pi.single k (w k)) := by
    conv_lhs => rw [←hsum A v hv,←hsum B w hw]
    simp only [map_sum,ContinuousLinearMap.sum_apply]
    exact Finset.sum_comm
  change |L v w|≤_
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  exact R.abs_hessian_frozenLogPartition_le j k
    (Finset.mem_compl.mp (hA hj)) (Finset.mem_compl.mp (hB hk)) (v j) (w k)

theorem abs_frozenLogPartition_patch_increment_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius) (s A B : Finset (CoTreeLink n))
    (hA : A⊆sᶜ) (hB : B⊆sᶜ) (b v w : LogField n)
    (hv : ∀l∉A,v l=0) (hw : ∀l∉B,w l=0)
    (hb : ∀a∈Icc (0:ℝ) 1,∀c∈Icc (0:ℝ) 1,∀l∉s,‖(b+a•v+c•w) l‖≤2*r) :
    |frozenLogPartition n β r s (b+v+w)-frozenLogPartition n β r s (b+v)-
      frozenLogPartition n β r s (b+w)+frozenLogPartition n β r s b|≤
      ∑j∈A,∑k∈B,(512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2))*β*‖v j‖*‖w k‖)*
        Real.exp (-Spatial.covarianceRate*dist j.val.val k.val.val) := by
  apply abs_four_point_increment_le (frozenLogPartition n β r s) b v w
  · intro a ha c hc
    exact contDiffAt_frozenLogPartition n β hr hrr s _ (hb a ha c hc)
  · intro a ha c hc
    let R : Spatial.FrozenChart := ⟨n,β,r,s,b+a•v+c•w,hβ,hr,hrr,hb a ha c hc⟩
    exact R.abs_hessian_frozenLogPartition_patch_le A B hA hB v w hv hw

/-! ## Generated patch laws and zero-exterior sources -/
namespace Spatial
open SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.LogConcave WilsonPinnedIntegral WilsonBlockElimination

lemma weightedProject_compact_lift_eq_frozen (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (CoTreeLink n)) (b : CompactField n r)
    (F : LogField n → ℝ) (hF : Continuous F) :
    let _ := closedBallProbability_probability (E := Vector) hr
    let FC : C(CompactField n r,ℝ) := ⟨fun A => F (closedBallPiInclusion r A),hF.comp (continuous_closedBallPiInclusion r)⟩
    weightedProject (closedBallProbability (E := Vector) r)
      (compactWeight n β hr hrπ) (compactWeight_pos n β hr hrπ) sᶜ FC b=
      ∫A,F (freezeCoordinates s (closedBallPiInclusion r b) A) ∂frozenSmallFieldLaw n β r s (closedBallPiInclusion r b) := by
  have := closedBallProbability_probability (E := Vector) hr
  dsimp only
  rw [weightedProject_eq_integral_updateFinset]
  simp only [compactWeight,ContinuousMap.coe_mk,Real.log_exp,closedBallPiInclusion_updateFinset]
  have hmp := measurePreserving_closedBallPiInclusion_tilted (ι := s) (V := Vector) hr
    (fun A => hamiltonian n β 1 (freezeCoordinates s (closedBallPiInclusion r b) A))
  have hi := integral_map (μ := (Measure.pi (fun _ : s => closedBallProbability (E := Vector) r)).tilted
    (fun A => -hamiltonian n β 1 (freezeCoordinates s (closedBallPiInclusion r b) (closedBallPiInclusion r A))))
    hmp.measurable.aemeasurable
    (hF.comp (contDiff_freezeCoordinates (k := 2) s (closedBallPiInclusion r b)).continuous).aestronglyMeasurable
  rw [hmp.map_eq] at hi
  exact hi.symm

/-- The actual squared-coordinate source, as a continuous compact-field mark. -/
def compactSquareSource (n : ℕ) (β t r : ℝ) (S : Finset (CoTreeLink n)) : C(CompactField n r,ℝ) :=
  ⟨fun A => Real.exp (t*β*blockSquareSource S (closedBallPiInclusion r A)),
    (continuous_const.mul ((contDiff_blockSquareSource (κ := Fin 3) S).continuous.comp
      (continuous_closedBallPiInclusion r))).rexp⟩

lemma compactSquareSource_local (n : ℕ) (β t r : ℝ) (S : Finset (CoTreeLink n)) :
    WilsonLocalResponse.DependsOn S (compactSquareSource n β t r S) := by
  intro A B hAB
  apply congrArg Real.exp
  apply congrArg (fun z => t*β*z)
  exact Finset.sum_congr rfl (fun l hl => by rw [show closedBallPiInclusion r A l=closedBallPiInclusion r B l from congrArg Subtype.val (hAB l hl)])

lemma weightedProject_zero_squareSource_le (n : ℕ) {β t r : ℝ} (hβ : couplingThreshold≤β)
    (ht : 0≤t) (htop : t≤1/65536) (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s S : Finset (CoTreeLink n)) :
    let _ := closedBallProbability_probability (E := Vector) hr
    let hrπ : r<Real.pi := (hrr.trans fluctuationRadius_le_one).trans_lt (by linarith [Real.two_le_pi])
    weightedProject (closedBallProbability (E := Vector) r)
      (compactWeight n β hr hrπ) (compactWeight_pos n β hr hrπ) sᶜ
      (compactSquareSource n β t r S) (fun _ => compactZero hr.le)≤Real.exp (98304*t*(S.card:ℝ)) := by
  have := closedBallProbability_probability (E := Vector) hr
  dsimp only
  unfold compactSquareSource
  rw [weightedProject_compact_lift_eq_frozen n β hr _ s (fun _ => compactZero hr.le)
    (fun A => Real.exp (t*β*blockSquareSource S A))
    ((continuous_const.mul (contDiff_blockSquareSource (κ := Fin 3) S).continuous).rexp)]
  rw [closedBallPiInclusion_compactZero]
  exact frozenSmallFieldLaw_zero_source_le n hβ ht htop hr hrr s S

open SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.LogConcave WilsonPinnedIntegral WilsonBlockElimination

/-- The exposed-patch source is paid under its actual generated marginal law.
Only the selected source support enters the exponential budget. -/
theorem patchSideLaw_squareSource_le (n : ℕ) {β t r : ℝ} (hβ : couplingThreshold≤β)
    (ht : 0≤t) (htop : t≤1/65536) (hr : 0<r) (hrr : r≤fluctuationRadius)
    (H A S : Finset (CoTreeLink n)) (hHA : Disjoint H A) (hS : S⊆A) :
    let _ := closedBallProbability_probability (E := Vector) hr
    let hrπ : r<Real.pi := (hrr.trans fluctuationRadius_le_one).trans_lt (by linarith [Real.two_le_pi])
    (∫x,compactSquareSource n β t r S x
      ∂normalizedLaw (Measure.pi (fun _ : CoTreeLink n => closedBallProbability (E := Vector) r))
        (patchSideWeight (closedBallProbability (E := Vector) r) (compactWeight n β hr hrπ) H A
          (fun _ => compactZero hr.le)))≤Real.exp (98304*t*(S.card:ℝ)) := by
  have := closedBallProbability_probability (E := Vector) hr
  dsimp only
  have hrπ : r<Real.pi := (hrr.trans fluctuationRadius_le_one).trans_lt (by linarith [Real.two_le_pi])
  have hf : WilsonLocalResponse.DependsOn A (compactSquareSource n β t r S) :=
    (compactSquareSource_local n β t r S).mono hS
  have he (x : CompactField n r) : compactSquareSource n β t r S (pin Aᶜ (fun _ => compactZero hr.le) x)=
      compactSquareSource n β t r S x := by
    apply hf
    intro l hl
    simp [pin,hl]
  have hi := integral_patchSideLaw (closedBallProbability (E := Vector) r)
    (compactWeight n β hr hrπ) (compactWeight_pos n β hr hrπ) H A hHA
    (fun _ => compactZero hr.le) (compactSquareSource n β t r S) hf
  simp_rw [he] at hi
  rw [hi]
  exact weightedProject_zero_squareSource_le n hβ ht htop hr hrr (H∪A) S

open SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.LogConcave WilsonPinnedIntegral WilsonBlockElimination

lemma average_compact_eq_frozenPartition (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (CoTreeLink n)) (b : CompactField n r) :
    let _ := closedBallProbability_probability (E := Vector) hr
    average (closedBallProbability (E := Vector) r) sᶜ (compactWeight n β hr hrπ) b=
      (∫A in Metric.ball (0 : s → Vector) r,
        Real.exp (-hamiltonian n β 1 (freezeCoordinates s (closedBallPiInclusion r b) A)))/
          volume.real (Metric.ball (0 : s → Vector) r) := by
  have := closedBallProbability_probability (E := Vector) hr
  dsimp only
  rw [average_apply,integral_pin_compl]
  simp only [compactWeight,ContinuousMap.coe_mk,closedBallPiInclusion_updateFinset]
  have hmp := measurePreserving_closedBallPiInclusion (ι := s) (V := Vector) hr
  have hi := hmp.integral_comp (measurableEmbedding_closedBallPiInclusion r)
    (fun A => Real.exp (-hamiltonian n β 1 (freezeCoordinates s (closedBallPiInclusion r b) A)))
  rw [hi,tilted_const',integral_smul_measure]
  simp only [ENNReal.toReal_inv,smul_eq_mul,Measure.restrict_apply_univ,measureReal_def,div_eq_mul_inv]
  exact mul_comm _ _

/-- The compact product reference changes the logarithmic normalizer only by
its known volume factor, independent of the frozen field. -/
lemma neg_log_average_compact (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (CoTreeLink n)) (b : CompactField n r) :
    let _ := closedBallProbability_probability (E := Vector) hr
    (-Real.log (average (closedBallProbability (E := Vector) r) sᶜ (compactWeight n β hr hrπ) b))=
      frozenLogPartition n β r s (closedBallPiInclusion r b)+
        Real.log (volume.real (Metric.ball (0 : s → Vector) r)) := by
  have := closedBallProbability_probability (E := Vector) hr
  dsimp only
  rw [average_compact_eq_frozenPartition]
  have hZ := frozenPartition_pos n β hr hrπ.le s (closedBallPiInclusion r b)
    (fun l _ => ((norm_le_pi_norm _ l).trans (closedBallPiInclusion_norm_le hr.le b)).trans_lt hrπ)
  have hvtop : volume (Metric.ball (0 : s → Vector) r)<⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall (0 : s → Vector) r).measure_lt_top
  have hV : 0<volume.real (Metric.ball (0 : s → Vector) r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr).ne' hvtop.ne
  rw [Real.log_div hZ.ne' hV.ne']
  unfold frozenLogPartition
  ring

/-! ## Spatial interaction of changing regions -/
open SU2WilsonCoordinates SU2WilsonBlockPilot StrongCouplingCrossing
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.FiniteWitnesses

/-- Tail of the actual logarithmic-normalizer response kernel. -/
def boundaryPatchDecay (R : ℝ) : ℝ :=
  boundaryPartitionRowConstant*Real.exp (-spatialRate*R)
lemma boundaryPatchDecay_pos (R : ℝ) : 0<boundaryPatchDecay R :=
  mul_pos boundaryPartitionRowConstant_pos (Real.exp_pos _)

lemma sum_boundary_coefficient_le (n : ℕ) (j : CoTreeLink n)
    (B : Finset (CoTreeLink n)) (R : ℝ) (hR : ∀k∈B,R≤dist j.val.val k.val.val) :
    (∑k∈B,512*(Real.exp covarianceRate+Real.exp (heatBathRate/2))*
      Real.exp (-covarianceRate*dist j.val.val k.val.val))≤boundaryPatchDecay R := by
  let C := 512*(Real.exp covarianceRate+Real.exp (heatBathRate/2))
  have hC : 0≤C := by dsimp [C];positivity
  have he (k : CoTreeLink n) (hk : k∈B) :
      Real.exp (-covarianceRate*dist j.val.val k.val.val)≤
        Real.exp (-spatialRate*R)*Real.exp (-spatialRate*dist j.val.val k.val.val) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (hR k hk) spatialRate_pos.le
    dsimp only [spatialRate] at h ⊢
    linarith
  calc
    _ ≤∑k∈B,C*(Real.exp (-spatialRate*R)*Real.exp (-spatialRate*dist j.val.val k.val.val)) :=
      Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (he k hk) hC)
    _ = (C*Real.exp (-spatialRate*R))*(∑k∈B,Real.exp (-spatialRate*dist j.val.val k.val.val)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ ≤ (C*Real.exp (-spatialRate*R))*exponentialVolumeBound 4 spatialRate := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => (Real.exp_pos _).le)).trans
        (sum_exp_coTree_dist_le n spatialRate_pos j)
    _ =_ := by unfold boundaryPatchDecay boundaryPartitionRowConstant;dsimp only [C];ring

/-- Separation threshold for the fixed local quadratic source. -/
def boundaryPatchSourceDistance : ℝ :=
  Real.log (65536*boundaryPartitionRowConstant)/spatialRate
lemma boundaryPatchDecay_le_source {R : ℝ} (hR : boundaryPatchSourceDistance≤R) :
    boundaryPatchDecay R≤1/65536 := by
  have hC := boundaryPartitionRowConstant_pos
  have hη := spatialRate_pos
  have hlog : Real.log (65536*boundaryPartitionRowConstant)≤spatialRate*R := by
    exact (div_le_iff₀ hη).mp hR |>.trans_eq (mul_comm _ _)
  unfold boundaryPatchDecay
  calc
    _ ≤boundaryPartitionRowConstant*Real.exp (-Real.log (65536*boundaryPartitionRowConstant)) := by
      gcongr
      linarith
    _ =_ := by rw [Real.exp_neg,Real.exp_log (by positivity)];field_simp

/-- The patch interaction is paid by a single quadratic source on each side;
the coefficient depends on separation, not the patch sizes or the volume. -/
theorem abs_patch_increment_le_squareSource (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius) (s A B : Finset (CoTreeLink n))
    (hA : A⊆sᶜ) (hB : B⊆sᶜ) (b v w : LogField n)
    (hv : ∀l∉A,v l=0) (hw : ∀l∉B,w l=0)
    (hb : ∀a∈Icc (0:ℝ) 1,∀c∈Icc (0:ℝ) 1,∀l∉s,‖(b+a•v+c•w) l‖≤2*r)
    (R : ℝ) (hR : ∀j∈A,∀k∈B,R≤dist j.val.val k.val.val) :
    |frozenLogPartition n β r s (b+v+w)-frozenLogPartition n β r s (b+v)-
      frozenLogPartition n β r s (b+w)+frozenLogPartition n β r s b|≤
      (boundaryPatchDecay R/2)*β*(blockSquareSource A v+blockSquareSource B w) := by
  let a := fun j k : CoTreeLink n => 512*(Real.exp covarianceRate+Real.exp (heatBathRate/2))*
    Real.exp (-covarianceRate*dist j.val.val k.val.val)
  have hq := sum_bilinear_le_row_col A B a (fun j => ‖v j‖) (fun k => ‖w k‖)
    (fun _ _ _ _ => by dsimp [a];positivity)
    (fun j hj => sum_boundary_coefficient_le n j B R (hR j hj))
    (fun k hk => by
      have hk' := sum_boundary_coefficient_le n k A R (fun j hj => by simpa only [dist_comm] using hR j hj k hk)
      simpa only [a,dist_comm] using hk')
  have he : (∑j∈A,∑k∈B,(512*(Real.exp covarianceRate+Real.exp (heatBathRate/2))*β*‖v j‖*‖w k‖)*
      Real.exp (-covarianceRate*dist j.val.val k.val.val))=β*(∑j∈A,∑k∈B,a j k*‖v j‖*‖w k‖) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    dsimp only [a]
    ring
  have h := abs_frozenLogPartition_patch_increment_le n hβ hr hrr s A B hA hB b v w hv hw hb
  rw [he] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_left hq (couplingThreshold_pos.trans_le hβ).le).trans_eq
  unfold blockSquareSource
  ring


open SU2WilsonCoordinates SU2WilsonBlockPilot StrongCouplingCrossing
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.FiniteWitnesses
open WilsonPinnedIntegral WilsonBlockElimination

/-- The mixed normalizer interaction is controlled by local quadratic sources,
including the sign needed by the exact four-normalizer ratio. -/
theorem compact_patch_crossRatio_source_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius) (hrπ : r<Real.pi)
    (H A B : Finset (CoTreeLink n)) (hHA : Disjoint H A) (hHB : Disjoint H B) (hAB : Disjoint A B)
    (R : ℝ) (hR : boundaryPatchSourceDistance≤R)
    (hsep : ∀j∈A,∀k∈B,R≤dist j.val.val k.val.val) (x y : CompactField n r) :
    let _ := closedBallProbability_probability (E := Vector) hr
    let ν := closedBallProbability (E := Vector) r
    let W := compactWeight n β hr hrπ
    let b : CompactField n r := fun _ => compactZero hr.le
    let Q := patchPairWeight ν W H A B b
    |Q (x,y)*Q (b,b)/(patchSideWeight ν W H A b x*patchSideWeight ν W H B b y)-1|≤
      (65536*boundaryPatchDecay R)*(compactSquareSource n β (1/65536) r A x*
        compactSquareSource n β (1/65536) r B y) := by
  have := closedBallProbability_probability (E := Vector) hr
  let ν := closedBallProbability (E := Vector) r
  let W := compactWeight n β hr hrπ
  let b : CompactField n r := fun _ => compactZero hr.le
  let Q := patchPairWeight ν W H A B b
  let L := patchSideWeight ν W H A b
  let P := patchSideWeight ν W H B b
  let v : LogField n := pin Aᶜ 0 (closedBallPiInclusion r x)
  let w : LogField n := pin Bᶜ 0 (closedBallPiInclusion r y)
  let F := frozenLogPartition n β r H
  let C := Real.log (volume.real (Metric.ball (0 : H → Vector) r))
  let K := Q (x,y)*Q (b,b)/(L x*P y)
  change |K-1|≤_
  have hg := boundaryPatchDecay_pos R
  have hW : ∀u,0<W u := compactWeight_pos n β hr hrπ
  have hq : ∀p,0<Q p := patchPairWeight_pos ν W hW H A B b
  have hl : ∀u,0<L u := patchSideWeight_pos ν W hW H A b
  have hp : ∀u,0<P u := patchSideWeight_pos ν W hW H B b
  have hK : 0<K := div_pos (mul_pos (hq _) (hq _)) (mul_pos (hl _) (hp _))
  have hbase : closedBallPiInclusion r b=0 := closedBallPiInclusion_compactZero hr.le
  have hx : closedBallPiInclusion r (pin Aᶜ b x)=v := by
    funext l
    by_cases h : l∈A <;> simp [v,pin,closedBallPiInclusion,b,compactZero,h]
  have hy : closedBallPiInclusion r (pin Bᶜ b y)=w := by
    funext l
    by_cases h : l∈B <;> simp [w,pin,closedBallPiInclusion,b,compactZero,h]
  have hxy : closedBallPiInclusion r (pin Bᶜ (pin Aᶜ b x) y)=v+w := by
    funext l
    by_cases ha : l∈A
    · have hb := Finset.disjoint_left.mp hAB ha
      simp [v,w,pin,closedBallPiInclusion,b,compactZero,ha,hb]
    · by_cases hb : l∈B <;> simp [v,w,pin,closedBallPiInclusion,b,compactZero,ha,hb]
  have hv (l : CoTreeLink n) (hl : l∉A) : v l=0 := by simp [v,pin,hl]
  have hw (l : CoTreeLink n) (hl : l∉B) : w l=0 := by simp [w,pin,hl]
  have hvn (l : CoTreeLink n) : ‖v l‖≤r := by
    by_cases hl : l∈A
    · rw [show v l=closedBallPiInclusion r x l by simp [v,pin,hl]]
      exact (norm_le_pi_norm _ l).trans (closedBallPiInclusion_norm_le hr.le x)
    · rw [hv l hl,norm_zero];exact hr.le
  have hwn (l : CoTreeLink n) : ‖w l‖≤r := by
    by_cases hl : l∈B
    · rw [show w l=closedBallPiInclusion r y l by simp [w,pin,hl]]
      exact (norm_le_pi_norm _ l).trans (closedBallPiInclusion_norm_le hr.le y)
    · rw [hw l hl,norm_zero];exact hr.le
  have hrect : ∀a∈Icc (0:ℝ) 1,∀c∈Icc (0:ℝ) 1,∀l∉H,‖((0 : LogField n)+a•v+c•w) l‖≤2*r := by
    intro a ha c hc l _
    simp only [zero_add,Pi.add_apply,Pi.smul_apply]
    calc
      _ ≤‖a•v l‖+‖c•w l‖ := norm_add_le _ _
      _ =a*‖v l‖+c*‖w l‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha.1,abs_of_nonneg hc.1]
      _ ≤1*r+1*r := add_le_add (mul_le_mul ha.2 (hvn l) (norm_nonneg _) (by norm_num))
        (mul_le_mul hc.2 (hwn l) (norm_nonneg _) (by norm_num))
      _ =_ := by ring
  have hsA : A⊆Hᶜ := fun _ h => Finset.mem_compl.mpr (fun hh => Finset.disjoint_left.mp hHA hh h)
  have hsB : B⊆Hᶜ := fun _ h => Finset.mem_compl.mpr (fun hh => Finset.disjoint_left.mp hHB hh h)
  have hpatch := abs_patch_increment_le_squareSource n hβ hr hrr H A B hsA hsB 0 v w hv hw hrect R hsep
  have hqlog : -Real.log (Q (x,y))=F (v+w)+C := by
    have h := neg_log_average_compact n β hr hrπ H (pin Bᶜ (pin Aᶜ b x) y)
    simpa only [Q,patchPairWeight,ContinuousMap.coe_mk,ν,W,F,C,hxy] using h
  have h0log : -Real.log (Q (b,b))=F 0+C := by
    change -Real.log (patchPairWeight ν W H A B b (b,b))=_
    rw [patchPairWeight_base]
    have h := neg_log_average_compact n β hr hrπ H b
    simpa only [hbase] using h
  have hxlog : -Real.log (L x)=F v+C := by
    have h := neg_log_average_compact n β hr hrπ H (pin Aᶜ b x)
    simpa only [L,patchSideWeight,ContinuousMap.coe_mk,ν,W,F,C,hx] using h
  have hylog : -Real.log (P y)=F w+C := by
    have h := neg_log_average_compact n β hr hrπ H (pin Bᶜ b y)
    simpa only [P,patchSideWeight,ContinuousMap.coe_mk,ν,W,F,C,hy] using h
  have hlog : Real.log K=-(F (v+w)-F v-F w+F 0) := by
    dsimp only [K]
    rw [Real.log_div (mul_pos (hq _) (hq _)).ne' (mul_pos (hl _) (hp _)).ne',
      Real.log_mul (hq _).ne' (hq _).ne',Real.log_mul (hl _).ne' (hp _).ne']
    linarith
  have hvS : blockSquareSource A v=blockSquareSource A (closedBallPiInclusion r x) := by
    apply Finset.sum_congr rfl
    intro l hl
    simp [v,pin,hl]
  have hwS : blockSquareSource B w=blockSquareSource B (closedBallPiInclusion r y) := by
    apply Finset.sum_congr rfl
    intro l hl
    simp [w,pin,hl]
  have hz : |Real.log K|≤(boundaryPatchDecay R/2)*(β*(blockSquareSource A (closedBallPiInclusion r x)+
      blockSquareSource B (closedBallPiInclusion r y))) := by
    rw [hlog,abs_neg]
    simpa only [zero_add,hvS,hwS,mul_assoc] using hpatch
  have hβ0 := (couplingThreshold_pos.trans_le hβ).le
  have hsource := boundaryPatchDecay_le_source hR
  have hm := abs_exp_sub_one_le_source (z := Real.log K) (a := boundaryPatchDecay R/2)
    (t := 1/65536) (x := β*(blockSquareSource A (closedBallPiInclusion r x)+blockSquareSource B (closedBallPiInclusion r y)))
    (by positivity) (by norm_num) (by linarith)
    (mul_nonneg hβ0 (add_nonneg (blockSquareSource_nonneg _ _) (blockSquareSource_nonneg _ _))) hz
  rw [Real.exp_log hK] at hm
  apply hm.trans_eq
  unfold compactSquareSource
  simp only [ContinuousMap.coe_mk]
  rw [←Real.exp_add]
  congr 1 <;> ring_nf

open SU2WilsonCoordinates SU2WilsonBlockPilot StrongCouplingCrossing
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.FiniteWitnesses
open CompactTransferGap WilsonPinnedIntegral WilsonBlockElimination

/-- Spatially small interaction of two changes in the integration region, for
actual Wilson-Haar normalizers at zero exterior. The exposed-patch cost and
both generated marginal laws are retained. -/
theorem zero_boundary_patch_normalizer_ratio_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius) (hrπ : r<Real.pi)
    (H A B : Finset (CoTreeLink n)) (hHA : Disjoint H A) (hHB : Disjoint H B) (hAB : Disjoint A B)
    (R : ℝ) (hR : boundaryPatchSourceDistance≤R)
    (hsep : ∀j∈A,∀k∈B,R≤dist j.val.val k.val.val) :
    let _ := closedBallProbability_probability (E := Vector) hr
    let ν := closedBallProbability (E := Vector) r
    let W := compactWeight n β hr hrπ
    let b : CompactField n r := fun _ => compactZero hr.le
    |average ν (H∪A∪B)ᶜ W b*average ν Hᶜ W b/
      (average ν (H∪A)ᶜ W b*average ν (H∪B)ᶜ W b)-1|≤
      (65536*boundaryPatchDecay R)*Real.exp ((3/2:ℝ)*((A.card:ℝ)+(B.card:ℝ))) := by
  have := closedBallProbability_probability (E := Vector) hr
  let ν := closedBallProbability (E := Vector) r
  let μ := Measure.pi (fun _ : CoTreeLink n => ν)
  let W := compactWeight n β hr hrπ
  let b : CompactField n r := fun _ => compactZero hr.le
  let Q := patchPairWeight ν W H A B b
  let L := patchSideWeight ν W H A b
  let P := patchSideWeight ν W H B b
  let K := fun p : CompactField n r × CompactField n r => Q p*Q (b,b)/(L p.1*P p.2)
  let ρ := (normalizedLaw μ L).prod (normalizedLaw μ P)
  let S := compactSquareSource n β (1/65536) r A
  let T := compactSquareSource n β (1/65536) r B
  have hg := boundaryPatchDecay_pos R
  have hW : ∀u,0<W u := compactWeight_pos n β hr hrπ
  have hL : ∀u,0<L u := patchSideWeight_pos ν W hW H A b
  have hP : ∀u,0<P u := patchSideWeight_pos ν W hW H B b
  have := isProbabilityMeasure_normalizedLaw μ L hL
  have := isProbabilityMeasure_normalizedLaw μ P hP
  have hK : Continuous K := (Q.continuous.mul continuous_const).div
    ((L.continuous.comp continuous_fst).mul (P.continuous.comp continuous_snd))
    (fun p => (mul_pos (hL p.1) (hP p.2)).ne')
  have hiK := IntegralKernel.integrable_continuous_fun ρ hK
  have hia := IntegralKernel.integrable_continuous_fun ρ (hK.sub (continuous_const (y := (1:ℝ)))).norm
  have hiS : Integrable (fun p => (65536*boundaryPatchDecay R)*(S p.1*T p.2)) ρ :=
    IntegralKernel.integrable_continuous_fun ρ (by fun_prop)
  have hid := patch_normalizer_crossRatio ν W hW H A B hAB b
  change |(average ν (H∪A∪B)ᶜ W b*average ν Hᶜ W b/
      (average ν (H∪A)ᶜ W b*average ν (H∪B)ᶜ W b))-1|≤_
  rw [hid]
  change |(∫p,K p ∂ρ)-1|≤_
  have hsub : (∫p,K p ∂ρ)-1=∫p,K p-1 ∂ρ := by
    rw [integral_sub hiK (integrable_const 1)]
    simp
  rw [hsub]
  have ha := norm_integral_le_integral_norm (μ := ρ) (f := fun p => K p-1)
  simp only [Real.norm_eq_abs] at ha hia
  apply ha.trans
  calc
    _ ≤∫p,(65536*boundaryPatchDecay R)*(S p.1*T p.2) ∂ρ := by
      apply integral_mono hia hiS
      intro p
      exact compact_patch_crossRatio_source_le n hβ hr hrr hrπ H A B hHA hHB hAB R hR hsep p.1 p.2
    _ =(65536*boundaryPatchDecay R)*((∫x,S x ∂normalizedLaw μ L)*(∫y,T y ∂normalizedLaw μ P)) := by
      rw [integral_const_mul]
      exact congrArg (fun z => (65536*boundaryPatchDecay R)*z) (integral_prod_mul _ _)
    _ ≤(65536*boundaryPatchDecay R)*(Real.exp (98304*(1/65536)*(A.card:ℝ))*
        Real.exp (98304*(1/65536)*(B.card:ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul
      · exact patchSideLaw_squareSource_le n hβ (by norm_num) le_rfl hr hrr H A A hHA (Finset.Subset.refl _)
      · exact patchSideLaw_squareSource_le n hβ (by norm_num) le_rfl hr hrr H B B hHB (Finset.Subset.refl _)
      · exact integral_nonneg (fun _ => Real.exp_nonneg _)
      · exact Real.exp_nonneg _
    _ =_ := by rw [←Real.exp_add];congr 2;ring

open SU2WilsonCoordinates SU2WilsonBlockPilot StrongCouplingCrossing
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.FiniteWitnesses
open CompactTransferGap WilsonPinnedIntegral WilsonBlockElimination

/-- Actual compact product normalizer at an arbitrary admissible exterior. -/
def compactLogNormalizer (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (H : Finset (CoTreeLink n)) (b : CompactField n r) : ℝ :=
  let _ := closedBallProbability_probability (E := Vector) hr
  Real.log (average (closedBallProbability (E := Vector) r) Hᶜ (compactWeight n β hr hrπ) b)

/-- Exact zero-exterior log normalizer with the normalized compact product
reference. Region-dependent reference volumes remain in this definition. -/
def zeroExteriorLogNormalizer (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (H : Finset (CoTreeLink n)) : ℝ :=
  compactLogNormalizer n β hr hrπ H (fun _ => compactZero hr.le)

def boundaryLogRatioConstant : ℝ :=
  131072*boundaryPartitionRowConstant*Real.exp 3
lemma boundaryLogRatioConstant_pos : 0<boundaryLogRatioConstant := by
  unfold boundaryLogRatioConstant
  exact mul_pos (mul_pos (by norm_num) boundaryPartitionRowConstant_pos) (Real.exp_pos _)

/-- Fixed separation at which both the source and the logarithm estimates
apply. It is independent of volume, coupling, and the integrated region. -/
def boundaryLogRatioDistance : ℝ :=
  max boundaryPatchSourceDistance (Real.log boundaryLogRatioConstant/spatialRate)

lemma boundaryLogRatio_small {R : ℝ} (hR : boundaryLogRatioDistance≤R) :
    boundaryLogRatioConstant*Real.exp (-spatialRate*R)≤1 := by
  have hC := boundaryLogRatioConstant_pos
  have hlog : Real.log boundaryLogRatioConstant≤spatialRate*R := by
    have h := (le_max_right boundaryPatchSourceDistance (Real.log boundaryLogRatioConstant/spatialRate)).trans hR
    exact (div_le_iff₀ spatialRate_pos).mp h |>.trans_eq (mul_comm _ _)
  calc
    _ ≤boundaryLogRatioConstant*Real.exp (-Real.log boundaryLogRatioConstant) := by
      gcongr
      linarith
    _ =1 := by rw [Real.exp_neg,Real.exp_log boundaryLogRatioConstant_pos,mul_inv_cancel₀ hC.ne']

/-- The bound is uniform in the accumulated integration region H. This
uniformity permits telescoping arbitrary disjoint patches. -/
theorem zero_boundary_singleton_logNormalizer_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius) (hrπ : r<Real.pi)
    (H : Finset (CoTreeLink n)) (j k : CoTreeLink n) (hj : j∉H) (hk : k∉H) (hjk : j≠k)
    (hsep : boundaryLogRatioDistance≤dist j.val.val k.val.val) :
    |zeroExteriorLogNormalizer n β hr hrπ (insert k (insert j H))-
      zeroExteriorLogNormalizer n β hr hrπ (insert j H)-
      zeroExteriorLogNormalizer n β hr hrπ (insert k H)+zeroExteriorLogNormalizer n β hr hrπ H|≤
      boundaryLogRatioConstant*Real.exp (-spatialRate*dist j.val.val k.val.val) := by
  have := closedBallProbability_probability (E := Vector) hr
  let ν := closedBallProbability (E := Vector) r
  let W := compactWeight n β hr hrπ
  let b : CompactField n r := fun _ => compactZero hr.le
  let Z (S : Finset (CoTreeLink n)) := average ν Sᶜ W b
  let K := Z (insert k (insert j H))*Z H/(Z (insert j H)*Z (insert k H))
  have hZ (S : Finset (CoTreeLink n)) : 0<Z S := average_pos ν Sᶜ W (compactWeight_pos n β hr hrπ) b
  have hK : 0<K := div_pos (mul_pos (hZ _) (hZ _)) (mul_pos (hZ _) (hZ _))
  have hHA : Disjoint H {j} := by simpa only [Finset.disjoint_singleton_right] using hj
  have hHB : Disjoint H {k} := by simpa only [Finset.disjoint_singleton_right] using hk
  have hAB : Disjoint ({j} : Finset (CoTreeLink n)) {k} := by simpa using hjk
  have hR := (le_max_left boundaryPatchSourceDistance (Real.log boundaryLogRatioConstant/spatialRate)).trans hsep
  have h := zero_boundary_patch_normalizer_ratio_le n hβ hr hrr hrπ H {j} {k} hHA hHB hAB
    (dist j.val.val k.val.val) hR (by intro a ha c hc;rw [Finset.mem_singleton.mp ha,Finset.mem_singleton.mp hc])
  have hbound : |K-1|≤(65536*boundaryPatchDecay (dist j.val.val k.val.val))*Real.exp 3 := by
    simpa only [Finset.union_singleton,Finset.card_singleton,Nat.cast_one,show (3/2:ℝ)*(1+1)=3 by norm_num] using h
  have hsmall := boundaryLogRatio_small hsep
  have hhalf : |K-1|≤1/2 := by
    unfold boundaryLogRatioConstant boundaryPatchDecay at *
    nlinarith
  have hlog := abs_log_le_twice_sub_one hK hhalf
  have hid : Real.log K=zeroExteriorLogNormalizer n β hr hrπ (insert k (insert j H))-
      zeroExteriorLogNormalizer n β hr hrπ (insert j H)-
      zeroExteriorLogNormalizer n β hr hrπ (insert k H)+zeroExteriorLogNormalizer n β hr hrπ H := by
    dsimp only [K]
    rw [Real.log_div (mul_pos (hZ _) (hZ _)).ne' (mul_pos (hZ _) (hZ _)).ne',
      Real.log_mul (hZ _).ne' (hZ _).ne',Real.log_mul (hZ _).ne' (hZ _).ne']
    unfold zeroExteriorLogNormalizer compactLogNormalizer
    dsimp only [Z,ν,W,b]
    ring
  rw [←hid]
  apply hlog.trans
  have h2 := mul_le_mul_of_nonneg_left hbound (show (0:ℝ)≤2 by norm_num)
  convert h2 using 1
  unfold boundaryLogRatioConstant boundaryPatchDecay
  ring

/-- Additive spatial interaction of arbitrary disjoint region changes.
Unlike the two-patch ratio envelope, this bound has no exponential loss in
patch cardinality. All intermediate regions use their actual normalizers. -/
theorem zero_boundary_patch_logNormalizer_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius) (hrπ : r<Real.pi)
    (H A B : Finset (CoTreeLink n)) (hHA : Disjoint H A) (hHB : Disjoint H B) (hAB : Disjoint A B)
    (hsep : ∀j∈A,∀k∈B,boundaryLogRatioDistance≤dist j.val.val k.val.val) :
    |zeroExteriorLogNormalizer n β hr hrπ (H∪A∪B)-zeroExteriorLogNormalizer n β hr hrπ (H∪A)-
      zeroExteriorLogNormalizer n β hr hrπ (H∪B)+zeroExteriorLogNormalizer n β hr hrπ H|≤
      ∑j∈A,∑k∈B,boundaryLogRatioConstant*Real.exp (-spatialRate*dist j.val.val k.val.val) := by
  apply abs_set_mixed_difference_le_sum _ _ H A B hHA hHB hAB
  intro K j hj k hk hjK hkK
  have hne : j≠k := by intro he;subst k;exact Finset.disjoint_left.mp hAB hj hk
  exact zero_boundary_singleton_logNormalizer_le n hβ hr hrr hrπ K j k hjK hkK hne (hsep j hj k hk)

end Spatial

open SU2WilsonCoordinates SU2WilsonBlockPilot StrongCouplingCrossing
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.FiniteWitnesses

lemma norm_replacement_rectangle_le {ι : Type*} [DecidableEq ι] {r : ℝ} (b : (ι → Vector))
    (hb : ∀l,‖b l‖≤r) (j k : ι) (hjk : j≠k) (x y : Vector)
    (hx : ‖x‖≤r) (hy : ‖y‖≤r) {a c : ℝ} (ha : a∈Set.Icc (0:ℝ) 1) (hc : c∈Set.Icc (0:ℝ) 1)
    (l : ι) :
    ‖(b+a•(Pi.single j (x-b j) : (ι → Vector))+c•(Pi.single k (y-b k) : (ι → Vector))) l‖≤r := by
  by_cases hlj : l=j
  · subst l
    simpa only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,Pi.single_eq_of_ne hjk,smul_zero,add_zero] using
      norm_affine_segment_le (hb j) hx ha
  · by_cases hlk : l=k
    · subst l
      simpa only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,Pi.single_eq_of_ne hjk.symm,smul_zero,add_zero] using
        norm_affine_segment_le (hb k) hy hc
    · simpa only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne hlj,Pi.single_eq_of_ne hlk,smul_zero,add_zero] using hb l

namespace Spatial
/-- The integrand in the exact changing-region ratio is controlled for every
admissible compact exterior and every pair of exposed coordinate values. -/
theorem compact_singleton_log_crossRatio_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius) (hrπ : r<Real.pi)
    (H : Finset (CoTreeLink n)) (j k : CoTreeLink n) (hj : j∉H) (hk : k∉H) (hjk : j≠k)
    (b x y : CompactField n r) :
    let _ := closedBallProbability_probability (E := Vector) hr
    let ν := closedBallProbability (E := Vector) r
    let W := compactWeight n β hr hrπ
    let Q := patchPairWeight ν W H {j} {k} b
    |Real.log (Q (x,y)*Q (b,b)/(Q (x,b)*Q (b,y)))|≤
      4*β*r^2*(512*(Real.exp covarianceRate+Real.exp (heatBathRate/2)))*
        Real.exp (-covarianceRate*dist j.val.val k.val.val) := by
  have := closedBallProbability_probability (E := Vector) hr
  let ν := closedBallProbability (E := Vector) r
  let W := compactWeight n β hr hrπ
  let Q := patchPairWeight ν W H {j} {k} b
  let u := closedBallPiInclusion r b
  let v := closedBallPiInclusion r x j-u j
  let w := closedBallPiInclusion r y k-u k
  let F := frozenLogPartition n β r H
  let C := Real.log (volume.real (Metric.ball (0 : H → Vector) r))
  have hW : ∀z,0<W z := compactWeight_pos n β hr hrπ
  have hQ : ∀p,0<Q p := patchPairWeight_pos ν W hW H {j} {k} b
  have hAB : Disjoint ({j}:Finset (CoTreeLink n)) {k} := by simpa using hjk
  have hu (l : CoTreeLink n) : ‖u l‖≤r :=
    (norm_le_pi_norm _ l).trans (closedBallPiInclusion_norm_le hr.le b)
  have hx : ‖closedBallPiInclusion r x j‖≤r :=
    (norm_le_pi_norm _ j).trans (closedBallPiInclusion_norm_le hr.le x)
  have hy : ‖closedBallPiInclusion r y k‖≤r :=
    (norm_le_pi_norm _ k).trans (closedBallPiInclusion_norm_le hr.le y)
  have hrect : ∀a∈Set.Icc (0:ℝ) 1,∀c∈Set.Icc (0:ℝ) 1,∀l∉H,
      ‖(u+a•(Pi.single j v : LogField n)+c•(Pi.single k w : LogField n)) l‖≤2*r := by
    intro a ha c hc l hl
    exact (norm_replacement_rectangle_le u hu j k hjk _ _ hx hy ha hc l).trans (by linarith)
  have hinc := abs_frozenBoundaryIncrement_le n hβ hr hrr H u j k hj hk v w hrect
  have hv : ‖v‖≤2*r := (norm_sub_le _ _).trans (by linarith [hu j])
  have hw : ‖w‖≤2*r := (norm_sub_le _ _).trans (by linarith [hu k])
  have hpinx : closedBallPiInclusion r (pin ({j}:Finset (CoTreeLink n))ᶜ b x)=u+Pi.single j v := by
    funext l
    by_cases hl : l=j
    · subst l;simp [pin,closedBallPiInclusion,u,v]
    · simp [pin,closedBallPiInclusion,u,hl]
  have hpiny : closedBallPiInclusion r (pin ({k}:Finset (CoTreeLink n))ᶜ b y)=u+Pi.single k w := by
    funext l
    by_cases hl : l=k
    · subst l;simp [pin,closedBallPiInclusion,u,w]
    · simp [pin,closedBallPiInclusion,u,hl]
  have hpinxy : closedBallPiInclusion r (pin ({k}:Finset (CoTreeLink n))ᶜ
      (pin ({j}:Finset (CoTreeLink n))ᶜ b x) y)=u+Pi.single j v+Pi.single k w := by
    funext l
    by_cases hlj : l=j
    · subst l;simp [pin,closedBallPiInclusion,u,v,hjk]
    · by_cases hlk : l=k
      · subst l;simp [pin,closedBallPiInclusion,u,w,hjk.symm]
      · simp [pin,closedBallPiInclusion,u,hlj,hlk]
  have hqlog : -Real.log (Q (x,y))=F (u+Pi.single j v+Pi.single k w)+C := by
    have h := neg_log_average_compact n β hr hrπ H (pin ({k}:Finset (CoTreeLink n))ᶜ
      (pin ({j}:Finset (CoTreeLink n))ᶜ b x) y)
    simpa only [Q,patchPairWeight,ContinuousMap.coe_mk,ν,W,F,C,hpinxy] using h
  have h0log : -Real.log (Q (b,b))=F u+C := by
    change -Real.log (patchPairWeight ν W H {j} {k} b (b,b))=_
    rw [patchPairWeight_base]
    exact neg_log_average_compact n β hr hrπ H b
  have hxlog : -Real.log (Q (x,b))=F (u+Pi.single j v)+C := by
    change -Real.log (patchPairWeight ν W H {j} {k} b (x,b))=_
    rw [patchPairWeight_left ν W H {j} {k} hAB b x]
    have h := neg_log_average_compact n β hr hrπ H (pin ({j}:Finset (CoTreeLink n))ᶜ b x)
    simpa only [patchSideWeight,ContinuousMap.coe_mk,ν,W,F,C,hpinx] using h
  have hylog : -Real.log (Q (b,y))=F (u+Pi.single k w)+C := by
    change -Real.log (patchPairWeight ν W H {j} {k} b (b,y))=_
    rw [patchPairWeight_right ν W H {j} {k} b y]
    have h := neg_log_average_compact n β hr hrπ H (pin ({k}:Finset (CoTreeLink n))ᶜ b y)
    simpa only [patchSideWeight,ContinuousMap.coe_mk,ν,W,F,C,hpiny] using h
  have hlog : Real.log (Q (x,y)*Q (b,b)/(Q (x,b)*Q (b,y)))=-frozenBoundaryIncrement n β r H u j k v w := by
    rw [Real.log_div (mul_pos (hQ _) (hQ _)).ne' (mul_pos (hQ _) (hQ _)).ne',
      Real.log_mul (hQ _).ne' (hQ _).ne',Real.log_mul (hQ _).ne' (hQ _).ne']
    unfold frozenBoundaryIncrement
    dsimp only [F] at hqlog h0log hxlog hylog
    linarith
  change |Real.log (Q (x,y)*Q (b,b)/(Q (x,b)*Q (b,y)))|≤_
  rw [hlog,abs_neg]
  apply hinc.trans
  have hm := mul_le_mul hv hw (norm_nonneg _) (by linarith : 0≤2*r)
  have hβ0 := (couplingThreshold_pos.trans_le hβ).le
  have hc : 0≤(512*(Real.exp covarianceRate+Real.exp (heatBathRate/2)))*β*
      Real.exp (-covarianceRate*dist j.val.val k.val.val) := by positivity
  have h := mul_le_mul_of_nonneg_left hm hc
  convert h using 1 <;> ring

/-- Changing two integrated coordinates has the same deterministic spatial
bound at every admissible exterior, uniformly in the intermediate region. -/
theorem compact_singleton_logNormalizer_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius) (hrπ : r<Real.pi)
    (H : Finset (CoTreeLink n)) (j k : CoTreeLink n) (hj : j∉H) (hk : k∉H) (hjk : j≠k)
    (b : CompactField n r) :
    |compactLogNormalizer n β hr hrπ (insert k (insert j H)) b-
      compactLogNormalizer n β hr hrπ (insert j H) b-
      compactLogNormalizer n β hr hrπ (insert k H) b+compactLogNormalizer n β hr hrπ H b|≤
      4*β*r^2*(512*(Real.exp covarianceRate+Real.exp (heatBathRate/2)))*
        Real.exp (-covarianceRate*dist j.val.val k.val.val) := by
  have := closedBallProbability_probability (E := Vector) hr
  let ν := closedBallProbability (E := Vector) r
  let μ := Measure.pi (fun _ : CoTreeLink n => ν)
  let W := compactWeight n β hr hrπ
  let Q := patchPairWeight ν W H {j} {k} b
  have hW : ∀z,0<W z := compactWeight_pos n β hr hrπ
  have hQ : ∀p,0<Q p := patchPairWeight_pos ν W hW H {j} {k} b
  have hAB : Disjoint ({j}:Finset (CoTreeLink n)) {k} := by simpa using hjk
  have h := abs_log_normalizer_crossRatio_le μ μ Q hQ b b
    (fun p => compact_singleton_log_crossRatio_le n hβ hr hrr hrπ H j k hj hk hjk b p.1 p.2)
  have hL : (∫x,Q (x,b) ∂μ)=average ν (insert j H)ᶜ W b := by
    have he (x : CompactField n r) : Q (x,b)=patchSideWeight ν W H {j} b x :=
      patchPairWeight_left ν W H {j} {k} hAB b x
    simp_rw [he]
    simpa only [Finset.union_singleton] using integral_patchSideWeight ν W H {j} b
  have hR : (∫y,Q (b,y) ∂μ)=average ν (insert k H)ᶜ W b := by
    have he (y : CompactField n r) : Q (b,y)=patchSideWeight ν W H {k} b y :=
      patchPairWeight_right ν W H {j} {k} b y
    simp_rw [he]
    simpa only [Finset.union_singleton] using integral_patchSideWeight ν W H {k} b
  have htot : (∫p,Q p ∂μ.prod μ)=average ν (insert k (insert j H))ᶜ W b := by
    simpa only [Finset.union_singleton] using integral_patchPairWeight ν W H {j} {k} b
  have hbase : Q (b,b)=average ν Hᶜ W b := patchPairWeight_base ν W H {j} {k} b
  rw [htot,hbase,hL,hR] at h
  have hZ (S : Finset (CoTreeLink n)) : 0<average ν Sᶜ W b := average_pos ν Sᶜ W hW b
  rw [Real.log_div (mul_pos (hZ _) (hZ _)).ne' (mul_pos (hZ _) (hZ _)).ne',
    Real.log_mul (hZ _).ne' (hZ _).ne',Real.log_mul (hZ _).ne' (hZ _).ne'] at h
  unfold compactLogNormalizer
  dsimp only [ν,W] at h
  convert h using 1
  congr 1
  ring

/-- Uniform singleton estimates compose for arbitrary separated or adjacent
patches, retaining the full additive pair kernel. -/
theorem compact_patch_logNormalizer_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius) (hrπ : r<Real.pi)
    (H A B : Finset (CoTreeLink n)) (hHA : Disjoint H A) (hHB : Disjoint H B) (hAB : Disjoint A B)
    (b : CompactField n r) :
    |compactLogNormalizer n β hr hrπ (H∪A∪B) b-compactLogNormalizer n β hr hrπ (H∪A) b-
      compactLogNormalizer n β hr hrπ (H∪B) b+compactLogNormalizer n β hr hrπ H b|≤
      ∑j∈A,∑k∈B,4*β*r^2*(512*(Real.exp covarianceRate+Real.exp (heatBathRate/2)))*
        Real.exp (-covarianceRate*dist j.val.val k.val.val) := by
  apply abs_set_mixed_difference_le_sum
    (fun K => compactLogNormalizer n β hr hrπ K b)
    (fun j k => 4*β*r^2*(512*(Real.exp covarianceRate+Real.exp (heatBathRate/2)))*
      Real.exp (-covarianceRate*dist j.val.val k.val.val)) H A B hHA hHB hAB
  intro K j hj k hk hjK hkK
  have hne : j≠k := by intro he;subst k;exact Finset.disjoint_left.mp hAB hj hk
  exact compact_singleton_logNormalizer_le n hβ hr hrr hrπ K j k hjK hkK hne b


section HeldNormalizerExpansion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open SU2WilsonCoordinates SU2WilsonBlockPilot StrongCouplingCrossing
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap
open Mettapedia.ProbabilityTheory.LogConcave

/-- The one-coordinate reference correction from conditional Haar to normalized
Lebesgue measure on the logarithmic ball. -/
def haarReferenceLogRatio (r : ℝ) : ℝ :=
  Real.log (volume.real (Metric.ball (0 : Vector) r))-
    Real.log (∫a in Metric.ball (0 : Vector) r,haarJacobian a)

/-- Exact logarithmic conversion between the actual Haar marginal and the
compact reference normalizer; the exterior Jacobian is not discarded. -/
theorem log_average_smallHaar_eq_compactLogNormalizer (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (CoTreeLink n)) (b : CompactField n r) :
    let _ := smallHaar_probability hr hrπ.le
    Real.log (average (smallHaar r) sᶜ (reducedWeight n β 1)
      (expField n (closedBallPiInclusion r b)))=
      compactLogNormalizer n β hr hrπ s b-
        ∑l∈sᶜ,Real.log (haarJacobian (closedBallPiInclusion r b l))+
          (s.card:ℝ)*haarReferenceLogRatio r := by
  have := smallHaar_probability hr hrπ.le
  dsimp only
  have hb : ∀l∉s,‖closedBallPiInclusion r b l‖<Real.pi := fun l _ =>
    ((norm_le_pi_norm _ l).trans (closedBallPiInclusion_norm_le hr.le b)).trans_lt hrπ
  have hZ := frozenPartition_pos n β hr hrπ.le s (closedBallPiInclusion r b) hb
  have hJ := integral_productJacobian_ball_pos (ι := s) hr hrπ.le
  rw [average_smallHaar_eq_frozenPartition n β hr hrπ.le s _ hb,
    Real.log_div (mul_ne_zero (Real.exp_ne_zero _) hZ.ne') hJ.ne',
    Real.log_mul (Real.exp_ne_zero _) hZ.ne',Real.log_exp]
  have he := neg_log_average_compact n β hr hrπ s b
  change -compactLogNormalizer n β hr hrπ s b=frozenLogPartition n β r s (closedBallPiInclusion r b)+_ at he
  simp only [frozenLogPartition,volume_real_pi_ball_eq_pow hr,Real.log_pow,Fintype.card_coe] at he
  rw [integral_productJacobian_ball_eq_pow hr,Real.log_pow,Fintype.card_coe]
  unfold haarReferenceLogRatio
  linarith

open SU2WilsonCoordinates SU2WilsonBlockPilot StrongCouplingCrossing
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.FiniteWitnesses

lemma compactLogNormalizer_local (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (H : Finset (CoTreeLink n)) :
    WilsonLocalResponse.DependsOn Hᶜ (compactLogNormalizer n β hr hrπ H) := by
  have := closedBallProbability_probability (E := Vector) hr
  intro b b' hb
  exact congrArg Real.log (average_local (closedBallProbability (E := Vector) r) Hᶜ
    (compactWeight n β hr hrπ) b b' hb)

/-- Held-coordinate changes retain the same spatial kernel as changes of the
integrated region. The complementary integration domain is explicit. -/
theorem compact_held_patch_logNormalizer_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius) (hrπ : r<Real.pi)
    (H A B : Finset (CoTreeLink n)) (hHA : Disjoint H A) (hHB : Disjoint H B) (hAB : Disjoint A B)
    (b : CompactField n r) :
    |compactLogNormalizer n β hr hrπ (H∪A∪B)ᶜ b-compactLogNormalizer n β hr hrπ (H∪A)ᶜ b-
      compactLogNormalizer n β hr hrπ (H∪B)ᶜ b+compactLogNormalizer n β hr hrπ Hᶜ b|≤
      ∑j∈A,∑k∈B,4*β*r^2*(512*(Real.exp covarianceRate+Real.exp (heatBathRate/2)))*
        Real.exp (-covarianceRate*dist j.val.val k.val.val) := by
  apply abs_compl_set_mixed_difference_le
    (fun K => compactLogNormalizer n β hr hrπ K b) H A B hHA hHB hAB
  intro K hKA hKB
  exact compact_patch_logNormalizer_le n hβ hr hrr hrπ K A B hKA hKB hAB b

/-- Inserting one held coordinate into an otherwise integrated field. -/
def heldNormalizerAnchor (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (T : Finset (CoTreeLink n)) (j : CoTreeLink n) (b : CompactField n r) : ℝ :=
  compactLogNormalizer n β hr hrπ (insert j T)ᶜ b-compactLogNormalizer n β hr hrπ Tᶜ b

lemma heldNormalizerAnchor_local (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (T : Finset (CoTreeLink n)) (j : CoTreeLink n) :
    WilsonLocalResponse.DependsOn (insert j T) (heldNormalizerAnchor n β hr hrπ T j) := by
  intro b b' hb
  have h1 := compactLogNormalizer_local n β hr hrπ (insert j T)ᶜ b b'
  have h2 := compactLogNormalizer_local n β hr hrπ Tᶜ b b'
  simp only [compl_compl] at h1 h2
  unfold heldNormalizerAnchor
  rw [h1 hb,h2 (fun l hl => hb l (Finset.mem_insert_of_mem hl))]

end HeldNormalizerExpansion


section CompactNormalizerRegularity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option exponentiation.threshold 4000
/-- The all-integrated compact normalizer is a vacuum scalar. -/
lemma compactLogNormalizer_univ_eq_zeroExterior (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (b : CompactField n r) :
    compactLogNormalizer n β hr hrπ Finset.univ b=
      zeroExteriorLogNormalizer n β hr hrπ Finset.univ := by
  apply compactLogNormalizer_local
  intro l hl
  simp only [Finset.compl_univ,Finset.notMem_empty] at hl

lemma continuous_compactLogNormalizer (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (H : Finset (CoTreeLink n)) : Continuous (compactLogNormalizer n β hr hrπ H) := by
  have := closedBallProbability_probability (E := Vector) hr
  exact (average (closedBallProbability (E := Vector) r) Hᶜ (compactWeight n β hr hrπ)).continuous.log
    (fun b => (average_pos _ _ _ (compactWeight_pos n β hr hrπ) b).ne')
lemma continuous_heldNormalizerAnchor (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (T : Finset (CoTreeLink n)) (j : CoTreeLink n) : Continuous (heldNormalizerAnchor n β hr hrπ T j) :=
  (continuous_compactLogNormalizer n β hr hrπ _).sub (continuous_compactLogNormalizer n β hr hrπ _)

end CompactNormalizerRegularity

end Spatial

namespace RelativeBackground
open Spatial WilsonDyadicGeometry StrongCouplingCrossing
open _root_.ProbabilityTheory Mettapedia.ProbabilityTheory.ConditionalMoments

def covarianceRate : ℝ := heatBathRate/8
lemma covarianceRate_pos : 0<covarianceRate := div_pos heatBathRate_pos (by norm_num)

structure FrozenChart where
  n : ℕ
  β : ℝ
  r : ℝ
  links : Finset (CoTreeLink n)
  exterior : LogField n
  coarse : CoarseConfig n
  reference : SU2WilsonAssembly.ScaleTwo.TreeGauge.Field n
  curvature : CurvatureAdmissible n coarse reference links
  coupling : couplingThreshold≤β
  radius_pos : 0<r
  radius_le : 2*r≤chartRadius
  exterior_le : ∀l∉links,‖exterior l‖≤2*r

namespace FrozenChart
variable (R : FrozenChart)
lemma radius_pi : R.r<Real.pi := by
  have h := R.radius_le.trans_lt chartRadius_lt_one
  linarith [Real.two_le_pi,R.radius_pos]
lemma twice_radius_pi : 2*R.r<Real.pi :=
  (R.radius_le.trans_lt chartRadius_lt_one).trans (by linarith [Real.two_le_pi])
abbrev Field := R.links → Metric.closedBall (0 : Vector) R.r

def field (A : R.Field) : LogField R.n :=
  freezeCoordinates R.links R.exterior (closedBallPiInclusion R.r A)
lemma continuous_field : Continuous R.field :=
  (contDiff_freezeCoordinates R.links R.exterior (k := 2)).continuous.comp (continuous_closedBallPiInclusion R.r)
lemma field_norm_le (A : R.Field) : ‖R.field A‖≤2*R.r :=
  norm_freezeCoordinates_le R.links R.exterior _ (by linarith [R.radius_pos])
    ((closedBallPiInclusion_norm_le R.radius_pos.le A).trans (by linarith [R.radius_pos])) R.exterior_le
lemma field_chart (A : R.Field) (l : CoTreeLink R.n) : ‖R.field A l‖<Real.pi :=
  ((norm_le_pi_norm _ l).trans (R.field_norm_le A)).trans_lt R.twice_radius_pi

/-- The actual frozen density, presented to the shared compact-kernel calculus. -/
def kernel : CompactGibbsChart where
  n := R.n
  r := R.r
  links := R.links
  radius_pos := R.radius_pos
  logWeight := ⟨fun A => -translatedHamiltonian R.n R.β R.coarse R.reference (R.field A),by
    apply Continuous.neg
    apply continuous_iff_continuousAt.mpr
    intro A
    exact (contDiffAt_translatedHamiltonian R.n R.β R.coarse R.reference
      (contDiff_translatedAction R.n R.coarse R.reference).contDiffAt (R.field_chart A)).continuousAt.comp R.continuous_field.continuousAt⟩

def weight : C(R.Field,ℝ) :=
  ⟨fun A => Real.exp (-translatedHamiltonian R.n R.β R.coarse R.reference (R.field A)),by
    apply Real.continuous_exp.comp
    apply Continuous.neg
    apply continuous_iff_continuousAt.mpr
    intro A
    exact ((contDiffAt_translatedHamiltonian R.n R.β R.coarse R.reference (contDiff_translatedAction R.n R.coarse R.reference).contDiffAt (R.field_chart A))).continuousAt.comp R.continuous_field.continuousAt⟩
lemma weight_pos (A : R.Field) : 0<R.weight A := Real.exp_pos _
def law : Measure R.Field :=
  (Measure.pi (fun _ : R.links => closedBallProbability (E := Vector) R.r)).tilted
    (fun A => -translatedHamiltonian R.n R.β R.coarse R.reference (R.field A))
lemma probability : IsProbabilityMeasure R.law := by
  exact R.kernel.probability

lemma measurePreserving_law :
    MeasurePreserving (closedBallPiInclusion (ι := R.links) (V := Vector) R.r)
      R.law (frozenLaw R.n R.β R.r R.coarse R.reference R.links R.exterior) :=
  measurePreserving_closedBallPiInclusion_tilted R.radius_pos
    (fun A => translatedHamiltonian R.n R.β R.coarse R.reference (freezeCoordinates R.links R.exterior A))

def colourClass (c : Fin 4 × ZMod 2) : Finset R.links :=
  Finset.univ.filter (fun l => linkColour l.val.val.val=c)
abbrev outside (c : Fin 4 × ZMod 2) : MeasurableSpace R.Field :=
  MeasurableSpace.comap (fun A (l : {l : R.links // linkColour l.val.val.val≠c}) => A l) inferInstance
lemma outside_le (c : Fin 4 × ZMod 2) : R.outside c≤(inferInstance : MeasurableSpace R.Field) :=
  (show Measurable (fun (A : R.Field) (l : {l : R.links // linkColour l.val.val.val≠c}) => A l) by fun_prop).comap_le

def project (c : Fin 4 × ZMod 2) (F : C(R.Field,ℝ)) : C(R.Field,ℝ) := by
  have := closedBallProbability_probability (E := Vector) R.radius_pos
  exact WilsonPinnedIntegral.weightedProject (closedBallProbability (E := Vector) R.r)
    R.weight R.weight_pos (R.colourClass c)ᶜ F
lemma project_condExp (c : Fin 4 × ZMod 2) (F : C(R.Field,ℝ)) :
    (R.project c F : R.Field → ℝ)=ᵐ[R.law] MeasureTheory.condExp (R.outside c) R.law F := by
  exact R.kernel.project_condExp c F

lemma memLp (F : C(R.Field,ℝ)) (p : ENNReal) : MemLp F p R.law := by
  exact R.kernel.memLp F p

def heatBath (F : C(R.Field,ℝ)) : C(R.Field,ℝ) :=
  (8 : ℝ)⁻¹ • ∑c : Fin 4 × ZMod 2,R.project c F
lemma heatBath_condExp (F : C(R.Field,ℝ)) :
    (R.heatBath F : R.Field → ℝ)=ᵐ[R.law] averageCondExp (μ := R.law) R.outside F := by
  exact R.kernel.heatBath_condExp F

lemma variance_heatBath (F : C(R.Field,ℝ)) :
    variance (R.heatBath F) R.law≤Real.exp (-heatBathRate)*variance F R.law := by
  have := R.probability
  have := frozenLaw_probability R.n R.β R.radius_pos R.radius_le R.coarse R.reference R.links R.exterior R.exterior_le
  have hF := R.memLp F 2
  have hAT := variance_contract_pullback R.measurePreserving_law
    (measurableEmbedding_closedBallPiInclusion R.r) (frozenColourOutside R.n R.links)
    (frozenColourOutside_le R.n R.links) tensorizationConstant
    (fun G hG => frozenLaw_approximate_tensorization R.n R.coupling R.radius_pos R.radius_le R.coarse R.reference R.links R.exterior R.exterior_le R.curvature G hG)
    F F.continuous.measurable hF
  have he (c : Fin 4 × ZMod 2) : MeasurableSpace.comap (closedBallPiInclusion R.r)
      (frozenColourOutside R.n R.links c)=R.outside c :=
    comap_closedBallPiInclusion_subtype R.r (fun l : R.links => linkColour l.val.val.val≠c)
  simp_rw [he] at hAT
  rw [variance_congr (R.heatBath_condExp F)]
  have h := variance_averageCondExp_le_exp R.outside R.outside_le F hF tensorizationConstant_pos hAT
  norm_num only [Fintype.card_prod,Fintype.card_fin,ZMod.card,Nat.cast_mul,Nat.cast_ofNat] at h
  simpa only [heatBathRate,neg_div] using h
lemma variance_iterate (F : C(R.Field,ℝ)) (k : ℕ) :
    variance (R.heatBath^[k] F) R.law≤Real.exp (-heatBathRate*k)*variance F R.law := by
  exact R.kernel.variance_iterate heatBathRate R.variance_heatBath F k

/-- The exact Hamiltonian after fixing the specified exterior. -/
def energy (X : R.links → Vector) : ℝ :=
  translatedHamiltonian R.n R.β R.coarse R.reference (freezeCoordinates R.links R.exterior X)

lemma colour_increment (c : Fin 4 × ZMod 2) (B : R.links → Vector) (hB : ‖B‖≤R.r)
    (A : R.colourClass c → Vector) (hA : ‖A‖≤R.r) :
    R.energy (freezeCoordinates (R.colourClass c) B A)-R.energy (freezeCoordinates (R.colourClass c) B 0)=
      ∑j : R.colourClass c,(R.energy (freezeCoordinates (R.colourClass c) B (Pi.single j (A j)))-
        R.energy (freezeCoordinates (R.colourClass c) B 0)) := by
  let t := R.colourClass c
  let t' := t.map (Function.Embedding.subtype (fun l : CoTreeLink R.n => l∈R.links))
  let e : t ≃ t' := Finset.equivMap (Function.Embedding.subtype _) t
  let E := MeasurableEquiv.piCongrLeft (fun _ : t' => Vector) e
  let b := freezeCoordinates R.links R.exterior B
  have hb : ‖b‖≤2*R.r := norm_freezeCoordinates_le R.links R.exterior B
    (by linarith [R.radius_pos]) (hB.trans (by linarith [R.radius_pos])) R.exterior_le
  have hcol (l : CoTreeLink R.n) (hl : l∈t') : linkColour l.val.val=c := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hl
    exact (Finset.mem_filter.mp hj).2
  have hEval (X : t → Vector) (j : t) : E X (e j)=X j :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : t' => Vector) e X j
  have hE0 : E 0=0 := by
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [hEval]
    rfl
  have hEs (j : t) (v : Vector) : E (Pi.single j v)=Pi.single (e j) v := by
    funext i
    obtain ⟨k,rfl⟩ := e.surjective i
    rw [hEval]
    by_cases hk : k=j
    · subst k
      simp
    · have he : e k≠e j := e.injective.ne hk
      simp [hk,he]
  have hEA : ‖E A‖≤2*R.r := by
    apply (pi_norm_le_iff_of_nonneg (by linarith [R.radius_pos] : 0≤2*R.r)).mpr
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [hEval]
    exact (norm_le_pi_norm A i).trans (hA.trans (by linarith [R.radius_pos]))
  have h := translatedHamiltonian_colour_increment R.n R.β R.coarse R.reference t' b c hcol
    (by linarith [R.radius_pos]) R.twice_radius_pi
    (fun l _ => (norm_le_pi_norm b l).trans hb) (E A) hEA
  have hfr (X : t → Vector) :
      freezeCoordinates R.links R.exterior (freezeCoordinates t B X)=freezeCoordinates t' b (E X) :=
    freezeCoordinates_nested R.links t R.exterior B X
  change translatedHamiltonian R.n R.β R.coarse R.reference (freezeCoordinates R.links R.exterior (freezeCoordinates t B A))-
      translatedHamiltonian R.n R.β R.coarse R.reference (freezeCoordinates R.links R.exterior (freezeCoordinates t B 0))=
    ∑j : t,(translatedHamiltonian R.n R.β R.coarse R.reference (freezeCoordinates R.links R.exterior (freezeCoordinates t B (Pi.single j (A j))))-
      translatedHamiltonian R.n R.β R.coarse R.reference (freezeCoordinates R.links R.exterior (freezeCoordinates t B 0)))
  simp_rw [hfr,hE0,hEs]
  rw [h]
  exact (e.sum_comp (fun j : t' => translatedHamiltonian R.n R.β R.coarse R.reference (freezeCoordinates t' b (Pi.single j (E A j)))-
    translatedHamiltonian R.n R.β R.coarse R.reference (freezeCoordinates t' b 0))).symm.trans (by simp only [hEval])

def colourLaw (c : Fin 4 × ZMod 2) (B : R.Field) (j : R.colourClass c) :
    Measure (Metric.closedBall (0 : Vector) R.r) :=
  WilsonPinnedIntegral.singleCoordinateLaw (closedBallProbability (E := Vector) R.r)
    R.weight (R.colourClass c) (compactZero R.radius_pos.le) B j
lemma colourLaw_probability (c : Fin 4 × ZMod 2) (B : R.Field) (j : R.colourClass c) :
    IsProbabilityMeasure (R.colourLaw c B j) := by
  exact R.kernel.colourLaw_probability c B j

lemma colourLaw_eq (c : Fin 4 × ZMod 2) (B : R.Field) (j : R.colourClass c) :
    R.colourLaw c B j=(closedBallProbability (E := Vector) R.r).tilted (fun v =>
      -(R.energy (freezeCoordinates (R.colourClass c) (closedBallPiInclusion R.r B) (Pi.single j v.val))-
        R.energy (freezeCoordinates (R.colourClass c) (closedBallPiInclusion R.r B) 0))) := by
  unfold colourLaw WilsonPinnedIntegral.singleCoordinateLaw
  simp only [weight,field,energy,ContinuousMap.coe_mk,Real.log_exp,closedBallPiInclusion_updateFinset,
    closedBallPiInclusion_compactZero,closedBallPiInclusion_update_compactZero]
  congr 1
  funext v
  ring
lemma project_eq_pi (c : Fin 4 × ZMod 2) (F : C(R.Field,ℝ)) (B : R.Field) :
    R.project c F B=∫A,F (Function.updateFinset B (R.colourClass c) A) ∂Measure.pi (R.colourLaw c B) := by
  have := closedBallProbability_probability (E := Vector) R.radius_pos
  apply WilsonPinnedIntegral.weightedProject_eq_pi_of_increment _ _ R.weight_pos
    (R.colourClass c) (compactZero R.radius_pos.le) F B
  intro A
  simp only [weight,field,ContinuousMap.coe_mk,Real.log_exp,closedBallPiInclusion_updateFinset,
    closedBallPiInclusion_compactZero,closedBallPiInclusion_update_compactZero]
  have h := R.colour_increment c (closedBallPiInclusion R.r B) (closedBallPiInclusion_norm_le R.radius_pos.le B)
    (closedBallPiInclusion R.r A) (closedBallPiInclusion_norm_le R.radius_pos.le A)
  have hs := congrArg Neg.neg h
  simp only [←Finset.sum_neg_distrib,neg_sub] at hs
  simpa only [neg_sub_neg,closedBallPiInclusion,energy] using hs

lemma frozen_singleton_nested (c : Fin 4 × ZMod 2) (B : R.links → Vector)
    (j : R.colourClass c) (v : Vector) :
    freezeCoordinates {j.val.val}
        (freezeCoordinates R.links R.exterior (freezeCoordinates (R.colourClass c) B 0)) (fun _ => v)=
      freezeCoordinates R.links R.exterior (freezeCoordinates (R.colourClass c) B (Pi.single j v)) := by
  funext k
  by_cases hk : k∈R.links
  · by_cases he : k=j.val.val
    · subst k
      simp [freezeCoordinates_apply,j.val.property,j.property]
    · have hne : (⟨k,hk⟩ : R.links)≠j.val := fun h => he (congrArg Subtype.val h)
      by_cases ht : (⟨k,hk⟩ : R.links)∈R.colourClass c
      · have hj : (⟨⟨k,hk⟩,ht⟩ : R.colourClass c)≠j := fun h => hne (congrArg Subtype.val h)
        simp [freezeCoordinates_apply,hk,he,ht,Pi.single_apply,hj]
      · simp [freezeCoordinates_apply,hk,he,ht]
  · have he : k≠j.val.val := fun h => hk (h ▸ j.val.property)
    simp [freezeCoordinates_apply,hk,he]

lemma frozen_singleton_nested_zero (c : Fin 4 × ZMod 2) (B : R.links → Vector)
    (j : R.colourClass c) :
    freezeCoordinates {j.val.val}
        (freezeCoordinates R.links R.exterior (freezeCoordinates (R.colourClass c) B 0)) 0=
      freezeCoordinates R.links R.exterior (freezeCoordinates (R.colourClass c) B 0) := by
  change freezeCoordinates {j.val.val}
    (freezeCoordinates R.links R.exterior (freezeCoordinates (R.colourClass c) B 0)) (fun _ => (0 : Vector))=_
  rw [R.frozen_singleton_nested c B j 0]
  simp only [Pi.single_zero]

lemma colourLaw_local (c : Fin 4 × ZMod 2) (B B' : R.Field) (j : R.colourClass c)
    (hnear : ∀k : R.links,dist j.val.val.val.val k.val.val.val≤1→B k=B' k) :
    R.colourLaw c B j=R.colourLaw c B' j := by
  rw [colourLaw_eq,colourLaw_eq]
  apply tilted_congr
  apply ae_of_all
  intro v
  let t := R.colourClass c
  let b := freezeCoordinates R.links R.exterior (freezeCoordinates t (closedBallPiInclusion R.r B) 0)
  let b' := freezeCoordinates R.links R.exterior (freezeCoordinates t (closedBallPiInclusion R.r B') 0)
  have hn (Y : R.Field) (l : CoTreeLink R.n) :
      ‖freezeCoordinates R.links R.exterior (freezeCoordinates t (closedBallPiInclusion R.r Y) 0) l‖<Real.pi := by
    have h := R.field_chart (Function.updateFinset Y t (fun _ => compactZero R.radius_pos.le)) l
    simpa only [field,closedBallPiInclusion_updateFinset,closedBallPiInclusion_compactZero] using h
  have he := frozenHamiltonian_increment_local_of_chart R.n R.β R.coarse R.reference {j.val.val} b b' R.radius_pos R.radius_pi
    (fun l _ => hn B l) (fun l _ => hn B' l)
    (by
      intro l hl k _ hdist
      have hl' : l=j.val.val := by simpa using hl
      subst l
      by_cases hk : k∈R.links
      · by_cases ht : (⟨k,hk⟩ : R.links)∈t
        · simp only [b,b',freezeCoordinates_apply,dite_eq_left hk,dite_eq_left ht,Pi.zero_apply]
        · simp only [b,b',freezeCoordinates_apply,dite_eq_left hk,dite_eq_right ht,closedBallPiInclusion]
          exact congrArg Subtype.val (hnear ⟨k,hk⟩ hdist)
      · simp only [b,b',freezeCoordinates_apply,dite_eq_right hk])
    (fun _ => v.val) (by simpa only [pi_norm_const] using
      (show ‖v.val‖≤R.r by simpa only [Metric.mem_closedBall,dist_zero_right] using v.property))
  dsimp only [b,b'] at he
  rw [R.frozen_singleton_nested c _ j v.val,R.frozen_singleton_nested_zero c _ j,
    R.frozen_singleton_nested c _ j v.val,R.frozen_singleton_nested_zero c _ j] at he
  exact congrArg Neg.neg he
/-- Exact locality is discharged from the actual Wilson action and Haar law. -/
lemma kernel_locality : R.kernel.Locality :=
  ⟨R.project_eq_pi,R.colourLaw_local⟩

/-- One update only adds neighbours of coordinates already used by its mark. -/
theorem project_dependsOn (c : Fin 4 × ZMod 2) (S T : Finset (R.links))
    (hST : ∀j∈S,∀k : R.links,dist j.val.val.val k.val.val.val≤1→k∈T)
    (F : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn S F) :
    WilsonLocalResponse.DependsOn T (project R c F) := by
  exact R.kernel.project_dependsOn R.kernel_locality c S T hST F hF

/-- The co-tree coordinates in an original fine-lattice metric ball. -/
def ball (radius : ℝ) (l : Link 4 (doubleIndex R.n)) : Finset (R.links) :=
  Finset.univ.filter (fun j => dist l j.val.val.val≤radius)

@[simp] lemma mem_ball (radius : ℝ) (l : Link 4 (doubleIndex R.n)) (j : R.links) :
    j∈ball R radius l ↔ dist l j.val.val.val≤radius := by simp [ball]

theorem project_ball (c : Fin 4 × ZMod 2) (radius : ℝ) (l : Link 4 (doubleIndex R.n))
    (F : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn (ball R radius l) F) :
    WilsonLocalResponse.DependsOn (ball R (radius+1) l) (project R c F) := by
  exact R.kernel.project_ball R.kernel_locality c radius l F hF

theorem heatBath_ball (radius : ℝ) (l : Link 4 (doubleIndex R.n))
    (F : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn (ball R radius l) F) :
    WilsonLocalResponse.DependsOn (ball R (radius+1) l) (heatBath R F) := by
  exact R.kernel.heatBath_ball R.kernel_locality radius l F hF

/-- Exact finite propagation under any number of updates. -/
theorem heatBath_iterate_ball (radius : ℝ) (l : Link 4 (doubleIndex R.n))
    (F : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn (ball R radius l) F) (k : ℕ) :
    WilsonLocalResponse.DependsOn (ball R (radius+k) l) ((heatBath R)^[k] F) := by
  exact R.kernel.heatBath_iterate_ball R.kernel_locality radius l F hF k

/-- On a colour update, marks with disjoint original supports factor exactly. -/
theorem project_mul_of_disjoint (c : Fin 4 × ZMod 2) (S T : Finset (R.links)) (hST : Disjoint S T)
    (F G : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn S F)
    (hG : WilsonLocalResponse.DependsOn T G) :
    project R c (F*G)=
      project R c F*project R c G := by
  exact R.kernel.project_mul_of_disjoint R.kernel_locality c S T hST F G hF hG

/-! ## Early covariance cancellation -/

/-- The exact covariance correction vanishes for marks with disjoint supports. -/
theorem covariance_project_of_disjoint (c : Fin 4 × ZMod 2) (S T : Finset (R.links)) (hST : Disjoint S T)
    (F G : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn S F)
    (hG : WilsonLocalResponse.DependsOn T G) :
    covariance F G (law R)=covariance (project R c F) G (law R) := by
  exact R.kernel.covariance_project_of_disjoint R.kernel_locality c S T hST F G hF hG

lemma covariance_heatBath_of_disjoint (S T : Finset (R.links)) (hST : Disjoint S T)
    (F G : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn S F)
    (hG : WilsonLocalResponse.DependsOn T G) :
    covariance F G (law R)=covariance (heatBath R F) G (law R) := by
  exact R.kernel.covariance_heatBath_of_disjoint R.kernel_locality S T hST F G hF hG

lemma ball_disjoint (radius S : ℝ) (l k : Link 4 (doubleIndex R.n))
    (h : radius+S<dist l k) : Disjoint (ball R radius l) (ball R S k) := by
  exact R.kernel.ball_disjoint radius S l k h

/-- Until the propagated support meets the other mark, all early covariance
corrections vanish under the actual conditional laws. -/
theorem covariance_iterate_early (radius S : ℝ) (l k : Link 4 (doubleIndex R.n))
    (F G : C(R.Field,ℝ)) (hF : WilsonLocalResponse.DependsOn (ball R radius l) F)
    (hG : WilsonLocalResponse.DependsOn (ball R S k) G) (j : ℕ)
    (hsep : ∀i : ℕ,i < j → radius+i+S<dist l k) :
    covariance F G (law R)=covariance ((heatBath R)^[j] F) G (law R) := by
  exact R.kernel.covariance_iterate_early R.kernel_locality radius S l k F G hF hG j hsep

/-- Keeping two variance budgets separately preserves thermal scaling in
boundary response: the interior variance is O(1/beta), the score variance O(beta). -/
theorem covariance_decay_two_budgets
    (l k : Link 4 (doubleIndex R.n)) (F G : C(R.Field,ℝ))
    (hF : WilsonLocalResponse.DependsOn (R.ball 1 l) F)
    (hG : WilsonLocalResponse.DependsOn (R.ball 1 k) G)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B) (hVF : variance F R.law≤A)
    (hVG : variance G R.law≤B) :
    |covariance F G R.law|≤
      (Real.sqrt (A*B)*Real.exp (heatBathRate/2))*Real.exp (-covarianceRate*dist l k) := by
  exact R.kernel.covariance_decay_two_budgets R.kernel_locality heatBathRate heatBathRate_pos
    R.variance_heatBath l k F G hF hG hA hB hVF hVG

/-- Spatial decay for the exact frozen-region Wilson law. -/
theorem covariance_decay
    (l k : Link 4 (doubleIndex R.n)) (F G : C(R.Field,ℝ))
    (hF : WilsonLocalResponse.DependsOn (R.ball 1 l) F)
    (hG : WilsonLocalResponse.DependsOn (R.ball 1 k) G)
    {C : ℝ} (hC : 0≤C) (hVF : variance F R.law≤C)
    (hVG : variance G R.law≤C) :
    |covariance F G R.law|≤
      (C*Real.exp (heatBathRate/2))*Real.exp (-covarianceRate*dist l k) := by
  exact R.kernel.covariance_decay R.kernel_locality heatBathRate heatBathRate_pos
    R.variance_heatBath l k F G hF hG hC hVF hVG

variable (R : FrozenChart)

/-- The actual beta-normalized Wilson plaquette, with the fixed exterior retained. -/
def plaquette (p : Plaquette 4 (doubleIndex R.n)) : C(R.Field,ℝ) :=
  ⟨fun A => R.β*plaquetteAction R.n R.coarse R.reference p (R.field A),
    ((contDiff_plaquetteAction R.n R.coarse R.reference p).continuous.comp R.continuous_field).const_mul R.β⟩
lemma plaquette_ball (p : Plaquette 4 (doubleIndex R.n)) :
    WilsonLocalResponse.DependsOn (R.ball 1 (linkAt p 0)) (R.plaquette p) := by
  intro A B hAB
  change R.β*RelativeBackground.plaquette (backgroundPlaquette R.n R.coarse R.reference p) (plaquetteField R.n p (R.field A))=
    R.β*RelativeBackground.plaquette (backgroundPlaquette R.n R.coarse R.reference p) (plaquetteField R.n p (R.field B))
  apply congrArg (fun X : PlaquetteVector => R.β*RelativeBackground.plaquette (backgroundPlaquette R.n R.coarse R.reference p) X)
  apply plaquetteField_congr
  intro j hj
  by_cases hs : j∈R.links
  · have hd : dist (linkAt p 0) j.val.val≤1 := by
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hj
      rw [←hi]
      exact WilsonMaxwellBlock.Spatial.dist_boundary_le p 0 i
    have he := hAB ⟨j,hs⟩ ((R.mem_ball 1 (linkAt p 0) ⟨j,hs⟩).mpr hd)
    simpa only [field,freezeCoordinates_apply,dite_eq_left hs,closedBallPiInclusion] using congrArg Subtype.val he
  · simp only [field,freezeCoordinates_apply,dite_eq_right hs]

/-- Shifted means remain in the observable budget; this is not a centred-law claim. -/
def plaquetteBudget (p : Plaquette 4 (doubleIndex R.n)) : ℝ :=
  frozenPlaquetteBudget R.n R.β R.r R.coarse R.reference R.links R.exterior p
lemma plaquette_variance_le (p : Plaquette 4 (doubleIndex R.n)) : variance (R.plaquette p) R.law≤R.plaquetteBudget p := by
  have h := R.measurePreserving_law.variance_fun_comp
    ((((contDiff_plaquetteAction R.n R.coarse R.reference p).continuous.comp
      (contDiff_freezeCoordinates R.links R.exterior (k := 2)).continuous).const_mul R.β).aemeasurable)
  rw [show variance (R.plaquette p) R.law=
    variance (fun A => R.β*plaquetteAction R.n R.coarse R.reference p (freezeCoordinates R.links R.exterior A))
      (frozenLaw R.n R.β R.r R.coarse R.reference R.links R.exterior) from h]
  exact frozenLaw_plaquette_variance_le R.n R.coupling R.radius_pos R.radius_le
    R.coarse R.reference R.links R.exterior R.exterior_le R.curvature p

lemma plaquetteBudget_nonneg (p : Plaquette 4 (doubleIndex R.n)) : 0≤R.plaquetteBudget p :=
  (variance_nonneg (R.plaquette p) R.law).trans (R.plaquette_variance_le p)

/-- Actual Wilson energy covariance at a retained background, including nearby
and coincident plaquettes. The physical background and mean costs remain explicit. -/
theorem plaquette_covariance_decay (p q : Plaquette 4 (doubleIndex R.n)) :
    |covariance (R.plaquette p) (R.plaquette q) R.law|≤
      (Real.sqrt (R.plaquetteBudget p*R.plaquetteBudget q)*Real.exp (heatBathRate/2))*
        Real.exp (-covarianceRate*WilsonMaxwellBlock.Spatial.separation p q) :=
  R.covariance_decay_two_budgets (linkAt p 0) (linkAt q 0) (R.plaquette p) (R.plaquette q)
    (R.plaquette_ball p) (R.plaquette_ball q) (R.plaquetteBudget_nonneg p) (R.plaquetteBudget_nonneg q)
    (R.plaquette_variance_le p) (R.plaquette_variance_le q)

lemma plaquette_freeze_eq_of_disjoint (p : Plaquette 4 (doubleIndex R.n))
    (hp : ¬∃l∈R.links,l.val.val∈support p) (b : LogField R.n) (A B : R.links → Vector) :
    plaquetteAction R.n R.coarse R.reference p (freezeCoordinates R.links b A)=
      plaquetteAction R.n R.coarse R.reference p (freezeCoordinates R.links b B) := by
  apply congrArg (RelativeBackground.plaquette (backgroundPlaquette R.n R.coarse R.reference p))
  apply plaquetteField_congr
  intro l hl
  have hls : l∉R.links := fun h => hp ⟨l,h,hl⟩
  simp only [freezeCoordinates_apply,dite_eq_right hls]

lemma plaquette_freeze_eq_collar (b : LogField R.n)
    (hcollar : collarExterior R.n R.links b=R.exterior)
    (p : Plaquette 4 (doubleIndex R.n)) (hp : ∃l∈R.links,l.val.val∈support p)
    (A : R.links → Vector) :
    R.β*plaquetteAction R.n R.coarse R.reference p (freezeCoordinates R.links b A)=
      R.β*plaquetteAction R.n R.coarse R.reference p (freezeCoordinates R.links R.exterior A) := by
  apply congrArg (fun X => R.β*RelativeBackground.plaquette (backgroundPlaquette R.n R.coarse R.reference p) X)
  apply plaquetteField_congr
  intro k hk
  by_cases hks : k∈R.links
  · simp only [freezeCoordinates_apply,dite_eq_left hks]
  · obtain ⟨l,hl,hlp⟩ := hp
    have hkc : k∈interactionCollar R.n R.links := (mem_interactionCollar R.n R.links k).mpr
      ⟨hks,l,hl,dist_coTree_le_of_common_plaquette R.n p l k hlp hk⟩
    simp only [freezeCoordinates_apply,dite_eq_right hks]
    rw [←hcollar]
    simp only [collarExterior,ite_eq_left hkc]

lemma plaquette_freeze_collar_shift (b : LogField R.n)
    (hcollar : collarExterior R.n R.links b=R.exterior) (p : Plaquette 4 (doubleIndex R.n)) :
    ∃a : ℝ,∀A : R.links → Vector,
      R.β*plaquetteAction R.n R.coarse R.reference p (freezeCoordinates R.links b A)=
        R.β*plaquetteAction R.n R.coarse R.reference p (freezeCoordinates R.links R.exterior A)+a := by
  by_cases hp : ∃l∈R.links,l.val.val∈support p
  · exact ⟨0,fun A => by simpa only [add_zero] using R.plaquette_freeze_eq_collar b hcollar p hp A⟩
  · refine ⟨R.β*plaquetteAction R.n R.coarse R.reference p (freezeCoordinates R.links b 0)-
      R.β*plaquetteAction R.n R.coarse R.reference p (freezeCoordinates R.links R.exterior 0),?_⟩
    intro A
    rw [R.plaquette_freeze_eq_of_disjoint p hp b A 0,R.plaquette_freeze_eq_of_disjoint p hp R.exterior A 0]
    ring

/-- Outside-only action terms contribute constants, which disappear from covariance. -/
theorem plaquette_covariance_eq_collar (b : LogField R.n)
    (hb : ∀l∉R.links,‖b l‖<Real.pi)
    (hcollar : collarExterior R.n R.links b=R.exterior) (p q : Plaquette 4 (doubleIndex R.n)) :
    covariance (fun A => R.β*plaquetteAction R.n R.coarse R.reference p (freezeCoordinates R.links b A))
      (fun A => R.β*plaquetteAction R.n R.coarse R.reference q (freezeCoordinates R.links b A))
      (frozenLaw R.n R.β R.r R.coarse R.reference R.links b)=
      covariance (R.plaquette p) (R.plaquette q) R.law := by
  rw [frozenLaw_eq_collar R.n R.β R.coarse R.reference R.links b R.radius_pos R.radius_pi hb,hcollar]
  have := R.probability
  rw [←covariance_comp_embedding R.measurePreserving_law (measurableEmbedding_closedBallPiInclusion R.r)]
  obtain ⟨a,ha⟩ := R.plaquette_freeze_collar_shift b hcollar p
  obtain ⟨d,hd⟩ := R.plaquette_freeze_collar_shift b hcollar q
  have hp : (fun A : R.Field => R.β*plaquetteAction R.n R.coarse R.reference p
      (freezeCoordinates R.links b (closedBallPiInclusion R.r A)))=fun A => R.plaquette p A+a :=
    funext (fun A => ha (closedBallPiInclusion R.r A))
  have hq : (fun A : R.Field => R.β*plaquetteAction R.n R.coarse R.reference q
      (freezeCoordinates R.links b (closedBallPiInclusion R.r A)))=fun A => R.plaquette q A+d :=
    funext (fun A => hd (closedBallPiInclusion R.r A))
  simp only [Function.comp_def,hp,hq]
  rw [covariance_add_const_left ((R.memLp (R.plaquette p) 1).integrable le_rfl),
    covariance_add_const_right ((R.memLp (R.plaquette q) 1).integrable le_rfl)]

/-- Spatial decay under the original local conditional law, allowing arbitrary
large distant coordinates inside the full logarithmic chart. -/
theorem abs_plaquette_covariance_le_of_collar (b : LogField R.n)
    (hb : ∀l∉R.links,‖b l‖<Real.pi)
    (hcollar : collarExterior R.n R.links b=R.exterior) (p q : Plaquette 4 (doubleIndex R.n)) :
    |covariance (fun A => R.β*plaquetteAction R.n R.coarse R.reference p (freezeCoordinates R.links b A))
      (fun A => R.β*plaquetteAction R.n R.coarse R.reference q (freezeCoordinates R.links b A))
      (frozenLaw R.n R.β R.r R.coarse R.reference R.links b)|≤
      (Real.sqrt (R.plaquetteBudget p*R.plaquetteBudget q)*Real.exp (heatBathRate/2))*
        Real.exp (-covarianceRate*WilsonMaxwellBlock.Spatial.separation p q) := by
  rw [R.plaquette_covariance_eq_collar b hb hcollar]
  exact R.plaquette_covariance_decay p q

end FrozenChart

namespace FrozenChart
variable (R : FrozenChart)

lemma plaquetteBudget_le_thermal {A : ℝ} (hA : R.β*R.r^2≤A)
    (p : Plaquette 4 (doubleIndex R.n))
    (hp : curvatureSize R.n R.coarse R.reference p≤R.r) :
    R.plaquetteBudget p≤thermalPlaquetteBudget A := by
  have hm := norm_frozenMeanField_le R.n R.β R.radius_pos R.radius_le R.coarse R.reference
    R.links R.exterior R.exterior_le
  have hn (i : Fin 4) : ‖plaquetteField R.n p
      (frozenMeanField R.n R.β R.r R.coarse R.reference R.links R.exterior) i‖≤2*R.r :=
    (norm_le_pi_norm _ i).trans ((norm_plaquetteField_apply_le R.n p _).trans hm)
  have hs : (∑i : Fin 4,‖plaquetteField R.n p
      (frozenMeanField R.n R.β R.r R.coarse R.reference R.links R.exterior) i‖^2)≤16*R.r^2 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      (sq_le_sq₀ (norm_nonneg _) (by linarith [R.radius_pos] : 0≤2*R.r)).mpr (hn i))
    norm_num only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    nlinarith
  have hc0 : 0≤curvatureSize R.n R.coarse R.reference p := norm_nonneg _
  have hc := (sq_le_sq₀ hc0 R.radius_pos.le).mpr hp
  rw [curvatureSize_sq] at hc
  have hβ0 : 0≤R.β := (couplingThreshold_pos.trans_le R.coupling).le
  have hsβ := mul_le_mul_of_nonneg_left hs hβ0
  have hcβ := mul_le_mul_of_nonneg_left hc hβ0
  have hA' := mul_le_mul_of_nonneg_left hA (show 0≤32+8192*Real.exp 8 by positivity)
  unfold plaquetteBudget frozenPlaquetteBudget thermalPlaquetteBudget plaquetteGradientMajorant
  nlinarith [mul_le_mul_of_nonneg_left hsβ (show 0≤512*Real.exp 8 by positivity)]

lemma plaquette_variance_le_thermal {A : ℝ} (hA0 : 0≤A) (hA : R.β*R.r^2≤A)
    (hcurv : ∀p : Plaquette 4 (doubleIndex R.n),
      (∃l∈R.links,l.val.val∈support p) → curvatureSize R.n R.coarse R.reference p≤R.r)
    (p : Plaquette 4 (doubleIndex R.n)) :
    variance (R.plaquette p) R.law≤thermalPlaquetteBudget A := by
  by_cases hp : ∃l∈R.links,l.val.val∈support p
  · exact (R.plaquette_variance_le p).trans (R.plaquetteBudget_le_thermal hA p (hcurv p hp))
  · have he : (R.plaquette p : R.Field → ℝ)=fun _ =>
        R.β*plaquetteAction R.n R.coarse R.reference p (freezeCoordinates R.links R.exterior 0) := by
      funext a
      exact congrArg (fun x : ℝ => R.β*x)
        (R.plaquette_freeze_eq_of_disjoint p hp R.exterior (closedBallPiInclusion R.r a) 0)
    have := R.probability
    rw [he,←covariance_self measurable_const.aemeasurable,covariance_const_left]
    exact thermalPlaquetteBudget_nonneg hA0

/-- Constants are fixed before the volume, retained links and good region.
Only the reference curvature touching the integrated region must be thermal. -/
theorem plaquette_covariance_thermal_le {A : ℝ} (hA0 : 0≤A) (hA : R.β*R.r^2≤A)
    (hcurv : ∀p : Plaquette 4 (doubleIndex R.n),
      (∃l∈R.links,l.val.val∈support p) → curvatureSize R.n R.coarse R.reference p≤R.r)
    (p q : Plaquette 4 (doubleIndex R.n)) :
    |covariance (R.plaquette p) (R.plaquette q) R.law|≤
      (thermalPlaquetteBudget A*Real.exp (heatBathRate/2))*
        Real.exp (-covarianceRate*WilsonMaxwellBlock.Spatial.separation p q) :=
  R.covariance_decay (linkAt p 0) (linkAt q 0) (R.plaquette p) (R.plaquette q)
    (R.plaquette_ball p) (R.plaquette_ball q) (thermalPlaquetteBudget_nonneg hA0)
    (R.plaquette_variance_le_thermal hA0 hA hcurv p) (R.plaquette_variance_le_thermal hA0 hA hcurv q)

end FrozenChart

/-- The spatial weight is fixed independently of the thermal amplitude and geometry. -/
def thermalSpatialRate : ℝ := covarianceRate/2
lemma thermalSpatialRate_pos : 0<thermalSpatialRate := div_pos covarianceRate_pos (by norm_num)
def thermalSpatialConstant (A : ℝ) : ℝ :=
  (thermalPlaquetteBudget A*Real.exp (heatBathRate/2))*
    (16*exponentialVolumeBound 4 thermalSpatialRate)

namespace FrozenChart
variable (R : FrozenChart)

/-- The complete local covariance row has a fixed thermal budget, including
all orientations and near/diagonal plaquettes. -/
theorem plaquette_covariance_thermal_weighted_sum {A : ℝ} (hA0 : 0≤A)
    (hA : R.β*R.r^2≤A)
    (hcurv : ∀p : Plaquette 4 (doubleIndex R.n),
      (∃l∈R.links,l.val.val∈support p) → curvatureSize R.n R.coarse R.reference p≤R.r)
    (p : Plaquette 4 (doubleIndex R.n)) :
    (∑q : Plaquette 4 (doubleIndex R.n),
      Real.exp (thermalSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)*
        |covariance (R.plaquette p) (R.plaquette q) R.law|)≤thermalSpatialConstant A := by
  have hb (q : Plaquette 4 (doubleIndex R.n)) :
      Real.exp (thermalSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)*
        |covariance (R.plaquette p) (R.plaquette q) R.law|≤
      (thermalPlaquetteBudget A*Real.exp (heatBathRate/2))*
        Real.exp (-thermalSpatialRate*WilsonMaxwellBlock.Spatial.separation p q) := by
    apply (mul_le_mul_of_nonneg_left
      (R.plaquette_covariance_thermal_le hA0 hA hcurv p q) (Real.exp_nonneg _)).trans_eq
    rw [mul_left_comm,←Real.exp_add]
    congr 2
    unfold thermalSpatialRate
    ring
  apply (Finset.sum_le_sum (fun q _ => hb q)).trans
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (WilsonMaxwellBlock.Spatial.sum_exp_separation_le thermalSpatialRate_pos p)
    (mul_nonneg (thermalPlaquetteBudget_nonneg hA0) (Real.exp_nonneg _))

/-- The same row bound holds for the original held exterior; only its protective
collar must agree with the small exterior used by the local certificate. -/
theorem plaquette_covariance_thermal_weighted_sum_of_collar {A : ℝ} (hA0 : 0≤A)
    (hA : R.β*R.r^2≤A)
    (hcurv : ∀p : Plaquette 4 (doubleIndex R.n),
      (∃l∈R.links,l.val.val∈support p) → curvatureSize R.n R.coarse R.reference p≤R.r)
    (b : LogField R.n) (hb : ∀l∉R.links,‖b l‖<Real.pi)
    (hcollar : collarExterior R.n R.links b=R.exterior)
    (p : Plaquette 4 (doubleIndex R.n)) :
    (∑q : Plaquette 4 (doubleIndex R.n),
      Real.exp (thermalSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)*
        |covariance
          (fun a => R.β*plaquetteAction R.n R.coarse R.reference p (freezeCoordinates R.links b a))
          (fun a => R.β*plaquetteAction R.n R.coarse R.reference q (freezeCoordinates R.links b a))
          (frozenLaw R.n R.β R.r R.coarse R.reference R.links b)|)≤thermalSpatialConstant A := by
  simp_rw [R.plaquette_covariance_eq_collar b hb hcollar]
  exact R.plaquette_covariance_thermal_weighted_sum hA0 hA hcurv p

end FrozenChart

open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge WilsonDyadicGeometry
open SU2WilsonSmallField SU2WilsonSmallField.RelativeBackground Spatial
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.ConditionalMoments
open _root_.ProbabilityTheory
namespace FrozenChart
variable (R : FrozenChart)

def score (j : CoTreeLink R.n) (v : Vector) : C(R.Field,ℝ) :=
  ⟨fun A => fderiv ℝ (translatedHamiltonian R.n R.β R.coarse R.reference) (R.field A) (Pi.single j v),by
    apply continuous_iff_continuousAt.mpr
    intro A
    have hc := (contDiffAt_translatedHamiltonian R.n R.β R.coarse R.reference
      (contDiff_translatedAction R.n R.coarse R.reference).contDiffAt (R.field_chart A)).continuousAt_fderiv (by simp)
    exact ((hc.comp R.continuous_field.continuousAt).clm_apply continuousAt_const)⟩

lemma score_ball (j : CoTreeLink R.n) (v : Vector) :
    WilsonLocalResponse.DependsOn (R.ball 1 j.val.val) (R.score j v) := by
  intro A B hAB
  apply translatedHamiltonian_score_local R.n R.β R.coarse R.reference (R.field A) (R.field B)
    (R.field_chart A) (R.field_chart B) j v
  intro k hk
  by_cases hs : k∈R.links
  · have he := hAB ⟨k,hs⟩ ((R.mem_ball 1 j.val.val ⟨k,hs⟩).mpr hk)
    simpa only [field,freezeCoordinates_apply,dite_eq_left hs,closedBallPiInclusion] using congrArg Subtype.val he
  · simp only [field,freezeCoordinates_apply,dite_eq_right hs]

lemma score_variance_le (j : CoTreeLink R.n) (v : Vector) :
    variance (R.score j v) R.law≤scoreVarianceCoefficient*R.β*‖v‖^2 := by
  have hscore : Measurable (fun A => fderiv ℝ (translatedHamiltonian R.n R.β R.coarse R.reference)
      (freezeCoordinates R.links R.exterior A) (Pi.single j v)) := by
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j v)).continuous.measurable.comp
      ((measurable_fderiv (𝕜:=ℝ) (f:=translatedHamiltonian R.n R.β R.coarse R.reference)).comp
        (contDiff_freezeCoordinates R.links R.exterior (k:=2)).continuous.measurable)
  have hm := R.measurePreserving_law.variance_fun_comp hscore.aemeasurable
  rw [show variance (R.score j v) R.law=
    variance (fun A => fderiv ℝ (translatedHamiltonian R.n R.β R.coarse R.reference)
      (freezeCoordinates R.links R.exterior A) (Pi.single j v))
      (frozenLaw R.n R.β R.r R.coarse R.reference R.links R.exterior) from hm]
  exact frozenLaw_score_variance_le R.n R.coupling R.radius_pos R.radius_le
    R.coarse R.reference R.links R.exterior R.exterior_le R.curvature j v

theorem score_covariance_decay (j k : CoTreeLink R.n) (v w : Vector) :
    |covariance (R.score j v) (R.score k w) R.law|≤
      ((scoreVarianceCoefficient*R.β*‖v‖*‖w‖)*Real.exp (heatBathRate/2))*
        Real.exp (-covarianceRate*dist j.val.val k.val.val) := by
  have hβ:=couplingThreshold_pos.trans_le R.coupling
  have hC:=scoreVarianceCoefficient_pos
  have h:=R.covariance_decay_two_budgets j.val.val k.val.val (R.score j v) (R.score k w)
    (R.score_ball j v) (R.score_ball k w) (by positivity) (by positivity)
    (R.score_variance_le j v) (R.score_variance_le k w)
  have he : (scoreVarianceCoefficient*R.β*‖v‖^2)*(scoreVarianceCoefficient*R.β*‖w‖^2)=
      (scoreVarianceCoefficient*R.β*‖v‖*‖w‖)^2 := by ring
  rw [he,Real.sqrt_sq (by positivity)] at h
  exact h

def hessianContact (j k : CoTreeLink R.n) (v w : Vector) : C(R.Field,ℝ) :=
  ⟨fun A => fderiv ℝ (fderiv ℝ (translatedHamiltonian R.n R.β R.coarse R.reference))
    (R.field A) (Pi.single j v) (Pi.single k w),by
    apply continuous_iff_continuousAt.mpr
    intro A
    have hc := ((contDiffAt_translatedHamiltonian R.n R.β R.coarse R.reference
      (contDiff_translatedAction R.n R.coarse R.reference).contDiffAt (R.field_chart A)).fderiv_right
      (by simp : (2:ℕ∞ω)+1≤ω)).continuousAt_fderiv (by norm_num)
    exact (((hc.comp R.continuous_field.continuousAt).clm_apply continuousAt_const).clm_apply continuousAt_const)⟩

theorem hessian_frozenLogPartition (j k : CoTreeLink R.n)
    (hj : j∉R.links) (hk : k∉R.links) (v w : Vector) :
    fderiv ℝ (fderiv ℝ (frozenLogPartition R.n R.β R.r R.coarse R.reference R.links)) R.exterior
      (Pi.single j v) (Pi.single k w)=
      (∫A,R.hessianContact j k v w A ∂R.law)-covariance (R.score j v) (R.score k w) R.law := by
  have hH : ∀A : LogField R.n,‖A‖<Real.pi→ContDiffAt ℝ 2 (translatedHamiltonian R.n R.β R.coarse R.reference) A := by
    intro A hA
    exact (contDiffAt_translatedHamiltonian R.n R.β R.coarse R.reference
      (contDiff_translatedAction R.n R.coarse R.reference).contDiffAt
      (fun l => (norm_le_pi_norm A l).trans_lt hA)).of_le (by simp)
  have hBR : max R.r (2*R.r)<Real.pi := by
    rw [max_eq_right (by linarith [R.radius_pos])]
    exact R.twice_radius_pi
  have h:=hessian_frozen_log_partition_of_local R.radius_pos hBR
    (translatedHamiltonian R.n R.β R.coarse R.reference) hH R.links R.exterior R.exterior_le
    (Pi.single j v) (Pi.single k w)
  have he (l : CoTreeLink R.n) (hl : l∉R.links) (z : Vector) :
      freezeCoordinates R.links (Pi.single l z : LogField R.n) 0=Pi.single l z := by
    funext i
    by_cases hi : i∈R.links
    · have hil : i≠l := by rintro rfl;exact hl hi
      simp [freezeCoordinates_apply,hi,Pi.single_eq_of_ne hil]
    · simp [freezeCoordinates_apply,hi]
  simp only [he j hj v,he k hk w] at h
  have hi:=R.measurePreserving_law.integral_comp (measurableEmbedding_closedBallPiInclusion R.r)
    (fun A => fderiv ℝ (fderiv ℝ (translatedHamiltonian R.n R.β R.coarse R.reference))
      (freezeCoordinates R.links R.exterior A) (Pi.single j v) (Pi.single k w))
  have hc:=covariance_comp_embedding R.measurePreserving_law (measurableEmbedding_closedBallPiInclusion R.r)
    (fun A => fderiv ℝ (translatedHamiltonian R.n R.β R.coarse R.reference)
      (freezeCoordinates R.links R.exterior A) (Pi.single j v))
    (fun A => fderiv ℝ (translatedHamiltonian R.n R.β R.coarse R.reference)
      (freezeCoordinates R.links R.exterior A) (Pi.single k w))
  change fderiv ℝ (fderiv ℝ (frozenLogPartition R.n R.β R.r R.coarse R.reference R.links)) R.exterior
    (Pi.single j v) (Pi.single k w)=_ at h
  simp only [frozenLaw] at hi hc
  rw [←hi,←hc] at h
  exact h

lemma abs_hessianContact_le (j k : CoTreeLink R.n) (v w : Vector) (A : R.Field) :
    |R.hessianContact j k v w A|≤hessianUpperCoefficient*R.β*‖v‖*‖w‖ := by
  simpa only [hessianContact,ContinuousMap.coe_mk,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Pi.norm_single] using
    translatedHamiltonian_hessian_single_bound R.n R.coupling R.coarse R.reference
      ((R.field_norm_le A).trans R.radius_le) (Pi.single j v) k w
lemma hessianContact_eq_zero (j k : CoTreeLink R.n) (v w : Vector) (A : R.Field)
    (hjk : 1<dist j.val.val k.val.val) : R.hessianContact j k v w A=0 := by
  simpa only [hessianContact,ContinuousMap.coe_mk,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one] using
    translatedHamiltonian_hessian_local R.n R.β R.coarse R.reference
      (R.field A) (R.field_chart A) j k v w hjk
lemma abs_hessianContact_decay (j k : CoTreeLink R.n) (v w : Vector) (A : R.Field) :
    |R.hessianContact j k v w A|≤
      (hessianUpperCoefficient*R.β*‖v‖*‖w‖*Real.exp covarianceRate)*
        Real.exp (-covarianceRate*dist j.val.val k.val.val) := by
  have hβ:=couplingThreshold_pos.trans_le R.coupling
  have hC:=hessianUpperCoefficient_pos
  by_cases hd : 1<dist j.val.val k.val.val
  · rw [R.hessianContact_eq_zero j k v w A hd,abs_zero]
    positivity
  · apply (R.abs_hessianContact_le j k v w A).trans
    rw [mul_assoc (hessianUpperCoefficient*R.β*‖v‖*‖w‖),←Real.exp_add]
    have he : 1≤Real.exp (covarianceRate+-covarianceRate*dist j.val.val k.val.val) :=
      Real.one_le_exp_iff.mpr (by have h:=covarianceRate_pos;push Not at hd;nlinarith)
    exact le_mul_of_one_le_right (by positivity) he

/-- Exact retained-background normalizer response, including near and diagonal
contacts. The constants precede volume, background and rotation frames. -/
theorem abs_hessian_frozenLogPartition_le (j k : CoTreeLink R.n)
    (hj : j∉R.links) (hk : k∉R.links) (v w : Vector) :
    |fderiv ℝ (fderiv ℝ (frozenLogPartition R.n R.β R.r R.coarse R.reference R.links)) R.exterior
      (Pi.single j v) (Pi.single k w)|≤
      ((hessianUpperCoefficient*Real.exp covarianceRate+scoreVarianceCoefficient*Real.exp (heatBathRate/2))*
        R.β*‖v‖*‖w‖)*Real.exp (-covarianceRate*dist j.val.val k.val.val) := by
  have := R.probability
  rw [R.hessian_frozenLogPartition j k hj hk v w]
  have hi : |∫A,R.hessianContact j k v w A ∂R.law|≤
      (hessianUpperCoefficient*R.β*‖v‖*‖w‖*Real.exp covarianceRate)*
        Real.exp (-covarianceRate*dist j.val.val k.val.val) := by
    apply abs_integral_le_integral_abs.trans
    apply (integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) (integrable_const _)
      (ae_of_all _ (R.abs_hessianContact_decay j k v w))).trans_eq
    simp
  exact (abs_sub _ _).trans ((add_le_add hi (R.score_covariance_decay j k v w)).trans_eq (by ring))

end FrozenChart

def boundaryPartitionCoefficient : ℝ :=
  hessianUpperCoefficient*Real.exp covarianceRate+scoreVarianceCoefficient*Real.exp (heatBathRate/2)
lemma boundaryPartitionCoefficient_pos : 0<boundaryPartitionCoefficient := by
  unfold boundaryPartitionCoefficient
  positivity [hessianUpperCoefficient_pos,scoreVarianceCoefficient_pos]
def boundaryRate : ℝ:=covarianceRate/2
lemma boundaryRate_pos : 0<boundaryRate := half_pos covarianceRate_pos

/-- Spatially summable boundary response under the exact retained-background law. -/
theorem FrozenChart.hessian_frozenLogPartition_weighted_sum (R : FrozenChart)
    (j : CoTreeLink R.n) (hj : j∉R.links) (v : Vector) (hv : ‖v‖≤1)
    (w : CoTreeLink R.n → Vector) (hw : ∀k,‖w k‖≤1) :
    (∑k∈R.linksᶜ,Real.exp (boundaryRate*dist j.val.val k.val.val)*
      |fderiv ℝ (fderiv ℝ (frozenLogPartition R.n R.β R.r R.coarse R.reference R.links)) R.exterior
        (Pi.single j v) (Pi.single k (w k))|)≤
      boundaryPartitionCoefficient*R.β*exponentialVolumeBound 4 boundaryRate := by
  have hβ:=couplingThreshold_pos.trans_le R.coupling
  have hC:=boundaryPartitionCoefficient_pos
  have hb (k : CoTreeLink R.n) (hk : k∈R.linksᶜ) :
      Real.exp (boundaryRate*dist j.val.val k.val.val)*
        |fderiv ℝ (fderiv ℝ (frozenLogPartition R.n R.β R.r R.coarse R.reference R.links)) R.exterior
          (Pi.single j v) (Pi.single k (w k))|≤
        (boundaryPartitionCoefficient*R.β)*Real.exp (-boundaryRate*dist j.val.val k.val.val) := by
    have hp:=R.abs_hessian_frozenLogPartition_le j k hj (Finset.mem_compl.mp hk) v (w k)
    change _≤(boundaryPartitionCoefficient*R.β*‖v‖*‖w k‖)*Real.exp (-covarianceRate*dist j.val.val k.val.val) at hp
    have hp' : |fderiv ℝ (fderiv ℝ (frozenLogPartition R.n R.β R.r R.coarse R.reference R.links)) R.exterior
        (Pi.single j v) (Pi.single k (w k))|≤
        (boundaryPartitionCoefficient*R.β)*Real.exp (-covarianceRate*dist j.val.val k.val.val) := by
      apply hp.trans
      calc
        _ ≤ (boundaryPartitionCoefficient*R.β*1*1)*Real.exp (-covarianceRate*dist j.val.val k.val.val) := by
          gcongr;exact hw k
        _ = _ := by ring
    apply (mul_le_mul_of_nonneg_left hp' (Real.exp_nonneg _)).trans_eq
    rw [mul_left_comm,←Real.exp_add]
    congr 2
    unfold boundaryRate
    ring
  apply (Finset.sum_le_sum (fun k hk => hb k hk)).trans
  rw [←Finset.mul_sum]
  have hs : (∑k∈R.linksᶜ,Real.exp (-boundaryRate*dist j.val.val k.val.val))≤exponentialVolumeBound 4 boundaryRate := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Real.exp_nonneg _)).trans
    exact sum_exp_coTree_dist_le R.n boundaryRate_pos j
  exact mul_le_mul_of_nonneg_left hs (mul_nonneg hC.le hβ.le)

/-- The rectangular increment of the exact retained-background negative log normalizer. -/
def frozenBoundaryIncrement (n : ℕ) (β r : ℝ) (c : CoarseConfig n) (u : Field n)
    (s : Finset (CoTreeLink n)) (b : LogField n) (j k : CoTreeLink n) (v w : Vector) : ℝ :=
  frozenLogPartition n β r c u s (b+Pi.single j v+Pi.single k w)-
    frozenLogPartition n β r c u s (b+Pi.single j v)-
    frozenLogPartition n β r c u s (b+Pi.single k w)+frozenLogPartition n β r c u s b

theorem abs_frozenBoundaryIncrement_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (c : CoarseConfig n) (u : Field n)
    (s : Finset (CoTreeLink n)) (hc : CurvatureAdmissible n c u s)
    (b : LogField n) (j k : CoTreeLink n) (hj : j∉s) (hk : k∉s) (v w : Vector)
    (hb : ∀a∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,∀l∉s,
      ‖(b+a•(Pi.single j v : LogField n)+t•(Pi.single k w : LogField n)) l‖≤2*r) :
    |frozenBoundaryIncrement n β r c u s b j k v w|≤
      (boundaryPartitionCoefficient*β*‖v‖*‖w‖)*Real.exp (-covarianceRate*dist j.val.val k.val.val) := by
  apply abs_four_point_increment_le (frozenLogPartition n β r c u s) b (Pi.single j v) (Pi.single k w)
  · intro a ha t ht
    exact contDiffAt_frozenLogPartition n β hr hrr c u s _ (hb a ha t ht)
  · intro a ha t ht
    let R : FrozenChart := ⟨n,β,r,s,b+a•(Pi.single j v : LogField n)+t•(Pi.single k w : LogField n),
      c,u,hc,hβ,hr,hrr,hb a ha t ht⟩
    exact R.abs_hessian_frozenLogPartition_le j k hj hk v w

/-- Fixed thermal amplitude pays finite boundary changes uniformly in coupling
and volume, with the actual retained background unchanged along the rectangle. -/
theorem abs_frozenBoundaryIncrement_thermal_le (n : ℕ) {β r A : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (hA : β*r^2≤A) (c : CoarseConfig n) (u : Field n)
    (s : Finset (CoTreeLink n)) (hc : CurvatureAdmissible n c u s)
    (b : LogField n) (j k : CoTreeLink n) (hj : j∉s) (hk : k∉s) (v w : Vector)
    (hv : ‖v‖≤r) (hw : ‖w‖≤r)
    (hb : ∀a∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,∀l∉s,
      ‖(b+a•(Pi.single j v : LogField n)+t•(Pi.single k w : LogField n)) l‖≤2*r) :
    |frozenBoundaryIncrement n β r c u s b j k v w|≤
      (boundaryPartitionCoefficient*A)*Real.exp (-covarianceRate*dist j.val.val k.val.val) := by
  have hβ0:=couplingThreshold_pos.trans_le hβ
  have hC:=boundaryPartitionCoefficient_pos
  apply (abs_frozenBoundaryIncrement_le n hβ hr hrr c u s hc b j k hj hk v w hb).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  calc
    _ ≤ boundaryPartitionCoefficient*β*r*r := by gcongr
    _ = boundaryPartitionCoefficient*(β*r^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hA hC.le


/-! ## Exact changing-region response at retained backgrounds

The actual compact Wilson-Haar normalizers have an additive spatial bound
through every curvature-admissible intermediate domain. A fixed held core
is set to zero before localizing anchors, so it contributes no hidden
relative-field dependence outside their declared supports.
-/
open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.ConditionalMoments
open Mettapedia.ProbabilityTheory.FiniteWitnesses
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap
open Spatial


def compactWeight (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) : C(CompactField n r,ℝ) :=
  ⟨fun A => Real.exp (-translatedHamiltonian n β c u (closedBallPiInclusion r A)),by
    apply Real.continuous_exp.comp
    apply Continuous.neg
    apply continuous_iff_continuousAt.mpr
    intro A
    apply (contDiffAt_translatedHamiltonian n β c u (contDiff_translatedAction n c u).contDiffAt
      (fun l => ((norm_le_pi_norm _ l).trans (closedBallPiInclusion_norm_le hr.le A)).trans_lt hrπ)).continuousAt.comp
    exact (continuous_closedBallPiInclusion r).continuousAt⟩

lemma compactWeight_pos (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (A : CompactField n r) :
    0<compactWeight n β c u hr hrπ A := Real.exp_pos _

lemma average_compact_eq_frozenPartition (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (CoTreeLink n)) (b : CompactField n r) :
    let _ := closedBallProbability_probability (E := Vector) hr
    average (closedBallProbability (E := Vector) r) sᶜ (compactWeight n β c u hr hrπ) b=
      (∫A in Metric.ball (0 : s → Vector) r,
        Real.exp (-translatedHamiltonian n β c u (freezeCoordinates s (closedBallPiInclusion r b) A)))/
          volume.real (Metric.ball (0 : s → Vector) r) := by
  have := closedBallProbability_probability (E := Vector) hr
  dsimp only
  rw [average_apply,integral_pin_compl]
  simp only [compactWeight,ContinuousMap.coe_mk,closedBallPiInclusion_updateFinset]
  have hmp := measurePreserving_closedBallPiInclusion (ι := s) (V := Vector) hr
  have hi := hmp.integral_comp (measurableEmbedding_closedBallPiInclusion r)
    (fun A => Real.exp (-translatedHamiltonian n β c u (freezeCoordinates s (closedBallPiInclusion r b) A)))
  rw [hi,tilted_const',integral_smul_measure]
  simp only [ENNReal.toReal_inv,smul_eq_mul,Measure.restrict_apply_univ,measureReal_def,div_eq_mul_inv]
  exact mul_comm _ _

lemma neg_log_average_compact (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (CoTreeLink n)) (b : CompactField n r) :
    let _ := closedBallProbability_probability (E := Vector) hr
    (-Real.log (average (closedBallProbability (E := Vector) r) sᶜ (compactWeight n β c u hr hrπ) b))=
      frozenLogPartition n β r c u s (closedBallPiInclusion r b)+
        Real.log (volume.real (Metric.ball (0 : s → Vector) r)) := by
  have := closedBallProbability_probability (E := Vector) hr
  dsimp only
  have hvtop : volume (Metric.ball (0 : s → Vector) r)<⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall (0 : s → Vector) r).measure_lt_top
  have hV : 0<volume.real (Metric.ball (0 : s → Vector) r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr).ne' hvtop.ne
  have hZ := average_pos (closedBallProbability (E := Vector) r) sᶜ (compactWeight n β c u hr hrπ)
    (compactWeight_pos n β c u hr hrπ) b
  rw [average_compact_eq_frozenPartition] at hZ ⊢
  have hZ' := mul_pos hZ hV
  rw [div_mul_cancel₀ _ hV.ne'] at hZ'
  rw [Real.log_div hZ'.ne' hV.ne']
  unfold frozenLogPartition
  ring

def compactLogNormalizer (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (H : Finset (CoTreeLink n)) (b : CompactField n r) : ℝ :=
  let _ := closedBallProbability_probability (E := Vector) hr
  Real.log (average (closedBallProbability (E := Vector) r) Hᶜ (compactWeight n β c u hr hrπ) b)

theorem compact_singleton_log_crossRatio_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (hrπ : r<Real.pi) (c : CoarseConfig n) (v₀ : Field n)
    (H : Finset (CoTreeLink n)) (hc : CurvatureAdmissible n c v₀ H) (j k : CoTreeLink n) (hj : j∉H) (hk : k∉H) (hjk : j≠k)
    (b x y : CompactField n r) :
    let _ := closedBallProbability_probability (E := Vector) hr
    let ν := closedBallProbability (E := Vector) r
    let W := compactWeight n β c v₀ hr hrπ
    let Q := patchPairWeight ν W H {j} {k} b
    |Real.log (Q (x,y)*Q (b,b)/(Q (x,b)*Q (b,y)))|≤
      4*β*r^2*boundaryPartitionCoefficient*
        Real.exp (-covarianceRate*dist j.val.val k.val.val) := by
  have := closedBallProbability_probability (E := Vector) hr
  let ν := closedBallProbability (E := Vector) r
  let W := compactWeight n β c v₀ hr hrπ
  let Q := patchPairWeight ν W H {j} {k} b
  let u := closedBallPiInclusion r b
  let v := closedBallPiInclusion r x j-u j
  let w := closedBallPiInclusion r y k-u k
  let F := frozenLogPartition n β r c v₀ H
  let C := Real.log (volume.real (Metric.ball (0 : H → Vector) r))
  have hW : ∀z,0<W z := compactWeight_pos n β c v₀ hr hrπ
  have hQ : ∀p,0<Q p := patchPairWeight_pos ν W hW H {j} {k} b
  have hAB : Disjoint ({j}:Finset (CoTreeLink n)) {k} := by simpa using hjk
  have hu (l : CoTreeLink n) : ‖u l‖≤r :=
    (norm_le_pi_norm _ l).trans (closedBallPiInclusion_norm_le hr.le b)
  have hx : ‖closedBallPiInclusion r x j‖≤r :=
    (norm_le_pi_norm _ j).trans (closedBallPiInclusion_norm_le hr.le x)
  have hy : ‖closedBallPiInclusion r y k‖≤r :=
    (norm_le_pi_norm _ k).trans (closedBallPiInclusion_norm_le hr.le y)
  have hrect : ∀a∈Set.Icc (0:ℝ) 1,∀c∈Set.Icc (0:ℝ) 1,∀l∉H,
      ‖(u+a•(Pi.single j v : LogField n)+c•(Pi.single k w : LogField n)) l‖≤2*r := by
    intro a ha c hc l hl
    exact (norm_replacement_rectangle_le u hu j k hjk _ _ hx hy ha hc l).trans (by linarith)
  have hinc := abs_frozenBoundaryIncrement_le n hβ hr hrr c v₀ H hc u j k hj hk v w hrect
  have hv : ‖v‖≤2*r := (norm_sub_le _ _).trans (by linarith [hu j])
  have hw : ‖w‖≤2*r := (norm_sub_le _ _).trans (by linarith [hu k])
  have hpinx : closedBallPiInclusion r (pin ({j}:Finset (CoTreeLink n))ᶜ b x)=u+Pi.single j v := by
    funext l
    by_cases hl : l=j
    · subst l;simp [pin,closedBallPiInclusion,u,v]
    · simp [pin,closedBallPiInclusion,u,hl]
  have hpiny : closedBallPiInclusion r (pin ({k}:Finset (CoTreeLink n))ᶜ b y)=u+Pi.single k w := by
    funext l
    by_cases hl : l=k
    · subst l;simp [pin,closedBallPiInclusion,u,w]
    · simp [pin,closedBallPiInclusion,u,hl]
  have hpinxy : closedBallPiInclusion r (pin ({k}:Finset (CoTreeLink n))ᶜ
      (pin ({j}:Finset (CoTreeLink n))ᶜ b x) y)=u+Pi.single j v+Pi.single k w := by
    funext l
    by_cases hlj : l=j
    · subst l;simp [pin,closedBallPiInclusion,u,v,hjk]
    · by_cases hlk : l=k
      · subst l;simp [pin,closedBallPiInclusion,u,w,hjk.symm]
      · simp [pin,closedBallPiInclusion,u,hlj,hlk]
  have hqlog : -Real.log (Q (x,y))=F (u+Pi.single j v+Pi.single k w)+C := by
    have h := neg_log_average_compact n β c v₀ hr hrπ H (pin ({k}:Finset (CoTreeLink n))ᶜ
      (pin ({j}:Finset (CoTreeLink n))ᶜ b x) y)
    simpa only [Q,patchPairWeight,ContinuousMap.coe_mk,ν,W,F,C,hpinxy] using h
  have h0log : -Real.log (Q (b,b))=F u+C := by
    change -Real.log (patchPairWeight ν W H {j} {k} b (b,b))=_
    rw [patchPairWeight_base]
    exact neg_log_average_compact n β c v₀ hr hrπ H b
  have hxlog : -Real.log (Q (x,b))=F (u+Pi.single j v)+C := by
    change -Real.log (patchPairWeight ν W H {j} {k} b (x,b))=_
    rw [patchPairWeight_left ν W H {j} {k} hAB b x]
    have h := neg_log_average_compact n β c v₀ hr hrπ H (pin ({j}:Finset (CoTreeLink n))ᶜ b x)
    simpa only [patchSideWeight,ContinuousMap.coe_mk,ν,W,F,C,hpinx] using h
  have hylog : -Real.log (Q (b,y))=F (u+Pi.single k w)+C := by
    change -Real.log (patchPairWeight ν W H {j} {k} b (b,y))=_
    rw [patchPairWeight_right ν W H {j} {k} b y]
    have h := neg_log_average_compact n β c v₀ hr hrπ H (pin ({k}:Finset (CoTreeLink n))ᶜ b y)
    simpa only [patchSideWeight,ContinuousMap.coe_mk,ν,W,F,C,hpiny] using h
  have hlog : Real.log (Q (x,y)*Q (b,b)/(Q (x,b)*Q (b,y)))=-frozenBoundaryIncrement n β r c v₀ H u j k v w := by
    rw [Real.log_div (mul_pos (hQ _) (hQ _)).ne' (mul_pos (hQ _) (hQ _)).ne',
      Real.log_mul (hQ _).ne' (hQ _).ne',Real.log_mul (hQ _).ne' (hQ _).ne']
    unfold frozenBoundaryIncrement
    dsimp only [F] at hqlog h0log hxlog hylog
    linarith
  change |Real.log (Q (x,y)*Q (b,b)/(Q (x,b)*Q (b,y)))|≤_
  rw [hlog,abs_neg]
  apply hinc.trans
  have hm := mul_le_mul hv hw (norm_nonneg _) (by linarith : 0≤2*r)
  have hβ0 := (couplingThreshold_pos.trans_le hβ).le
  have hcoef : 0≤boundaryPartitionCoefficient*β*
      Real.exp (-covarianceRate*dist j.val.val k.val.val) := by positivity [boundaryPartitionCoefficient_pos]
  have h := mul_le_mul_of_nonneg_left hm hcoef
  convert h using 1 <;> ring

/-- Changing two integrated coordinates has the same deterministic spatial
bound at every admissible exterior, uniformly in the intermediate region. -/
theorem compact_singleton_logNormalizer_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (hrπ : r<Real.pi) (c : CoarseConfig n) (v₀ : Field n)
    (H : Finset (CoTreeLink n)) (hc : CurvatureAdmissible n c v₀ H) (j k : CoTreeLink n) (hj : j∉H) (hk : k∉H) (hjk : j≠k)
    (b : CompactField n r) :
    |compactLogNormalizer n β c v₀ hr hrπ (insert k (insert j H)) b-
      compactLogNormalizer n β c v₀ hr hrπ (insert j H) b-
      compactLogNormalizer n β c v₀ hr hrπ (insert k H) b+compactLogNormalizer n β c v₀ hr hrπ H b|≤
      4*β*r^2*boundaryPartitionCoefficient*
        Real.exp (-covarianceRate*dist j.val.val k.val.val) := by
  have := closedBallProbability_probability (E := Vector) hr
  let ν := closedBallProbability (E := Vector) r
  let μ := Measure.pi (fun _ : CoTreeLink n => ν)
  let W := compactWeight n β c v₀ hr hrπ
  let Q := patchPairWeight ν W H {j} {k} b
  have hW : ∀z,0<W z := compactWeight_pos n β c v₀ hr hrπ
  have hQ : ∀p,0<Q p := patchPairWeight_pos ν W hW H {j} {k} b
  have hAB : Disjoint ({j}:Finset (CoTreeLink n)) {k} := by simpa using hjk
  have h := abs_log_normalizer_crossRatio_le μ μ Q hQ b b
    (fun p => compact_singleton_log_crossRatio_le n hβ hr hrr hrπ c v₀ H hc j k hj hk hjk b p.1 p.2)
  have hL : (∫x,Q (x,b) ∂μ)=average ν (insert j H)ᶜ W b := by
    have he (x : CompactField n r) : Q (x,b)=patchSideWeight ν W H {j} b x :=
      patchPairWeight_left ν W H {j} {k} hAB b x
    simp_rw [he]
    simpa only [Finset.union_singleton] using integral_patchSideWeight ν W H {j} b
  have hR : (∫y,Q (b,y) ∂μ)=average ν (insert k H)ᶜ W b := by
    have he (y : CompactField n r) : Q (b,y)=patchSideWeight ν W H {k} b y :=
      patchPairWeight_right ν W H {j} {k} b y
    simp_rw [he]
    simpa only [Finset.union_singleton] using integral_patchSideWeight ν W H {k} b
  have htot : (∫p,Q p ∂μ.prod μ)=average ν (insert k (insert j H))ᶜ W b := by
    simpa only [Finset.union_singleton] using integral_patchPairWeight ν W H {j} {k} b
  have hbase : Q (b,b)=average ν Hᶜ W b := patchPairWeight_base ν W H {j} {k} b
  rw [htot,hbase,hL,hR] at h
  have hZ (S : Finset (CoTreeLink n)) : 0<average ν Sᶜ W b := average_pos ν Sᶜ W hW b
  rw [Real.log_div (mul_pos (hZ _) (hZ _)).ne' (mul_pos (hZ _) (hZ _)).ne',
    Real.log_mul (hZ _).ne' (hZ _).ne',Real.log_mul (hZ _).ne' (hZ _).ne'] at h
  unfold compactLogNormalizer
  dsimp only [ν,W] at h
  convert h using 1
  congr 1
  ring


open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.ConditionalMoments
open Mettapedia.ProbabilityTheory.FiniteWitnesses
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap
open Spatial

theorem compact_patch_logNormalizer_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (hrπ : r<Real.pi) (c : CoarseConfig n) (u : Field n)
    (H A B : Finset (CoTreeLink n)) (hc : CurvatureAdmissible n c u (H∪A∪B))
    (hHA : Disjoint H A) (hHB : Disjoint H B) (hAB : Disjoint A B)
    (b : CompactField n r) :
    |compactLogNormalizer n β c u hr hrπ (H∪A∪B) b-compactLogNormalizer n β c u hr hrπ (H∪A) b-
      compactLogNormalizer n β c u hr hrπ (H∪B) b+compactLogNormalizer n β c u hr hrπ H b|≤
      ∑j∈A,∑k∈B,4*β*r^2*boundaryPartitionCoefficient*
        Real.exp (-covarianceRate*dist j.val.val k.val.val) := by
  apply abs_set_mixed_difference_le_sum_on
    (fun K => compactLogNormalizer n β c u hr hrπ K b)
    (fun j k => 4*β*r^2*boundaryPartitionCoefficient*Real.exp (-covarianceRate*dist j.val.val k.val.val))
    (H∪A∪B) H A B
    (fun _ hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    (fun _ hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    Finset.subset_union_right hHA hHB hAB
  intro K hK j hj k hk hjK hkK
  have hne : j≠k := by intro he;subst k;exact Finset.disjoint_left.mp hAB hj hk
  exact compact_singleton_logNormalizer_le n hβ hr hrr hrπ c u K (hc.mono hK) j k hjK hkK hne b

theorem compact_held_patch_logNormalizer_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (hrπ : r<Real.pi) (c : CoarseConfig n) (u : Field n)
    (H A B : Finset (CoTreeLink n)) (hc : CurvatureAdmissible n c u Hᶜ)
    (hHA : Disjoint H A) (hHB : Disjoint H B) (hAB : Disjoint A B)
    (b : CompactField n r) :
    |compactLogNormalizer n β c u hr hrπ (H∪A∪B)ᶜ b-compactLogNormalizer n β c u hr hrπ (H∪A)ᶜ b-
      compactLogNormalizer n β c u hr hrπ (H∪B)ᶜ b+compactLogNormalizer n β c u hr hrπ Hᶜ b|≤
      ∑j∈A,∑k∈B,4*β*r^2*boundaryPartitionCoefficient*
        Real.exp (-covarianceRate*dist j.val.val k.val.val) := by
  apply abs_compl_set_mixed_difference_le_on
    (fun K => compactLogNormalizer n β c u hr hrπ K b) H A B hHA hHB hAB
  intro K hKH hKA hKB
  apply compact_patch_logNormalizer_le n hβ hr hrr hrπ c u K A B _ hKA hKB hAB b
  apply hc.mono
  apply Finset.union_subset
  · apply Finset.union_subset hKH
    intro j hj
    exact Finset.mem_compl.mpr (fun hjH => Finset.disjoint_left.mp hHA hjH hj)
  · intro j hj
    exact Finset.mem_compl.mpr (fun hjH => Finset.disjoint_left.mp hHB hjH hj)

lemma compactLogNormalizer_local (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (H : Finset (CoTreeLink n)) :
    WilsonLocalResponse.DependsOn Hᶜ (compactLogNormalizer n β c u hr hrπ H) := by
  have := closedBallProbability_probability (E := Vector) hr
  intro b b' hb
  exact congrArg Real.log (average_local (closedBallProbability (E := Vector) r) Hᶜ
    (compactWeight n β c u hr hrπ) b b' hb)

lemma continuous_compactLogNormalizer (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (H : Finset (CoTreeLink n)) :
    Continuous (compactLogNormalizer n β c u hr hrπ H) := by
  have := closedBallProbability_probability (E := Vector) hr
  exact (average (closedBallProbability (E := Vector) r) Hᶜ (compactWeight n β c u hr hrπ)).continuous.log
    (fun b => (average_pos _ _ _ (compactWeight_pos n β c u hr hrπ) b).ne')

def heldNormalizerAnchor (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (T : Finset (CoTreeLink n)) (j : CoTreeLink n)
    (b : CompactField n r) : ℝ :=
  compactLogNormalizer n β c u hr hrπ (insert j T)ᶜ b-compactLogNormalizer n β c u hr hrπ Tᶜ b

lemma heldNormalizerAnchor_local (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (T : Finset (CoTreeLink n)) (j : CoTreeLink n) :
    WilsonLocalResponse.DependsOn (insert j T) (heldNormalizerAnchor n β c u hr hrπ T j) := by
  intro b b' hb
  have h1 := compactLogNormalizer_local n β c u hr hrπ (insert j T)ᶜ b b'
  have h2 := compactLogNormalizer_local n β c u hr hrπ Tᶜ b b'
  simp only [compl_compl] at h1 h2
  unfold heldNormalizerAnchor
  rw [h1 hb,h2 (fun l hl => hb l (Finset.mem_insert_of_mem hl))]

/-- Core coordinates are fixed to zero before the normalizer is formed. -/
def maskedNormalizerAnchor (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C T : Finset (CoTreeLink n)) (j : CoTreeLink n)
    (b : CompactField n r) : ℝ :=
  heldNormalizerAnchor n β c u hr hrπ (C∪T) j (pin C (fun _ => compactZero hr.le) b)

/-- The held-core baseline is independent of all relative fields after forced
clipping. Its dependence on the retained background is preserved. -/
theorem compactLogNormalizer_forcedCore_baseline (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C : Finset (CoTreeLink n)) (b : CompactField n r) :
    compactLogNormalizer n β c u hr hrπ Cᶜ (pin C (fun _ => compactZero hr.le) b)=
      compactLogNormalizer n β c u hr hrπ Cᶜ (fun _ => compactZero hr.le) := by
  apply compactLogNormalizer_local
  intro l hl
  simp only [compl_compl] at hl
  simp [pin,hl]

/-- A fixed clipped core creates no hidden dependence on distant relative
fields: only the varying held coordinates and the anchor remain. -/
lemma maskedNormalizerAnchor_local (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C T : Finset (CoTreeLink n)) (j : CoTreeLink n) :
    WilsonLocalResponse.DependsOn (insert j T) (maskedNormalizerAnchor n β c u hr hrπ C T j) := by
  intro b b' hb
  apply heldNormalizerAnchor_local
  intro l hl
  by_cases hC : l∈C
  · simp [pin,hC]
  · have hT : l∈insert j T := by
      rcases Finset.mem_insert.mp hl with he|he
      · exact Finset.mem_insert.mpr (Or.inl he)
      · exact Finset.mem_insert_of_mem ((Finset.mem_union.mp he).resolve_left hC)
    simpa only [pin,hC,↓reduceIte] using hb l hT

open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.ConditionalMoments
open Mettapedia.ProbabilityTheory.FiniteWitnesses
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap
open Spatial

def boundaryPatchCoefficient : ℝ := boundaryPartitionCoefficient*exponentialVolumeBound 4 boundaryRate
lemma boundaryPatchCoefficient_pos : 0<boundaryPatchCoefficient := by
  have h : 0<1-Real.exp (-(boundaryRate/4)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [boundaryRate_pos]))
  unfold boundaryPatchCoefficient exponentialVolumeBound
  norm_num only [Nat.cast_ofNat]
  positivity [boundaryPartitionCoefficient_pos]
def boundaryPatchDecay (R : ℝ) : ℝ := boundaryPatchCoefficient*Real.exp (-boundaryRate*R)
lemma boundaryPatchDecay_pos (R : ℝ) : 0<boundaryPatchDecay R := mul_pos boundaryPatchCoefficient_pos (Real.exp_pos _)

lemma sum_boundary_coefficient_le (n : ℕ) (j : CoTreeLink n)
    (B : Finset (CoTreeLink n)) (R : ℝ) (hR : ∀k∈B,R≤dist j.val.val k.val.val) :
    (∑k∈B,boundaryPartitionCoefficient*
      Real.exp (-covarianceRate*dist j.val.val k.val.val))≤boundaryPatchDecay R := by
  let C := boundaryPartitionCoefficient
  have hC : 0≤C := boundaryPartitionCoefficient_pos.le
  have he (k : CoTreeLink n) (hk : k∈B) :
      Real.exp (-covarianceRate*dist j.val.val k.val.val)≤
        Real.exp (-boundaryRate*R)*Real.exp (-boundaryRate*dist j.val.val k.val.val) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (hR k hk) boundaryRate_pos.le
    dsimp only [boundaryRate] at h ⊢
    linarith
  calc
    _ ≤∑k∈B,C*(Real.exp (-boundaryRate*R)*Real.exp (-boundaryRate*dist j.val.val k.val.val)) :=
      Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (he k hk) hC)
    _ = (C*Real.exp (-boundaryRate*R))*(∑k∈B,Real.exp (-boundaryRate*dist j.val.val k.val.val)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ ≤ (C*Real.exp (-boundaryRate*R))*exponentialVolumeBound 4 boundaryRate := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => (Real.exp_pos _).le)).trans
        (sum_exp_coTree_dist_le n boundaryRate_pos j)
    _ =_ := by unfold boundaryPatchDecay boundaryPatchCoefficient;dsimp only [C];ring



end RelativeBackground

end Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField


noncomputable section
open scoped BigOperators Classical ENNReal
open MeasureTheory Set

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField.TwoScale
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAssembly.ScaleTwo
open SU2WilsonAssembly.ScaleTwo.TreeGauge WilsonDyadicGeometry StrongCouplingCrossing WilsonBlockGauge
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.ConditionalMoments
open _root_.ProbabilityTheory
open SU2WilsonSmallField.Spatial
local instance (n : ℕ) : Fintype (Coordinate n) :=
  ⟨Finset.univ.disjSum Finset.univ,by rintro (i|i) <;> simp⟩

/-- An actual joint two-scale chart with a fixed exterior and local reference curvature. -/
structure FrozenChart where
  n : ℕ
  β : ℝ
  r : ℝ
  links : Finset (Coordinate n)
  exterior : Coordinate n → Vector
  coarse : CoarseConfig n
  middle : TreeGauge.Field n
  fine : TreeGauge.Field (doubleIndex n)
  curvature : CurvatureAdmissible n coarse middle fine links
  coupling : couplingThreshold≤β
  radius_pos : 0<r
  radius_le : 2*r≤chartRadius
  exterior_le : ∀l∉links,‖exterior l‖≤2*r

namespace FrozenChart
variable (R : FrozenChart)
abbrev Field :=R.links → Metric.closedBall (0 : Vector) R.r

def field (A : R.Field) : LogPair R.n :=
  coordinatePair R.n (freezeCoordinates R.links R.exterior (closedBallPiInclusion R.r A))
lemma continuous_field : Continuous R.field :=
  (coordinatePair R.n).continuous.comp
    ((contDiff_freezeCoordinates R.links R.exterior (k:=2)).continuous.comp (continuous_closedBallPiInclusion R.r))
lemma field_norm_le (A : R.Field) : ‖R.field A‖≤2*R.r :=by
  rw [field,norm_coordinatePair]
  exact norm_freezeCoordinates_le R.links R.exterior _ (by linarith [R.radius_pos])
    ((closedBallPiInclusion_norm_le R.radius_pos.le A).trans (by linarith [R.radius_pos])) R.exterior_le
lemma field_chart_left (A : R.Field) (l : CoTreeLink R.n) : ‖(R.field A).1 l‖<Real.pi :=
  (((norm_le_pi_norm _ l).trans (norm_fst_le _)).trans (R.field_norm_le A)).trans_lt
    ((R.radius_le.trans_lt chartRadius_lt_one).trans (by linarith [Real.two_le_pi]))
lemma field_chart_right (A : R.Field) (l : CoTreeLink (doubleIndex R.n)) : ‖(R.field A).2 l‖<Real.pi :=
  (((norm_le_pi_norm _ l).trans (norm_snd_le _)).trans (R.field_norm_le A)).trans_lt
    ((R.radius_le.trans_lt chartRadius_lt_one).trans (by linarith [Real.two_le_pi]))

def kernel : FiniteRangeGibbs R.links (Fin 2 × (Fin 4 × ZMod 2)) (Link 4 (doubleIndex (doubleIndex R.n))) where
  r:=R.r
  radius_pos:=R.radius_pos
  colour:=fun j=>coordinateColour R.n j.val
  position:=fun j=>coordinatePosition R.n j.val
  range:=10
  range_pos:=by norm_num
  logWeight:=⟨fun A => -hamiltonian R.n R.β R.coarse R.middle R.fine (R.field A),by
    apply Continuous.neg
    apply continuous_iff_continuousAt.mpr
    intro A
    exact (contDiffAt_hamiltonian R.n R.β R.coarse R.middle R.fine
      (R.field_chart_left A) (R.field_chart_right A)).continuousAt.comp R.continuous_field.continuousAt⟩

lemma measurePreserving_kernel :
    MeasurePreserving (closedBallPiInclusion (ι:=R.links) (V:=Vector) R.r)
      R.kernel.law (frozenLaw R.n R.β R.r R.coarse R.middle R.fine R.links R.exterior) :=
  measurePreserving_closedBallPiInclusion_tilted R.radius_pos
    (fun A => hamiltonian R.n R.β R.coarse R.middle R.fine
      (coordinatePair R.n (freezeCoordinates R.links R.exterior A)))

lemma variance_heatBath (F : C(R.kernel.Field,ℝ)) :
    variance (R.kernel.heatBath F) R.kernel.law≤Real.exp (-heatBathRate)*variance F R.kernel.law :=by
  have :=R.kernel.probability
  have :=frozenLaw_probability R.n R.β R.radius_pos R.radius_le R.coarse R.middle R.fine R.links R.exterior R.exterior_le
  have hF:=R.kernel.memLp F 2
  have hAT:=variance_contract_pullback R.measurePreserving_kernel
    (measurableEmbedding_closedBallPiInclusion R.r) (colourOutside R.n R.links)
    (colourOutside_le R.n R.links) tensorizationConstant
    (fun G hG=>frozenLaw_approximate_tensorization R.n R.coupling R.radius_pos R.radius_le R.coarse R.middle R.fine
      R.links R.exterior R.exterior_le R.curvature G hG) F F.continuous.measurable hF
  have he (a : Fin 2 × (Fin 4 × ZMod 2)) : MeasurableSpace.comap (closedBallPiInclusion R.r)
      (colourOutside R.n R.links a)=R.kernel.outside a:=
    comap_closedBallPiInclusion_subtype R.r (fun j : R.links=>coordinateColour R.n j.val≠a)
  simp_rw [he] at hAT
  rw [variance_congr (R.kernel.heatBath_condExp F)]
  have h:=variance_averageCondExp_le_exp R.kernel.outside R.kernel.outside_le F hF tensorizationConstant_pos hAT
  norm_num only [Fintype.card_prod,Fintype.card_fin,ZMod.card,Nat.cast_mul,Nat.cast_ofNat] at h
  simpa only [heatBathRate,neg_div] using h

abbrev Interaction :=Plaquette 4 (doubleIndex (doubleIndex R.n)) ⊕ Coordinate R.n

def interactionTerm : R.Interaction → R.Field → ℝ :=Sum.elim
  (fun p A => -R.β*wordPotential (plaquetteBackground R.n R.coarse R.middle R.fine p)
    (plaquetteField R.n p (R.field A)))
  (fun j A => -haarPotential (freezeCoordinates R.links R.exterior (closedBallPiInclusion R.r A) j))

def interactionSupport : R.Interaction → Finset R.links :=Sum.elim
  (fun p => Finset.univ.filter (fun j=>j.val∈coordinateSupport R.n p))
  (fun j => Finset.univ.filter (fun i=>i.val=j))

lemma interactionTerm_depends (p : R.Interaction) :
    WilsonLocalResponse.DependsOn (R.interactionSupport p) (R.interactionTerm p) :=by
  intro A B hAB
  cases p with
  | inl p =>
    have h : plaquetteField R.n p (R.field A)=plaquetteField R.n p (R.field B) :=by
      apply plaquetteField_congr
      intro j hj
      have he : freezeCoordinates R.links R.exterior (closedBallPiInclusion R.r A) j=
          freezeCoordinates R.links R.exterior (closedBallPiInclusion R.r B) j :=by
        by_cases hs : j∈R.links
        · simpa only [freezeCoordinates_apply,dite_eq_left hs,closedBallPiInclusion] using
            congrArg Subtype.val (hAB ⟨j,hs⟩ (by simp only [interactionSupport,Sum.elim_inl,Finset.mem_filter,Finset.mem_univ,true_and]; exact hj))
        · simp only [freezeCoordinates_apply,dite_eq_right hs]
      cases j <;> exact he
    exact congrArg (fun x=> -R.β*wordPotential (plaquetteBackground R.n R.coarse R.middle R.fine p) x) h
  | inr j =>
    have he : freezeCoordinates R.links R.exterior (closedBallPiInclusion R.r A) j=
        freezeCoordinates R.links R.exterior (closedBallPiInclusion R.r B) j :=by
      by_cases hs : j∈R.links
      · simpa only [freezeCoordinates_apply,dite_eq_left hs,closedBallPiInclusion] using
          congrArg Subtype.val (hAB ⟨j,hs⟩ (by simp only [interactionSupport,Sum.elim_inr,Finset.mem_filter,Finset.mem_univ,true_and]))
      · simp only [freezeCoordinates_apply,dite_eq_right hs]
    exact congrArg (fun x=> -haarPotential x) he

lemma interaction_sum (A : R.Field) : R.kernel.logWeight A=∑p,R.interactionTerm p A :=by
  change -hamiltonian R.n R.β R.coarse R.middle R.fine (R.field A)=_
  rw [hamiltonian_eq_sum R.n R.β R.coarse R.middle R.fine (R.field_chart_left A) (R.field_chart_right A)]
  simp only [action_eq_sum,Fintype.sum_sum_type,interactionTerm,Sum.elim_inl,Sum.elim_inr,
    field,coordinatePair_fst,coordinatePair_snd,←Finset.mul_sum,Finset.sum_neg_distrib]
  ring

def interactions : R.kernel.Interactions R.Interaction where
  term:=R.interactionTerm
  support:=R.interactionSupport
  sum_eq:=R.interaction_sum
  depends:=R.interactionTerm_depends
  colour:=by
    intro p i hi j hj hij
    cases p with
    | inl p =>
      apply Subtype.ext
      exact coordinate_eq_of_colour_eq_of_mem_support R.n p
        (by simpa only [interactionSupport,Sum.elim_inl,Finset.mem_filter,Finset.mem_univ,true_and] using hi)
        (by simpa only [interactionSupport,Sum.elim_inl,Finset.mem_filter,Finset.mem_univ,true_and] using hj) hij
    | inr p =>
      apply Subtype.ext
      have hi' : i.val=p:=by simpa only [interactionSupport,Sum.elim_inr,Finset.mem_filter,Finset.mem_univ,true_and] using hi
      have hj' : j.val=p:=by simpa only [interactionSupport,Sum.elim_inr,Finset.mem_filter,Finset.mem_univ,true_and] using hj
      exact hi'.trans hj'.symm
  spatial:=by
    intro p i hi j hj
    cases p with
    | inl p =>
      exact coordinateSupport_dist_le R.n p
        (by simpa only [interactionSupport,Sum.elim_inl,Finset.mem_filter,Finset.mem_univ,true_and] using hi)
        (by simpa only [interactionSupport,Sum.elim_inl,Finset.mem_filter,Finset.mem_univ,true_and] using hj)
    | inr p =>
      have hi' : i.val=p:=by simpa only [interactionSupport,Sum.elim_inr,Finset.mem_filter,Finset.mem_univ,true_and] using hi
      have hj' : j.val=p:=by simpa only [interactionSupport,Sum.elim_inr,Finset.mem_filter,Finset.mem_univ,true_and] using hj
      change dist (coordinatePosition R.n i.val) (coordinatePosition R.n j.val)≤10
      simp [hi',hj']

lemma kernel_locality : R.kernel.Locality:=R.interactions.locality

/-- Local covariance decay for the exact two-scale Haar chart. -/
theorem covariance_decay_two_budgets
    (l k : Link 4 (doubleIndex (doubleIndex R.n))) (F G : C(R.kernel.Field,ℝ))
    (hF : WilsonLocalResponse.DependsOn (R.kernel.ball 10 l) F)
    (hG : WilsonLocalResponse.DependsOn (R.kernel.ball 10 k) G)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B) (hVF : variance F R.kernel.law≤A) (hVG : variance G R.kernel.law≤B) :
    |covariance F G R.kernel.law|≤(Real.sqrt (A*B)*Real.exp (heatBathRate/2))*
      Real.exp (-(heatBathRate/80)*dist l k) :=by
  simpa only [kernel,show (8:ℝ)*10=80 by norm_num] using
    R.kernel.covariance_decay_two_budgets R.kernel_locality heatBathRate heatBathRate_pos R.variance_heatBath
      l k F G hF hG hA hB hVF hVG

end FrozenChart
open Mettapedia.ProbabilityTheory.ConditionalMoments

def covarianceRate : ℝ:=heatBathRate/80
lemma covarianceRate_pos : 0<covarianceRate:=div_pos heatBathRate_pos (by norm_num)


namespace FrozenChart
variable (R : FrozenChart)

def coordinates (A : R.Field) : Coordinate R.n → Vector:=
  freezeCoordinates R.links R.exterior (closedBallPiInclusion R.r A)
lemma continuous_coordinates : Continuous R.coordinates:=
  (contDiff_freezeCoordinates R.links R.exterior (k:=2)).continuous.comp (continuous_closedBallPiInclusion R.r)
lemma coordinates_norm_le (A : R.Field) : ‖R.coordinates A‖≤2*R.r:=by
  simpa only [coordinates,field,norm_coordinatePair] using R.field_norm_le A
lemma coordinates_pi (A : R.Field) : ‖R.coordinates A‖<Real.pi:=
  (R.coordinates_norm_le A).trans_lt ((R.radius_le.trans_lt chartRadius_lt_one).trans (by linarith [Real.two_le_pi]))
lemma coordinates_chart (A : R.Field) (j : Coordinate R.n) : ‖R.coordinates A j‖<Real.pi:=
  (norm_le_pi_norm _ j).trans_lt (R.coordinates_pi A)

def score (j : Coordinate R.n) (u : Vector) : C(R.Field,ℝ):=
  ⟨fun A=>fderiv ℝ (coordinateHamiltonian R.n R.β R.coarse R.middle R.fine) (R.coordinates A) (Pi.single j u),by
    apply continuous_iff_continuousAt.mpr
    intro A
    have hc:=(contDiffAt_coordinateHamiltonian R.n R.β R.coarse R.middle R.fine
      (R.coordinates_chart A)).continuousAt_fderiv (by simp)
    exact (hc.comp R.continuous_coordinates.continuousAt).clm_apply continuousAt_const⟩

lemma score_ball (j : Coordinate R.n) (u : Vector) :
    WilsonLocalResponse.DependsOn (R.kernel.ball 10 (coordinatePosition R.n j)) (R.score j u) :=by
  intro A B hAB
  change fderiv ℝ (coordinateHamiltonian R.n R.β R.coarse R.middle R.fine) (R.coordinates A) (Pi.single j u)=
    fderiv ℝ (coordinateHamiltonian R.n R.β R.coarse R.middle R.fine) (R.coordinates B) (Pi.single j u)
  rw [fderiv_coordinateHamiltonian R.n R.β R.coarse R.middle R.fine (R.coordinates_chart A),
    fderiv_coordinateHamiltonian R.n R.β R.coarse R.middle R.fine (R.coordinates_chart B)]
  apply hamiltonian_score_local R.n R.β R.coarse R.middle R.fine (R.coordinates A) (R.coordinates B)
    (R.coordinates_chart A) (R.coordinates_chart B) j u
  intro k hk
  by_cases hs : k∈R.links
  · have he:=hAB ⟨k,hs⟩ ((R.kernel.mem_ball 10 (coordinatePosition R.n j) ⟨k,hs⟩).mpr hk)
    simpa only [coordinates,freezeCoordinates_apply,dite_eq_left hs,closedBallPiInclusion] using congrArg Subtype.val he
  · simp only [coordinates,freezeCoordinates_apply,dite_eq_right hs]

lemma score_variance_le (j : Coordinate R.n) (u : Vector) :
    variance (R.score j u) R.kernel.law≤scoreVarianceCoefficient*R.β*‖u‖^2 :=by
  let F (A : R.links → Vector):=fderiv ℝ (hamiltonian R.n R.β R.coarse R.middle R.fine)
    (coordinatePair R.n (freezeCoordinates R.links R.exterior A)) (coordinatePair R.n (Pi.single j u))
  have hF : Measurable F:=
    (ContinuousLinearMap.apply ℝ ℝ (coordinatePair R.n (Pi.single j u))).continuous.measurable.comp
      ((measurable_fderiv (𝕜:=ℝ) (f:=hamiltonian R.n R.β R.coarse R.middle R.fine)).comp
        ((coordinatePair R.n).continuous.comp (contDiff_freezeCoordinates R.links R.exterior (k:=2)).continuous).measurable)
  have hm:=R.measurePreserving_kernel.variance_fun_comp hF.aemeasurable
  have he : (R.score j u : R.Field → ℝ)=fun A=>F (closedBallPiInclusion R.r A):=by
    funext A
    exact fderiv_coordinateHamiltonian R.n R.β R.coarse R.middle R.fine (R.coordinates_chart A) (Pi.single j u)
  rw [he,hm]
  exact frozenLaw_score_variance_le R.n R.coupling R.radius_pos R.radius_le R.coarse R.middle R.fine
    R.links R.exterior R.exterior_le R.curvature j u

theorem score_covariance_decay (j k : Coordinate R.n) (u z : Vector) :
    |covariance (R.score j u) (R.score k z) R.kernel.law|≤
      ((scoreVarianceCoefficient*R.β*‖u‖*‖z‖)*Real.exp (heatBathRate/2))*
        Real.exp (-covarianceRate*dist (coordinatePosition R.n j) (coordinatePosition R.n k)) :=by
  have hβ:=couplingThreshold_pos.trans_le R.coupling
  have hC:=scoreVarianceCoefficient_pos
  have h:=R.covariance_decay_two_budgets (coordinatePosition R.n j) (coordinatePosition R.n k)
    (R.score j u) (R.score k z) (R.score_ball j u) (R.score_ball k z)
    (by positivity) (by positivity) (R.score_variance_le j u) (R.score_variance_le k z)
  have he : (scoreVarianceCoefficient*R.β*‖u‖^2)*(scoreVarianceCoefficient*R.β*‖z‖^2)=
      (scoreVarianceCoefficient*R.β*‖u‖*‖z‖)^2:=by ring
  rw [he,Real.sqrt_sq (by positivity)] at h
  exact h

def hessianContact (j k : Coordinate R.n) (u z : Vector) : C(R.Field,ℝ):=
  ⟨fun A=>fderiv ℝ (fderiv ℝ (coordinateHamiltonian R.n R.β R.coarse R.middle R.fine))
    (R.coordinates A) (Pi.single j u) (Pi.single k z),by
    apply continuous_iff_continuousAt.mpr
    intro A
    have hc:=((contDiffAt_coordinateHamiltonian R.n R.β R.coarse R.middle R.fine
      (R.coordinates_chart A)).fderiv_right (by simp : (2:ℕ∞ω)+1≤ω)).continuousAt_fderiv (by norm_num)
    exact ((hc.comp R.continuous_coordinates.continuousAt).clm_apply continuousAt_const).clm_apply continuousAt_const⟩

lemma abs_hessianContact_le (j k : Coordinate R.n) (u z : Vector) (A : R.Field) :
    |R.hessianContact j k u z A|≤boundaryHessianCoefficient*R.β*‖u‖*‖z‖ :=by
  change |fderiv ℝ (fderiv ℝ (coordinateHamiltonian R.n R.β R.coarse R.middle R.fine))
    (R.coordinates A) (Pi.single j u) (Pi.single k z)|≤_
  rw [hessian_coordinateHamiltonian R.n R.β R.coarse R.middle R.fine (R.coordinates_pi A)]
  simpa only [Pi.norm_single] using hamiltonian_hessian_coordinateSingle_bound R.n R.coupling
    R.coarse R.middle R.fine ((R.coordinates_norm_le A).trans R.radius_le) (Pi.single j u) k z

lemma hessianContact_eq_zero (j k : Coordinate R.n) (u z : Vector) (A : R.Field)
    (hjk : 10<dist (coordinatePosition R.n j) (coordinatePosition R.n k)) :
    R.hessianContact j k u z A=0 :=by
  change fderiv ℝ (fderiv ℝ (coordinateHamiltonian R.n R.β R.coarse R.middle R.fine))
    (R.coordinates A) (Pi.single j u) (Pi.single k z)=0
  rw [hessian_coordinateHamiltonian R.n R.β R.coarse R.middle R.fine (R.coordinates_pi A)]
  exact hamiltonian_hessian_coordinate_local R.n R.β R.coarse R.middle R.fine
    (R.coordinates A) (R.coordinates_chart A) j k u z hjk

lemma abs_hessianContact_decay (j k : Coordinate R.n) (u z : Vector) (A : R.Field) :
    |R.hessianContact j k u z A|≤
      (boundaryHessianCoefficient*R.β*‖u‖*‖z‖*Real.exp (10*covarianceRate))*
        Real.exp (-covarianceRate*dist (coordinatePosition R.n j) (coordinatePosition R.n k)) :=by
  have hβ:=couplingThreshold_pos.trans_le R.coupling
  have hC:=boundaryHessianCoefficient_pos
  by_cases hd : 10<dist (coordinatePosition R.n j) (coordinatePosition R.n k)
  · rw [R.hessianContact_eq_zero j k u z A hd,abs_zero]
    positivity
  · apply (R.abs_hessianContact_le j k u z A).trans
    rw [mul_assoc (boundaryHessianCoefficient*R.β*‖u‖*‖z‖),←Real.exp_add]
    have he : 1≤Real.exp (10*covarianceRate+-covarianceRate*dist (coordinatePosition R.n j) (coordinatePosition R.n k)):=
      Real.one_le_exp_iff.mpr (by have h:=covarianceRate_pos;push Not at hd;nlinarith)
    exact le_mul_of_one_le_right (by positivity) he

/-- The actual negative-log normalizer keeps both the direct action contact
and the covariance of the two boundary scores. -/
theorem hessian_frozenLogPartition (j k : Coordinate R.n) (hj : j∉R.links) (hk : k∉R.links)
    (u z : Vector) :
    fderiv ℝ (fderiv ℝ (frozenLogPartition R.n R.β R.r R.coarse R.middle R.fine R.links)) R.exterior
      (Pi.single j u) (Pi.single k z)=
        (∫A,R.hessianContact j k u z A ∂R.kernel.law)-covariance (R.score j u) (R.score k z) R.kernel.law :=by
  have hH : ∀A : Coordinate R.n → Vector,‖A‖<Real.pi→
      ContDiffAt ℝ 2 (coordinateHamiltonian R.n R.β R.coarse R.middle R.fine) A:=by
    intro A hA
    exact (contDiffAt_coordinateHamiltonian R.n R.β R.coarse R.middle R.fine
      (fun l=>(norm_le_pi_norm A l).trans_lt hA)).of_le (by simp)
  have hBR : max R.r (2*R.r)<Real.pi:=by
    rw [max_eq_right (by linarith [R.radius_pos])]
    exact (R.radius_le.trans_lt chartRadius_lt_one).trans (by linarith [Real.two_le_pi])
  have h:=hessian_frozen_log_partition_of_local R.radius_pos hBR
    (coordinateHamiltonian R.n R.β R.coarse R.middle R.fine) hH R.links R.exterior R.exterior_le
    (Pi.single j u) (Pi.single k z)
  have he (l : Coordinate R.n) (hl : l∉R.links) (a : Vector) :
      freezeCoordinates R.links (Pi.single l a : Coordinate R.n → Vector) 0=Pi.single l a:=by
    funext i
    by_cases hi : i∈R.links
    · have hil : i≠l:=by rintro rfl;exact hl hi
      simp [freezeCoordinates_apply,hi,Pi.single_eq_of_ne hil]
    · simp [freezeCoordinates_apply,hi]
  simp only [he j hj u,he k hk z] at h
  have hi:=R.measurePreserving_kernel.integral_comp (measurableEmbedding_closedBallPiInclusion R.r)
    (fun A=>fderiv ℝ (fderiv ℝ (coordinateHamiltonian R.n R.β R.coarse R.middle R.fine))
      (freezeCoordinates R.links R.exterior A) (Pi.single j u) (Pi.single k z))
  have hc:=covariance_comp_embedding R.measurePreserving_kernel (measurableEmbedding_closedBallPiInclusion R.r)
    (fun A=>fderiv ℝ (coordinateHamiltonian R.n R.β R.coarse R.middle R.fine)
      (freezeCoordinates R.links R.exterior A) (Pi.single j u))
    (fun A=>fderiv ℝ (coordinateHamiltonian R.n R.β R.coarse R.middle R.fine)
      (freezeCoordinates R.links R.exterior A) (Pi.single k z))
  change fderiv ℝ (fderiv ℝ (frozenLogPartition R.n R.β R.r R.coarse R.middle R.fine R.links)) R.exterior
    (Pi.single j u) (Pi.single k z)=_ at h
  have hμ : frozenLaw R.n R.β R.r R.coarse R.middle R.fine R.links R.exterior=
      (volume.restrict (Metric.ball (0 : R.links → Vector) R.r)).tilted
        (fun A=>-coordinateHamiltonian R.n R.β R.coarse R.middle R.fine
          (freezeCoordinates R.links R.exterior A)):=rfl
  rw [←hμ,←hi,←hc] at h
  exact h

/-- Uniform spatial response of the actual conditional normalizer, including
near and coincident boundary insertions. -/
theorem abs_hessian_frozenLogPartition_le (j k : Coordinate R.n) (hj : j∉R.links) (hk : k∉R.links)
    (u z : Vector) :
    |fderiv ℝ (fderiv ℝ (frozenLogPartition R.n R.β R.r R.coarse R.middle R.fine R.links)) R.exterior
      (Pi.single j u) (Pi.single k z)|≤
        ((boundaryHessianCoefficient*Real.exp (10*covarianceRate)+scoreVarianceCoefficient*Real.exp (heatBathRate/2))*
          R.β*‖u‖*‖z‖)*Real.exp (-covarianceRate*dist (coordinatePosition R.n j) (coordinatePosition R.n k)) :=by
  have :=R.kernel.probability
  rw [R.hessian_frozenLogPartition j k hj hk u z]
  have hi : |∫A,R.hessianContact j k u z A ∂R.kernel.law|≤
      (boundaryHessianCoefficient*R.β*‖u‖*‖z‖*Real.exp (10*covarianceRate))*
        Real.exp (-covarianceRate*dist (coordinatePosition R.n j) (coordinatePosition R.n k)) :=by
    apply abs_integral_le_integral_abs.trans
    apply (integral_mono_of_nonneg (ae_of_all _ (fun _=>abs_nonneg _)) (integrable_const _)
      (ae_of_all _ (R.abs_hessianContact_decay j k u z))).trans_eq
    simp
  exact (abs_sub _ _).trans ((add_le_add hi (R.score_covariance_decay j k u z)).trans_eq (by ring))

end FrozenChart



open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.ConditionalMoments
open _root_.ProbabilityTheory

def boundaryPartitionCoefficient : ℝ:=
  boundaryHessianCoefficient*Real.exp (10*covarianceRate)+scoreVarianceCoefficient*Real.exp (heatBathRate/2)
lemma boundaryPartitionCoefficient_pos : 0<boundaryPartitionCoefficient:=by
  unfold boundaryPartitionCoefficient
  positivity [boundaryHessianCoefficient_pos,scoreVarianceCoefficient_pos]

lemma sum_exp_coordinate_dist_le (n : ℕ) {a : ℝ} (ha : 0<a) (j : Coordinate n) :
    (∑k : Coordinate n,Real.exp (-a*dist (coordinatePosition n j) (coordinatePosition n k)))≤
      exponentialVolumeBound 4 a :=by
  apply le_trans _ (sum_exp_dist_le (by norm_num : 0<4) ha (coordinatePosition n j))
  exact Finset.sum_le_sum_of_injOn (coordinatePosition n)
    (fun k _ l _ h=>coordinatePosition_injective n h) (Finset.subset_univ _)
    (fun _ _=>le_rfl) (fun _ _ _=>(Real.exp_pos _).le)

lemma contDiffAt_frozenLogPartition (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r)
    (hrr : 2*r≤chartRadius) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n))
    (s : Finset (Coordinate n)) (b : Coordinate n → Vector) (hb : ∀l∉s,‖b l‖≤2*r) :
    ContDiffAt ℝ 2 (frozenLogPartition n β r c v w s) b:=by
  apply contDiffAt_frozen_log_partition_of_local hr (R:=Real.pi) (B:=2*r) _
    (coordinateHamiltonian n β c v w) _ s b hb
  · rw [max_eq_right (by linarith)]
    exact (hrr.trans_lt chartRadius_lt_one).trans (by linarith [Real.two_le_pi])
  · intro A hA
    exact (contDiffAt_coordinateHamiltonian n β c v w
      (fun l=>(norm_le_pi_norm A l).trans_lt hA)).of_le (by simp)

def boundaryRate : ℝ:=covarianceRate/2
lemma boundaryRate_pos : 0<boundaryRate := half_pos covarianceRate_pos

/-- Spatially summable boundary response under the exact retained-background law. -/
theorem FrozenChart.hessian_frozenLogPartition_weighted_sum (R : FrozenChart)
    (j : Coordinate R.n) (hj : j∉R.links) (v : Vector) (hv : ‖v‖≤1)
    (w : Coordinate R.n → Vector) (hw : ∀k,‖w k‖≤1) :
    (∑k∈R.linksᶜ,Real.exp (boundaryRate*dist (coordinatePosition R.n j) (coordinatePosition R.n k))*
      |fderiv ℝ (fderiv ℝ (frozenLogPartition R.n R.β R.r R.coarse R.middle R.fine R.links)) R.exterior
        (Pi.single j v) (Pi.single k (w k))|)≤
      boundaryPartitionCoefficient*R.β*exponentialVolumeBound 4 boundaryRate := by
  have hβ:=couplingThreshold_pos.trans_le R.coupling
  have hC:=boundaryPartitionCoefficient_pos
  have hb (k : Coordinate R.n) (hk : k∈R.linksᶜ) :
      Real.exp (boundaryRate*dist (coordinatePosition R.n j) (coordinatePosition R.n k))*
        |fderiv ℝ (fderiv ℝ (frozenLogPartition R.n R.β R.r R.coarse R.middle R.fine R.links)) R.exterior
          (Pi.single j v) (Pi.single k (w k))|≤
        (boundaryPartitionCoefficient*R.β)*Real.exp (-boundaryRate*dist (coordinatePosition R.n j) (coordinatePosition R.n k)) := by
    have hp:=R.abs_hessian_frozenLogPartition_le j k hj (Finset.mem_compl.mp hk) v (w k)
    change _≤(boundaryPartitionCoefficient*R.β*‖v‖*‖w k‖)*Real.exp (-covarianceRate*dist (coordinatePosition R.n j) (coordinatePosition R.n k)) at hp
    have hp' : |fderiv ℝ (fderiv ℝ (frozenLogPartition R.n R.β R.r R.coarse R.middle R.fine R.links)) R.exterior
        (Pi.single j v) (Pi.single k (w k))|≤
        (boundaryPartitionCoefficient*R.β)*Real.exp (-covarianceRate*dist (coordinatePosition R.n j) (coordinatePosition R.n k)) := by
      apply hp.trans
      calc
        _ ≤ (boundaryPartitionCoefficient*R.β*1*1)*Real.exp (-covarianceRate*dist (coordinatePosition R.n j) (coordinatePosition R.n k)) := by
          gcongr;exact hw k
        _ = _ := by ring
    apply (mul_le_mul_of_nonneg_left hp' (Real.exp_nonneg _)).trans_eq
    rw [mul_left_comm,←Real.exp_add]
    congr 2
    unfold boundaryRate
    ring
  apply (Finset.sum_le_sum (fun k hk => hb k hk)).trans
  rw [←Finset.mul_sum]
  have hs : (∑k∈R.linksᶜ,Real.exp (-boundaryRate*dist (coordinatePosition R.n j) (coordinatePosition R.n k)))≤exponentialVolumeBound 4 boundaryRate := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Real.exp_nonneg _)).trans
    exact sum_exp_coordinate_dist_le R.n boundaryRate_pos j
  exact mul_le_mul_of_nonneg_left hs (mul_nonneg hC.le hβ.le)

/-- The rectangular increment of the exact retained-background negative log normalizer. -/
def frozenBoundaryIncrement (n : ℕ) (β r : ℝ) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n))
    (s : Finset (Coordinate n)) (b : (Coordinate n → Vector)) (j k : Coordinate n) (v w : Vector) : ℝ :=
  frozenLogPartition n β r c u w₀ s (b+Pi.single j v+Pi.single k w)-
    frozenLogPartition n β r c u w₀ s (b+Pi.single j v)-
    frozenLogPartition n β r c u w₀ s (b+Pi.single k w)+frozenLogPartition n β r c u w₀ s b

theorem abs_frozenBoundaryIncrement_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n))
    (s : Finset (Coordinate n)) (hc : CurvatureAdmissible n c u w₀ s)
    (b : (Coordinate n → Vector)) (j k : Coordinate n) (hj : j∉s) (hk : k∉s) (v w : Vector)
    (hb : ∀a∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,∀l∉s,
      ‖(b+a•(Pi.single j v : (Coordinate n → Vector))+t•(Pi.single k w : (Coordinate n → Vector))) l‖≤2*r) :
    |frozenBoundaryIncrement n β r c u w₀ s b j k v w|≤
      (boundaryPartitionCoefficient*β*‖v‖*‖w‖)*Real.exp (-covarianceRate*dist (coordinatePosition n j) (coordinatePosition n k)) := by
  apply abs_four_point_increment_le (frozenLogPartition n β r c u w₀ s) b (Pi.single j v) (Pi.single k w)
  · intro a ha t ht
    exact contDiffAt_frozenLogPartition n β hr hrr c u w₀ s _ (hb a ha t ht)
  · intro a ha t ht
    let R : FrozenChart := ⟨n,β,r,s,b+a•(Pi.single j v : (Coordinate n → Vector))+t•(Pi.single k w : (Coordinate n → Vector)),
      c,u,w₀,hc,hβ,hr,hrr,hb a ha t ht⟩
    exact R.abs_hessian_frozenLogPartition_le j k hj hk v w

/-- Fixed thermal amplitude pays finite boundary changes uniformly in coupling
and volume, with the actual retained background unchanged along the rectangle. -/
theorem abs_frozenBoundaryIncrement_thermal_le (n : ℕ) {β r A : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (hA : β*r^2≤A) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n))
    (s : Finset (Coordinate n)) (hc : CurvatureAdmissible n c u w₀ s)
    (b : (Coordinate n → Vector)) (j k : Coordinate n) (hj : j∉s) (hk : k∉s) (v w : Vector)
    (hv : ‖v‖≤r) (hw : ‖w‖≤r)
    (hb : ∀a∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,∀l∉s,
      ‖(b+a•(Pi.single j v : (Coordinate n → Vector))+t•(Pi.single k w : (Coordinate n → Vector))) l‖≤2*r) :
    |frozenBoundaryIncrement n β r c u w₀ s b j k v w|≤
      (boundaryPartitionCoefficient*A)*Real.exp (-covarianceRate*dist (coordinatePosition n j) (coordinatePosition n k)) := by
  have hβ0:=couplingThreshold_pos.trans_le hβ
  have hC:=boundaryPartitionCoefficient_pos
  apply (abs_frozenBoundaryIncrement_le n hβ hr hrr c u w₀ s hc b j k hj hk v w hb).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  calc
    _ ≤ boundaryPartitionCoefficient*β*r*r := by gcongr
    _ = boundaryPartitionCoefficient*(β*r^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hA hC.le



open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap
open Mettapedia.ProbabilityTheory.FiniteWitnesses
open Spatial

abbrev CompactField (n : ℕ) (r : ℝ) := Coordinate n → Metric.closedBall (0 : Vector) r


def compactWeight (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n))
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) : C(CompactField n r,ℝ) :=
  ⟨fun A => Real.exp (-coordinateHamiltonian n β c u w₀ (closedBallPiInclusion r A)),by
    apply Real.continuous_exp.comp
    apply Continuous.neg
    apply continuous_iff_continuousAt.mpr
    intro A
    apply (contDiffAt_coordinateHamiltonian n β c u w₀
      (fun l => ((norm_le_pi_norm _ l).trans (closedBallPiInclusion_norm_le hr.le A)).trans_lt hrπ)).continuousAt.comp
    exact (continuous_closedBallPiInclusion r).continuousAt⟩

lemma compactWeight_pos (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n))
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (A : CompactField n r) :
    0<compactWeight n β c u w₀ hr hrπ A := Real.exp_pos _

lemma average_compact_eq_frozenPartition (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n)) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (Coordinate n)) (b : CompactField n r) :
    let _ := closedBallProbability_probability (E := Vector) hr
    average (closedBallProbability (E := Vector) r) sᶜ (compactWeight n β c u w₀ hr hrπ) b=
      (∫A in Metric.ball (0 : s → Vector) r,
        Real.exp (-coordinateHamiltonian n β c u w₀ (freezeCoordinates s (closedBallPiInclusion r b) A)))/
          volume.real (Metric.ball (0 : s → Vector) r) := by
  have := closedBallProbability_probability (E := Vector) hr
  dsimp only
  rw [average_apply,integral_pin_compl]
  simp only [compactWeight,ContinuousMap.coe_mk,closedBallPiInclusion_updateFinset]
  have hmp := measurePreserving_closedBallPiInclusion (ι := s) (V := Vector) hr
  have hi := hmp.integral_comp (measurableEmbedding_closedBallPiInclusion r)
    (fun A => Real.exp (-coordinateHamiltonian n β c u w₀ (freezeCoordinates s (closedBallPiInclusion r b) A)))
  rw [hi,tilted_const',integral_smul_measure]
  simp only [ENNReal.toReal_inv,smul_eq_mul,Measure.restrict_apply_univ,measureReal_def,div_eq_mul_inv]
  exact mul_comm _ _

lemma neg_log_average_compact (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n)) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (Coordinate n)) (b : CompactField n r) :
    let _ := closedBallProbability_probability (E := Vector) hr
    (-Real.log (average (closedBallProbability (E := Vector) r) sᶜ (compactWeight n β c u w₀ hr hrπ) b))=
      frozenLogPartition n β r c u w₀ s (closedBallPiInclusion r b)+
        Real.log (volume.real (Metric.ball (0 : s → Vector) r)) := by
  have := closedBallProbability_probability (E := Vector) hr
  dsimp only
  have hvtop : volume (Metric.ball (0 : s → Vector) r)<⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall (0 : s → Vector) r).measure_lt_top
  have hV : 0<volume.real (Metric.ball (0 : s → Vector) r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr).ne' hvtop.ne
  have hZ := average_pos (closedBallProbability (E := Vector) r) sᶜ (compactWeight n β c u w₀ hr hrπ)
    (compactWeight_pos n β c u w₀ hr hrπ) b
  rw [average_compact_eq_frozenPartition] at hZ ⊢
  have hZ' := mul_pos hZ hV
  rw [div_mul_cancel₀ _ hV.ne'] at hZ'
  rw [Real.log_div hZ'.ne' hV.ne']
  unfold frozenLogPartition
  ring

def compactLogNormalizer (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n)) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (H : Finset (Coordinate n)) (b : CompactField n r) : ℝ :=
  let _ := closedBallProbability_probability (E := Vector) hr
  Real.log (average (closedBallProbability (E := Vector) r) Hᶜ (compactWeight n β c u w₀ hr hrπ) b)

theorem compact_singleton_log_crossRatio_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (hrπ : r<Real.pi) (c : CoarseConfig n) (v₀ : Field n) (w₀ : Field (doubleIndex n))
    (H : Finset (Coordinate n)) (hc : CurvatureAdmissible n c v₀ w₀ H) (j k : Coordinate n) (hj : j∉H) (hk : k∉H) (hjk : j≠k)
    (b x y : CompactField n r) :
    let _ := closedBallProbability_probability (E := Vector) hr
    let ν := closedBallProbability (E := Vector) r
    let W := compactWeight n β c v₀ w₀ hr hrπ
    let Q := patchPairWeight ν W H {j} {k} b
    |Real.log (Q (x,y)*Q (b,b)/(Q (x,b)*Q (b,y)))|≤
      4*β*r^2*boundaryPartitionCoefficient*
        Real.exp (-covarianceRate*dist (coordinatePosition n j) (coordinatePosition n k)) := by
  have := closedBallProbability_probability (E := Vector) hr
  let ν := closedBallProbability (E := Vector) r
  let W := compactWeight n β c v₀ w₀ hr hrπ
  let Q := patchPairWeight ν W H {j} {k} b
  let u := closedBallPiInclusion r b
  let v := closedBallPiInclusion r x j-u j
  let w := closedBallPiInclusion r y k-u k
  let F := frozenLogPartition n β r c v₀ w₀ H
  let C := Real.log (volume.real (Metric.ball (0 : H → Vector) r))
  have hW : ∀z,0<W z := compactWeight_pos n β c v₀ w₀ hr hrπ
  have hQ : ∀p,0<Q p := patchPairWeight_pos ν W hW H {j} {k} b
  have hAB : Disjoint ({j}:Finset (Coordinate n)) {k} := by simpa using hjk
  have hu (l : Coordinate n) : ‖u l‖≤r :=
    (norm_le_pi_norm _ l).trans (closedBallPiInclusion_norm_le hr.le b)
  have hx : ‖closedBallPiInclusion r x j‖≤r :=
    (norm_le_pi_norm _ j).trans (closedBallPiInclusion_norm_le hr.le x)
  have hy : ‖closedBallPiInclusion r y k‖≤r :=
    (norm_le_pi_norm _ k).trans (closedBallPiInclusion_norm_le hr.le y)
  have hrect : ∀a∈Set.Icc (0:ℝ) 1,∀c∈Set.Icc (0:ℝ) 1,∀l∉H,
      ‖(u+a•(Pi.single j v : (Coordinate n → Vector))+c•(Pi.single k w : (Coordinate n → Vector))) l‖≤2*r := by
    intro a ha c hc l hl
    exact (norm_replacement_rectangle_le u hu j k hjk _ _ hx hy ha hc l).trans (by linarith)
  have hinc := abs_frozenBoundaryIncrement_le n hβ hr hrr c v₀ w₀ H hc u j k hj hk v w hrect
  have hv : ‖v‖≤2*r := (norm_sub_le _ _).trans (by linarith [hu j])
  have hw : ‖w‖≤2*r := (norm_sub_le _ _).trans (by linarith [hu k])
  have hpinx : closedBallPiInclusion r (pin ({j}:Finset (Coordinate n))ᶜ b x)=u+Pi.single j v := by
    funext l
    by_cases hl : l=j
    · subst l;simp [pin,closedBallPiInclusion,u,v]
    · simp [pin,closedBallPiInclusion,u,hl]
  have hpiny : closedBallPiInclusion r (pin ({k}:Finset (Coordinate n))ᶜ b y)=u+Pi.single k w := by
    funext l
    by_cases hl : l=k
    · subst l;simp [pin,closedBallPiInclusion,u,w]
    · simp [pin,closedBallPiInclusion,u,hl]
  have hpinxy : closedBallPiInclusion r (pin ({k}:Finset (Coordinate n))ᶜ
      (pin ({j}:Finset (Coordinate n))ᶜ b x) y)=u+Pi.single j v+Pi.single k w := by
    funext l
    by_cases hlj : l=j
    · subst l;simp [pin,closedBallPiInclusion,u,v,hjk]
    · by_cases hlk : l=k
      · subst l;simp [pin,closedBallPiInclusion,u,w,hjk.symm]
      · simp [pin,closedBallPiInclusion,u,hlj,hlk]
  have hqlog : -Real.log (Q (x,y))=F (u+Pi.single j v+Pi.single k w)+C := by
    have h := neg_log_average_compact n β c v₀ w₀ hr hrπ H (pin ({k}:Finset (Coordinate n))ᶜ
      (pin ({j}:Finset (Coordinate n))ᶜ b x) y)
    simpa only [Q,patchPairWeight,ContinuousMap.coe_mk,ν,W,F,C,hpinxy] using h
  have h0log : -Real.log (Q (b,b))=F u+C := by
    change -Real.log (patchPairWeight ν W H {j} {k} b (b,b))=_
    rw [patchPairWeight_base]
    exact neg_log_average_compact n β c v₀ w₀ hr hrπ H b
  have hxlog : -Real.log (Q (x,b))=F (u+Pi.single j v)+C := by
    change -Real.log (patchPairWeight ν W H {j} {k} b (x,b))=_
    rw [patchPairWeight_left ν W H {j} {k} hAB b x]
    have h := neg_log_average_compact n β c v₀ w₀ hr hrπ H (pin ({j}:Finset (Coordinate n))ᶜ b x)
    simpa only [patchSideWeight,ContinuousMap.coe_mk,ν,W,F,C,hpinx] using h
  have hylog : -Real.log (Q (b,y))=F (u+Pi.single k w)+C := by
    change -Real.log (patchPairWeight ν W H {j} {k} b (b,y))=_
    rw [patchPairWeight_right ν W H {j} {k} b y]
    have h := neg_log_average_compact n β c v₀ w₀ hr hrπ H (pin ({k}:Finset (Coordinate n))ᶜ b y)
    simpa only [patchSideWeight,ContinuousMap.coe_mk,ν,W,F,C,hpiny] using h
  have hlog : Real.log (Q (x,y)*Q (b,b)/(Q (x,b)*Q (b,y)))=-frozenBoundaryIncrement n β r c v₀ w₀ H u j k v w := by
    rw [Real.log_div (mul_pos (hQ _) (hQ _)).ne' (mul_pos (hQ _) (hQ _)).ne',
      Real.log_mul (hQ _).ne' (hQ _).ne',Real.log_mul (hQ _).ne' (hQ _).ne']
    unfold frozenBoundaryIncrement
    dsimp only [F] at hqlog h0log hxlog hylog
    linarith
  change |Real.log (Q (x,y)*Q (b,b)/(Q (x,b)*Q (b,y)))|≤_
  rw [hlog,abs_neg]
  apply hinc.trans
  have hm := mul_le_mul hv hw (norm_nonneg _) (by linarith : 0≤2*r)
  have hβ0 := (couplingThreshold_pos.trans_le hβ).le
  have hcoef : 0≤boundaryPartitionCoefficient*β*
      Real.exp (-covarianceRate*dist (coordinatePosition n j) (coordinatePosition n k)) := by positivity [boundaryPartitionCoefficient_pos]
  have h := mul_le_mul_of_nonneg_left hm hcoef
  convert h using 1 <;> ring

/-- Changing two integrated coordinates has the same deterministic spatial
bound at every admissible exterior, uniformly in the intermediate region. -/
theorem compact_singleton_logNormalizer_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (hrπ : r<Real.pi) (c : CoarseConfig n) (v₀ : Field n) (w₀ : Field (doubleIndex n))
    (H : Finset (Coordinate n)) (hc : CurvatureAdmissible n c v₀ w₀ H) (j k : Coordinate n) (hj : j∉H) (hk : k∉H) (hjk : j≠k)
    (b : CompactField n r) :
    |compactLogNormalizer n β c v₀ w₀ hr hrπ (insert k (insert j H)) b-
      compactLogNormalizer n β c v₀ w₀ hr hrπ (insert j H) b-
      compactLogNormalizer n β c v₀ w₀ hr hrπ (insert k H) b+compactLogNormalizer n β c v₀ w₀ hr hrπ H b|≤
      4*β*r^2*boundaryPartitionCoefficient*
        Real.exp (-covarianceRate*dist (coordinatePosition n j) (coordinatePosition n k)) := by
  have := closedBallProbability_probability (E := Vector) hr
  let ν := closedBallProbability (E := Vector) r
  let μ := Measure.pi (fun _ : Coordinate n => ν)
  let W := compactWeight n β c v₀ w₀ hr hrπ
  let Q := patchPairWeight ν W H {j} {k} b
  have hW : ∀z,0<W z := compactWeight_pos n β c v₀ w₀ hr hrπ
  have hQ : ∀p,0<Q p := patchPairWeight_pos ν W hW H {j} {k} b
  have hAB : Disjoint ({j}:Finset (Coordinate n)) {k} := by simpa using hjk
  have h := abs_log_normalizer_crossRatio_le μ μ Q hQ b b
    (fun p => compact_singleton_log_crossRatio_le n hβ hr hrr hrπ c v₀ w₀ H hc j k hj hk hjk b p.1 p.2)
  have hL : (∫x,Q (x,b) ∂μ)=average ν (insert j H)ᶜ W b := by
    have he (x : CompactField n r) : Q (x,b)=patchSideWeight ν W H {j} b x :=
      patchPairWeight_left ν W H {j} {k} hAB b x
    simp_rw [he]
    simpa only [Finset.union_singleton] using integral_patchSideWeight ν W H {j} b
  have hR : (∫y,Q (b,y) ∂μ)=average ν (insert k H)ᶜ W b := by
    have he (y : CompactField n r) : Q (b,y)=patchSideWeight ν W H {k} b y :=
      patchPairWeight_right ν W H {j} {k} b y
    simp_rw [he]
    simpa only [Finset.union_singleton] using integral_patchSideWeight ν W H {k} b
  have htot : (∫p,Q p ∂μ.prod μ)=average ν (insert k (insert j H))ᶜ W b := by
    simpa only [Finset.union_singleton] using integral_patchPairWeight ν W H {j} {k} b
  have hbase : Q (b,b)=average ν Hᶜ W b := patchPairWeight_base ν W H {j} {k} b
  rw [htot,hbase,hL,hR] at h
  have hZ (S : Finset (Coordinate n)) : 0<average ν Sᶜ W b := average_pos ν Sᶜ W hW b
  rw [Real.log_div (mul_pos (hZ _) (hZ _)).ne' (mul_pos (hZ _) (hZ _)).ne',
    Real.log_mul (hZ _).ne' (hZ _).ne',Real.log_mul (hZ _).ne' (hZ _).ne'] at h
  unfold compactLogNormalizer
  dsimp only [ν,W] at h
  convert h using 1
  congr 1
  ring


open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.ConditionalMoments
open Mettapedia.ProbabilityTheory.FiniteWitnesses
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap
open Spatial

theorem compact_patch_logNormalizer_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (hrπ : r<Real.pi) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n))
    (H A B : Finset (Coordinate n)) (hc : CurvatureAdmissible n c u w₀ (H∪A∪B))
    (hHA : Disjoint H A) (hHB : Disjoint H B) (hAB : Disjoint A B)
    (b : CompactField n r) :
    |compactLogNormalizer n β c u w₀ hr hrπ (H∪A∪B) b-compactLogNormalizer n β c u w₀ hr hrπ (H∪A) b-
      compactLogNormalizer n β c u w₀ hr hrπ (H∪B) b+compactLogNormalizer n β c u w₀ hr hrπ H b|≤
      ∑j∈A,∑k∈B,4*β*r^2*boundaryPartitionCoefficient*
        Real.exp (-covarianceRate*dist (coordinatePosition n j) (coordinatePosition n k)) := by
  apply abs_set_mixed_difference_le_sum_on
    (fun K => compactLogNormalizer n β c u w₀ hr hrπ K b)
    (fun j k => 4*β*r^2*boundaryPartitionCoefficient*Real.exp (-covarianceRate*dist (coordinatePosition n j) (coordinatePosition n k)))
    (H∪A∪B) H A B
    (fun _ hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    (fun _ hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    Finset.subset_union_right hHA hHB hAB
  intro K hK j hj k hk hjK hkK
  have hne : j≠k := by intro he;subst k;exact Finset.disjoint_left.mp hAB hj hk
  exact compact_singleton_logNormalizer_le n hβ hr hrr hrπ c u w₀ K (hc.mono hK) j k hjK hkK hne b

theorem compact_held_patch_logNormalizer_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (hrπ : r<Real.pi) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n))
    (H A B : Finset (Coordinate n)) (hc : CurvatureAdmissible n c u w₀ Hᶜ)
    (hHA : Disjoint H A) (hHB : Disjoint H B) (hAB : Disjoint A B)
    (b : CompactField n r) :
    |compactLogNormalizer n β c u w₀ hr hrπ (H∪A∪B)ᶜ b-compactLogNormalizer n β c u w₀ hr hrπ (H∪A)ᶜ b-
      compactLogNormalizer n β c u w₀ hr hrπ (H∪B)ᶜ b+compactLogNormalizer n β c u w₀ hr hrπ Hᶜ b|≤
      ∑j∈A,∑k∈B,4*β*r^2*boundaryPartitionCoefficient*
        Real.exp (-covarianceRate*dist (coordinatePosition n j) (coordinatePosition n k)) := by
  apply abs_compl_set_mixed_difference_le_on
    (fun K => compactLogNormalizer n β c u w₀ hr hrπ K b) H A B hHA hHB hAB
  intro K hKH hKA hKB
  apply compact_patch_logNormalizer_le n hβ hr hrr hrπ c u w₀ K A B _ hKA hKB hAB b
  apply hc.mono
  apply Finset.union_subset
  · apply Finset.union_subset hKH
    intro j hj
    exact Finset.mem_compl.mpr (fun hjH => Finset.disjoint_left.mp hHA hjH hj)
  · intro j hj
    exact Finset.mem_compl.mpr (fun hjH => Finset.disjoint_left.mp hHB hjH hj)

lemma compactLogNormalizer_local (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n))
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (H : Finset (Coordinate n)) :
    WilsonLocalResponse.DependsOn Hᶜ (compactLogNormalizer n β c u w₀ hr hrπ H) := by
  have := closedBallProbability_probability (E := Vector) hr
  intro b b' hb
  exact congrArg Real.log (average_local (closedBallProbability (E := Vector) r) Hᶜ
    (compactWeight n β c u w₀ hr hrπ) b b' hb)

lemma continuous_compactLogNormalizer (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n))
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (H : Finset (Coordinate n)) :
    Continuous (compactLogNormalizer n β c u w₀ hr hrπ H) := by
  have := closedBallProbability_probability (E := Vector) hr
  exact (average (closedBallProbability (E := Vector) r) Hᶜ (compactWeight n β c u w₀ hr hrπ)).continuous.log
    (fun b => (average_pos _ _ _ (compactWeight_pos n β c u w₀ hr hrπ) b).ne')

def heldNormalizerAnchor (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n))
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (T : Finset (Coordinate n)) (j : Coordinate n)
    (b : CompactField n r) : ℝ :=
  compactLogNormalizer n β c u w₀ hr hrπ (insert j T)ᶜ b-compactLogNormalizer n β c u w₀ hr hrπ Tᶜ b

lemma heldNormalizerAnchor_local (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n))
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (T : Finset (Coordinate n)) (j : Coordinate n) :
    WilsonLocalResponse.DependsOn (insert j T) (heldNormalizerAnchor n β c u w₀ hr hrπ T j) := by
  intro b b' hb
  have h1 := compactLogNormalizer_local n β c u w₀ hr hrπ (insert j T)ᶜ b b'
  have h2 := compactLogNormalizer_local n β c u w₀ hr hrπ Tᶜ b b'
  simp only [compl_compl] at h1 h2
  unfold heldNormalizerAnchor
  rw [h1 hb,h2 (fun l hl => hb l (Finset.mem_insert_of_mem hl))]

/-- Core coordinates are fixed to zero before the normalizer is formed. -/
def maskedNormalizerAnchor (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n))
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C T : Finset (Coordinate n)) (j : Coordinate n)
    (b : CompactField n r) : ℝ :=
  heldNormalizerAnchor n β c u w₀ hr hrπ (C∪T) j (pin C (fun _ => compactZero hr.le) b)

/-- The held-core baseline is independent of all relative fields after forced
clipping. Its dependence on the retained background is preserved. -/
theorem compactLogNormalizer_forcedCore_baseline (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n))
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C : Finset (Coordinate n)) (b : CompactField n r) :
    compactLogNormalizer n β c u w₀ hr hrπ Cᶜ (pin C (fun _ => compactZero hr.le) b)=
      compactLogNormalizer n β c u w₀ hr hrπ Cᶜ (fun _ => compactZero hr.le) := by
  apply compactLogNormalizer_local
  intro l hl
  simp only [compl_compl] at hl
  simp [pin,hl]

/-- A fixed clipped core creates no hidden dependence on distant relative
fields: only the varying held coordinates and the anchor remain. -/
lemma maskedNormalizerAnchor_local (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n))
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C T : Finset (Coordinate n)) (j : Coordinate n) :
    WilsonLocalResponse.DependsOn (insert j T) (maskedNormalizerAnchor n β c u w₀ hr hrπ C T j) := by
  intro b b' hb
  apply heldNormalizerAnchor_local
  intro l hl
  by_cases hC : l∈C
  · simp [pin,hC]
  · have hT : l∈insert j T := by
      rcases Finset.mem_insert.mp hl with he|he
      · exact Finset.mem_insert.mpr (Or.inl he)
      · exact Finset.mem_insert_of_mem ((Finset.mem_union.mp he).resolve_left hC)
    simpa only [pin,hC,↓reduceIte] using hb l hT

open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.ConditionalMoments
open Mettapedia.ProbabilityTheory.FiniteWitnesses
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap
open Spatial

def boundaryPatchCoefficient : ℝ := boundaryPartitionCoefficient*exponentialVolumeBound 4 boundaryRate
lemma boundaryPatchCoefficient_pos : 0<boundaryPatchCoefficient := by
  have h : 0<1-Real.exp (-(boundaryRate/4)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [boundaryRate_pos]))
  unfold boundaryPatchCoefficient exponentialVolumeBound
  norm_num only [Nat.cast_ofNat]
  positivity [boundaryPartitionCoefficient_pos]
def boundaryPatchDecay (R : ℝ) : ℝ := boundaryPatchCoefficient*Real.exp (-boundaryRate*R)
lemma boundaryPatchDecay_pos (R : ℝ) : 0<boundaryPatchDecay R := mul_pos boundaryPatchCoefficient_pos (Real.exp_pos _)

lemma sum_boundary_coefficient_le (n : ℕ) (j : Coordinate n)
    (B : Finset (Coordinate n)) (R : ℝ) (hR : ∀k∈B,R≤dist (coordinatePosition n j) (coordinatePosition n k)) :
    (∑k∈B,boundaryPartitionCoefficient*
      Real.exp (-covarianceRate*dist (coordinatePosition n j) (coordinatePosition n k)))≤boundaryPatchDecay R := by
  let C := boundaryPartitionCoefficient
  have hC : 0≤C := boundaryPartitionCoefficient_pos.le
  have he (k : Coordinate n) (hk : k∈B) :
      Real.exp (-covarianceRate*dist (coordinatePosition n j) (coordinatePosition n k))≤
        Real.exp (-boundaryRate*R)*Real.exp (-boundaryRate*dist (coordinatePosition n j) (coordinatePosition n k)) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (hR k hk) boundaryRate_pos.le
    dsimp only [boundaryRate] at h ⊢
    linarith
  calc
    _ ≤∑k∈B,C*(Real.exp (-boundaryRate*R)*Real.exp (-boundaryRate*dist (coordinatePosition n j) (coordinatePosition n k))) :=
      Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (he k hk) hC)
    _ = (C*Real.exp (-boundaryRate*R))*(∑k∈B,Real.exp (-boundaryRate*dist (coordinatePosition n j) (coordinatePosition n k))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ ≤ (C*Real.exp (-boundaryRate*R))*exponentialVolumeBound 4 boundaryRate := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => (Real.exp_pos _).le)).trans
        (sum_exp_coordinate_dist_le n boundaryRate_pos j)
    _ =_ := by unfold boundaryPatchDecay boundaryPatchCoefficient;dsimp only [C];ring



end Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField.TwoScale


end
