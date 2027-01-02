import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRootedHistory

/-!
# Actual coupled-history Haar tangent and the flat entropy sign test

For each fixed finite volume and depth, every flat retained field has a
positive finite tangent partition. Its action is half the genuine joint
Hessian in the exact independent parent-relative Haar coordinates.
All parent-child couplings and every actual normalizer are retained.

The exact generated free energy converges to minus the logarithm of the
ratio of tangent partitions. Hence eventual nonnegative flat free energy
requires the tangent partition at that field to be at most the identity
partition. No such sign is assumed or proved here. The dictionary with a
separately computed determinant, and volume-uniform finite-temperature
error bounds, remain separate analytic obligations.

The positive tangent coercivity coefficient is explicit at each finite
depth and precedes volume and flat holonomy. Its depth dependence is kept.
No uniform convergence rate in volume or depth is asserted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarHistory
open SU2WilsonAveragedEntropy SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedNormalizer StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedPaths SU2WilsonAveragedClassical SU2WilsonAveragedKernel
open SU2WilsonAveragedBlock SU2WilsonAveragedLaplace

/-! ## Coupled chart and genuine tangent at arbitrary finite depth -/

local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q:=by simpa only [star_trivial] using Quaternion.star_smul r q

abbrev HistoryTangent (n j : ℕ):=NoiseIndex n j → Vector

def historyChart (n j : ℕ) (V : Field n) (A : HistoryTangent n j) : History n j:=
  historyRootMap n j V (fun i=>expChart (A i))

lemma historyChart_zero (n j : ℕ) (V : Field n) : historyChart n j V 0=historyRootMap n j V 1 := by
  unfold historyChart
  congr 1
  funext i
  simp only [Pi.zero_apply,expChart_zero,Pi.one_apply]

lemma historyPenalty_one (n : ℕ) : ∀j (V : Field n),
    historyPenalty n j (V,historyRootMap n j V 1)=0 := by
  intro j
  induction j with
  | zero=>
    intro V
    change softPenalty V (rootedSection n V 1)=0
    rw [rootedSection_one,softPenalty_referenceLift]
  | succ j ih=>
    intro V
    change softPenalty (finestField n j (historyRootMap n j V 1))
      (rootedSection (scaleIndex n (j+1)) (finestField n j (historyRootMap n j V 1)) 1)+
        historyPenalty n j (V,historyRootMap n j V 1)=0
    rw [rootedSection_one,softPenalty_referenceLift,ih,add_zero]

lemma finest_action_one (n : ℕ) : ∀j (V : Field n),
    SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1))
      (finestField n j (historyRootMap n j V 1))=
      (4:ℝ)^(j+1)*SU2WilsonAssembly.ScaleTwo.totalAction n V := by
  intro j
  induction j with
  | zero=>
    intro V
    change SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (rootedSection n V 1)=_
    rw [rootedSection_one,SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift]
    norm_num
  | succ j ih=>
    intro V
    change SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex (scaleIndex n (j+1)))
      (rootedSection (scaleIndex n (j+1)) (finestField n j (historyRootMap n j V 1)) 1)=_
    rw [rootedSection_one,SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift,ih,pow_succ]
    ring

lemma historyAction_one (n j : ℕ) (α : ℝ) (V : Field n) :
    historyAction n j α (V,historyRootMap n j V 1)=
      (4:ℝ)^(j+1)*SU2WilsonAssembly.ScaleTwo.totalAction n V := by
  change SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1))
    (finestField n j (historyRootMap n j V 1))+α*historyPenalty n j (V,historyRootMap n j V 1)=_
  rw [finest_action_one,historyPenalty_one,mul_zero,add_zero]

section SmoothComponents
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma contDiff_quaternion_section {n : ℕ} (B : X → Field n) (u : X → RootConfig n)
    (hB : ∀e,ContDiff ℝ ω (fun A=>quaternion (B A e)))
    (hu : ∀i,ContDiff ℝ ω (fun A=>quaternion (u A i))) (e : Link 4 (doubleIndex n)) :
    ContDiff ℝ ω (fun A=>quaternion (rootedSection n (B A) (u A) e)) := by
  have hR (i : SU2WilsonAssembly.ScaleTwo.TreeGauge.CoTreeLink n) :
      ContDiff ℝ ω (fun A=>quaternion (SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n (B A) i)) := by
    dsimp only [SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField,referenceLift]
    split_ifs
    · exact hB _
    · exact contDiff_const
  obtain ⟨s,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  rcases s with (i|i)|j
  · simp only [rootedSection,blockIndexEquiv_first,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_first,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,Pi.one_apply]
    exact contDiff_const
  · simp only [rootedSection,blockIndexEquiv_second,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_second,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,Pi.one_apply,inv_one,one_mul,Pi.mul_apply,
      quaternion_mul]
    exact (hu (.inl i)).mul (hB i)
  · simp only [rootedSection,blockIndexEquiv_unused,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_unused]
    by_cases hj : IsTree j.val
    · simp only [SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_tree n (1,1) _ j hj,Pi.one_apply]
      exact contDiff_const
    · simp only [SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_cotree n (1,1) _ j hj,Pi.mul_apply,
        quaternion_mul]
      exact (hu (.inr ⟨j,hj⟩)).mul (hR ⟨j,hj⟩)

lemma contDiff_action_components {n : ℕ} (U : X → Field n)
    (hU : ∀e,ContDiff ℝ ω (fun A=>quaternion (U A e))) :
    ContDiff ℝ ω (fun A=>SU2WilsonAssembly.ScaleTwo.totalAction n (U A)) := by
  simp only [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  apply ContDiff.sum
  intro p _
  have hh : ContDiff ℝ ω (fun A=>quaternion (holonomy (fun i=>U A (linkAt p i)))) := by
    have h0:=hU (linkAt p 0)
    have h1:=hU (linkAt p 1)
    have h2 : ContDiff ℝ ω (fun A : X=>star (quaternion (U A (linkAt p 2)))):=
      (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (hU (linkAt p 2))
    have h3 : ContDiff ℝ ω (fun A : X=>star (quaternion (U A (linkAt p 3)))):=
      (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (hU (linkAt p 3))
    simpa only [holonomy,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star] using
      ((h0.mul h1).mul h2).mul h3
  simp only [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re]
  exact contDiff_const.sub (realCLM.contDiff.comp hh)

lemma contDiff_mean_section {n : ℕ} (B : X → Field n) (u : X → RootConfig n)
    (hB : ∀e,ContDiff ℝ ω (fun A=>quaternion (B A e)))
    (hu : ∀i,ContDiff ℝ ω (fun A=>quaternion (u A i))) (l : Link 4 n) :
    ContDiff ℝ ω (fun A=>mean (rootedSection n (B A) (u A)) l) := by
  have hg (A : X) : gaugeFix (rootedSection n (B A) (u A))=rootedSection n (B A) (u A):=
    SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField n _ _
  unfold mean
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro ε _
  simp only [path_eq_gaugeFix_pair,hg,quaternion_mul]
  exact (contDiff_quaternion_section B u hB hu _).mul (contDiff_quaternion_section B u hB hu _)

lemma contDiffAt_softPenalty_section {n : ℕ} (B : X → Field n) (u : X → RootConfig n)
    (hB : ∀e,ContDiff ℝ ω (fun A=>quaternion (B A e)))
    (hu : ∀i,ContDiff ℝ ω (fun A=>quaternion (u A i))) (hu0 : u 0=1) :
    ContDiffAt ℝ ω (fun A=>softPenalty (B A) (rootedSection n (B A) (u A))) 0 := by
  have hn (l : Link 4 n) : mean (rootedSection n (B 0) (u 0)) l≠0 := by
    rw [hu0,rootedSection_one,mean_referenceLift]
    exact (norm_ne_zero_iff.mp (by rw [norm_quaternion];norm_num))
  unfold softPenalty pairing
  apply ContDiffAt.sum
  intro l _
  have hm:=contDiff_mean_section B u hB hu l
  exact (hm.contDiffAt.norm ℝ (hn l)).sub (((hB l).inner ℝ hm).contDiffAt)

end SmoothComponents

lemma contDiff_finest_chart (n : ℕ) : ∀j (V : Field n) (e : Link 4 (scaleIndex n (j+1))),
    ContDiff ℝ ω (fun A : HistoryTangent n j=>quaternion (finestField n j (historyChart n j V A) e)) := by
  intro j
  induction j with
  | zero=>intro V e;exact contDiff_quaternion_rootedChart n V e
  | succ j ih=>
    intro V e
    let B (A : HistoryTangent n (j+1)):=finestField n j (historyChart n j V (fun i=>A (.inl i)))
    let u (A : HistoryTangent n (j+1)) : RootConfig (scaleIndex n (j+1)):=fun i=>expChart (A (.inr i))
    have hp : ContDiff ℝ ω (fun A : HistoryTangent n (j+1)=>(fun i : NoiseIndex n j=>A (.inl i))):=by fun_prop
    have hB (l : Link 4 (scaleIndex n (j+1))) : ContDiff ℝ ω (fun A=>quaternion (B A l)):=
      (ih V l).comp hp
    have hu (i : RootIndex (scaleIndex n (j+1))) : ContDiff ℝ ω (fun A=>quaternion (u A i)):=by
      simp only [u,quaternion_expChart]
      exact (contDiff_quaternion_exp.comp imaginaryL.contDiff).comp (contDiff_apply ℝ (fun _ => Vector) ((Sum.inr i) : NoiseIndex n (j+1)))
    exact contDiff_quaternion_section B u hB hu e

lemma contDiffAt_historyPenalty_chart (n : ℕ) : ∀j (V : Field n),
    ContDiffAt ℝ ω (fun A : HistoryTangent n j=>historyPenalty n j (V,historyChart n j V A)) 0 := by
  intro j
  induction j with
  | zero=>
    intro V
    exact contDiffAt_softPenalty_section (fun _ : HistoryTangent n 0=>V) (fun A i=>expChart (A i))
      (fun _=>contDiff_const) (fun i=>by
        simp only [quaternion_expChart]
        exact (contDiff_quaternion_exp.comp imaginaryL.contDiff).comp (contDiff_apply ℝ (fun _ => Vector) i))
      (by funext i;simp only [Pi.zero_apply,expChart_zero,Pi.one_apply])
  | succ j ih=>
    intro V
    let B (A : HistoryTangent n (j+1)):=finestField n j (historyChart n j V (fun i=>A (.inl i)))
    let u (A : HistoryTangent n (j+1)) : RootConfig (scaleIndex n (j+1)):=fun i=>expChart (A (.inr i))
    have hp : ContDiff ℝ ω (fun A : HistoryTangent n (j+1)=>(fun i : NoiseIndex n j=>A (.inl i))):=by fun_prop
    have hB (l : Link 4 (scaleIndex n (j+1))) : ContDiff ℝ ω (fun A=>quaternion (B A l)):=
      (contDiff_finest_chart n j V l).comp hp
    have hu (i : RootIndex (scaleIndex n (j+1))) : ContDiff ℝ ω (fun A=>quaternion (u A i)):=by
      simp only [u,quaternion_expChart]
      exact (contDiff_quaternion_exp.comp imaginaryL.contDiff).comp (contDiff_apply ℝ (fun _ => Vector) ((Sum.inr i) : NoiseIndex n (j+1)))
    have hnew:=contDiffAt_softPenalty_section B u hB hu
      (by funext i;simp only [u,Pi.zero_apply,expChart_zero,Pi.one_apply])
    have hprev:= (ih V).comp (0:HistoryTangent n (j+1)) hp.contDiffAt
    exact hnew.add hprev



@[fun_prop] lemma continuous_historyChart (n j : ℕ) (V : Field n) : Continuous (historyChart n j V) := by
  exact (continuous_historyRootMap n j).comp (continuous_const.prodMk
    (continuous_pi (fun i=>continuous_expChart.comp (continuous_apply i))))

def chartHistoryAction (n j : ℕ) (α : ℝ) (V : Field n) (A : HistoryTangent n j) : ℝ:=
  historyAction n j α (V,historyChart n j V A)

lemma contDiffAt_chartHistoryAction (n j : ℕ) (α : ℝ) (V : Field n) :
    ContDiffAt ℝ ω (chartHistoryAction n j α V) 0 := by
  exact (contDiff_action_components (fun A=>finestField n j (historyChart n j V A))
    (contDiff_finest_chart n j V)).contDiffAt.add
      (contDiffAt_const.mul (contDiffAt_historyPenalty_chart n j V))

lemma chartHistoryAction_zero (n j : ℕ) (α : ℝ) (V : Field n) :
    chartHistoryAction n j α V 0=(4:ℝ)^(j+1)*SU2WilsonAssembly.ScaleTwo.totalAction n V := by
  unfold chartHistoryAction
  rw [historyChart_zero,historyAction_one]

def historyTangentAction (n j : ℕ) (α : ℝ) (V : Field n) (A : HistoryTangent n j) : ℝ:=
  deriv (deriv (fun t : ℝ=>chartHistoryAction n j α V (t • A))) 0/2

lemma tendsto_historyClassical_tangent {α : ℝ} (hα : 0<α) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : HistoryTangent n j) :
    Tendsto (fun t : ℝ=>(t^2)⁻¹*chartHistoryAction n j α V (t • A)) (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (historyTangentAction n j α V A)) := by
  have hf : ContDiffAt ℝ 2 (chartHistoryAction n j α V) (0:HistoryTangent n j):=
    (contDiffAt_chartHistoryAction n j α V).of_le (by simp)
  have hg : ContDiffAt ℝ 2 (fun t : ℝ=>t • A) 0:=by fun_prop
  have hf' : ContDiffAt ℝ 2 (chartHistoryAction n j α V) ((fun t : ℝ=>t • A) 0):=by
    simpa only [zero_smul] using hf
  have hc:=hf'.comp 0 hg
  have h0 : chartHistoryAction n j α V 0=0:=by rw [chartHistoryAction_zero,hV,mul_zero]
  have hmin : IsLocalMin (fun t : ℝ=>chartHistoryAction n j α V (t • A)) 0 := by
    change ∀ᶠt : ℝ in 𝓝 (0:ℝ),chartHistoryAction n j α V ((0:ℝ) • A)≤chartHistoryAction n j α V (t • A)
    filter_upwards [] with t
    rw [zero_smul,h0]
    exact historyAction_nonneg n j hα.le _
  exact SU2HaarLaplace.tendsto_div_sq_of_contDiffAt hc
    (by simpa only [zero_smul] using h0) hmin.deriv_eq_zero

lemma continuous_historyCurvatureSum (n : ℕ) : ∀j,Continuous (historyCurvatureSum n j) := by
  intro j
  induction j with
  | zero=>exact (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)).continuous
  | succ j ih=>
    exact ((SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+2))).continuous.comp continuous_fst).add (ih.comp continuous_snd)

lemma historyCurvatureSum_nonneg (n : ℕ) : ∀j (h : History n j),0≤historyCurvatureSum n j h := by
  intro j
  induction j with
  | zero=>intro h;exact SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ h
  | succ j ih=>intro h;exact add_nonneg (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ h.1) (ih h.2)

lemma historyCurvatureSum_one_zero (n : ℕ) : ∀j (V : Field n),
    SU2WilsonAssembly.ScaleTwo.totalAction n V=0 → historyCurvatureSum n j (historyRootMap n j V 1)=0 := by
  intro j
  induction j with
  | zero=>
    intro V hV
    change SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (rootedSection n V 1)=0
    rw [rootedSection_one,SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift,hV,mul_zero]
  | succ j ih=>
    intro V hV
    change SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+2))
      (finestField n (j+1) (historyRootMap n (j+1) V 1))+
        historyCurvatureSum n j (historyRootMap n j V 1)=0
    rw [finest_action_one,hV,mul_zero,ih V hV,add_zero]

lemma wellCentered_of_historyCurvatureSum_le (n : ℕ) : ∀j (h : History n j),
    historyCurvatureSum n j h≤(1/2048:ℝ) → WellCentered n j h := by
  intro j
  induction j with
  | zero=>intro h hh;exact norm_mean_ge_half_of_action_le h hh
  | succ j ih=>
    intro h hh
    have h0:=SU2WilsonAssembly.ScaleTwo.totalAction_nonneg (doubleIndex (scaleIndex n (j+1))) h.1
    have h1:=historyCurvatureSum_nonneg n j h.2
    change SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex (scaleIndex n (j+1))) h.1+historyCurvatureSum n j h.2≤_ at hh
    exact ⟨norm_mean_ge_half_of_action_le h.1 (by linarith only [hh,h1]),ih h.2 (by linarith only [hh,h0])⟩

lemma tendsto_historyNormalizer_tangent {α : ℝ} (hα : 0≤α) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : HistoryTangent n j) :
    Tendsto (fun t : ℝ=>rootedHistoryCost n j ((t^2)⁻¹) α V (fun i=>expChart (t • A i))-
      (t^2)⁻¹*chartHistoryAction n j α V (t • A)) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (0:ℝ)) := by
  have hs : Tendsto (fun t : ℝ=>t • A) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (0:HistoryTangent n j)):=by
    simpa only [zero_smul,id_eq] using
      ((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 (0:ℝ)) (𝓝 0)).smul
        (tendsto_const_nhds : Tendsto (fun _ : ℝ=>A) (𝓝 0) (𝓝 A))).mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun t : ℝ=>historyCurvatureSum n j (historyChart n j V (t • A)))
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 (0:ℝ)) := by
    have h:=((continuous_historyCurvatureSum n j).comp (continuous_historyChart n j V)).continuousAt.tendsto.comp hs
    simpa only [historyChart_zero,historyCurvatureSum_one_zero n j V hV,Function.comp_def] using h
  have he : ∀ᶠt : ℝ in 𝓝[Ioi (0:ℝ)] 0,
      0≤rootedHistoryCost n j ((t^2)⁻¹) α V (fun i=>expChart (t • A i))-
        (t^2)⁻¹*chartHistoryAction n j α V (t • A) ∧
      rootedHistoryCost n j ((t^2)⁻¹) α V (fun i=>expChart (t • A i))-
        (t^2)⁻¹*chartHistoryAction n j α V (t • A)≤16384*historyCurvatureSum n j (historyChart n j V (t • A)) := by
    filter_upwards [hc.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2048))] with t ht
    exact historyCost_error n (mul_nonneg hα (inv_nonneg.mpr (sq_nonneg t))) j V
      (historyChart n j V (t • A)) (wellCentered_of_historyCurvatureSum_le n j _ ht.le)
  exact squeeze_zero' (he.mono (fun _ h=>h.1)) (he.mono (fun _ h=>h.2))
    (by simpa only [mul_zero] using hc.const_mul 16384)

lemma tendsto_rootedHistoryCost_tangent {α : ℝ} (hα : 0<α) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : HistoryTangent n j) :
    Tendsto (fun t : ℝ=>rootedHistoryCost n j ((t^2)⁻¹) α V (fun i=>expChart (t • A i)))
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 (historyTangentAction n j α V A)) := by
  have h:=(tendsto_historyClassical_tangent hα n j V hV A).add (tendsto_historyNormalizer_tangent hα.le n j V hV A)
  simpa only [add_zero,add_sub_cancel] using h

lemma historyTangentAction_eq_hessian (n j : ℕ) (α : ℝ) (V : Field n) (A : HistoryTangent n j) :
    historyTangentAction n j α V A=(1/2:ℝ)*(iteratedFDeriv ℝ 2 (chartHistoryAction n j α V) 0) (fun _ : Fin 2=>A) := by
  unfold historyTangentAction
  rw [SU2HaarLaplace.deriv2_ray_eq_hessian
    ((contDiffAt_chartHistoryAction n j α V).of_le (by simp)) A]
  ring

@[fun_prop] lemma continuous_historyTangentAction (n j : ℕ) (α : ℝ) (V : Field n) :
    Continuous (historyTangentAction n j α V) := by
  have he : historyTangentAction n j α V=(fun A : HistoryTangent n j=>
      (1/2:ℝ)*(iteratedFDeriv ℝ 2 (chartHistoryAction n j α V) 0) (fun _ : Fin 2=>A)):=
    funext (fun A=>historyTangentAction_eq_hessian n j α V A)
  rw [he]
  exact continuous_const.mul ((iteratedFDeriv ℝ 2 (chartHistoryAction n j α V) 0).cont.comp
    (continuous_pi (fun _=>continuous_id)))



/-- Coercivity of the genuine coupled-history Hessian; the explicit rate depends on depth. -/
theorem historyTangentAction_lower {α : ℝ} (hα : 0<α) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : HistoryTangent n j) :
    (2*noiseCoercivity α j/Real.pi^2)*SU2HaarLaplace.coordinateMass A≤historyTangentAction n j α V A := by
  let C : ℝ:=(65536+32/α)*(curvatureAmplification α j+1)
  have hC : 0<C:=by
    have hR:=curvatureAmplification_pos hα j
    dsimp only [C]
    positivity
  have hl : ∀ᶠt : ℝ in 𝓝[Ioi (0:ℝ)] 0,
      (2*noiseCoercivity α j/Real.pi^2)*SU2HaarLaplace.coordinateMass A≤
        (t^2)⁻¹*chartHistoryAction n j α V (t • A) := by
    filter_upwards [self_mem_nhdsWithin,
      (SU2HaarLaplace.logDomain_smul_eventually A).filter_mono nhdsWithin_le_nhds] with t ht hdom
    change 0<t at ht
    have he:=SU2HaarLaplace.coordinatePotential_expChart_lower hdom
    rw [SU2HaarLaplace.coordinateMass_smul] at he
    have hd:=noisePotential_le_historyAction hα n j V (fun i=>expChart ((t • A) i))
    have h : (2/Real.pi^2)*(t^2*SU2HaarLaplace.coordinateMass A)≤
        C*chartHistoryAction n j α V (t • A):=he.trans hd
    have hp:=mul_le_mul_of_nonneg_left h
      (div_nonneg (inv_nonneg.mpr (sq_nonneg t)) hC.le)
    have h0 : ((t^2)⁻¹/C)*((2/Real.pi^2)*(t^2*SU2HaarLaplace.coordinateMass A))=
        (2*noiseCoercivity α j/Real.pi^2)*SU2HaarLaplace.coordinateMass A := by
      unfold noiseCoercivity C
      field_simp [ne_of_gt ht,ne_of_gt hC,Real.pi_ne_zero]
    have h1 : ((t^2)⁻¹/C)*(C*chartHistoryAction n j α V (t • A))=
        (t^2)⁻¹*chartHistoryAction n j α V (t • A) := by
      field_simp [ne_of_gt hC]
    rwa [h0,h1] at hp
  exact ge_of_tendsto (tendsto_historyClassical_tangent hα n j V hV A) hl

lemma integrable_historyTangent_density {α : ℝ} (hα : 0<α) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    Integrable (fun A : HistoryTangent n j=>Real.exp (-historyTangentAction n j α V A)) := by
  have hc : 0<2*noiseCoercivity α j/Real.pi^2:=by
    have h:=noiseCoercivity_pos hα j
    positivity
  have hi:=SU2HaarLaplace.integrable_coordinate_gaussian (ι:=NoiseIndex n j) hc
  apply hi.mono' ((continuous_historyTangentAction n j α V).neg.rexp.aestronglyMeasurable)
  exact ae_of_all _ (fun A=>by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by
      simpa only [neg_mul,Pi.neg_apply] using (neg_le_neg (historyTangentAction_lower hα n j V hV A))))

def historyTangentPartition (n j : ℕ) (α : ℝ) (V : Field n) : ℝ:=
  ∫A : HistoryTangent n j,Real.exp (-historyTangentAction n j α V A)

lemma historyTangentPartition_pos {α : ℝ} (hα : 0<α) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) : 0<historyTangentPartition n j α V :=
  integral_exp_pos (integrable_historyTangent_density hα n j V hV)

/-- Fixed finite geometry and depth. The full joint Hessian retains all coupled Schur factors. -/
theorem tendsto_relativeDensity_history_flat_scaled {α : ℝ} (hα : 0<α) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    Tendsto (fun t : ℝ=>(t^Module.finrank ℝ (HistoryTangent n j))⁻¹*relativeDensity n j ((t^2)⁻¹) α V)
      (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (productJacobian (0:HistoryTangent n j)*historyTangentPartition n j α V)) := by
  have h:=SU2HaarLaplace.tendsto_scaled_integral (fun β=>rootedHistoryWeight n j β α V)
    (noiseCoercivity_pos hα j) (fun β hβ u=>rootedHistoryWeight_potential_bound hα hβ n j V u)
    (historyTangentAction n j α V) (fun A=>(tendsto_rootedHistoryCost_tangent hα n j V hV A).neg.rexp)
  simpa only [relativeDensity_eq_rootedHistoryIntegral,historyTangentPartition] using h

/-- Exact finite-depth flat entropy ratio. No volume-uniform convergence rate or sign is assumed. -/
theorem tendsto_generatedFreeEnergy_history_flat {α : ℝ} (hα : 0<α) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    Tendsto (fun t : ℝ=>generatedFreeEnergy n j ((t^2)⁻¹) α V)
      (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (-Real.log (historyTangentPartition n j α V/historyTangentPartition n j α 1))) := by
  have h1 : SU2WilsonAssembly.ScaleTwo.totalAction n (1:Field n)=0:=SU2WilsonAveragedLimit.action_one n
  have hZV:=historyTangentPartition_pos hα n j V hV
  have hZ1:=historyTangentPartition_pos hα n j (1:Field n) h1
  have hJ : 0<productJacobian (0:HistoryTangent n j):=productJacobian_pos (by
    intro i _
    simpa only [Pi.zero_apply,Metric.mem_ball,dist_self] using Real.pi_pos)
  have hv:=tendsto_relativeDensity_history_flat_scaled hα n j V hV
  have hi:=tendsto_relativeDensity_history_flat_scaled hα n j (1:Field n) h1
  have hr:=hv.div hi (mul_pos hJ hZ1).ne'
  rw [mul_div_mul_left _ _ hJ.ne'] at hr
  have hR : Tendsto (fun t : ℝ=>relativeDensity n j ((t^2)⁻¹) α V/relativeDensity n j ((t^2)⁻¹) α 1)
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 (historyTangentPartition n j α V/historyTangentPartition n j α 1)) := by
    apply hr.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
    exact mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero _ ht.ne'))
  exact (hR.log (div_pos hZV hZ1).ne').neg

/-- Necessary sign condition on the actual coupled-history tangent, at every fixed depth. -/
theorem historyTangentPartition_le_of_eventual_nonnegative {α : ℝ} (hα : 0<α) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (hG : ∀ᶠβ : ℝ in atTop,0≤generatedFreeEnergy n j β α V) :
    historyTangentPartition n j α V≤historyTangentPartition n j α 1 := by
  have hβ : Tendsto (fun t : ℝ=>(t^2)⁻¹) (𝓝[Ioi (0:ℝ)] 0) atTop := by
    simpa only [Function.comp_def,inv_pow] using
      (tendsto_pow_atTop (α:=ℝ) (by decide : (2:ℕ)≠0)).comp tendsto_inv_nhdsGT_zero
  have hl:=ge_of_tendsto (tendsto_generatedFreeEnergy_history_flat hα n j V hV) (hβ.eventually hG)
  have hZV:=historyTangentPartition_pos hα n j V hV
  have hZ1:=historyTangentPartition_pos hα n j (1:Field n) (SU2WilsonAveragedLimit.action_one n)
  have he:=Real.exp_le_exp.mpr (show Real.log (historyTangentPartition n j α V/historyTangentPartition n j α 1)≤0 by linarith only [hl])
  rw [Real.exp_log (div_pos hZV hZ1),Real.exp_zero] at he
  simpa only [one_mul] using (div_le_iff₀ hZ1).mp he

/-- A reversed exact tangent comparison would reject an eventual nonnegative flat-field bound. -/
theorem frequently_negative_of_historyTangentPartition_lt {α : ℝ} (hα : 0<α) (n j : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (hZ : historyTangentPartition n j α 1<historyTangentPartition n j α V) :
    ∃ᶠβ : ℝ in atTop,generatedFreeEnergy n j β α V<0 := by
  by_contra h
  have hG : ∀ᶠβ : ℝ in atTop,0≤generatedFreeEnergy n j β α V := by
    simpa only [not_lt] using Filter.not_frequently.mp h
  exact not_lt_of_ge (historyTangentPartition_le_of_eventual_nonnegative hα n j V hV hG) hZ

/-- The general construction specializes to the original one-step tangent. -/
lemma historyTangentAction_zero (n : ℕ) (α : ℝ) (V : Field n) (A : SU2WilsonAveragedRooted.Tangent n) :
    historyTangentAction n 0 α V A=SU2WilsonAveragedRooted.tangentAction n α V A := by
  rfl

lemma historyTangentPartition_zero (n : ℕ) (α : ℝ) (V : Field n) :
    historyTangentPartition n 0 α V=SU2WilsonAveragedRooted.tangentPartition n α V := by
  rfl

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarHistory
