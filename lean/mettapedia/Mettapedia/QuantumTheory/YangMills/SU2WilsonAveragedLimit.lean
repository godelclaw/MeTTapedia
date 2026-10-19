import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLaplace
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedGauge
import Mathlib.Topology.Order.Compact
/-!
# The zero-temperature variational limit of the actual averaged Wilson chain

At each fixed finite volume and positive depth, the beta-normalized generated
free energy converges to the attained minimum of the actual nonlinear history
action. Every intermediate soft mismatch and the true kernel normalizers are
retained. The identity-reference minimum is zero, and the classical minimum
inherits the exact gauge symmetry of the generated measure.

The coupling thresholds in this pointwise limit may depend on volume, depth
and the retained field. It supplies neither a uniform classical comparison
nor the finite-temperature Haar entropy prefactor. Those remain separate
obligations for an all-depth, volume-uniform nonlinear barrier.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Filter Set Finset
open scoped Classical Topology Quaternion
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLimit
open WilsonDyadicGeometry SU2WilsonAveragedBlock SU2WilsonAveragedLaplace
open StrongCouplingCrossing SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedPaths

/-- The identity field at every integrated scale. -/
def unitHistory (n : ℕ) : (j : ℕ) → History n j
  | 0 => (1 : Field (doubleIndex n))
  | j+1 => ((1 : Field (scaleIndex n (j+2))),unitHistory n j)


lemma finestField_unitHistory (n : ℕ) : ∀ j, finestField n j (unitHistory n j)=1 := by
  intro j
  cases j <;> rfl

lemma mean_one {n : ℕ} (l : Link 4 n) : mean (1 : Field (doubleIndex n)) l=(1:ℍ) := by
  simp only [mean,path,connector,SU2WilsonAveragedLinearization.walk_one,
    Pi.one_apply,mul_one,inv_one,quaternion_one,sum_const,card_univ,nsmul_eq_mul]
  norm_num [MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin]
  ext <;> norm_num [QuaternionAlgebra.re_ofNat,QuaternionAlgebra.imI_ofNat,
    QuaternionAlgebra.imJ_ofNat,QuaternionAlgebra.imK_ofNat]

lemma softPenalty_one (n : ℕ) :
    SU2WilsonAveragedClassical.softPenalty (1 : Field n) (1 : Field (doubleIndex n))=0 := by
  simp [SU2WilsonAveragedClassical.softPenalty,mean_one,SU2WilsonAveragedClassical.pairing_one,quaternion_one]

lemma action_one (n : ℕ) : SU2WilsonAssembly.ScaleTwo.totalAction n (1 : Field n)=0 := by
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  simp [holonomy,SU2WilsonAssembly.Periodic.potential_one]

lemma historyPenalty_unitHistory (n : ℕ) : ∀ j, historyPenalty n j (1,unitHistory n j)=0 := by
  intro j
  induction j with
  | zero => exact softPenalty_one n
  | succ j ih =>
    simp only [historyPenalty,unitHistory,ContinuousMap.coe_mk,finestField_unitHistory,ih,
      softPenalty_one,add_zero]

lemma historyAction_unitHistory (n j : ℕ) (α : ℝ) :
    historyAction n j α (1,unitHistory n j)=0 := by
  simp only [historyAction,ContinuousMap.coe_mk,finestField_unitHistory,
    historyPenalty_unitHistory,action_one,mul_zero,add_zero]

lemma exists_minimizer (n j : ℕ) (α : ℝ) (V : Field n) :
    ∃ h : History n j, ∀ k, historyAction n j α (V,h)≤historyAction n j α (V,k) := by
  obtain ⟨h,_,hh⟩ := isCompact_univ.exists_isMinOn (show (Set.univ : Set (History n j)).Nonempty from ⟨unitHistory n j,Set.mem_univ _⟩)
    (((historyAction n j α).curry V).continuous.continuousOn)
  exact ⟨h,fun k => hh (Set.mem_univ k)⟩

/-- An actual minimizing nonlinear history, whose existence is compactness. -/
def minimizer (n j : ℕ) (α : ℝ) (V : Field n) : History n j :=
  Classical.choose (exists_minimizer n j α V)

/-- The attained minimum, including all soft penalties in the existing chain. -/
def minimumAction (n j : ℕ) (α : ℝ) (V : Field n) : ℝ :=
  historyAction n j α (V,minimizer n j α V)

lemma minimumAction_le (n j : ℕ) (α : ℝ) (V : Field n) (h : History n j) :
    minimumAction n j α V≤historyAction n j α (V,h) :=
  Classical.choose_spec (exists_minimizer n j α V) h

lemma minimumAction_nonneg (n j : ℕ) {α : ℝ} (hα : 0≤α) (V : Field n) :
    0≤minimumAction n j α V := historyAction_nonneg n j hα _


lemma minimumAction_one (n j : ℕ) {α : ℝ} (hα : 0≤α) : minimumAction n j α 1=0 := by
  have hl := minimumAction_nonneg n j hα (1 : Field n)
  have hu := minimumAction_le n j α (1 : Field n) (unitHistory n j)
  rw [historyAction_unitHistory] at hu
  exact le_antisymm hu hl

/-- Negative logarithm relative to the aligned-kernel baseline. -/
def absoluteCost (n j : ℕ) (β α : ℝ) (V : Field n) : ℝ :=
  -Real.log (relativeDensity n j β α V)

lemma absoluteCost_ge (n j : ℕ) {β α : ℝ} (hβ : 0<β) (hα : 0≤α) (V : Field n) :
    minimumAction n j α V≤absoluteCost n j β α V/β := by
  have hi : relativeDensity n j β α V≤Real.exp (-β*minimumAction n j α V) := by
    rw [←integral_exp_neg_historyCost]
    have hm := integral_mono
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun (historyMeasure n j) (by fun_prop :
        Continuous (fun h : History n j => Real.exp (-historyCost n j β α (V,h)))))
      (integrable_const (Real.exp (-β*minimumAction n j α V))) (fun h =>
        Real.exp_le_exp.mpr (by
          have hc := (historyCost_bounds n hβ.le hα j V h).1
          have hmin := mul_le_mul_of_nonneg_left (minimumAction_le n j α V h) hβ.le
          linarith))
    simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using hm
  have hl := Real.log_le_log (relativeDensity_pos n j β α V) hi
  rw [Real.log_exp] at hl
  exact (le_div_iff₀ hβ).mpr (by dsimp only [absoluteCost];nlinarith)

theorem exists_threshold_absoluteCost_le (n j : ℕ) {α : ℝ} (hα : 0≤α)
    (V : Field n) (h : History n j) {ε : ℝ} (hε : 0<ε) :
    ∃ B : ℝ, ∀ β : ℝ, B≤β → 0<β ∧
      absoluteCost n j β α V/β≤historyAction n j α (V,h)+ε := by
  let N : ℝ := linkCount n j
  have hN : 0≤N := Nat.cast_nonneg _
  let δ := ε/(2*(N+1))
  have hδ : 0<δ := div_pos hε (by positivity)
  obtain ⟨B,hB⟩ := WilsonBlockElimination.exists_threshold_neg_log_integral_exp_le
    (historyMeasure n j) ((historyAction n j α).curry V) h (half_pos hε)
  refine ⟨max B (SU2WilsonAveragedClassical.correctionThreshold α δ),?_⟩
  intro β hβ
  obtain ⟨hb,hbound⟩ := hB β ((le_max_left _ _).trans hβ)
  have hc := (SU2WilsonAveragedClassical.kernelCorrection_le_of_threshold hα hδ
    ((le_max_right _ _).trans hβ)).2
  have hNC : N*SU2WilsonAveragedClassical.kernelCorrection (α*β)≤β*ε/2 := by
    have hm := mul_le_mul_of_nonneg_left hc hN
    have he : δ*(2*(N+1))=ε := by dsimp only [δ];field_simp
    have heβ := congrArg (fun r : ℝ => β*r) he
    nlinarith [mul_nonneg hb.le hδ.le]
  let I := ∫ k : History n j,Real.exp (-β*historyAction n j α (V,k)) ∂historyMeasure n j
  have hI : 0<I := WilsonBlockElimination.partition_pos (historyMeasure n j)
    ⟨fun k => Real.exp (-β*historyAction n j α (V,k)),by fun_prop⟩ (fun _ => Real.exp_pos _)
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hI) (relativeDensity_ge_integral n j hb.le hα V)
  rw [Real.log_mul (Real.exp_ne_zero _) hI.ne',Real.log_exp] at hlog
  have hi : -Real.log I≤β*(historyAction n j α (V,h)+ε/2) := by
    have h0 := (div_le_iff₀ hb).mp hbound
    change -Real.log I≤(historyAction n j α (V,h)+ε/2)*β at h0
    nlinarith
  refine ⟨hb,(div_le_iff₀ hb).mpr ?_⟩
  change -Real.log (relativeDensity n j β α V)≤(historyAction n j α (V,h)+ε)*β
  change -(linkCount n j:ℝ)*SU2WilsonAveragedClassical.kernelCorrection (α*β)+Real.log I≤
    Real.log (relativeDensity n j β α V) at hlog
  change (linkCount n j:ℝ)*SU2WilsonAveragedClassical.kernelCorrection (α*β)≤β*ε/2 at hNC
  nlinarith

/-- Fixed finite volume and depth. The limit does not supply a threshold
chosen uniformly in volume or the finite-temperature entropy prefactor. -/
theorem tendsto_absoluteCost_div (n j : ℕ) {α : ℝ} (hα : 0≤α) (V : Field n) :
    Tendsto (fun β : ℝ => absoluteCost n j β α V/β) atTop (𝓝 (minimumAction n j α V)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨B,hB⟩ := exists_threshold_absoluteCost_le n j hα V (minimizer n j α V) (half_pos hε)
  filter_upwards [eventually_ge_atTop B] with β hb
  obtain ⟨hβ,hu⟩ := hB β hb
  have hl := absoluteCost_ge n j hβ hα V
  change absoluteCost n j β α V/β≤minimumAction n j α V+ε/2 at hu
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- Exact leading variational limit of the existing normalized chain,
retaining its identity-reference subtraction. -/
theorem tendsto_generatedFreeEnergy_div (n j : ℕ) {α : ℝ} (hα : 0≤α) (V : Field n) :
    Tendsto (fun β : ℝ => generatedFreeEnergy n j β α V/β) atTop
      (𝓝 (minimumAction n j α V)) := by
  have h := (tendsto_absoluteCost_div n j hα V).sub (tendsto_absoluteCost_div n j hα 1)
  rw [minimumAction_one n j hα,sub_zero] at h
  convert h using 1
  funext β
  rw [←sub_div]
  unfold generatedFreeEnergy absoluteCost
  rw [Real.log_div (relativeDensity_pos n j β α V).ne' (relativeDensity_pos n j β α 1).ne']
  ring

/-- Gauge invariance of the actual generated Wilson free energy, before
any temperature limit is taken. -/
theorem generatedFreeEnergy_gauge (n j : ℕ) (β α : ℝ)
    (g : Site 4 n → SU2) (V : Field n) :
    generatedFreeEnergy n j β α (WilsonDyadicGeometry.gaugeAct g V)=generatedFreeEnergy n j β α V := by
  have h := SU2WilsonAveragedGauge.chain_density_gauge n (α*β) (j+1)
    (wilsonDensity (scaleIndex n j) β)
    (fun gf U => SU2WilsonAssembly.ScaleTwo.fineDensity_gauge (scaleIndex n j) β gf U) g V
  rw [generatedFreeEnergy_eq,generatedFreeEnergy_eq,h]

/-- The attained classical history minimum inherits the actual gauge
symmetry. This includes every generated scale. -/
theorem minimumAction_gauge (n j : ℕ) {α : ℝ} (hα : 0≤α)
    (g : Site 4 n → SU2) (V : Field n) :
    minimumAction n j α (WilsonDyadicGeometry.gaugeAct g V)=minimumAction n j α V := by
  have h := tendsto_generatedFreeEnergy_div n j hα (WilsonDyadicGeometry.gaugeAct g V)
  simp_rw [generatedFreeEnergy_gauge] at h
  exact tendsto_nhds_unique h (tendsto_generatedFreeEnergy_div n j hα V)

lemma minimumAction_pureGauge (n j : ℕ) {α : ℝ} (hα : 0≤α) (g : Site 4 n → SU2) :
    minimumAction n j α (WilsonDyadicGeometry.gaugeAct g 1)=0 := by
  rw [minimumAction_gauge n j hα,minimumAction_one n j hα]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLimit
