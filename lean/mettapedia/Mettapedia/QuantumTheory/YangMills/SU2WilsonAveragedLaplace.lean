import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedClassical
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedChain
/-!
# Classical witnesses for the exact averaged SU(2) chain

Finite histories use their actual product Haar law. Their integrated kernels
are identified with the existing generated densities. Low-temperature
thresholds here may depend on volume and depth; they do not assert the
uniform nonlinear stability estimates.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory
open scoped Classical Topology Quaternion
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLaplace
open WilsonDyadicGeometry SU2WilsonAveragedBlock

def History (n : ℕ) : ℕ → Type
  | 0 => Field (doubleIndex n)
  | j+1 => Field (scaleIndex n (j+2)) × History n j

instance historyTopology (n : ℕ) : (j : ℕ) → TopologicalSpace (History n j)
  | 0 => inferInstanceAs (TopologicalSpace (Field (doubleIndex n)))
  | j+1 => letI := historyTopology n j
           inferInstanceAs (TopologicalSpace (Field (scaleIndex n (j+2)) × History n j))

instance historyMeasurable (n : ℕ) : (j : ℕ) → MeasurableSpace (History n j)
  | 0 => inferInstanceAs (MeasurableSpace (Field (doubleIndex n)))
  | j+1 => letI := historyMeasurable n j
           inferInstanceAs (MeasurableSpace (Field (scaleIndex n (j+2)) × History n j))

instance historyBorel (n : ℕ) : (j : ℕ) → BorelSpace (History n j)
  | 0 => inferInstanceAs (BorelSpace (Field (doubleIndex n)))
  | j+1 => letI := historyBorel n j
           inferInstanceAs (BorelSpace (Field (scaleIndex n (j+2)) × History n j))

instance historyCompact (n : ℕ) : (j : ℕ) → CompactSpace (History n j)
  | 0 => inferInstanceAs (CompactSpace (Field (doubleIndex n)))
  | j+1 => letI := historyCompact n j
           inferInstanceAs (CompactSpace (Field (scaleIndex n (j+2)) × History n j))

def historyMeasure (n : ℕ) : (j : ℕ) → Measure (History n j)
  | 0 => (volume : Measure (Field (doubleIndex n)))
  | j+1 => (volume : Measure (Field (scaleIndex n (j+2)))).prod (historyMeasure n j)

instance historyProbability (n : ℕ) : (j : ℕ) → IsProbabilityMeasure (historyMeasure n j)
  | 0 => inferInstanceAs (IsProbabilityMeasure (volume : Measure (Field (doubleIndex n))))
  | j+1 => letI := historyProbability n j
           inferInstanceAs (IsProbabilityMeasure ((volume : Measure (Field (scaleIndex n (j+2)))).prod (historyMeasure n j)))

instance historyOpenPos (n : ℕ) : (j : ℕ) → Measure.IsOpenPosMeasure (historyMeasure n j)
  | 0 => inferInstanceAs (Measure.IsOpenPosMeasure (volume : Measure (Field (doubleIndex n))))
  | j+1 => letI := historyOpenPos n j
           inferInstanceAs (Measure.IsOpenPosMeasure ((volume : Measure (Field (scaleIndex n (j+2)))).prod (historyMeasure n j)))

def finestField (n : ℕ) : (j : ℕ) → History n j → Field (scaleIndex n (j+1))
  | 0,U => U
  | _+1,U => U.1

@[fun_prop] lemma continuous_finestField (n j : ℕ) : Continuous (finestField n j) := by
  cases j with
  | zero => exact continuous_id
  | succ j => exact continuous_fst

/-- Product of the actual normalized kernels along a finite history. -/
def historyKernel (n : ℕ) (s : ℝ) : (j : ℕ) → C(Field n × History n j,ℝ)
  | 0 => density n s
  | j+1 => ⟨fun p => density (scaleIndex n (j+1)) s (finestField n j p.2.2,p.2.1)*
      historyKernel n s j (p.1,p.2.2),by
        exact ((density (scaleIndex n (j+1)) s).continuous.comp
          (((continuous_finestField n j).comp continuous_snd.snd).prodMk continuous_snd.fst)).mul
          ((historyKernel n s j).continuous.comp (continuous_fst.prodMk continuous_snd.snd))⟩

lemma historyKernel_pos (n : ℕ) (s : ℝ) : ∀ j (p : Field n × History n j),
    0<historyKernel n s j p := by
  intro j
  induction j with
  | zero => exact density_pos n s
  | succ j ih => intro p; exact mul_pos (density_pos _ _ _) (ih _)

/-- Exact Fubini identification with the existing generated density. -/
theorem integral_historyKernel (n : ℕ) (s : ℝ) : ∀ j
    (W : C(Field (scaleIndex n (j+1)),ℝ)) (V : Field n),
    (∫ h : History n j, W (finestField n j h)*historyKernel n s j (V,h) ∂historyMeasure n j) =
      SU2WilsonAveragedChain.density n s (j+1) W V := by
  intro j
  induction j with
  | zero => intro W V; rfl
  | succ j ih =>
    intro W V
    have hc : Continuous (fun p : Field (scaleIndex n (j+2)) × History n j =>
        W p.1*(density (scaleIndex n (j+1)) s (finestField n j p.2,p.1)*historyKernel n s j (V,p.2))) := by
      exact (W.continuous.comp continuous_fst).mul
        (((density (scaleIndex n (j+1)) s).continuous.comp
          (((continuous_finestField n j).comp continuous_snd).prodMk continuous_fst)).mul
          ((historyKernel n s j).continuous.comp (continuous_const.prodMk continuous_snd)))
    change (∫ h : Field (scaleIndex n (j+2)) × History n j,
      W h.1*(density (scaleIndex n (j+1)) s (finestField n j h.2,h.1)*historyKernel n s j (V,h.2))
        ∂((volume : Measure (Field (scaleIndex n (j+2)))).prod (historyMeasure n j))) = _
    rw [integral_prod_symm _ (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ hc)]
    change _=SU2WilsonAveragedChain.density n s (j+1) (coarseDensity (scaleIndex n (j+1)) s W) V
    rw [← ih]
    apply integral_congr_ae
    filter_upwards [] with h
    rw [show (fun U => W U*(density (scaleIndex n (j+1)) s (finestField n j h,U)*
      historyKernel n s j (V,h))) = (fun U => (W U*density (scaleIndex n (j+1)) s (finestField n j h,U))*
        historyKernel n s j (V,h)) by funext U;ring,integral_mul_const]
    rfl

def linkCount (n : ℕ) : ℕ → ℕ
  | 0 => Fintype.card (StrongCouplingCrossing.Link 4 n)
  | j+1 => linkCount n j+Fintype.card (StrongCouplingCrossing.Link 4 (scaleIndex n (j+1)))

/-- Every stochastic mismatch in the actual history is retained. -/
def historyPenalty (n : ℕ) : (j : ℕ) → C(Field n × History n j,ℝ)
  | 0 => ⟨fun p => SU2WilsonAveragedClassical.softPenalty p.1 p.2,
      SU2WilsonAveragedClassical.continuous_softPenalty⟩
  | j+1 => ⟨fun p => SU2WilsonAveragedClassical.softPenalty (finestField n j p.2.2) p.2.1+
      historyPenalty n j (p.1,p.2.2),by
        exact (SU2WilsonAveragedClassical.continuous_softPenalty.comp
          (((continuous_finestField n j).comp continuous_snd.snd).prodMk continuous_snd.fst)).add
          ((historyPenalty n j).continuous.comp (continuous_fst.prodMk continuous_snd.snd))⟩

def historyAction (n j : ℕ) (α : ℝ) : C(Field n × History n j,ℝ) :=
  ⟨fun p => SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j p.2)+
      α*historyPenalty n j p,by
        exact ((SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1))).continuous.comp
          ((continuous_finestField n j).comp continuous_snd)).add
          (continuous_const.mul (historyPenalty n j).continuous)⟩

/-- The exact normalized joint logarithm, relative to aligned unit kernels. -/
def historyCost (n j : ℕ) (β α : ℝ) : C(Field n × History n j,ℝ) :=
  ⟨fun p => β*SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j p.2)-
      Real.log (historyKernel n (α*β) j p)+
        (linkCount n j:ℝ)*Real.log (SU2WilsonAveragedKernel.rho (α*β) (1:ℍ) 1),by
    exact ((continuous_const.mul ((SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1))).continuous.comp
      ((continuous_finestField n j).comp continuous_snd))).sub
        ((historyKernel n (α*β) j).continuous.log (fun p => (historyKernel_pos n (α*β) j p).ne'))).add
          continuous_const⟩

lemma historyAction_succ (n j : ℕ) (α : ℝ) (V : Field n) (h : History n (j+1)) :
    historyAction n (j+1) α (V,h) =
      SU2WilsonAveragedClassical.classicalAction α (finestField n j h.2) h.1+
        historyAction n j α (V,h.2)-
          SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j h.2) := by
  simp only [historyAction,historyPenalty,finestField,ContinuousMap.coe_mk,
    SU2WilsonAveragedClassical.classicalAction,scaleIndex]
  ring_nf

lemma historyCost_zero (n : ℕ) (β α : ℝ) (V : Field n) (h : History n 0) :
    historyCost n 0 β α (V,h)=SU2WilsonAveragedClassical.jointCost β α V h := by
  simp only [historyCost,historyKernel,finestField,linkCount,ContinuousMap.coe_mk,
    SU2WilsonAveragedClassical.jointCost,
    SU2WilsonAveragedClassical.sum_relativeKernelCost_eq_log_density,scaleIndex]
  convert! (sub_add_eq_add_sub
    (β*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) h)
    (Real.log (density n (α*β) (V,h)))
    ((Fintype.card (StrongCouplingCrossing.Link 4 n):ℝ)*
      Real.log (SU2WilsonAveragedKernel.rho (α*β) (1:ℍ) 1))) using 1 <;> abel

lemma historyCost_succ (n j : ℕ) (β α : ℝ) (V : Field n) (h : History n (j+1)) :
    historyCost n (j+1) β α (V,h) =
      SU2WilsonAveragedClassical.jointCost β α (finestField n j h.2) h.1+
        historyCost n j β α (V,h.2)-
          β*SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j h.2) := by
  simp only [historyCost,historyKernel,finestField,linkCount,ContinuousMap.coe_mk,Nat.cast_add,
    SU2WilsonAveragedClassical.jointCost,
    SU2WilsonAveragedClassical.sum_relativeKernelCost_eq_log_density,scaleIndex]
  rw [Real.log_mul (density_pos _ _ _).ne' (historyKernel_pos _ _ _ _).ne']
  ring_nf

/-- The full-history normalizer error has explicit volume and depth dependence. -/
theorem historyCost_bounds (n : ℕ) {β α : ℝ} (hβ : 0≤β) (hα : 0≤α) :
    ∀ j (V : Field n) (h : History n j),
      β*historyAction n j α (V,h)≤historyCost n j β α (V,h) ∧
      historyCost n j β α (V,h)≤β*historyAction n j α (V,h)+
        (linkCount n j:ℝ)*SU2WilsonAveragedClassical.kernelCorrection (α*β) := by
  intro j
  induction j with
  | zero =>
    intro V h
    rw [historyCost_zero]
    exact ⟨SU2WilsonAveragedClassical.jointCost_ge_classicalAction hβ hα V h,
      SU2WilsonAveragedClassical.jointCost_le_classicalAction_add hβ hα V h⟩
  | succ j ih =>
    intro V h
    have hi := ih V h.2
    have hn0 := SU2WilsonAveragedClassical.jointCost_ge_classicalAction hβ hα (finestField n j h.2) h.1
    have hn1 := SU2WilsonAveragedClassical.jointCost_le_classicalAction_add hβ hα (finestField n j h.2) h.1
    rw [historyCost_succ,historyAction_succ]
    simp only [linkCount,Nat.cast_add]
    constructor <;> nlinarith

lemma historyPenalty_nonneg (n : ℕ) : ∀ j (p : Field n × History n j), 0≤historyPenalty n j p := by
  intro j
  induction j with
  | zero => intro p; exact SU2WilsonAveragedClassical.softPenalty_nonneg _ _
  | succ j ih => intro p; exact add_nonneg (SU2WilsonAveragedClassical.softPenalty_nonneg _ _) (ih _)

lemma historyAction_nonneg (n j : ℕ) {α : ℝ} (hα : 0≤α) (p : Field n × History n j) :
    0≤historyAction n j α p :=
  add_nonneg (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ _)
    (mul_nonneg hα (historyPenalty_nonneg n j p))

lemma historyCost_nonneg (n j : ℕ) {β α : ℝ} (hβ : 0≤β) (hα : 0≤α) (p : Field n × History n j) :
    0≤historyCost n j β α p :=
  (mul_nonneg hβ (historyAction_nonneg n j hα p)).trans (historyCost_bounds n hβ hα j p.1 p.2).1

def relativeDensity (n j : ℕ) (β α : ℝ) : C(Field n,ℝ) :=
  ⟨fun V => SU2WilsonAveragedChain.density n (α*β) (j+1) (wilsonDensity (scaleIndex n j) β) V/
      (SU2WilsonAveragedKernel.rho (α*β) (1:ℍ) 1)^linkCount n j,by fun_prop⟩

lemma relativeDensity_pos (n j : ℕ) (β α : ℝ) (V : Field n) : 0<relativeDensity n j β α V :=
  div_pos (SU2WilsonAveragedChain.density_pos n (α*β) (j+1) _ (wilsonDensity_pos _ _) V)
    (pow_pos (SU2WilsonAveragedKernel.rho_pos _ _ _) _)

lemma exp_neg_historyCost (n j : ℕ) (β α : ℝ) (V : Field n) (h : History n j) :
    Real.exp (-historyCost n j β α (V,h)) =
      wilsonDensity (scaleIndex n j) β (finestField n j h)*historyKernel n (α*β) j (V,h)/
        (SU2WilsonAveragedKernel.rho (α*β) (1:ℍ) 1)^linkCount n j := by
  have hw : Real.exp (-β*SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j h)) =
      wilsonDensity (scaleIndex n j) β (finestField n j h) := by
    change Real.exp (-β*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex (scaleIndex n j))
      (finestField n j h))=wilsonDensity (scaleIndex n j) β (finestField n j h)
    rw [← SU2WilsonAssembly.ScaleTwo.log_fineDensity_totalAction]
    exact Real.exp_log (SU2WilsonAssembly.ScaleTwo.fineDensity_pos (scaleIndex n j) β (finestField n j h))
  calc
    _ = Real.exp (-β*SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j h)+
        Real.log (historyKernel n (α*β) j (V,h)))/
          Real.exp ((linkCount n j:ℝ)*Real.log (SU2WilsonAveragedKernel.rho (α*β) (1:ℍ) 1)) := by
      rw [← Real.exp_sub]
      congr 1
      dsimp only [historyCost,ContinuousMap.coe_mk]
      ring
    _ = _ := by
      rw [Real.exp_add,Real.exp_log (historyKernel_pos _ _ _ _),← Real.log_pow,
        Real.exp_log (pow_pos (SU2WilsonAveragedKernel.rho_pos _ _ _) _),hw]

/-- All intermediate Haar fields are integrated, with their normalizers intact. -/
theorem integral_exp_neg_historyCost (n j : ℕ) (β α : ℝ) (V : Field n) :
    (∫ h : History n j, Real.exp (-historyCost n j β α (V,h)) ∂historyMeasure n j)=
      relativeDensity n j β α V := by
  simp_rw [exp_neg_historyCost]
  rw [integral_div]
  exact congrArg (fun r : ℝ => r/(SU2WilsonAveragedKernel.rho (α*β) (1:ℍ) 1)^linkCount n j)
    (integral_historyKernel n (α*β) j (wilsonDensity (scaleIndex n j) β) V)

lemma relativeDensity_le_one (n j : ℕ) {β α : ℝ} (hβ : 0≤β) (hα : 0≤α) (V : Field n) :
    relativeDensity n j β α V≤1 := by
  rw [← integral_exp_neg_historyCost]
  have hi := integral_mono (CompactTransferGap.IntegralKernel.integrable_continuous_fun (historyMeasure n j)
    (by fun_prop : Continuous (fun h : History n j => Real.exp (-historyCost n j β α (V,h)))))
    (integrable_const (1:ℝ)) (fun h => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (historyCost_nonneg n j hβ hα (V,h))))
  simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using hi

/-- The actual generated-density ratio; the aligned-kernel factors cancel. -/
def generatedFreeEnergy (n j : ℕ) (β α : ℝ) (V : Field n) : ℝ :=
  -Real.log (relativeDensity n j β α V/relativeDensity n j β α 1)

lemma generatedFreeEnergy_eq (n j : ℕ) (β α : ℝ) (V : Field n) :
    generatedFreeEnergy n j β α V =
      -Real.log (SU2WilsonAveragedChain.density n (α*β) (j+1) (wilsonDensity (scaleIndex n j) β) V/
        SU2WilsonAveragedChain.density n (α*β) (j+1) (wilsonDensity (scaleIndex n j) β) 1) := by
  unfold generatedFreeEnergy
  congr 1
  dsimp only [relativeDensity,ContinuousMap.coe_mk]
  have hr := (pow_pos (SU2WilsonAveragedKernel.rho_pos (α*β) (1:ℍ) 1) (linkCount n j)).ne'
  field_simp

lemma relativeDensity_ge_integral (n j : ℕ) {β α : ℝ} (hβ : 0≤β) (hα : 0≤α) (V : Field n) :
    Real.exp (-(linkCount n j:ℝ)*SU2WilsonAveragedClassical.kernelCorrection (α*β))*
      (∫ h : History n j,Real.exp (-β*historyAction n j α (V,h)) ∂historyMeasure n j) ≤
      relativeDensity n j β α V := by
  rw [← integral_exp_neg_historyCost,← integral_const_mul]
  apply integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun (historyMeasure n j) (by fun_prop))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun (historyMeasure n j) (by fun_prop))
  intro h
  change Real.exp (-(linkCount n j:ℝ)*SU2WilsonAveragedClassical.kernelCorrection (α*β))*
    Real.exp (-β*historyAction n j α (V,h))≤Real.exp (-historyCost n j β α (V,h))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hb := (historyCost_bounds n hβ hα j V h).2
  linarith

/-- A concrete classical history bounds the actual low-temperature free
energy. Its threshold may depend on volume, depth, terminal field and history. -/
theorem exists_threshold_generatedFreeEnergy_le (n j : ℕ) {α : ℝ} (hα : 0≤α)
    (V : Field n) (h : History n j) {ε : ℝ} (hε : 0<ε) :
    ∃ B : ℝ, ∀ β : ℝ, B≤β → 0<β ∧
      generatedFreeEnergy n j β α V/β≤historyAction n j α (V,h)+ε := by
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
  have hlower := relativeDensity_ge_integral n j hb.le hα V
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hI) hlower
  rw [Real.log_mul (Real.exp_ne_zero _) hI.ne',Real.log_exp] at hlog
  have hi : -Real.log I≤β*(historyAction n j α (V,h)+ε/2) := by
    have h0 := (div_le_iff₀ hb).mp hbound
    change -Real.log I≤(historyAction n j α (V,h)+ε/2)*β at h0
    nlinarith
  have hratio := WilsonBlockElimination.neg_log_ratio_le_neg_log hb
    (relativeDensity_pos n j β α V) (relativeDensity_pos n j β α 1)
    (relativeDensity_le_one n j hb.le hα 1)
  refine ⟨hb,hratio.trans ((div_le_iff₀ hb).mpr ?_)⟩
  change -Real.log (relativeDensity n j β α V)≤(historyAction n j α (V,h)+ε)*β
  change -(linkCount n j:ℝ)*SU2WilsonAveragedClassical.kernelCorrection (α*β)+Real.log I≤
    Real.log (relativeDensity n j β α V) at hlog
  change (linkCount n j:ℝ)*SU2WilsonAveragedClassical.kernelCorrection (α*β)≤β*ε/2 at hNC
  nlinarith

/-- Cheap histories, if supplied for a fixed curved field, would refute even
an arbitrary depth-dependent eventual-coupling barrier for the actual law. -/
theorem not_uniform_barrier_of_cheap_history (n : ℕ) {α : ℝ} (hα : 0≤α) (V : Field n)
    (hcheap : ∀ δ : ℝ, 0<δ → ∃ (j : ℕ) (h : History n j), historyAction n j α (V,h)≤δ) :
    ¬∃ c : ℝ, 0<c ∧ ∃ B : ℕ → ℝ, ∀ (j : ℕ) (β : ℝ), B j≤β → 0<β →
      c≤generatedFreeEnergy n j β α V/β := by
  rintro ⟨c,hc,B,hB⟩
  obtain ⟨j,h,hh⟩ := hcheap (c/4) (by positivity)
  obtain ⟨D,hD⟩ := exists_threshold_generatedFreeEnergy_le n j hα V h (show 0<c/4 by positivity)
  let β := max (B j) D
  obtain ⟨hb,hu⟩ := hD β (le_max_right _ _)
  have hl := hB j β (le_max_left _ _) hb
  linarith

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLaplace
