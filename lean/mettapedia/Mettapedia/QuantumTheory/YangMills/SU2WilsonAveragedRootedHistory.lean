import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRooted
/-!
# Exact parent-relative Haar coordinates for actual averaged SU(2) histories

The independent noises retain every auxiliary ordered product and co-tree
variable at each eliminated level. The parent used in each translated section
is its actual field from the preceding levels, not a fixed background.

`chain_density_eq_noise` identifies the entire coupled normalized-kernel
chain with one product-Haar integral. Its proof uses gauge invariance of
the generated prior and Fubini; it does not assert pointwise independent
gauge fixing of all fields in a coupled integrand.

The total noise potential is paid by
`(65536+32/alpha) (R_j(alpha)+1) H_alpha`, where `R_j` is the proved curvature
amplification. This coefficient precedes volume and all fields, but grows
with depth. The resulting global domination includes zero path centers.
The full-cell implementing kernel is unchanged.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedEntropy SU2WilsonAveragedRooted SU2WilsonAveragedNormalizer
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedPaths SU2WilsonAveragedClassical SU2WilsonAveragedKernel
open SU2WilsonAveragedBlock SU2WilsonAveragedLaplace

def NoiseIndex (n : ℕ) : ℕ → Type
  | 0=>RootIndex n
  | j+1=>NoiseIndex n j ⊕ RootIndex (scaleIndex n (j+1))

instance noiseIndexFintype (n : ℕ) : (j : ℕ) → Fintype (NoiseIndex n j)
  | 0=>inferInstanceAs (Fintype (RootIndex n))
  | j+1=>by
    letI:=noiseIndexFintype n j
    exact inferInstanceAs (Fintype (NoiseIndex n j ⊕ RootIndex (scaleIndex n (j+1))))

abbrev NoiseConfig (n j : ℕ):=NoiseIndex n j → SU2

def historyRootMap (n : ℕ) : (j : ℕ) → Field n → NoiseConfig n j → History n j
  | 0,V,u=>rootedSection n V u
  | j+1,V,u=>let h:=historyRootMap n j V (fun i=>u (.inl i))
             (rootedSection (scaleIndex n (j+1)) (finestField n j h) (fun i=>u (.inr i)),h)

@[fun_prop] lemma continuous_referenceField (n : ℕ) :
    Continuous (SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n) := by
  apply continuous_pi
  intro j
  dsimp only [SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField,referenceLift]
  split_ifs <;> fun_prop

@[fun_prop] lemma continuous_rootedSection_pair (n : ℕ) :
    Continuous (fun p : Field n × RootConfig n=>rootedSection n p.1 p.2) := by
  have hc : Continuous (fun p : Field n × RootConfig n=>(fun l : Link 4 n=>p.2 (.inl l))*p.1):=
    by
    apply Continuous.mul _ continuous_fst
    apply continuous_pi
    intro l
    exact (continuous_apply ((Sum.inl l):RootIndex n)).comp continuous_snd
  have hv : Continuous (fun p : Field n × RootConfig n=>
      (fun j : SU2WilsonAssembly.ScaleTwo.TreeGauge.CoTreeLink n=>p.2 (.inr j))*
        SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n p.1):=
by
    apply Continuous.mul _ ((continuous_referenceField n).comp continuous_fst)
    apply continuous_pi
    intro j
    exact (continuous_apply ((Sum.inr j):RootIndex n)).comp continuous_snd
  have h:=(continuous_sectionPair n).comp (hc.prodMk hv)
  change Continuous (fun p : Field n × RootConfig n=>
    SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n
      ((fun l : Link 4 n=>p.2 (.inl l))*p.1)
      ((fun j : SU2WilsonAssembly.ScaleTwo.TreeGauge.CoTreeLink n=>p.2 (.inr j))*
        SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n p.1)) at h
  exact h

@[fun_prop] lemma continuous_historyRootMap (n : ℕ) : ∀j,
    Continuous (fun p : Field n × NoiseConfig n j=>historyRootMap n j p.1 p.2) := by
  intro j
  induction j with
  | zero=>exact continuous_rootedSection_pair n
  | succ j ih=>
    have hprev : Continuous (fun p : Field n × NoiseConfig n (j+1)=>
        historyRootMap n j p.1 (fun i=>p.2 (.inl i))) :=
      ih.comp (continuous_fst.prodMk (continuous_pi (fun i=>(continuous_apply ((Sum.inl i):NoiseIndex n (j+1))).comp continuous_snd)))
    have hf:= (continuous_finestField n j).comp hprev
    have hnoise : Continuous (fun p : Field n × NoiseConfig n (j+1)=>
        (fun i : RootIndex (scaleIndex n (j+1))=>p.2 (.inr i))) :=
      continuous_pi (fun i=>(continuous_apply ((Sum.inr i):NoiseIndex n (j+1))).comp continuous_snd)
    have hnew:=(continuous_rootedSection_pair (scaleIndex n (j+1))).comp (hf.prodMk hnoise)
    exact hnew.prodMk hprev

def noisePotential (n j : ℕ) (u : NoiseConfig n j) : ℝ:=∑i,potential (u i)

lemma noisePotential_succ (n j : ℕ) (u : NoiseConfig n (j+1)) :
    noisePotential n (j+1) u=noisePotential n j (fun i=>u (.inl i))+
      ∑i : RootIndex (scaleIndex n (j+1)),potential (u (.inr i)) := by
  change (∑ i : NoiseIndex n j ⊕ RootIndex (scaleIndex n (j+1)), potential (u i)) =
    (∑ i : NoiseIndex n j,potential (u (.inl i))) +
      ∑ i : RootIndex (scaleIndex n (j+1)),potential (u (.inr i))
  exact Fintype.sum_sum_type _

/-- Every level is paid by the true sum of intermediate actions and all soft penalties. -/
theorem noisePotential_le_steps {α : ℝ} (hα : 0<α) (n : ℕ) : ∀j (V : Field n) (u : NoiseConfig n j),
    noisePotential n j u≤(65536+32/α)*
      (historyCurvatureSum n j (historyRootMap n j V u)+α*historyPenalty n j (V,historyRootMap n j V u)) := by
  intro j
  induction j with
  | zero=>
    intro V u
    have h:=rootedDistance_le_action hα V (rootedSection n V u)
    rw [rootedDistance_rootedSection] at h
    exact h
  | succ j ih=>
    intro V u
    let h:=historyRootMap n j V (fun i=>u (.inl i))
    let P:=finestField n j h
    let U:=rootedSection (scaleIndex n (j+1)) P (fun i=>u (.inr i))
    have hi:=ih V (fun i=>u (.inl i))
    have hf:=rootedDistance_le_action hα P U
    rw [show U=rootedSection (scaleIndex n (j+1)) P (fun i=>u (.inr i)) from rfl,
      rootedDistance_rootedSection] at hf
    rw [noisePotential_succ]
    change _≤(65536+32/α)*
      ((SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+2)) U+historyCurvatureSum n j h)+
        α*(softPenalty P U+historyPenalty n j (V,h)))
    change _≤(65536+32/α)*(historyCurvatureSum n j h+α*historyPenalty n j (V,h)) at hi
    change _ ≤ (65536+32/α)*(SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+2)) U + α*softPenalty P U) at hf
    calc
      _ ≤ (65536+32/α)*(historyCurvatureSum n j h+α*historyPenalty n j (V,h)) +
        (65536+32/α)*(SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+2)) U + α*softPenalty P U) := add_le_add hi hf
      _ = _ := by ring

/-- A fixed-depth global dominator with its explicit depth dependence, before volume. -/
theorem noisePotential_le_historyAction {α : ℝ} (hα : 0<α) (n j : ℕ) (V : Field n) (u : NoiseConfig n j) :
    noisePotential n j u≤((65536+32/α)*(curvatureAmplification α j+1))*
      historyAction n j α (V,historyRootMap n j V u) := by
  let h:=historyRootMap n j V u
  have hc:=historyCurvatureSum_le_historyAction hα n j (V,h)
  have hp : α*historyPenalty n j (V,h)≤historyAction n j α (V,h):=by
    unfold historyAction
    exact le_add_of_nonneg_left (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ _)
  have hs:=noisePotential_le_steps hα n j V u
  change _≤(65536+32/α)*(historyCurvatureSum n j h+α*historyPenalty n j (V,h)) at hs
  have hC : 0≤65536+32/α:=by positivity
  have hm:=mul_le_mul_of_nonneg_left (add_le_add hc hp) hC
  nlinarith only [hs,hm]


/-- The rooting reference is arbitrary; it need not equal the actual retained field. -/
lemma coarseDensity_eq_noise_reference (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n),ℝ))
    (hW : ∀ (g : Site 4 (doubleIndex n) → SU2) U,W (WilsonDyadicGeometry.gaugeAct g U)=W U)
    (V R : Field n) :
    coarseDensity n s W V=∫u : RootConfig n,W (rootedSection n R u)*density n s (V,rootedSection n R u) := by
  let F : C(Field (doubleIndex n),ℝ):=⟨fun U=>W U*density n s (V,U),by fun_prop⟩
  have hF : ∀U,F (gaugeFix U)=F U := by
    intro U
    change W (gaugeFix U)*density n s (V,gaugeFix U)=_
    rw [SU2WilsonAveragedGauge.density_gaugeFix]
    rw [show W (gaugeFix U)=W U from hW (coordinateGauge U) U]
    rfl
  exact integral_rootedSection n R F hF

lemma coarseDensity_eq_noise (n : ℕ) (s : ℝ) (W : C(Field (doubleIndex n),ℝ))
    (hW : ∀ (g : Site 4 (doubleIndex n) → SU2) U,W (WilsonDyadicGeometry.gaugeAct g U)=W U)
    (V : Field n) :
    coarseDensity n s W V=∫u : RootConfig n,W (rootedSection n V u)*density n s (V,rootedSection n V u) := by
  exact coarseDensity_eq_noise_reference n s W hW V V

lemma integral_noise_succ (n j : ℕ) (F : C(NoiseConfig n j × RootConfig (scaleIndex n (j+1)),ℝ)) :
    (∫u : NoiseConfig n (j+1), F ((fun i=>u (.inl i)),(fun i=>u (.inr i))))=
      ∫u : NoiseConfig n j,∫v : RootConfig (scaleIndex n (j+1)),F (u,v) := by
  have h:=(volume_measurePreserving_sumPiEquivProdPi
    (fun _ : NoiseIndex n j ⊕ RootIndex (scaleIndex n (j+1))=>SU2)).integral_comp' F
  exact h.trans (integral_prod _ (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume F.continuous))

/-- A single shared Fubini step permits any continuous rooting reference, with its true parent retained. -/
lemma integral_chain_rooted_step (n j : ℕ) (s : ℝ)
    (W : C(Field (scaleIndex n (j+2)),ℝ))
    (hW : ∀ (g : Site 4 (scaleIndex n (j+2)) → SU2) U,W (WilsonDyadicGeometry.gaugeAct g U)=W U)
    (V : Field n) (H : C(NoiseConfig n j,History n j))
    (R : C(NoiseConfig n j,Field (scaleIndex n (j+1)))) :
    (∫u : NoiseConfig n j,coarseDensity (scaleIndex n (j+1)) s W (finestField n j (H u))*
      historyKernel n s j (V,H u))=
      ∫u : NoiseConfig n (j+1),
        let h:=H (fun i=>u (.inl i))
        let U:=rootedSection (scaleIndex n (j+1)) (R (fun i=>u (.inl i))) (fun i=>u (.inr i))
        W U*(density (scaleIndex n (j+1)) s (finestField n j h,U)*historyKernel n s j (V,h)) := by
  let P (u : NoiseConfig n j):=finestField n j (H u)
  have hP : Continuous P:=(continuous_finestField n j).comp H.continuous
  let U (p : NoiseConfig n j × RootConfig (scaleIndex n (j+1))):=
    rootedSection (scaleIndex n (j+1)) (R p.1) p.2
  have hpair : Continuous (fun p : NoiseConfig n j × RootConfig (scaleIndex n (j+1))=>(R p.1,p.2)):=
    (R.continuous.comp continuous_fst).prodMk continuous_snd
  have hU0:=(continuous_rootedSection_pair (scaleIndex n (j+1))).comp hpair
  change Continuous (fun p : NoiseConfig n j × RootConfig (scaleIndex n (j+1))=>
    rootedSection (scaleIndex n (j+1)) (R p.1) p.2) at hU0
  have hU : Continuous U:=hU0
  let F : C(NoiseConfig n j × RootConfig (scaleIndex n (j+1)),ℝ):=
    ⟨fun p=>W (U p)*(density (scaleIndex n (j+1)) s (P p.1,U p)*historyKernel n s j (V,H p.1)),
      (W.continuous.comp hU).mul
        (((density (scaleIndex n (j+1)) s).continuous.comp ((hP.comp continuous_fst).prodMk hU)).mul
          ((historyKernel n s j).continuous.comp (continuous_const.prodMk (H.continuous.comp continuous_fst))))⟩
  change (∫u : NoiseConfig n j,coarseDensity (scaleIndex n (j+1)) s W (P u)*historyKernel n s j (V,H u))=
    ∫u : NoiseConfig n (j+1), F ((fun i=>u (.inl i)),(fun i=>u (.inr i)))
  rw [integral_noise_succ]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [coarseDensity_eq_noise_reference _ _ W hW (P u) (R u),←integral_mul_const]
  apply integral_congr_ae
  filter_upwards [] with v
  change (W (U (u,v))*density (scaleIndex n (j+1)) s (P u,U (u,v)))*historyKernel n s j (V,H u)=_
  dsimp only [F,ContinuousMap.coe_mk]
  ring

/-- The full coupled chain, with every intermediate generated density integrated exactly. -/
theorem chain_density_eq_noise (n : ℕ) (s : ℝ) : ∀j
    (W : C(Field (scaleIndex n (j+1)),ℝ))
    (_hW : ∀ (g : Site 4 (scaleIndex n (j+1)) → SU2) U,W (WilsonDyadicGeometry.gaugeAct g U)=W U)
    (V : Field n),
    SU2WilsonAveragedChain.density n s (j+1) W V=
      ∫u : NoiseConfig n j,W (finestField n j (historyRootMap n j V u))*
        historyKernel n s j (V,historyRootMap n j V u) := by
  intro j
  induction j with
  | zero=>
    intro W hW V
    exact coarseDensity_eq_noise n s W hW V
  | succ j ih=>
    intro W hW V
    let H : C(NoiseConfig n j,History n j):=⟨historyRootMap n j V,
      (continuous_historyRootMap n j).comp (continuous_const.prodMk continuous_id)⟩
    let R : C(NoiseConfig n j,Field (scaleIndex n (j+1))):=
      ⟨fun u=>finestField n j (H u),(continuous_finestField n j).comp H.continuous⟩
    change SU2WilsonAveragedChain.density n s (j+1) (coarseDensity (scaleIndex n (j+1)) s W) V=_
    rw [ih _ (SU2WilsonAveragedGauge.coarseDensity_gauge _ _ W hW)]
    exact integral_chain_rooted_step n j s W hW V H R

/-- Exact actual history cost in the independent parent-relative Haar variables. -/
def rootedHistoryCost (n j : ℕ) (β α : ℝ) (V : Field n) : C(NoiseConfig n j,ℝ):=
  (historyCost n j β α).comp ⟨fun u=>(V,historyRootMap n j V u),
    continuous_const.prodMk ((continuous_historyRootMap n j).comp (continuous_const.prodMk continuous_id))⟩

def rootedHistoryWeight (n j : ℕ) (β α : ℝ) (V : Field n) : C(NoiseConfig n j,ℝ):=
  ⟨fun u=>Real.exp (-rootedHistoryCost n j β α V u),by fun_prop⟩

/-- No individual kernel or Schur factor is replaced by a fixed-parent approximation. -/
theorem relativeDensity_eq_rootedHistoryIntegral (n j : ℕ) (β α : ℝ) (V : Field n) :
    relativeDensity n j β α V=∫u : NoiseConfig n j,rootedHistoryWeight n j β α V u := by
  unfold relativeDensity
  simp only [ContinuousMap.coe_mk]
  rw [chain_density_eq_noise n (α*β) j (wilsonDensity (scaleIndex n j) β)
    (fun g U=>SU2WilsonAssembly.ScaleTwo.fineDensity_gauge _ _ g U)]
  rw [←integral_div]
  apply integral_congr_ae
  filter_upwards [] with u
  exact (exp_neg_historyCost n j β α V (historyRootMap n j V u)).symm

/-- Positive for fixed depth, before every volume and all retained fields. -/
def noiseCoercivity (α : ℝ) (j : ℕ) : ℝ:=
  ((65536+32/α)*(curvatureAmplification α j+1))⁻¹

lemma noiseCoercivity_pos {α : ℝ} (hα : 0<α) (j : ℕ) : 0<noiseCoercivity α j := by
  have hR:=curvatureAmplification_pos hα j
  unfold noiseCoercivity
  positivity

/-- Global domination includes all small and zero path centers; depth dependence is explicit. -/
theorem rootedHistoryWeight_potential_bound {α β : ℝ} (hα : 0<α) (hβ : 0<β)
    (n j : ℕ) (V : Field n) (u : NoiseConfig n j) :
    ‖rootedHistoryWeight n j β α V u‖≤
      Real.exp (-β*noiseCoercivity α j*SU2HaarLaplace.coordinatePotential u) := by
  have hC : 0<(65536+32/α)*(curvatureAmplification α j+1):=by
    have hR:=curvatureAmplification_pos hα j
    positivity
  have h:=noisePotential_le_historyAction hα n j V u
  have hd : noisePotential n j u/((65536+32/α)*(curvatureAmplification α j+1))≤
      historyAction n j α (V,historyRootMap n j V u):=
    (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using h)
  have hp:=mul_le_mul_of_nonneg_left hd hβ.le
  have hj:=(historyCost_bounds n hβ.le hα.le j V (historyRootMap n j V u)).1
  simp only [rootedHistoryWeight,rootedHistoryCost,ContinuousMap.coe_mk,ContinuousMap.comp_apply,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  change -historyCost n j β α (V,historyRootMap n j V u)≤_
  change β*(noisePotential n j u/((65536+32/α)*(curvatureAmplification α j+1)))≤_ at hp
  have he : β*(noisePotential n j u/((65536+32/α)*(curvatureAmplification α j+1)))=
      β*noiseCoercivity α j*SU2HaarLaplace.coordinatePotential u := by
    unfold noiseCoercivity noisePotential SU2HaarLaplace.coordinatePotential
    ring
  rw [he] at hp
  nlinarith only [hp,hj]



end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRootedHistory
