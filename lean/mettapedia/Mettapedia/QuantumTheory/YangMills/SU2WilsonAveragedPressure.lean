import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFourier

/-!
# Actual averaged Wilson pressure and positive curvature density

At the identity reference, every actual classical history in the independent
Haar coordinates satisfies H <= (512+9 alpha/2) times the total noise potential.
The coefficient precedes volume and depth: the soft penalties telescope.
Above the existing normalizer threshold, this bounds the unchanged reference
partition below by a power of a one-link Haar integral.

There are m_j = 49 (16^(j+1)-1)/15 free group variables per coarse site.
For epsilon > 0, put

c = Haar {u : SU2 | 2 (512+9 alpha/2) V(u) < epsilon/(2 m_j)}.

This positive one-link sublevel mass defines an explicit finite threshold
B = max(normalizerThreshold(alpha,1,j), 1, 2 m_j |log c| / epsilon).
It is chosen before spatial volume and the retained field. For beta >= B,
the actual identity-normalized generated free energy satisfies

G/beta >= kappa(alpha) S_coarse - epsilon * card(Site).

A fixed positive coarse curvature density theta therefore gives
G/beta >= kappa(alpha) S_coarse/2 at the displayed threshold with epsilon
replaced by kappa(alpha) theta/2. The rate is independent of volume and depth;
the threshold retains its dependence on depth and density.

The additive error per site is not a relative entropy bound proportional
to curvature. These estimates do not settle flat holonomies, isolated defects,
the unrestricted nonlinear stability gate or spatial covariance decay.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedPressure
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedBlock SU2WilsonAveragedClassical SU2WilsonAveragedLaplace
open SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedFixedRoot SU2WilsonAveragedEntropy SU2WilsonAveragedStability

def linkPotential {n : ℕ} (U : Field n) : ℝ:=∑e,potential (U e)

lemma linkPotential_nonneg {n : ℕ} (U : Field n) : 0≤linkPotential U:=
  sum_nonneg (fun _ _=>(potential_bounds _).1)

lemma referenceFamily_one (n : ℕ) : ∀k,referenceFamily n (1 : Field n) k=1 := by
  intro k
  induction k with
  | zero=>rfl
  | succ k ih=>rw [referenceFamily,ih,referenceLift_one]

lemma linkPotential_rootedSection (n : ℕ) (u : RootConfig n) :
    linkPotential (rootedSection n 1 u)=∑i,potential (u i) := by
  have h:=fullDistance_rootedSection n 1 u
  simpa only [referenceLift_one,Pi.one_apply,inv_one,mul_one,linkPotential] using h

lemma finest_fixed_one_succ (n j : ℕ) (u : NoiseConfig n (j+1)) :
    finestField n (j+1) (fixedRootMap n (j+1) 1 u)=
      rootedSection (scaleIndex n (j+1)) 1 (fun i=>u (.inr i)) := by
  simp only [finestField,fixedRootMap,referenceFamily_one]

lemma rootedDistance_one {n : ℕ} (U : Field (doubleIndex n))
    (hU : WilsonBlockGauge.gaugeFix U=U) :
    rootedDistance (1 : Field n) U=linkPotential U := by
  simp only [rootedDistance,hU,referenceLift_one,Pi.one_apply,inv_one,mul_one,linkPotential]

lemma softPenalty_parent_bound {n : ℕ} (P : Field n) (U : Field (doubleIndex n))
    (hU : WilsonBlockGauge.gaugeFix U=U) :
    softPenalty P U≤(1/2:ℝ)*linkPotential U+4*linkPotential P := by
  have ht:=rootedDistance_triangle_reference (1 : Field n) P U
  have hs:=softPenalty_le_rootedDistance P U
  have hsum : (∑l : Link 4 n,potential ((1 : Field n) l*(P l)⁻¹))=linkPotential P := by
    simp only [Pi.one_apply,one_mul,SU2WilsonAssembly.ScaleTwo.TreeGauge.ReflectionSource.potential_inv,linkPotential]
  rw [rootedDistance_one U hU,hsum] at ht
  linarith

/-- A telescoping upper payment for all actual soft mismatches. -/
theorem historyPenalty_noise_upper (n : ℕ) : ∀j (u : NoiseConfig n j),
    historyPenalty n j (1,fixedRootMap n j 1 u)+
      4*linkPotential (finestField n j (fixedRootMap n j 1 u))≤(9/2:ℝ)*noisePotential n j u := by
  intro j
  induction j with
  | zero=>
    intro u
    have h:=softPenalty_le_rootedDistance (1 : Field n) (rootedSection n 1 u)
    rw [rootedDistance_rootedSection] at h
    change softPenalty 1 (rootedSection n 1 u)+4*linkPotential (rootedSection n 1 u)≤_
    rw [linkPotential_rootedSection]
    change _≤(9/2:ℝ)*∑i : RootIndex n,potential (u i)
    have hn : 0≤∑i : RootIndex n,potential (u i):=sum_nonneg (fun _ _=>(potential_bounds _).1)
    linarith
  | succ j ih=>
    intro u
    let h:=fixedRootMap n j 1 (fun i=>u (.inl i))
    let U:=rootedSection (scaleIndex n (j+1)) 1 (fun i=>u (.inr i))
    have hi:=ih (fun i=>u (.inl i))
    have hU : WilsonBlockGauge.gaugeFix U=U :=
      SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField _ _ _
    have hs:=softPenalty_parent_bound (finestField n j h) U hU
    have he : finestField n (j+1) (fixedRootMap n (j+1) 1 u)=U:=by
      exact finest_fixed_one_succ n j u
    have hp : historyPenalty n (j+1) (1,fixedRootMap n (j+1) 1 u)=
        softPenalty (finestField n j h) U+historyPenalty n j (1,h) := by
      simp only [historyPenalty,fixedRootMap,ContinuousMap.coe_mk,referenceFamily_one]
      rfl
    rw [he,hp,noisePotential_succ]
    have hm : linkPotential U=∑i : RootIndex (scaleIndex n (j+1)),potential (u (.inr i)) :=
      linkPotential_rootedSection _ _
    rw [←hm]
    dsimp only [h] at hs ⊢
    linarith

def vacuumCoefficient (α : ℝ) : ℝ:=512+(9/2:ℝ)*α

theorem historyAction_noise_upper {α : ℝ} (hα : 0≤α) (n j : ℕ) (u : NoiseConfig n j) :
    historyAction n j α (1,fixedRootMap n j 1 u)≤vacuumCoefficient α*noisePotential n j u := by
  have hfine:=action_le_rootedDistance (1 : Field (scaleIndex n j))
    (finestField n j (fixedRootMap n j 1 u))
  have hU : WilsonBlockGauge.gaugeFix (finestField n j (fixedRootMap n j 1 u))=
      finestField n j (fixedRootMap n j 1 u) := by
    cases j with
    | zero=>exact SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField _ _ _
    | succ j=>rw [finest_fixed_one_succ];exact SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField _ _ _
  rw [rootedDistance_one _ hU] at hfine
  have hflat : SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n j) (1 : Field (scaleIndex n j))=0 := by
    simp only [SU2WilsonAssembly.ScaleTwo.totalAction_apply,Pi.one_apply,holonomy,
      one_mul,inv_one,SU2WilsonAssembly.Periodic.potential_one,sum_const_zero]
  rw [hflat,mul_zero,add_zero] at hfine
  have hm:=fixed_finest_distance_le_noise n j 1 u
  simp only [referenceFamily_one,Pi.one_apply,inv_one,mul_one] at hm
  have hp:=historyPenalty_noise_upper n j u
  have hp0:=linkPotential_nonneg (finestField n j (fixedRootMap n j 1 u))
  have hs:=mul_le_mul_of_nonneg_left (show historyPenalty n j (1,fixedRootMap n j 1 u)≤
      (9/2:ℝ)*noisePotential n j u by linarith only [hp,hp0]) hα
  change SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex (scaleIndex n j))
    (finestField n j (fixedRootMap n j 1 u))+α*historyPenalty n j (1,fixedRootMap n j 1 u)≤_
  change linkPotential (finestField n j (fixedRootMap n j 1 u))≤noisePotential n j u at hm
  unfold vacuumCoefficient
  nlinarith only [hfine,hm,hs]

def noiseMultiplicity : ℕ → ℕ
  | 0=>49
  | j+1=>noiseMultiplicity j+49*16^(j+1)

lemma noiseMultiplicity_pos (j : ℕ) : 0<noiseMultiplicity j := by
  induction j with
  | zero=>norm_num [noiseMultiplicity]
  | succ j ih=>exact Nat.add_pos_left ih _

lemma noiseMultiplicity_eq (j : ℕ) :
    (noiseMultiplicity j:ℝ)=(49/15:ℝ)*((16:ℝ)^(j+1)-1) := by
  induction j with
  | zero=>norm_num [noiseMultiplicity]
  | succ j ih=>
    simp only [noiseMultiplicity,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ih,pow_succ]
    ring

lemma card_sites_scale (n : ℕ) : ∀j,Fintype.card (Site 4 (scaleIndex n j))=
    16^j*Fintype.card (Site 4 n) := by
  intro j
  have hp : (2^j)^4=16^j:=by rw [←pow_mul,Nat.mul_comm j 4,pow_mul];norm_num
  simp only [Site,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  rw [scaleIndex_side,mul_pow,hp]

lemma card_root (n : ℕ) : Fintype.card (RootIndex n)=49*Fintype.card (Site 4 n) := by
  have h:=Fintype.card_congr (SU2WilsonAveragedFourier.rootCellEquiv n)
  rw [Fintype.card_prod,SU2WilsonAveragedFourier.freeCell_card] at h
  linarith

lemma card_noise (n : ℕ) : ∀j,Fintype.card (NoiseIndex n j)=
    noiseMultiplicity j*Fintype.card (Site 4 n) := by
  intro j
  induction j with
  | zero=>exact card_root n
  | succ j ih=>
    change Fintype.card (NoiseIndex n j ⊕ RootIndex (scaleIndex n (j+1)))=_
    rw [Fintype.card_sum,ih,card_root,card_sites_scale,noiseMultiplicity]
    ring

def oneLinkPartition (t : ℝ) : ℝ:=∫u : SU2,Real.exp (-t*potential u)

lemma oneLinkPartition_pos (t : ℝ) : 0<oneLinkPartition t :=
  WilsonBlockElimination.partition_pos volume ⟨fun u : SU2=>Real.exp (-t*potential u),by fun_prop⟩
    (fun _=>Real.exp_pos _)

lemma integral_noisePotential (n j : ℕ) (t : ℝ) :
    (∫u : NoiseConfig n j,Real.exp (-t*noisePotential n j u))=
      oneLinkPartition t^Fintype.card (NoiseIndex n j) := by
  have he (u : NoiseConfig n j) : Real.exp (-t*noisePotential n j u)=
      ∏i : NoiseIndex n j,Real.exp (-t*potential (u i)) := by
    rw [noisePotential,mul_sum,Real.exp_sum]
  simp_rw [he]
  simpa only [oneLinkPartition,prod_const,card_univ] using
    integral_fintype_prod_volume_eq_prod (fun _ : NoiseIndex n j=>fun u : SU2=>Real.exp (-t*potential u))

/-- The reference partition retains the actual Haar coordinates and every
normalizer. Only a one-link partition is used in the lower bound. -/
theorem relativeDensity_one_lower {α β : ℝ} (hα : 0<α) (j : ℕ)
    (hβ : normalizerThreshold α 1 j≤β) (n : ℕ) :
    oneLinkPartition (2*β*vacuumCoefficient α)^Fintype.card (NoiseIndex n j)≤
      relativeDensity n j β α 1 := by
  obtain ⟨hb,hcost⟩:=historyCost_multiplicative hα (by norm_num : (0:ℝ)<1) j hβ
  rw [←integral_noisePotential n j (2*β*vacuumCoefficient α),relativeDensity_eq_fixedIntegral]
  apply integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (by unfold noisePotential;fun_prop))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (by fun_prop))
  intro u
  change Real.exp (-(2*β*vacuumCoefficient α)*noisePotential n j u)≤
    Real.exp (-historyCost n j β α (1,fixedRootMap n j 1 u))
  apply Real.exp_le_exp.mpr
  have hc:=(hcost n 1 (fixedRootMap n j 1 u)).2
  have hh:=mul_le_mul_of_nonneg_left (historyAction_noise_upper hα.le n j u)
    (show 0≤2*β by positivity)
  nlinarith only [hc,hh]

theorem relativeDensity_extensive_upper {α β : ℝ} (hα : 0<α) (hβ : 0≤β)
    (n j : ℕ) (V : Field n) :
    relativeDensity n j β α V≤Real.exp (-β*localHistoryCoercivity α*SU2WilsonAssembly.ScaleTwo.totalAction n V) := by
  rw [←integral_exp_neg_historyCost]
  calc
    _ ≤ ∫_h : History n j,
        Real.exp (-β*localHistoryCoercivity α*SU2WilsonAssembly.ScaleTwo.totalAction n V)
          ∂historyMeasure n j := by
      apply integral_mono
        (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)) (integrable_const _)
      intro h
      apply Real.exp_le_exp.mpr
      have hc:=(historyCost_bounds n hβ hα.le j V h).1
      have hh:=mul_le_mul_of_nonneg_left (historyAction_extensive_lower hα n j (V,h)) hβ
      nlinarith only [hc,hh]
    _ = _ := by simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]

def scalarSublevel (α ε : ℝ) (j : ℕ) : Set SU2:=
  {u | 2*vacuumCoefficient α*potential u<ε/(2*(noiseMultiplicity j:ℝ))}

def scalarSublevelMass (α ε : ℝ) (j : ℕ) : ℝ:=(volume : Measure SU2).real (scalarSublevel α ε j)

lemma scalarSublevelMass_pos {ε : ℝ} (hε : 0<ε) (α : ℝ) (j : ℕ) :
    0<scalarSublevelMass α ε j := by
  have hm : (0:ℝ)<noiseMultiplicity j:=by exact_mod_cast noiseMultiplicity_pos j
  have ho : IsOpen (scalarSublevel α ε j):=isOpen_lt (by fun_prop) continuous_const
  have h1 : (1 : SU2)∈scalarSublevel α ε j := by
    change 2*vacuumCoefficient α*potential (1 : SU2)<_
    rw [SU2WilsonAssembly.Periodic.potential_one,mul_zero]
    exact div_pos hε (by positivity)
  exact ENNReal.toReal_pos (ho.measure_pos volume ⟨1,h1⟩).ne' (measure_ne_top _ _)

def vacuumThreshold (α ε : ℝ) (j : ℕ) : ℝ:=
  max (normalizerThreshold α 1 j)
    (max 1 (2*(noiseMultiplicity j:ℝ)*|Real.log (scalarSublevelMass α ε j)|/ε))

/-- A single SU(2) sublevel mass fixes the threshold, before any lattice volume. -/
theorem oneLink_pressure_le {α ε β : ℝ} (hε : 0<ε) (j : ℕ)
    (hβ : vacuumThreshold α ε j≤β) :
    0<β ∧ -Real.log (oneLinkPartition (2*β*vacuumCoefficient α))≤
      β*ε/(noiseMultiplicity j:ℝ) := by
  let m : ℝ:=noiseMultiplicity j
  let δ:=ε/(2*m)
  let c:=scalarSublevelMass α ε j
  have hm : 0<m:=by dsimp only [m];exact_mod_cast noiseMultiplicity_pos j
  have hδ : 0<δ:=div_pos hε (by positivity)
  have hc : 0<c:=scalarSublevelMass_pos hε α j
  have hb : 0<β:=(by norm_num : (0:ℝ)<1).trans_le
    ((le_max_left _ _).trans ((le_max_right _ _).trans hβ))
  have hbound : |Real.log c|≤β*δ := by
    have ht:=(le_max_right 1 (2*m*|Real.log c|/ε)).trans ((le_max_right _ _).trans hβ)
    have he : 2*m*|Real.log c|≤β*ε:=(div_le_iff₀ hε).mp ht
    dsimp only [δ]
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0<2*m)).mpr
    nlinarith only [he]
  have hi : Integrable (fun u : SU2=>Real.exp (-(2*β*vacuumCoefficient α)*potential u)) :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (by fun_prop)
  have ho : IsOpen (scalarSublevel α ε j):=isOpen_lt (by fun_prop) continuous_const
  have hz : c*Real.exp (-β*δ)≤oneLinkPartition (2*β*vacuumCoefficient α) := by
    have hx:=setIntegral_mono_on (integrable_const (Real.exp (-β*δ))).integrableOn hi.integrableOn
      ho.measurableSet (fun u hu=>Real.exp_le_exp.mpr ?_)
    · rw [setIntegral_const,smul_eq_mul] at hx
      exact hx.trans (setIntegral_le_integral hi (ae_of_all _ (fun u=>(Real.exp_pos _).le)))
    · have hu' : 2*vacuumCoefficient α*potential u≤δ:=le_of_lt hu
      have hh:=mul_le_mul_of_nonpos_left hu' (neg_nonpos.mpr hb.le)
      nlinarith only [hh]
  have hl:=Real.log_le_log (mul_pos hc (Real.exp_pos _)) hz
  rw [Real.log_mul hc.ne' (Real.exp_ne_zero _),Real.log_exp] at hl
  have hn:=neg_le_abs (Real.log c)
  refine ⟨hb,?_⟩
  have he : 2*(β*δ)=β*ε/m := by dsimp only [δ];ring
  change -Real.log (oneLinkPartition (2*β*vacuumCoefficient α))≤β*ε/m
  linarith only [hl,hn,hbound,he]

/-- The reference free-energy cost per coarse site is arbitrarily small
above an explicit threshold chosen before every spatial volume. -/
theorem reference_pressure_le {α ε β : ℝ} (hα : 0<α) (hε : 0<ε) (j : ℕ)
    (hβ : vacuumThreshold α ε j≤β) (n : ℕ) :
    -Real.log (relativeDensity n j β α 1)≤β*ε*(Fintype.card (Site 4 n):ℝ) := by
  have hnorm : normalizerThreshold α 1 j≤β:=(le_max_left _ _).trans hβ
  have hz:=relativeDensity_one_lower hα j hnorm n
  have hlog:=Real.log_le_log
    (pow_pos (oneLinkPartition_pos (2*β*vacuumCoefficient α)) _) hz
  rw [Real.log_pow] at hlog
  have hs:=(oneLink_pressure_le hε j hβ).2
  have hN : (0:ℝ)≤Fintype.card (NoiseIndex n j):=Nat.cast_nonneg _
  have hmul:=mul_le_mul_of_nonneg_left hs hN
  have hcard : (Fintype.card (NoiseIndex n j):ℝ)=
      (noiseMultiplicity j:ℝ)*(Fintype.card (Site 4 n):ℝ) := by rw [card_noise,Nat.cast_mul]
  have hm : (noiseMultiplicity j:ℝ)≠0:=Nat.cast_ne_zero.mpr (noiseMultiplicity_pos j).ne'
  have he : (Fintype.card (NoiseIndex n j):ℝ)*(β*ε/(noiseMultiplicity j:ℝ))=
      β*ε*(Fintype.card (Site 4 n):ℝ) := by rw [hcard];field_simp
  rw [he] at hmul
  linarith only [hlog,hmul]

/-- A uniform additive error per coarse site for the actual normalized
free energy. The threshold precedes volume and the retained field. -/
theorem generatedFreeEnergy_lower_per_volume {α ε β : ℝ} (hα : 0<α) (hε : 0<ε)
    (j : ℕ) (hβ : vacuumThreshold α ε j≤β) (n : ℕ) (V : Field n) :
    localHistoryCoercivity α*SU2WilsonAssembly.ScaleTwo.totalAction n V-
      ε*(Fintype.card (Site 4 n):ℝ)≤generatedFreeEnergy n j β α V/β := by
  have hb:=(oneLink_pressure_le hε j hβ).1
  have hn:=relativeDensity_extensive_upper hα hb.le n j V
  have hlog:=Real.log_le_log (relativeDensity_pos n j β α V) hn
  rw [Real.log_exp] at hlog
  have hden:=reference_pressure_le hα hε j hβ n
  rw [generatedFreeEnergy,Real.log_div (relativeDensity_pos n j β α V).ne'
    (relativeDensity_pos n j β α 1).ne']
  apply (le_div_iff₀ hb).mpr
  nlinarith only [hlog,hden]

def curvatureDensityThreshold (α θ : ℝ) (j : ℕ) : ℝ:=
  vacuumThreshold α (localHistoryCoercivity α*θ/2) j

/-- Actual nonlinear free-energy coercivity for a fixed positive curvature
density. This excludes neither isolated defects nor nontrivial flat holonomy. -/
theorem generatedFreeEnergy_lower_of_density {α θ β : ℝ} (hα : 0<α) (hθ : 0<θ)
    (j : ℕ) (hβ : curvatureDensityThreshold α θ j≤β) (n : ℕ) (V : Field n)
    (hV : θ*(Fintype.card (Site 4 n):ℝ)≤SU2WilsonAssembly.ScaleTwo.totalAction n V) :
    (localHistoryCoercivity α/2)*SU2WilsonAssembly.ScaleTwo.totalAction n V≤
      generatedFreeEnergy n j β α V/β := by
  have hk:=localHistoryCoercivity_pos hα
  have hε : 0<localHistoryCoercivity α*θ/2:=by positivity
  have he:=generatedFreeEnergy_lower_per_volume hα hε j hβ n V
  have hc:=mul_le_mul_of_nonneg_left hV (show 0≤localHistoryCoercivity α/2 by positivity)
  nlinarith only [he,hc]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedPressure
