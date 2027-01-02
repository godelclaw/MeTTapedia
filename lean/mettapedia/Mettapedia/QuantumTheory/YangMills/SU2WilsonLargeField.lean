import Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallFieldSpatial
import Mettapedia.QuantumTheory.YangMills.WilsonDyadicObservableFlow
import Mettapedia.QuantumTheory.YangMills.WilsonPatchGeometry
import Mettapedia.QuantumTheory.YangMills.WilsonPinnedIntegral
import Mettapedia.ProbabilityTheory.FiniteWitnesses
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Local reconstruction for Wilson fibers

The original normalized identity-fiber law supplies joint curvature tails.
Finite witnesses pay orientations, overlap and protective layers without an
independence hypothesis. Exact local Haar elimination retains the action,
Jacobian, vacuum factors, normalizers and shifted conditional means.

A fixed outer working chart and a thermal inner cutoff give local mixing
bounds beside protected good regions. The generated normalizer is resolved
into supported shells. Two replicas and conditional finite labels preserve
its full density. Disconnected marked contributions cancel by an exact local
replica swap; distinct-label support paths then sum the connected terms.
Original fourth moments pay the physical marks under this same law.

`conditional_plaquette_covariance_weighted_sum` bounds the complete covariance
row of beta-normalized plaquette energies under the original identity-fiber
law, including nearby and diagonal terms. Its positive rate, finite constant
and coupling threshold precede every volume and coupling. No whole-volume
small-chart conditioning remains, and a positive-variance plaquette survives.
For general retained fields, forced clipping preserves every local action
correction. The compact normalizer has supported shells outside a fixed,
clipped bad-curvature core, with exact conversion back to the small-Haar
integrals. Original-measure marked joint tails survive background-dependent protected
integration with the original coarse marginal. Explicit thermal parameters
pay the complete weighted support-incidence norm of relative defects,
curvature witnesses and normalizer shells. The full selected generated density
has an exact supported decomposition, and disconnected marked contributions
cancel under its normalized law at each fixed retained background.
`Retained.averaged_conditional_plaquette_covariance_weighted_sum` bounds the
coarse average of the absolute conditional covariance, including contacts,
with constants before volume and coupling. Exact covariance transport bounds
the discarded contribution and retains the covariance of transported means.
The composite scale-four fiber has the same absolute averaged spatial
control in namespace `TwoScale`. The conditional-covariance tower then bounds
the second discarded contribution for the actually transported original
plaquette marks under the complete first generated density.
`TwoScale.secondGenerated_conditional_covariance_weighted_sum` gives the
second-scale row; `TwoScale.plaquette_covariance_twoStep_remainder_weighted_sum`
bounds the total covariance change. Both retain the original normalizers and
nearby marks. Explicit rates, budgets and thresholds precede volume and
coupling. A coarse Wilson-loop pullback remains gauge invariant and nonconstant.
These fixed two-step bounds do not supply arbitrary-depth stability,
control of the final transported covariance, or weak-to-strong entrance.
-/

set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
noncomputable section
open MeasureTheory Finset
open scoped Classical BigOperators

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonLargeField
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge

lemma logarithmic_link_square_le (n : ℕ) (U : FineConfig n) (hU : blockField U=1)
    (l : Link 4 (doubleIndex n)) :
    ‖logChart (gaugeFix U l)‖^2≤512*∑p∈linkNeighborhood l,plaquetteAction p U := by
  have h := su2_gaugeFix_local_le U hU l
  change length (gaugeFix U l)^2≤64*∑p∈linkNeighborhood l,length (holonomy (fun i => U (linkAt p i)))^2 at h
  simp only [length_sq_potential,←plaquetteAction_apply,←Finset.mul_sum] at h
  have hlog := norm_logChart_sq_le_potential (gaugeFix U l)
  nlinarith

theorem exists_bad_plaquette_of_logarithmic_link (n : ℕ) (U : FineConfig n)
    (hU : blockField U=1) {r : ℝ} (hr : 0<r)
    (l : Link 4 (doubleIndex n)) (hl : r≤‖logChart (gaugeFix U l)‖) :
    ∃p∈linkNeighborhood l,r^2/4096≤plaquetteAction p U := by
  have h := logarithmic_link_square_le n U hU l
  by_contra hh
  push Not at hh
  have hn := card_linkNeighborhood_le l
  have hsum : (∑p∈linkNeighborhood l,plaquetteAction p U)<8*(r^2/4096) := by
    rcases (linkNeighborhood l).eq_empty_or_nonempty with he|he
    · simp only [he,Finset.sum_empty]
      positivity
    · apply (Finset.sum_lt_sum_of_nonempty he hh).trans_le
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  have hsq : r^2≤‖logChart (gaugeFix U l)‖^2 := sq_le_sq₀ hr.le (norm_nonneg _) |>.mpr hl
  nlinarith

theorem conditional_bad_logarithmic_links_le {r β : ℝ} (hr : 0<r)
    (hβ : plaquetteLargeFieldThreshold (r^2/4096)≤β) (n : ℕ)
    (S : Finset (Link 4 (doubleIndex n))) :
    (conditionalLaw n β 1).real {f | ∀l∈S,r≤‖logChart (gaugeFix (chart n (1,f)) l)‖}≤
      (8*Real.exp (-β*r^2/34359738368))^S.card := by
  have hb : 0<β := (plaquetteLargeFieldThreshold_pos _).trans_le hβ
  have hs : 0<r^2/4096 := by positivity
  have h := Mettapedia.ProbabilityTheory.FiniteWitnesses.measure_all_exists_le
    (conditionalLaw n β 1) linkNeighborhood
    (fun p => {f | r^2/4096≤plaquetteAction p (chart n (1,f))})
    card_linkNeighborhood_le neighborhood_incidence_le (by norm_num : 0<512)
    (c := β*(r^2/4096)/16384) (by positivity)
    (by
      intro T
      have h := conditional_bad_plaquettes_le_exp hs hβ n T
      have heq : -β * (r^2/4096) * (T.card : ℝ) / 16384 =
          -(β * (r^2/4096) / 16384) * (T.card : ℝ) := by ring
      rw [heq] at h
      exact h) S
  have hsub : {f : Fluctuation n | ∀l∈S,r≤‖logChart (gaugeFix (chart n (1,f)) l)‖}⊆
      {f | ∀l∈S,∃p∈linkNeighborhood l,r^2/4096≤plaquetteAction p (chart n (1,f))} := by
    intro f hf l hl
    exact exists_bad_plaquette_of_logarithmic_link n (chart n (1,f)) (block_chart n _) hr l (hf l hl)
  have hexp : -(β * (r^2/4096) / 16384) / 512 = -β*r^2/34359738368 := by ring
  norm_num only [Nat.cast_ofNat] at h
  rw [hexp] at h
  exact (measureReal_mono (μ := conditionalLaw n β 1) hsub).trans h

end Mettapedia.QuantumTheory.YangMills.SU2WilsonLargeField

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonLargeField
open StrongCouplingCrossing WilsonDyadicGeometry WilsonPatchGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.FiniteWitnesses Mettapedia.Combinatorics.PolymerGas

def ballCardBound (t : ℝ) : ℕ := ⌈Real.exp t*exponentialVolumeBound 4 1⌉₊+1
lemma ballCardBound_pos (t : ℝ) : 0<ballCardBound t := Nat.succ_pos _
lemma card_linkBall_bound {n : ℕ} (t : ℝ) (l : Link 4 n) : (linkBall t l).card≤ballCardBound t := by
  have h := (card_linkBall_le (by decide : 0<4) t l).trans (Nat.le_ceil _)
  have h' : (linkBall t l).card≤⌈Real.exp t*exponentialVolumeBound 4 1⌉₊ := by exact_mod_cast h
  exact h'.trans (Nat.le_succ _)
lemma ball_incidence_bound {n : ℕ} (t : ℝ) (k : Link 4 n) :
    Fintype.card {l : Link 4 n // k∈linkBall t l}≤ballCardBound t := by
  simpa only [Fintype.card_subtype,linkBall,Finset.mem_filter,Finset.mem_univ,true_and,dist_comm]
    using card_linkBall_bound t k

def badLinks (n : ℕ) (r : ℝ) (U : FineConfig n) : Finset (Link 4 (doubleIndex n)) :=
  Finset.univ.filter (fun l => r≤‖logChart (gaugeFix U l)‖)
/-- Two fine-lattice units protect the region from all large logarithmic links. -/
def protectedBad (n : ℕ) (r : ℝ) (U : FineConfig n) : Finset (Link 4 (doubleIndex n)) :=
  ballFamily 2 (badLinks n r U)
lemma mem_protectedBad (n : ℕ) (r : ℝ) (U : FineConfig n) (l : Link 4 (doubleIndex n)) :
    l∈protectedBad n r U ↔ ∃k∈linkBall 2 l,r≤‖logChart (gaugeFix U k)‖ := by
  simp only [protectedBad,ballFamily,Finset.mem_biUnion,badLinks,Finset.mem_filter,
    Finset.mem_univ,true_and,mem_linkBall]
  constructor
  · rintro ⟨k,hk,hd⟩
    exact ⟨k,by simpa only [dist_comm] using hd,hk⟩
  · rintro ⟨k,hd,hk⟩
    exact ⟨k,hk,by simpa only [dist_comm] using hd⟩

def linkCost (β r : ℝ) : ℝ := β*r^2/34359738368-Real.log 8
lemma linkActivity_pow (β r : ℝ) (k : ℕ) :
    (8*Real.exp (-β*r^2/34359738368))^k=Real.exp (-linkCost β r*k) := by
  have h : 8*Real.exp (-β*r^2/34359738368)=Real.exp (Real.log 8-β*r^2/34359738368) := by
    rw [Real.exp_sub,Real.exp_log (by norm_num : (0 : ℝ)<8),neg_mul,neg_div,Real.exp_neg,div_eq_mul_inv]
    simp only [div_eq_mul_inv]
  rw [h,←Real.exp_nat_mul]
  congr 1
  unfold linkCost
  ring

def regionActivity (β r : ℝ) : ℝ :=
  (ballCardBound 2 : ℝ)*Real.exp (-linkCost β r/ballCardBound 2)
lemma regionActivity_pos (β r : ℝ) : 0<regionActivity β r :=
  mul_pos (by exact_mod_cast ballCardBound_pos 2) (Real.exp_pos _)

theorem protectedBad_tail_le {r β : ℝ} (hr : 0<r)
    (hβ : plaquetteLargeFieldThreshold (r^2/4096)≤β) (hc : 0≤linkCost β r)
    (n : ℕ) (S : Finset (Link 4 (doubleIndex n))) :
    (conditionalLaw n β 1).real {f | ∀l∈S,l∈protectedBad n r (chart n (1,f))}≤
      (regionActivity β r)^S.card := by
  have h := measure_all_exists_le (conditionalLaw n β 1) (linkBall 2)
    (fun k => {f | r≤‖logChart (gaugeFix (chart n (1,f)) k)‖})
    (card_linkBall_bound 2) (ball_incidence_bound 2) (ballCardBound_pos 2) hc
    (by
      intro T
      rw [←linkActivity_pow]
      exact conditional_bad_logarithmic_links_le hr hβ n T) S
  simpa only [mem_protectedBad,regionActivity,Set.mem_ofPred_eq] using h

/-- Connectivity uses the original link pseudometric, including direction
labels at the same site. -/
def regionGraph (n : ℕ) : SimpleGraph (Link 4 (doubleIndex n)) where
  Adj l k := l≠k ∧ dist l k≤1
  symm := ⟨by intro l k h;exact ⟨h.1.symm,by simpa only [dist_comm] using h.2⟩⟩
  loopless := ⟨by intro l h;exact h.1 rfl⟩
lemma regionGraph_degree (n : ℕ) (l : Link 4 (doubleIndex n)) :
    (regionGraph n).degree l≤ballCardBound 1 := by
  apply (Finset.card_le_card (s := (regionGraph n).neighborFinset l) (t := linkBall 1 l) ?_).trans
    (card_linkBall_bound 1 l)
  intro k hk
  exact mem_linkBall.mpr (((regionGraph n).mem_neighborFinset l k).mp hk).2

def regionEntropy : ℝ := ((ballCardBound 1 : ℝ)+1)^2*(ballCardBound 2 : ℝ)
lemma regionEntropy_one_le : 1≤regionEntropy := by
  have h1 : (1 : ℝ)≤ballCardBound 1 := by exact_mod_cast ballCardBound_pos 1
  have h2 : (1 : ℝ)≤ballCardBound 2 := by exact_mod_cast ballCardBound_pos 2
  unfold regionEntropy
  nlinarith [sq_nonneg (ballCardBound 1 : ℝ)]
lemma regionEntropy_pos : 0<regionEntropy := zero_lt_one.trans_le regionEntropy_one_le

/-- A volume-independent threshold paying orientation, witness, collar and
connected-set entropy. -/
def reconstructionThreshold (r : ℝ) : ℝ :=
  max (plaquetteLargeFieldThreshold (r^2/4096))
    (34359738368*(Real.log 8+(ballCardBound 2 : ℝ)*(Real.log regionEntropy+1))/r^2)
lemma reconstructionThreshold_pos (r : ℝ) : 0<reconstructionThreshold r :=
  (plaquetteLargeFieldThreshold_pos _).trans_le (le_max_left _ _)
lemma linkCost_lower {r β : ℝ} (hr : 0<r) (hβ : reconstructionThreshold r≤β) :
    (ballCardBound 2 : ℝ)*(Real.log regionEntropy+1)≤linkCost β r := by
  have h := (div_le_iff₀ (sq_pos_of_pos hr)).mp ((le_max_right _ _).trans hβ)
  unfold linkCost
  linarith
lemma linkCost_nonneg {r β : ℝ} (hr : 0<r) (hβ : reconstructionThreshold r≤β) :
    0≤linkCost β r :=
  (mul_nonneg (Nat.cast_nonneg _) (by linarith [Real.log_nonneg regionEntropy_one_le])).trans (linkCost_lower hr hβ)

theorem region_suppression_beats_counting {r β : ℝ} (hr : 0<r)
    (hβ : reconstructionThreshold r≤β) :
    ((ballCardBound 1 : ℝ)+1)^2*regionActivity β r≤Real.exp (-1) := by
  have hB : (0 : ℝ)<ballCardBound 2 := by exact_mod_cast ballCardBound_pos 2
  have h := linkCost_lower hr hβ
  have he : -linkCost β r/(ballCardBound 2 : ℝ)≤-(Real.log regionEntropy+1) := by
    apply (div_le_iff₀ hB).mpr
    nlinarith
  calc
    _ = regionEntropy*Real.exp (-linkCost β r/ballCardBound 2) := by unfold regionActivity regionEntropy;ring
    _ ≤ regionEntropy*Real.exp (-(Real.log regionEntropy+1)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) regionEntropy_pos.le
    _ = Real.exp (Real.log regionEntropy)*Real.exp (-(Real.log regionEntropy+1)) := by rw [Real.exp_log regionEntropy_pos]
    _ = Real.exp (-1) := by rw [←Real.exp_add];congr 1;ring

theorem protectedBad_connected_layer_le {r β : ℝ} (hr : 0<r)
    (hβ : reconstructionThreshold r≤β) (n : ℕ) (root : Link 4 (doubleIndex n)) (k : ℕ) :
    (∑S∈rootedConnectedSets (regionGraph n) root k,
      (conditionalLaw n β 1).real {f | ∀l∈S,l∈protectedBad n r (chart n (1,f))})≤Real.exp (-(k : ℝ)) := by
  have h := connected_layer_le (conditionalLaw n β 1) (regionGraph n) (regionGraph_degree n)
    (fun l => {f | l∈protectedBad n r (chart n (1,f))}) (regionActivity_pos β r).le
    (protectedBad_tail_le hr ((le_max_left _ _).trans hβ) (linkCost_nonneg hr hβ) n) root k
  apply h.trans
  have hp := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (regionActivity_pos β r).le)
    (region_suppression_beats_counting hr hβ) k
  apply hp.trans_eq
  rw [←Real.exp_nat_mul]
  congr 1
  ring
open StrongCouplingCrossing WilsonDyadicGeometry WilsonPatchGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open SU2WilsonSmallField

def workingRadius : ℝ := fluctuationRadius/2
lemma workingRadius_pos : 0<workingRadius := div_pos fluctuationRadius_pos (by norm_num)
lemma workingRadius_le : workingRadius≤fluctuationRadius := by
  unfold workingRadius
  linarith [fluctuationRadius_pos]

def rootedLogField (n : ℕ) (U : FineConfig n) : LogField n :=
  fun l => logChart (gaugeFix U l.val.val)
def goodRegion (n : ℕ) (r : ℝ) (U : FineConfig n) : Finset (CoTreeLink n) :=
  Finset.univ.filter (fun l => l.val.val∉protectedBad n r U)

lemma goodRegion_norm_lt (n : ℕ) (r : ℝ) (U : FineConfig n)
    (l : CoTreeLink n) (hl : l∈goodRegion n r U) : ‖rootedLogField n U l‖<r := by
  apply lt_of_not_ge
  intro h
  apply (Finset.mem_filter.mp hl).2
  apply (mem_protectedBad n r U l.val.val).mpr
  exact ⟨l.val.val,mem_linkBall.mpr (by simp),h⟩

/-- A good region has a small interaction collar. The distance-two protection
leaves a full unit of room beyond the interaction range. -/
lemma goodRegion_collar_norm_lt (n : ℕ) (r : ℝ) (U : FineConfig n)
    (s : Finset (CoTreeLink n)) (hs : s⊆goodRegion n r U)
    (k : CoTreeLink n) (hk : k∈interactionCollar n s) : ‖rootedLogField n U k‖<r := by
  obtain ⟨_,l,hl,hd⟩ := (mem_interactionCollar n s k).mp hk
  apply lt_of_not_ge
  intro h
  apply (Finset.mem_filter.mp (hs hl)).2
  apply (mem_protectedBad n r U l.val.val).mpr
  exact ⟨k.val.val,mem_linkBall.mpr (hd.trans (by norm_num)),h⟩

/-- The good-region geometry discharges the small-collar tensorization
hypotheses. Distant logarithmic coordinates retain their original values. -/
theorem goodRegion_approximate_tensorization {β r : ℝ}
    (hβ : couplingThreshold≤β) (hr : 0<r) (hrr : r≤fluctuationRadius)
    (n : ℕ) (U : FineConfig n) (s : Finset (CoTreeLink n)) (hs : s⊆goodRegion n r U)
    (F : (s → Vector) → ℝ)
    (hF : MemLp F 2 (frozenSmallFieldLaw n β r s (rootedLogField n U))) :
    ProbabilityTheory.variance F (frozenSmallFieldLaw n β r s (rootedLogField n U))≤
      tensorizationConstant*(∑c : Fin 4 × ZMod 2,ProbabilityTheory.variance
        (F-MeasureTheory.condExp (frozenColourOutside n s c)
          (frozenSmallFieldLaw n β r s (rootedLogField n U)) F)
        (frozenSmallFieldLaw n β r s (rootedLogField n U))) :=
  frozenSmallFieldLaw_approximate_tensorization_of_collar n hβ hr hrr s (rootedLogField n U)
    (fun k _ => norm_logChart_lt_pi _) (fun k hk =>
      (goodRegion_collar_norm_lt n r U s hs k hk).le.trans (by linarith)) F hF


open StrongCouplingCrossing WilsonDyadicGeometry WilsonPatchGeometry WilsonBlockGauge
open WilsonBlockElimination SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.ConditionalMoments Mettapedia.Combinatorics.PolymerGas

/-- A fourth-moment energy budget, independent of volume and coupling. -/
def energySquareBudget : ℝ := Real.sqrt (24*thermalSourceBudget/thermalSourceScale^4)
lemma energySquareBudget_pos : 0<energySquareBudget := by
  apply Real.sqrt_pos.mpr
  exact div_pos (mul_pos (by norm_num) thermalSourceBudget_pos) (pow_pos thermalSourceScale_pos _)
lemma energySquareBudget_sq : energySquareBudget^2=24*thermalSourceBudget/thermalSourceScale^4 := by
  apply Real.sq_sqrt
  exact div_nonneg (mul_nonneg (by norm_num) thermalSourceBudget_pos.le) (pow_nonneg thermalSourceScale_pos.le _)

lemma regionActivity_le_half_sq (β r : ℝ) : regionActivity β r≤regionActivity (β/2) r^2 := by
  have hB : (1 : ℝ)≤ballCardBound 2 := by exact_mod_cast ballCardBound_pos 2
  have hB0 : (0 : ℝ)<ballCardBound 2 := zero_lt_one.trans_le hB
  have hc : 2*linkCost (β/2) r≤linkCost β r := by
    unfold linkCost
    linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤8)]
  calc
    _ ≤ (ballCardBound 2 : ℝ)*Real.exp (2*(-linkCost (β/2) r/ballCardBound 2)) := by
      apply mul_le_mul_of_nonneg_left _ hB0.le
      apply Real.exp_le_exp.mpr
      apply (div_le_iff₀ hB0).mpr
      rw [mul_assoc,div_mul_cancel₀ _ hB0.ne']
      simpa only [mul_neg] using neg_le_neg hc
    _ ≤ (ballCardBound 2 : ℝ)^2*Real.exp (2*(-linkCost (β/2) r/ballCardBound 2)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      nlinarith
    _ = _ := by unfold regionActivity;rw [mul_pow,←Real.exp_nat_mul];norm_num

/-- An energy insertion pays half the large-field exponent. The stronger
threshold remains fixed before the volume and selected set. -/
theorem protectedBad_energy_square_le {r β : ℝ} (hr : 0<r)
    (hβ : 2*reconstructionThreshold r≤β) (n : ℕ)
    (S : Finset (Link 4 (doubleIndex n))) (p : Plaquette 4 (doubleIndex n)) :
    (∫f in {f | ∀l∈S,l∈protectedBad n r (chart n (1,f))},
      (β*plaquetteAction p (chart n (1,f)))^2 ∂conditionalLaw n β 1)≤
      energySquareBudget*(regionActivity (β/2) r)^S.card := by
  have hbhalf : reconstructionThreshold r≤β/2 := by linarith
  have hb0 : 0<β := by linarith [reconstructionThreshold_pos r]
  have hb : reconstructionThreshold r≤β := by linarith [reconstructionThreshold_pos r]
  let E := {f : Fluctuation n | ∀l∈S,l∈protectedBad n r (chart n (1,f))}
  have hc : Continuous (fun f : Fluctuation n => chart n (1,f)) :=
    (PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp (continuous_const.prodMk continuous_id)
  have hF : MemLp (fun f : Fluctuation n => (β*plaquetteAction p (chart n (1,f)))^2) 2 (conditionalLaw n β 1) :=
    (show Continuous (fun f : Fluctuation n => (β*plaquetteAction p (chart n (1,f)))^2) by fun_prop).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfourth : (∫f,(β*plaquetteAction p (chart n (1,f)))^4 ∂conditionalLaw n β 1)≤energySquareBudget^2 := by
    rw [energySquareBudget_sq]
    simpa only [show (Nat.factorial 4 : ℝ)=24 by norm_num] using conditional_scaled_plaquette_moment_le n hb0 4 p
  have h := setIntegral_abs_le_sqrt hF E
  simp only [abs_sq,←pow_mul] at h
  norm_num only [Nat.reduceMul] at h
  apply h.trans
  apply mul_le_mul
  · exact (Real.sqrt_le_sqrt hfourth).trans_eq (Real.sqrt_sq energySquareBudget_pos.le)
  · have ht := (protectedBad_tail_le hr ((le_max_left _ _).trans hb) (linkCost_nonneg hr hb) n S).trans
      (pow_le_pow_left₀ (regionActivity_pos β r).le (regionActivity_le_half_sq β r) S.card)
    apply (Real.sqrt_le_sqrt ht).trans_eq
    have he : (regionActivity (β/2) r^2)^S.card=((regionActivity (β/2) r)^S.card)^2 := by ring
    rw [he,Real.sqrt_sq (pow_nonneg (regionActivity_pos (β/2) r).le _)]
  · exact Real.sqrt_nonneg _
  · exact energySquareBudget_pos.le

/-- Connected bad regions remain summable with an actual normalized Wilson
energy-square insertion. No conditional tail hypothesis is introduced. -/
theorem protectedBad_energy_connected_layer_le {r β : ℝ} (hr : 0<r)
    (hβ : 2*reconstructionThreshold r≤β) (n : ℕ) (root : Link 4 (doubleIndex n))
    (k : ℕ) (p : Plaquette 4 (doubleIndex n)) :
    (∑S∈rootedConnectedSets (regionGraph n) root k,
      ∫f in {f | ∀l∈S,l∈protectedBad n r (chart n (1,f))},
        (β*plaquetteAction p (chart n (1,f)))^2 ∂conditionalLaw n β 1)≤
      energySquareBudget*Real.exp (-(k : ℝ)) := by
  have hbhalf : reconstructionThreshold r≤β/2 := by linarith
  let C := rootedConnectedSets (regionGraph n) root k
  have hS (S : Finset (Link 4 (doubleIndex n))) (hS : S∈C) :=
    protectedBad_energy_square_le hr hβ n S p
  have hcard : ∀S∈C,S.card=k := by intro S hS;exact (Finset.mem_filter.mp hS).2.2.1
  have hs : (∑S∈C,∫f in {f | ∀l∈S,l∈protectedBad n r (chart n (1,f))},
      (β*plaquetteAction p (chart n (1,f)))^2 ∂conditionalLaw n β 1)≤
      (C.card : ℝ)*(energySquareBudget*(regionActivity (β/2) r)^k) := by
    calc
      _ ≤ ∑S∈C,energySquareBudget*(regionActivity (β/2) r)^k := by
        apply Finset.sum_le_sum
        intro S hmem
        simpa only [hcard S hmem] using hS S hmem
      _ = _ := by simp
  apply hs.trans
  calc
    _ ≤ (((ballCardBound 1 : ℝ)+1)^(2*k))*(energySquareBudget*(regionActivity (β/2) r)^k) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg energySquareBudget_pos.le (pow_nonneg (regionActivity_pos _ _).le _))
      exact_mod_cast card_rootedConnectedSets_le (regionGraph n) (regionGraph_degree n) root k
    _ = energySquareBudget*(((ballCardBound 1 : ℝ)+1)^2*regionActivity (β/2) r)^k := by
      rw [mul_pow,←pow_mul];ring
    _ ≤ energySquareBudget*(Real.exp (-1))^k := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (regionActivity_pos _ _).le)
        (region_suppression_beats_counting hr hbhalf) k) energySquareBudget_pos.le
    _ = _ := by rw [←Real.exp_nat_mul];congr 2;ring


open WilsonBlockElimination WilsonPinnedIntegral SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.ConditionalMoments
open scoped Classical BigOperators

/-- Only selected independent group coordinates are restricted to the chart.
The exterior is unrestricted. -/
def coordinateSmallSet (n : ℕ) (r : ℝ) (s : Finset (CoTreeLink n)) : Set (Field n) :=
  Set.univ.pi (fun l => if l∈s then chartBall r else Set.univ)
lemma measurableSet_coordinateSmallSet (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi)
    (s : Finset (CoTreeLink n)) : MeasurableSet (coordinateSmallSet n r s) := by
  apply MeasurableSet.univ_pi
  intro l
  by_cases hl : l∈s
  · simpa only [hl,↓reduceIte] using measurableSet_chartBall hrπ
  · simp only [hl,↓reduceIte,MeasurableSet.univ]

def localHaar (n : ℕ) (r : ℝ) (s : Finset (CoTreeLink n)) : Measure (Field n) :=
  Measure.pi (fun l => if l∈s then smallHaar r else su2Haar)
lemma localHaar_probability (n : ℕ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (s : Finset (CoTreeLink n)) : IsProbabilityMeasure (localHaar n r s) := by
  have := smallHaar_probability hr hrπ
  have (l : CoTreeLink n) : IsProbabilityMeasure (if l∈s then smallHaar r else su2Haar) := by
    split_ifs <;> infer_instance
  unfold localHaar
  infer_instance

lemma localHaar_eq_cond (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi) (s : Finset (CoTreeLink n)) :
    localHaar n r s=ProbabilityTheory.cond (volume : Measure (Field n)) (coordinateSmallSet n r s) := by
  rw [coordinateSmallSet,MeasureTheory.volume_pi,cond_pi_rectangle]
  · unfold localHaar
    congr 1
    funext l
    by_cases hl : l∈s
    · simp only [hl,↓reduceIte,smallHaar]
      rfl
    · simp only [hl,↓reduceIte,ProbabilityTheory.cond_univ]
      rfl
  · intro l
    split_ifs
    · exact measurableSet_chartBall hrπ
    · exact MeasurableSet.univ

lemma coordinateSmallSet_real_pos (n : ℕ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (s : Finset (CoTreeLink n)) : 0<(volume : Measure (Field n)).real (coordinateSmallSet n r s) := by
  have hi := localHaar_probability n hr hrπ s
  have hne : (volume : Measure (Field n)) (coordinateSmallSet n r s)≠0 := by
    intro hz
    have he : localHaar n r s=0 := by
      rw [localHaar_eq_cond n hrπ s,ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hz]
    have h := (measure_univ : localHaar n r s Set.univ=1)
    rw [he] at h
    simp at h
  exact ENNReal.toReal_pos hne (measure_ne_top _ _)

/-- The selected-event Wilson law has an explicit conditioned Haar reference;
its weight is still the original reduced Wilson density. -/
theorem selectedLaw_eq (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (s : Finset (CoTreeLink n)) :
    ProbabilityTheory.cond (reducedLaw n β 1) (coordinateSmallSet n r s)=
      normalizedLaw (localHaar n r s) (reducedWeight n β 1) := by
  rw [reducedLaw,cond_normalizedLaw volume (reducedWeight n β 1) (reducedWeight_pos n β 1)
    (measurableSet_coordinateSmallSet n hrπ s),
    ←localHaar_eq_cond n hrπ s]

/-- The exact joint density for integrating the selected coordinates. Dummy
coordinates have probability one and introduce no volume factor. -/
def regionWeight (n : ℕ) (β : ℝ) (s : Finset (CoTreeLink n)) : C(Field n × Field n,ℝ) :=
  (reducedWeight n β 1).comp (pinMap sᶜ)
lemma regionWeight_pos (n : ℕ) (β : ℝ) (s : Finset (CoTreeLink n)) (p : Field n × Field n) :
    0<regionWeight n β s p := reducedWeight_pos n β 1 _

def regionJointLaw (n : ℕ) (β r : ℝ) (s : Finset (CoTreeLink n)) : Measure (Field n × Field n) :=
  normalizedLaw ((volume : Measure (Field n)).prod (Measure.pi (fun _ : CoTreeLink n => smallHaar r)))
    (regionWeight n β s)

/-- Pushing the exact joint integration state to the assembled field gives
the original Wilson law conditioned only on the selected coordinate event. -/
theorem measurePreserving_regionJointLaw (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r≤Real.pi) (s : Finset (CoTreeLink n)) :
    MeasurePreserving (fun p : Field n × Field n => pin sᶜ p.1 p.2)
      (regionJointLaw n β r s)
      (ProbabilityTheory.cond (reducedLaw n β 1) (coordinateSmallSet n r s)) := by
  have := smallHaar_probability hr hrπ
  have := localHaar_probability n hr hrπ s
  have hm : MeasurePreserving (fun p : Field n × Field n => pin sᶜ p.1 p.2)
      ((volume : Measure (Field n)).prod (Measure.pi (fun _ : CoTreeLink n => smallHaar r)))
      (localHaar n r s) := by
    have h := measurePreserving_pin_mixed su2Haar (smallHaar r) sᶜ
    simp only [Finset.mem_compl,ite_not] at h
    rw [MeasureTheory.volume_pi]
    exact h
  rw [selectedLaw_eq n β hr hrπ s,regionJointLaw,
    normalizedLaw_eq_tilted_log _ _ (regionWeight_pos n β s),
    normalizedLaw_eq_tilted_log _ _ (reducedWeight_pos n β 1)]
  exact measurePreserving_tilted_measurable hm (fun v => Real.log (reducedWeight n β 1 v))
    (reducedWeight n β 1).continuous.measurable.log


lemma reduced_logCoordinate_memLp (n : ℕ) (β : ℝ) (l : CoTreeLink n) :
    MemLp (fun v : Field n => logChart (v l)) 2 (reducedLaw n β 1) := by
  apply MemLp.of_bound (measurable_logChart.comp (measurable_pi_apply l)).aestronglyMeasurable Real.pi
  exact ae_of_all _ (fun v => (norm_logChart_lt_pi (v l)).le)

lemma reduced_logCoordinate_secondMoment_le (n : ℕ) {β : ℝ} (hβ : 0<β) (l : CoTreeLink n) :
    (∫v,β*‖logChart (v l)‖^2 ∂reducedLaw n β 1)≤2*thermalLinkBudget := by
  let F : C(Field n,ℝ) := ⟨fun v => β*length (sectionField n 1 v l.val.val)^2,by fun_prop⟩
  have hi := (reduced_logCoordinate_memLp n β l).norm.integrable_sq.const_mul β
  have hF : Integrable (fun v => 2*F v) (reducedLaw n β 1) :=
    (integrable_continuous _ F).const_mul 2
  have hbound : (∫v,β*‖logChart (v l)‖^2 ∂reducedLaw n β 1)≤∫v,2*F v ∂reducedLaw n β 1 := by
    apply integral_mono hi hF
    intro v
    have he : sectionField n 1 v l.val.val=v l := by
      simp only [sectionField,chart_unused,rawJoin_cotree n (1,1) v l.val l.property]
    change β*‖logChart (v l)‖^2≤2*(β*length (sectionField n 1 v l.val.val)^2)
    rw [he,length_sq_potential]
    nlinarith [mul_le_mul_of_nonneg_left (norm_logChart_sq_le_potential (v l)) hβ.le]
  apply hbound.trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (reduced_scaled_link_mean_square_le n hβ l.val.val) (by norm_num)

lemma regionJointLaw_probability (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (s : Finset (CoTreeLink n)) : IsProbabilityMeasure (regionJointLaw n β r s) := by
  have := smallHaar_probability hr hrπ
  exact isProbabilityMeasure_normalizedLaw _ _ (regionWeight_pos n β s)

/-- Conditional mean-square budgets are paid under the actual joint region
law, with the original probability of selecting the region retained. -/
theorem regionJointLaw_mean_budget (n : ℕ) {β r : ℝ} (hβ : 0<β)
    (hr : 0<r) (hrπ : r≤Real.pi) (s : Finset (CoTreeLink n)) (l : CoTreeLink n)
    (m : MeasurableSpace (Field n × Field n)) (hm : m ≤ MeasurableSpace.prod MeasurableSpace.pi MeasurableSpace.pi) :
    (reducedLaw n β 1).real (coordinateSmallSet n r s)*
      (∫p,β*‖MeasureTheory.condExp m (regionJointLaw n β r s)
        (fun q : Field n × Field n => logChart (pin sᶜ q.1 q.2 l)) p‖^2 ∂regionJointLaw n β r s)
      ≤2*thermalLinkBudget := by
  let : MeasurableSpace (Field n × Field n) := MeasurableSpace.prod MeasurableSpace.pi MeasurableSpace.pi
  have := regionJointLaw_probability n β hr hrπ s
  have h := event_weighted_transport_condExp_norm_sq_le
    (measurePreserving_regionJointLaw n β hr hrπ s) (measurableSet_coordinateSmallSet n hrπ s)
    hm (reduced_logCoordinate_memLp n β l)
  rw [integral_const_mul]
  calc
    _ = β*((reducedLaw n β 1).real (coordinateSmallSet n r s)*
        (∫p,‖MeasureTheory.condExp m (regionJointLaw n β r s)
          (fun q : Field n × Field n => logChart (pin sᶜ q.1 q.2 l)) p‖^2 ∂regionJointLaw n β r s)) := by ring
    _ ≤ β*(∫v,‖logChart (v l)‖^2 ∂reducedLaw n β 1) := mul_le_mul_of_nonneg_left h hβ.le
    _ = ∫v,β*‖logChart (v l)‖^2 ∂reducedLaw n β 1 := (integral_const_mul _ _).symm
    _ ≤ _ := reduced_logCoordinate_secondMoment_le n hβ l

/-- Transported marks are paid under the explicitly generated exterior
weight. The selecting probability belongs to the original reduced Wilson law. -/
theorem regionProject_square_budget (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r≤Real.pi) (s : Finset (CoTreeLink n)) (F : C(Field n,ℝ)) :
    let _ := smallHaar_probability hr hrπ
    let ν := Measure.pi (fun _ : CoTreeLink n => smallHaar r)
    (reducedLaw n β 1).real (coordinateSmallSet n r s)*
      expectation volume (marginal ν (regionWeight n β s))
        ((project ν (regionWeight n β s) (regionWeight_pos n β s) (F.comp (pinMap sᶜ)))^2)
      ≤∫v in coordinateSmallSet n r s,(F v)^2 ∂reducedLaw n β 1 := by
  have := smallHaar_probability hr hrπ
  let ν := Measure.pi (fun _ : CoTreeLink n => smallHaar r)
  dsimp only
  apply (mul_le_mul_of_nonneg_left
    (expectation_project_sq_le volume ν (regionWeight n β s) (regionWeight_pos n β s)
      (F.comp (pinMap sᶜ))) (measureReal_nonneg)).trans
  have he : expectation (volume.prod ν) (regionWeight n β s) ((F.comp (pinMap sᶜ))^2)=
      ∫v,(F v)^2 ∂ProbabilityTheory.cond (reducedLaw n β 1) (coordinateSmallSet n r s) := by
    rw [←integral_normalizedLaw _ _ (regionWeight_pos n β s)]
    have hm := measurePreserving_regionJointLaw n β hr hrπ s
    have hi := integral_map (μ := regionJointLaw n β r s) hm.measurable.aemeasurable
      ((F.continuous.pow 2).aestronglyMeasurable)
    rw [hm.map_eq] at hi
    exact hi.symm
  rw [he,integral_cond_mul (measurableSet_coordinateSmallSet n hrπ s)]

open Mettapedia.ProbabilityTheory.LogConcave

def coordinateBad (n : ℕ) (r : ℝ) (A : LogField n) : Finset (CoTreeLink n) :=
  Finset.univ.filter (fun l => r≤‖A l‖)

/-- At retained identity, every rooted skeleton or tree link is the identity.
The existing bad-link pattern therefore consists exactly of bad independent
coordinates, rather than an additional curvature conditioning constraint. -/
lemma badLinks_sectionConfig (n : ℕ) {r : ℝ} (hr : 0<r) (A : LogField n)
    (hA : ∀l,‖A l‖<Real.pi) :
    badLinks n r (sectionConfig n 1 A)=
      (coordinateBad n r A).image (fun l => l.val.val) := by
  have hc (l : CoTreeLink n) :
      logChart (gaugeFix (sectionConfig n 1 A) l.val.val)=A l := by
    change logChart (gaugeFix (sectionField n 1 (expField n A)) l.val.val)=_
    rw [gaugeFix_sectionField]
    change logChart (sectionConfig n 1 A l.val.val)=_
    rw [sectionConfig_identity,extendField_unused,dite_eq_right l.property,logChart_expChart (hA l)]
  ext k
  constructor
  · intro hk
    have hk' : r≤‖logChart (gaugeFix (sectionConfig n 1 A) k)‖ := (Finset.mem_filter.mp hk).2
    change r≤‖logChart (gaugeFix (sectionField n 1 (expField n A)) k)‖ at hk'
    rw [gaugeFix_sectionField] at hk'
    change r≤‖logChart (sectionConfig n 1 A k)‖ at hk'
    rw [sectionConfig_identity] at hk'
    obtain ⟨t,rfl⟩ := (blockIndexEquiv 4 n).surjective k
    rcases t with (i|i)|j
    · simpa only [blockIndexEquiv_first,extendField_first,expChart_zero,logChart_one,norm_zero,not_le.mpr hr] using hk'
    · simpa only [blockIndexEquiv_second,extendField_second,expChart_zero,logChart_one,norm_zero,not_le.mpr hr] using hk'
    · rw [blockIndexEquiv_unused,extendField_unused] at hk'
      by_cases ht : IsTree j.val
      · simp only [dite_eq_left ht,expChart_zero,logChart_one,norm_zero,not_le.mpr hr] at hk'
      · simp only [dite_eq_right ht,logChart_expChart (hA ⟨j,ht⟩)] at hk'
        exact Finset.mem_image.mpr ⟨⟨j,ht⟩,by simpa only [coordinateBad,Finset.mem_filter,Finset.mem_univ,true_and] using hk',by simp⟩
  · intro hk
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hk
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [hc]
    exact (Finset.mem_filter.mp hl).2

/-- Updating selected good coordinates within the ball preserves their
entire independent bad pattern. -/
lemma coordinateBad_freeze (n : ℕ) {r : ℝ}
    (s : Finset (CoTreeLink n)) (b : LogField n) (hb : ∀l∈s,‖b l‖<r)
    (A : s → Vector) (hA : ‖A‖<r) :
    coordinateBad n r (freezeCoordinates s b A)=coordinateBad n r b := by
  ext l
  simp only [coordinateBad,Finset.mem_filter,Finset.mem_univ,true_and,freezeCoordinates_apply]
  by_cases hl : l∈s
  · simp only [dite_eq_left hl,not_le.mpr (hb l hl),not_le.mpr ((norm_le_pi_norm A ⟨l,hl⟩).trans_lt hA)]
  · simp only [dite_eq_right hl]

open MeasureTheory Set SU2WilsonCoordinates SU2WilsonSmallField SU2WilsonBlockPilot
open SU2WilsonAssembly.ScaleTwo.TreeGauge WilsonPinnedIntegral WilsonBlockElimination
open Mettapedia.ProbabilityTheory.ConditionalMoments
open scoped Classical

def patternSet (n : ℕ) (r : ℝ) (B : Finset (CoTreeLink n)) : Set (Field n) :=
  Set.univ.pi (fun l => if l∈B then (chartBall r)ᶜ else chartBall r)
lemma measurableSet_patternSet (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi) (B : Finset (CoTreeLink n)) :
    MeasurableSet (patternSet n r B) := by
  apply MeasurableSet.univ_pi
  intro l
  split_ifs
  · exact (measurableSet_chartBall hrπ).compl
  · exact measurableSet_chartBall hrπ

def patternCoordinateHaar (n : ℕ) (r : ℝ) (B : Finset (CoTreeLink n)) (l : CoTreeLink n) : Measure SU2 :=
  ProbabilityTheory.cond su2Haar (if l∈B then (chartBall r)ᶜ else chartBall r)
lemma patternCoordinateHaar_probability (n : ℕ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (B : Finset (CoTreeLink n)) (l : CoTreeLink n) : IsProbabilityMeasure (patternCoordinateHaar n r B l) := by
  unfold patternCoordinateHaar
  split_ifs
  · exact ProbabilityTheory.cond_isProbabilityMeasure (chartBall_compl_pos hr.le hrπ).ne'
  · exact smallHaar_probability hr hrπ.le

def patternHaar (n : ℕ) (r : ℝ) (B : Finset (CoTreeLink n)) : Measure (Field n) :=
  Measure.pi (patternCoordinateHaar n r B)
lemma patternHaar_probability (n : ℕ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (B : Finset (CoTreeLink n)) : IsProbabilityMeasure (patternHaar n r B) := by
  have := patternCoordinateHaar_probability n hr hrπ B
  unfold patternHaar
  infer_instance

lemma patternHaar_eq_cond (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi) (B : Finset (CoTreeLink n)) :
    patternHaar n r B=ProbabilityTheory.cond (volume : Measure (Field n)) (patternSet n r B) := by
  rw [patternSet,MeasureTheory.volume_pi,cond_pi_rectangle]
  · rfl
  · intro l
    split_ifs
    · exact (measurableSet_chartBall hrπ).compl
    · exact measurableSet_chartBall hrπ

/-- Conditioning on the entire bad pattern changes only the product reference
law; the Wilson interaction and its exact normalizer remain explicit. -/
theorem patternLaw_eq (n : ℕ) (β : ℝ) {r : ℝ} (hrπ : r≤Real.pi)
    (B : Finset (CoTreeLink n)) :
    ProbabilityTheory.cond (reducedLaw n β 1) (patternSet n r B)=
      normalizedLaw (patternHaar n r B) (reducedWeight n β 1) := by
  rw [reducedLaw,cond_normalizedLaw volume (reducedWeight n β 1) (reducedWeight_pos n β 1)
    (measurableSet_patternSet n hrπ B),←patternHaar_eq_cond n hrπ B]

/-- Actual exterior and good-interior integration state for a fixed bad pattern. -/
def patternRegionJointLaw (n : ℕ) (β r : ℝ) (B s : Finset (CoTreeLink n)) : Measure (Field n × Field n) :=
  normalizedLaw ((patternHaar n r B).prod (Measure.pi (fun _ : CoTreeLink n => smallHaar r)))
    (regionWeight n β s)

lemma measurePreserving_patternHaar_pin (n : ℕ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (B s : Finset (CoTreeLink n)) (hsB : Disjoint s B) :
    let _ := smallHaar_probability hr hrπ.le
    let _ := patternHaar_probability n hr hrπ B
    MeasurePreserving (fun p : Field n × Field n => pin sᶜ p.1 p.2)
      ((patternHaar n r B).prod (Measure.pi (fun _ : CoTreeLink n => smallHaar r)))
      (patternHaar n r B) := by
  have := smallHaar_probability hr hrπ.le
  have := patternCoordinateHaar_probability n hr hrπ B
  have := patternHaar_probability n hr hrπ B
  have he : (fun l : CoTreeLink n => if l∈sᶜ then patternCoordinateHaar n r B l else smallHaar r)=
      patternCoordinateHaar n r B := by
    funext l
    by_cases hl : l∈s
    · have hb : l∉B := fun hB => Finset.disjoint_left.mp hsB hl hB
      simp only [Finset.mem_compl,hl,not_true_eq_false,↓reduceIte,patternCoordinateHaar,hb]
      rfl
    · simp only [Finset.mem_compl,hl,not_false_eq_true,↓reduceIte]
  have h := measurePreserving_pin_pi (patternCoordinateHaar n r B)
    (fun _ : CoTreeLink n => smallHaar r) sᶜ
  rw [he] at h
  exact h


theorem measurePreserving_patternRegionJointLaw (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (B s : Finset (CoTreeLink n)) (hsB : Disjoint s B) :
    MeasurePreserving (fun p : Field n × Field n => pin sᶜ p.1 p.2)
      (patternRegionJointLaw n β r B s)
      (ProbabilityTheory.cond (reducedLaw n β 1) (patternSet n r B)) := by
  have := smallHaar_probability hr hrπ.le
  have := patternCoordinateHaar_probability n hr hrπ B
  have := patternHaar_probability n hr hrπ B
  have hm := measurePreserving_patternHaar_pin n hr hrπ B s hsB
  rw [patternLaw_eq n β hrπ.le B,patternRegionJointLaw,
    normalizedLaw_eq_tilted_log _ _ (regionWeight_pos n β s),
    normalizedLaw_eq_tilted_log _ _ (reducedWeight_pos n β 1)]
  exact measurePreserving_tilted_measurable hm (fun v => Real.log (reducedWeight n β 1 v))
    (reducedWeight n β 1).continuous.measurable.log

open MeasureTheory Set
open SU2WilsonCoordinates SU2WilsonSmallField SU2WilsonBlockPilot
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.ConditionalMoments
open WilsonBlockElimination
open scoped Classical

lemma coordinateBad_eq_iff (n : ℕ) (r : ℝ) (A : LogField n) (B : Finset (CoTreeLink n)) :
    coordinateBad n r A=B ↔ ∀l,(l∈B ↔ r≤‖A l‖) := by
  simp only [Finset.ext_iff,coordinateBad,Finset.mem_filter,Finset.mem_univ,true_and]
  exact forall_congr' (fun _ => iff_comm)

/-- Every exact bad-coordinate pattern is a rectangle; the Wilson density
continues to couple the coordinates after conditioning. -/
lemma coordinateBad_event_eq_rectangle (n : ℕ) (r : ℝ) (B : Finset (CoTreeLink n)) :
    {A : LogField n | coordinateBad n r A=B}=
      Set.univ.pi (fun l => if l∈B then (Metric.ball (0:Vector) r)ᶜ else Metric.ball 0 r) := by
  ext A
  simp only [Set.mem_ofPred_eq,coordinateBad_eq_iff,Set.mem_pi,Set.mem_univ,true_implies]
  apply forall_congr'
  intro l
  by_cases hl : l∈B <;> simp [hl,Metric.mem_ball,dist_zero_right,not_le,not_lt]

lemma measurableSet_coordinateBad_event (n : ℕ) (r : ℝ) (B : Finset (CoTreeLink n)) :
    MeasurableSet {A : LogField n | coordinateBad n r A=B} := by
  rw [coordinateBad_event_eq_rectangle]
  apply MeasurableSet.univ_pi
  intro l
  split_ifs <;> measurability

lemma coordinateBad_exp_event (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi)
    (A : LogField n) (hA : ∀l,‖A l‖<Real.pi) (B : Finset (CoTreeLink n)) :
    expField n A∈patternSet n r B ↔
      coordinateBad n r A=B := by
  rw [coordinateBad_eq_iff]
  unfold patternSet
  simp only [Set.mem_pi,Set.mem_univ,true_implies]
  apply forall_congr'
  intro l
  by_cases hl : l∈B <;> simp [hl,expField,expChart_mem_chartBall_iff hrπ (hA l),not_lt]

/-- Exact bad-pattern conditioning commutes with the original logarithmic
Haar change of variables. No curvature event is substituted for this pattern. -/
theorem measurePreserving_patternLaw (n : ℕ) (β : ℝ) {r : ℝ} (hrπ : r≤Real.pi)
    (B : Finset (CoTreeLink n)) :
    MeasurePreserving (expField n)
      (ProbabilityTheory.cond (law n β 1) {A | coordinateBad n r A=B})
      (ProbabilityTheory.cond (reducedLaw n β 1)
        (Set.univ.pi (fun l => if l∈B then (chartBall r)ᶜ else chartBall r))) := by
  have hs : MeasurableSet (Set.univ.pi (fun l : CoTreeLink n => if l∈B then (chartBall r)ᶜ else chartBall r)) := by
    apply MeasurableSet.univ_pi
    intro l
    split_ifs
    · exact (measurableSet_chartBall hrπ).compl
    · exact measurableSet_chartBall hrπ
  have hm : MeasurePreserving (expField n) (law n β 1) (reducedLaw n β 1) :=
    ⟨(continuous_expField n).measurable,map_expField_law n β 1⟩
  have he : (expField n ⁻¹' Set.univ.pi (fun l => if l∈B then (chartBall r)ᶜ else chartBall r))=ᵐ[law n β 1]
      {A | coordinateBad n r A=B} := by
    filter_upwards [law_ae_ball n β 1] with A hA
    exact coordinateBad_exp_event n hrπ A (fun l => (norm_le_pi_norm A l).trans_lt hA) B
  have h := measurePreserving_cond hm hs
  rw [cond_congr_ae he] at h
  exact h

open MeasureTheory Set SU2WilsonSmallField SU2WilsonCoordinates
open SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.ConditionalMoments
open scoped BigOperators Classical

/-- The complete random bad-pattern partition pays its shifted coordinate
means with one original thermal budget, even when the retained sigma-algebra
is chosen from the pattern. -/
theorem pattern_coordinate_mean_budget (n : ℕ) {β : ℝ} (hβ : 0<β) (r : ℝ)
    (l : CoTreeLink n) (m : Finset (CoTreeLink n) → MeasurableSpace (LogField n))
    (hm : ∀B,m B≤MeasurableSpace.pi) :
    (∑B : Finset (CoTreeLink n),(law n β 1).real {A | coordinateBad n r A=B}*
      (∫A,β*‖MeasureTheory.condExp (m B)
        (ProbabilityTheory.cond (law n β 1) {A | coordinateBad n r A=B})
        (fun C => C l) A‖^2 ∂ProbabilityTheory.cond (law n β 1) {A | coordinateBad n r A=B}))
      ≤2*thermalLinkBudget := by
  let : MeasurableSpace (LogField n) := MeasurableSpace.pi
  have h := sum_pattern_condExp_norm_sq_le (coordinateBad n r)
    (measurableSet_coordinateBad_event n r) m hm
    (law_memLp n β 1 (fun A : LogField n => A l) (by fun_prop) 2)
  apply le_trans ?_ (law_scaled_link_secondMoment_le n hβ l)
  rw [integral_const_mul]
  convert mul_le_mul_of_nonneg_left h hβ.le using 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B hB
  rw [integral_const_mul]
  ring

/-- Original-law covariance retains both the within-pattern covariance and
the covariance of the pattern means. -/
theorem law_covariance_badPartition (n : ℕ) (β r : ℝ)
    (F G : LogField n → ℝ) (hF : Continuous F) (hG : Continuous G) :
    _root_.ProbabilityTheory.covariance F G (law n β 1)=
      (∑B : Finset (CoTreeLink n),(law n β 1).real {A | coordinateBad n r A=B}*
        _root_.ProbabilityTheory.covariance F G
          (ProbabilityTheory.cond (law n β 1) {A | coordinateBad n r A=B}))+
      (∑B : Finset (CoTreeLink n),(law n β 1).real {A | coordinateBad n r A=B}*
        (∫A,F A ∂ProbabilityTheory.cond (law n β 1) {A | coordinateBad n r A=B})*
        (∫A,G A ∂ProbabilityTheory.cond (law n β 1) {A | coordinateBad n r A=B}))-
      (∫A,F A ∂law n β 1)*(∫A,G A ∂law n β 1) :=
  covariance_cond_finite_fibers (coordinateBad n r) (measurableSet_coordinateBad_event n r)
    (law_memLp n β 1 F hF 2) (law_memLp n β 1 G hG 2)

def groupBad (n : ℕ) (r : ℝ) (v : Field n) : Finset (CoTreeLink n) :=
  Finset.univ.filter (fun l => v l∉chartBall r)
lemma patternSet_eq_groupBad (n : ℕ) (r : ℝ) (B : Finset (CoTreeLink n)) :
    patternSet n r B={v | groupBad n r v=B} := by
  ext v
  simp only [patternSet,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_ofPred_eq,
    groupBad,Finset.ext_iff,Finset.mem_filter,Finset.mem_univ,true_and]
  apply forall_congr'
  intro l
  by_cases hl : l∈B <;> simp [hl]
lemma measurableSet_groupBad_event (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi) (B : Finset (CoTreeLink n)) :
    MeasurableSet {v : Field n | groupBad n r v=B} := by
  rw [←patternSet_eq_groupBad]
  exact measurableSet_patternSet n hrπ B

lemma patternRegionJointLaw_probability (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (B s : Finset (CoTreeLink n)) :
    IsProbabilityMeasure (patternRegionJointLaw n β r B s) := by
  have := smallHaar_probability hr hrπ.le
  have := patternHaar_probability n hr hrπ B
  exact isProbabilityMeasure_normalizedLaw _ _ (regionWeight_pos n β s)

/-- Actual joint kernels, summed over the complete pattern partition, pay
one original thermal budget. Region and retained sigma-algebra may depend on
the pattern. -/
theorem patternRegion_logMean_budget (n : ℕ) {β r : ℝ} (hβ : 0<β)
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (hs : ∀B,Disjoint (s B) B) (l : CoTreeLink n)
    (m : Finset (CoTreeLink n) → MeasurableSpace (Field n × Field n))
    (hm : ∀B,m B≤MeasurableSpace.prod MeasurableSpace.pi MeasurableSpace.pi) :
    (∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*
      (∫p,β*‖MeasureTheory.condExp (m B) (patternRegionJointLaw n β r B (s B))
        (fun q : Field n × Field n => logChart (pin (s B)ᶜ q.1 q.2 l)) p‖^2
        ∂patternRegionJointLaw n β r B (s B)))≤2*thermalLinkBudget := by
  let : MeasurableSpace (Field n × Field n) := MeasurableSpace.prod MeasurableSpace.pi MeasurableSpace.pi
  have hi (B : Finset (CoTreeLink n)) := patternRegionJointLaw_probability n β hr hrπ B (s B)
  have h := sum_pattern_transport_condExp_norm_sq_le (μ := reducedLaw n β 1)
    (groupBad n r) (measurableSet_groupBad_event n hrπ.le)
    (fun B => patternRegionJointLaw n β r B (s B))
    (fun B p => pin (s B)ᶜ p.1 p.2)
    (fun B => by rw [←patternSet_eq_groupBad];exact measurePreserving_patternRegionJointLaw n β hr hrπ B (s B) (hs B))
    m hm (reduced_logCoordinate_memLp n β l)
  simp only [Function.comp_def] at h
  apply le_trans ?_ (reduced_logCoordinate_secondMoment_le n hβ l)
  rw [integral_const_mul]
  convert mul_le_mul_of_nonneg_left h hβ.le using 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B hB
  rw [integral_const_mul,patternSet_eq_groupBad]
  ring

theorem patternProject_square_budget (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (B s : Finset (CoTreeLink n)) (hs : Disjoint s B)
    (F : C(Field n,ℝ)) :
    let _ := smallHaar_probability hr hrπ.le
    let _ := patternHaar_probability n hr hrπ B
    let ν := Measure.pi (fun _ : CoTreeLink n => smallHaar r)
    (reducedLaw n β 1).real (patternSet n r B)*
      expectation (patternHaar n r B) (marginal ν (regionWeight n β s))
        ((project ν (regionWeight n β s) (regionWeight_pos n β s) (F.comp (pinMap sᶜ)))^2)
      ≤∫v in patternSet n r B,(F v)^2 ∂reducedLaw n β 1 := by
  have := smallHaar_probability hr hrπ.le
  have := patternHaar_probability n hr hrπ B
  let ν := Measure.pi (fun _ : CoTreeLink n => smallHaar r)
  dsimp only
  apply (mul_le_mul_of_nonneg_left
    (expectation_project_sq_le (patternHaar n r B) ν (regionWeight n β s) (regionWeight_pos n β s)
      (F.comp (pinMap sᶜ))) (measureReal_nonneg)).trans
  have he : expectation ((patternHaar n r B).prod ν) (regionWeight n β s) ((F.comp (pinMap sᶜ))^2)=
      ∫v,(F v)^2 ∂ProbabilityTheory.cond (reducedLaw n β 1) (patternSet n r B) := by
    rw [←integral_normalizedLaw _ _ (regionWeight_pos n β s)]
    have hm := measurePreserving_patternRegionJointLaw n β hr hrπ B s hs
    have h := integral_map (μ := patternRegionJointLaw n β r B s) hm.measurable.aemeasurable
      ((F.continuous.pow 2).aestronglyMeasurable)
    rw [hm.map_eq] at h
    exact h.symm
  rw [he,integral_cond_mul (measurableSet_patternSet n hrπ.le B)]

/-- The generated exterior weights retain one global L2 mark budget across
all patterns, including their actual original probabilities. -/
theorem sum_patternProject_square_budget (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (hs : ∀B,Disjoint (s B) B) (F : C(Field n,ℝ)) :
    let _ := smallHaar_probability hr hrπ.le
    let _ := patternHaar_probability n hr hrπ
    let ν := Measure.pi (fun _ : CoTreeLink n => smallHaar r)
    (∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*
      expectation (patternHaar n r B) (marginal ν (regionWeight n β (s B)))
        ((project ν (regionWeight n β (s B)) (regionWeight_pos n β (s B))
          (F.comp (pinMap (s B)ᶜ)))^2))≤∫v,(F v)^2 ∂reducedLaw n β 1 := by
  have := smallHaar_probability hr hrπ.le
  have := patternHaar_probability n hr hrπ
  dsimp only
  apply (Finset.sum_le_sum (fun B _ => patternProject_square_budget n β hr hrπ B (s B) (hs B) F)).trans_eq
  simp_rw [patternSet_eq_groupBad]
  exact (setIntegral_finite_fibers (groupBad n r) (measurableSet_groupBad_event n hrπ.le)
    (integrable_continuous (reducedLaw n β 1) (F^2))).symm

/-- The generated exterior expectation is the original selected-pattern
expectation, with the exact Wilson weight and both normalizers retained. -/
theorem patternProject_expectation (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (B s : Finset (CoTreeLink n)) (hs : Disjoint s B)
    (F : C(Field n,ℝ)) :
    let _ := smallHaar_probability hr hrπ.le
    let _ := patternHaar_probability n hr hrπ B
    let ν := Measure.pi (fun _ : CoTreeLink n => smallHaar r)
    expectation (patternHaar n r B) (marginal ν (regionWeight n β s))
      (project ν (regionWeight n β s) (regionWeight_pos n β s) (F.comp (pinMap sᶜ)))=
      ∫v,F v ∂ProbabilityTheory.cond (reducedLaw n β 1) (patternSet n r B) := by
  have := smallHaar_probability hr hrπ.le
  have := patternHaar_probability n hr hrπ B
  dsimp only
  rw [expectation_project,←integral_normalizedLaw _ _ (regionWeight_pos n β s)]
  have hm := measurePreserving_patternRegionJointLaw n β hr hrπ B s hs
  have h := integral_map (μ := patternRegionJointLaw n β r B s) hm.measurable.aemeasurable
    F.continuous.aestronglyMeasurable
  rw [hm.map_eq] at h
  exact h.symm

/-- Exact original-law reconstruction with a pattern-dependent integration
region. The second sum is the transported-mean contribution; it is retained. -/
theorem original_covariance_local_decomposition (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (hs : ∀B,Disjoint (s B) B) (F G : C(Field n,ℝ)) :
    let _ := smallHaar_probability hr hrπ.le
    let _ := patternHaar_probability n hr hrπ
    let ν := Measure.pi (fun _ : CoTreeLink n => smallHaar r)
    _root_.ProbabilityTheory.covariance F G (reducedLaw n β 1)=
      (∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*
        expectation (patternHaar n r B) (marginal ν (regionWeight n β (s B)))
          (fiberCovariance ν (regionWeight n β (s B)) (regionWeight_pos n β (s B))
            (F.comp (pinMap (s B)ᶜ)) (G.comp (pinMap (s B)ᶜ))))+
      (∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*
        expectation (patternHaar n r B) (marginal ν (regionWeight n β (s B)))
          ((project ν (regionWeight n β (s B)) (regionWeight_pos n β (s B)) (F.comp (pinMap (s B)ᶜ)))*
            (project ν (regionWeight n β (s B)) (regionWeight_pos n β (s B)) (G.comp (pinMap (s B)ᶜ)))))
      -(∫v,F v ∂reducedLaw n β 1)*(∫v,G v ∂reducedLaw n β 1) := by
  have := smallHaar_probability hr hrπ.le
  have := patternHaar_probability n hr hrπ
  dsimp only
  have hF : MemLp F 2 (reducedLaw n β 1) :=
    MemLp.of_bound F.continuous.aestronglyMeasurable ‖F‖ (ae_of_all _ F.norm_coe_le_norm)
  have hG : MemLp G 2 (reducedLaw n β 1) :=
    MemLp.of_bound G.continuous.aestronglyMeasurable ‖G‖ (ae_of_all _ G.norm_coe_le_norm)
  rw [_root_.ProbabilityTheory.covariance_eq_sub hF hG]
  have he : (∫v,F v*G v ∂reducedLaw n β 1)=
      ∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*
        (∫v,F v*G v ∂ProbabilityTheory.cond (reducedLaw n β 1) (patternSet n r B)) := by
    simpa only [patternSet_eq_groupBad] using integral_cond_finite_fibers
      (groupBad n r) (measurableSet_groupBad_event n hrπ.le) (F := fun v => F v*G v) (hF.integrable_mul hG)
  change (∫v,F v*G v ∂reducedLaw n β 1)-_= _
  rw [he]
  congr 1
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro B hB
  rw [fiberCovariance,expectation_sub,←mul_add]
  have hp := patternProject_expectation n β hr hrπ B (s B) (hs B) (F*G)
  have hf : (F*G).comp (pinMap (s B)ᶜ)=(F.comp (pinMap (s B)ᶜ))*(G.comp (pinMap (s B)ᶜ)) := by ext p;rfl
  rw [hf] at hp
  change _= (reducedLaw n β 1).real (patternSet n r B)*_
  rw [sub_add_cancel, hp]
  rfl

/-! ## Exact good-pattern kernels and averaged local fluctuations -/

/-- The original protected good region, expressed in the independent bad mask. -/
def patternGoodRegion (n : ℕ) (B : Finset (CoTreeLink n)) : Finset (CoTreeLink n) :=
  Finset.univ.filter (fun l => l.val.val∉ballFamily 2 (B.image (fun k => k.val.val)))

lemma patternGoodRegion_eq_goodRegion (n : ℕ) {r : ℝ} (hr : 0<r) (A : LogField n)
    (hA : ∀l,‖A l‖<Real.pi) :
    patternGoodRegion n (coordinateBad n r A)=goodRegion n r (sectionConfig n 1 A) := by
  unfold goodRegion protectedBad
  rw [badLinks_sectionConfig n hr A hA]
  rfl

lemma patternGoodRegion_disjoint (n : ℕ) (B : Finset (CoTreeLink n)) :
    Disjoint (patternGoodRegion n B) B := by
  apply Finset.disjoint_left.mpr
  intro l hl hb
  apply (Finset.mem_filter.mp hl).2
  apply Finset.mem_biUnion.mpr
  exact ⟨l.val.val,Finset.mem_image.mpr ⟨l,hb,rfl⟩,mem_linkBall.mpr (by simp)⟩

/-- A full interaction collar separates selected good links from every bad link. -/
lemma patternGoodRegion_collar_disjoint (n : ℕ) (B s : Finset (CoTreeLink n))
    (hs : s⊆patternGoodRegion n B) : Disjoint (interactionCollar n s) B := by
  apply Finset.disjoint_left.mpr
  intro k hk hb
  obtain ⟨_,l,hl,hd⟩ := (mem_interactionCollar n s k).mp hk
  apply (Finset.mem_filter.mp (hs hl)).2
  apply Finset.mem_biUnion.mpr
  refine ⟨k.val.val,Finset.mem_image.mpr ⟨k,hb,rfl⟩,mem_linkBall.mpr ?_⟩
  exact (show dist k.val.val l.val.val≤1 by simpa only [dist_comm] using hd).trans (by norm_num)

lemma patternSet_collar_log_lt (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi)
    (B s : Finset (CoTreeLink n)) (hs : s⊆patternGoodRegion n B)
    {v : Field n} (hv : v∈patternSet n r B) :
    ∀l∈interactionCollar n s,‖logChart (v l)‖<r := by
  intro l hl
  have hb : l∉B := Finset.disjoint_left.mp (patternGoodRegion_collar_disjoint n B s hs) hl
  have h := hv l (Set.mem_univ l)
  simp only [ite_eq_right hb] at h
  exact norm_logChart_lt_of_mem_chartBall hrπ h

lemma patternHaar_ae_collar (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi)
    (B s : Finset (CoTreeLink n)) (hs : s⊆patternGoodRegion n B) :
    ∀ᵐv ∂patternHaar n r B,∀l∈interactionCollar n s,‖logChart (v l)‖<r := by
  rw [patternHaar_eq_cond n hrπ B]
  filter_upwards [ProbabilityTheory.ae_cond_mem (μ := (volume : Measure (Field n)))
    (measurableSet_patternSet n hrπ B)] with v hv
  exact patternSet_collar_log_lt n hrπ B s hs hv

lemma patternRegion_ae_collar (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (B s : Finset (CoTreeLink n)) (hs : s⊆patternGoodRegion n B) :
    ∀ᵐp ∂patternRegionJointLaw n β r B s,∀l∈interactionCollar n s,‖logChart (p.1 l)‖<r := by
  have := smallHaar_probability hr hrπ.le
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact (measurePreserving_fst (μ := patternHaar n r B)
    (ν := Measure.pi (fun _ : CoTreeLink n => smallHaar r))).quasiMeasurePreserving.ae
    (patternHaar_ae_collar n hrπ.le B s hs)

lemma patternRegion_ae_logInverse (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (B s : Finset (CoTreeLink n)) :
    ∀ᵐp ∂patternRegionJointLaw n β r B s,expField n (fun l => logChart (p.1 l))=p.1 := by
  have := smallHaar_probability hr hrπ.le
  have hb : ∀ᵐv ∂patternHaar n r B,expField n (fun l => logChart (v l))=v := by
    rw [patternHaar_eq_cond n hrπ.le B]
    exact ProbabilityTheory.cond_absolutelyContinuous.ae_le ae_pi_expChart_logChart
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact (measurePreserving_fst (μ := patternHaar n r B)
    (ν := Measure.pi (fun _ : CoTreeLink n => smallHaar r))).quasiMeasurePreserving.ae hb

/-- The shifted mean appearing in the analytic covariance budget is the
actual conditional mean under the selected-pattern joint Wilson law. -/
theorem patternRegion_frozenMean_coordinate_condExp (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (B s : Finset (CoTreeLink n)) (l : CoTreeLink n) (i : Fin 3) :
    (fun p : Field n × Field n => (frozenMeanField n β r s (fun k => logChart (p.1 k)) l) i)=ᵐ[
      patternRegionJointLaw n β r B s]
      MeasureTheory.condExp (MeasurableSpace.comap (Prod.fst : Field n × Field n → Field n) MeasurableSpace.pi)
        (patternRegionJointLaw n β r B s) (fun p => (logChart (pin sᶜ p.1 p.2 l)) i) := by
  have := smallHaar_probability hr hrπ.le
  have := patternHaar_probability n hr hrπ B
  let W := regionWeight n β s
  let H := fun p : Field n × Field n => Real.log (W p)
  let F := fun p : Field n × Field n => (logChart (pin sᶜ p.1 p.2 l)) i
  have hH : Continuous H := W.continuous.log (fun p => (regionWeight_pos n β s p).ne')
  have hF : Measurable F := by
    dsimp only [F,pin]
    split_ifs
    · exact (EuclideanSpace.proj i).continuous.measurable.comp
        (measurable_logChart.comp ((measurable_pi_apply l).comp measurable_fst))
    · exact (EuclideanSpace.proj i).continuous.measurable.comp
        (measurable_logChart.comp ((measurable_pi_apply l).comp measurable_snd))
  have hc : ∀p,‖F p‖≤Real.pi := fun p =>
    (PiLp.norm_apply_le (logChart (pin sᶜ p.1 p.2 l)) i).trans (norm_logChart_lt_pi _).le
  have h := integral_tilted_fiber_ae_condExp_of_bounded (patternHaar n r B)
    (Measure.pi (fun _ : CoTreeLink n => smallHaar r)) H F hH hF Real.pi hc
  have hμ : ((patternHaar n r B).prod (Measure.pi (fun _ : CoTreeLink n => smallHaar r))).tilted H=
      patternRegionJointLaw n β r B s :=
    (normalizedLaw_eq_tilted_log _ W (regionWeight_pos n β s)).symm
  rw [hμ] at h
  filter_upwards [h,patternRegion_ae_logInverse n β hr hrπ B s] with p hp he
  have hm := frozenMeanField_coordinate_eq_fullHaar_mean n β hr hrπ.le s
    (fun k => logChart (p.1 k)) (fun k _ => norm_logChart_lt_pi _) l i
  rw [he] at hm
  dsimp only [F,H,W,regionWeight,ContinuousMap.comp_apply,pinMap,ContinuousMap.coe_mk] at hp
  simp only [pin,Finset.mem_compl] at hm hp ⊢
  exact hm.trans hp

lemma patternRegion_log_memLp (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (B s : Finset (CoTreeLink n)) (l : CoTreeLink n) :
    MemLp (fun p : Field n × Field n => logChart (pin sᶜ p.1 p.2 l)) 2
      (patternRegionJointLaw n β r B s) := by
  have := patternRegionJointLaw_probability n β hr hrπ B s
  have hm : Measurable (fun p : Field n × Field n => logChart (pin sᶜ p.1 p.2 l)) := by
    dsimp only [pin]
    split_ifs
    · exact measurable_logChart.comp ((measurable_pi_apply l).comp measurable_fst)
    · exact measurable_logChart.comp ((measurable_pi_apply l).comp measurable_snd)
  apply MemLp.of_bound hm.aestronglyMeasurable Real.pi
  exact ae_of_all _ (fun p => (norm_logChart_lt_pi _).le)

/-- Vector logarithmic means use the same conditional expectation as every
coordinate. This identifies the entire shifted-mean budget. -/
theorem patternRegion_frozenMean_condExp (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (B s : Finset (CoTreeLink n)) (l : CoTreeLink n) :
    (fun p : Field n × Field n => frozenMeanField n β r s (fun k => logChart (p.1 k)) l)=ᵐ[
      patternRegionJointLaw n β r B s]
      MeasureTheory.condExp (MeasurableSpace.comap (Prod.fst : Field n × Field n → Field n) MeasurableSpace.pi)
        (patternRegionJointLaw n β r B s) (fun p => logChart (pin sᶜ p.1 p.2 l)) := by
  have := patternRegionJointLaw_probability n β hr hrπ B s
  let m := MeasurableSpace.comap (Prod.fst : Field n × Field n → Field n) MeasurableSpace.pi
  have hi := (patternRegion_log_memLp n β hr hrπ B s l).integrable (by norm_num)
  have hc (i : Fin 3) := ((EuclideanSpace.proj i).comp_condExp_comm hi (m := m))
  have hs (i : Fin 3) := patternRegion_frozenMean_coordinate_condExp n β hr hrπ B s l i
  filter_upwards [Filter.eventually_all.mpr hc,Filter.eventually_all.mpr hs] with p hp hq
  ext i
  exact (hq i).trans (hp i).symm

/-- Frozen means, including fixed exterior coordinates, have one thermal
budget under the complete exact pattern/exterior mixture. -/
theorem pattern_frozenMean_budget (n : ℕ) {β r : ℝ} (hβ : 0<β)
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (hs : ∀B,Disjoint (s B) B) (l : CoTreeLink n) :
    (∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*
      (∫p,β*‖frozenMeanField n β r (s B) (fun k => logChart (p.1 k)) l‖^2
        ∂patternRegionJointLaw n β r B (s B)))≤2*thermalLinkBudget := by
  have h := patternRegion_logMean_budget n hβ hr hrπ s hs l
    (fun _ => MeasurableSpace.comap (Prod.fst : Field n × Field n → Field n) MeasurableSpace.pi)
    (fun _ => measurable_fst.comap_le)
  convert h using 1
  apply Finset.sum_congr rfl
  intro B hB
  congr 1
  apply integral_congr_ae
  filter_upwards [patternRegion_frozenMean_condExp n β hr hrπ B (s B) l] with p hp
  rw [hp]
lemma sum_pattern_probability (n : ℕ) (β : ℝ) {r : ℝ} (hrπ : r≤Real.pi) :
    (∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B))=1 := by
  have h := setIntegral_finite_fibers (groupBad n r) (measurableSet_groupBad_event n hrπ)
    (integrable_const (1:ℝ) : Integrable (fun _ : Field n => (1:ℝ)) (reducedLaw n β 1))
  rw [integral_const,probReal_univ,one_smul] at h
  simp only [setIntegral_const,smul_eq_mul,mul_one] at h
  simp only [patternSet_eq_groupBad n r]
  exact h.symm

lemma pattern_frozenMean_memLp (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (B s : Finset (CoTreeLink n)) (l : CoTreeLink n) :
    MemLp (fun p : Field n × Field n => frozenMeanField n β r s (fun k => logChart (p.1 k)) l) 2
      (patternRegionJointLaw n β r B s) := by
  exact (memLp_congr_ae (patternRegion_frozenMean_condExp n β hr hrπ B s l)).mpr
    ((patternRegion_log_memLp n β hr hrπ B s l).condExp (by norm_num))

lemma pattern_extendedMean_memLp (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (B s : Finset (CoTreeLink n)) (l : Link 4 (doubleIndex n)) :
    MemLp (fun p : Field n × Field n => extendField n (frozenMeanField n β r s
      (fun k => logChart (p.1 k))) l) 2 (patternRegionJointLaw n β r B s) := by
  obtain h|⟨k,h⟩ := extendField_eq_zero_or_coordinate n l
  · simp only [h];exact MemLp.zero
  · simpa only [h] using pattern_frozenMean_memLp n β hr hrπ B s k

lemma pattern_extendedMean_budget (n : ℕ) {β r : ℝ} (hβ : 0<β)
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (hs : ∀B,Disjoint (s B) B) (l : Link 4 (doubleIndex n)) :
    (∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*
      (∫p,β*‖extendField n (frozenMeanField n β r (s B) (fun k => logChart (p.1 k))) l‖^2
        ∂patternRegionJointLaw n β r B (s B)))≤2*thermalLinkBudget := by
  obtain h|⟨k,h⟩ := extendField_eq_zero_or_coordinate n l
  · simp only [h,norm_zero,zero_pow (by decide : 2≠0),mul_zero,integral_zero,Finset.sum_const_zero]
    exact mul_nonneg (by norm_num) thermalLinkBudget_pos.le
  · simpa only [h] using pattern_frozenMean_budget n hβ hr hrπ s hs k

/-- The four shifted link means in a Wilson plaquette are paid under the
complete original pattern partition and its actual generated joint kernels. -/
theorem pattern_plaquetteGradient_budget (n : ℕ) {β r : ℝ} (hβ : 0<β)
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (hs : ∀B,Disjoint (s B) B) (p : Plaquette 4 (doubleIndex n)) :
    (∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*
      (∫v,β*plaquetteGradientMajorant n p
        (frozenMeanField n β r (s B) (fun k => logChart (v.1 k)))
        ∂patternRegionJointLaw n β r B (s B)))≤(16*Real.exp 4)^2*8*thermalLinkBudget := by
  simp_rw [integral_plaquetteGradientMajorant n p β _ _
    (pattern_extendedMean_memLp n β hr hrπ _ _)]
  have he (a : ℝ) (f : Fin 4 → ℝ) :
      a*((16*Real.exp 4)^2*∑i,f i)=(16*Real.exp 4)^2*(∑i,a*f i) := by
    rw [←Finset.mul_sum]
    ring
  simp_rw [he]
  rw [←Finset.mul_sum,Finset.sum_comm]
  apply le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i _ => pattern_extendedMean_budget n hβ hr hrπ s hs (linkAt p i)))
    (sq_nonneg (16*Real.exp 4)))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)
/-- The actual continuous Haar covariance kernel agrees with the logarithmic
frozen-law covariance. All three normalizations are retained. -/
lemma fiberCovariance_eq_frozen (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r≤Real.pi) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hb : ∀l∉s,‖b l‖<Real.pi) (F G : C(Field n,ℝ)) :
    let _ := smallHaar_probability hr hrπ
    let ν := Measure.pi (fun _ : CoTreeLink n => smallHaar r)
    fiberCovariance ν (SU2WilsonLargeField.regionWeight n β s)
      (SU2WilsonLargeField.regionWeight_pos n β s)
      (F.comp (pinMap sᶜ)) (G.comp (pinMap sᶜ)) (expField n b)=
      _root_.ProbabilityTheory.covariance
        (fun A => F (expField n (freezeCoordinates s b A)))
        (fun A => G (expField n (freezeCoordinates s b A)))
        (frozenSmallFieldLaw n β r s b) := by
  have := smallHaar_probability hr hrπ
  have := frozenSmallFieldLaw_probability_of_chart n β hr hrπ s b hb
  dsimp only
  have hmem (J : C(Field n,ℝ)) :
      MemLp (fun A : s → Vector => J (expField n (freezeCoordinates s b A))) 2
        (frozenSmallFieldLaw n β r s b) := by
    apply MemLp.of_bound ((J.continuous.comp ((continuous_expField n).comp
      (contDiff_freezeCoordinates s b (k := 2)).continuous)).aestronglyMeasurable) ‖J‖
    exact ae_of_all _ (fun A => J.norm_coe_le_norm _)
  rw [_root_.ProbabilityTheory.covariance_eq_sub (hmem F) (hmem G)]
  have he : (F.comp (pinMap sᶜ))*(G.comp (pinMap sᶜ))=(F*G).comp (pinMap sᶜ) := by ext p;rfl
  have hp (J : C(Field n,ℝ)) :
      project (Measure.pi (fun _ : CoTreeLink n => smallHaar r))
        (SU2WilsonLargeField.regionWeight n β s) (SU2WilsonLargeField.regionWeight_pos n β s)
        (J.comp (pinMap sᶜ)) (expField n b)=
      weightedProject (smallHaar r) (reducedWeight n β 1) (reducedWeight_pos n β 1) sᶜ J (expField n b) := by
    exact congrArg (fun K : C(Field n,ℝ) => K (expField n b))
      (project_pin_eq_weightedProject (smallHaar r) (reducedWeight n β 1)
        (reducedWeight_pos n β 1) sᶜ J)
  simp only [fiberCovariance,ContinuousMap.sub_apply,ContinuousMap.mul_apply,he]
  rw [hp (F*G),hp F,hp G]
  rw [weightedProject_smallHaar_eq_frozen n β hr hrπ s b hb (F*G),
    weightedProject_smallHaar_eq_frozen n β hr hrπ s b hb F,
    weightedProject_smallHaar_eq_frozen n β hr hrπ s b hb G]
  rfl
/-- Beta-normalized Wilson plaquette on the original reduced identity fiber. -/
def reducedPlaquette (n : ℕ) (β : ℝ) (p : Plaquette 4 (doubleIndex n)) : C(Field n,ℝ) :=
  β • restrictMark n 1 (SU2WilsonAssembly.ScaleTwo.plaquetteAction p)
lemma reducedPlaquette_exp (n : ℕ) (β : ℝ) (p : Plaquette 4 (doubleIndex n)) (A : LogField n) :
    reducedPlaquette n β p (expField n A)=β*SU2WilsonSmallField.plaquetteAction n p A := by
  simp only [reducedPlaquette,ContinuousMap.smul_apply,smul_eq_mul,restrictMark,ContinuousMap.coe_mk,
    SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply,SU2WilsonSmallField.plaquetteAction_eq_wilson]
  rfl

lemma abs_fiberPlaquetteCovariance_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hb : ∀l∉s,‖b l‖<Real.pi) (hc : ∀l∈interactionCollar n s,‖b l‖≤r)
    (p q : Plaquette 4 (doubleIndex n)) :
    let hrπ : r≤Real.pi := (hrr.trans fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi])
    let _ := smallHaar_probability hr hrπ
    let ν := Measure.pi (fun _ : CoTreeLink n => smallHaar r)
    |fiberCovariance ν (regionWeight n β s) (regionWeight_pos n β s)
      ((reducedPlaquette n β p).comp (pinMap sᶜ))
      ((reducedPlaquette n β q).comp (pinMap sᶜ)) (expField n b)|≤
      ((frozenPlaquetteBudget n β r s b p+frozenPlaquetteBudget n β r s b q)*Real.exp (Spatial.heatBathRate/2))*
        Real.exp (-Spatial.covarianceRate*WilsonMaxwellBlock.Spatial.separation p q) := by
  have hrπ : r≤Real.pi := (hrr.trans fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi])
  have := smallHaar_probability hr hrπ
  dsimp only
  let R : Spatial.FrozenChart := ⟨n,β,r,s,collarExterior n s b,hβ,hr,hrr,
    fun l _ => (collarExterior_norm_le n s b hr.le hc l).trans (by linarith)⟩
  rw [fiberCovariance_eq_frozen n β hr hrπ s b hb]
  simp only [reducedPlaquette_exp]
  have hR : ∀l∉R.links,‖R.exterior l‖≤R.r := by
    dsimp only [R]
    exact fun l _ => collarExterior_norm_le n s b hr.le hc l
  dsimp only [R] at hR
  have hfun := R.abs_plaquette_covariance_le_of_collar
  dsimp only [R] at hfun
  have h := hfun b hb rfl hR p q
  have hbf := R.plaquetteBudget_le_uncapped
  dsimp only [R] at hbf
  have hbud := add_le_add (hbf b hb rfl p) (hbf b hb rfl q)
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hbud (Real.exp_nonneg (Spatial.heatBathRate/2)))
    (Real.exp_nonneg (-Spatial.covarianceRate*WilsonMaxwellBlock.Spatial.separation p q)))
/-- One plaquette variance budget after paying all shifted means under the
original pattern probabilities and the generated exterior measures. -/
def averagedPlaquetteBudget : ℝ :=
  plaquetteVarianceConstant+16384*((16*Real.exp 4)^2*8*thermalLinkBudget)
lemma averagedPlaquetteBudget_pos : 0<averagedPlaquetteBudget := by
  unfold averagedPlaquetteBudget
  have h := thermalLinkBudget_pos
  exact add_pos_of_pos_of_nonneg plaquetteVarianceConstant_pos (by positivity)

lemma integrable_frozenPlaquetteBudget (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (B s : Finset (CoTreeLink n))
    (p : Plaquette 4 (doubleIndex n)) :
    Integrable (fun v : Field n × Field n => frozenPlaquetteBudget n β r s
      (fun k => logChart (v.1 k)) p) (patternRegionJointLaw n β r B s) := by
  have := patternRegionJointLaw_probability n β hr hrπ B s
  exact (integrable_const plaquetteVarianceConstant).add
    ((integrable_plaquetteGradientMajorant n p _ _
      (pattern_extendedMean_memLp n β hr hrπ B s)).const_mul (16384*β))

theorem pattern_frozenPlaquetteBudget_le (n : ℕ) {β r : ℝ} (hβ : 0<β)
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (hs : ∀B,Disjoint (s B) B) (p : Plaquette 4 (doubleIndex n)) :
    (∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*
      (∫v,frozenPlaquetteBudget n β r (s B) (fun k => logChart (v.1 k)) p
        ∂patternRegionJointLaw n β r B (s B)))≤averagedPlaquetteBudget := by
  have he (B : Finset (CoTreeLink n)) :
      (∫v,frozenPlaquetteBudget n β r (s B) (fun k => logChart (v.1 k)) p
        ∂patternRegionJointLaw n β r B (s B))=
      plaquetteVarianceConstant+16384*(∫v,β*plaquetteGradientMajorant n p
        (frozenMeanField n β r (s B) (fun k => logChart (v.1 k)))
        ∂patternRegionJointLaw n β r B (s B)) := by
    have := patternRegionJointLaw_probability n β hr hrπ B (s B)
    unfold frozenPlaquetteBudget
    rw [integral_add (integrable_const _)
      ((integrable_plaquetteGradientMajorant n p _ _
        (pattern_extendedMean_memLp n β hr hrπ B (s B))).const_mul _)]
    simp only [integral_const,probReal_univ,one_smul,integral_const_mul]
    ring
  simp_rw [he,mul_add]
  rw [Finset.sum_add_distrib,←Finset.sum_mul,sum_pattern_probability n β hrπ.le,one_mul]
  have he' : (∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*
      (16384*(∫v,β*plaquetteGradientMajorant n p
        (frozenMeanField n β r (s B) (fun k => logChart (v.1 k)))
        ∂patternRegionJointLaw n β r B (s B))))=
      16384*(∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*
        (∫v,β*plaquetteGradientMajorant n p
          (frozenMeanField n β r (s B) (fun k => logChart (v.1 k)))
          ∂patternRegionJointLaw n β r B (s B))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B hB
    ring
  rw [he']
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (pattern_plaquetteGradient_budget n hβ hr hrπ s hs p) (by norm_num)) plaquetteVarianceConstant

lemma patternRegion_integral_fst (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (B s : Finset (CoTreeLink n)) (F : C(Field n,ℝ)) :
    let _ := smallHaar_probability hr hrπ.le
    let _ := patternHaar_probability n hr hrπ B
    let ν := Measure.pi (fun _ : CoTreeLink n => smallHaar r)
    (∫p,F p.1 ∂patternRegionJointLaw n β r B s)=
      expectation (patternHaar n r B) (marginal ν (regionWeight n β s)) F := by
  have := smallHaar_probability hr hrπ.le
  have := patternHaar_probability n hr hrπ B
  dsimp only
  have h := integral_normalizedLaw ((patternHaar n r B).prod
    (Measure.pi (fun _ : CoTreeLink n => smallHaar r)))
    (regionWeight n β s) (regionWeight_pos n β s) (lift F)
  rw [expectation_boundary _ _ _ (regionWeight_pos n β s)] at h
  exact h

/-- Exact conditional covariance of beta-normalized Wilson plaquettes in a
selected good region, as a continuous function of the retained group field. -/
def plaquetteCovarianceKernel (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (s : Finset (CoTreeLink n)) (p q : Plaquette 4 (doubleIndex n)) : C(Field n,ℝ) :=
  let _ := smallHaar_probability hr hrπ
  fiberCovariance (Measure.pi (fun _ : CoTreeLink n => smallHaar r))
    (regionWeight n β s) (regionWeight_pos n β s)
    ((reducedPlaquette n β p).comp (pinMap sᶜ)) ((reducedPlaquette n β q).comp (pinMap sᶜ))

lemma ae_abs_plaquetteCovarianceKernel_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius) (B s : Finset (CoTreeLink n))
    (hs : s⊆patternGoodRegion n B) (p q : Plaquette 4 (doubleIndex n)) :
    let hrπ : r≤Real.pi := (hrr.trans fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi])
    ∀ᵐv ∂patternRegionJointLaw n β r B s,
      |plaquetteCovarianceKernel n β hr hrπ s p q v.1|≤
      (frozenPlaquetteBudget n β r s (fun k => logChart (v.1 k)) p+
        frozenPlaquetteBudget n β r s (fun k => logChart (v.1 k)) q)*
        (Real.exp (Spatial.heatBathRate/2)*Real.exp (-Spatial.covarianceRate*WilsonMaxwellBlock.Spatial.separation p q)) := by
  have hrπ : r<Real.pi := (hrr.trans fluctuationRadius_le_one).trans_lt (by linarith [Real.two_le_pi])
  dsimp only
  filter_upwards [patternRegion_ae_collar n β hr hrπ B s hs,
    patternRegion_ae_logInverse n β hr hrπ B s] with v hc he
  have h := abs_fiberPlaquetteCovariance_le n hβ hr hrr s (fun k => logChart (v.1 k))
    (fun l _ => norm_logChart_lt_pi _) (fun l hl => (hc l hl).le) p q
  rw [he] at h
  exact h.trans_eq (mul_assoc _ _ _)

/-- The absolute discarded covariance is averaged with the original pattern
probabilities and the exact generated exterior law. -/
def discardedPlaquetteAbsolute (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (p q : Plaquette 4 (doubleIndex n)) : ℝ :=
  ∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*
    ∫v,|plaquetteCovarianceKernel n β hr hrπ (s B) p q v.1|
      ∂patternRegionJointLaw n β r B (s B)

lemma discardedPlaquetteAbsolute_nonneg (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (p q : Plaquette 4 (doubleIndex n)) :
    0≤discardedPlaquetteAbsolute n β hr hrπ s p q := by
  unfold discardedPlaquetteAbsolute
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg measureReal_nonneg
    (integral_nonneg (fun _ => abs_nonneg _)))

/-- Volume- and coupling-independent exponential decay for the entire
averaged discarded covariance, with shifted means paid under the actual law. -/
theorem discardedPlaquetteAbsolute_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (hs : ∀B,s B⊆patternGoodRegion n B) (p q : Plaquette 4 (doubleIndex n)) :
    let hrπ : r≤Real.pi := (hrr.trans fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi])
    discardedPlaquetteAbsolute n β hr hrπ s p q≤
      (2*averagedPlaquetteBudget*Real.exp (Spatial.heatBathRate/2))*
        Real.exp (-Spatial.covarianceRate*WilsonMaxwellBlock.Spatial.separation p q) := by
  have hrπ : r<Real.pi := (hrr.trans fluctuationRadius_le_one).trans_lt (by linarith [Real.two_le_pi])
  have hβ0 := couplingThreshold_pos.trans_le hβ
  have hdis (B : Finset (CoTreeLink n)) : Disjoint (s B) B :=
    (patternGoodRegion_disjoint n B).mono_left (hs B)
  let D := Real.exp (Spatial.heatBathRate/2)*
    Real.exp (-Spatial.covarianceRate*WilsonMaxwellBlock.Spatial.separation p q)
  have hD : 0≤D := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  let I (B : Finset (CoTreeLink n)) (u : Plaquette 4 (doubleIndex n)) :=
    ∫v,frozenPlaquetteBudget n β r (s B) (fun k => logChart (v.1 k)) u
      ∂patternRegionJointLaw n β r B (s B)
  have hi (B : Finset (CoTreeLink n)) :
      (∫v,|plaquetteCovarianceKernel n β hr hrπ.le (s B) p q v.1|
        ∂patternRegionJointLaw n β r B (s B))≤(I B p+I B q)*D := by
    have := patternRegionJointLaw_probability n β hr hrπ B (s B)
    have hK := integrable_continuous (patternRegionJointLaw n β r B (s B))
      (⟨fun v => |plaquetteCovarianceKernel n β hr hrπ.le (s B) p q v.1|,
        (plaquetteCovarianceKernel n β hr hrπ.le (s B) p q).continuous.abs.comp continuous_fst⟩)
    have hp := integrable_frozenPlaquetteBudget n β hr hrπ B (s B) p
    have hq := integrable_frozenPlaquetteBudget n β hr hrπ B (s B) q
    have h := integral_mono_ae hK ((hp.add hq).mul_const D)
      (ae_abs_plaquetteCovarianceKernel_le n hβ hr hrr B (s B) (hs B) p q)
    rw [integral_mul_const] at h
    simp only [Pi.add_apply,ContinuousMap.coe_mk] at h
    rw [integral_add hp hq] at h
    exact h
  dsimp only
  unfold discardedPlaquetteAbsolute
  calc
    _ ≤ ∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*((I B p+I B q)*D) :=
      Finset.sum_le_sum (fun B _ => mul_le_mul_of_nonneg_left (hi B) measureReal_nonneg)
    _ = ((∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*I B p)+
        (∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*I B q))*D := by
      simp only [←mul_assoc,mul_add]
      rw [←Finset.sum_mul,Finset.sum_add_distrib]
    _ ≤ (averagedPlaquetteBudget+averagedPlaquetteBudget)*D :=
      mul_le_mul_of_nonneg_right (add_le_add
        (pattern_frozenPlaquetteBudget_le n hβ0 hr hrπ s hdis p)
        (pattern_frozenPlaquetteBudget_le n hβ0 hr hrπ s hdis q)) hD
    _ = _ := by dsimp only [D];ring

/-- The complete spatial row constant for the averaged discarded covariance. -/
def discardedSpatialConstant : ℝ :=
  (2*averagedPlaquetteBudget*Real.exp (Spatial.heatBathRate/2))*
    (16*exponentialVolumeBound 4 Spatial.spatialRate)
lemma discardedSpatialConstant_pos : 0<discardedSpatialConstant := by
  have h := averagedPlaquetteBudget_pos
  have hη := Spatial.spatialRate_pos
  have he : Real.exp (-(Spatial.spatialRate/4))<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd : 0<1-Real.exp (-(Spatial.spatialRate/4)) := by linarith
  unfold discardedSpatialConstant exponentialVolumeBound
  norm_num only [Nat.cast_ofNat]
  positivity

/-- All plaquette orientations and diagonal terms are included. The rate and
constant are fixed before the volume, coupling, radius and random region. -/
theorem discardedPlaquetteAbsolute_weighted_sum (n : ℕ) {β r : ℝ}
    (hβ : couplingThreshold≤β) (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (hs : ∀B,s B⊆patternGoodRegion n B) (p : Plaquette 4 (doubleIndex n)) :
    let hrπ : r≤Real.pi := (hrr.trans fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi])
    (∑q : Plaquette 4 (doubleIndex n),Real.exp (Spatial.spatialRate*WilsonMaxwellBlock.Spatial.separation p q)*
      discardedPlaquetteAbsolute n β hr hrπ s p q)≤discardedSpatialConstant := by
  dsimp only
  have hb (q : Plaquette 4 (doubleIndex n)) :
      Real.exp (Spatial.spatialRate*WilsonMaxwellBlock.Spatial.separation p q)*
        discardedPlaquetteAbsolute n β hr
          ((hrr.trans fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi])) s p q≤
      (2*averagedPlaquetteBudget*Real.exp (Spatial.heatBathRate/2))*
        Real.exp (-Spatial.spatialRate*WilsonMaxwellBlock.Spatial.separation p q) := by
    apply (mul_le_mul_of_nonneg_left (discardedPlaquetteAbsolute_le n hβ hr hrr s hs p q)
      (Real.exp_nonneg _)).trans_eq
    rw [mul_left_comm,←Real.exp_add]
    congr 2
    unfold Spatial.spatialRate
    ring
  apply (Finset.sum_le_sum (fun q _ => hb q)).trans
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (WilsonMaxwellBlock.Spatial.sum_exp_separation_le Spatial.spatialRate_pos p)
    (by have h := averagedPlaquetteBudget_pos;positivity)

/-- The signed discarded term in the exact original-law covariance split. -/
def discardedPlaquetteCovariance (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (p q : Plaquette 4 (doubleIndex n)) : ℝ :=
  ∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*
    ∫v,plaquetteCovarianceKernel n β hr hrπ (s B) p q v.1
      ∂patternRegionJointLaw n β r B (s B)

lemma abs_discardedPlaquetteCovariance_le (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (p q : Plaquette 4 (doubleIndex n)) :
    |discardedPlaquetteCovariance n β hr hrπ s p q|≤discardedPlaquetteAbsolute n β hr hrπ s p q := by
  unfold discardedPlaquetteCovariance discardedPlaquetteAbsolute
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro B hB
  rw [abs_mul,abs_of_nonneg measureReal_nonneg]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) measureReal_nonneg

theorem discardedPlaquetteCovariance_weighted_sum (n : ℕ) {β r : ℝ}
    (hβ : couplingThreshold≤β) (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (hs : ∀B,s B⊆patternGoodRegion n B) (p : Plaquette 4 (doubleIndex n)) :
    let hrπ : r≤Real.pi := (hrr.trans fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi])
    (∑q : Plaquette 4 (doubleIndex n),Real.exp (Spatial.spatialRate*WilsonMaxwellBlock.Spatial.separation p q)*
      |discardedPlaquetteCovariance n β hr hrπ s p q|)≤discardedSpatialConstant := by
  dsimp only
  have hrπ : r≤Real.pi := (hrr.trans fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi])
  have hpoint (q : Plaquette 4 (doubleIndex n)) :
      Real.exp (Spatial.spatialRate*WilsonMaxwellBlock.Spatial.separation p q)*
        |discardedPlaquetteCovariance n β hr hrπ s p q|≤
      Real.exp (Spatial.spatialRate*WilsonMaxwellBlock.Spatial.separation p q)*
        discardedPlaquetteAbsolute n β hr hrπ s p q :=
    mul_le_mul_of_nonneg_left (abs_discardedPlaquetteCovariance_le n β hr hrπ s p q)
      (Real.exp_nonneg _)
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun (q : Plaquette 4 (doubleIndex n)) _ => hpoint q)
  exact hsum.trans (discardedPlaquetteAbsolute_weighted_sum n hβ hr hrr s hs p)

/-- The actual beta-normalized plaquette mean in the retained group field. -/
def plaquetteMeanKernel (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (s : Finset (CoTreeLink n)) (p : Plaquette 4 (doubleIndex n)) : C(Field n,ℝ) :=
  let _ := smallHaar_probability hr hrπ
  project (Measure.pi (fun _ : CoTreeLink n => smallHaar r))
    (regionWeight n β s) (regionWeight_pos n β s) ((reducedPlaquette n β p).comp (pinMap sᶜ))

/-- Covariance of the transported plaquette means under the original pattern
weights and the exact generated exterior laws. -/
def transportedPlaquetteCovariance (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (p q : Plaquette 4 (doubleIndex n)) : ℝ :=
  (∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*
    ∫v,plaquetteMeanKernel n β hr hrπ (s B) p v.1*plaquetteMeanKernel n β hr hrπ (s B) q v.1
      ∂patternRegionJointLaw n β r B (s B))-
    (∫v,reducedPlaquette n β p v ∂reducedLaw n β 1)*(∫v,reducedPlaquette n β q v ∂reducedLaw n β 1)

/-- Original unconditioned covariance is the sum of the proved local
fluctuation term and the explicit transported-mean remainder. -/
theorem reducedPlaquette_covariance_decomposition (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (hs : ∀B,Disjoint (s B) B) (p q : Plaquette 4 (doubleIndex n)) :
    _root_.ProbabilityTheory.covariance (reducedPlaquette n β p) (reducedPlaquette n β q)
      (reducedLaw n β 1)=
      discardedPlaquetteCovariance n β hr hrπ.le s p q+transportedPlaquetteCovariance n β hr hrπ.le s p q := by
  have := smallHaar_probability hr hrπ.le
  have := patternHaar_probability n hr hrπ
  rw [original_covariance_local_decomposition n β hr hrπ s hs (reducedPlaquette n β p) (reducedPlaquette n β q)]
  unfold discardedPlaquetteCovariance transportedPlaquetteCovariance
  have h1 (B : Finset (CoTreeLink n)) := patternRegion_integral_fst n β hr hrπ B (s B)
    (plaquetteCovarianceKernel n β hr hrπ.le (s B) p q)
  have h2 (B : Finset (CoTreeLink n)) := patternRegion_integral_fst n β hr hrπ B (s B)
    (plaquetteMeanKernel n β hr hrπ.le (s B) p*plaquetteMeanKernel n β hr hrπ.le (s B) q)
  simp only [ContinuousMap.mul_apply] at h2
  simp_rw [h1,h2]
  unfold plaquetteCovarianceKernel plaquetteMeanKernel
  ring

/-- Gauge-invariant plaquette covariance retains the original Wilson fiber,
including its integrated tree coordinates. -/
theorem conditionalPlaquette_covariance_eq_reduced (n : ℕ) (β : ℝ)
    (p q : Plaquette 4 (doubleIndex n)) :
    _root_.ProbabilityTheory.covariance
      (fun f => β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p (chart n (1,f)))
      (fun f => β*SU2WilsonAssembly.ScaleTwo.plaquetteAction q (chart n (1,f)))
      (conditionalLaw n β 1)=
      _root_.ProbabilityTheory.covariance (reducedPlaquette n β p) (reducedPlaquette n β q)
        (reducedLaw n β 1) := by
  exact covariance_conditional_invariant n β 1
    (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction p) (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction q)
    (fun g U => by simp only [ContinuousMap.smul_apply,smul_eq_mul,plaquetteAction_gauge])
    (fun g U => by simp only [ContinuousMap.smul_apply,smul_eq_mul,plaquetteAction_gauge])

/-! ## Averaged finite changes of generated local normalizers -/

lemma measurable_boundaryDifference_collar_log (n : ℕ) (β r : ℝ)
    (s : Finset (CoTreeLink n)) (j k : CoTreeLink n) :
    Measurable (fun v : Field n × Field n =>
      frozenBoundaryDifference n β r s (collarExterior n s (fun l => logChart (v.1 l))) j k) := by
  have hc : Measurable (collarExterior n s) := by
    apply measurable_pi_lambda
    intro l
    by_cases hl : l∈interactionCollar n s
    · simpa only [collarExterior,ite_eq_left hl] using measurable_pi_apply l
    · simpa only [collarExterior,ite_eq_right hl] using (measurable_const (a := (0 : Vector)))
  have hl : Measurable (fun v : Field n × Field n => (fun l => logChart (v.1 l) : LogField n)) :=
    Measurable.of_eval (fun l => measurable_logChart.comp ((measurable_pi_apply l).comp measurable_fst))
  exact (measurable_frozenBoundaryDifference n β r s j k).comp (hc.comp hl)

lemma ae_abs_boundaryDifference_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius) (B s : Finset (CoTreeLink n))
    (hs : s⊆patternGoodRegion n B) (j k : CoTreeLink n) :
    ∀ᵐv ∂patternRegionJointLaw n β r B s,
      |frozenBoundaryDifference n β r s (collarExterior n s (fun l => logChart (v.1 l))) j k|≤
      ((512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2)))*
        Real.exp (-Spatial.covarianceRate*dist j.val.val k.val.val)/2)*
      (β*‖frozenMeanField n β r s (fun l => logChart (v.1 l)) j‖^2+
        β*‖frozenMeanField n β r s (fun l => logChart (v.1 l)) k‖^2) := by
  have hrπ : r<Real.pi := (hrr.trans fluctuationRadius_le_one).trans_lt (by linarith [Real.two_le_pi])
  filter_upwards [patternRegion_ae_collar n β hr hrπ B s hs] with v hv
  exact abs_frozenBoundaryDifference_collar_le n hβ hr hrr s _ (fun l hl => (hv l hl).le) j k

lemma integrable_boundaryDifference_collar_log (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius) (B s : Finset (CoTreeLink n))
    (hs : s⊆patternGoodRegion n B) (j k : CoTreeLink n) :
    Integrable (fun v : Field n × Field n =>
      frozenBoundaryDifference n β r s (collarExterior n s (fun l => logChart (v.1 l))) j k)
      (patternRegionJointLaw n β r B s) := by
  have hrπ : r<Real.pi := (hrr.trans fluctuationRadius_le_one).trans_lt (by linarith [Real.two_le_pi])
  have hi := (((pattern_frozenMean_memLp n β hr hrπ B s j).norm.integrable_sq.const_mul β).add
    ((pattern_frozenMean_memLp n β hr hrπ B s k).norm.integrable_sq.const_mul β)).const_mul
    ((512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2)))*
        Real.exp (-Spatial.covarianceRate*dist j.val.val k.val.val)/2)
  apply hi.mono' (measurable_boundaryDifference_collar_log n β r s j k).aestronglyMeasurable
  simpa only [Real.norm_eq_abs,Pi.add_apply] using ae_abs_boundaryDifference_le n hβ hr hrr B s hs j k

/-- The finite boundary change of the exact local normalizer, averaged over
all original bad patterns and their generated exterior laws. -/
def averagedBoundaryDifference (n : ℕ) (β r : ℝ)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (j k : CoTreeLink n) : ℝ :=
  ∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*
    ∫v,|frozenBoundaryDifference n β r (s B)
      (collarExterior n (s B) (fun l => logChart (v.1 l))) j k|
      ∂patternRegionJointLaw n β r B (s B)

theorem averagedBoundaryDifference_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (hs : ∀B,s B⊆patternGoodRegion n B) (j k : CoTreeLink n) :
    averagedBoundaryDifference n β r s j k≤
      (2*(512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2)))*thermalLinkBudget)*
        Real.exp (-Spatial.covarianceRate*dist j.val.val k.val.val) := by
  have hrπ : r<Real.pi := (hrr.trans fluctuationRadius_le_one).trans_lt (by linarith [Real.two_le_pi])
  have hβ0 := couplingThreshold_pos.trans_le hβ
  have hd (B : Finset (CoTreeLink n)) : Disjoint (s B) B :=
    (patternGoodRegion_disjoint n B).mono_left (hs B)
  let K := (512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2)))*
        Real.exp (-Spatial.covarianceRate*dist j.val.val k.val.val)/2
  have hK : 0≤K := by dsimp only [K];positivity
  let I (B : Finset (CoTreeLink n)) (l : CoTreeLink n) :=
    ∫v,β*‖frozenMeanField n β r (s B) (fun a => logChart (v.1 a)) l‖^2
      ∂patternRegionJointLaw n β r B (s B)
  have hi (B : Finset (CoTreeLink n)) :
      (∫v,|frozenBoundaryDifference n β r (s B)
        (collarExterior n (s B) (fun l => logChart (v.1 l))) j k|
        ∂patternRegionJointLaw n β r B (s B))≤K*(I B j+I B k) := by
    have hj := (pattern_frozenMean_memLp n β hr hrπ B (s B) j).norm.integrable_sq.const_mul β
    have hk := (pattern_frozenMean_memLp n β hr hrπ B (s B) k).norm.integrable_sq.const_mul β
    have h := integral_mono_ae (integrable_boundaryDifference_collar_log n hβ hr hrr B (s B) (hs B) j k).abs
      ((hj.add hk).const_mul K) (ae_abs_boundaryDifference_le n hβ hr hrr B (s B) (hs B) j k)
    rw [integral_const_mul] at h
    simp only [Pi.add_apply] at h
    rw [integral_add hj hk] at h
    exact h
  unfold averagedBoundaryDifference
  calc
    _ ≤∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*(K*(I B j+I B k)) :=
      Finset.sum_le_sum (fun B _ => mul_le_mul_of_nonneg_left (hi B) measureReal_nonneg)
    _ = K*((∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*I B j)+
        (∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*I B k)) := by
      simp only [mul_left_comm _ K,mul_add]
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
    _ ≤K*(2*thermalLinkBudget+2*thermalLinkBudget) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (pattern_frozenMean_budget n hβ0 hr hrπ s hd j)
        (pattern_frozenMean_budget n hβ0 hr hrπ s hd k)) hK
    _ = _ := by dsimp only [K];ring

/-- The rates and constants precede volume, coupling, good-region selection,
and both boundary indices; coincident indices are included. -/
theorem averagedBoundaryDifference_weighted_sum (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (hs : ∀B,s B⊆patternGoodRegion n B) (j : CoTreeLink n) :
    (∑k : CoTreeLink n,Real.exp (Spatial.spatialRate*dist j.val.val k.val.val)*
      averagedBoundaryDifference n β r s j k)≤
      2*thermalLinkBudget*Spatial.boundaryPartitionRowConstant := by
  let C := 2*(512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2)))*thermalLinkBudget
  have hC : 0≤C := by have h := thermalLinkBudget_pos;dsimp only [C];positivity
  have hb (k : CoTreeLink n) :
      Real.exp (Spatial.spatialRate*dist j.val.val k.val.val)*averagedBoundaryDifference n β r s j k≤
        C*Real.exp (-Spatial.spatialRate*dist j.val.val k.val.val) := by
    apply (mul_le_mul_of_nonneg_left (averagedBoundaryDifference_le n hβ hr hrr s hs j k)
      (Real.exp_nonneg _)).trans_eq
    rw [mul_left_comm,←Real.exp_add]
    congr 2
    unfold Spatial.spatialRate
    ring
  apply (Finset.sum_le_sum (fun k _ => hb k)).trans
  rw [←Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (sum_exp_coTree_dist_le n Spatial.spatialRate_pos j) hC).trans_eq
  dsimp only [C,Spatial.boundaryPartitionRowConstant]
  ring


/-! ## Simultaneous sources and nonlinear boundary remainders -/

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open CompactTransferGap WilsonBlockElimination

lemma reduced_plaquette_set_source_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (S : Finset (Plaquette 4 (doubleIndex n))) :
    (∫v,Real.exp (jointSourceScale*β*(∑p∈S,plaquetteAction p (sectionField n 1 v)))
      ∂reducedLaw n β 1)≤Real.exp ((S.card:ℝ)*(32*Real.log 2097152)) := by
  let F : C(FineConfig n,ℝ) := ⟨fun U => Real.exp (jointSourceScale*β*(∑p∈S,plaquetteAction p U)),
    ((continuous_finsetSum S (fun p _ => (plaquetteAction p).continuous)).const_mul (jointSourceScale*β)).rexp⟩
  have h := integral_conditional_invariant n β 1 F
    (fun g U => by simp only [F,ContinuousMap.coe_mk,plaquetteAction_gauge])
  change (∫f,Real.exp (jointSourceScale*β*(∑p∈S,plaquetteAction p (chart n (1,f))))
      ∂conditionalLaw n β 1)=_ at h
  dsimp only [F,ContinuousMap.coe_mk] at h
  rw [←h]
  exact conditional_plaquette_set_source_le n hβ S

lemma coTree_neighborhood_incidence_le (n : ℕ) (p : Plaquette 4 (doubleIndex n)) :
    Fintype.card {l : CoTreeLink n // p∈linkNeighborhood l.val.val}≤512 := by
  let f : {l : CoTreeLink n // p∈linkNeighborhood l.val.val} →
      {l : Link 4 (doubleIndex n) // p∈linkNeighborhood l} := fun l => ⟨l.val.val.val,l.property⟩
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    dsimp only [f] at h
    exact congrArg (fun x : {l : Link 4 (doubleIndex n) // p∈linkNeighborhood l} => x.val) h
  exact (Fintype.card_le_of_injective f hi).trans (neighborhood_incidence_le p)

lemma reduced_logCoordinateSet_square_le (n : ℕ) (S : Finset (CoTreeLink n)) (v : Field n) :
    (∑l∈S,‖logChart (v l)‖^2)≤
      262144*(∑p∈S.biUnion (fun l => linkNeighborhood l.val.val),plaquetteAction p (sectionField n 1 v)) := by
  have hl (l : CoTreeLink n) :
      ‖logChart (v l)‖^2≤512*∑p∈linkNeighborhood l.val.val,plaquetteAction p (sectionField n 1 v) := by
    have h := logarithmic_link_square_le n (sectionField n 1 v) (block_sectionField n 1 v) l.val.val
    rw [gaugeFix_sectionField] at h
    have he : sectionField n 1 v l.val.val=v l := by
      simp only [sectionField,chart_unused,rawJoin_cotree n (1,1) v l.val l.property]
    rw [he] at h
    exact h
  apply (Finset.sum_le_sum (fun l _ => hl l)).trans
  rw [←Finset.mul_sum]
  have h := Mettapedia.ProbabilityTheory.FiniteWitnesses.sum_neighborhoods_le_incidence
    (fun l : CoTreeLink n => linkNeighborhood l.val.val) (fun p => plaquetteAction p (sectionField n 1 v))
    (fun p => by rw [plaquetteAction_apply];exact (potential_bounds _).1)
    (coTree_neighborhood_incidence_le n) S
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤512)).trans_eq
  ring

/-- Curvature witnesses cost at most 512 in amplitude and 512 in overlap. -/
def jointLogSourceScale : ℝ := jointSourceScale/262144
lemma jointLogSourceScale_pos : 0<jointLogSourceScale := div_pos jointSourceScale_pos (by norm_num)

lemma measurable_exp_logCoordinateSet (n : ℕ) (β t : ℝ) (S : Finset (CoTreeLink n)) :
    Measurable (fun v : Field n => Real.exp (t*β*(∑l∈S,‖logChart (v l)‖^2))) := by
  apply Measurable.exp
  apply Measurable.const_mul
  exact Finset.measurable_sum S (fun l _ =>
    ((measurable_logChart.comp (measurable_pi_apply l)).norm).pow_const 2)

lemma integrable_exp_logCoordinateSet (n : ℕ) {β t : ℝ} (hβ : 0≤β) (ht : 0≤t)
    (S : Finset (CoTreeLink n)) :
    Integrable (fun v : Field n => Real.exp (t*β*(∑l∈S,‖logChart (v l)‖^2))) (reducedLaw n β 1) := by
  have hm := measurable_exp_logCoordinateSet n β t S
  have hb (v : Field n) : ‖Real.exp (t*β*(∑l∈S,‖logChart (v l)‖^2))‖≤
      Real.exp (t*β*((S.card:ℝ)*Real.pi^2)) := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg ht hβ)
    calc
      _ ≤∑_l∈S,Real.pi^2 := Finset.sum_le_sum (fun l _ =>
        (sq_le_sq₀ (norm_nonneg _) Real.pi_pos.le).mpr (norm_logChart_lt_pi _).le)
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]
  exact (MemLp.of_bound (p := 1) hm.aestronglyMeasurable _ (ae_of_all _ hb)).integrable le_rfl

/-- A fixed positive simultaneous logarithmic source, uniform in volume and
positive coupling, under the original unconditioned reduced Wilson law. -/
theorem reduced_logCoordinateSet_source_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (S : Finset (CoTreeLink n)) :
    (∫v,Real.exp (jointLogSourceScale*β*(∑l∈S,‖logChart (v l)‖^2))
      ∂reducedLaw n β 1)≤Real.exp ((S.card:ℝ)*(256*Real.log 2097152)) := by
  let T := S.biUnion (fun l => linkNeighborhood l.val.val)
  have hi : Integrable (fun v => Real.exp (jointSourceScale*β*(∑p∈T,plaquetteAction p (sectionField n 1 v))))
      (reducedLaw n β 1) := IntegralKernel.integrable_continuous_fun _
    (((continuous_finsetSum T (fun p _ => (plaquetteAction p).continuous.comp (continuous_sectionField n 1))).const_mul
      (jointSourceScale*β)).rexp)
  have hbound : (∫v,Real.exp (jointLogSourceScale*β*(∑l∈S,‖logChart (v l)‖^2))
      ∂reducedLaw n β 1)≤
      ∫v,Real.exp (jointSourceScale*β*(∑p∈T,plaquetteAction p (sectionField n 1 v))) ∂reducedLaw n β 1 := by
    apply integral_mono (integrable_exp_logCoordinateSet n hβ.le jointLogSourceScale_pos.le S) hi
    intro v
    apply Real.exp_le_exp.mpr
    apply (mul_le_mul_of_nonneg_left (reduced_logCoordinateSet_square_le n S v)
      (mul_nonneg jointLogSourceScale_pos.le hβ.le)).trans_eq
    unfold jointLogSourceScale
    ring
  apply hbound.trans ((reduced_plaquette_set_source_le n hβ T).trans _)
  apply Real.exp_le_exp.mpr
  have hc : (T.card:ℝ)≤8*S.card := by
    have h := Finset.card_biUnion_le_card_mul S (fun l => linkNeighborhood l.val.val) 8
      (fun l _ => card_linkNeighborhood_le l.val.val)
    dsimp only [T]
    exact_mod_cast (h.trans_eq (Nat.mul_comm _ _))
  have h := mul_le_mul_of_nonneg_right hc (show 0≤32*Real.log 2097152 by positivity)
  nlinarith only [h]

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonSmallField
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open CompactTransferGap WilsonBlockElimination WilsonPinnedIntegral
open Mettapedia.ProbabilityTheory.ConditionalMoments Mettapedia.ProbabilityTheory.FiniteWitnesses

lemma patternRegion_pin_integral (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (B s : Finset (CoTreeLink n)) (hsB : Disjoint s B) (F : Field n → ℝ)
    (hF : Measurable F) :
    (∫v,F (pin sᶜ v.1 v.2) ∂patternRegionJointLaw n β r B s)=
      ∫v,F v ∂ProbabilityTheory.cond (reducedLaw n β 1) (patternSet n r B) := by
  have hm := measurePreserving_patternRegionJointLaw n β hr hrπ B s hsB
  have h := integral_map (μ := patternRegionJointLaw n β r B s) hm.measurable.aemeasurable
    hF.aestronglyMeasurable
  rw [hm.map_eq] at h
  exact h.symm

theorem sum_patternRegion_pin_integral (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (hsB : ∀B,Disjoint (s B) B)
    (F : Field n → ℝ) (hF : Measurable F) (hi : Integrable F (reducedLaw n β 1)) :
    (∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*
      ∫v,F (pin (s B)ᶜ v.1 v.2) ∂patternRegionJointLaw n β r B (s B))=
      ∫v,F v ∂reducedLaw n β 1 := by
  simp_rw [patternRegion_pin_integral n β hr hrπ _ _ (hsB _) F hF]
  have h := integral_cond_finite_fibers (groupBad n r) (measurableSet_groupBad_event n hrπ.le) hi
  simpa only [patternSet_eq_groupBad] using h.symm

lemma norm_collar_log_le_pin (n : ℕ) (s : Finset (CoTreeLink n))
    (v : Field n × Field n) (j : CoTreeLink n) :
    ‖collarExterior n s (fun l => logChart (v.1 l)) j‖≤‖logChart (pin sᶜ v.1 v.2 j)‖ := by
  by_cases hj : j∈interactionCollar n s
  · have hs : j∉s := ((mem_interactionCollar n s j).mp hj).1
    simp only [collarExterior,ite_eq_left hj,pin,Finset.mem_compl,hs,not_false_eq_true,↓reduceIte]
    exact le_rfl
  · simp only [collarExterior,ite_eq_right hj,norm_zero]
    exact norm_nonneg _

def boundaryPairCoefficient {n : ℕ} (j k : CoTreeLink n) : ℝ :=
  (512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2)))*
    Real.exp (-Spatial.covarianceRate*dist j.val.val k.val.val)
lemma boundaryPairCoefficient_pos {n : ℕ} (j k : CoTreeLink n) : 0<boundaryPairCoefficient j k := by
  unfold boundaryPairCoefficient
  positivity

lemma ae_abs_boundaryDifference_source_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius) (B s : Finset (CoTreeLink n))
    (hs : s⊆patternGoodRegion n B) (j k : CoTreeLink n) :
    ∀ᵐv ∂patternRegionJointLaw n β r B s,
      |frozenBoundaryDifference n β r s (collarExterior n s (fun l => logChart (v.1 l))) j k|≤
      boundaryPairCoefficient j k*(β*(∑l∈({j,k} : Finset (CoTreeLink n)),‖logChart (pin sᶜ v.1 v.2 l)‖^2)) := by
  have hrπ : r<Real.pi := (hrr.trans fluctuationRadius_le_one).trans_lt (by linarith [Real.two_le_pi])
  have hβ0 := (couplingThreshold_pos.trans_le hβ).le
  filter_upwards [patternRegion_ae_collar n β hr hrπ B s hs] with v hv
  apply (abs_frozenBoundaryDifference_collar_product_le n hβ hr hrr s _
    (fun l hl => (hv l hl).le) j k).trans
  have hm := mul_le_mul (norm_collar_log_le_pin n s v j) (norm_collar_log_le_pin n s v k)
    (norm_nonneg _) (norm_nonneg _)
  have hpair : ‖logChart (pin sᶜ v.1 v.2 j)‖*‖logChart (pin sᶜ v.1 v.2 k)‖≤
      ∑l∈({j,k} : Finset (CoTreeLink n)),‖logChart (pin sᶜ v.1 v.2 l)‖^2 := by
    by_cases hjk : j=k
    · subst k;simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _),Finset.sum_singleton];nlinarith
    · rw [Finset.sum_pair hjk]
      nlinarith [sq_nonneg (‖logChart (pin sᶜ v.1 v.2 j)‖-‖logChart (pin sᶜ v.1 v.2 k)‖)]
  have h := mul_le_mul_of_nonneg_left (hm.trans hpair)
    (mul_nonneg (boundaryPairCoefficient_pos j k).le hβ0)
  dsimp only [boundaryPairCoefficient] at h ⊢
  convert h using 1 <;> ring

lemma pattern_integrable_exp_pin_logCoordinateSet (n : ℕ) {β t r : ℝ}
    (hβ : 0≤β) (ht : 0≤t) (hr : 0<r) (hrπ : r<Real.pi)
    (B s S : Finset (CoTreeLink n)) (hsB : Disjoint s B) :
    Integrable (fun v : Field n × Field n =>
      Real.exp (t*β*(∑l∈S,‖logChart (pin sᶜ v.1 v.2 l)‖^2))) (patternRegionJointLaw n β r B s) := by
  have hm := measurePreserving_patternRegionJointLaw n β hr hrπ B s hsB
  have hi := (memLp_cond (s := patternSet n r B) (memLp_one_iff_integrable.mpr (integrable_exp_logCoordinateSet n hβ ht S))).integrable le_rfl
  exact hm.integrable_comp_of_integrable hi

/-- Absolute exponential remainder of the exact four-normalizer increment,
with original pattern probabilities and the actual generated exterior laws. -/
def averagedBoundaryMayer (n : ℕ) (β r : ℝ)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (j k : CoTreeLink n) : ℝ :=
  ∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*
    ∫v,|Real.exp (frozenBoundaryDifference n β r (s B)
      (collarExterior n (s B) (fun l => logChart (v.1 l))) j k)-1|
      ∂patternRegionJointLaw n β r B (s B)

/-- Sufficient separation pays a nonlinear boundary remainder by an original
source moment. This is an averaged pair bound, not a conditional tail bound. -/
theorem averagedBoundaryMayer_le (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (hs : ∀B,s B⊆patternGoodRegion n B) (j k : CoTreeLink n)
    (hfar : boundaryPairCoefficient j k≤jointLogSourceScale/2) :
    averagedBoundaryMayer n β r s j k≤
      (2*boundaryPairCoefficient j k/jointLogSourceScale)*Real.exp (512*Real.log 2097152) := by
  have hrπ : r<Real.pi := (hrr.trans fluctuationRadius_le_one).trans_lt (by linarith [Real.two_le_pi])
  have hβ0 := couplingThreshold_pos.trans_le hβ
  have hd (B : Finset (CoTreeLink n)) : Disjoint (s B) B :=
    (patternGoodRegion_disjoint n B).mono_left (hs B)
  let K := 2*boundaryPairCoefficient j k/jointLogSourceScale
  have hK : 0≤K := by dsimp only [K];exact div_nonneg (mul_nonneg (by norm_num) (boundaryPairCoefficient_pos j k).le) jointLogSourceScale_pos.le
  let F (v : Field n) := Real.exp (jointLogSourceScale*β*(∑l∈({j,k} : Finset (CoTreeLink n)),‖logChart (v l)‖^2))
  have hF : Measurable F := measurable_exp_logCoordinateSet n β jointLogSourceScale {j,k}
  have hiF : Integrable F (reducedLaw n β 1) :=
    integrable_exp_logCoordinateSet n hβ0.le jointLogSourceScale_pos.le {j,k}
  have hi (B : Finset (CoTreeLink n)) :
      (∫v,|Real.exp (frozenBoundaryDifference n β r (s B)
        (collarExterior n (s B) (fun l => logChart (v.1 l))) j k)-1|
        ∂patternRegionJointLaw n β r B (s B))≤
      K*∫v,F (pin (s B)ᶜ v.1 v.2) ∂patternRegionJointLaw n β r B (s B) := by
    have hsource := (pattern_integrable_exp_pin_logCoordinateSet n hβ0.le jointLogSourceScale_pos.le
      hr hrπ B (s B) {j,k} (hd B)).const_mul K
    have hae : ∀ᵐv ∂patternRegionJointLaw n β r B (s B),
        |Real.exp (frozenBoundaryDifference n β r (s B)
          (collarExterior n (s B) (fun l => logChart (v.1 l))) j k)-1|≤K*F (pin (s B)ᶜ v.1 v.2) := by
      filter_upwards [ae_abs_boundaryDifference_source_le n hβ hr hrr B (s B) (hs B) j k] with v hv
      have h := abs_exp_sub_one_le_source (boundaryPairCoefficient_pos j k).le jointLogSourceScale_pos hfar
        (show 0≤β*(∑l∈({j,k} : Finset (CoTreeLink n)),‖logChart (pin (s B)ᶜ v.1 v.2 l)‖^2) by positivity) hv
      simpa only [K,F,mul_assoc] using h
    have hmM : Measurable (fun v : Field n × Field n =>
        |Real.exp (frozenBoundaryDifference n β r (s B)
          (collarExterior n (s B) (fun l => logChart (v.1 l))) j k)-1|) := by
      simpa only [Real.norm_eq_abs] using
        ((measurable_boundaryDifference_collar_log n β r (s B) j k).exp.sub_const 1).norm
    have hiM := hsource.mono' hmM.aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs,abs_abs] using hae)
    exact (integral_mono_ae hiM hsource hae).trans_eq (integral_const_mul _ _)
  unfold averagedBoundaryMayer
  calc
    _ ≤∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*
        (K*∫v,F (pin (s B)ᶜ v.1 v.2) ∂patternRegionJointLaw n β r B (s B)) :=
      Finset.sum_le_sum (fun B _ => mul_le_mul_of_nonneg_left (hi B) measureReal_nonneg)
    _ =K*∫v,F v ∂reducedLaw n β 1 := by
      simp_rw [mul_left_comm _ K]
      rw [←Finset.mul_sum,sum_patternRegion_pin_integral n β hr hrπ s hd F hF hiF]
    _ ≤K*Real.exp (512*Real.log 2097152) := by
      apply mul_le_mul_of_nonneg_left _ hK
      apply (reduced_logCoordinateSet_source_le n hβ0 {j,k}).trans
      apply Real.exp_le_exp.mpr
      have hc : (({j,k} : Finset (CoTreeLink n)).card:ℝ)≤2 := by by_cases hjk : j=k <;> simp [hjk]
      have h := mul_le_mul_of_nonneg_right hc (show 0≤256*Real.log 2097152 by positivity)
      nlinarith only [h]

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonSmallField
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge

def boundaryMayerConstant : ℝ :=
  (1024*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2))/jointLogSourceScale)*
    Real.exp (512*Real.log 2097152)
lemma boundaryMayerConstant_pos : 0<boundaryMayerConstant := by
  have h := jointLogSourceScale_pos
  unfold boundaryMayerConstant
  positivity

def boundarySourceDistance : ℝ :=
  Real.log (1024*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2))/jointLogSourceScale)/
    Spatial.covarianceRate

lemma boundaryPairCoefficient_le_of_distance {n : ℕ} (j k : CoTreeLink n)
    (hd : boundarySourceDistance≤dist j.val.val k.val.val) :
    boundaryPairCoefficient j k≤jointLogSourceScale/2 := by
  have hθ := jointLogSourceScale_pos
  have hκ := Spatial.covarianceRate_pos
  have hlog := (div_le_iff₀ hκ).mp hd
  have h := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by positivity)] at h
  have h' := (div_le_iff₀ hθ).mp h
  have he := mul_le_mul_of_nonneg_right h' (Real.exp_nonneg (-Spatial.covarianceRate*dist j.val.val k.val.val))
  have hsum : dist j.val.val k.val.val*Spatial.covarianceRate+
      (-Spatial.covarianceRate*dist j.val.val k.val.val)=0 := by ring
  have heq : Real.exp (dist j.val.val k.val.val*Spatial.covarianceRate)*jointLogSourceScale*
      Real.exp (-Spatial.covarianceRate*dist j.val.val k.val.val)=jointLogSourceScale := by
    rw [mul_right_comm _ jointLogSourceScale,←Real.exp_add,hsum,Real.exp_zero,one_mul]
  rw [heq] at he
  unfold boundaryPairCoefficient
  nlinarith only [he]

lemma averagedBoundaryMayer_nonneg (n : ℕ) (β r : ℝ)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (j k : CoTreeLink n) :
    0≤averagedBoundaryMayer n β r s j k := by
  apply Finset.sum_nonneg
  intro B hB
  exact mul_nonneg measureReal_nonneg (integral_nonneg (fun _ => abs_nonneg _))

theorem averagedBoundaryMayer_decay (n : ℕ) {β r : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (hs : ∀B,s B⊆patternGoodRegion n B) (j k : CoTreeLink n)
    (hfar : boundarySourceDistance≤dist j.val.val k.val.val) :
    averagedBoundaryMayer n β r s j k≤
      boundaryMayerConstant*Real.exp (-Spatial.covarianceRate*dist j.val.val k.val.val) := by
  apply (averagedBoundaryMayer_le n hβ hr hrr s hs j k
    (boundaryPairCoefficient_le_of_distance j k hfar)).trans_eq
  unfold boundaryPairCoefficient boundaryMayerConstant
  ring

/-- The distant pair remainders have a spatially summable tail. Increasing
the fixed distance cutoff makes this row bound arbitrarily small. -/
theorem averagedBoundaryMayer_tail_row (n : ℕ) {β r R : ℝ} (hβ : couplingThreshold≤β)
    (hr : 0<r) (hrr : r≤fluctuationRadius) (hR : boundarySourceDistance≤R)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (hs : ∀B,s B⊆patternGoodRegion n B) (j : CoTreeLink n) :
    (∑k∈Finset.univ.filter (fun k : CoTreeLink n => R≤dist j.val.val k.val.val),
      Real.exp (Spatial.spatialRate*dist j.val.val k.val.val)*averagedBoundaryMayer n β r s j k)≤
      boundaryMayerConstant*exponentialVolumeBound 4 (Spatial.covarianceRate/4)*
        Real.exp (-(Spatial.covarianceRate/4)*R) := by
  have ha : 0<Spatial.covarianceRate/4 := div_pos Spatial.covarianceRate_pos (by norm_num)
  let K := boundaryMayerConstant*Real.exp (-(Spatial.covarianceRate/4)*R)
  have hK : 0≤K := mul_nonneg boundaryMayerConstant_pos.le (Real.exp_nonneg _)
  have hb (k : CoTreeLink n) (hk : R≤dist j.val.val k.val.val) :
      Real.exp (Spatial.spatialRate*dist j.val.val k.val.val)*averagedBoundaryMayer n β r s j k≤
        K*Real.exp (-(Spatial.covarianceRate/4)*dist j.val.val k.val.val) := by
    apply (mul_le_mul_of_nonneg_left (averagedBoundaryMayer_decay n hβ hr hrr s hs j k (hR.trans hk))
      (Real.exp_nonneg _)).trans
    rw [mul_left_comm,←Real.exp_add]
    dsimp only [K]
    rw [mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ boundaryMayerConstant_pos.le
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hk ha.le
    unfold Spatial.spatialRate
    linarith
  apply (Finset.sum_le_sum (fun k hk => hb k (Finset.mem_filter.mp hk).2)).trans
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun k _ _ => mul_nonneg hK (Real.exp_nonneg _))).trans
  rw [←Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (sum_exp_coTree_dist_le n ha j) hK).trans_eq
  dsimp only [K]
  ring


/-! ## Simultaneous boundary families -/

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonSmallField
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open CompactTransferGap WilsonBlockElimination WilsonPinnedIntegral
open Mettapedia.ProbabilityTheory.ConditionalMoments Mettapedia.ProbabilityTheory.FiniteWitnesses

lemma measurable_boundaryDifference_group (n : ℕ) (β r : ℝ) (s : Finset (CoTreeLink n))
    (j k : CoTreeLink n) :
    Measurable (fun v : Field n =>
      frozenBoundaryDifference n β r s (collarExterior n s (fun l => logChart (v l))) j k) := by
  have h := (measurable_boundaryDifference_collar_log n β r s j k).comp
    (measurable_id.prodMk (measurable_const (a := (1 : Field n))))
  exact h

/-- Simultaneous nonlinear increments evaluated on a single field. Each pair
may use a different actual integration region. -/
def boundaryMayerProduct {I : Type*} [Fintype I] (n : ℕ) (β r : ℝ)
    (s : I → Finset (CoTreeLink n)) (j k : I → CoTreeLink n) (v : Field n) : ℝ :=
  ∏i : I,|Real.exp (frozenBoundaryDifference n β r (s i)
    (collarExterior n (s i) (fun l => logChart (v l))) (j i) (k i))-1|

lemma measurable_boundaryMayerProduct {I : Type*} [Fintype I] (n : ℕ) (β r : ℝ)
    (s : I → Finset (CoTreeLink n)) (j k : I → CoTreeLink n) :
    Measurable (boundaryMayerProduct n β r s j k) := by
  apply Finset.measurable_prod
  intro i hi
  simpa only [Real.norm_eq_abs] using
    ((measurable_boundaryDifference_group n β r (s i) (j i) (k i)).exp.sub_const 1).norm

theorem boundaryMayerProduct_le_source {I : Type*} [Fintype I] (n : ℕ)
    {β r : ℝ} (hβ : couplingThreshold≤β) (hr : 0<r) (hrr : r≤fluctuationRadius)
    (B : Finset (CoTreeLink n)) (s : I → Finset (CoTreeLink n))
    (hs : ∀i,s i⊆patternGoodRegion n B) (j k : I → CoTreeLink n)
    {D : ℕ} (hD : 0<D)
    (hinc : ∀l,Fintype.card {i : I // l∈({j i,k i} : Finset (CoTreeLink n))}≤D)
    (hfar : ∀i,boundaryPairCoefficient (j i) (k i)≤jointLogSourceScale/(2*D))
    {v : Field n} (hv : v∈patternSet n r B) :
    boundaryMayerProduct n β r s j k v≤
      (∏i : I,(2*D*boundaryPairCoefficient (j i) (k i)/jointLogSourceScale))*
      Real.exp (jointLogSourceScale*β*(∑l∈Finset.univ.biUnion (fun i : I => {j i,k i}),‖logChart (v l)‖^2)) := by
  have hrπ : r≤Real.pi := (hrr.trans fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi])
  have hβ0 := (couplingThreshold_pos.trans_le hβ).le
  have hz (i : I) := abs_frozenBoundaryDifference_source_le n hβ hr hrr (s i) _
    (fun l hl => (patternSet_collar_log_lt n hrπ B (s i) (hs i) hv l hl).le) (j i) (k i)
  have h := prod_exp_sub_one_le_source (fun i : I => ({j i,k i} : Finset (CoTreeLink n)))
    (fun i => boundaryPairCoefficient (j i) (k i))
    (fun i => frozenBoundaryDifference n β r (s i)
      (collarExterior n (s i) (fun l => logChart (v l))) (j i) (k i))
    (fun l => β*‖logChart (v l)‖^2) (fun l => mul_nonneg hβ0 (sq_nonneg _))
    hD hinc jointLogSourceScale_pos (fun i => (boundaryPairCoefficient_pos (j i) (k i)).le)
    hfar (fun i => by simpa only [←Finset.mul_sum,boundaryPairCoefficient] using hz i)
  simpa only [boundaryMayerProduct,←Finset.mul_sum,mul_assoc] using h

/-- The exact original-pattern average of a simultaneous family. -/
def averagedBoundaryMayerFamily {I : Type*} [Fintype I] (n : ℕ) (β r : ℝ)
    (s : Finset (CoTreeLink n) → I → Finset (CoTreeLink n)) (j k : I → CoTreeLink n) : ℝ :=
  ∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*
    ∫v,boundaryMayerProduct n β r (s B) j k v
      ∂ProbabilityTheory.cond (reducedLaw n β 1) (patternSet n r B)

theorem averagedBoundaryMayerFamily_le {I : Type*} [Fintype I] (n : ℕ)
    {β r : ℝ} (hβ : couplingThreshold≤β) (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n) → I → Finset (CoTreeLink n))
    (hs : ∀B i,s B i⊆patternGoodRegion n B) (j k : I → CoTreeLink n)
    {D : ℕ} (hD : 0<D)
    (hinc : ∀l,Fintype.card {i : I // l∈({j i,k i} : Finset (CoTreeLink n))}≤D)
    (hfar : ∀i,boundaryPairCoefficient (j i) (k i)≤jointLogSourceScale/(2*D)) :
    averagedBoundaryMayerFamily n β r s j k≤
      (∏i : I,(2*D*boundaryPairCoefficient (j i) (k i)/jointLogSourceScale))*
      Real.exp (((Finset.univ.biUnion (fun i : I => {j i,k i})).card:ℝ)*(256*Real.log 2097152)) := by
  have hrπ : r≤Real.pi := (hrr.trans fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi])
  have hβ0 := couplingThreshold_pos.trans_le hβ
  let S := Finset.univ.biUnion (fun i : I => ({j i,k i} : Finset (CoTreeLink n)))
  let K := ∏i : I,(2*D*boundaryPairCoefficient (j i) (k i)/jointLogSourceScale)
  have hK : 0≤K := Finset.prod_nonneg (fun i _ => div_nonneg
    (mul_nonneg (by positivity) (boundaryPairCoefficient_pos (j i) (k i)).le) jointLogSourceScale_pos.le)
  let F (v : Field n) := Real.exp (jointLogSourceScale*β*(∑l∈S,‖logChart (v l)‖^2))
  have hFi : Integrable F (reducedLaw n β 1) := integrable_exp_logCoordinateSet n hβ0.le jointLogSourceScale_pos.le S
  have hi (B : Finset (CoTreeLink n)) :
      (∫v,boundaryMayerProduct n β r (s B) j k v
        ∂ProbabilityTheory.cond (reducedLaw n β 1) (patternSet n r B))≤
      K*∫v,F v ∂ProbabilityTheory.cond (reducedLaw n β 1) (patternSet n r B) := by
    have hsource := ((memLp_cond (s := patternSet n r B) (memLp_one_iff_integrable.mpr hFi)).integrable le_rfl).const_mul K
    have hae : ∀ᵐv ∂ProbabilityTheory.cond (reducedLaw n β 1) (patternSet n r B),
        boundaryMayerProduct n β r (s B) j k v≤K*F v := by
      filter_upwards [ProbabilityTheory.ae_cond_mem (μ := reducedLaw n β 1) (measurableSet_patternSet n hrπ B)] with v hv
      exact boundaryMayerProduct_le_source n hβ hr hrr B (s B) (hs B) j k hD hinc hfar hv
    have hm := hsource.mono' (measurable_boundaryMayerProduct n β r (s B) j k).aestronglyMeasurable
      (by
        filter_upwards [hae] with v hv
        rw [Real.norm_eq_abs,abs_of_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _))]
        exact hv)
    exact (integral_mono_ae hm hsource hae).trans_eq (integral_const_mul _ _)
  unfold averagedBoundaryMayerFamily
  calc
    _ ≤∑B : Finset (CoTreeLink n),(reducedLaw n β 1).real (patternSet n r B)*
        (K*∫v,F v ∂ProbabilityTheory.cond (reducedLaw n β 1) (patternSet n r B)) :=
      Finset.sum_le_sum (fun B _ => mul_le_mul_of_nonneg_left (hi B) measureReal_nonneg)
    _ =K*∫v,F v ∂reducedLaw n β 1 := by
      simp_rw [mul_left_comm _ K]
      rw [←Finset.mul_sum]
      congr 1
      have h := integral_cond_finite_fibers (groupBad n r) (measurableSet_groupBad_event n hrπ) hFi
      simpa only [patternSet_eq_groupBad] using h.symm
    _ ≤_ := mul_le_mul_of_nonneg_left (reduced_logCoordinateSet_source_le n hβ0 S) hK


open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonSmallField
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge

/-- Uniform in finite family size at a fixed incidence bound. Source charges
are shared at repeated endpoints, retaining all dependence among the factors. -/
theorem averagedBoundaryMayerFamily_decay {I : Type*} [Fintype I] (n : ℕ)
    {β r : ℝ} (hβ : couplingThreshold≤β) (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n) → I → Finset (CoTreeLink n))
    (hs : ∀B i,s B i⊆patternGoodRegion n B) (j k : I → CoTreeLink n)
    {D : ℕ} (hD : 0<D)
    (hinc : ∀l,Fintype.card {i : I // l∈({j i,k i} : Finset (CoTreeLink n))}≤D)
    (hfar : ∀i,boundaryPairCoefficient (j i) (k i)≤jointLogSourceScale/(2*D)) :
    averagedBoundaryMayerFamily n β r s j k≤
      ((D:ℝ)*boundaryMayerConstant)^(Fintype.card I)*
        Real.exp (-Spatial.covarianceRate*(∑i : I,dist (j i).val.val (k i).val.val)) := by
  let U := Finset.univ.biUnion (fun i : I => ({j i,k i} : Finset (CoTreeLink n)))
  let A (i : I) := 2*D*boundaryPairCoefficient (j i) (k i)/jointLogSourceScale
  have ha (i : I) : 0≤A i := div_nonneg
    (mul_nonneg (by positivity) (boundaryPairCoefficient_pos (j i) (k i)).le) jointLogSourceScale_pos.le
  have hc : (U.card:ℝ)≤2*Fintype.card I := by
    have h := Finset.card_biUnion_le_card_mul Finset.univ
      (fun i : I => ({j i,k i} : Finset (CoTreeLink n))) 2
      (fun i _ => by by_cases h : j i=k i <;> simp [h])
    dsimp only [U]
    exact_mod_cast (h.trans_eq (by simp only [Finset.card_univ,Nat.mul_comm]))
  have hexp : Real.exp ((U.card:ℝ)*(256*Real.log 2097152))≤
      ∏_i : I,Real.exp (512*Real.log 2097152) := by
    rw [←Real.exp_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hc (show 0≤256*Real.log 2097152 by positivity)
    nlinarith only [h]
  apply (averagedBoundaryMayerFamily_le n hβ hr hrr s hs j k hD hinc hfar).trans
  change (∏i : I,A i)*Real.exp ((U.card:ℝ)*(256*Real.log 2097152))≤_
  apply (mul_le_mul_of_nonneg_left hexp (Finset.prod_nonneg (fun i _ => ha i))).trans_eq
  rw [←Finset.prod_mul_distrib]
  have he (i : I) : A i*Real.exp (512*Real.log 2097152)=
      ((D:ℝ)*boundaryMayerConstant)*Real.exp (-Spatial.covarianceRate*dist (j i).val.val (k i).val.val) := by
    unfold A boundaryPairCoefficient boundaryMayerConstant
    ring
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,←Real.exp_sum,←Finset.mul_sum]


open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonSmallField SU2WilsonCoordinates
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.ConditionalMoments

lemma boundaryMayerProduct_nonneg {I : Type*} [Fintype I] (n : ℕ) (β r : ℝ)
    (s : I → Finset (CoTreeLink n)) (j k : I → CoTreeLink n) (v : Field n) :
    0≤boundaryMayerProduct n β r s j k v := Finset.prod_nonneg (fun _ _ => abs_nonneg _)

lemma integrable_original_boundaryMayerProduct {I : Type*} [Fintype I] (n : ℕ)
    {β r : ℝ} (hβ : couplingThreshold≤β) (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n) → I → Finset (CoTreeLink n))
    (hs : ∀B i,s B i⊆patternGoodRegion n B) (j k : I → CoTreeLink n)
    {D : ℕ} (hD : 0<D)
    (hinc : ∀l,Fintype.card {i : I // l∈({j i,k i} : Finset (CoTreeLink n))}≤D)
    (hfar : ∀i,boundaryPairCoefficient (j i) (k i)≤jointLogSourceScale/(2*D)) :
    Integrable (fun v : Field n => boundaryMayerProduct n β r (s (groupBad n r v)) j k v)
      (reducedLaw n β 1) := by
  have hrπ : r≤Real.pi := (hrr.trans fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi])
  have hβ0 := couplingThreshold_pos.trans_le hβ
  have hi := (integrable_exp_logCoordinateSet n hβ0.le jointLogSourceScale_pos.le
    (Finset.univ.biUnion (fun i : I => ({j i,k i} : Finset (CoTreeLink n))))).const_mul
    (∏i : I,(2*D*boundaryPairCoefficient (j i) (k i)/jointLogSourceScale))
  apply hi.mono'
    (measurable_finite_fiber_select (groupBad n r) (measurableSet_groupBad_event n hrπ)
      (fun B => boundaryMayerProduct n β r (s B) j k) (fun B => measurable_boundaryMayerProduct n β r (s B) j k)).aestronglyMeasurable
  apply ae_of_all
  intro v
  rw [Real.norm_eq_abs,abs_of_nonneg (boundaryMayerProduct_nonneg n β r _ j k v)]
  exact boundaryMayerProduct_le_source n hβ hr hrr (groupBad n r v) _ (hs _) j k hD hinc hfar
    (by rw [patternSet_eq_groupBad];rfl)

theorem averagedBoundaryMayerFamily_eq_original_integral {I : Type*} [Fintype I] (n : ℕ)
    {β r : ℝ} (hβ : couplingThreshold≤β) (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n) → I → Finset (CoTreeLink n))
    (hs : ∀B i,s B i⊆patternGoodRegion n B) (j k : I → CoTreeLink n)
    {D : ℕ} (hD : 0<D)
    (hinc : ∀l,Fintype.card {i : I // l∈({j i,k i} : Finset (CoTreeLink n))}≤D)
    (hfar : ∀i,boundaryPairCoefficient (j i) (k i)≤jointLogSourceScale/(2*D)) :
    averagedBoundaryMayerFamily n β r s j k=
      ∫v,boundaryMayerProduct n β r (s (groupBad n r v)) j k v ∂reducedLaw n β 1 := by
  have hrπ : r≤Real.pi := (hrr.trans fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi])
  have h := integral_finite_fiber_select (reducedLaw n β 1) (groupBad n r)
    (measurableSet_groupBad_event n hrπ) (fun B => boundaryMayerProduct n β r (s B) j k)
    (integrable_original_boundaryMayerProduct n hβ hr hrr s hs j k hD hinc hfar)
  simpa only [averagedBoundaryMayerFamily,patternSet_eq_groupBad] using h.symm

/-- A simultaneous family bound under the original unconditioned reduced
Wilson law. Regions may depend on the actual bad pattern; the incidence and
separation requirements are explicit. This is not a connected expansion. -/
theorem original_boundaryMayerProduct_decay {I : Type*} [Fintype I] (n : ℕ)
    {β r : ℝ} (hβ : couplingThreshold≤β) (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n) → I → Finset (CoTreeLink n))
    (hs : ∀B i,s B i⊆patternGoodRegion n B) (j k : I → CoTreeLink n)
    {D : ℕ} (hD : 0<D)
    (hinc : ∀l,Fintype.card {i : I // l∈({j i,k i} : Finset (CoTreeLink n))}≤D)
    (hfar : ∀i,boundaryPairCoefficient (j i) (k i)≤jointLogSourceScale/(2*D)) :
    (∫v,boundaryMayerProduct n β r (s (groupBad n r v)) j k v ∂reducedLaw n β 1)≤
      ((D:ℝ)*boundaryMayerConstant)^(Fintype.card I)*
        Real.exp (-Spatial.covarianceRate*(∑i : I,dist (j i).val.val (k i).val.val)) := by
  rw [←averagedBoundaryMayerFamily_eq_original_integral n hβ hr hrr s hs j k hD hinc hfar]
  exact averagedBoundaryMayerFamily_decay n hβ hr hrr s hs j k hD hinc hfar

/-! ## Boundary families with weighted source incidence -/

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonSmallField
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.ConditionalMoments Mettapedia.ProbabilityTheory.FiniteWitnesses

/-! The sign-independent envelope retains the original law when it is
multiplied by a rare-event indicator. -/
open _root_.ProbabilityTheory
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonSmallField
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.ConditionalMoments Mettapedia.ProbabilityTheory.FiniteWitnesses

/-- A common envelope for both signs of every boundary interaction. -/
def boundaryMayerEnvelope {I : Type*} [Fintype I] (n : ℕ) (β r : ℝ)
    (s : I → Finset (CoTreeLink n)) (j k : I → CoTreeLink n) (v : Field n) : ℝ :=
  ∏i : I,(Real.exp |frozenBoundaryDifference n β r (s i)
    (collarExterior n (s i) (fun l => logChart (v l))) (j i) (k i)|-1)

lemma boundaryMayerEnvelope_nonneg {I : Type*} [Fintype I] (n : ℕ) (β r : ℝ)
    (s : I → Finset (CoTreeLink n)) (j k : I → CoTreeLink n) (v : Field n) :
    0≤boundaryMayerEnvelope n β r s j k v :=
  Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr (Real.one_le_exp_iff.mpr (abs_nonneg _)))

lemma measurable_boundaryMayerEnvelope {I : Type*} [Fintype I] (n : ℕ) (β r : ℝ)
    (s : I → Finset (CoTreeLink n)) (j k : I → CoTreeLink n) :
    Measurable (boundaryMayerEnvelope n β r s j k) := by
  apply Finset.measurable_prod
  intro i hi
  simpa only [Real.norm_eq_abs] using
    ((measurable_boundaryDifference_group n β r (s i) (j i) (k i)).norm.exp.sub_const 1)

lemma boundaryMayerEnvelope_dominates {I : Type*} [Fintype I] (n : ℕ) (β r : ℝ)
    (s : I → Finset (CoTreeLink n)) (j k : I → CoTreeLink n) (σ : I → ℝ)
    (hσ : ∀i,|σ i|≤1) (v : Field n) :
    (∏i : I,|Real.exp (σ i*frozenBoundaryDifference n β r (s i)
      (collarExterior n (s i) (fun l => logChart (v l))) (j i) (k i))-1|)≤
      boundaryMayerEnvelope n β r s j k v := by
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun i _ => abs_exp_mul_sub_one_le_exp_abs_sub_one (hσ i) _)

/-- Local factorials record the complete incidence cost of a finite family. -/
def boundaryFamilySourceBudget {I : Type*} [Fintype I] {n : ℕ}
    (j k : I → CoTreeLink n) (t : ℝ) : ℝ :=
  (∏i : I,boundaryPairCoefficient (j i) (k i))*(4/t)^(Fintype.card I)*
    ∏l∈Finset.univ.biUnion (fun i : I => ({j i,k i} : Finset (CoTreeLink n))),
      ((Fintype.card {i : I // l∈({j i,k i} : Finset (CoTreeLink n))}).factorial:ℝ)
lemma boundaryFamilySourceBudget_nonneg {I : Type*} [Fintype I] {n : ℕ}
    (j k : I → CoTreeLink n) {t : ℝ} (ht : 0≤t) : 0≤boundaryFamilySourceBudget j k t := by
  unfold boundaryFamilySourceBudget
  exact mul_nonneg (mul_nonneg
    (Finset.prod_nonneg (fun i _ => (boundaryPairCoefficient_pos (j i) (k i)).le))
    (pow_nonneg (div_nonneg (by norm_num) ht) _)) (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))

lemma boundaryMayerEnvelope_le_source {I : Type*} [Fintype I] (n : ℕ)
    {β r t : ℝ} (hβ : couplingThreshold≤β) (hr : 0<r) (hrr : r≤fluctuationRadius) (ht : 0<t)
    (B : Finset (CoTreeLink n)) (s : I → Finset (CoTreeLink n))
    (hs : ∀i,s i⊆patternGoodRegion n B) (j k : I → CoTreeLink n)
    (hcharge : ∀l∈Finset.univ.biUnion (fun i : I => ({j i,k i} : Finset (CoTreeLink n))),
      (∑i : I,if l∈({j i,k i} : Finset (CoTreeLink n)) then boundaryPairCoefficient (j i) (k i) else 0)≤t/2)
    {v : Field n} (hv : v∈patternSet n r B) :
    boundaryMayerEnvelope n β r s j k v≤boundaryFamilySourceBudget j k t*
      Real.exp (t*β*(∑l∈Finset.univ.biUnion (fun i : I => {j i,k i}),‖logChart (v l)‖^2)) := by
  have hrπ : r≤Real.pi := (hrr.trans fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi])
  have hβ0 := (couplingThreshold_pos.trans_le hβ).le
  have hz (i : I) := abs_frozenBoundaryDifference_source_le n hβ hr hrr (s i) _
    (fun l hl => (patternSet_collar_log_lt n hrπ B (s i) (hs i) hv l hl).le) (j i) (k i)
  have h := prod_exp_sub_one_le_weighted_source (fun i : I => ({j i,k i} : Finset (CoTreeLink n)))
    (fun i => Finset.insert_nonempty _ _) (M := 2)
    (fun i => by by_cases h : j i=k i <;> simp [h])
    (fun i => boundaryPairCoefficient (j i) (k i))
    (fun i => |frozenBoundaryDifference n β r (s i)
      (collarExterior n (s i) (fun l => logChart (v l))) (j i) (k i)|)
    (fun i => (boundaryPairCoefficient_pos (j i) (k i)).le)
    (fun l => β*‖logChart (v l)‖^2) (fun l => mul_nonneg hβ0 (sq_nonneg _)) ht
    (fun i => by simpa only [abs_abs,←Finset.mul_sum,boundaryPairCoefficient] using hz i) hcharge
  norm_num only [Nat.cast_ofNat,mul_one,show (2:ℝ)*2=4 by norm_num] at h
  simpa only [boundaryMayerEnvelope,boundaryFamilySourceBudget,←Finset.mul_sum,mul_assoc,
    abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (abs_nonneg _)))] using h

/-- A simultaneous second-moment bound under the original law. Half of the
available source is reserved for taking the square. -/
theorem original_boundaryMayerEnvelope_l2_bound {I : Type*} [Fintype I] (n : ℕ)
    {β r : ℝ} (hβ : couplingThreshold≤β) (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n) → I → Finset (CoTreeLink n))
    (hs : ∀B i,s B i⊆patternGoodRegion n B) (j k : I → CoTreeLink n)
    (hcharge : ∀l∈Finset.univ.biUnion (fun i : I => ({j i,k i} : Finset (CoTreeLink n))),
      (∑i : I,if l∈({j i,k i} : Finset (CoTreeLink n)) then boundaryPairCoefficient (j i) (k i) else 0)
        ≤jointLogSourceScale/4) :
    let U := Finset.univ.biUnion (fun i : I => ({j i,k i} : Finset (CoTreeLink n)))
    let K := boundaryFamilySourceBudget j k (jointLogSourceScale/2)
    let F := fun v => boundaryMayerEnvelope n β r (s (groupBad n r v)) j k v
    MemLp F 2 (reducedLaw n β 1) ∧
      (∫v,(F v)^2 ∂reducedLaw n β 1)≤K^2*Real.exp ((U.card:ℝ)*(256*Real.log 2097152)) := by
  let U := Finset.univ.biUnion (fun i : I => ({j i,k i} : Finset (CoTreeLink n)))
  let K := boundaryFamilySourceBudget j k (jointLogSourceScale/2)
  let F := fun v => boundaryMayerEnvelope n β r (s (groupBad n r v)) j k v
  let G := fun v : Field n => Real.exp ((jointLogSourceScale/2)*β*(∑l∈U,‖logChart (v l)‖^2))
  let J := fun v : Field n => Real.exp (jointLogSourceScale*β*(∑l∈U,‖logChart (v l)‖^2))
  have ht := jointLogSourceScale_pos
  have ht2 : 0<jointLogSourceScale/2 := by positivity
  have hK : 0≤K := boundaryFamilySourceBudget_nonneg j k ht2.le
  have hβ0 := couplingThreshold_pos.trans_le hβ
  have hrπ : r≤Real.pi := (hrr.trans fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi])
  have hJ : Integrable J (reducedLaw n β 1) := integrable_exp_logCoordinateSet n hβ0.le ht.le U
  have hGs (v : Field n) : (G v)^2=J v := by
    dsimp only [G,J]
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  have hG : MemLp G 2 (reducedLaw n β 1) := by
    apply (memLp_two_iff_integrable_sq (measurable_exp_logCoordinateSet n β (jointLogSourceScale/2) U).aestronglyMeasurable).mpr
    change Integrable (fun v => (G v)^2) (reducedLaw n β 1)
    simpa only [hGs] using hJ
  have hm : Measurable F := measurable_finite_fiber_select (groupBad n r) (measurableSet_groupBad_event n hrπ)
    (fun B => boundaryMayerEnvelope n β r (s B) j k) (fun B => measurable_boundaryMayerEnvelope n β r (s B) j k)
  have hFpos (v : Field n) : 0≤F v := boundaryMayerEnvelope_nonneg n β r _ j k v
  have hb (v : Field n) : F v≤K*G v :=
    boundaryMayerEnvelope_le_source n hβ hr hrr ht2 (groupBad n r v) _ (hs _) j k
      (fun l hl => by simpa only [div_div,show (2:ℝ)*2=4 by norm_num] using hcharge l hl) (by rw [patternSet_eq_groupBad];rfl)
  have hF : MemLp F 2 (reducedLaw n β 1) := (hG.const_mul K).mono' hm.aestronglyMeasurable
    (ae_of_all _ (fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (hFpos v)];exact hb v))
  refine ⟨hF,?_⟩
  apply (integral_mono hF.integrable_sq (hJ.const_mul (K^2)) (fun v => ?_)).trans
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (reduced_logCoordinateSet_source_le n hβ0 U) (sq_nonneg K)
  · have h := pow_le_pow_left₀ (hFpos v) (hb v) 2
    simpa only [mul_pow,hGs] using h

/-- Rare-event suppression and the entire interaction family are paid under
one original expectation; no independence or conditional tail is used. -/
theorem original_boundaryMayerEnvelope_event_le {I : Type*} [Fintype I] (n : ℕ)
    {β r : ℝ} (hβ : couplingThreshold≤β) (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n) → I → Finset (CoTreeLink n))
    (hs : ∀B i,s B i⊆patternGoodRegion n B) (j k : I → CoTreeLink n)
    (hcharge : ∀l∈Finset.univ.biUnion (fun i : I => ({j i,k i} : Finset (CoTreeLink n))),
      (∑i : I,if l∈({j i,k i} : Finset (CoTreeLink n)) then boundaryPairCoefficient (j i) (k i) else 0)
        ≤jointLogSourceScale/4) (E : Set (Field n)) :
    let U := Finset.univ.biUnion (fun i : I => ({j i,k i} : Finset (CoTreeLink n)))
    (∫v in E,boundaryMayerEnvelope n β r (s (groupBad n r v)) j k v ∂reducedLaw n β 1)≤
      boundaryFamilySourceBudget j k (jointLogSourceScale/2)*
        Real.exp (((U.card:ℝ)*(256*Real.log 2097152))/2)*Real.sqrt ((reducedLaw n β 1).real E) := by
  obtain ⟨hF,hF2⟩ := original_boundaryMayerEnvelope_l2_bound n hβ hr hrr s hs j k hcharge
  have h := setIntegral_abs_le_sqrt hF E
  simp only [abs_of_nonneg (boundaryMayerEnvelope_nonneg n β r _ j k _)] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hF2) (Real.sqrt_nonneg _)|>.trans_eq
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq
    (boundaryFamilySourceBudget_nonneg j k (div_nonneg jointLogSourceScale_pos.le (by norm_num))),←Real.exp_half]

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonSmallField
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.ConditionalMoments Mettapedia.ProbabilityTheory.FiniteWitnesses

/-- A source-based cost for the exact independent-coordinate bad mask. -/
def coordinateBadSourceCost (β r : ℝ) : ℝ :=
  jointLogSourceScale*β*r^2-256*Real.log 2097152

/-- Joint source moments imply a tail for the exact mask under its original
reduced Wilson law. The logarithmic-chart null set is handled explicitly. -/
theorem reduced_groupBad_tail_le (n : ℕ) {β r : ℝ} (hβ : 0<β) (hr : 0<r)
    (S : Finset (CoTreeLink n)) :
    (reducedLaw n β 1).real {v | S⊆groupBad n r v}≤
      Real.exp (-coordinateBadSourceCost β r*(S.card:ℝ)) := by
  let μ := reducedLaw n β 1
  let G := fun v : Field n => Real.exp (jointLogSourceScale*β*(∑l∈S,‖logChart (v l)‖^2))
  let ε := Real.exp (jointLogSourceScale*β*r^2*(S.card:ℝ))
  have hε : 0<ε := Real.exp_pos _
  have hinv : ∀ᵐv ∂μ,(fun l => expChart (logChart (v l)))=v :=
    (withDensity_absolutelyContinuous _ _).ae_le ae_pi_expChart_logChart
  have hsub : {v : Field n | S⊆groupBad n r v}≤ᵐ[μ]{v | ε≤G v} := by
    filter_upwards [hinv] with v hv
    intro hs
    have hnorm (l : CoTreeLink n) (hl : l∈S) : r≤‖logChart (v l)‖ := by
      have hb : v l∉chartBall r := (Finset.mem_filter.mp (hs hl)).2
      by_contra hn
      have hn' : ‖logChart (v l)‖<r := lt_of_not_ge hn
      apply hb
      exact ⟨logChart (v l),by simpa only [Metric.mem_ball,dist_zero_right] using hn',congrFun hv l⟩
    have hsum : (S.card:ℝ)*r^2≤∑l∈S,‖logChart (v l)‖^2 := by
      calc
        _ =∑_l∈S,r^2 := by simp only [Finset.sum_const,nsmul_eq_mul]
        _ ≤_ := Finset.sum_le_sum (fun l hl => (sq_le_sq₀ hr.le (norm_nonneg _)).mpr (hnorm l hl))
    change Real.exp _≤Real.exp _
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hsum (mul_nonneg jointLogSourceScale_pos.le hβ.le)
    nlinarith
  have hmono : μ.real {v | S⊆groupBad n r v}≤μ.real {v | ε≤G v} :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)
  have hM := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := G) (ae_of_all _ (fun _ => (Real.exp_pos _).le))
    (integrable_exp_logCoordinateSet n hβ.le jointLogSourceScale_pos.le S) ε
  have hs := reduced_logCoordinateSet_source_le n hβ S
  calc
    _ ≤Real.exp ((S.card:ℝ)*(256*Real.log 2097152))/ε := by
      apply (le_div_iff₀ hε).mpr
      have h := (mul_le_mul_of_nonneg_left hmono hε.le).trans (hM.trans hs)
      simpa only [mul_comm] using h
    _ =_ := by
      dsimp only [ε]
      rw [←Real.exp_sub]
      congr 1
      unfold coordinateBadSourceCost
      ring

/-- The bad mask and every boundary factor share the same original field.
No disjointness between bad sites and interaction endpoints is required. -/
theorem original_boundaryMayerEnvelope_badSet_le {I : Type*} [Fintype I] (n : ℕ)
    {β r : ℝ} (hβ : couplingThreshold≤β) (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n) → I → Finset (CoTreeLink n))
    (hs : ∀B i,s B i⊆patternGoodRegion n B) (j k : I → CoTreeLink n)
    (hcharge : ∀l∈Finset.univ.biUnion (fun i : I => ({j i,k i} : Finset (CoTreeLink n))),
      (∑i : I,if l∈({j i,k i} : Finset (CoTreeLink n)) then boundaryPairCoefficient (j i) (k i) else 0)
        ≤jointLogSourceScale/4) (S : Finset (CoTreeLink n)) :
    let U := Finset.univ.biUnion (fun i : I => ({j i,k i} : Finset (CoTreeLink n)))
    (∫v in {v | S⊆groupBad n r v},boundaryMayerEnvelope n β r (s (groupBad n r v)) j k v ∂reducedLaw n β 1)≤
      boundaryFamilySourceBudget j k (jointLogSourceScale/2)*
        Real.exp (((U.card:ℝ)*(256*Real.log 2097152)-coordinateBadSourceCost β r*(S.card:ℝ))/2) := by
  have h := original_boundaryMayerEnvelope_event_le n hβ hr hrr s hs j k hcharge {v | S⊆groupBad n r v}
  have ht := reduced_groupBad_tail_le n (couplingThreshold_pos.trans_le hβ) hr S
  have hK := boundaryFamilySourceBudget_nonneg j k (t := jointLogSourceScale/2)
    (div_nonneg jointLogSourceScale_pos.le (by norm_num))
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) (mul_nonneg hK (Real.exp_nonneg _))).trans_eq
  rw [←Real.exp_half,mul_assoc,←Real.exp_add]
  congr 2
  ring

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonSmallField
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.ConditionalMoments WilsonBlockElimination

/-- Every original normalized plaquette covariance has a coupling-independent
local budget. This includes coincident plaquettes and all contact pairs. -/
theorem conditional_plaquette_covariance_abs_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (p q : Plaquette 4 (doubleIndex n)) :
    |covariance (fun f => β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p (chart n (1,f)))
      (fun f => β*SU2WilsonAssembly.ScaleTwo.plaquetteAction q (chart n (1,f))) (conditionalLaw n β 1)|≤
      16*thermalLinkMoment 2 := by
  have hc : Continuous (fun f : Fluctuation n => chart n (1,f)) :=
    (PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp (continuous_const.prodMk continuous_id)
  let F (q : Plaquette 4 (doubleIndex n)) : C(Fluctuation n,ℝ) :=
    ⟨fun f => β*SU2WilsonAssembly.ScaleTwo.plaquetteAction q (chart n (1,f)),by fun_prop⟩
  have hmem (q : Plaquette 4 (doubleIndex n)) : MemLp (F q) 2 (conditionalLaw n β 1) :=
    MemLp.of_bound (F q).continuous.aestronglyMeasurable ‖F q‖ (ae_of_all _ (F q).norm_coe_le_norm)
  have hvar (q : Plaquette 4 (doubleIndex n)) : variance (F q) (conditionalLaw n β 1)≤16*thermalLinkMoment 2 := by
    rw [variance_eq_sub (hmem q)]
    simp only [Pi.pow_apply]
    have h := conditional_plaquette_second_le n hβ q
    change (∫f,(F q f)^2 ∂conditionalLaw n β 1)≤_ at h
    linarith [sq_nonneg (∫f,F q f ∂conditionalLaw n β 1)]
  have hC : 0≤16*thermalLinkMoment 2 := mul_nonneg (by norm_num) (thermalLinkMoment_pos 2).le
  have h := abs_covariance_le_exp_of_variance_le (F p) (F q) (hmem p) (hmem q) hC
    (t := 0) (by simpa using hvar p) (hvar q)
  simpa only [F,ContinuousMap.coe_mk,neg_zero,zero_div,Real.exp_zero,mul_one] using h

/-- The original-law contribution within any fixed distance has a uniform
spatial row bound. No field event is conditioned on or excluded. -/
theorem conditional_plaquette_near_weighted_sum (n : ℕ) {β η a : ℝ} (hβ : 0<β)
    (hη : 0≤η) (ha : 0<a) (R : ℝ) (p : Plaquette 4 (doubleIndex n)) :
    (∑q∈Finset.univ.filter (fun q : Plaquette 4 (doubleIndex n) => WilsonMaxwellBlock.Spatial.separation p q≤R),
      Real.exp (η*WilsonMaxwellBlock.Spatial.separation p q)*
        |covariance (fun f => β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p (chart n (1,f)))
          (fun f => β*SU2WilsonAssembly.ScaleTwo.plaquetteAction q (chart n (1,f))) (conditionalLaw n β 1)|)≤
      (16*thermalLinkMoment 2)*Real.exp ((η+a)*R)*(16*exponentialVolumeBound 4 a) := by
  let C := 16*thermalLinkMoment 2
  have hC : 0≤C := mul_nonneg (by norm_num) (thermalLinkMoment_pos 2).le
  have he (q : Plaquette 4 (doubleIndex n)) (hq : WilsonMaxwellBlock.Spatial.separation p q≤R) :
      Real.exp (η*WilsonMaxwellBlock.Spatial.separation p q)≤
        Real.exp ((η+a)*R)*Real.exp (-a*WilsonMaxwellBlock.Spatial.separation p q) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hq (add_nonneg hη ha.le)
    linarith
  calc
    _ ≤∑q∈Finset.univ.filter (fun q : Plaquette 4 (doubleIndex n) => WilsonMaxwellBlock.Spatial.separation p q≤R),
        (C*Real.exp ((η+a)*R))*Real.exp (-a*WilsonMaxwellBlock.Spatial.separation p q) := by
      apply Finset.sum_le_sum
      intro q hq
      have hc := conditional_plaquette_covariance_abs_le n hβ p q
      have h := mul_le_mul (he q (Finset.mem_filter.mp hq).2) hc (abs_nonneg _) (by positivity)
      convert h using 1 <;> ring
    _ ≤∑q : Plaquette 4 (doubleIndex n),(C*Real.exp ((η+a)*R))*Real.exp (-a*WilsonMaxwellBlock.Spatial.separation p q) :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)
    _ = (C*Real.exp ((η+a)*R))*(∑q : Plaquette 4 (doubleIndex n),Real.exp (-a*WilsonMaxwellBlock.Spatial.separation p q)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤_ := mul_le_mul_of_nonneg_left (WilsonMaxwellBlock.Spatial.sum_exp_separation_le ha p) (by positivity)

theorem boundaryMayerProduct_le_weighted_source {I : Type*} [Fintype I] (n : ℕ)
    {β r : ℝ} (hβ : couplingThreshold≤β) (hr : 0<r) (hrr : r≤fluctuationRadius)
    (B : Finset (CoTreeLink n)) (s : I → Finset (CoTreeLink n))
    (hs : ∀i,s i⊆patternGoodRegion n B) (j k : I → CoTreeLink n)
    (hcharge : ∀l∈Finset.univ.biUnion (fun i : I => ({j i,k i} : Finset (CoTreeLink n))),
      (∑i : I,if l∈({j i,k i} : Finset (CoTreeLink n)) then boundaryPairCoefficient (j i) (k i) else 0)
        ≤jointLogSourceScale/2)
    {v : Field n} (hv : v∈patternSet n r B) :
    boundaryMayerProduct n β r s j k v≤
      (∏i : I,boundaryPairCoefficient (j i) (k i))*(4/jointLogSourceScale)^(Fintype.card I)*
        (∏l∈Finset.univ.biUnion (fun i : I => ({j i,k i} : Finset (CoTreeLink n))),
          ((Fintype.card {i : I // l∈({j i,k i} : Finset (CoTreeLink n))}).factorial:ℝ))*
        Real.exp (jointLogSourceScale*β*(∑l∈Finset.univ.biUnion (fun i : I => {j i,k i}),‖logChart (v l)‖^2)) := by
  have hdom := boundaryMayerEnvelope_dominates n β r s j k (fun _ => 1) (fun _ => by norm_num) v
  have hsrc := boundaryMayerEnvelope_le_source n hβ hr hrr jointLogSourceScale_pos B s hs j k hcharge hv
  simpa only [boundaryMayerProduct,boundaryFamilySourceBudget,one_mul] using hdom.trans hsrc

/-- The source charge is a weighted sum at each link. There is no upper bound
on incidence; the corresponding local factorials are retained explicitly. -/
theorem original_boundaryMayerProduct_incidence_le {I : Type*} [Fintype I] (n : ℕ)
    {β r : ℝ} (hβ : couplingThreshold≤β) (hr : 0<r) (hrr : r≤fluctuationRadius)
    (s : Finset (CoTreeLink n) → I → Finset (CoTreeLink n))
    (hs : ∀B i,s B i⊆patternGoodRegion n B) (j k : I → CoTreeLink n)
    (hcharge : ∀l∈Finset.univ.biUnion (fun i : I => ({j i,k i} : Finset (CoTreeLink n))),
      (∑i : I,if l∈({j i,k i} : Finset (CoTreeLink n)) then boundaryPairCoefficient (j i) (k i) else 0)
        ≤jointLogSourceScale/2) :
    (∫v,boundaryMayerProduct n β r (s (groupBad n r v)) j k v ∂reducedLaw n β 1)≤
      (∏i : I,boundaryPairCoefficient (j i) (k i))*(4/jointLogSourceScale)^(Fintype.card I)*
        (∏l∈Finset.univ.biUnion (fun i : I => ({j i,k i} : Finset (CoTreeLink n))),
          ((Fintype.card {i : I // l∈({j i,k i} : Finset (CoTreeLink n))}).factorial:ℝ))*
        Real.exp (((Finset.univ.biUnion (fun i : I => {j i,k i})).card:ℝ)*(256*Real.log 2097152)) := by
  have hrπ : r≤Real.pi := (hrr.trans fluctuationRadius_le_one).trans (by linarith [Real.two_le_pi])
  have hβ0 := couplingThreshold_pos.trans_le hβ
  let U := Finset.univ.biUnion (fun i : I => ({j i,k i} : Finset (CoTreeLink n)))
  let K := (∏i : I,boundaryPairCoefficient (j i) (k i))*(4/jointLogSourceScale)^(Fintype.card I)*
    ∏l∈U,((Fintype.card {i : I // l∈({j i,k i} : Finset (CoTreeLink n))}).factorial:ℝ)
  have hK : 0≤K := mul_nonneg (mul_nonneg
    (Finset.prod_nonneg (fun i _ => (boundaryPairCoefficient_pos (j i) (k i)).le))
    (pow_nonneg (div_nonneg (by norm_num) jointLogSourceScale_pos.le) _)) (Finset.prod_nonneg (fun l _ => Nat.cast_nonneg _))
  let F (v : Field n) := Real.exp (jointLogSourceScale*β*(∑l∈U,‖logChart (v l)‖^2))
  have hFi : Integrable F (reducedLaw n β 1) :=
    integrable_exp_logCoordinateSet n hβ0.le jointLogSourceScale_pos.le U
  have hm : Measurable (fun v : Field n => boundaryMayerProduct n β r (s (groupBad n r v)) j k v) :=
    measurable_finite_fiber_select (groupBad n r) (measurableSet_groupBad_event n hrπ)
      (fun B => boundaryMayerProduct n β r (s B) j k) (fun B => measurable_boundaryMayerProduct n β r (s B) j k)
  have hb (v : Field n) : boundaryMayerProduct n β r (s (groupBad n r v)) j k v≤K*F v :=
    boundaryMayerProduct_le_weighted_source n hβ hr hrr (groupBad n r v) _ (hs _) j k hcharge
      (by rw [patternSet_eq_groupBad];rfl)
  have hi := (hFi.const_mul K).mono' hm.aestronglyMeasurable (ae_of_all _ (fun v => by
    rw [Real.norm_eq_abs,abs_of_nonneg (boundaryMayerProduct_nonneg n β r _ j k v)]
    exact hb v))
  apply (integral_mono hi (hFi.const_mul K) hb).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (reduced_logCoordinateSet_source_le n hβ0 U) hK


open StrongCouplingCrossing WilsonDyadicGeometry WilsonPatchGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonSmallField
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.ConditionalMoments Mettapedia.ProbabilityTheory.FiniteWitnesses
open Mettapedia.Combinatorics.PolymerGas

/-- The original link ball restricted to independent rooted coordinates. -/
def coTreeBall {n : ℕ} (t : ℝ) (j : CoTreeLink n) : Finset (CoTreeLink n) :=
  Finset.univ.filter (fun k => dist j.val.val k.val.val≤t)
lemma card_coTreeBall_bound {n : ℕ} (t : ℝ) (j : CoTreeLink n) :
    (coTreeBall t j).card≤ballCardBound t := by
  let e : CoTreeLink n ↪ Link 4 (doubleIndex n) :=
    ⟨fun k => k.val.val,fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  have hs : (coTreeBall t j).map e⊆linkBall t j.val.val := by
    intro k hk
    obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hk
    exact mem_linkBall.mpr (Finset.mem_filter.mp hl).2
  have h := (Finset.card_le_card hs).trans (card_linkBall_bound t j.val.val)
  simpa only [Finset.card_map] using h
lemma coTreeBall_incidence_bound {n : ℕ} (t : ℝ) (k : CoTreeLink n) :
    Fintype.card {j : CoTreeLink n // k∈coTreeBall t j}≤ballCardBound t := by
  simpa only [Fintype.card_subtype,coTreeBall,Finset.mem_filter,Finset.mem_univ,true_and,dist_comm]
    using card_coTreeBall_bound t k

lemma mem_patternGoodRegion_compl (n : ℕ) (B : Finset (CoTreeLink n)) (j : CoTreeLink n) :
    j∈(patternGoodRegion n B)ᶜ ↔ ∃k∈coTreeBall 2 j,k∈B := by
  simp only [Finset.mem_compl,patternGoodRegion,Finset.mem_filter,Finset.mem_univ,true_and,not_not]
  constructor
  · intro h
    obtain ⟨l,hl,hjl⟩ := Finset.mem_biUnion.mp h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hl
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [dist_comm] using mem_linkBall.mp hjl⟩,hk⟩
  · rintro ⟨k,hjk,hk⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨k.val.val,Finset.mem_image.mpr ⟨k,hk,rfl⟩,
      mem_linkBall.mpr (by simpa only [dist_comm] using (Finset.mem_filter.mp hjk).2)⟩

/-- The existing geometric adjacency, restricted to independent links. -/
def coTreeRegionGraph (n : ℕ) : SimpleGraph (CoTreeLink n) :=
  (regionGraph n).comap (fun l => l.val.val)
lemma coTreeRegionGraph_degree (n : ℕ) (j : CoTreeLink n) :
    (coTreeRegionGraph n).degree j≤ballCardBound 1 := by
  apply (Finset.card_le_card (s := (coTreeRegionGraph n).neighborFinset j) (t := coTreeBall 1 j) ?_).trans
    (card_coTreeBall_bound 1 j)
  intro k hk
  have h := ((coTreeRegionGraph n).mem_neighborFinset j k).mp hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2⟩

def coordinateRegionActivity (β r : ℝ) : ℝ :=
  (ballCardBound 2:ℝ)*Real.exp (-coordinateBadSourceCost β r/ballCardBound 2)
lemma coordinateRegionActivity_pos (β r : ℝ) : 0<coordinateRegionActivity β r :=
  mul_pos (by exact_mod_cast ballCardBound_pos 2) (Real.exp_pos _)

/-- The protected bad set is the exact complement of the selected good region. -/
theorem reduced_protectedBad_tail_le (n : ℕ) {β r : ℝ} (hβ : 0<β) (hr : 0<r)
    (hc : 0≤coordinateBadSourceCost β r) (S : Finset (CoTreeLink n)) :
    (reducedLaw n β 1).real {v | S⊆(patternGoodRegion n (groupBad n r v))ᶜ}≤
      (coordinateRegionActivity β r)^S.card := by
  have h := measure_all_exists_le (reducedLaw n β 1) (coTreeBall 2)
    (fun k : CoTreeLink n => {v : Field n | k∈groupBad n r v})
    (card_coTreeBall_bound 2) (coTreeBall_incidence_bound 2) (ballCardBound_pos 2) hc
    (fun T => by simpa only [Set.mem_ofPred_eq,Finset.subset_iff] using reduced_groupBad_tail_le n hβ hr T) S
  simpa only [Finset.subset_iff,mem_patternGoodRegion_compl,Set.mem_ofPred_eq,coordinateRegionActivity] using h

/-- The source threshold pays the square-root probability loss as well as
protective collars and connected-set entropy. -/
def coordinateSourceThreshold (r : ℝ) : ℝ :=
  (256*Real.log 2097152+2*(ballCardBound 2:ℝ)*(Real.log regionEntropy+1))/(jointLogSourceScale*r^2)
lemma coordinateBadSourceCost_lower {β r : ℝ} (hr : 0<r) (hβ : coordinateSourceThreshold r≤β) :
    2*(ballCardBound 2:ℝ)*(Real.log regionEntropy+1)≤coordinateBadSourceCost β r := by
  have ht := jointLogSourceScale_pos
  have h := (div_le_iff₀ (mul_pos ht (sq_pos_of_pos hr))).mp hβ
  unfold coordinateBadSourceCost
  nlinarith
lemma coordinateBadSourceCost_nonneg {β r : ℝ} (hr : 0<r) (hβ : coordinateSourceThreshold r≤β) :
    0≤coordinateBadSourceCost β r := by
  have h := coordinateBadSourceCost_lower hr hβ
  have he := Real.log_nonneg regionEntropy_one_le
  have hb : (0:ℝ)≤ballCardBound 2 := Nat.cast_nonneg _
  nlinarith

lemma coordinate_suppression_sqrt_beats_counting {β r : ℝ} (hr : 0<r)
    (hβ : coordinateSourceThreshold r≤β) :
    ((ballCardBound 1:ℝ)+1)^2*Real.sqrt (coordinateRegionActivity β r)≤Real.exp (-1) := by
  have hB : (0:ℝ)<ballCardBound 2 := by exact_mod_cast ballCardBound_pos 2
  have hB1 : (1:ℝ)≤ballCardBound 2 := by exact_mod_cast ballCardBound_pos 2
  have h := coordinateBadSourceCost_lower hr hβ
  have he : (-coordinateBadSourceCost β r/(ballCardBound 2:ℝ))/2≤-(Real.log regionEntropy+1) := by
    have hh := (div_le_iff₀ hB).mpr (show -coordinateBadSourceCost β r≤
      (-2*(Real.log regionEntropy+1))*(ballCardBound 2:ℝ) by nlinarith)
    linarith
  unfold coordinateRegionActivity
  rw [Real.sqrt_mul hB.le,←Real.exp_half]
  calc
    _ ≤((ballCardBound 1:ℝ)+1)^2*((ballCardBound 2:ℝ)*Real.exp ((-coordinateBadSourceCost β r/(ballCardBound 2:ℝ))/2)) := by
      gcongr
      nlinarith [Real.sq_sqrt hB.le,Real.sqrt_nonneg (ballCardBound 2:ℝ)]
    _ =regionEntropy*Real.exp ((-coordinateBadSourceCost β r/(ballCardBound 2:ℝ))/2) := by unfold regionEntropy;ring
    _ ≤regionEntropy*Real.exp (-(Real.log regionEntropy+1)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) regionEntropy_pos.le
    _ =Real.exp (-1) := by
      rw [show regionEntropy=Real.exp (Real.log regionEntropy) from (Real.exp_log regionEntropy_pos).symm,←Real.exp_add]
      congr 1
      rw [Real.log_exp]
      ring

/-- A fixed simultaneous interaction family can mark the complete rooted
connected bad-region sum. Its original-law moment prefactor remains explicit. -/
theorem original_boundaryMayerEnvelope_connected_layer_le {I : Type*} [Fintype I] (n : ℕ)
    {β r : ℝ} (hβ : couplingThreshold≤β) (hr : 0<r) (hrr : r≤fluctuationRadius)
    (hβs : coordinateSourceThreshold r≤β)
    (s : Finset (CoTreeLink n) → I → Finset (CoTreeLink n))
    (hs : ∀B i,s B i⊆patternGoodRegion n B) (j k : I → CoTreeLink n)
    (hcharge : ∀l∈Finset.univ.biUnion (fun i : I => ({j i,k i} : Finset (CoTreeLink n))),
      (∑i : I,if l∈({j i,k i} : Finset (CoTreeLink n)) then boundaryPairCoefficient (j i) (k i) else 0)
        ≤jointLogSourceScale/4) (root : CoTreeLink n) (m : ℕ) :
    let U := Finset.univ.biUnion (fun i : I => ({j i,k i} : Finset (CoTreeLink n)))
    (∑S∈rootedConnectedSets (coTreeRegionGraph n) root m,
      ∫v in {v | S⊆(patternGoodRegion n (groupBad n r v))ᶜ},
        boundaryMayerEnvelope n β r (s (groupBad n r v)) j k v ∂reducedLaw n β 1)≤
      boundaryFamilySourceBudget j k (jointLogSourceScale/2)*
        Real.exp (((U.card:ℝ)*(256*Real.log 2097152))/2)*Real.exp (-(m:ℝ)) := by
  let U := Finset.univ.biUnion (fun i : I => ({j i,k i} : Finset (CoTreeLink n)))
  let K := boundaryFamilySourceBudget j k (jointLogSourceScale/2)*Real.exp (((U.card:ℝ)*(256*Real.log 2097152))/2)
  have hK : 0≤K := mul_nonneg (boundaryFamilySourceBudget_nonneg j k (div_nonneg jointLogSourceScale_pos.le (by norm_num))) (Real.exp_nonneg _)
  have ht (S : Finset (CoTreeLink n)) := reduced_protectedBad_tail_le n (couplingThreshold_pos.trans_le hβ)
    hr (coordinateBadSourceCost_nonneg hr hβs) S
  have hm (S : Finset (CoTreeLink n)) := original_boundaryMayerEnvelope_event_le n hβ hr hrr s hs j k hcharge
    {v | S⊆(patternGoodRegion n (groupBad n r v))ᶜ}
  have hb (S : Finset (CoTreeLink n)) :
      (∫v in {v | S⊆(patternGoodRegion n (groupBad n r v))ᶜ},
        boundaryMayerEnvelope n β r (s (groupBad n r v)) j k v ∂reducedLaw n β 1)≤
        K*(Real.sqrt (coordinateRegionActivity β r))^S.card := by
    apply (hm S).trans
    apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ht S)) hK).trans_eq
    congr 1
    have hp (m : ℕ) : Real.sqrt ((coordinateRegionActivity β r)^m)=(Real.sqrt (coordinateRegionActivity β r))^m := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ,Real.sqrt_mul (pow_nonneg (coordinateRegionActivity_pos β r).le m),ih,pow_succ]
    exact hp S.card
  have h := sum_rootedConnectedSets_le (coTreeRegionGraph n) (coTreeRegionGraph_degree n) root m _ hK
    (Real.sqrt_nonneg (coordinateRegionActivity β r)) hb
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hK
  apply (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    (coordinate_suppression_sqrt_beats_counting hr hβs) m).trans_eq
  rw [←Real.exp_nat_mul]
  congr 1
  ring

open StrongCouplingCrossing WilsonDyadicGeometry WilsonPatchGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonSmallField
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.ConditionalMoments Mettapedia.ProbabilityTheory.FiniteWitnesses
open Mettapedia.Combinatorics.PolymerGas

lemma coTree_connected_distance_le_card (n : ℕ) (S : Finset (CoTreeLink n))
    (hS : ((coTreeRegionGraph n).induce (S : Set (CoTreeLink n))).Connected)
    {a b : CoTreeLink n} (ha : a∈S) (hb : b∈S) :
    dist a.val.val b.val.val≤(S.card:ℝ) := by
  simpa only [mul_one] using dist_le_card_of_connected (coTreeRegionGraph n) (fun l => l.val.val)
    (r := 1) (by norm_num) (fun u v h => h.2) hS ha hb

/-- A boundary family and a bad connection between two prescribed links are
paid simultaneously under the original law. The sum is uniform in its size
cutoff and in the spatial volume. -/
theorem original_boundaryMayerEnvelope_connected_spatial_sum_le {I : Type*} [Fintype I] (n : ℕ)
    {β r : ℝ} (hβ : couplingThreshold≤β) (hr : 0<r) (hrr : r≤fluctuationRadius)
    (hβs : coordinateSourceThreshold r≤β)
    (s : Finset (CoTreeLink n) → I → Finset (CoTreeLink n))
    (hs : ∀B i,s B i⊆patternGoodRegion n B) (j k : I → CoTreeLink n)
    (hcharge : ∀l∈Finset.univ.biUnion (fun i : I => ({j i,k i} : Finset (CoTreeLink n))),
      (∑i : I,if l∈({j i,k i} : Finset (CoTreeLink n)) then boundaryPairCoefficient (j i) (k i) else 0)
        ≤jointLogSourceScale/4) (a b : CoTreeLink n) (N : ℕ) :
    let U := Finset.univ.biUnion (fun i : I => ({j i,k i} : Finset (CoTreeLink n)))
    (∑m∈Finset.range N,∑S∈(rootedConnectedSets (coTreeRegionGraph n) a (m+1)).filter (fun S => b∈S),
      ∫v in {v | S⊆(patternGoodRegion n (groupBad n r v))ᶜ},
        boundaryMayerEnvelope n β r (s (groupBad n r v)) j k v ∂reducedLaw n β 1)≤
      (boundaryFamilySourceBudget j k (jointLogSourceScale/2)*
        Real.exp (((U.card:ℝ)*(256*Real.log 2097152))/2))*
          Real.exp (-dist a.val.val b.val.val/2)/(Real.exp (1/2)-1) := by
  let K := boundaryFamilySourceBudget j k (jointLogSourceScale/2)*
    Real.exp ((((Finset.univ.biUnion (fun i : I => ({j i,k i} : Finset (CoTreeLink n)))).card:ℝ)*(256*Real.log 2097152))/2)
  let w := fun S : Finset (CoTreeLink n) => ∫v in {v | S⊆(patternGoodRegion n (groupBad n r v))ᶜ},
    boundaryMayerEnvelope n β r (s (groupBad n r v)) j k v ∂reducedLaw n β 1
  have hK : 0≤K := mul_nonneg (boundaryFamilySourceBudget_nonneg j k
    (div_nonneg jointLogSourceScale_pos.le (by norm_num))) (Real.exp_nonneg _)
  have hw (S : Finset (CoTreeLink n)) : 0≤w S := integral_nonneg (fun v => boundaryMayerEnvelope_nonneg n β r _ j k v)
  have hl (m : ℕ) : (∑S∈(rootedConnectedSets (coTreeRegionGraph n) a (m+1)).filter (fun S => b∈S),w S)≤
      (K*Real.exp (-dist a.val.val b.val.val/2))*Real.exp (-((m+1:ℕ):ℝ)/2) := by
    by_cases he : ∃S∈rootedConnectedSets (coTreeRegionGraph n) a (m+1),b∈S
    · obtain ⟨S,hS,hb⟩ := he
      have ht : a∈S ∧ S.card=m+1 ∧ ((coTreeRegionGraph n).induce (S : Set (CoTreeLink n))).Connected := by
        simpa only [rootedConnectedSets,Finset.mem_filter,Finset.mem_univ,true_and] using hS
      have hd := coTree_connected_distance_le_card n S ht.2.2 ht.1 hb
      rw [ht.2.1] at hd
      calc
        _ ≤∑S∈rootedConnectedSets (coTreeRegionGraph n) a (m+1),w S :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun S _ _ => hw S)
        _ ≤K*Real.exp (-((m+1:ℕ):ℝ)) :=
          original_boundaryMayerEnvelope_connected_layer_le n hβ hr hrr hβs s hs j k hcharge a (m+1)
        _ ≤_ := by
          conv_rhs => rw [mul_assoc,←Real.exp_add]
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK
          linarith
    · have hf : (rootedConnectedSets (coTreeRegionGraph n) a (m+1)).filter (fun S => b∈S)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro S hS
        exact he ⟨S,(Finset.mem_filter.mp hS).1,(Finset.mem_filter.mp hS).2⟩
      rw [hf,Finset.sum_empty]
      positivity
  have hq0 : 0≤Real.exp (-(1/2:ℝ)) := (Real.exp_pos _).le
  have hq1 : Real.exp (-(1/2:ℝ))<1 := Real.exp_lt_one_iff.mpr (by norm_num)
  change (∑m∈Finset.range N,∑S∈(rootedConnectedSets (coTreeRegionGraph n) a (m+1)).filter (fun S => b∈S),w S)≤
    (K*Real.exp (-dist a.val.val b.val.val/2))/(Real.exp (1/2)-1)
  apply (Finset.sum_le_sum (fun m _ => hl m)).trans
  rw [←Finset.mul_sum]
  have heq (m : ℕ) : Real.exp (-((m+1:ℕ):ℝ)/2)=(Real.exp (-(1/2:ℝ)))^(m+1) := by
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [heq]
  have hg := sum_geometric_shift_le hq0 hq1 N
  apply (mul_le_mul_of_nonneg_left hg (mul_nonneg hK (Real.exp_nonneg _))).trans_eq
  rw [Real.exp_neg]
  field_simp

open StrongCouplingCrossing WilsonDyadicGeometry WilsonPatchGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonSmallField
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.ConditionalMoments Mettapedia.ProbabilityTheory.FiniteWitnesses

/-- An auxiliary inner cutoff. The outer validity radius remains fixed. -/
def thermalRadius (A β : ℝ) : ℝ := Real.sqrt (A/β)
lemma thermalRadius_pos {A β : ℝ} (hA : 0<A) (hβ : 0<β) : 0<thermalRadius A β :=
  Real.sqrt_pos.mpr (div_pos hA hβ)
lemma thermalRadius_scaled_sq {A β : ℝ} (hA : 0≤A) (hβ : 0<β) :
    β*(thermalRadius A β)^2=A := by
  unfold thermalRadius
  rw [Real.sq_sqrt (div_nonneg hA hβ.le)]
  field_simp

def thermalCouplingThreshold (A : ℝ) : ℝ :=
  max couplingThreshold (A/workingRadius^2)
lemma thermalRadius_le_working {A β : ℝ} (hA : 0<A) (hβ : thermalCouplingThreshold A≤β) :
    thermalRadius A β≤workingRadius := by
  have hb : 0<β := couplingThreshold_pos.trans_le ((le_max_left _ _).trans hβ)
  have hAB : A≤β*workingRadius^2 := (div_le_iff₀ (sq_pos_of_pos workingRadius_pos)).mp ((le_max_right _ _).trans hβ)
  have hs := thermalRadius_scaled_sq hA.le hb
  have hrr : (thermalRadius A β)^2≤workingRadius^2 := (mul_le_mul_iff_right₀ hb).mp (by nlinarith)
  nlinarith [thermalRadius_pos hA hb,workingRadius_pos]

/-- Amplitude sufficient to pay the unit-graph connected entropy and the
square-root loss in the marked original-law estimate. -/
def thermalSourceAmplitude : ℝ :=
  (256*Real.log 2097152+2*(ballCardBound 2:ℝ)*(Real.log regionEntropy+1))/jointLogSourceScale
lemma thermalSourceAmplitude_pos : 0<thermalSourceAmplitude := by
  have hl : 0≤Real.log 2097152 := Real.log_nonneg (by norm_num)
  have he := Real.log_nonneg regionEntropy_one_le
  have hB : (0:ℝ)<ballCardBound 2 := by exact_mod_cast ballCardBound_pos 2
  apply div_pos _ jointLogSourceScale_pos
  nlinarith
lemma coordinateBadSourceCost_thermal {A β : ℝ} (hA : 0≤A) (hβ : 0<β) :
    coordinateBadSourceCost β (thermalRadius A β)=jointLogSourceScale*A-256*Real.log 2097152 := by
  unfold coordinateBadSourceCost
  rw [mul_assoc,thermalRadius_scaled_sq hA hβ]
lemma thermal_source_threshold {A β : ℝ} (hA : thermalSourceAmplitude≤A) (hβ : 0<β) :
    coordinateSourceThreshold (thermalRadius A β)≤β := by
  have hA0 := thermalSourceAmplitude_pos.trans_le hA
  have hr := thermalRadius_pos hA0 hβ
  apply (div_le_iff₀ (mul_pos jointLogSourceScale_pos (sq_pos_of_pos hr))).mpr
  have ha := (div_le_iff₀ jointLogSourceScale_pos).mp hA
  have hs := thermalRadius_scaled_sq hA0.le hβ
  calc
    _ ≤A*jointLogSourceScale := ha
    _ =β*(jointLogSourceScale*(thermalRadius A β)^2) := by
      rw [show β*(jointLogSourceScale*(thermalRadius A β)^2)=jointLogSourceScale*(β*(thermalRadius A β)^2) by ring,hs]
      ring

lemma thermal_norm_product_le {V : Type*} [SeminormedAddCommGroup V]
    {A β : ℝ} (hA : 0≤A) (hβ : 0<β) {v w : V}
    (hv : ‖v‖≤thermalRadius A β) (hw : ‖w‖≤thermalRadius A β) :
    β*‖v‖*‖w‖≤A := by
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul hv hw (norm_nonneg _) (Real.sqrt_nonneg _)) hβ.le
  have hs := thermalRadius_scaled_sq hA hβ
  nlinarith

/-- Every admissible collar history has the same deterministic bound at the
thermal cutoff. No averaging over the history is required. -/
theorem abs_thermal_boundaryDifference_le (n : ℕ) {A β : ℝ} (hA : 0<A)
    (hβ : thermalCouplingThreshold A≤β) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hc : ∀l∈interactionCollar n s,‖b l‖≤thermalRadius A β) (j k : CoTreeLink n) :
    |frozenBoundaryDifference n β (thermalRadius A β) s (collarExterior n s b) j k|≤
      A*boundaryPairCoefficient j k := by
  have hbc : couplingThreshold≤β := (le_max_left _ _).trans hβ
  have hb := couplingThreshold_pos.trans_le hbc
  have hr := thermalRadius_pos hA hb
  have hrr := (thermalRadius_le_working hA hβ).trans workingRadius_le
  have h := abs_frozenBoundaryDifference_collar_product_le n hbc hr hrr s b hc j k
  have hn := collarExterior_norm_le n s b hr.le hc
  apply h.trans
  have hm := mul_le_mul_of_nonneg_left (thermal_norm_product_le hA.le hb (hn j) (hn k))
    (boundaryPairCoefficient_pos j k).le
  unfold boundaryPairCoefficient at hm ⊢
  convert hm using 1 <;> ring

/-- A finite collection of arbitrary admissible collar histories is controlled
pointwise, without a degree cap, factorial incidence loss, or independence. -/
theorem thermal_boundaryMayer_family_le {I : Type*} [Fintype I] (n : ℕ) {A β : ℝ}
    (hA : 0<A) (hβ : thermalCouplingThreshold A≤β) (s : I → Finset (CoTreeLink n))
    (b : I → LogField n) (hc : ∀i l,l∈interactionCollar n (s i) → ‖b i l‖≤thermalRadius A β)
    (j k : I → CoTreeLink n) (σ : I → ℝ) (hσ : ∀i,|σ i|≤1) :
    (∏i : I,|Real.exp (σ i*frozenBoundaryDifference n β (thermalRadius A β) (s i)
      (collarExterior n (s i) (b i)) (j i) (k i))-1|)≤
      ∏i : I,(Real.exp (A*boundaryPairCoefficient (j i) (k i))-1) := by
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro i hi
  apply (abs_exp_mul_sub_one_le_exp_abs_sub_one (hσ i) _).trans
  exact sub_le_sub_right (Real.exp_le_exp.mpr (abs_thermal_boundaryDifference_le n hA hβ (s i) (b i) (hc i) (j i) (k i))) 1

/-- The bad-pattern cost at the auxiliary inner radius is uniform in beta
and volume. The law is still the original unconditioned Wilson law. -/
theorem reduced_thermal_bad_tail_le (n : ℕ) {A β : ℝ} (hA : 0<A) (hβ : 0<β)
    (S : Finset (CoTreeLink n)) :
    (reducedLaw n β 1).real {v | S⊆groupBad n (thermalRadius A β) v}≤
      Real.exp (-(jointLogSourceScale*A-256*Real.log 2097152)*(S.card:ℝ)) := by
  simpa only [coordinateBadSourceCost_thermal hA.le hβ] using
    reduced_groupBad_tail_le n hβ (thermalRadius_pos hA hβ) S

open WilsonPinnedIntegral Mettapedia.ProbabilityTheory.LogConcave

/-- The actual collar normalizer after retaining only a selected boundary
patch. It is a function of the selected collar coordinates exactly. -/
def collarSubsetLogPartition (n : ℕ) (β r : ℝ) (s : Finset (CoTreeLink n))
    (b : LogField n) (T : Finset (CoTreeLink n)) : ℝ :=
  frozenLogPartition n β r s (pin T (collarExterior n s b) 0)

lemma collarSubsetLogPartition_local (n : ℕ) (β r : ℝ) (s T : Finset (CoTreeLink n))
    (b b' : LogField n) (he : ∀l∈T∩interactionCollar n s,b l=b' l) :
    collarSubsetLogPartition n β r s b T=collarSubsetLogPartition n β r s b' T := by
  unfold collarSubsetLogPartition
  congr 1
  funext l
  by_cases ht : l∈T
  · by_cases hc : l∈interactionCollar n s
    · simp [pin,collarExterior,ht,hc,he l (Finset.mem_inter.mpr ⟨ht,hc⟩)]
    · simp [pin,collarExterior,ht,hc]
  · simp [pin,ht]

/-- Pointwise mixed patch control for arbitrary intermediate masks. No
support is silently reduced to the two differentiated endpoints. -/
theorem thermal_collarSubset_mixed_le (n : ℕ) {A β : ℝ} (hA : 0<A)
    (hβ : thermalCouplingThreshold A≤β) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hc : ∀l∈interactionCollar n s,‖b l‖≤thermalRadius A β)
    (H P Q : Finset (CoTreeLink n)) (hHP : Disjoint H P) (hHQ : Disjoint H Q) (hPQ : Disjoint P Q)
    (hP : P⊆sᶜ) (hQ : Q⊆sᶜ) :
    |collarSubsetLogPartition n β (thermalRadius A β) s b (H∪P∪Q)-
      collarSubsetLogPartition n β (thermalRadius A β) s b (H∪P)-
      collarSubsetLogPartition n β (thermalRadius A β) s b (H∪Q)+
      collarSubsetLogPartition n β (thermalRadius A β) s b H|≤
        ∑j∈P,∑k∈Q,A*boundaryPairCoefficient j k := by
  have hbc : couplingThreshold≤β := (le_max_left _ _).trans hβ
  have hb := couplingThreshold_pos.trans_le hbc
  have hr := thermalRadius_pos hA hb
  have hrr := (thermalRadius_le_working hA hβ).trans workingRadius_le
  have hn := collarExterior_norm_le n s b hr.le hc
  apply abs_set_mixed_difference_le_sum _ _ H P Q hHP hHQ hPQ
  intro K j hj k hk hjK hkK
  have hne : j≠k := by intro he;subst k;exact Finset.disjoint_left.mp hPQ hj hk
  unfold collarSubsetLogPartition
  rw [frozenLogPartition_mask_difference n β (thermalRadius A β) s K _ j k hjK hkK hne]
  let c := pin (insert k (insert j K)) (collarExterior n s b) (0 : LogField n)
  have hcn (l : CoTreeLink n) : ‖c l‖≤thermalRadius A β := by
    by_cases hl : l∈insert k (insert j K)
    · simpa only [c,pin,ite_eq_left hl] using hn l
    · simp only [c,pin,ite_eq_right hl,Pi.zero_apply,norm_zero];exact hr.le
  have h := abs_frozenBoundaryDifference_le n hbc hr hrr s c hcn j k
    (Finset.mem_compl.mp (hP hj)) (Finset.mem_compl.mp (hQ hk))
  apply h.trans
  have hm := mul_le_mul_of_nonneg_left (thermal_norm_product_le hA.le hb (hcn j) (hcn k))
    (boundaryPairCoefficient_pos j k).le
  unfold boundaryPairCoefficient at hm ⊢
  convert hm using 1 <;> ring

/-- Deleting a remote boundary patch changes the retained one-link response
by an exponentially small amount, uniformly in every intermediate good mask. -/
theorem thermal_collarSubset_remote_le (n : ℕ) {A β R : ℝ} (hA : 0<A)
    (hβ : thermalCouplingThreshold A≤β) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hc : ∀l∈interactionCollar n s,‖b l‖≤thermalRadius A β)
    (H Q : Finset (CoTreeLink n)) (j : CoTreeLink n) (hHQ : Disjoint H Q)
    (hjH : j∉H) (hjQ : j∉Q) (hj : j∉s) (hQ : Q⊆sᶜ)
    (hfar : ∀k∈Q,R≤dist j.val.val k.val.val) :
    |collarSubsetLogPartition n β (thermalRadius A β) s b (insert j (H∪Q))-
      collarSubsetLogPartition n β (thermalRadius A β) s b (insert j H)-
      collarSubsetLogPartition n β (thermalRadius A β) s b (H∪Q)+
      collarSubsetLogPartition n β (thermalRadius A β) s b H|≤A*Spatial.boundaryPatchDecay R := by
  have h := thermal_collarSubset_mixed_le n hA hβ s b hc H {j} Q
    (by simpa only [Finset.disjoint_singleton_right] using hjH) hHQ
    (by simpa only [Finset.disjoint_singleton_left] using hjQ)
    (by simpa only [Finset.singleton_subset_iff,Finset.mem_compl] using hj) hQ
  simp only [Finset.union_singleton,Finset.insert_union,Finset.sum_singleton] at h
  apply h.trans
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Spatial.sum_boundary_coefficient_le n j Q R hfar) hA.le
/-- The relative generated free energy keeps the exterior-only Hamiltonian
subtraction. Distant large coordinates disappear by proved locality. -/
theorem frozenRelativeLogPartition_eq_collarSubset (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hb : ∀l∉s,‖b l‖<Real.pi) :
    frozenRelativeLogPartition n β r s b=collarSubsetLogPartition n β r s b Finset.univ-
      hamiltonian n β 1 (freezeCoordinates s (collarExterior n s b) 0) := by
  rw [frozenRelativeLogPartition_eq_collar n β s b hr hrπ hb,
    frozenRelativeLogPartition_eq_sub n β hr hrπ.le s (collarExterior n s b)]
  · have hp : WilsonPinnedIntegral.pin Finset.univ (collarExterior n s b) (0 : LogField n)=collarExterior n s b := by
      funext l
      simp only [WilsonPinnedIntegral.pin,Finset.mem_univ,ite_true]
    simp only [collarSubsetLogPartition,hp]
  · intro l hl
    unfold collarExterior
    split_ifs
    · exact hb l hl
    · simpa only [norm_zero] using Real.pi_pos

/-- An anchored generated interaction with its complete boundary mask. -/
def collarSubsetAnchor (n : ℕ) (β r : ℝ) (s : Finset (CoTreeLink n))
    (b : LogField n) (T : Finset (CoTreeLink n)) (j : CoTreeLink n) : ℝ :=
  collarSubsetLogPartition n β r s b (insert j T)-collarSubsetLogPartition n β r s b T

/-- A supported approximation to the exact anchored interaction. The error
is a deterministic supremum bound over every admissible thermal collar. -/
theorem thermal_collarAnchor_localization_le (n : ℕ) {A β R : ℝ} (hA : 0<A)
    (hβ : thermalCouplingThreshold A≤β) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hc : ∀l∈interactionCollar n s,‖b l‖≤thermalRadius A β)
    (T : Finset (CoTreeLink n)) (j : CoTreeLink n) (hjT : j∉T) (hj : j∉s)
    (hT : T⊆sᶜ) :
    |collarSubsetAnchor n β (thermalRadius A β) s b T j-
      collarSubsetAnchor n β (thermalRadius A β) s b (T∩coTreeBall R j) j|≤
        A*Spatial.boundaryPatchDecay R := by
  let H := T∩coTreeBall R j
  let Q := T\coTreeBall R j
  have he : H∪Q=T := by
    ext k
    simp only [H,Q,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have hHQ : Disjoint H Q := Finset.disjoint_left.mpr (fun k hk hk' =>
    (Finset.mem_sdiff.mp hk').2 (Finset.mem_inter.mp hk).2)
  have hjH : j∉H := fun h => hjT (Finset.mem_inter.mp h).1
  have hjQ : j∉Q := fun h => hjT (Finset.mem_sdiff.mp h).1
  have hQ : Q⊆sᶜ := fun k hk => hT (Finset.mem_sdiff.mp hk).1
  have hfar : ∀k∈Q,R≤dist j.val.val k.val.val := by
    intro k hk
    have hn := (Finset.mem_sdiff.mp hk).2
    have hn' : ¬dist j.val.val k.val.val≤R := by
      intro hd
      apply hn
      simpa only [coTreeBall,Finset.mem_filter,Finset.mem_univ,true_and,dist_comm] using hd
    exact (lt_of_not_ge hn').le
  have h := thermal_collarSubset_remote_le n hA hβ s b hc H Q j hHQ hjH hjQ hj hQ hfar
  rw [he] at h
  unfold collarSubsetAnchor
  dsimp only [H] at h
  convert h using 1
  congr 1
  ring


def thermalBoundaryDistance (A : ℝ) : ℝ :=
  Real.log (A*(512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2))))/Spatial.covarianceRate
lemma thermal_pair_coefficient_le_one {n : ℕ} {A : ℝ} (hA : 0<A) (j k : CoTreeLink n)
    (hfar : thermalBoundaryDistance A≤dist j.val.val k.val.val) :
    A*boundaryPairCoefficient j k≤1 := by
  let C := 512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2))
  have hC : 0<C := by dsimp only [C];positivity
  have he : Real.log (A*C)≤Spatial.covarianceRate*dist j.val.val k.val.val :=
    (div_le_iff₀ Spatial.covarianceRate_pos).mp hfar |>.trans_eq (mul_comm _ _)
  change A*(C*Real.exp (-Spatial.covarianceRate*dist j.val.val k.val.val))≤1
  rw [←mul_assoc]
  calc
    _ ≤(A*C)*Real.exp (-Real.log (A*C)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_pos hA hC).le
      linarith
    _ =1 := by rw [Real.exp_neg,Real.exp_log (mul_pos hA hC),mul_inv_cancel₀ (mul_pos hA hC).ne']

lemma thermal_mayer_coefficient_le {n : ℕ} {A : ℝ} (hA : 0<A) (j k : CoTreeLink n)
    (hfar : thermalBoundaryDistance A≤dist j.val.val k.val.val) :
    Real.exp (A*boundaryPairCoefficient j k)-1≤Real.exp 1*A*boundaryPairCoefficient j k := by
  have hx := (mul_pos hA (boundaryPairCoefficient_pos j k)).le
  have h := abs_exp_sub_one_le_abs_mul_exp_abs (A*boundaryPairCoefficient j k)
  rw [abs_of_nonneg hx,abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hx))] at h
  apply h.trans
  have he := Real.exp_le_exp.mpr (thermal_pair_coefficient_le_one hA j k hfar)
  exact (mul_le_mul_of_nonneg_left he hx).trans_eq (by ring)

/-- The far interaction norm is uniformly small at a fixed geometric cutoff.
The coefficient bounds every admissible thermal-collar history pointwise. -/
theorem thermal_mayer_tail_row (n : ℕ) {A R : ℝ} (hA : 0<A)
    (hR : thermalBoundaryDistance A≤R) (j : CoTreeLink n) :
    (∑k∈Finset.univ.filter (fun k : CoTreeLink n => R≤dist j.val.val k.val.val),
      Real.exp (Spatial.spatialRate*dist j.val.val k.val.val)*
        (Real.exp (A*boundaryPairCoefficient j k)-1))≤
      (Real.exp 1*A*(512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2))))*
        exponentialVolumeBound 4 (Spatial.covarianceRate/4)*Real.exp (-(Spatial.covarianceRate/4)*R) := by
  let C := Real.exp 1*A*(512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2)))
  have hC : 0<C := by dsimp only [C];positivity
  have ha : 0<Spatial.covarianceRate/4 := div_pos Spatial.covarianceRate_pos (by norm_num)
  let K := C*Real.exp (-(Spatial.covarianceRate/4)*R)
  have hK : 0≤K := mul_nonneg hC.le (Real.exp_nonneg _)
  have hb (k : CoTreeLink n) (hk : R≤dist j.val.val k.val.val) :
      Real.exp (Spatial.spatialRate*dist j.val.val k.val.val)*(Real.exp (A*boundaryPairCoefficient j k)-1)≤
        K*Real.exp (-(Spatial.covarianceRate/4)*dist j.val.val k.val.val) := by
    apply (mul_le_mul_of_nonneg_left (thermal_mayer_coefficient_le hA j k (hR.trans hk))
      (Real.exp_nonneg _)).trans
    change Real.exp (Spatial.spatialRate*dist j.val.val k.val.val)*
      (Real.exp 1*A*((512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2)))*
        Real.exp (-Spatial.covarianceRate*dist j.val.val k.val.val)))≤_
    have he : Real.exp ((Spatial.spatialRate-Spatial.covarianceRate)*dist j.val.val k.val.val)≤
        Real.exp (-(Spatial.covarianceRate/4)*R)*Real.exp (-(Spatial.covarianceRate/4)*dist j.val.val k.val.val) := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hk ha.le
      unfold Spatial.spatialRate
      linarith
    calc
      _ = C*Real.exp ((Spatial.spatialRate-Spatial.covarianceRate)*dist j.val.val k.val.val) := by
        dsimp only [C]
        rw [sub_mul,sub_eq_add_neg,Real.exp_add]
        simp only [neg_mul]
        ring
      _ ≤ C*(Real.exp (-(Spatial.covarianceRate/4)*R)*
          Real.exp (-(Spatial.covarianceRate/4)*dist j.val.val k.val.val)) :=
        mul_le_mul_of_nonneg_left he hC.le
      _ = _ := by dsimp only [K];ring


  apply (Finset.sum_le_sum (fun k hk => hb k (Finset.mem_filter.mp hk).2)).trans
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun k _ _ => mul_nonneg hK (Real.exp_nonneg _))).trans
  rw [←Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (sum_exp_coTree_dist_le n ha j) hK).trans_eq
  dsimp only [K,C]
  ring

section ThermalParameters
set_option maxRecDepth 4096
set_option exponentiation.threshold 4000

lemma covarianceRate_dyadic_lower : 1/(2:ℝ)^81≤Spatial.covarianceRate := by
  norm_num [Spatial.covarianceRate,Spatial.heatBathRate,tensorizationConstant,twoBlockConstant]
lemma covarianceRate_le_one : Spatial.covarianceRate≤1 := by
  norm_num [Spatial.covarianceRate,Spatial.heatBathRate,tensorizationConstant,twoBlockConstant]
lemma heatBathRate_half_le_one : Spatial.heatBathRate/2≤1 := by
  norm_num [Spatial.heatBathRate,tensorizationConstant,twoBlockConstant]
lemma boundary_response_dyadic_bound :
    512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2))≤(2:ℝ)^12 := by
  have h := (Real.exp_le_exp.mpr covarianceRate_le_one).trans Real.exp_one_lt_three.le
  have h' := (Real.exp_le_exp.mpr heatBathRate_half_le_one).trans Real.exp_one_lt_three.le
  norm_num
  linarith

lemma spatial_volume_dyadic_bound : exponentialVolumeBound 4 (Spatial.covarianceRate/4)≤(2:ℝ)^350 := by
  let x := Spatial.covarianceRate/4/4
  have hx : 0<x := div_pos (div_pos Spatial.covarianceRate_pos (by norm_num)) (by norm_num)
  have hx1 : x≤1 := by dsimp only [x];linarith [covarianceRate_le_one]
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_nonneg (-x))
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at he
  have he1 : Real.exp (-x)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hhalf : x/2≤1-Real.exp (-x) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr he1)]
  have hy : 0≤1-Real.exp (-x) := (half_pos hx).le.trans hhalf
  have hlow : 1/(2:ℝ)^86≤x/2 := by dsimp only [x];linarith [covarianceRate_dyadic_lower]
  have hinv := inv_anti₀ (show (0:ℝ)<1/(2:ℝ)^86 by positivity) (hlow.trans hhalf)
  have hb : 2*(1-Real.exp (-x))⁻¹≤(2:ℝ)^87 := by
    have := mul_le_mul_of_nonneg_left hinv (show (0:ℝ)≤2 by norm_num)
    norm_num at this ⊢
    exact this
  have hp := pow_le_pow_left₀ (by positivity : 0≤2*(1-Real.exp (-x))⁻¹) hb 4
  have hm := mul_le_mul_of_nonneg_left hp (show (0:ℝ)≤4 by norm_num)
  change 4*(2*(1-Real.exp (-x))⁻¹)^4≤(2:ℝ)^350
  exact hm.trans (by norm_num)

/-- Fixed geometric scale and fixed squared thermal amplitude. The large
values are chosen to leave explicit room for both entropy and response. -/
def thermalProtectionScale : ℝ := (2:ℝ)^128
def thermalReconstructionAmplitude : ℝ := (2:ℝ)^1100
def thermalProtectionCount : ℕ := 2^544

lemma thermalProtectionScale_pos : 0<thermalProtectionScale := by unfold thermalProtectionScale;positivity
lemma thermalReconstructionAmplitude_pos : 0<thermalReconstructionAmplitude := by unfold thermalReconstructionAmplitude;positivity

/-- The protective witness count is polynomial in radius, uniformly on all
four-dimensional tori; this also bounds incidence by symmetry. -/
theorem card_thermalProtectionBall_le {n : ℕ} (l : Link 4 n) :
    (linkBall (2*thermalProtectionScale+4) l).card≤thermalProtectionCount := by
  have h := card_linkBall_polynomial_le (by decide : 0<4)
    (r := 2*thermalProtectionScale+4) (by have := thermalProtectionScale_pos;positivity) l
  norm_num only [Nat.cast_ofNat] at h
  have he := Real.exp_one_lt_three.le
  have hm := mul_le_mul_of_nonneg_right he (show (0:ℝ)≤4*(4*4*(2*thermalProtectionScale+4+1))^4 by positivity)
  have hh : ((linkBall (2*thermalProtectionScale+4) l).card:ℝ)≤3*4*(4*4*(2*thermalProtectionScale+4+1))^4 := by
    exact h.trans (by nlinarith only [hm])
  have hfinal : ((linkBall (2*thermalProtectionScale+4) l).card:ℝ)≤(thermalProtectionCount:ℝ) := by
    apply hh.trans
    norm_num [thermalProtectionScale,thermalProtectionCount]
  exact_mod_cast hfinal

lemma sourceBudget_dyadic_bound : 256*Real.log 2097152≤(2:ℝ)^13 := by
  have h : Real.log (2:ℝ)≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have he : Real.log 2097152=21*Real.log (2:ℝ) := by
    rw [show (2097152:ℝ)=2^21 by norm_num,Real.log_pow]
    norm_num
  rw [he]
  norm_num
  linarith

lemma thermal_bad_cost_lower :
    (2:ℝ)^1068≤jointLogSourceScale*thermalReconstructionAmplitude-256*Real.log 2097152 := by
  have h := sourceBudget_dyadic_bound
  norm_num [jointLogSourceScale,jointSourceScale,thermalSourceScale,thermalReconstructionAmplitude] at *
  linarith

lemma exp_large_dyadic_lower (p q : ℕ) :
    ((2:ℝ)^p)^q≤Real.exp ((q:ℝ)*(2:ℝ)^p) := by
  have h : (2:ℝ)^p≤Real.exp ((2:ℝ)^p) := by linarith [Real.add_one_le_exp ((2:ℝ)^p)]
  have hp := pow_le_pow_left₀ (by positivity) h q
  simpa only [Real.exp_nat_mul] using hp

-- Keep comparisons of the dyadic bound from evaluating a product of 1100 factors.
attribute [local irreducible] thermalReconstructionAmplitude

/-- A fixed cutoff makes the deterministic good-boundary row budget small. -/
theorem thermal_good_row_budget_le :
    (Real.exp 1*thermalReconstructionAmplitude*
      (512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2))))*
      exponentialVolumeBound 4 (Spatial.covarianceRate/4)*
      Real.exp (-(Spatial.covarianceRate/4)*thermalProtectionScale)≤1/16 := by
  have hA := thermalReconstructionAmplitude_pos
  have hc := boundary_response_dyadic_bound
  have hv := spatial_volume_dyadic_bound
  have he := Real.exp_one_lt_three.le
  have hκ := covarianceRate_dyadic_lower
  have harg : (2:ℝ)^45≤(Spatial.covarianceRate/4)*thermalProtectionScale := by
    unfold thermalProtectionScale
    nlinarith
  have hexp : (2:ℝ)^2496≤Real.exp ((Spatial.covarianceRate/4)*thermalProtectionScale) := by
    have h : (2:ℝ)^2496≤Real.exp ((2:ℝ)^45) := by
      convert exp_large_dyadic_lower 39 64 using 1 <;> norm_num [←pow_mul]
    exact h.trans (Real.exp_le_exp.mpr harg)
  have hdec : (Real.exp ((Spatial.covarianceRate/4)*thermalProtectionScale))⁻¹ ≤
      ((2:ℝ)^2496)⁻¹ := by
    with_reducible_and_instances exact inv_anti₀ (pow_pos (show (0:ℝ)<2 by norm_num) 2496) hexp
  have hD : Real.exp (-(Spatial.covarianceRate/4)*thermalProtectionScale)≤1/(2:ℝ)^2496 := by
    simpa only [neg_mul,Real.exp_neg,one_div] using hdec
  have hb : (Real.exp 1*thermalReconstructionAmplitude*
      (512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2))))*
      exponentialVolumeBound 4 (Spatial.covarianceRate/4)≤(2:ℝ)^1464 := by
    have hm := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right he hA.le) hc
      (by positivity) (by positivity)) hv (by unfold exponentialVolumeBound;positivity) (by positivity)
    apply hm.trans
    norm_num [thermalReconstructionAmplitude]
  have hm := mul_le_mul hb hD (Real.exp_nonneg _) (by positivity)
  apply hm.trans
  norm_num

/-- The chosen separation is beyond the linear Mayer regime. -/
theorem thermal_good_distance_le :
    Real.log (thermalReconstructionAmplitude*
      (512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2))))/
      Spatial.covarianceRate≤thermalProtectionScale := by
  have hA := thermalReconstructionAmplitude_pos
  have hc := boundary_response_dyadic_bound
  have hC : 0<512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2)) := by positivity
  have hlog : Real.log (thermalReconstructionAmplitude*
      (512*(Real.exp Spatial.covarianceRate+Real.exp (Spatial.heatBathRate/2))))≤1112 := by
    have hm := mul_le_mul_of_nonneg_left hc hA.le
    have hl := Real.log_le_log (mul_pos hA hC) hm
    apply hl.trans
    unfold thermalReconstructionAmplitude
    rw [←pow_add,Real.log_pow]
    have h : Real.log (2:ℝ)≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num
    linarith
  apply (div_le_iff₀ Spatial.covarianceRate_pos).mpr
  have hκ := mul_le_mul_of_nonneg_left covarianceRate_dyadic_lower thermalProtectionScale_pos.le
  unfold thermalProtectionScale at hκ
  norm_num at hκ
  unfold thermalProtectionScale
  linarith

/-- Overlapping large-radius witnesses and square-root marking fit into a
single explicit budget. This is an unconditional counting estimate. -/
theorem thermal_bad_entropy_budget_le :
    ((thermalProtectionCount:ℝ)+1)^2*
      Real.sqrt ((thermalProtectionCount:ℝ)*
        Real.exp (-(jointLogSourceScale*thermalReconstructionAmplitude-256*Real.log 2097152)/
          (thermalProtectionCount:ℝ)))≤1/16 := by
  let D : ℝ := thermalProtectionCount
  let c := jointLogSourceScale*thermalReconstructionAmplitude-256*Real.log 2097152
  have hD : 0<D := by dsimp only [D,thermalProtectionCount];positivity
  have hD1 : 1≤D := by norm_num [D,thermalProtectionCount]
  have hc : (2:ℝ)^1068≤c := thermal_bad_cost_lower
  have harg : (2:ℝ)^523≤c/D/2 := by
    dsimp only [D,thermalProtectionCount]
    norm_num at hc ⊢
    linarith
  have hexp : (2:ℝ)^2084≤Real.exp (c/D/2) := by
    have h : (2:ℝ)^2084≤Real.exp ((2:ℝ)^523) := by
      convert exp_large_dyadic_lower 521 4 using 1 <;> norm_num [←pow_mul]
    exact h.trans (Real.exp_le_exp.mpr harg)
  have hdec : (Real.exp (c/D/2))⁻¹ ≤ ((2:ℝ)^2084)⁻¹ := by
    with_reducible_and_instances exact inv_anti₀ (pow_pos (show (0:ℝ)<2 by norm_num) 2084) hexp
  have he : Real.exp (-c/D/2)≤1/(2:ℝ)^2084 := by
    simpa only [neg_div,Real.exp_neg,one_div] using hdec
  have hs : Real.sqrt D≤D := by
    have := Real.sq_sqrt hD.le
    nlinarith [Real.sqrt_nonneg D]
  change (D+1)^2*Real.sqrt (D*Real.exp (-c/D))≤1/16
  rw [Real.sqrt_mul hD.le,←Real.exp_half]
  have hm := mul_le_mul hs he (Real.exp_nonneg _) hD.le
  apply (mul_le_mul_of_nonneg_left hm (sq_nonneg (D+1))).trans
  norm_num [D,thermalProtectionCount]


end ThermalParameters

attribute [local irreducible] thermalReconstructionAmplitude


section ThermalSupportedExpansion
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option exponentiation.threshold 4000
open StrongCouplingCrossing WilsonDyadicGeometry WilsonPatchGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonSmallField
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.ConditionalMoments Mettapedia.ProbabilityTheory.FiniteWitnesses
open Mettapedia.Combinatorics.PolymerGas

/-- Simultaneous thermal boundary budget, with no incidence hypothesis. -/
def thermalBoundaryFamilyBudget {I : Type*} [Fintype I] {n : ℕ}
    (A : ℝ) (j k : I → CoTreeLink n) : ℝ :=
  ∏i : I,(Real.exp (A*boundaryPairCoefficient (j i) (k i))-1)
lemma thermalBoundaryFamilyBudget_nonneg {I : Type*} [Fintype I] {n : ℕ}
    {A : ℝ} (hA : 0≤A) (j k : I → CoTreeLink n) :
    0≤thermalBoundaryFamilyBudget A j k := by
  apply Finset.prod_nonneg
  intro i hi
  exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hA (boundaryPairCoefficient_pos _ _).le))

/-- The exact random good-region selection satisfies a deterministic family
bound at the auxiliary cutoff, before taking any expectation. -/
theorem original_thermal_boundaryMayerEnvelope_le {I : Type*} [Fintype I] (n : ℕ)
    {A β : ℝ} (hA : 0<A) (hβ : thermalCouplingThreshold A≤β)
    (s : Finset (CoTreeLink n) → I → Finset (CoTreeLink n))
    (hs : ∀B i,s B i⊆patternGoodRegion n B) (j k : I → CoTreeLink n) (v : Field n) :
    boundaryMayerEnvelope n β (thermalRadius A β) (s (groupBad n (thermalRadius A β) v)) j k v≤
      thermalBoundaryFamilyBudget A j k := by
  have hb := couplingThreshold_pos.trans_le ((le_max_left _ _).trans hβ)
  have hr := thermalRadius_pos hA hb
  have hrπ : thermalRadius A β≤Real.pi :=
    ((thermalRadius_le_working hA hβ).trans workingRadius_le).trans
      (fluctuationRadius_le_one.trans (by linarith [Real.two_le_pi]))
  have hv : v∈patternSet n (thermalRadius A β) (groupBad n (thermalRadius A β) v) := by
    rw [patternSet_eq_groupBad]
    rfl
  unfold boundaryMayerEnvelope thermalBoundaryFamilyBudget
  apply Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr (Real.one_le_exp (abs_nonneg _)))
  intro i hi
  apply sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1
  exact abs_thermal_boundaryDifference_le n hA hβ _ _
    (fun l hl => (patternSet_collar_log_lt n hrπ _ _ (hs _ i) hv l hl).le) _ _

lemma integrable_original_thermal_boundaryMayerEnvelope {I : Type*} [Fintype I] (n : ℕ)
    {A β : ℝ} (hA : 0<A) (hβ : thermalCouplingThreshold A≤β)
    (s : Finset (CoTreeLink n) → I → Finset (CoTreeLink n))
    (hs : ∀B i,s B i⊆patternGoodRegion n B) (j k : I → CoTreeLink n) :
    Integrable (fun v : Field n => boundaryMayerEnvelope n β (thermalRadius A β)
      (s (groupBad n (thermalRadius A β) v)) j k v) (reducedLaw n β 1) := by
  have hrπ : thermalRadius A β≤Real.pi :=
    ((thermalRadius_le_working hA hβ).trans workingRadius_le).trans
      (fluctuationRadius_le_one.trans (by linarith [Real.two_le_pi]))
  have hm := measurable_finite_fiber_select (groupBad n (thermalRadius A β))
    (measurableSet_groupBad_event n hrπ)
    (fun B => boundaryMayerEnvelope n β (thermalRadius A β) (s B) j k)
    (fun B => measurable_boundaryMayerEnvelope n β (thermalRadius A β) (s B) j k)
  apply (integrable_const (thermalBoundaryFamilyBudget A j k)).mono' hm.aestronglyMeasurable
  filter_upwards [] with v
  rw [Real.norm_eq_abs,abs_of_nonneg (boundaryMayerEnvelope_nonneg n β _ _ j k v)]
  exact original_thermal_boundaryMayerEnvelope_le n hA hβ s hs j k v

/-- A whole boundary family and any bad event are paid under one original-law
expectation. No conditional tail or independence is used. -/
theorem original_thermal_boundaryMayerEnvelope_event_le {I : Type*} [Fintype I] (n : ℕ)
    {A β : ℝ} (hA : 0<A) (hβ : thermalCouplingThreshold A≤β)
    (s : Finset (CoTreeLink n) → I → Finset (CoTreeLink n))
    (hs : ∀B i,s B i⊆patternGoodRegion n B) (j k : I → CoTreeLink n) (E : Set (Field n)) :
    (∫v in E,boundaryMayerEnvelope n β (thermalRadius A β)
      (s (groupBad n (thermalRadius A β) v)) j k v ∂reducedLaw n β 1)≤
      thermalBoundaryFamilyBudget A j k*(reducedLaw n β 1).real E := by
  have hi := integrable_original_thermal_boundaryMayerEnvelope n hA hβ s hs j k
  calc
    _ ≤ ∫_v in E,thermalBoundaryFamilyBudget A j k ∂reducedLaw n β 1 :=
      integral_mono_ae (μ := (reducedLaw n β 1).restrict E) hi.integrableOn
        (integrable_const (thermalBoundaryFamilyBudget A j k))
        (ae_of_all _ (fun v => original_thermal_boundaryMayerEnvelope_le n hA hβ s hs j k v))
    _ = _ := by rw [setIntegral_const,smul_eq_mul];ring

/-- Enlarging the actual independent-coordinate bad mask. -/
def coTreeEnlargement {n : ℕ} (R : ℝ) (B : Finset (CoTreeLink n)) : Finset (CoTreeLink n) :=
  B.biUnion (coTreeBall R)
lemma mem_coTreeEnlargement {n : ℕ} (R : ℝ) (B : Finset (CoTreeLink n)) (j : CoTreeLink n) :
    j∈coTreeEnlargement R B ↔ ∃k∈coTreeBall R j,k∈B := by
  simp only [coTreeEnlargement,Finset.mem_biUnion,coTreeBall,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨k,hk,h⟩
    exact ⟨k,by simpa only [dist_comm] using h,hk⟩
  · rintro ⟨k,hk,h⟩
    exact ⟨k,h,by simpa only [dist_comm] using hk⟩

lemma card_coTreeBall_thermal_bound {n : ℕ} (j : CoTreeLink n) :
    (coTreeBall (2*thermalProtectionScale+4) j).card≤thermalProtectionCount := by
  let e : CoTreeLink n ↪ Link 4 (doubleIndex n) :=
    ⟨fun k => k.val.val,fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  have hs : (coTreeBall (2*thermalProtectionScale+4) j).map e⊆
      linkBall (2*thermalProtectionScale+4) j.val.val := by
    intro k hk
    obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hk
    exact mem_linkBall.mpr (Finset.mem_filter.mp hl).2
  simpa only [Finset.card_map] using (Finset.card_le_card hs).trans (card_thermalProtectionBall_le j.val.val)
lemma coTreeBall_thermal_incidence {n : ℕ} (k : CoTreeLink n) :
    Fintype.card {j : CoTreeLink n // k∈coTreeBall (2*thermalProtectionScale+4) j}≤thermalProtectionCount := by
  simpa only [Fintype.card_subtype,coTreeBall,Finset.mem_filter,Finset.mem_univ,true_and,dist_comm]
    using card_coTreeBall_thermal_bound k

def thermalLargeRegionActivity : ℝ :=
  (thermalProtectionCount:ℝ)*Real.exp (-(jointLogSourceScale*thermalReconstructionAmplitude-256*Real.log 2097152)/
    (thermalProtectionCount:ℝ))
lemma thermalLargeRegionActivity_pos : 0<thermalLargeRegionActivity := by
  unfold thermalLargeRegionActivity thermalProtectionCount
  positivity

/-- Any uniformly finite enlargement inherits the original coordinate tail. -/
theorem reduced_enlargedBad_tail_le (n : ℕ) {β r R : ℝ} (hβ : 0<β) (hr : 0<r)
    (hc : 0≤coordinateBadSourceCost β r) {D : ℕ} (hD : 0<D)
    (hcard : ∀j : CoTreeLink n,(coTreeBall R j).card≤D) (S : Finset (CoTreeLink n)) :
    (reducedLaw n β 1).real {v | S⊆coTreeEnlargement R (groupBad n r v)}≤
      ((D:ℝ)*Real.exp (-coordinateBadSourceCost β r/D))^S.card := by
  have h := measure_all_exists_le (reducedLaw n β 1) (coTreeBall R)
    (fun k : CoTreeLink n => {v : Field n | k∈groupBad n r v}) hcard (fun k => by simpa only [Fintype.card_subtype,coTreeBall,Finset.mem_filter,Finset.mem_univ,true_and,dist_comm] using hcard k) hD hc
    (fun T => by simpa only [Set.mem_ofPred_eq,Finset.subset_iff] using reduced_groupBad_tail_le n hβ hr T) S
  simpa only [Finset.subset_iff,mem_coTreeEnlargement,Set.mem_ofPred_eq] using h

/-- A large protective collar has an explicit volume-uniform tail under the
original law, despite the overlapping coordinate witnesses. -/
theorem reduced_thermal_largeCollar_tail (n : ℕ) {β : ℝ} (hβ : 0<β)
    (S : Finset (CoTreeLink n)) :
    (reducedLaw n β 1).real {v | S⊆coTreeEnlargement (2*thermalProtectionScale+4)
      (groupBad n (thermalRadius thermalReconstructionAmplitude β) v)}≤thermalLargeRegionActivity^S.card := by
  have hc : 0≤coordinateBadSourceCost β (thermalRadius thermalReconstructionAmplitude β) := by
    rw [coordinateBadSourceCost_thermal thermalReconstructionAmplitude_pos.le hβ]
    exact (by positivity : (0:ℝ)≤2^1068).trans thermal_bad_cost_lower
  have hD : 0<thermalProtectionCount := by unfold thermalProtectionCount;positivity
  have h := reduced_enlargedBad_tail_le n hβ (thermalRadius_pos thermalReconstructionAmplitude_pos hβ)
    hc hD card_coTreeBall_thermal_bound S
  simpa only [coordinateBadSourceCost_thermal thermalReconstructionAmplitude_pos.le hβ,
    thermalLargeRegionActivity] using h

/-- Adjacency at the chosen fixed protection scale. -/
def coTreeThermalGraph (n : ℕ) : SimpleGraph (CoTreeLink n) where
  Adj j k := j≠k ∧ dist j.val.val k.val.val≤2*thermalProtectionScale+4
  symm := ⟨by intro j k h;exact ⟨h.1.symm,by simpa only [dist_comm] using h.2⟩⟩
  loopless := ⟨by intro j h;exact h.1 rfl⟩
lemma coTreeThermalGraph_degree (n : ℕ) (j : CoTreeLink n) :
    (coTreeThermalGraph n).degree j≤thermalProtectionCount := by
  apply (Finset.card_le_card (s := (coTreeThermalGraph n).neighborFinset j)
    (t := coTreeBall (2*thermalProtectionScale+4) j) ?_).trans (card_coTreeBall_thermal_bound j)
  intro k hk
  have h := ((coTreeThermalGraph n).mem_neighborFinset j k).mp hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2⟩

lemma sqrt_pow_nonneg (x : ℝ) (hx : 0≤x) (m : ℕ) : Real.sqrt (x^m)=(Real.sqrt x)^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,Real.sqrt_mul (pow_nonneg hx m),ih,pow_succ]

/-- Even after square-root marking, large protective collars beat the
connected-set entropy at a scale fixed before volume and coupling. -/
theorem reduced_thermal_largeCollar_connected_layer (n : ℕ) {β : ℝ} (hβ : 0<β)
    (root : CoTreeLink n) (m : ℕ) :
    (∑S∈rootedConnectedSets (coTreeThermalGraph n) root m,
      Real.sqrt ((reducedLaw n β 1).real {v | S⊆coTreeEnlargement (2*thermalProtectionScale+4)
        (groupBad n (thermalRadius thermalReconstructionAmplitude β) v)}))≤(1/16:ℝ)^m := by
  have h := sum_rootedConnectedSets_le (coTreeThermalGraph n) (coTreeThermalGraph_degree n) root m
    (fun S => Real.sqrt ((reducedLaw n β 1).real {v | S⊆coTreeEnlargement (2*thermalProtectionScale+4)
      (groupBad n (thermalRadius thermalReconstructionAmplitude β) v)})) (K := 1) (by norm_num)
    (Real.sqrt_nonneg thermalLargeRegionActivity)
    (fun S => by simpa only [one_mul,sqrt_pow_nonneg _ thermalLargeRegionActivity_pos.le] using
      Real.sqrt_le_sqrt (reduced_thermal_largeCollar_tail n hβ S))
  simp only [one_mul] at h
  apply h.trans
  exact pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) thermal_bad_entropy_budget_le m

open StrongCouplingCrossing WilsonDyadicGeometry WilsonPatchGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonSmallField
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral Mettapedia.ProbabilityTheory.FiniteWitnesses

lemma collarSubsetAnchor_local (n : ℕ) (β r : ℝ) (s T : Finset (CoTreeLink n))
    (j : CoTreeLink n) (b b' : LogField n)
    (he : ∀l∈(insert j T)∩interactionCollar n s,b l=b' l) :
    collarSubsetAnchor n β r s b T j=collarSubsetAnchor n β r s b' T j := by
  unfold collarSubsetAnchor
  rw [collarSubsetLogPartition_local n β r s (insert j T) b b' he,
    collarSubsetLogPartition_local n β r s T b b' (fun l hl => he l
      (Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hl).1,(Finset.mem_inter.mp hl).2⟩))]

/-- Exact localization shell, with the entire coordinate mask retained. -/
def collarAnchorShell (n : ℕ) (β r : ℝ) (s : Finset (CoTreeLink n)) (b : LogField n)
    (T : Finset (CoTreeLink n)) (j : CoTreeLink n) (R : ℝ) (m : ℕ) : ℝ :=
  collarSubsetAnchor n β r s b (T∩coTreeBall (R+((m+1:ℕ):ℝ)) j) j-
    collarSubsetAnchor n β r s b (T∩coTreeBall (R+(m:ℝ)) j) j

/-- The shell depends only on the larger ball intersected with the actual
interaction collar; the anchor and all intermediate coordinates are included. -/
theorem collarAnchorShell_local (n : ℕ) (β r : ℝ) (s T : Finset (CoTreeLink n))
    (j : CoTreeLink n) {R : ℝ} (hR : 0≤R) (m : ℕ) (b b' : LogField n)
    (he : ∀l∈(coTreeBall (R+((m+1:ℕ):ℝ)) j)∩interactionCollar n s,b l=b' l) :
    collarAnchorShell n β r s b T j R m=collarAnchorShell n β r s b' T j R m := by
  have hmono : coTreeBall (R+(m:ℝ)) j⊆coTreeBall (R+((m+1:ℕ):ℝ)) j := by
    intro l hl
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have h := (Finset.mem_filter.mp hl).2
    norm_num only [Nat.cast_add,Nat.cast_one]
    linarith
  have hj : j∈coTreeBall (R+((m+1:ℕ):ℝ)) j := by
    simp only [coTreeBall,Finset.mem_filter,Finset.mem_univ,true_and,dist_self]
    positivity
  have hbig : ∀l∈insert j (T∩coTreeBall (R+((m+1:ℕ):ℝ)) j)∩interactionCollar n s,b l=b' l := by
    intro l hl
    obtain ⟨ht,hc⟩ := Finset.mem_inter.mp hl
    apply he l (Finset.mem_inter.mpr ⟨?_,hc⟩)
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact hj
    · exact (Finset.mem_inter.mp ht).2
  have hsmall : ∀l∈insert j (T∩coTreeBall (R+(m:ℝ)) j)∩interactionCollar n s,b l=b' l := by
    intro l hl
    obtain ⟨ht,hc⟩ := Finset.mem_inter.mp hl
    apply he l (Finset.mem_inter.mpr ⟨?_,hc⟩)
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact hj
    · exact hmono (Finset.mem_inter.mp ht).2
  unfold collarAnchorShell
  rw [collarSubsetAnchor_local n β r s _ j b b' hbig,
    collarSubsetAnchor_local n β r s _ j b b' hsmall]

/-- Telescoping is exact at every finite truncation, with no discarded term. -/
theorem sum_collarAnchorShell (n : ℕ) (β r : ℝ) (s : Finset (CoTreeLink n)) (b : LogField n)
    (T : Finset (CoTreeLink n)) (j : CoTreeLink n) (R : ℝ) (N : ℕ) :
    (∑m∈Finset.range N,collarAnchorShell n β r s b T j R m)=
      collarSubsetAnchor n β r s b (T∩coTreeBall (R+(N:ℝ)) j) j-
        collarSubsetAnchor n β r s b (T∩coTreeBall R j) j := by
  simpa only [collarAnchorShell,Nat.cast_zero,add_zero] using
    Finset.sum_range_sub (fun m : ℕ => collarSubsetAnchor n β r s b (T∩coTreeBall (R+(m:ℝ)) j) j) N

/-- Once the ball covers the finite mask, the generated anchor is exactly the
local term plus its supported shells. -/
theorem collarSubsetAnchor_eq_shell_sum (n : ℕ) (β r : ℝ) (s : Finset (CoTreeLink n))
    (b : LogField n) (T : Finset (CoTreeLink n)) (j : CoTreeLink n) (R : ℝ) (N : ℕ)
    (hcover : ∀k∈T,dist j.val.val k.val.val≤R+(N:ℝ)) :
    collarSubsetAnchor n β r s b T j=
      collarSubsetAnchor n β r s b (T∩coTreeBall R j) j+
        ∑m∈Finset.range N,collarAnchorShell n β r s b T j R m := by
  rw [sum_collarAnchorShell]
  have hT : T∩coTreeBall (R+(N:ℝ)) j=T := Finset.inter_eq_left.mpr
    (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcover k hk⟩)
  rw [hT]
  ring

/-- Uniform supremum decay for the actual supported thermal shells. -/
theorem abs_thermal_collarAnchorShell_le (n : ℕ) {A β : ℝ} (hA : 0<A)
    (hβ : thermalCouplingThreshold A≤β) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hc : ∀l∈interactionCollar n s,‖b l‖≤thermalRadius A β)
    (T : Finset (CoTreeLink n)) (j : CoTreeLink n) (hjT : j∉T) (hj : j∉s)
    (hT : T⊆sᶜ) (R : ℝ) (m : ℕ) :
    |collarAnchorShell n β (thermalRadius A β) s b T j R m|≤
      2*A*Spatial.boundaryPatchDecay (R+(m:ℝ)) := by
  have h1 := thermal_collarAnchor_localization_le n (R := R+(m:ℝ)) hA hβ s b hc T j hjT hj hT
  have h2 := thermal_collarAnchor_localization_le n (R := R+((m+1:ℕ):ℝ)) hA hβ s b hc T j hjT hj hT
  have hg : Spatial.boundaryPatchDecay (R+((m+1:ℕ):ℝ))≤Spatial.boundaryPatchDecay (R+(m:ℝ)) := by
    unfold Spatial.boundaryPatchDecay
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) Spatial.boundaryPartitionRowConstant_pos.le
    have hη := Spatial.spatialRate_pos
    norm_num only [Nat.cast_add,Nat.cast_one]
    nlinarith
  have h3 := h2.trans (mul_le_mul_of_nonneg_left hg hA.le)
  unfold collarAnchorShell
  calc
    _ = |(collarSubsetAnchor n β (thermalRadius A β) s b T j-
          collarSubsetAnchor n β (thermalRadius A β) s b (T∩coTreeBall (R+(m:ℝ)) j) j)-
        (collarSubsetAnchor n β (thermalRadius A β) s b T j-
          collarSubsetAnchor n β (thermalRadius A β) s b (T∩coTreeBall (R+((m+1:ℕ):ℝ)) j) j)| := by congr 1;ring
    _ ≤_ := (abs_sub _ _).trans (by linarith)

/-- Exact coordinate reconstruction of the generated collar normalizer. -/
theorem collarSubsetLogPartition_ordered_sum (n : ℕ) (β r : ℝ) (s : Finset (CoTreeLink n))
    (b : LogField n) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) :
    collarSubsetLogPartition n β r s b Finset.univ-collarSubsetLogPartition n β r s b ∅=
      ∑i : Fin (Fintype.card (CoTreeLink n)),collarSubsetAnchor n β r s b (orderedPrefix e i.val) (e.symm i) := by
  exact (sum_ordered_increments e (collarSubsetLogPartition n β r s b)).symm

end ThermalSupportedExpansion


section ExactLocalReconstruction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open StrongCouplingCrossing WilsonDyadicGeometry WilsonPatchGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonSmallField
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonLocalResponse
open Mettapedia.ProbabilityTheory.LogConcave

/-- The exact independent-coordinate support of a rooted plaquette mark. -/
def coTreePlaquetteSupport {n : ℕ} (p : Plaquette 4 (doubleIndex n)) : Finset (CoTreeLink n) :=
  Finset.univ.filter (fun l => l.val.val∈support p)
lemma reducedPlaquette_local (n : ℕ) (β : ℝ) (p : Plaquette 4 (doubleIndex n)) :
    DependsOn (coTreePlaquetteSupport p) (reducedPlaquette n β p) := by
  intro v w h
  simp only [reducedPlaquette,ContinuousMap.smul_apply,smul_eq_mul,restrictMark,ContinuousMap.coe_mk,
    SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
  apply congrArg (fun a : Fin 4 → SU2 => β*potential (holonomy a))
  funext i
  apply sectionField_congr_at
  intro l hl
  apply h l
  apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rw [hl]
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

lemma log_reducedWeight_eq_sum_marks (n : ℕ) (β : ℝ) (v : Field n) :
    Real.log (reducedWeight n β 1 v)=-(∑p : Plaquette 4 (doubleIndex n),reducedPlaquette n β p v) := by
  rw [reducedWeight_eq_exp_action,Real.log_exp]
  simp only [totalAction,ContinuousMap.sum_apply,reducedPlaquette,ContinuousMap.smul_apply,smul_eq_mul,
    restrictMark,ContinuousMap.coe_mk]
  rw [←Finset.mul_sum]
  ring

/-- Replace bad coordinates by the identity and preserve every good coordinate. -/
def clippedGroupField (n : ℕ) (r : ℝ) (v : Field n) : Field n :=
  fun l => if v l∈chartBall r then v l else 1
lemma clippedGroupField_good (n : ℕ) (r : ℝ) (v : Field n) (l : CoTreeLink n)
    (hl : l∉groupBad n r v) : clippedGroupField n r v l=v l := by
  have hv : v l∈chartBall r := by simpa only [groupBad,Finset.mem_filter,Finset.mem_univ,true_and,not_not] using hl
  simp only [clippedGroupField,hv,↓reduceIte]

lemma bad_plaquette_disjoint_goodRegion (n : ℕ) (B s : Finset (CoTreeLink n))
    (hs : s⊆patternGoodRegion n B) (p : Plaquette 4 (doubleIndex n))
    (hbad : ∃k∈coTreePlaquetteSupport p,k∈B) : Disjoint (coTreePlaquetteSupport p) s := by
  obtain ⟨k,hkp,hkB⟩ := hbad
  apply Finset.disjoint_left.mpr
  intro j hjp hjs
  have hnot : j∉patternGoodRegion n B := by
    rw [←Finset.mem_compl,mem_patternGoodRegion_compl]
    refine ⟨k,?_,hkB⟩
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    exact (dist_coTree_le_of_common_plaquette n p j k (Finset.mem_filter.mp hjp).2
      (Finset.mem_filter.mp hkp).2).trans (by norm_num)
  exact hnot (hs hjs)

/-- All large-field action terms factor out of a protected good-region
integral exactly. The original group fields are unrestricted. -/
theorem log_reducedWeight_clipped_difference (n : ℕ) (β r : ℝ) (v u : Field n)
    (s : Finset (CoTreeLink n)) (hs : s⊆patternGoodRegion n (groupBad n r v)) :
    Real.log (reducedWeight n β 1 (pin sᶜ v u))-
      Real.log (reducedWeight n β 1 (pin sᶜ (clippedGroupField n r v) u))=
      Real.log (reducedWeight n β 1 v)-Real.log (reducedWeight n β 1 (clippedGroupField n r v)) := by
  have h := sum_local_difference_pin s (groupBad n r v) coTreePlaquetteSupport
    (fun p => reducedPlaquette n β p) (reducedPlaquette_local n β)
    (fun p hp => bad_plaquette_disjoint_goodRegion n (groupBad n r v) s hs p hp)
    v (clippedGroupField n r v) u (fun l hl => (clippedGroupField_good n r v l hl).symm)
  simp_rw [log_reducedWeight_eq_sum_marks]
  linarith

theorem reducedWeight_pin_clipped (n : ℕ) (β r : ℝ) (v u : Field n)
    (s : Finset (CoTreeLink n)) (hs : s⊆patternGoodRegion n (groupBad n r v)) :
    reducedWeight n β 1 (pin sᶜ v u)=
      (reducedWeight n β 1 v/reducedWeight n β 1 (clippedGroupField n r v))*
        reducedWeight n β 1 (pin sᶜ (clippedGroupField n r v) u) := by
  have h := congrArg Real.exp (log_reducedWeight_clipped_difference n β r v u s hs)
  simp only [Real.exp_sub,Real.exp_log (reducedWeight_pos n β 1 _)] at h
  exact (div_eq_iff (reducedWeight_pos n β 1 _).ne').mp h

/-- Exact large-field factorization of the actual small-Haar marginal. -/
theorem average_smallHaar_clipped (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (v : Field n) (s : Finset (CoTreeLink n)) (hs : s⊆patternGoodRegion n (groupBad n r v)) :
    let _ := smallHaar_probability hr hrπ
    average (smallHaar r) sᶜ (reducedWeight n β 1) v=
      (reducedWeight n β 1 v/reducedWeight n β 1 (clippedGroupField n r v))*
        average (smallHaar r) sᶜ (reducedWeight n β 1) (clippedGroupField n r v) := by
  have := smallHaar_probability hr hrπ
  simp only [average_apply]
  simp_rw [reducedWeight_pin_clipped n β r v _ s hs]
  exact integral_const_mul _ _

open StrongCouplingCrossing WilsonDyadicGeometry WilsonPatchGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonSmallField
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonLocalResponse
open Mettapedia.ProbabilityTheory.LogConcave

lemma measurable_clippedGroupField (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi) :
    Measurable (clippedGroupField n r) := by
  apply measurable_pi_lambda
  intro l
  exact Measurable.ite ((measurableSet_chartBall hrπ).preimage (measurable_pi_apply l))
    (measurable_pi_apply l) measurable_const

lemma norm_logChart_clippedGroupField_lt (n : ℕ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (v : Field n) (l : CoTreeLink n) : ‖logChart (clippedGroupField n r v l)‖<r := by
  by_cases hl : v l∈chartBall r
  · simpa only [clippedGroupField,hl,↓reduceIte] using norm_logChart_lt_of_mem_chartBall hrπ hl
  · simpa only [clippedGroupField,hl,↓reduceIte,logChart_one,norm_zero] using hr

/-- A pointwise compact logarithmic representative obtained by replacing only
bad coordinates by the identity. The original group field is unrestricted. -/
def compactClippedField (n : ℕ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (v : Field n) : Spatial.CompactField n r := fun l =>
  ⟨logChart (clippedGroupField n r v l),by
    simpa only [Metric.mem_closedBall,dist_zero_right] using (norm_logChart_clippedGroupField_lt n hr hrπ v l).le⟩

lemma measurable_compactClippedField (n : ℕ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi) :
    Measurable (compactClippedField n hr hrπ) := by
  apply measurable_pi_lambda
  intro l
  exact (measurable_logChart.comp ((measurable_pi_apply l).comp (measurable_clippedGroupField n hrπ))).subtype_mk

lemma expField_compactClippedField (n : ℕ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi) (v : Field n) :
    expField n (closedBallPiInclusion r (compactClippedField n hr hrπ v))=clippedGroupField n r v := by
  funext l
  change expChart (logChart (clippedGroupField n r v l))=clippedGroupField n r v l
  by_cases hl : v l∈chartBall r
  · simp only [clippedGroupField,hl,↓reduceIte]
    obtain ⟨a,ha,hea⟩ := hl
    rw [←hea,logChart_expChart (by
      exact (show ‖a‖<r by simpa only [Metric.mem_ball,dist_zero_right] using ha).trans_le hrπ)]
  · simp only [clippedGroupField,hl,↓reduceIte,logChart_one,expChart_zero]

lemma compactClippedField_congr_at (n : ℕ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (v w : Field n) (l : CoTreeLink n) (hl : v l=w l) :
    compactClippedField n hr hrπ v l=compactClippedField n hr hrπ w l := by
  apply Subtype.ext
  change logChart (if v l∈chartBall r then v l else 1)=logChart (if w l∈chartBall r then w l else 1)
  rw [hl]

open StrongCouplingCrossing WilsonDyadicGeometry WilsonPatchGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonSmallField
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonLocalResponse
open Mettapedia.ProbabilityTheory.ConditionalMoments

/-- Integrating good coordinates preserves every unnormalized retained moment
within each exact bad pattern. -/
theorem patternHaar_average_integral_mul (n : ℕ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (B s : Finset (CoTreeLink n)) (hsB : Disjoint s B)
    (W F : C(Field n,ℝ)) (hF : DependsOn sᶜ F) :
    let _ := smallHaar_probability hr hrπ.le
    (∫b,average (smallHaar r) sᶜ W b*F b ∂patternHaar n r B)=
      ∫v,W v*F v ∂patternHaar n r B := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond su2Haar (chartBall r)) :=
    smallHaar_probability hr hrπ.le
  have : IsProbabilityMeasure (ProbabilityTheory.cond su2Haar (chartBall r)ᶜ) :=
    ProbabilityTheory.cond_isProbabilityMeasure (chartBall_compl_pos hr.le hrπ).ne'
  exact CoordinatePattern.average_integral_mul su2Haar (chartBall r) B s hsB W F hF

/-- Exact piecewise density after eliminating the selected good coordinates.
The bad mask is still computed from the physical group configuration. -/
def patternEliminatedWeight (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (v : Field n) : ℝ :=
  let _ := smallHaar_probability hr hrπ.le
  average (smallHaar r) (s (groupBad n r v))ᶜ (reducedWeight n β 1) v
lemma patternEliminatedWeight_pos (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (v : Field n) :
    0<patternEliminatedWeight n β hr hrπ s v := by
  have := smallHaar_probability hr hrπ.le
  exact average_pos (smallHaar r) _ _ (reducedWeight_pos n β 1) v
lemma measurable_patternEliminatedWeight (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) :
    Measurable (patternEliminatedWeight n β hr hrπ s) := by
  have := smallHaar_probability hr hrπ.le
  exact measurable_finite_fiber_select (groupBad n r) (measurableSet_groupBad_event n hrπ.le)
    (fun B => average (smallHaar r) (s B)ᶜ (reducedWeight n β 1)) (fun B => (average _ _ _).continuous.measurable)
lemma norm_patternEliminatedWeight_le (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (v : Field n) :
    ‖patternEliminatedWeight n β hr hrπ s v‖≤‖reducedWeight n β 1‖ := by
  have := smallHaar_probability hr hrπ.le
  exact norm_average_apply_le (smallHaar r) _ _ v
lemma integrable_patternEliminatedWeight_mul (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (F : C(Field n,ℝ)) :
    Integrable (fun v => patternEliminatedWeight n β hr hrπ s v*F v) volume := by
  apply (integrable_const (‖reducedWeight n β 1‖*‖F‖)).mono'
    ((measurable_patternEliminatedWeight n β hr hrπ s).mul F.continuous.measurable).aestronglyMeasurable
  filter_upwards [] with v
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul (norm_patternEliminatedWeight_le n β hr hrπ s v) (F.norm_coe_le_norm v)
    (norm_nonneg _) (norm_nonneg _)

/-- Both the normalizer and all retained continuous moments agree with the
original identity-fiber integral; no whole-volume conditioning occurs. -/
theorem integral_patternEliminatedWeight_mul (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (hsB : ∀B,Disjoint (s B) B)
    (F : C(Field n,ℝ)) (hF : ∀B,DependsOn (s B)ᶜ F) :
    (∫v,patternEliminatedWeight n β hr hrπ s v*F v)=∫v,reducedWeight n β 1 v*F v := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond su2Haar (chartBall r)) :=
    smallHaar_probability hr hrπ.le
  have : IsProbabilityMeasure (ProbabilityTheory.cond su2Haar (chartBall r)ᶜ) :=
    ProbabilityTheory.cond_isProbabilityMeasure (chartBall_compl_pos hr.le hrπ).ne'
  exact CoordinatePattern.integral_eliminatedWeight_mul su2Haar (chartBall r)
    (measurableSet_chartBall hrπ.le) s hsB (reducedWeight n β 1) F hF

theorem integral_patternEliminatedWeight (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (hsB : ∀B,Disjoint (s B) B) :
    (∫v,patternEliminatedWeight n β hr hrπ s v)=∫v,reducedWeight n β 1 v := by
  have h := integral_patternEliminatedWeight_mul n β hr hrπ s hsB (1 : C(Field n,ℝ))
    (fun B _ _ _ => rfl)
  simpa using h


/-- The exact generated law remains a density against the original product
Haar reference; its bad-mask-dependent marginal is explicit. -/
def patternEliminatedLaw (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) : Measure (Field n) :=
  volume.tilted (fun v => Real.log (patternEliminatedWeight n β hr hrπ s v))

lemma patternEliminatedLaw_probability (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) :
    IsProbabilityMeasure (patternEliminatedLaw n β hr hrπ s) := by
  apply isProbabilityMeasure_tilted
  have hi := integrable_patternEliminatedWeight_mul n β hr hrπ s (1 : C(Field n,ℝ))
  simpa only [ContinuousMap.one_apply,mul_one,Real.exp_log (patternEliminatedWeight_pos n β hr hrπ s _)] using hi

/-- Every retained observable has exactly its original expectation, including
its normalization. This also applies to arbitrary powers and products. -/
theorem integral_patternEliminatedLaw (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (hsB : ∀B,Disjoint (s B) B)
    (F : C(Field n,ℝ)) (hF : ∀B,DependsOn (s B)ᶜ F) :
    (∫v,F v ∂patternEliminatedLaw n β hr hrπ s)=∫v,F v ∂reducedLaw n β 1 := by
  rw [patternEliminatedLaw,integral_tilted]
  simp_rw [Real.exp_log (patternEliminatedWeight_pos n β hr hrπ s _),smul_eq_mul,div_mul_eq_mul_div]
  rw [integral_div,integral_patternEliminatedWeight n β hr hrπ s hsB,
    integral_patternEliminatedWeight_mul n β hr hrπ s hsB F hF]
  rw [reducedLaw,integral_normalizedLaw volume (reducedWeight n β 1) (reducedWeight_pos n β 1) F]
  rfl


/-- The exact probability of every physical bad mask is unchanged by local
elimination of good coordinates. -/
theorem patternEliminatedLaw_pattern (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (hsB : ∀B,Disjoint (s B) B)
    (B : Finset (CoTreeLink n)) :
    patternEliminatedLaw n β hr hrπ s {v | groupBad n r v=B}=
      reducedLaw n β 1 {v | groupBad n r v=B} := by
  have := smallHaar_probability hr hrπ.le
  let P := {v : Field n | groupBad n r v=B}
  have hP : MeasurableSet P := measurableSet_groupBad_event n hrπ.le B
  have he : (∫v in P,patternEliminatedWeight n β hr hrπ s v)=∫v in P,reducedWeight n β 1 v := by
    have he' : (fun v => patternEliminatedWeight n β hr hrπ s v)=ᵐ[volume.restrict P]
        (fun v => average (smallHaar r) (s B)ᶜ (reducedWeight n β 1) v) := by
      filter_upwards [ae_restrict_mem hP] with v hv
      change groupBad n r v=B at hv
      simp only [patternEliminatedWeight,hv]
    rw [integral_congr_ae he',←integral_cond_mul hP,←integral_cond_mul hP]
    change volume.real P*(∫v,average (smallHaar r) (s B)ᶜ (reducedWeight n β 1) v ∂ProbabilityTheory.cond volume P)=_
    rw [show ProbabilityTheory.cond volume P=patternHaar n r B by
      exact (patternHaar_eq_cond n hrπ.le B).trans (congrArg (ProbabilityTheory.cond volume) (patternSet_eq_groupBad n r B)) |>.symm]
    congr 1
    have h := patternHaar_average_integral_mul n hr hrπ B (s B) (hsB B)
      (reducedWeight n β 1) (1:C(Field n,ℝ)) (fun _ _ _ => rfl)
    simpa only [ContinuousMap.one_apply,mul_one] using h
  rw [patternEliminatedLaw,reducedLaw,normalizedLaw_eq_tilted_log _ _ (reducedWeight_pos n β 1),
    tilted_apply_eq_ofReal_integral' _ hP,tilted_apply_eq_ofReal_integral' _ hP]
  simp_rw [Real.exp_log (patternEliminatedWeight_pos n β hr hrπ s _),Real.exp_log (reducedWeight_pos n β 1 _)]
  rw [integral_div,integral_div,integral_patternEliminatedWeight n β hr hrπ s hsB,he]

/-- Local elimination preserves the complete covariance of retained observables,
not just its conditional or discarded component. -/
theorem covariance_patternEliminatedLaw (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (hsB : ∀B,Disjoint (s B) B)
    (F G : C(Field n,ℝ)) (hF : ∀B,DependsOn (s B)ᶜ F) (hG : ∀B,DependsOn (s B)ᶜ G) :
    _root_.ProbabilityTheory.covariance F G (patternEliminatedLaw n β hr hrπ s)=
      _root_.ProbabilityTheory.covariance F G (reducedLaw n β 1) := by
  have := patternEliminatedLaw_probability n β hr hrπ s
  have hmem (μ : Measure (Field n)) [IsFiniteMeasure μ] (J : C(Field n,ℝ)) : MemLp J 2 μ :=
    MemLp.of_bound J.continuous.aestronglyMeasurable ‖J‖ (ae_of_all _ J.norm_coe_le_norm)
  rw [_root_.ProbabilityTheory.covariance_eq_sub (hmem _ F) (hmem _ G),
    _root_.ProbabilityTheory.covariance_eq_sub (hmem _ F) (hmem _ G)]
  have hFG : ∀B,DependsOn (s B)ᶜ (F*G) := by
    intro B v w hvw
    change F v*G v=F w*G w
    rw [hF B v w hvw,hG B v w hvw]
  have he := integral_patternEliminatedLaw n β hr hrπ s hsB (F*G) hFG
  change (∫v,(F*G) v ∂patternEliminatedLaw n β hr hrπ s)-_=(∫v,(F*G) v ∂reducedLaw n β 1)-_
  rw [he,integral_patternEliminatedLaw n β hr hrπ s hsB F hF,
    integral_patternEliminatedLaw n β hr hrπ s hsB G hG]

/-- Every event defined from the physical bad mask keeps its original
probability, so unconditional joint tails transfer without an independence claim. -/
theorem patternEliminatedLaw_bad_event (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (hsB : ∀B,Disjoint (s B) B)
    (Q : Finset (CoTreeLink n) → Prop) :
    patternEliminatedLaw n β hr hrπ s {v | Q (groupBad n r v)}=
      reducedLaw n β 1 {v | Q (groupBad n r v)} :=
  measure_predicate_of_finite_fibers _ _ (groupBad n r) (measurableSet_groupBad_event n hrπ.le)
    (patternEliminatedLaw_pattern n β hr hrπ s hsB) Q

open StrongCouplingCrossing WilsonDyadicGeometry WilsonPatchGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonSmallField
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral Mettapedia.ProbabilityTheory.FiniteWitnesses

theorem thermal_held_patch_logNormalizer_le (n : ℕ) {A β : ℝ} (hA : 0<A)
    (hβ : thermalCouplingThreshold A≤β) (hr : 0<thermalRadius A β) (hrπ : thermalRadius A β<Real.pi)
    (H P Q : Finset (CoTreeLink n)) (hHP : Disjoint H P) (hHQ : Disjoint H Q) (hPQ : Disjoint P Q)
    (b : Spatial.CompactField n (thermalRadius A β)) :
    |Spatial.compactLogNormalizer n β hr hrπ (H∪P∪Q)ᶜ b-
      Spatial.compactLogNormalizer n β hr hrπ (H∪P)ᶜ b-
      Spatial.compactLogNormalizer n β hr hrπ (H∪Q)ᶜ b+
      Spatial.compactLogNormalizer n β hr hrπ Hᶜ b|≤
      ∑j∈P,∑k∈Q,4*A*boundaryPairCoefficient j k := by
  have hbc : couplingThreshold≤β := (le_max_left _ _).trans hβ
  have hb := couplingThreshold_pos.trans_le hbc
  have hrr := (thermalRadius_le_working hA hβ).trans workingRadius_le
  have h := Spatial.compact_held_patch_logNormalizer_le n hbc hr hrr hrπ H P Q hHP hHQ hPQ b
  apply h.trans_eq
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  unfold boundaryPairCoefficient
  rw [show 4*β*(thermalRadius A β)^2=4*A by rw [mul_assoc,thermalRadius_scaled_sq hA.le hb]]
  ring

theorem thermal_heldNormalizer_remote_le (n : ℕ) {A β R : ℝ} (hA : 0<A)
    (hβ : thermalCouplingThreshold A≤β) (hr : 0<thermalRadius A β) (hrπ : thermalRadius A β<Real.pi)
    (H Q : Finset (CoTreeLink n)) (j : CoTreeLink n) (hHQ : Disjoint H Q)
    (hjH : j∉H) (hjQ : j∉Q) (b : Spatial.CompactField n (thermalRadius A β))
    (hfar : ∀k∈Q,R≤dist j.val.val k.val.val) :
    |Spatial.heldNormalizerAnchor n β hr hrπ (H∪Q) j b-
      Spatial.heldNormalizerAnchor n β hr hrπ H j b|≤4*A*Spatial.boundaryPatchDecay R := by
  have h := thermal_held_patch_logNormalizer_le n hA hβ hr hrπ H {j} Q
    (by simpa only [Finset.disjoint_singleton_right] using hjH) hHQ
    (by simpa only [Finset.disjoint_singleton_left] using hjQ) b
  simp only [Finset.union_singleton,Finset.insert_union,Finset.sum_singleton] at h
  have hsum : (∑k∈Q,4*A*boundaryPairCoefficient j k)≤4*A*Spatial.boundaryPatchDecay R := by
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Spatial.sum_boundary_coefficient_le n j Q R hfar) (by positivity : 0≤4*A)
  have h' := h.trans hsum
  unfold Spatial.heldNormalizerAnchor
  convert h' using 1
  congr 1
  ring

/-- Uniform localization in both the held-coordinate mask and its field values.
Every other coordinate is integrated against the actual compact reference. -/
theorem thermal_heldNormalizerAnchor_localization_le (n : ℕ) {A β R : ℝ} (hA : 0<A)
    (hβ : thermalCouplingThreshold A≤β) (hr : 0<thermalRadius A β) (hrπ : thermalRadius A β<Real.pi)
    (T : Finset (CoTreeLink n)) (j : CoTreeLink n) (hjT : j∉T)
    (b : Spatial.CompactField n (thermalRadius A β)) :
    |Spatial.heldNormalizerAnchor n β hr hrπ T j b-
      Spatial.heldNormalizerAnchor n β hr hrπ (T∩coTreeBall R j) j b|≤
        4*A*Spatial.boundaryPatchDecay R := by
  let H := T∩coTreeBall R j
  let Q := T\coTreeBall R j
  have he : H∪Q=T := by
    ext k
    simp only [H,Q,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have hHQ : Disjoint H Q := Finset.disjoint_left.mpr (fun k hk hk' =>
    (Finset.mem_sdiff.mp hk').2 (Finset.mem_inter.mp hk).2)
  have hjH : j∉H := fun h => hjT (Finset.mem_inter.mp h).1
  have hjQ : j∉Q := fun h => hjT (Finset.mem_sdiff.mp h).1
  have hfar : ∀k∈Q,R≤dist j.val.val k.val.val := by
    intro k hk
    have hn := (Finset.mem_sdiff.mp hk).2
    have hn' : ¬dist j.val.val k.val.val≤R := by
      intro hd
      apply hn
      simpa only [coTreeBall,Finset.mem_filter,Finset.mem_univ,true_and,dist_comm] using hd
    exact (lt_of_not_ge hn').le
  have h := thermal_heldNormalizer_remote_le n hA hβ hr hrπ H Q j hHQ hjH hjQ b hfar
  simpa only [he,H] using h

open StrongCouplingCrossing WilsonDyadicGeometry WilsonPatchGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonSmallField
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral Mettapedia.ProbabilityTheory.FiniteWitnesses

lemma coTreeBall_mono {n : ℕ} {R R' : ℝ} (h : R≤R') (j : CoTreeLink n) :
    coTreeBall R j⊆coTreeBall R' j := by
  intro l hl
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hl).2.trans h⟩
lemma coTreeBall_self {n : ℕ} {R : ℝ} (hR : 0≤R) (j : CoTreeLink n) : j∈coTreeBall R j := by
  simpa only [coTreeBall,Finset.mem_filter,Finset.mem_univ,true_and,dist_self] using hR

/-- An exact shell of the changing held mask, with its actual compact exterior. -/
def heldNormalizerShell (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (T : Finset (CoTreeLink n)) (j : CoTreeLink n) (b : Spatial.CompactField n r) (R : ℝ) (m : ℕ) : ℝ :=
  Spatial.heldNormalizerAnchor n β hr hrπ (T∩coTreeBall (R+((m+1:ℕ):ℝ)) j) j b-
    Spatial.heldNormalizerAnchor n β hr hrπ (T∩coTreeBall (R+(m:ℝ)) j) j b

/-- The full ball is a genuine support in both the held mask and the field. -/
theorem heldNormalizerShell_local (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (T T' : Finset (CoTreeLink n)) (j : CoTreeLink n) (b b' : Spatial.CompactField n r)
    {R : ℝ} (hR : 0≤R) (m : ℕ)
    (hmask : T∩coTreeBall (R+((m+1:ℕ):ℝ)) j=T'∩coTreeBall (R+((m+1:ℕ):ℝ)) j)
    (hfield : ∀l∈coTreeBall (R+((m+1:ℕ):ℝ)) j,b l=b' l) :
    heldNormalizerShell n β hr hrπ T j b R m=heldNormalizerShell n β hr hrπ T' j b' R m := by
  have hmono : coTreeBall (R+(m:ℝ)) j⊆coTreeBall (R+((m+1:ℕ):ℝ)) j :=
    coTreeBall_mono (by norm_num) j
  have hmask' : T∩coTreeBall (R+(m:ℝ)) j=T'∩coTreeBall (R+(m:ℝ)) j := by
    have h := congrArg (fun S : Finset (CoTreeLink n) => S∩coTreeBall (R+(m:ℝ)) j) hmask
    simpa only [Finset.inter_assoc,Finset.inter_eq_right.mpr hmono] using h
  have hj := coTreeBall_self (by positivity : 0≤R+((m+1:ℕ):ℝ)) j
  have hlocal (U : Finset (CoTreeLink n)) (hU : U⊆coTreeBall (R+((m+1:ℕ):ℝ)) j) :
      Spatial.heldNormalizerAnchor n β hr hrπ U j b=Spatial.heldNormalizerAnchor n β hr hrπ U j b' := by
    apply Spatial.heldNormalizerAnchor_local
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact hfield _ hj
    · exact hfield l (hU hl)
  unfold heldNormalizerShell
  rw [hlocal _ (Finset.inter_subset_right),hlocal _ (Finset.inter_subset_right.trans hmono),hmask,hmask']

theorem sum_heldNormalizerShell (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (T : Finset (CoTreeLink n)) (j : CoTreeLink n) (b : Spatial.CompactField n r) (R : ℝ) (N : ℕ) :
    (∑m∈Finset.range N,heldNormalizerShell n β hr hrπ T j b R m)=
      Spatial.heldNormalizerAnchor n β hr hrπ (T∩coTreeBall (R+(N:ℝ)) j) j b-
        Spatial.heldNormalizerAnchor n β hr hrπ (T∩coTreeBall R j) j b := by
  simpa only [heldNormalizerShell,Nat.cast_zero,add_zero] using
    Finset.sum_range_sub (fun m : ℕ => Spatial.heldNormalizerAnchor n β hr hrπ (T∩coTreeBall (R+(m:ℝ)) j) j b) N

theorem heldNormalizerAnchor_eq_shell_sum (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (T : Finset (CoTreeLink n)) (j : CoTreeLink n) (b : Spatial.CompactField n r) (R : ℝ) (N : ℕ)
    (hcover : ∀k∈T,dist j.val.val k.val.val≤R+(N:ℝ)) :
    Spatial.heldNormalizerAnchor n β hr hrπ T j b=
      Spatial.heldNormalizerAnchor n β hr hrπ (T∩coTreeBall R j) j b+
        ∑m∈Finset.range N,heldNormalizerShell n β hr hrπ T j b R m := by
  rw [sum_heldNormalizerShell]
  have hT : T∩coTreeBall (R+(N:ℝ)) j=T := Finset.inter_eq_left.mpr
    (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcover k hk⟩)
  rw [hT]
  ring

/-- Exponential shell decay is uniform in volume, every held mask and all its
compact field values. -/
theorem abs_thermal_heldNormalizerShell_le (n : ℕ) {A β : ℝ} (hA : 0<A)
    (hβ : thermalCouplingThreshold A≤β) (hr : 0<thermalRadius A β) (hrπ : thermalRadius A β<Real.pi)
    (T : Finset (CoTreeLink n)) (j : CoTreeLink n) (hjT : j∉T)
    (b : Spatial.CompactField n (thermalRadius A β)) (R : ℝ) (m : ℕ) :
    |heldNormalizerShell n β hr hrπ T j b R m|≤8*A*Spatial.boundaryPatchDecay (R+(m:ℝ)) := by
  have h1 := thermal_heldNormalizerAnchor_localization_le n (R := R+(m:ℝ)) hA hβ hr hrπ T j hjT b
  have h2 := thermal_heldNormalizerAnchor_localization_le n (R := R+((m+1:ℕ):ℝ)) hA hβ hr hrπ T j hjT b
  have hg : Spatial.boundaryPatchDecay (R+((m+1:ℕ):ℝ))≤Spatial.boundaryPatchDecay (R+(m:ℝ)) := by
    unfold Spatial.boundaryPatchDecay
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) Spatial.boundaryPartitionRowConstant_pos.le
    have hη := Spatial.spatialRate_pos
    norm_num only [Nat.cast_add,Nat.cast_one]
    nlinarith
  have h3 := h2.trans (mul_le_mul_of_nonneg_left hg (by positivity : 0≤4*A))
  unfold heldNormalizerShell
  calc
    _ = |(Spatial.heldNormalizerAnchor n β hr hrπ T j b-
          Spatial.heldNormalizerAnchor n β hr hrπ (T∩coTreeBall (R+(m:ℝ)) j) j b)-
        (Spatial.heldNormalizerAnchor n β hr hrπ T j b-
          Spatial.heldNormalizerAnchor n β hr hrπ (T∩coTreeBall (R+((m+1:ℕ):ℝ)) j) j b)| := by congr 1;ring
    _ ≤_ := (abs_sub _ _).trans (by linarith)

/-- Exact ordered insertion of the actual held set; inactive anchors are zero. -/
theorem compactLogNormalizer_held_ordered_sum (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (T : Finset (CoTreeLink n)) (b : Spatial.CompactField n r)
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) :
    Spatial.compactLogNormalizer n β hr hrπ Tᶜ b-Spatial.compactLogNormalizer n β hr hrπ Finset.univ b=
      ∑i : Fin (Fintype.card (CoTreeLink n)),if e.symm i∈T then
        Spatial.heldNormalizerAnchor n β hr hrπ (orderedPrefix e i.val∩T) (e.symm i) b else 0 := by
  have h := sum_ordered_increments e (fun U => Spatial.compactLogNormalizer n β hr hrπ (U∩T)ᶜ b)
  simp only [Finset.univ_inter,Finset.empty_inter,Finset.compl_empty] at h
  rw [←h]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hj : e.symm i∈T
  · simp only [hj,↓reduceIte,Finset.insert_inter_of_mem hj,Spatial.heldNormalizerAnchor]
  · simp only [hj,↓reduceIte,Finset.insert_inter_of_notMem hj,sub_self]

end ExactLocalReconstruction


section SupportedReconstruction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option exponentiation.threshold 4000
open StrongCouplingCrossing WilsonDyadicGeometry WilsonPatchGeometry
open SU2WilsonAssembly.ScaleTwo.TreeGauge
lemma coTree_shell_cover (n : ℕ) {R : ℝ} (hR : 0≤R) (j k : CoTreeLink n) :
    dist j.val.val k.val.val≤R+((n+3:ℕ):ℝ) := by
  have h := dist_link_le_half_period j.val.val k.val.val
  norm_num only [doubleIndex,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h ⊢
  linarith
open StrongCouplingCrossing WilsonDyadicGeometry WilsonPatchGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonSmallField
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonLocalResponse
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.ConditionalMoments

/-- Integrate the protected good coordinates while retaining a prescribed
observable support literally in the generated field. -/
def markedGoodRegion (n : ℕ) (K B : Finset (CoTreeLink n)) : Finset (CoTreeLink n) :=
  patternGoodRegion n B\K
lemma markedGoodRegion_subset (n : ℕ) (K B : Finset (CoTreeLink n)) :
    markedGoodRegion n K B⊆patternGoodRegion n B := Finset.sdiff_subset
lemma markedGoodRegion_disjoint (n : ℕ) (K B : Finset (CoTreeLink n)) :
    Disjoint (markedGoodRegion n K B) B := (patternGoodRegion_disjoint n B).mono_left Finset.sdiff_subset
lemma markedGoodRegion_compl (n : ℕ) (K B : Finset (CoTreeLink n)) :
    (markedGoodRegion n K B)ᶜ=(patternGoodRegion n B)ᶜ∪K := by
  ext l
  simp only [markedGoodRegion,Finset.mem_compl,Finset.mem_sdiff,Finset.mem_union]
  tauto
lemma subset_markedGoodRegion_compl (n : ℕ) (K B : Finset (CoTreeLink n)) :
    K⊆(markedGoodRegion n K B)ᶜ := by
  intro l hl
  exact Finset.mem_compl.mpr (fun he => (Finset.mem_sdiff.mp he).2 hl)

/-- Literal retained Wilson plaquettes have exactly their original covariance
under the generated law, including coincident and nearby plaquettes. -/
theorem reducedPlaquette_covariance_markedGoodRegion (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (K : Finset (CoTreeLink n))
    (p q : Plaquette 4 (doubleIndex n)) (hp : coTreePlaquetteSupport p⊆K) (hq : coTreePlaquetteSupport q⊆K) :
    _root_.ProbabilityTheory.covariance (reducedPlaquette n β p) (reducedPlaquette n β q)
      (patternEliminatedLaw n β hr hrπ (markedGoodRegion n K))=
    _root_.ProbabilityTheory.covariance (reducedPlaquette n β p) (reducedPlaquette n β q) (reducedLaw n β 1) := by
  apply covariance_patternEliminatedLaw n β hr hrπ _ (markedGoodRegion_disjoint n K)
  · intro B
    exact (reducedPlaquette_local n β p).mono (hp.trans (subset_markedGoodRegion_compl n K B))
  · intro B
    exact (reducedPlaquette_local n β q).mono (hq.trans (subset_markedGoodRegion_compl n K B))

/-- The generated density is expressed exactly through its compact normalizer,
original large-field action difference, exterior Jacobian and Haar reference.
The physical configuration need not admit a global logarithmic chart. -/
theorem log_patternEliminatedWeight_eq (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (hs : ∀B,s B⊆patternGoodRegion n B)
    (v : Field n) :
    Real.log (patternEliminatedWeight n β hr hrπ s v)=
      Real.log (reducedWeight n β 1 v)-Real.log (reducedWeight n β 1 (clippedGroupField n r v))+
      Spatial.compactLogNormalizer n β hr hrπ (s (groupBad n r v)) (compactClippedField n hr hrπ.le v)-
      (∑l∈(s (groupBad n r v))ᶜ,Real.log (haarJacobian (logChart (clippedGroupField n r v l))))+
      ((s (groupBad n r v)).card:ℝ)*Spatial.haarReferenceLogRatio r := by
  have := smallHaar_probability hr hrπ.le
  unfold patternEliminatedWeight
  rw [average_smallHaar_clipped n β hr hrπ.le v _ (hs _)]
  rw [Real.log_mul (div_ne_zero (reducedWeight_pos n β 1 _).ne' (reducedWeight_pos n β 1 _).ne')
    (average_pos (smallHaar r) _ _ (reducedWeight_pos n β 1) _).ne',
    Real.log_div (reducedWeight_pos n β 1 _).ne' (reducedWeight_pos n β 1 _).ne']
  rw [←expField_compactClippedField n hr hrπ.le v,
    Spatial.log_average_smallHaar_eq_compactLogNormalizer n β hr hrπ _ (compactClippedField n hr hrπ.le v)]
  simp only [expField_compactClippedField,closedBallPiInclusion,compactClippedField]
  ring

lemma markedGoodRegion_compl_local (n : ℕ) (K B B' : Finset (CoTreeLink n))
    (j : CoTreeLink n) (R : ℝ)
    (hB : ∀k∈coTreeBall (R+2) j,k∈B ↔ k∈B') :
    (markedGoodRegion n K B)ᶜ∩coTreeBall R j=(markedGoodRegion n K B')ᶜ∩coTreeBall R j := by
  ext l
  by_cases hl : l∈coTreeBall R j
  · have hnear (k : CoTreeLink n) (hk : k∈coTreeBall 2 l) : k∈coTreeBall (R+2) j := by
      apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      have h1 := (Finset.mem_filter.mp hl).2
      have h2 := (Finset.mem_filter.mp hk).2
      exact (dist_triangle j.val.val l.val.val k.val.val).trans (by linarith)
    have he : (∃k∈coTreeBall 2 l,k∈B) ↔ (∃k∈coTreeBall 2 l,k∈B') := by
      constructor
      · rintro ⟨k,hk,hkb⟩
        exact ⟨k,hk,(hB k (hnear k hk)).mp hkb⟩
      · rintro ⟨k,hk,hkb⟩
        exact ⟨k,hk,(hB k (hnear k hk)).mpr hkb⟩
    simp only [Finset.mem_inter,hl,and_true,markedGoodRegion_compl,
      Finset.mem_union,mem_patternGoodRegion_compl,he]
  · simp only [Finset.mem_inter,hl,and_false]

lemma markedGoodRegion_group_local (n : ℕ) (r : ℝ) (K : Finset (CoTreeLink n))
    (j : CoTreeLink n) (R : ℝ) (v w : Field n)
    (he : ∀l∈coTreeBall (R+2) j,v l=w l) :
    (markedGoodRegion n K (groupBad n r v))ᶜ∩coTreeBall R j=
      (markedGoodRegion n K (groupBad n r w))ᶜ∩coTreeBall R j := by
  apply markedGoodRegion_compl_local
  intro k hk
  simp only [groupBad,Finset.mem_filter,Finset.mem_univ,true_and,he k hk]

/-- Ordered held coordinates preceding an anchor. -/
def markedHeldPrefix (n : ℕ) (K B : Finset (CoTreeLink n))
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (j : CoTreeLink n) : Finset (CoTreeLink n) :=
  orderedPrefix e (e j).val∩(markedGoodRegion n K B)ᶜ
lemma markedHeldPrefix_not_mem (n : ℕ) (K B : Finset (CoTreeLink n))
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (j : CoTreeLink n) :
    j∉markedHeldPrefix n K B e j := by
  intro hj
  have h := (Finset.mem_inter.mp hj).1
  have hn : j∉orderedPrefix e (e j).val := by
    simpa only [Equiv.symm_apply_apply] using orderedPrefix_not_mem e (e j)
  exact hn h

/-- The retained normalizer anchor localized at radius R. -/
def generatedNearAnchor (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (j : CoTreeLink n) (R : ℝ) (v : Field n) : ℝ :=
  if j∈(markedGoodRegion n K (groupBad n r v))ᶜ then
    Spatial.heldNormalizerAnchor n β hr hrπ
      (markedHeldPrefix n K (groupBad n r v) e j∩coTreeBall R j) j (compactClippedField n hr hrπ.le v)
  else 0

/-- The small long-range interaction is an exact shell of the generated
normalizer, including its physical bad-mask selection. -/
def generatedNormalizerShell (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (j : CoTreeLink n) (R : ℝ) (m : ℕ) (v : Field n) : ℝ :=
  if j∈(markedGoodRegion n K (groupBad n r v))ᶜ then
    heldNormalizerShell n β hr hrπ (markedHeldPrefix n K (groupBad n r v) e j) j
      (compactClippedField n hr hrπ.le v) R m else 0

lemma generatedNormalizerShell_bound (n : ℕ) {A β : ℝ} (hA : 0<A)
    (hβ : thermalCouplingThreshold A≤β) (hr : 0<thermalRadius A β) (hrπ : thermalRadius A β<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (j : CoTreeLink n) (R : ℝ) (m : ℕ) (v : Field n) :
    |generatedNormalizerShell n β hr hrπ K e j R m v|≤8*A*Spatial.boundaryPatchDecay (R+(m:ℝ)) := by
  unfold generatedNormalizerShell
  split_ifs
  · exact abs_thermal_heldNormalizerShell_le n hA hβ hr hrπ _ j
      (markedHeldPrefix_not_mem n K _ e j) _ R m
  · simp only [abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hA.le) (Spatial.boundaryPatchDecay_pos _).le

lemma generatedNormalizerShell_local (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (j : CoTreeLink n) {R : ℝ} (hR : 0≤R) (m : ℕ) :
    DependsOn (coTreeBall (R+((m+1:ℕ):ℝ)+2) j) (generatedNormalizerShell n β hr hrπ K e j R m) := by
  intro v w he
  let t := R+((m+1:ℕ):ℝ)
  have ht : 0≤t := by dsimp [t];positivity
  have hmask := markedGoodRegion_group_local n r K j t v w he
  have hj : j∈coTreeBall t j := coTreeBall_self ht j
  have hactive : j∈(markedGoodRegion n K (groupBad n r v))ᶜ ↔
      j∈(markedGoodRegion n K (groupBad n r w))ᶜ := by
    have h := congrArg (fun S : Finset (CoTreeLink n) => j∈S) hmask
    simpa only [Finset.mem_inter,hj,and_true] using Eq.to_iff h
  unfold generatedNormalizerShell
  by_cases ha : j∈(markedGoodRegion n K (groupBad n r v))ᶜ
  · rw [ite_eq_left ha,ite_eq_left (hactive.mp ha)]
    apply heldNormalizerShell_local n β hr hrπ _ _ j _ _ hR m
    · have h := congrArg (fun S => orderedPrefix e (e j).val∩S) hmask
      simpa only [markedHeldPrefix,Finset.inter_assoc] using h
    · intro l hl
      exact compactClippedField_congr_at n hr hrπ.le v w l
        (he l (coTreeBall_mono (by dsimp [t];linarith : t≤t+2) j hl))
  · rw [ite_eq_right ha,ite_eq_right (fun h => ha (hactive.mpr h))]


/-- The reference correction is anchored at each held site and has radius-two
activity support; it vanishes on integrated sites. -/
def generatedReferenceTerm (n : ℕ) {r : ℝ} (_hr : 0<r) (_hrπ : r<Real.pi)
    (K : Finset (CoTreeLink n)) (j : CoTreeLink n) (v : Field n) : ℝ :=
  if j∈(markedGoodRegion n K (groupBad n r v))ᶜ then
    -Real.log (haarJacobian (logChart (clippedGroupField n r v j)))-Spatial.haarReferenceLogRatio r else 0

/-- The original large-field action difference remains a supported plaquette
interaction. It vanishes if the plaquette sees no bad independent coordinate. -/
def generatedLargePlaquette (n : ℕ) (β r : ℝ) (p : Plaquette 4 (doubleIndex n)) (v : Field n) : ℝ :=
  -reducedPlaquette n β p v+reducedPlaquette n β p (clippedGroupField n r v)

lemma generatedLargePlaquette_zero (n : ℕ) (β r : ℝ) (p : Plaquette 4 (doubleIndex n))
    (v : Field n) (hgood : Disjoint (coTreePlaquetteSupport p) (groupBad n r v)) :
    generatedLargePlaquette n β r p v=0 := by
  have he : reducedPlaquette n β p (clippedGroupField n r v)=reducedPlaquette n β p v := by
    apply reducedPlaquette_local
    intro l hl
    exact clippedGroupField_good n r v l (Finset.disjoint_left.mp hgood hl)
  simp only [generatedLargePlaquette,he,neg_add_cancel]

lemma generatedLargePlaquette_local (n : ℕ) (β r : ℝ) (p : Plaquette 4 (doubleIndex n)) :
    DependsOn (coTreePlaquetteSupport p) (generatedLargePlaquette n β r p) := by
  intro v w he
  have hclip : ∀l∈coTreePlaquetteSupport p,clippedGroupField n r v l=clippedGroupField n r w l := by
    intro l hl
    simp only [clippedGroupField,he l hl]
  simp only [generatedLargePlaquette,reducedPlaquette_local n β p v w he,
    reducedPlaquette_local n β p (clippedGroupField n r v) (clippedGroupField n r w) hclip]

lemma sum_generatedReferenceTerm (n : ℕ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (K : Finset (CoTreeLink n)) (v : Field n) :
    (∑j,generatedReferenceTerm n hr hrπ K j v)=
      -(∑j∈(markedGoodRegion n K (groupBad n r v))ᶜ,Real.log (haarJacobian (logChart (clippedGroupField n r v j))))-
        (((markedGoodRegion n K (groupBad n r v))ᶜ).card:ℝ)*Spatial.haarReferenceLogRatio r := by
  simp only [generatedReferenceTerm,←Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
    Finset.sum_const,nsmul_eq_mul]

lemma sum_generatedLargePlaquette (n : ℕ) (β r : ℝ) (v : Field n) :
    (∑p,generatedLargePlaquette n β r p v)=
      Real.log (reducedWeight n β 1 v)-Real.log (reducedWeight n β 1 (clippedGroupField n r v)) := by
  simp only [generatedLargePlaquette,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    log_reducedWeight_eq_sum_marks]
  ring

/-- The complete generated normalizer is reconstructed from its local anchors
and finite supported shells. -/
theorem compactLogNormalizer_generated_sum (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (R : ℝ) (N : ℕ) (hcover : ∀j k : CoTreeLink n,dist j.val.val k.val.val≤R+(N:ℝ)) (v : Field n) :
    Spatial.compactLogNormalizer n β hr hrπ (markedGoodRegion n K (groupBad n r v))
      (compactClippedField n hr hrπ.le v)=
    Spatial.zeroExteriorLogNormalizer n β hr hrπ Finset.univ+
      (∑j,generatedNearAnchor n β hr hrπ K e j R v)+
      ∑j,∑m∈Finset.range N,generatedNormalizerShell n β hr hrπ K e j R m v := by
  let T := (markedGoodRegion n K (groupBad n r v))ᶜ
  let b := compactClippedField n hr hrπ.le v
  have h := compactLogNormalizer_held_ordered_sum n β hr hrπ T b e
  simp only [Spatial.compactLogNormalizer_univ_eq_zeroExterior] at h
  let F : CoTreeLink n → ℝ := fun j => if j∈T then
    Spatial.heldNormalizerAnchor n β hr hrπ (markedHeldPrefix n K (groupBad n r v) e j) j b else 0
  have he : (∑i : Fin (Fintype.card (CoTreeLink n)),if e.symm i∈T then
      Spatial.heldNormalizerAnchor n β hr hrπ (orderedPrefix e i.val∩T) (e.symm i) b else 0)=∑j,F j := by
    simpa only [F,markedHeldPrefix,T,Equiv.apply_symm_apply] using e.symm.sum_comp F
  rw [he] at h
  have hF (j : CoTreeLink n) : F j=generatedNearAnchor n β hr hrπ K e j R v+
      ∑m∈Finset.range N,generatedNormalizerShell n β hr hrπ K e j R m v := by
    by_cases hj : j∈T
    · simp only [F,generatedNearAnchor,generatedNormalizerShell,T] at hj ⊢
      simp only [hj,↓reduceIte]
      exact heldNormalizerAnchor_eq_shell_sum n β hr hrπ _ j b R N (fun k _ => hcover j k)
    · simp only [F,generatedNearAnchor,generatedNormalizerShell,T] at hj ⊢
      simp only [hj,↓reduceIte,Finset.sum_const_zero,add_zero]
  simp_rw [hF] at h
  rw [Finset.sum_add_distrib] at h
  dsimp only [T,b] at h
  rw [compl_compl] at h
  linarith

/-- Exact supported logarithmic density, including the vacuum scalar, both
reference corrections, all large-field plaquettes and every finite shell. -/
theorem log_patternEliminatedWeight_supported_sum (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (K : Finset (CoTreeLink n))
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (R : ℝ) (N : ℕ)
    (hcover : ∀j k : CoTreeLink n,dist j.val.val k.val.val≤R+(N:ℝ)) (v : Field n) :
    Real.log (patternEliminatedWeight n β hr hrπ (markedGoodRegion n K) v)=
      Spatial.zeroExteriorLogNormalizer n β hr hrπ Finset.univ+
      (Fintype.card (CoTreeLink n):ℝ)*Spatial.haarReferenceLogRatio r+
      (∑j,generatedNearAnchor n β hr hrπ K e j R v)+
      (∑j,generatedReferenceTerm n hr hrπ K j v)+
      (∑p,generatedLargePlaquette n β r p v)+
      ∑j,∑m∈Finset.range N,generatedNormalizerShell n β hr hrπ K e j R m v := by
  rw [log_patternEliminatedWeight_eq n β hr hrπ _ (markedGoodRegion_subset n K),
    compactLogNormalizer_generated_sum n β hr hrπ K e R N hcover,
    sum_generatedReferenceTerm,sum_generatedLargePlaquette]
  have hc := Finset.card_add_card_compl (markedGoodRegion n K (groupBad n r v))
  have hc' : ((markedGoodRegion n K (groupBad n r v)).card:ℝ)+
      (((markedGoodRegion n K (groupBad n r v))ᶜ).card:ℝ)=Fintype.card (CoTreeLink n) := by exact_mod_cast hc
  rw [←hc']
  ring


lemma generatedNearAnchor_local (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (j : CoTreeLink n) {R : ℝ} (hR : 0≤R) :
    DependsOn (coTreeBall (R+2) j) (generatedNearAnchor n β hr hrπ K e j R) := by
  intro v w he
  have hmask := markedGoodRegion_group_local n r K j R v w he
  have hj : j∈coTreeBall R j := coTreeBall_self hR j
  have hactive : j∈(markedGoodRegion n K (groupBad n r v))ᶜ ↔
      j∈(markedGoodRegion n K (groupBad n r w))ᶜ := by
    have h := congrArg (fun S : Finset (CoTreeLink n) => j∈S) hmask
    simpa only [Finset.mem_inter,hj,and_true] using Eq.to_iff h
  have hpref : markedHeldPrefix n K (groupBad n r v) e j∩coTreeBall R j=
      markedHeldPrefix n K (groupBad n r w) e j∩coTreeBall R j := by
    have h := congrArg (fun S => orderedPrefix e (e j).val∩S) hmask
    simpa only [markedHeldPrefix,Finset.inter_assoc] using h
  unfold generatedNearAnchor
  by_cases ha : j∈(markedGoodRegion n K (groupBad n r v))ᶜ
  · rw [ite_eq_left ha,ite_eq_left (hactive.mp ha),hpref]
    apply Spatial.heldNormalizerAnchor_local
    intro l hl
    apply compactClippedField_congr_at
    apply he
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact coTreeBall_self (by linarith : 0≤R+2) _
    · exact coTreeBall_mono (by linarith : R≤R+2) j (Finset.mem_inter.mp hl).2
  · rw [ite_eq_right ha,ite_eq_right (fun h => ha (hactive.mpr h))]

lemma generatedReferenceTerm_local (n : ℕ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (K : Finset (CoTreeLink n)) (j : CoTreeLink n) :
    DependsOn (coTreeBall 2 j) (generatedReferenceTerm n hr hrπ K j) := by
  intro v w he
  have he' : ∀l∈coTreeBall (0+2) j,v l=w l := by simpa only [zero_add] using he
  have hmask := markedGoodRegion_group_local n r K j 0 v w he'
  have hj : j∈coTreeBall 0 j := coTreeBall_self le_rfl j
  have hactive : j∈(markedGoodRegion n K (groupBad n r v))ᶜ ↔
      j∈(markedGoodRegion n K (groupBad n r w))ᶜ := by
    have h := congrArg (fun S : Finset (CoTreeLink n) => j∈S) hmask
    simpa only [Finset.mem_inter,hj,and_true] using Eq.to_iff h
  have hvj : v j=w j := he j (coTreeBall_self (by norm_num) j)
  unfold generatedReferenceTerm
  simp only [hactive,clippedGroupField,hvj]

lemma generatedNearAnchor_eq_zero (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (j : CoTreeLink n) (R : ℝ) (v : Field n)
    (hj : j∉(markedGoodRegion n K (groupBad n r v))ᶜ) : generatedNearAnchor n β hr hrπ K e j R v=0 := by
  simp only [generatedNearAnchor,hj,↓reduceIte]
lemma generatedReferenceTerm_eq_zero (n : ℕ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (K : Finset (CoTreeLink n)) (j : CoTreeLink n) (v : Field n)
    (hj : j∉(markedGoodRegion n K (groupBad n r v))ᶜ) : generatedReferenceTerm n hr hrπ K j v=0 := by
  simp only [generatedReferenceTerm,hj,↓reduceIte]

lemma continuous_heldNormalizerShell (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (T : Finset (CoTreeLink n)) (j : CoTreeLink n) (R : ℝ) (m : ℕ) :
    Continuous (fun b => heldNormalizerShell n β hr hrπ T j b R m) :=
  (Spatial.continuous_heldNormalizerAnchor n β hr hrπ _ j).sub (Spatial.continuous_heldNormalizerAnchor n β hr hrπ _ j)

lemma measurable_generatedNormalizerShell (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (j : CoTreeLink n) (R : ℝ) (m : ℕ) :
    Measurable (generatedNormalizerShell n β hr hrπ K e j R m) := by
  apply measurable_finite_fiber_select (groupBad n r) (measurableSet_groupBad_event n hrπ.le)
    (fun B v => if j∈(markedGoodRegion n K B)ᶜ then
      heldNormalizerShell n β hr hrπ (markedHeldPrefix n K B e j) j (compactClippedField n hr hrπ.le v) R m else 0)
  intro B
  by_cases hj : j∈(markedGoodRegion n K B)ᶜ
  · simp only [hj,↓reduceIte]
    exact (continuous_heldNormalizerShell n β hr hrπ _ j R m).measurable.comp (measurable_compactClippedField n hr hrπ.le)
  · simp only [hj,↓reduceIte]
    exact measurable_const

lemma measurable_generatedNearAnchor (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (j : CoTreeLink n) (R : ℝ) : Measurable (generatedNearAnchor n β hr hrπ K e j R) := by
  apply measurable_finite_fiber_select (groupBad n r) (measurableSet_groupBad_event n hrπ.le)
    (fun B v => if j∈(markedGoodRegion n K B)ᶜ then
      Spatial.heldNormalizerAnchor n β hr hrπ (markedHeldPrefix n K B e j∩coTreeBall R j) j
        (compactClippedField n hr hrπ.le v) else 0)
  intro B
  by_cases hj : j∈(markedGoodRegion n K B)ᶜ
  · simp only [hj,↓reduceIte]
    exact (Spatial.continuous_heldNormalizerAnchor n β hr hrπ _ j).measurable.comp (measurable_compactClippedField n hr hrπ.le)
  · simp only [hj,↓reduceIte]
    exact measurable_const

open StrongCouplingCrossing WilsonDyadicGeometry WilsonPatchGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonSmallField
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral Mettapedia.ProbabilityTheory.FiniteWitnesses

lemma card_coTreeBall_le_weighted {n : ℕ} {a : ℝ} (ha : 0<a) (t : ℝ) (j : CoTreeLink n) :
    ((coTreeBall t j).card:ℝ)≤Real.exp (a*t)*exponentialVolumeBound 4 a := by
  calc
    _ =∑k∈coTreeBall t j,(1:ℝ) := by simp
    _ ≤∑k∈coTreeBall t j,Real.exp (a*t)*Real.exp (-a*dist j.val.val k.val.val) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [←Real.exp_add]
      exact Real.one_le_exp (by nlinarith [(Finset.mem_filter.mp hk).2])
    _ ≤∑k : CoTreeLink n,Real.exp (a*t)*Real.exp (-a*dist j.val.val k.val.val) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    _ =Real.exp (a*t)*(∑k : CoTreeLink n,Real.exp (-a*dist j.val.val k.val.val)) := (Finset.mul_sum _ _ _).symm
    _ ≤_ := mul_le_mul_of_nonneg_left (sum_exp_coTree_dist_le n ha j) (Real.exp_nonneg _)

/-- Both the number of centers touching a link and the full hyperedge sizes
are paid in a spatial row norm. -/
lemma sum_coTreeBall_card_incidence_le (n : ℕ) {a : ℝ} (ha : 0<a) (t : ℝ) (x : CoTreeLink n) :
    (∑j : CoTreeLink n,if x∈coTreeBall t j then ((coTreeBall t j).card:ℝ) else 0)≤
      (Real.exp (a*t)*exponentialVolumeBound 4 a)^2 := by
  let C := Real.exp (a*t)*exponentialVolumeBound 4 a
  have hC : 0≤C := by
    dsimp only [C,exponentialVolumeBound];positivity
  have he : (Finset.univ.filter (fun j : CoTreeLink n => x∈coTreeBall t j))=coTreeBall t x := by
    ext j
    simp only [coTreeBall,Finset.mem_filter,Finset.mem_univ,true_and,dist_comm]
  calc
    _ ≤∑j : CoTreeLink n,if x∈coTreeBall t j then C else 0 := by
      apply Finset.sum_le_sum
      intro j hj
      split_ifs
      · exact card_coTreeBall_le_weighted ha t j
      · exact le_rfl
    _ =((coTreeBall t x).card:ℝ)*C := by rw [←Finset.sum_filter,he];simp
    _ ≤C*C := mul_le_mul_of_nonneg_right (card_coTreeBall_le_weighted ha t x) hC
    _ =_ := by ring

/-- Spatial rate for the marked connection expansion. -/
def reconstructionRate : ℝ := Spatial.spatialRate/16
lemma reconstructionRate_pos : 0<reconstructionRate := div_pos Spatial.spatialRate_pos (by norm_num)

/-- Deterministic supremum of a supported thermal normalizer shell. -/
def thermalShellBound (m : ℕ) : ℝ :=
  8*thermalReconstructionAmplitude*Spatial.boundaryPatchDecay (thermalProtectionScale+(m:ℝ))
def thermalShellActivity (m : ℕ) : ℝ := Real.sqrt (Real.exp (4*thermalShellBound m)-1)

lemma thermalShellBound_pos (m : ℕ) : 0<thermalShellBound m := by
  unfold thermalShellBound
  exact mul_pos (mul_pos (by norm_num) thermalReconstructionAmplitude_pos) (Spatial.boundaryPatchDecay_pos _)
lemma thermalShellBound_le_zero (m : ℕ) : thermalShellBound m≤thermalShellBound 0 := by
  unfold thermalShellBound Spatial.boundaryPatchDecay
  simp only [Nat.cast_zero,add_zero]
  apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    Spatial.boundaryPartitionRowConstant_pos.le) (mul_nonneg (by norm_num) thermalReconstructionAmplitude_pos.le)
  have hη := Spatial.spatialRate_pos
  have hm : (0:ℝ)≤m := Nat.cast_nonneg _
  nlinarith

/-- A geometric shell envelope pays the complete support-incidence norm,
without any dependence on the finite truncation or torus volume. -/
theorem shell_support_row_le_of_rate (n : ℕ) {a : ℝ} (ha : 0<a) {R H : ℝ} (hH : 0≤H) (w : ℕ → ℝ)
    (hw : ∀m,0≤w m) (hbound : ∀m,w m≤H*Real.exp (-(a/2)*(R+(m:ℝ))))
    (x : CoTreeLink n) (N : ℕ) :
    (∑m∈Finset.range N,∑j : CoTreeLink n,if x∈coTreeBall (R+(m:ℝ)+3) j then
      ((coTreeBall (R+(m:ℝ)+3) j).card:ℝ)*Real.exp ((a/16)*(2*(R+(m:ℝ)+3)))*w m else 0)≤
      H*(exponentialVolumeBound 4 (a/16))^2*Real.exp (3*a/4)*
        Real.exp (-(a/4)*R)/(1-Real.exp (-a/4)) := by
  let K := H*(exponentialVolumeBound 4 (a/16))^2*Real.exp (3*a/4)*
    Real.exp (-(a/4)*R)
  have hK : 0≤K := by dsimp [K];positivity
  have hterm (m : ℕ) :
      (∑j : CoTreeLink n,if x∈coTreeBall (R+(m:ℝ)+3) j then
        ((coTreeBall (R+(m:ℝ)+3) j).card:ℝ)*Real.exp ((a/16)*(2*(R+(m:ℝ)+3)))*w m else 0)≤
        K*(Real.exp (-a/4))^m := by
    let t := R+(m:ℝ)+3
    have he : (∑j : CoTreeLink n,if x∈coTreeBall t j then
        ((coTreeBall t j).card:ℝ)*Real.exp ((a/16)*(2*t))*w m else 0)=
        (∑j : CoTreeLink n,if x∈coTreeBall t j then ((coTreeBall t j).card:ℝ) else 0)*
          (Real.exp ((a/16)*(2*t))*w m) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      split_ifs <;> ring
    rw [he]
    apply (mul_le_mul_of_nonneg_right (sum_coTreeBall_card_incidence_le n (div_pos ha (by norm_num : (0:ℝ)<16)) t x)
      (mul_nonneg (Real.exp_nonneg _) (hw m))).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbound m) (Real.exp_nonneg _)) (sq_nonneg _)).trans_eq
    have hexp : (Real.exp ((a/16)*t))^2*Real.exp ((a/16)*(2*t))*
        Real.exp (-(a/2)*(R+(m:ℝ)))=
        Real.exp (3*a/4)*Real.exp (-(a/4)*R)*
          (Real.exp (-a/4))^m := by
      rw [←Real.exp_nat_mul,←Real.exp_nat_mul]
      simp only [←Real.exp_add]
      congr 1
      dsimp only [t]
      ring
    calc
      _ = H*(exponentialVolumeBound 4 (a/16))^2*
        ((Real.exp ((a/16)*t))^2*Real.exp ((a/16)*(2*t))*
          Real.exp (-(a/2)*(R+(m:ℝ)))) := by ring
      _ = _ := by rw [hexp];dsimp only [K];ring
  apply (Finset.sum_le_sum (fun m _ => hterm m)).trans
  rw [←Finset.mul_sum]
  have hq0 : 0≤Real.exp (-a/4) := (Real.exp_pos _).le
  have hq : Real.exp (-a/4)<1 := Real.exp_lt_one_iff.mpr (by linarith [ha])
  have hg : (∑m∈Finset.range N,(Real.exp (-a/4))^m)≤1/(1-Real.exp (-a/4)) := by
    apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
    have hh := geom_sum_mul (Real.exp (-a/4)) N
    nlinarith [pow_nonneg hq0 N]
  exact (mul_le_mul_of_nonneg_left hg hK).trans_eq (by dsimp [K];ring)

theorem shell_support_row_le (n : ℕ) {R H : ℝ} (hH : 0≤H) (w : ℕ → ℝ)
    (hw : ∀m,0≤w m) (hbound : ∀m,w m≤H*Real.exp (-(Spatial.spatialRate/2)*(R+(m:ℝ))))
    (x : CoTreeLink n) (N : ℕ) :
    (∑m∈Finset.range N,∑j : CoTreeLink n,if x∈coTreeBall (R+(m:ℝ)+3) j then
      ((coTreeBall (R+(m:ℝ)+3) j).card:ℝ)*Real.exp (reconstructionRate*(2*(R+(m:ℝ)+3)))*w m else 0)≤
      H*(exponentialVolumeBound 4 reconstructionRate)^2*Real.exp (3*Spatial.spatialRate/4)*
        Real.exp (-(Spatial.spatialRate/4)*R)/(1-Real.exp (-Spatial.spatialRate/4)) := by
  exact shell_support_row_le_of_rate n Spatial.spatialRate_pos hH w hw hbound x N

lemma exponentialVolumeBound_four_dyadic {a : ℝ} (k : ℕ)
    (hlo : 1/(2:ℝ)^k≤a) (hi : a≤1) : exponentialVolumeBound 4 a≤(2:ℝ)^(4*k+18) := by
  let x := a/4
  have ha : 0<a := (by positivity : (0:ℝ)<1/(2:ℝ)^k).trans_le hlo
  have hx : 0<x := div_pos ha (by norm_num)
  have hx1 : x≤1 := by dsimp only [x];linarith
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_nonneg (-x))
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at he
  have he1 : Real.exp (-x)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hhalf : x/2≤1-Real.exp (-x) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr he1)]
  have hlow : 1/(2:ℝ)^(k+3)≤x/2 := by
    have h := mul_le_mul_of_nonneg_right hlo (by norm_num : (0:ℝ)≤1/8)
    calc
      _ = (1/(2:ℝ)^k)*(1/8) := by rw [pow_add];norm_num;ring
      _ ≤ a*(1/8) := h
      _ = _ := by dsimp only [x];ring
  have hinv := inv_anti₀ (show (0:ℝ)<1/(2:ℝ)^(k+3) by positivity) (hlow.trans hhalf)
  have hb : 2*(1-Real.exp (-x))⁻¹≤(2:ℝ)^(k+4) := by
    have h := mul_le_mul_of_nonneg_left hinv (show (0:ℝ)≤2 by norm_num)
    simpa only [one_div,inv_inv,show k+4=k+3+1 by omega,pow_succ,mul_comm] using h
  have hp := pow_le_pow_left₀ (by positivity : 0≤2*(1-Real.exp (-x))⁻¹) hb 4
  have hm := mul_le_mul_of_nonneg_left hp (show (0:ℝ)≤4 by norm_num)
  change 4*(2*(1-Real.exp (-x))⁻¹)^4≤(2:ℝ)^(4*k+18)
  apply hm.trans_eq
  rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,←pow_add]
  congr 1
  omega

lemma reconstruction_volume_dyadic_bound : exponentialVolumeBound 4 reconstructionRate≤(2:ℝ)^362 := by
  apply exponentialVolumeBound_four_dyadic 86
  · unfold reconstructionRate Spatial.spatialRate
    linarith [covarianceRate_dyadic_lower]
  · unfold reconstructionRate Spatial.spatialRate
    linarith [covarianceRate_le_one]

lemma boundaryPartitionRowConstant_dyadic_bound : Spatial.boundaryPartitionRowConstant≤(2:ℝ)^362 := by
  have hv : exponentialVolumeBound 4 Spatial.spatialRate≤(2:ℝ)^346 := by
    apply exponentialVolumeBound_four_dyadic 82
    · unfold Spatial.spatialRate;linarith [covarianceRate_dyadic_lower]
    · unfold Spatial.spatialRate;linarith [covarianceRate_le_one]
  have h := mul_le_mul boundary_response_dyadic_bound hv
    (by unfold exponentialVolumeBound;positivity) (by positivity)
  exact h.trans (by norm_num)

lemma thermal_shell_decay_dyadic_bound :
    Real.exp (-(Spatial.spatialRate/4)*thermalProtectionScale)≤1/(2:ℝ)^1600 := by
  have harg : (50:ℝ)*(2:ℝ)^32≤(Spatial.spatialRate/4)*thermalProtectionScale := by
    unfold Spatial.spatialRate thermalProtectionScale
    nlinarith [covarianceRate_dyadic_lower]
  have he : (2:ℝ)^1600≤Real.exp ((Spatial.spatialRate/4)*thermalProtectionScale) := by
    have h := exp_large_dyadic_lower 32 50
    norm_num only [←pow_mul,Nat.reduceMul] at h
    norm_num at harg ⊢
    exact h.trans (Real.exp_le_exp.mpr harg)
  have h := inv_anti₀ (by positivity : (0:ℝ)<(2:ℝ)^1600) he
  simpa only [neg_mul,Real.exp_neg,one_div] using h

/-- Every long-shell two-replica factor lies in the linear exponential regime. -/
lemma thermalShellBound_small (m : ℕ) : 4*thermalShellBound m≤1 := by
  have hdec : Real.exp (-Spatial.spatialRate*thermalProtectionScale)≤1/(2:ℝ)^1600 := by
    apply (Real.exp_le_exp.mpr ?_).trans thermal_shell_decay_dyadic_bound
    have hη := Spatial.spatialRate_pos
    have hR := thermalProtectionScale_pos
    nlinarith
  have hb : 4*thermalShellBound 0≤1 := by
    unfold thermalShellBound Spatial.boundaryPatchDecay
    simp only [Nat.cast_zero,add_zero]
    have h1 := mul_le_mul boundaryPartitionRowConstant_dyadic_bound hdec (Real.exp_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0≤4*(8*thermalReconstructionAmplitude) by
      exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) thermalReconstructionAmplitude_pos.le))
    apply (show 4*(8*thermalReconstructionAmplitude*(Spatial.boundaryPartitionRowConstant*
        Real.exp (-Spatial.spatialRate*thermalProtectionScale)))≤
        4*(8*thermalReconstructionAmplitude)*((2:ℝ)^362*(1/(2:ℝ)^1600)) by
      rw [← mul_assoc 4 (8*thermalReconstructionAmplitude)]
      exact h2).trans
    norm_num [thermalReconstructionAmplitude]
  exact (mul_le_mul_of_nonneg_left (thermalShellBound_le_zero m) (by norm_num)).trans hb

lemma thermalShellActivity_envelope (m : ℕ) :
    thermalShellActivity m≤Real.sqrt (96*thermalReconstructionAmplitude*Spatial.boundaryPartitionRowConstant)*
      Real.exp (-(Spatial.spatialRate/2)*(thermalProtectionScale+(m:ℝ))) := by
  have hc := thermalShellBound_pos m
  have he := abs_exp_sub_one_le_abs_mul_exp_abs (4*thermalShellBound m)
  have h4 : 0≤4*thermalShellBound m := mul_nonneg (by norm_num) hc.le
  rw [abs_of_nonneg h4,abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr h4))] at he
  have hb : Real.exp (4*thermalShellBound m)-1≤12*thermalShellBound m := by
    apply he.trans
    have h := mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr (thermalShellBound_small m)).trans Real.exp_one_lt_three.le) h4
    convert h using 1 <;> ring
  unfold thermalShellActivity
  apply (Real.sqrt_le_sqrt hb).trans_eq
  unfold thermalShellBound Spatial.boundaryPatchDecay
  rw [show 12*(8*thermalReconstructionAmplitude*(Spatial.boundaryPartitionRowConstant*
      Real.exp (-Spatial.spatialRate*(thermalProtectionScale+(m:ℝ)))))=
      (96*thermalReconstructionAmplitude*Spatial.boundaryPartitionRowConstant)*
        Real.exp (-Spatial.spatialRate*(thermalProtectionScale+(m:ℝ))) by ring]
  rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) thermalReconstructionAmplitude_pos.le)
    Spatial.boundaryPartitionRowConstant_pos.le), ←Real.exp_half]
  congr 2
  ring

lemma thermal_shell_geometric_inverse_bound :
    (1-Real.exp (-Spatial.spatialRate/4))⁻¹≤(2:ℝ)^85 := by
  let x := Spatial.spatialRate/4
  have hx : 0≤x := (div_pos Spatial.spatialRate_pos (by norm_num)).le
  have hx1 : x≤1 := by unfold x Spatial.spatialRate;linarith [covarianceRate_le_one]
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_nonneg (-x))
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at he
  have he1 : Real.exp (-x)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hhalf : x/2≤1-Real.exp (-x) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr he1)]
  have hlow : 1/(2:ℝ)^85≤x/2 := by unfold x Spatial.spatialRate;linarith [covarianceRate_dyadic_lower]
  have h := inv_anti₀ (by positivity : (0:ℝ)<1/(2:ℝ)^85) (hlow.trans hhalf)
  simpa only [one_div,inv_inv,x,neg_div] using h

/-- Full support overlap, exponential distance weight and square-root marking
fit into a fixed small budget, before volume and truncation are chosen. -/
theorem thermal_shell_support_budget_le :
    Real.sqrt (96*thermalReconstructionAmplitude*Spatial.boundaryPartitionRowConstant)*
      (exponentialVolumeBound 4 reconstructionRate)^2*Real.exp (3*Spatial.spatialRate/4)*
        Real.exp (-(Spatial.spatialRate/4)*thermalProtectionScale)/
          (1-Real.exp (-Spatial.spatialRate/4))≤1/16 := by
  have hs : Real.sqrt (96*thermalReconstructionAmplitude*Spatial.boundaryPartitionRowConstant)≤(2:ℝ)^735 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    have h := mul_le_mul_of_nonneg_left boundaryPartitionRowConstant_dyadic_bound
      (mul_nonneg (by norm_num : (0:ℝ)≤96) thermalReconstructionAmplitude_pos.le)
    exact h.trans (by norm_num [thermalReconstructionAmplitude])
  have hv := pow_le_pow_left₀ (by unfold exponentialVolumeBound;positivity :
    0≤exponentialVolumeBound 4 reconstructionRate) reconstruction_volume_dyadic_bound 2
  have he : Real.exp (3*Spatial.spatialRate/4)≤4 := by
    apply ((Real.exp_le_exp.mpr ?_).trans Real.exp_one_lt_three.le).trans (by norm_num)
    unfold Spatial.spatialRate
    linarith [covarianceRate_le_one]
  have hp : Real.sqrt (96*thermalReconstructionAmplitude*Spatial.boundaryPartitionRowConstant)*
      (exponentialVolumeBound 4 reconstructionRate)^2*Real.exp (3*Spatial.spatialRate/4)≤(2:ℝ)^1461 := by
    have h := mul_le_mul (mul_le_mul hs hv (sq_nonneg _) (by positivity)) he (Real.exp_nonneg _) (by positivity)
    exact h.trans (by norm_num)
  rw [div_eq_mul_inv]
  have h := mul_le_mul (mul_le_mul hp thermal_shell_decay_dyadic_bound (Real.exp_nonneg _) (by positivity))
    thermal_shell_geometric_inverse_bound
    (inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [Spatial.spatialRate_pos]))))
    (by positivity)
  exact h.trans (by norm_num)

theorem thermal_shell_support_row_le (n : ℕ) (x : CoTreeLink n) (N : ℕ) :
    (∑m∈Finset.range N,∑j : CoTreeLink n,if x∈coTreeBall (thermalProtectionScale+(m:ℝ)+3) j then
      ((coTreeBall (thermalProtectionScale+(m:ℝ)+3) j).card:ℝ)*
        Real.exp (reconstructionRate*(2*(thermalProtectionScale+(m:ℝ)+3)))*thermalShellActivity m else 0)≤1/16 :=
  (shell_support_row_le n (Real.sqrt_nonneg _) thermalShellActivity (fun _ => Real.sqrt_nonneg _)
    thermalShellActivity_envelope x N).trans thermal_shell_support_budget_le


/-- The two-replica union pays two choices per bad witness. -/
def thermalBadActivity : ℝ :=
  Real.sqrt (2*Real.exp (-(jointLogSourceScale*thermalReconstructionAmplitude-(256*Real.log 2097152))))

lemma reconstructionRate_le_one : reconstructionRate≤1 := by
  unfold reconstructionRate Spatial.spatialRate
  linarith [covarianceRate_le_one]

/-- The cost of one original bad coordinate pays its full protected support,
including its diameter weight and all centers meeting a link. -/
theorem thermal_bad_support_budget_le :
    (exponentialVolumeBound 4 reconstructionRate)^2*
      Real.exp (4*reconstructionRate*(thermalProtectionScale+4))*thermalBadActivity≤1/16 := by
  let c := jointLogSourceScale*thermalReconstructionAmplitude-(256*Real.log 2097152)
  let t := thermalProtectionScale+4
  have ht : 0≤t := by dsimp only [t];linarith [thermalProtectionScale_pos]
  have hδ := mul_le_mul_of_nonneg_right reconstructionRate_le_one ht
  have harg : (50:ℝ)*(2:ℝ)^32≤c/2-4*reconstructionRate*t := by
    have hc : (2:ℝ)^1068≤c := thermal_bad_cost_lower
    dsimp only [t,thermalProtectionScale] at hδ
    dsimp only [t,thermalProtectionScale]
    nlinarith
  have hdec : Real.exp (4*reconstructionRate*t-c/2)≤1/(2:ℝ)^1600 := by
    have he : (2:ℝ)^1600≤Real.exp (c/2-4*reconstructionRate*t) := by
      have h := exp_large_dyadic_lower 32 50
      norm_num at h harg ⊢
      exact h.trans (Real.exp_le_exp.mpr harg)
    have h := inv_anti₀ (by positivity : (0:ℝ)<(2:ℝ)^1600) he
    simpa only [←Real.exp_neg,neg_sub,one_div] using h
  have hv := pow_le_pow_left₀ (by unfold exponentialVolumeBound;positivity :
    0≤exponentialVolumeBound 4 reconstructionRate) reconstruction_volume_dyadic_bound 2
  have hs : Real.sqrt (2:ℝ)≤2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have he : (exponentialVolumeBound 4 reconstructionRate)^2*
      Real.exp (4*reconstructionRate*t)*thermalBadActivity=
      (exponentialVolumeBound 4 reconstructionRate)^2*Real.sqrt 2*
        Real.exp (4*reconstructionRate*t-c/2) := by
    unfold thermalBadActivity
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),←Real.exp_half]
    change (exponentialVolumeBound 4 reconstructionRate)^2*Real.exp (4*reconstructionRate*t)*
      (Real.sqrt 2*Real.exp (-c/2))=_
    have hexp : Real.exp (4*reconstructionRate*t)*Real.exp (-c/2)=
        Real.exp (4*reconstructionRate*t-c/2) := by
      rw [←Real.exp_add]
      exact congrArg Real.exp (by ring)
    calc
      _ = (exponentialVolumeBound 4 reconstructionRate)^2*Real.sqrt 2*
        (Real.exp (4*reconstructionRate*t)*Real.exp (-c/2)) := by ring
      _ = _ := by rw [hexp]
  rw [he]
  have h := mul_le_mul (mul_le_mul hv hs (Real.sqrt_nonneg _) (by positivity)) hdec
    (Real.exp_nonneg _) (by positivity)
  exact h.trans (by norm_num)

theorem thermal_bad_support_row_le (n : ℕ) (x : CoTreeLink n) :
    (∑j : CoTreeLink n,if x∈coTreeBall (thermalProtectionScale+4) j then
      ((coTreeBall (thermalProtectionScale+4) j).card:ℝ)*
        Real.exp (reconstructionRate*(2*(thermalProtectionScale+4)))*thermalBadActivity else 0)≤1/16 := by
  let t := thermalProtectionScale+4
  have he : (∑j : CoTreeLink n,if x∈coTreeBall t j then ((coTreeBall t j).card:ℝ)*
      Real.exp (reconstructionRate*(2*t))*thermalBadActivity else 0)=
      (∑j : CoTreeLink n,if x∈coTreeBall t j then ((coTreeBall t j).card:ℝ) else 0)*
        (Real.exp (reconstructionRate*(2*t))*thermalBadActivity) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> ring
  rw [he]
  apply (mul_le_mul_of_nonneg_right (sum_coTreeBall_card_incidence_le n reconstructionRate_pos t x)
    (mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _))).trans
  have hexp : (Real.exp (reconstructionRate*t))^2*Real.exp (reconstructionRate*(2*t))=
      Real.exp (4*reconstructionRate*t) := by
    rw [←Real.exp_nat_mul,←Real.exp_add]
    congr 1
    ring
  calc
    _ =(exponentialVolumeBound 4 reconstructionRate)^2*
      ((Real.exp (reconstructionRate*t))^2*Real.exp (reconstructionRate*(2*t)))*thermalBadActivity := by unfold thermalBadActivity;ring
    _ =_ := by rw [hexp]
    _ ≤_ := thermal_bad_support_budget_le

end SupportedReconstruction


section GeneratedReplicaReconstruction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
open MeasureTheory Finset
open scoped Classical ENNReal BigOperators
open StrongCouplingCrossing WilsonDyadicGeometry WilsonPatchGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonSmallField
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonLocalResponse
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.FiniteWitnesses
open Mettapedia.Combinatorics.PolymerGas

def replicaBad (n : ℕ) (r : ℝ) (p : Field n×Field n) : Finset (CoTreeLink n) :=
  groupBad n r p.1∪groupBad n r p.2
lemma replicaBad_swap (n : ℕ) (r : ℝ) (S : Finset (CoTreeLink n)) (p : Field n×Field n) :
    replicaBad n r (replicaSwap S p)=replicaBad n r p := by
  ext l
  by_cases hl : l∈S <;> simp [replicaBad,groupBad,replicaSwap,replicaSwapMap,pin,hl,or_comm]

lemma mem_replica_held_iff (n : ℕ) (r : ℝ) (K : Finset (CoTreeLink n)) (j : CoTreeLink n)
    (p : Field n×Field n) :
    (j∈(markedGoodRegion n K (groupBad n r p.1))ᶜ ∨ j∈(markedGoodRegion n K (groupBad n r p.2))ᶜ) ↔
      ((∃k∈coTreeBall 2 j,k∈replicaBad n r p) ∨ j∈K) := by
  simp only [markedGoodRegion_compl,Finset.mem_union,mem_patternGoodRegion_compl,replicaBad]
  constructor
  · rintro ((⟨k,hk,hb⟩|hj)|(⟨k,hk,hb⟩|hj))
    · exact Or.inl ⟨k,hk,Or.inl hb⟩
    · exact Or.inr hj
    · exact Or.inl ⟨k,hk,Or.inr hb⟩
    · exact Or.inr hj
  · rintro (⟨k,hk,hb|hb⟩|hj)
    · exact Or.inl (Or.inl ⟨k,hk,hb⟩)
    · exact Or.inr (Or.inl ⟨k,hk,hb⟩)
    · exact Or.inl (Or.inr hj)

lemma replica_held_activity_swap (n : ℕ) (r : ℝ) (K S : Finset (CoTreeLink n))
    (j : CoTreeLink n) (p : Field n×Field n) :
    (j∈(markedGoodRegion n K (groupBad n r (replicaSwap S p).1))ᶜ ∨
      j∈(markedGoodRegion n K (groupBad n r (replicaSwap S p).2))ᶜ) ↔
    (j∈(markedGoodRegion n K (groupBad n r p.1))ᶜ ∨ j∈(markedGoodRegion n K (groupBad n r p.2))ᶜ) := by
  rw [mem_replica_held_iff,mem_replica_held_iff,replicaBad_swap]

lemma coTreeBall_translate_subset {n : ℕ} {s t : ℝ} (j k : CoTreeLink n)
    (hjk : dist j.val.val k.val.val≤s) : coTreeBall t j⊆coTreeBall (t+s) k := by
  intro l hl
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have h := (Finset.mem_filter.mp hl).2
  have ht := dist_triangle k.val.val j.val.val l.val.val
  rw [dist_comm k.val.val j.val.val] at ht
  linarith

lemma active_held_support_cut (n : ℕ) (r R : ℝ) (K S : Finset (CoTreeLink n))
    (p : Field n×Field n)
    (hbad : ∀k∈replicaBad n r p,coTreeBall (R+4) k⊆S ∨ Disjoint (coTreeBall (R+4) k) S)
    (hmarked : ∀j∈K,coTreeBall (R+2) j⊆S ∨ Disjoint (coTreeBall (R+2) j) S)
    (j : CoTreeLink n)
    (hj : j∈(markedGoodRegion n K (groupBad n r p.1))ᶜ ∨ j∈(markedGoodRegion n K (groupBad n r p.2))ᶜ) :
    coTreeBall (R+2) j⊆S ∨ Disjoint (coTreeBall (R+2) j) S := by
  rcases (mem_replica_held_iff n r K j p).mp hj with ⟨k,hk,hkb⟩|hjK
  · have hs : coTreeBall (R+2) j⊆coTreeBall (R+4) k := by
      simpa only [show R+2+2=R+4 by ring] using
        coTreeBall_translate_subset j k (Finset.mem_filter.mp hk).2 (t := R+2)
    rcases hbad k hkb with h|h
    · exact Or.inl (hs.trans h)
    · exact Or.inr (h.mono_left hs)
  · exact hmarked j hjK

lemma generatedNearAnchor_replica_swap (n : ℕ) (β : ℝ) {r R : ℝ} (hr : 0<r)
    (hrπ : r<Real.pi) (hR : 0≤R) (K S : Finset (CoTreeLink n))
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (j : CoTreeLink n) (p : Field n×Field n)
    (hbad : ∀k∈replicaBad n r p,coTreeBall (R+4) k⊆S ∨ Disjoint (coTreeBall (R+4) k) S)
    (hmarked : ∀k∈K,coTreeBall (R+2) k⊆S ∨ Disjoint (coTreeBall (R+2) k) S) :
    generatedNearAnchor n β hr hrπ K e j R (replicaSwap S p).1+
      generatedNearAnchor n β hr hrπ K e j R (replicaSwap S p).2=
    generatedNearAnchor n β hr hrπ K e j R p.1+generatedNearAnchor n β hr hrπ K e j R p.2 := by
  apply replica_sum_swap_of_activity
    (fun v => j∈(markedGoodRegion n K (groupBad n r v))ᶜ)
    (generatedNearAnchor_eq_zero n β hr hrπ K e j R)
    (generatedNearAnchor_local n β hr hrπ K e j hR) p
    (replica_held_activity_swap n r K S j p)
  exact active_held_support_cut n r R K S p hbad hmarked j

lemma generatedReferenceTerm_replica_swap (n : ℕ) {r R : ℝ} (hr : 0<r)
    (hrπ : r<Real.pi) (hR : 0≤R) (K S : Finset (CoTreeLink n)) (j : CoTreeLink n) (p : Field n×Field n)
    (hbad : ∀k∈replicaBad n r p,coTreeBall (R+4) k⊆S ∨ Disjoint (coTreeBall (R+4) k) S)
    (hmarked : ∀k∈K,coTreeBall (R+2) k⊆S ∨ Disjoint (coTreeBall (R+2) k) S) :
    generatedReferenceTerm n hr hrπ K j (replicaSwap S p).1+
      generatedReferenceTerm n hr hrπ K j (replicaSwap S p).2=
    generatedReferenceTerm n hr hrπ K j p.1+generatedReferenceTerm n hr hrπ K j p.2 := by
  apply replica_sum_swap_of_activity
    (fun v => j∈(markedGoodRegion n K (groupBad n r v))ᶜ)
    (generatedReferenceTerm_eq_zero n hr hrπ K j)
    ((generatedReferenceTerm_local n hr hrπ K j).mono (coTreeBall_mono (by linarith : 2≤R+2) j)) p
    (replica_held_activity_swap n r K S j p)
  exact active_held_support_cut n r R K S p hbad hmarked j

lemma coTreePlaquetteSupport_subset_ball {n : ℕ} (p : Plaquette 4 (doubleIndex n))
    {k : CoTreeLink n} (hk : k∈coTreePlaquetteSupport p) : coTreePlaquetteSupport p⊆coTreeBall 1 k := by
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (dist_le_polymerDiam (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hj).2).trans (diam_support_le p)⟩

lemma generatedLargePlaquette_replica_swap (n : ℕ) (β r : ℝ) {R : ℝ} (hR : 0≤R)
    (S : Finset (CoTreeLink n)) (q : Plaquette 4 (doubleIndex n)) (p : Field n×Field n)
    (hbad : ∀k∈replicaBad n r p,coTreeBall (R+4) k⊆S ∨ Disjoint (coTreeBall (R+4) k) S) :
    generatedLargePlaquette n β r q (replicaSwap S p).1+generatedLargePlaquette n β r q (replicaSwap S p).2=
      generatedLargePlaquette n β r q p.1+generatedLargePlaquette n β r q p.2 := by
  let P := fun v => ¬Disjoint (coTreePlaquetteSupport q) (groupBad n r v)
  have hactivity (z : Field n×Field n) : (P z.1 ∨ P z.2) ↔
      ¬Disjoint (coTreePlaquetteSupport q) (replicaBad n r z) := by
    simp only [P,replicaBad,Finset.disjoint_union_right,not_and_or]
  apply replica_sum_swap_of_activity P
    (fun v hv => generatedLargePlaquette_zero n β r q v (not_not.mp hv))
    (generatedLargePlaquette_local n β r q) p
  · rw [hactivity,hactivity,replicaBad_swap]
  · intro hp
    obtain ⟨k,hk,hkb⟩ := Finset.not_disjoint_iff.mp ((hactivity p).mp hp)
    have hs := (coTreePlaquetteSupport_subset_ball q hk).trans
      (coTreeBall_mono (by linarith : (1:ℝ)≤R+4) k)
    rcases hbad k hkb with h|h
    · exact Or.inl (hs.trans h)
    · exact Or.inr (h.mono_left hs)


/-- The exact short reference includes its vacuum and Haar normalizer scalars. -/
def generatedReferenceLog (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (R : ℝ) (v : Field n) : ℝ :=
  Spatial.zeroExteriorLogNormalizer n β hr hrπ Finset.univ+
    (Fintype.card (CoTreeLink n):ℝ)*Spatial.haarReferenceLogRatio r+
    (∑j,generatedNearAnchor n β hr hrπ K e j R v)+
    (∑j,generatedReferenceTerm n hr hrπ K j v)+
    ∑q,generatedLargePlaquette n β r q v

/-- The torus diameter gives a concrete finite shell depth with no geometric
assumption left to the consumer. -/
theorem log_patternEliminatedWeight_eq_reference_shells (n : ℕ) (β : ℝ) {r R : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (hR : 0≤R) (K : Finset (CoTreeLink n))
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (v : Field n) :
    Real.log (patternEliminatedWeight n β hr hrπ (markedGoodRegion n K) v)=
      generatedReferenceLog n β hr hrπ K e R v+
        ∑i : CoTreeLink n×Fin (n+3),generatedNormalizerShell n β hr hrπ K e i.1 R i.2.val v := by
  rw [log_patternEliminatedWeight_supported_sum n β hr hrπ K e R (n+3) (coTree_shell_cover n hR) v]
  unfold generatedReferenceLog
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j hj
  exact (Fin.sum_univ_eq_sum_range (fun m => generatedNormalizerShell n β hr hrπ K e j R m v) (n+3)).symm

/-- All strong reference terms are invariant as a pair on an unsplit bad
union and unsplit marked patches. No smallness of these terms is required. -/
theorem generatedReferenceLog_replica_swap (n : ℕ) (β : ℝ) {r R : ℝ} (hr : 0<r)
    (hrπ : r<Real.pi) (hR : 0≤R) (K S : Finset (CoTreeLink n))
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (p : Field n×Field n)
    (hbad : ∀k∈replicaBad n r p,coTreeBall (R+4) k⊆S ∨ Disjoint (coTreeBall (R+4) k) S)
    (hmarked : ∀k∈K,coTreeBall (R+2) k⊆S ∨ Disjoint (coTreeBall (R+2) k) S) :
    generatedReferenceLog n β hr hrπ K e R (replicaSwap S p).1+
      generatedReferenceLog n β hr hrπ K e R (replicaSwap S p).2=
      generatedReferenceLog n β hr hrπ K e R p.1+generatedReferenceLog n β hr hrπ K e R p.2 := by
  have hnear := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun j _ => generatedNearAnchor_replica_swap n β hr hrπ hR K S e j p hbad hmarked)
  have href := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun j _ => generatedReferenceTerm_replica_swap n hr hrπ hR K S j p hbad hmarked)
  have hlarge := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun q _ => generatedLargePlaquette_replica_swap n β r hR S q p hbad)
  simp only [Finset.sum_add_distrib] at hnear href hlarge
  unfold generatedReferenceLog
  linarith

/-- The full selected Wilson density is exchange invariant. Unselected
shells cancel by the exact activation identity; their supports need not be cut. -/
theorem generated_selected_density_swap (n : ℕ) {β : ℝ}
    (hβ : thermalCouplingThreshold thermalReconstructionAmplitude≤β)
    (hr : 0<thermalRadius thermalReconstructionAmplitude β)
    (hrπ : thermalRadius thermalReconstructionAmplitude β<Real.pi)
    (K S : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (a : (CoTreeLink n×Fin (n+3)) → Bool) (p : Field n×Field n)
    (hbad : ∀k∈replicaBad n (thermalRadius thermalReconstructionAmplitude β) p,
      coTreeBall (thermalProtectionScale+4) k⊆S ∨ Disjoint (coTreeBall (thermalProtectionScale+4) k) S)
    (hmarked : ∀k∈K,coTreeBall (thermalProtectionScale+2) k⊆S ∨
      Disjoint (coTreeBall (thermalProtectionScale+2) k) S)
    (hshell : ∀i,a i=true → coTreeBall (thermalProtectionScale+(i.2.val:ℝ)+3) i.1⊆S ∨
      Disjoint (coTreeBall (thermalProtectionScale+(i.2.val:ℝ)+3) i.1) S) :
    let W := patternEliminatedWeight n β hr hrπ (markedGoodRegion n K)
    let φ := fun (i : CoTreeLink n×Fin (n+3)) =>
      generatedNormalizerShell n β hr hrπ K e i.1 thermalProtectionScale i.2.val
    let c := fun (i : CoTreeLink n×Fin (n+3)) => thermalShellBound i.2.val
    W (replicaSwap S p).1*W (replicaSwap S p).2*
      activationWeight (fun i => factorActivation (pairRemainder φ c i (replicaSwap S p))) a=
      W p.1*W p.2*activationWeight (fun i => factorActivation (pairRemainder φ c i p)) a := by
  intro W φ c
  have hb (i : CoTreeLink n × Fin (n+3)) (v : Field n) : |φ i v| ≤ c i := by
    have h := generatedNormalizerShell_bound n (A := thermalReconstructionAmplitude)
      thermalReconstructionAmplitude_pos hβ hr hrπ K e i.1 thermalProtectionScale i.2.val v
    exact h
  have heq := density_pair_activation_congr W
    (generatedReferenceLog n β hr hrπ K e thermalProtectionScale)
    (patternEliminatedWeight_pos n β hr hrπ (markedGoodRegion n K)) φ c hb
    (log_patternEliminatedWeight_eq_reference_shells n β hr hrπ thermalProtectionScale_pos.le K e)
    a (replicaSwap S p) p
  refine heq ?_ ?_
  · exact generatedReferenceLog_replica_swap n β hr hrπ thermalProtectionScale_pos.le K S e p hbad hmarked
  · intro i hi
    apply replica_sum_swap _ (hshell i hi) p
    have h := generatedNormalizerShell_local n β hr hrπ K e i.1 thermalProtectionScale_pos.le i.2.val
    have hradius : thermalProtectionScale + ((i.2.val + 1 : ℕ) : ℝ) + 2 =
        thermalProtectionScale + (i.2.val : ℝ) + 3 := by push_cast; ring
    rw [hradius] at h
    exact h
open StrongCouplingCrossing WilsonDyadicGeometry WilsonPatchGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonSmallField
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonLocalResponse
open Mettapedia.ProbabilityTheory.FiniteWitnesses Mettapedia.Combinatorics.PolymerGas

/-- Actual labels of protected bad coordinates and finite normalizer shells. -/
abbrev ReconstructionLabel (n : ℕ) := CoTreeLink n⊕(CoTreeLink n×Fin (n+3))
def reconstructionSupport (n : ℕ) : ReconstructionLabel n → Finset (CoTreeLink n)
  | .inl j => coTreeBall (thermalProtectionScale+4) j
  | .inr (j,m) => coTreeBall (thermalProtectionScale+(m.val:ℝ)+3) j
def reconstructionDiameter (n : ℕ) : ReconstructionLabel n → ℝ
  | .inl _ => 2*(thermalProtectionScale+4)
  | .inr (_,m) => 2*(thermalProtectionScale+(m.val:ℝ)+3)
def reconstructionActivity (n : ℕ) : ReconstructionLabel n → ℝ
  | .inl _ => thermalBadActivity
  | .inr (_,m) => thermalShellActivity m.val

lemma reconstructionActivity_nonneg (n : ℕ) (i : ReconstructionLabel n) : 0≤reconstructionActivity n i := by
  cases i <;> exact Real.sqrt_nonneg _
lemma reconstructionSupport_nonempty (n : ℕ) (i : ReconstructionLabel n) : (reconstructionSupport n i).Nonempty := by
  cases i with
  | inl j => exact ⟨j,coTreeBall_self (by linarith [thermalProtectionScale_pos]) j⟩
  | inr i => exact ⟨i.1,coTreeBall_self (by have := thermalProtectionScale_pos;positivity) i.1⟩
lemma coTreeBall_dist_le {n : ℕ} {t : ℝ} (j : CoTreeLink n) {x y : CoTreeLink n}
    (hx : x∈coTreeBall t j) (hy : y∈coTreeBall t j) : dist x.val.val y.val.val≤2*t := by
  have h := dist_triangle x.val.val j.val.val y.val.val
  rw [dist_comm x.val.val j.val.val] at h
  have h1 := (Finset.mem_filter.mp hx).2
  have h2 := (Finset.mem_filter.mp hy).2
  linarith
lemma reconstructionSupport_dist_le (n : ℕ) (i : ReconstructionLabel n) {x y : CoTreeLink n}
    (hx : x∈reconstructionSupport n i) (hy : y∈reconstructionSupport n i) :
    dist x.val.val y.val.val≤reconstructionDiameter n i := by
  cases i with
  | inl j => exact coTreeBall_dist_le j hx hy
  | inr i => exact coTreeBall_dist_le i.1 hx hy

/-- The actual label family has a complete weighted support-incidence norm
at most 1/8, independently of volume. -/
theorem reconstruction_support_row_le (n : ℕ) (x : CoTreeLink n) :
    (∑i : ReconstructionLabel n,if x∈reconstructionSupport n i then
      (Real.exp (reconstructionRate*reconstructionDiameter n i)*reconstructionActivity n i)*
        ((reconstructionSupport n i).card:ℝ) else 0)≤1/8 := by
  have hb := thermal_bad_support_row_le n x
  have hs := thermal_shell_support_row_le n x (n+3)
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  dsimp only [reconstructionSupport,reconstructionDiameter,reconstructionActivity]
  have he : (∑j : CoTreeLink n,∑m : Fin (n+3),if x∈coTreeBall (thermalProtectionScale+(m.val:ℝ)+3) j then
      (Real.exp (reconstructionRate*(2*(thermalProtectionScale+(m.val:ℝ)+3)))*thermalShellActivity m.val)*
        ((coTreeBall (thermalProtectionScale+(m.val:ℝ)+3) j).card:ℝ) else 0)=
    ∑m∈Finset.range (n+3),∑j : CoTreeLink n,if x∈coTreeBall (thermalProtectionScale+(m:ℝ)+3) j then
      ((coTreeBall (thermalProtectionScale+(m:ℝ)+3) j).card:ℝ)*
        Real.exp (reconstructionRate*(2*(thermalProtectionScale+(m:ℝ)+3)))*thermalShellActivity m else 0 := by
    rw [Finset.sum_comm]
    rw [←Fin.sum_univ_eq_sum_range (fun m => ∑j : CoTreeLink n,
      if x∈coTreeBall (thermalProtectionScale+(m:ℝ)+3) j then
      ((coTreeBall (thermalProtectionScale+(m:ℝ)+3) j).card:ℝ)*
        Real.exp (reconstructionRate*(2*(thermalProtectionScale+(m:ℝ)+3)))*thermalShellActivity m else 0) (n+3)]
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> ring
  change (∑j : CoTreeLink n,if x∈coTreeBall (thermalProtectionScale+4) j then
    (Real.exp (reconstructionRate*(2*(thermalProtectionScale+4)))*thermalBadActivity)*
      ((coTreeBall (thermalProtectionScale+4) j).card:ℝ) else 0)+_≤_
  rw [he]
  have he' : (∑j : CoTreeLink n,if x∈coTreeBall (thermalProtectionScale+4) j then
      (Real.exp (reconstructionRate*(2*(thermalProtectionScale+4)))*thermalBadActivity)*
        ((coTreeBall (thermalProtectionScale+4) j).card:ℝ) else 0)=
    (∑j : CoTreeLink n,if x∈coTreeBall (thermalProtectionScale+4) j then
      ((coTreeBall (thermalProtectionScale+4) j).card:ℝ)*
        Real.exp (reconstructionRate*(2*(thermalProtectionScale+4)))*thermalBadActivity else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> ring
  rw [he']
  linarith

/-- The short reference terms anchored in a marked plaquette are kept inside
its explicit enlarged endpoint patch. -/
def reconstructionPatch (n : ℕ) (R : ℝ) (p : Plaquette 4 (doubleIndex n)) : Finset (CoTreeLink n) :=
  (coTreePlaquetteSupport p).biUnion (coTreeBall (R+2))
lemma reconstructionPatch_contains (n : ℕ) {R : ℝ} (hR : 0≤R) (p : Plaquette 4 (doubleIndex n)) :
    coTreePlaquetteSupport p⊆reconstructionPatch n R p := by
  intro j hj
  exact Finset.mem_biUnion.mpr ⟨j,hj,coTreeBall_self (by linarith) j⟩
lemma reconstructionPatch_ball_subset (n : ℕ) (R : ℝ) (p : Plaquette 4 (doubleIndex n))
    {j : CoTreeLink n} (hj : j∈coTreePlaquetteSupport p) : coTreeBall (R+2) j⊆reconstructionPatch n R p :=
  fun _ hk => Finset.mem_biUnion.mpr ⟨j,hj,hk⟩
lemma reconstructionPatch_base_dist (n : ℕ) (R : ℝ) (p : Plaquette 4 (doubleIndex n))
    {j : CoTreeLink n} (hj : j∈reconstructionPatch n R p) : dist (linkAt p 0) j.val.val≤R+3 := by
  obtain ⟨k,hk,hkj⟩ := Finset.mem_biUnion.mp hj
  have hk0 : linkAt p 0∈support p := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hd := (dist_le_polymerDiam hk0 (Finset.mem_filter.mp hk).2).trans (diam_support_le p)
  have ht := dist_triangle (linkAt p 0) k.val.val j.val.val
  have h2 := (Finset.mem_filter.mp hkj).2
  linarith
lemma reconstructionPatch_separation (n : ℕ) (R : ℝ) (p q : Plaquette 4 (doubleIndex n))
    {x y : CoTreeLink n} (hx : x∈reconstructionPatch n R p) (hy : y∈reconstructionPatch n R q) :
    WilsonMaxwellBlock.Spatial.separation p q-(2*R+6)≤dist x.val.val y.val.val := by
  have h1 := reconstructionPatch_base_dist n R p hx
  have h2 := reconstructionPatch_base_dist n R q hy
  have h3 := dist_triangle (linkAt p 0) x.val.val (linkAt q 0)
  have h4 := dist_triangle x.val.val y.val.val (linkAt q 0)
  rw [dist_comm y.val.val (linkAt q 0)] at h4
  unfold WilsonMaxwellBlock.Spatial.separation
  linarith

end GeneratedReplicaReconstruction



section OriginalCovarianceReconstruction
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 512
open MeasureTheory Finset
open scoped Classical Topology ENNReal BigOperators

open StrongCouplingCrossing WilsonDyadicGeometry WilsonPatchGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonSmallField
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonLocalResponse
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.FiniteWitnesses
open Mettapedia.ProbabilityTheory.ConditionalMoments Mettapedia.Combinatorics.PolymerGas

abbrev ReconstructionShell (n : ℕ) := CoTreeLink n×Fin (n+3)

/-- Conditional shell activation retains the actual generated normalizer. -/
def generatedShellActivation (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (i : ReconstructionShell n) (z : Field n×Field n) : ℝ :=
  factorActivation (pairRemainder
    (fun j : ReconstructionShell n => generatedNormalizerShell n β hr hrπ K e j.1 thermalProtectionScale j.2.val)
    (fun j : ReconstructionShell n => thermalShellBound j.2.val) i z)

lemma measurable_generatedShellActivation (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (i : ReconstructionShell n) : Measurable (generatedShellActivation n β hr hrπ K e i) := by
  have hm := measurable_generatedNormalizerShell n β hr hrπ K e i.1 thermalProtectionScale i.2.val
  unfold generatedShellActivation factorActivation pairRemainder
  fun_prop

lemma generatedShellActivation_bounds (n : ℕ) {β : ℝ}
    (hβ : thermalCouplingThreshold thermalReconstructionAmplitude≤β)
    (hr : 0<thermalRadius thermalReconstructionAmplitude β)
    (hrπ : thermalRadius thermalReconstructionAmplitude β<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (i : ReconstructionShell n) (z : Field n×Field n) :
    0≤generatedShellActivation n β hr hrπ K e i z ∧
      generatedShellActivation n β hr hrπ K e i z≤1 ∧
      generatedShellActivation n β hr hrπ K e i z≤Real.exp (4*thermalShellBound i.2.val)-1 := by
  let φ := fun j : ReconstructionShell n => generatedNormalizerShell n β hr hrπ K e j.1 thermalProtectionScale j.2.val
  let c := fun j : ReconstructionShell n => thermalShellBound j.2.val
  have hc (j : ReconstructionShell n) (v : Field n) : |φ j v|≤c j :=
    generatedNormalizerShell_bound n thermalReconstructionAmplitude_pos hβ hr hrπ K e j.1 thermalProtectionScale j.2.val v
  exact ⟨factorActivation_nonneg (pairRemainder_nonneg φ c hc i z),
    factorActivation_le_one (pairRemainder_nonneg φ c hc i z),pairActivation_le φ c hc i z⟩

lemma measurable_groupBad (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi) : Measurable (groupBad n r) :=
  measurable_to_countable' (measurableSet_groupBad_event n hrπ)
lemma measurable_replicaBad (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi) : Measurable (replicaBad n r) := by
  have hm := measurable_groupBad n hrπ
  unfold replicaBad
  fun_prop
lemma measurableSet_replicaBad_event (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi) (B : Finset (CoTreeLink n)) :
    MeasurableSet {z : Field n×Field n | replicaBad n r z=B} :=
  (measurable_replicaBad n hrπ) (measurableSet_singleton B)

/-- Active bad coordinates and active shell labels are kept distinct. -/
def reconstructionActive {n : ℕ} (B : Finset (CoTreeLink n)) (a : ReconstructionShell n → Bool) :
    ReconstructionLabel n → Prop
  | .inl j => j∈B
  | .inr i => a i=true

def reconstructionConnection (n : ℕ) (B : Finset (CoTreeLink n)) (a : ReconstructionShell n → Bool)
    (p q : Plaquette 4 (doubleIndex n)) : Prop :=
  ∃x∈reconstructionPatch n thermalProtectionScale p,∃y∈reconstructionPatch n thermalProtectionScale q,
    (selectedSupportGraph (reconstructionSupport n) (reconstructionActive B a)).Reachable x y

def reconstructionCut (n : ℕ) (B : Finset (CoTreeLink n)) (a : ReconstructionShell n → Bool)
    (p : Plaquette 4 (doubleIndex n)) : Finset (CoTreeLink n) :=
  selectedSupportCut (reconstructionSupport n) (reconstructionActive B a) (reconstructionPatch n thermalProtectionScale p)

lemma reconstructionCut_bad (n : ℕ) (B : Finset (CoTreeLink n)) (a : ReconstructionShell n → Bool)
    (p : Plaquette 4 (doubleIndex n)) (j : CoTreeLink n) (hj : j∈B) :
    coTreeBall (thermalProtectionScale+4) j⊆reconstructionCut n B a p ∨
      Disjoint (coTreeBall (thermalProtectionScale+4) j) (reconstructionCut n B a p) :=
  selectedSupportCut_whole (reconstructionSupport n) (reconstructionActive B a)
    (reconstructionPatch n thermalProtectionScale p) (.inl j) hj
lemma reconstructionCut_shell (n : ℕ) (B : Finset (CoTreeLink n)) (a : ReconstructionShell n → Bool)
    (p : Plaquette 4 (doubleIndex n)) (i : ReconstructionShell n) (hi : a i=true) :
    coTreeBall (thermalProtectionScale+(i.2.val:ℝ)+3) i.1⊆reconstructionCut n B a p ∨
      Disjoint (coTreeBall (thermalProtectionScale+(i.2.val:ℝ)+3) i.1) (reconstructionCut n B a p) :=
  selectedSupportCut_whole (reconstructionSupport n) (reconstructionActive B a)
    (reconstructionPatch n thermalProtectionScale p) (.inr i) hi
lemma reconstructionCut_source (n : ℕ) (B : Finset (CoTreeLink n)) (a : ReconstructionShell n → Bool)
    (p : Plaquette 4 (doubleIndex n)) :
    reconstructionPatch n thermalProtectionScale p⊆reconstructionCut n B a p := subset_selectedSupportCut _ _ _
lemma reconstructionCut_target (n : ℕ) (B : Finset (CoTreeLink n)) (a : ReconstructionShell n → Bool)
    (p q : Plaquette 4 (doubleIndex n)) (hno : ¬reconstructionConnection n B a p q) :
    Disjoint (reconstructionPatch n thermalProtectionScale q) (reconstructionCut n B a p) :=
  selectedSupportCut_separates _ _ _ _ hno
lemma reconstructionCut_marked (n : ℕ) (B : Finset (CoTreeLink n)) (a : ReconstructionShell n → Bool)
    (p q : Plaquette 4 (doubleIndex n)) (hno : ¬reconstructionConnection n B a p q)
    (j : CoTreeLink n) (hj : j∈coTreePlaquetteSupport p∪coTreePlaquetteSupport q) :
    coTreeBall (thermalProtectionScale+2) j⊆reconstructionCut n B a p ∨
      Disjoint (coTreeBall (thermalProtectionScale+2) j) (reconstructionCut n B a p) := by
  rcases Finset.mem_union.mp hj with h|h
  · exact Or.inl ((reconstructionPatch_ball_subset n _ p h).trans (reconstructionCut_source n B a p))
  · exact Or.inr ((reconstructionCut_target n B a p q hno).mono_left (reconstructionPatch_ball_subset n _ q h))

lemma integrable_generated_selected_pair (n : ℕ) {β : ℝ}
    (hβ : thermalCouplingThreshold thermalReconstructionAmplitude≤β)
    (hr : 0<thermalRadius thermalReconstructionAmplitude β)
    (hrπ : thermalRadius thermalReconstructionAmplitude β<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (a : ReconstructionShell n → Bool) (F : C(Field n×Field n,ℝ)) :
    Integrable (fun z => F z*(patternEliminatedWeight n β hr hrπ (markedGoodRegion n K) z.1*
      patternEliminatedWeight n β hr hrπ (markedGoodRegion n K) z.2*
      activationWeight (fun i => generatedShellActivation n β hr hrπ K e i z) a))
      ((volume : Measure (Field n)).prod volume) := by
  let W := patternEliminatedWeight n β hr hrπ (markedGoodRegion n K)
  let w := fun z : Field n×Field n => activationWeight (fun i => generatedShellActivation n β hr hrπ K e i z) a
  have hmW := measurable_patternEliminatedWeight n β hr hrπ (markedGoodRegion n K)
  have hmw := measurable_activationWeight _ (measurable_generatedShellActivation n β hr hrπ K e) a
  have hb (z : Field n×Field n) : ‖w z‖≤1 := by
    have hn := activationWeight_nonneg (fun i => (generatedShellActivation_bounds n hβ hr hrπ K e i z).1)
      (fun i => (generatedShellActivation_bounds n hβ hr hrπ K e i z).2.1) a
    have hu := activationWeight_le_one (fun i => (generatedShellActivation_bounds n hβ hr hrπ K e i z).1)
      (fun i => (generatedShellActivation_bounds n hβ hr hrπ K e i z).2.1) a
    simpa only [w,Real.norm_eq_abs,abs_of_nonneg hn] using hu
  have hNW (z : Field n×Field n) : ‖W z.1*W z.2*w z‖≤‖reducedWeight n β 1‖^2 := by
    rw [norm_mul,norm_mul]
    have h := mul_le_mul (norm_patternEliminatedWeight_le n β hr hrπ (markedGoodRegion n K) z.1)
      (norm_patternEliminatedWeight_le n β hr hrπ (markedGoodRegion n K) z.2) (norm_nonneg _) (norm_nonneg _)
    calc
      _ ≤(‖reducedWeight n β 1‖*‖reducedWeight n β 1‖)*1 := mul_le_mul h (hb z) (norm_nonneg _) (mul_self_nonneg _)
      _ =_ := by ring
  exact (IntegralKernel.integrable_continuous_fun _ F.continuous).mul_bdd
    (((hmW.comp measurable_fst).mul (hmW.comp measurable_snd)).mul hmw).aestronglyMeasurable
    (ae_of_all _ hNW)

/-- On a fixed union of bad coordinates and a disconnected label pattern,
the complete selected replica numerator cancels against product Haar. -/
theorem generated_disconnected_pair_integral (n : ℕ) {β : ℝ}
    (hβ : thermalCouplingThreshold thermalReconstructionAmplitude≤β)
    (hr : 0<thermalRadius thermalReconstructionAmplitude β)
    (hrπ : thermalRadius thermalReconstructionAmplitude β<Real.pi)
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (B : Finset (CoTreeLink n)) (a : ReconstructionShell n → Bool)
    (p q : Plaquette 4 (doubleIndex n)) (hno : ¬reconstructionConnection n B a p q) :
    let K := coTreePlaquetteSupport p∪coTreePlaquetteSupport q
    let W := patternEliminatedWeight n β hr hrπ (markedGoodRegion n K)
    (∫z in {z : Field n×Field n | replicaBad n (thermalRadius thermalReconstructionAmplitude β) z=B},
      (reducedPlaquette n β p z.1-reducedPlaquette n β p z.2)*
      (reducedPlaquette n β q z.1-reducedPlaquette n β q z.2)*
      (W z.1*W z.2*activationWeight (fun i => generatedShellActivation n β hr hrπ K e i z) a)
      ∂(volume : Measure (Field n)).prod volume)=0 := by
  dsimp only
  let S := reconstructionCut n B a p
  let K := coTreePlaquetteSupport p∪coTreePlaquetteSupport q
  have hP : coTreePlaquetteSupport p⊆S :=
    (reconstructionPatch_contains n thermalProtectionScale_pos.le p).trans (reconstructionCut_source n B a p)
  have hQ : Disjoint (coTreePlaquetteSupport q) S :=
    (reconstructionCut_target n B a p q hno).mono_left (reconstructionPatch_contains n thermalProtectionScale_pos.le q)
  apply replica_event_cancellation (volume : Measure SU2) S (coTreePlaquetteSupport p) (coTreePlaquetteSupport q)
    (reducedPlaquette n β p) (reducedPlaquette n β q) (reducedPlaquette_local n β p) (reducedPlaquette_local n β q)
    hP hQ _ (measurableSet_replicaBad_event n hrπ.le B)
  · intro z
    simp only [Set.mem_ofPred_eq,replicaBad_swap]
  · intro z hz
    apply generated_selected_density_swap n hβ hr hrπ K S e a z
    · intro j hj
      rw [show replicaBad n (thermalRadius thermalReconstructionAmplitude β) z=B from hz] at hj
      exact reconstructionCut_bad n B a p j hj
    · exact reconstructionCut_marked n B a p q hno
    · exact reconstructionCut_shell n B a p
  · let F : C(Field n×Field n,ℝ) := ⟨fun z =>
        (reducedPlaquette n β p z.1-reducedPlaquette n β p z.2)*
        (reducedPlaquette n β q z.1-reducedPlaquette n β q z.2),by fun_prop⟩
    exact (integrable_generated_selected_pair n hβ hr hrπ K e a F).integrableOn
open Mettapedia.Combinatorics.PolymerGas

lemma card_coTreePlaquetteSupport_le {n : ℕ} (p : Plaquette 4 (doubleIndex n)) :
    (coTreePlaquetteSupport p).card≤4 := by
  let e : CoTreeLink n ↪ Link 4 (doubleIndex n) :=
    ⟨fun k => k.val.val,fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  have hs : (coTreePlaquetteSupport p).map e⊆support p := by
    intro k hk
    obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hk
    exact (Finset.mem_filter.mp hl).2
  have h := (Finset.card_le_card hs).trans (card_support_le p)
  simpa only [Finset.card_map] using h

lemma reconstructionPatch_card_le (n : ℕ) (R : ℝ) (p : Plaquette 4 (doubleIndex n)) :
    (reconstructionPatch n R p).card≤4*ballCardBound (R+2) := by
  apply Finset.card_biUnion_le.trans
  calc
    (∑j∈coTreePlaquetteSupport p,(coTreeBall (R+2) j).card)≤∑_j∈coTreePlaquetteSupport p,ballCardBound (R+2) :=
      Finset.sum_le_sum (fun j _ => card_coTreeBall_bound _ j)
    _ =(coTreePlaquetteSupport p).card*ballCardBound (R+2) := by simp
    _ ≤_ := Nat.mul_le_mul_right _ (card_coTreePlaquetteSupport_le p)

lemma reconstructionPatch_disjoint_of_separation (n : ℕ) (R : ℝ) (p q : Plaquette 4 (doubleIndex n))
    (hsep : 2*R+6<WilsonMaxwellBlock.Spatial.separation p q) :
    Disjoint (reconstructionPatch n R p) (reconstructionPatch n R q) := by
  apply Finset.disjoint_left.mpr
  intro j hjp hjq
  have h := reconstructionPatch_separation n R p q hjp hjq
  rw [dist_self] at h
  linarith


/-- The original normalized plaquette fourth moment survives rooted gauge
reduction, with its thermal normalization unchanged. -/
theorem reducedPlaquette_fourth_moment_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (p : Plaquette 4 (doubleIndex n)) :
    (∫v,(reducedPlaquette n β p v)^4 ∂reducedLaw n β 1)≤energySquareBudget^2 := by
  have he := integral_conditional_invariant n β 1 ((β • SU2WilsonAssembly.ScaleTwo.plaquetteAction p)^4)
    (fun g U => by simp only [ContinuousMap.pow_apply,ContinuousMap.smul_apply,smul_eq_mul,plaquetteAction_gauge])
  have h := conditional_scaled_plaquette_moment_le n hβ 4 p
  rw [energySquareBudget_sq]
  simpa only [ContinuousMap.pow_apply,ContinuousMap.smul_apply,smul_eq_mul,reducedPlaquette,
    restrictMark,ContinuousMap.coe_mk,show (Nat.factorial 4 : ℝ)=24 by norm_num] using he ▸ h

/-- The actual generated law retains each marked fourth moment exactly. -/
theorem generatedPlaquette_fourth_moment_le (n : ℕ) {β : ℝ} (hβ : 0<β) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (K : Finset (CoTreeLink n))
    (p : Plaquette 4 (doubleIndex n)) (hp : coTreePlaquetteSupport p⊆K) :
    (∫v,(reducedPlaquette n β p v)^4 ∂patternEliminatedLaw n β hr hrπ (markedGoodRegion n K))≤
      energySquareBudget^2 := by
  have he := integral_patternEliminatedLaw n β hr hrπ (markedGoodRegion n K) (markedGoodRegion_disjoint n K)
    ((reducedPlaquette n β p)^4) (fun B v w hvw => by
      simp only [ContinuousMap.pow_apply]
      rw [(reducedPlaquette_local n β p).mono (hp.trans (subset_markedGoodRegion_compl n K B)) v w hvw])
  simpa only [ContinuousMap.pow_apply] using he.trans_le (reducedPlaquette_fourth_moment_le n hβ p)

/-- The physical replica numerator, with both means retained by subtraction. -/
def replicaPlaquetteMark (n : ℕ) (β : ℝ) (p q : Plaquette 4 (doubleIndex n)) : C(Field n×Field n,ℝ) :=
  ⟨fun z => (reducedPlaquette n β p z.1-reducedPlaquette n β p z.2)*
    (reducedPlaquette n β q z.1-reducedPlaquette n β q z.2),by fun_prop⟩

/-- The auxiliary labels extend two replicas of the exact generated Wilson
law. Their field marginal is proved below. -/
def reconstructionLaw (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) :
    Measure ((Field n×Field n)×(ReconstructionShell n → Bool)) :=
  let μ := patternEliminatedLaw n β hr hrπ (markedGoodRegion n K)
  activationLaw (μ.prod μ) (generatedShellActivation n β hr hrπ K e)

lemma reconstructionLaw_probability (n : ℕ) {β : ℝ}
    (hβ : thermalCouplingThreshold thermalReconstructionAmplitude≤β)
    (hr : 0<thermalRadius thermalReconstructionAmplitude β)
    (hrπ : thermalRadius thermalReconstructionAmplitude β<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) :
    IsProbabilityMeasure (reconstructionLaw n β hr hrπ K e) := by
  have := patternEliminatedLaw_probability n β hr hrπ (markedGoodRegion n K)
  exact activationLaw_probability _ _ (measurable_generatedShellActivation n β hr hrπ K e)
    (fun i z => (generatedShellActivation_bounds n hβ hr hrπ K e i z).1)
    (fun i z => (generatedShellActivation_bounds n hβ hr hrπ K e i z).2.1)

/-- Every continuous observable of the generated replica field keeps its exact
expectation after auxiliary labels are introduced. -/
theorem integral_reconstructionLaw_fst (n : ℕ) {β : ℝ}
    (hβ : thermalCouplingThreshold thermalReconstructionAmplitude≤β)
    (hr : 0<thermalRadius thermalReconstructionAmplitude β)
    (hrπ : thermalRadius thermalReconstructionAmplitude β<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (F : C(Field n×Field n,ℝ)) :
    (∫z,F z.1 ∂reconstructionLaw n β hr hrπ K e)=
      ∫z,F z ∂(patternEliminatedLaw n β hr hrπ (markedGoodRegion n K)).prod
        (patternEliminatedLaw n β hr hrπ (markedGoodRegion n K)) := by
  have := patternEliminatedLaw_probability n β hr hrπ (markedGoodRegion n K)
  exact integral_finiteWeightedExtension_fst _ _
    (measurable_activationWeight _ (measurable_generatedShellActivation n β hr hrπ K e))
    (fun z a => activationWeight_nonneg (fun i => (generatedShellActivation_bounds n hβ hr hrπ K e i z).1)
      (fun i => (generatedShellActivation_bounds n hβ hr hrπ K e i z).2.1) a)
    (fun z => sum_activationWeight _) F (IntegralKernel.integrable_continuous_fun _ F.continuous)

/-- A uniform physical second-moment bound under the joint reconstruction law.
It comes from original plaquette moments, not a supremum over the volume. -/
theorem reconstructionLaw_mark_second_moment_le (n : ℕ) {β : ℝ}
    (hβ : thermalCouplingThreshold thermalReconstructionAmplitude≤β)
    (hr : 0<thermalRadius thermalReconstructionAmplitude β)
    (hrπ : thermalRadius thermalReconstructionAmplitude β<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (p q : Plaquette 4 (doubleIndex n)) (hp : coTreePlaquetteSupport p⊆K) (hq : coTreePlaquetteSupport q⊆K) :
    (∫z,(replicaPlaquetteMark n β p q z.1)^2 ∂reconstructionLaw n β hr hrπ K e)≤(4*energySquareBudget)^2 := by
  have := patternEliminatedLaw_probability n β hr hrπ (markedGoodRegion n K)
  have hb0 : 0<β := couplingThreshold_pos.trans_le ((le_max_left _ _).trans hβ)
  have he := integral_reconstructionLaw_fst n hβ hr hrπ K e ((replicaPlaquetteMark n β p q)^2)
  simp only [ContinuousMap.pow_apply] at he
  rw [he]
  have hm (p : Plaquette 4 (doubleIndex n)) := IntegralKernel.integrable_continuous_fun
    (patternEliminatedLaw n β hr hrπ (markedGoodRegion n K)) ((reducedPlaquette n β p)^4).continuous
  have h := replica_product_second_moment_le (patternEliminatedLaw n β hr hrπ (markedGoodRegion n K))
    (reducedPlaquette n β p) (reducedPlaquette n β q) (hm p) (hm q)
    (IntegralKernel.integrable_continuous_fun _ ((replicaPlaquetteMark n β p q)^2).continuous)
    (generatedPlaquette_fourth_moment_le n hb0 hr hrπ K p hp)
    (generatedPlaquette_fourth_moment_le n hb0 hr hrπ K q hq)
  exact h.trans_eq (by ring)

lemma generated_replica_bad_tail_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (hr : 0<thermalRadius thermalReconstructionAmplitude β)
    (hrπ : thermalRadius thermalReconstructionAmplitude β<Real.pi)
    (K S : Finset (CoTreeLink n)) :
    ((patternEliminatedLaw n β hr hrπ (markedGoodRegion n K)).prod
      (patternEliminatedLaw n β hr hrπ (markedGoodRegion n K))).real
      {z | S⊆replicaBad n (thermalRadius thermalReconstructionAmplitude β) z}≤
        (2*Real.exp (-(jointLogSourceScale*thermalReconstructionAmplitude-256*Real.log 2097152)))^S.card := by
  have := patternEliminatedLaw_probability n β hr hrπ (markedGoodRegion n K)
  apply replica_union_tail_le _ _ (Real.exp_nonneg _)
  intro T
  rw [measureReal_def,patternEliminatedLaw_bad_event n β hr hrπ _ (markedGoodRegion_disjoint n K)]
  have h := reduced_thermal_bad_tail_le n thermalReconstructionAmplitude_pos hβ T
  rw [mul_comm _ (T.card:ℝ),Real.exp_nat_mul] at h
  exact h


/-- Connection is an event of the actual replica field and its finite shell
labels; it retains the complete physical bad union. -/
def reconstructionConnectedEvent (n : ℕ) (r : ℝ) (p q : Plaquette 4 (doubleIndex n)) :
    Set ((Field n×Field n)×(ReconstructionShell n → Bool)) :=
  {z | reconstructionConnection n (replicaBad n r z.1) z.2 p q}
lemma measurableSet_reconstructionConnectedEvent (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi)
    (p q : Plaquette 4 (doubleIndex n)) : MeasurableSet (reconstructionConnectedEvent n r p q) := by
  let D := {z : Finset (CoTreeLink n)×(ReconstructionShell n → Bool) | reconstructionConnection n z.1 z.2 p q}
  change MeasurableSet ((fun z : (Field n×Field n)×(ReconstructionShell n → Bool) => (replicaBad n r z.1,z.2)) ⁻¹' D)
  apply MeasurableSet.preimage (Set.toFinite D).measurableSet
  exact ((measurable_replicaBad n hrπ).comp measurable_fst).prodMk measurable_snd

lemma measurableSet_reconstructionDisconnected_fiber (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi)
    (a : ReconstructionShell n → Bool) (p q : Plaquette 4 (doubleIndex n)) :
    MeasurableSet {z : Field n×Field n | ¬reconstructionConnection n (replicaBad n r z) a p q} :=
  (measurable_replicaBad n hrπ) (Set.toFinite {B : Finset (CoTreeLink n) | ¬reconstructionConnection n B a p q}).measurableSet

/-- Sum the exact cancellation over all unions of bad coordinates. The event
is neither conditioned to be small nor split into independent bad sites. -/
theorem generated_disconnected_selected_integral (n : ℕ) {β : ℝ}
    (hβ : thermalCouplingThreshold thermalReconstructionAmplitude≤β)
    (hr : 0<thermalRadius thermalReconstructionAmplitude β)
    (hrπ : thermalRadius thermalReconstructionAmplitude β<Real.pi)
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (a : ReconstructionShell n → Bool) (p q : Plaquette 4 (doubleIndex n)) :
    let K := coTreePlaquetteSupport p∪coTreePlaquetteSupport q
    let W := patternEliminatedWeight n β hr hrπ (markedGoodRegion n K)
    (∫z in {z : Field n×Field n | ¬reconstructionConnection n (replicaBad n (thermalRadius thermalReconstructionAmplitude β) z) a p q},
      replicaPlaquetteMark n β p q z*(W z.1*W z.2*
        activationWeight (fun i => generatedShellActivation n β hr hrπ K e i z) a)
      ∂(volume : Measure (Field n)).prod volume)=0 := by
  dsimp only
  let K := coTreePlaquetteSupport p∪coTreePlaquetteSupport q
  let W := patternEliminatedWeight n β hr hrπ (markedGoodRegion n K)
  let H := fun z : Field n×Field n => replicaPlaquetteMark n β p q z*(W z.1*W z.2*
    activationWeight (fun i => generatedShellActivation n β hr hrπ K e i z) a)
  let D := {z : Field n×Field n | ¬reconstructionConnection n (replicaBad n (thermalRadius thermalReconstructionAmplitude β) z) a p q}
  have hD := measurableSet_reconstructionDisconnected_fiber n hrπ.le a p q
  have hi := integrable_generated_selected_pair n hβ hr hrπ K e a (replicaPlaquetteMark n β p q)
  change (∫z in D,H z ∂(volume : Measure (Field n)).prod volume)=0
  rw [←integral_indicator hD,setIntegral_finite_fibers
    (replicaBad n (thermalRadius thermalReconstructionAmplitude β)) (measurableSet_replicaBad_event n hrπ.le)
    (hi.indicator hD)]
  apply Finset.sum_eq_zero
  intro B hB
  by_cases hno : ¬reconstructionConnection n B a p q
  · calc
      _ =∫z in {z : Field n×Field n | replicaBad n (thermalRadius thermalReconstructionAmplitude β) z=B},
          H z ∂(volume : Measure (Field n)).prod volume := by
        apply setIntegral_congr_fun (measurableSet_replicaBad_event n hrπ.le B)
        intro z hz
        apply Set.indicator_of_mem
        change ¬reconstructionConnection n (replicaBad n (thermalRadius thermalReconstructionAmplitude β) z) a p q
        rw [show replicaBad n (thermalRadius thermalReconstructionAmplitude β) z=B from hz]
        exact hno
      _ =0 := generated_disconnected_pair_integral n hβ hr hrπ e B a p q hno
  · apply setIntegral_eq_zero_of_forall_eq_zero
    intro z hz
    apply Set.indicator_of_notMem
    change ¬¬reconstructionConnection n (replicaBad n (thermalRadius thermalReconstructionAmplitude β) z) a p q
    rw [show replicaBad n (thermalRadius thermalReconstructionAmplitude β) z=B from hz]
    exact hno

/-- The exact generated replica law has zero disconnected contribution for
each finite shell-label pattern, including both normalizers. -/
theorem generated_disconnected_label_integral (n : ℕ) {β : ℝ}
    (hβ : thermalCouplingThreshold thermalReconstructionAmplitude≤β)
    (hr : 0<thermalRadius thermalReconstructionAmplitude β)
    (hrπ : thermalRadius thermalReconstructionAmplitude β<Real.pi)
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (a : ReconstructionShell n → Bool) (p q : Plaquette 4 (doubleIndex n)) :
    let K := coTreePlaquetteSupport p∪coTreePlaquetteSupport q
    let μ := patternEliminatedLaw n β hr hrπ (markedGoodRegion n K)
    (∫z in {z : Field n×Field n | ¬reconstructionConnection n (replicaBad n (thermalRadius thermalReconstructionAmplitude β) z) a p q},
      activationWeight (fun i => generatedShellActivation n β hr hrπ K e i z) a*replicaPlaquetteMark n β p q z
      ∂μ.prod μ)=0 := by
  dsimp only
  let K := coTreePlaquetteSupport p∪coTreePlaquetteSupport q
  let W := patternEliminatedWeight n β hr hrπ (markedGoodRegion n K)
  have hW := measurable_patternEliminatedWeight n β hr hrπ (markedGoodRegion n K)
  have hWpos := patternEliminatedWeight_pos n β hr hrπ (markedGoodRegion n K)
  have hWi : Integrable W volume := by
    simpa only [ContinuousMap.one_apply,mul_one] using
      integrable_patternEliminatedWeight_mul n β hr hrπ (markedGoodRegion n K) (1:C(Field n,ℝ))
  rw [patternEliminatedLaw,setIntegral_prod_tilted_log volume volume W W hW hW hWpos hWpos hWi hWi
    _ _ (measurableSet_reconstructionDisconnected_fiber n hrπ.le a p q)]
  have he := generated_disconnected_selected_integral n hβ hr hrπ e a p q
  have he' : (∫z in {z : Field n×Field n | ¬reconstructionConnection n (replicaBad n (thermalRadius thermalReconstructionAmplitude β) z) a p q},
      W z.1*W z.2*(activationWeight (fun i => generatedShellActivation n β hr hrπ K e i z) a*replicaPlaquetteMark n β p q z)
      ∂(volume : Measure (Field n)).prod volume)=0 := by
    convert he using 1
    congr 1
    funext z
    ring
  rw [he',zero_div]

/-- Disconnected replicas contribute exactly zero under the full joint law. -/
theorem reconstructionLaw_disconnected_integral (n : ℕ) {β : ℝ}
    (hβ : thermalCouplingThreshold thermalReconstructionAmplitude≤β)
    (hr : 0<thermalRadius thermalReconstructionAmplitude β)
    (hrπ : thermalRadius thermalReconstructionAmplitude β<Real.pi)
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (p q : Plaquette 4 (doubleIndex n)) :
    let K := coTreePlaquetteSupport p∪coTreePlaquetteSupport q
    (∫z in (reconstructionConnectedEvent n (thermalRadius thermalReconstructionAmplitude β) p q)ᶜ,
      replicaPlaquetteMark n β p q z.1 ∂reconstructionLaw n β hr hrπ K e)=0 := by
  let K := coTreePlaquetteSupport p∪coTreePlaquetteSupport q
  have := patternEliminatedLaw_probability n β hr hrπ (markedGoodRegion n K)
  apply setIntegral_finiteWeightedExtension_fst_eq_zero _ _
    (measurable_activationWeight _ (measurable_generatedShellActivation n β hr hrπ K e))
    (fun z a => activationWeight_nonneg (fun i => (generatedShellActivation_bounds n hβ hr hrπ K e i z).1)
      (fun i => (generatedShellActivation_bounds n hβ hr hrπ K e i z).2.1) a)
    (fun z => sum_activationWeight _) (replicaPlaquetteMark n β p q)
    (IntegralKernel.integrable_continuous_fun _ (replicaPlaquetteMark n β p q).continuous)
    _ (measurableSet_reconstructionConnectedEvent n hrπ.le p q).compl
  intro a
  exact generated_disconnected_label_integral n hβ hr hrπ e a p q

/-- Original covariance is exactly its connected marked-replica contribution.
Both original means and all generated conditional-mean contributions remain. -/
theorem reducedPlaquette_covariance_connected_integral (n : ℕ) {β : ℝ}
    (hβ : thermalCouplingThreshold thermalReconstructionAmplitude≤β)
    (hr : 0<thermalRadius thermalReconstructionAmplitude β)
    (hrπ : thermalRadius thermalReconstructionAmplitude β<Real.pi)
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (p q : Plaquette 4 (doubleIndex n)) :
    let K := coTreePlaquetteSupport p∪coTreePlaquetteSupport q
    _root_.ProbabilityTheory.covariance (reducedPlaquette n β p) (reducedPlaquette n β q) (reducedLaw n β 1)=
      (1/2:ℝ)*∫z in reconstructionConnectedEvent n (thermalRadius thermalReconstructionAmplitude β) p q,
        replicaPlaquetteMark n β p q z.1 ∂reconstructionLaw n β hr hrπ K e := by
  dsimp only
  let K := coTreePlaquetteSupport p∪coTreePlaquetteSupport q
  let μ := patternEliminatedLaw n β hr hrπ (markedGoodRegion n K)
  have := patternEliminatedLaw_probability n β hr hrπ (markedGoodRegion n K)
  have := reconstructionLaw_probability n hβ hr hrπ K e
  rw [←reducedPlaquette_covariance_markedGoodRegion n β hr hrπ K p q Finset.subset_union_left Finset.subset_union_right]
  have hm (J : C(Field n,ℝ)) : MemLp J 2 μ :=
    MemLp.of_bound J.continuous.aestronglyMeasurable ‖J‖ (ae_of_all _ J.norm_coe_le_norm)
  rw [covariance_eq_replica_integral μ (hm _) (hm _)]
  change (1/2:ℝ)*(∫z,replicaPlaquetteMark n β p q z ∂(patternEliminatedLaw n β hr hrπ (markedGoodRegion n K)).prod
    (patternEliminatedLaw n β hr hrπ (markedGoodRegion n K)))=_
  rw [←integral_reconstructionLaw_fst n hβ hr hrπ K e (replicaPlaquetteMark n β p q)]
  congr 1
  let N := replicaPlaquetteMark n β p q
  have hi : Integrable (fun z => N z.1) (reconstructionLaw n β hr hrπ K e) := by
    apply (integrable_const ‖N‖).mono' (N.continuous.measurable.comp measurable_fst).aestronglyMeasurable
    exact ae_of_all _ (fun z => N.norm_coe_le_norm z.1)
  have h := integral_add_compl (measurableSet_reconstructionConnectedEvent n hrπ.le p q) hi
  rw [reconstructionLaw_disconnected_integral n hβ hr hrπ e p q,add_zero] at h
  exact h.symm


lemma reconstructionLaw_mark_memLp (n : ℕ) {β : ℝ}
    (hβ : thermalCouplingThreshold thermalReconstructionAmplitude≤β)
    (hr : 0<thermalRadius thermalReconstructionAmplitude β)
    (hrπ : thermalRadius thermalReconstructionAmplitude β<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (p q : Plaquette 4 (doubleIndex n)) :
    MemLp (fun z => replicaPlaquetteMark n β p q z.1) 2 (reconstructionLaw n β hr hrπ K e) := by
  have := reconstructionLaw_probability n hβ hr hrπ K e
  exact MemLp.of_bound ((replicaPlaquetteMark n β p q).continuous.measurable.comp measurable_fst).aestronglyMeasurable
    ‖replicaPlaquetteMark n β p q‖ (ae_of_all _ (fun z => (replicaPlaquetteMark n β p q).norm_coe_le_norm z.1))

/-- Original physical fourth moments and exact joint tails pay the complete
marked family, including overlapping bad balls and normalizer shells. -/
theorem reconstructionLaw_marked_joint_tail_le (n : ℕ) {β : ℝ}
    (hβ : thermalCouplingThreshold thermalReconstructionAmplitude≤β)
    (hr : 0<thermalRadius thermalReconstructionAmplitude β)
    (hrπ : thermalRadius thermalReconstructionAmplitude β<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (p q : Plaquette 4 (doubleIndex n)) (hp : coTreePlaquetteSupport p⊆K) (hq : coTreePlaquetteSupport q⊆K)
    (S : Finset (ReconstructionLabel n)) :
    ((reconstructionLaw n β hr hrπ K e).withDensity (fun z => ENNReal.ofReal |replicaPlaquetteMark n β p q z.1|)).real
      {z | ∀i∈S,reconstructionActive (replicaBad n (thermalRadius thermalReconstructionAmplitude β) z.1) z.2 i}≤
      (4*energySquareBudget)*(∏i∈S,reconstructionActivity n i) := by
  have := patternEliminatedLaw_probability n β hr hrπ (markedGoodRegion n K)
  have hb0 : 0<β := couplingThreshold_pos.trans_le ((le_max_left _ _).trans hβ)
  let ρ := 2*Real.exp (-(jointLogSourceScale*thermalReconstructionAmplitude-256*Real.log 2097152))
  let b := fun i : ReconstructionShell n => Real.exp (4*thermalShellBound i.2.val)-1
  have hb (i : ReconstructionShell n) : 0≤b i := sub_nonneg.mpr (Real.one_le_exp (by have := thermalShellBound_pos i.2.val;positivity))
  have h := combinedActivation_marked_tail_le
    ((patternEliminatedLaw n β hr hrπ (markedGoodRegion n K)).prod (patternEliminatedLaw n β hr hrπ (markedGoodRegion n K)))
    (replicaBad n (thermalRadius thermalReconstructionAmplitude β)) (measurable_replicaBad n hrπ.le)
    (ρ := ρ) (by dsimp [ρ];positivity) (generated_replica_bad_tail_le n hb0 hr hrπ K)
    (generatedShellActivation n β hr hrπ K e) (measurable_generatedShellActivation n β hr hrπ K e)
    (fun i z => (generatedShellActivation_bounds n hβ hr hrπ K e i z).1)
    (fun i z => (generatedShellActivation_bounds n hβ hr hrπ K e i z).2.1)
    b hb (fun i z => (generatedShellActivation_bounds n hβ hr hrπ K e i z).2.2)
    (reconstructionLaw_mark_memLp n hβ hr hrπ K e p q) (mul_nonneg (by norm_num) energySquareBudget_pos.le)
    (reconstructionLaw_mark_second_moment_le n hβ hr hrπ K e p q hp hq) S
  have hw (i : ReconstructionLabel n) : Real.sqrt (Sum.elim (fun _ : CoTreeLink n => ρ) b i)=reconstructionActivity n i := by
    cases i <;> rfl
  have he : {z : (Field n×Field n)×(ReconstructionShell n → Bool) | ∀i∈S,
      combinedActivation (replicaBad n (thermalRadius thermalReconstructionAmplitude β)) z i}=
      {z | ∀i∈S,reconstructionActive (replicaBad n (thermalRadius thermalReconstructionAmplitude β) z.1) z.2 i} := by
    ext z
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    cases i <;> rfl
  rw [he] at h
  simpa only [hw,reconstructionLaw] using h

/-- Marked connected replicas obey exponential spatial decay under their
actual generated measure. The threshold and rate are independent of volume. -/
theorem reconstructionLaw_marked_connection_le (n : ℕ) {β : ℝ}
    (hβ : thermalCouplingThreshold thermalReconstructionAmplitude≤β)
    (hr : 0<thermalRadius thermalReconstructionAmplitude β)
    (hrπ : thermalRadius thermalReconstructionAmplitude β<Real.pi)
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (p q : Plaquette 4 (doubleIndex n))
    (hfar : 2*thermalProtectionScale+6<WilsonMaxwellBlock.Spatial.separation p q) :
    let K := coTreePlaquetteSupport p∪coTreePlaquetteSupport q
    ((reconstructionLaw n β hr hrπ K e).withDensity (fun z => ENNReal.ofReal |replicaPlaquetteMark n β p q z.1|)).real
      (reconstructionConnectedEvent n (thermalRadius thermalReconstructionAmplitude β) p q)≤
        (4*energySquareBudget/7)*((reconstructionPatch n thermalProtectionScale p).card:ℝ)*
          Real.exp (-reconstructionRate*(WilsonMaxwellBlock.Spatial.separation p q-(2*thermalProtectionScale+6))) := by
  dsimp only
  let K := coTreePlaquetteSupport p∪coTreePlaquetteSupport q
  let μ := reconstructionLaw n β hr hrπ K e
  have := reconstructionLaw_probability n hβ hr hrπ K e
  have hN := reconstructionLaw_mark_memLp n hβ hr hrπ K e p q
  have hi : Integrable (fun z => |replicaPlaquetteMark n β p q z.1|) μ := by
    simpa only [Real.norm_eq_abs] using (hN.integrable (by norm_num)).norm
  have := finite_withDensity_of_nonneg_integrable μ hi (fun z => abs_nonneg _)
  have h := support_patch_connection_le (μ.withDensity (fun z => ENNReal.ofReal |replicaPlaquetteMark n β p q z.1|))
    (reconstructionSupport n) (reconstructionSupport_nonempty n)
    (fun z => reconstructionActive (replicaBad n (thermalRadius thermalReconstructionAmplitude β) z.1) z.2)
    (fun x : CoTreeLink n => x.val.val) (reconstructionDiameter n) (reconstructionActivity n)
    (fun i x hx y hy => reconstructionSupport_dist_le n i hx hy) (reconstructionActivity_nonneg n)
    (δ := reconstructionRate) (M := 4*energySquareBudget) (q := 1/8)
    (s := WilsonMaxwellBlock.Spatial.separation p q-(2*thermalProtectionScale+6))
    reconstructionRate_pos.le (mul_nonneg (by norm_num) energySquareBudget_pos.le) (by norm_num) (by norm_num) (reconstruction_support_row_le n)
    (reconstructionLaw_marked_joint_tail_le n hβ hr hrπ K e p q Finset.subset_union_left Finset.subset_union_right)
    (reconstructionPatch n thermalProtectionScale p) (reconstructionPatch n thermalProtectionScale q)
    (reconstructionPatch_disjoint_of_separation n thermalProtectionScale p q hfar)
    (fun x hx y hy => reconstructionPatch_separation n thermalProtectionScale p q hx hy)
  apply h.trans_eq
  norm_num
  ring

/-- The original covariance is controlled, including its conditional means,
by the connected marked replica estimate. -/
theorem reducedPlaquette_covariance_far_le (n : ℕ) {β : ℝ}
    (hβ : thermalCouplingThreshold thermalReconstructionAmplitude≤β)
    (hr : 0<thermalRadius thermalReconstructionAmplitude β)
    (hrπ : thermalRadius thermalReconstructionAmplitude β<Real.pi)
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (p q : Plaquette 4 (doubleIndex n))
    (hfar : 2*thermalProtectionScale+6<WilsonMaxwellBlock.Spatial.separation p q) :
    |_root_.ProbabilityTheory.covariance (reducedPlaquette n β p) (reducedPlaquette n β q) (reducedLaw n β 1)|≤
      (2*energySquareBudget/7)*((reconstructionPatch n thermalProtectionScale p).card:ℝ)*
        Real.exp (-reconstructionRate*(WilsonMaxwellBlock.Spatial.separation p q-(2*thermalProtectionScale+6))) := by
  let K := coTreePlaquetteSupport p∪coTreePlaquetteSupport q
  let μ := reconstructionLaw n β hr hrπ K e
  let E := reconstructionConnectedEvent n (thermalRadius thermalReconstructionAmplitude β) p q
  have := reconstructionLaw_probability n hβ hr hrπ K e
  have hN := reconstructionLaw_mark_memLp n hβ hr hrπ K e p q
  have hi : Integrable (fun z => |replicaPlaquetteMark n β p q z.1|) μ := by
    simpa only [Real.norm_eq_abs] using (hN.integrable (by norm_num)).norm
  have hE := measurableSet_reconstructionConnectedEvent n hrπ.le p q
  rw [reducedPlaquette_covariance_connected_integral n hβ hr hrπ e p q,abs_mul]
  norm_num only [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have hn : |∫z in E,replicaPlaquetteMark n β p q z.1 ∂μ|≤∫z in E,|replicaPlaquetteMark n β p q z.1| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ.restrict E) (fun z => replicaPlaquetteMark n β p q z.1)
  have he := measureReal_withDensity_of_nonneg μ hi (fun z => abs_nonneg _) E hE
  rw [←he] at hn
  have hc := reconstructionLaw_marked_connection_le n hβ hr hrπ e p q hfar
  exact (mul_le_mul_of_nonneg_left (hn.trans hc) (by norm_num : (0:ℝ)≤1/2)).trans_eq (by ring)



/-- Uniform size budget for an enlarged plaquette endpoint patch. -/
def reconstructionPatchBudget : ℝ := 4*(ballCardBound (thermalProtectionScale+2):ℝ)
/-- A pointwise covariance prefactor includes both contact and connection
contributions, before quantifying over volume or coupling. -/
def originalPlaquetteDecayConstant : ℝ :=
  (16*thermalLinkMoment 2+(2*energySquareBudget/7)*reconstructionPatchBudget)*
    Real.exp (reconstructionRate*(2*thermalProtectionScale+6))
def originalPlaquetteSpatialRate : ℝ := reconstructionRate/2
def originalPlaquetteSpatialConstant : ℝ :=
  originalPlaquetteDecayConstant*(16*exponentialVolumeBound 4 originalPlaquetteSpatialRate)
lemma reconstructionPatchBudget_nonneg : 0≤reconstructionPatchBudget := by unfold reconstructionPatchBudget;positivity
lemma originalPlaquetteDecayConstant_pos : 0<originalPlaquetteDecayConstant := by
  unfold originalPlaquetteDecayConstant
  have := thermalLinkMoment_pos 2
  have := energySquareBudget_pos
  have := reconstructionPatchBudget_nonneg
  positivity
lemma originalPlaquetteSpatialRate_pos : 0<originalPlaquetteSpatialRate := div_pos reconstructionRate_pos (by norm_num)
lemma originalPlaquetteSpatialConstant_pos : 0<originalPlaquetteSpatialConstant := by
  unfold originalPlaquetteSpatialConstant exponentialVolumeBound
  norm_num only [Nat.cast_ofNat]
  have hden : 0<1-Real.exp (-(originalPlaquetteSpatialRate/4)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by have := originalPlaquetteSpatialRate_pos;linarith))
  have := originalPlaquetteDecayConstant_pos
  positivity

/-- Spatial decay of the complete covariance under the original normalized
Wilson identity-fiber law. The estimate includes coincident and nearby marks. -/
theorem conditional_plaquette_covariance_decay (n : ℕ) {β : ℝ}
    (hβ : thermalCouplingThreshold thermalReconstructionAmplitude≤β)
    (p q : Plaquette 4 (doubleIndex n)) :
    |_root_.ProbabilityTheory.covariance
      (fun f => β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p (chart n (1,f)))
      (fun f => β*SU2WilsonAssembly.ScaleTwo.plaquetteAction q (chart n (1,f))) (conditionalLaw n β 1)|≤
      originalPlaquetteDecayConstant*Real.exp (-reconstructionRate*WilsonMaxwellBlock.Spatial.separation p q) := by
  have hb0 : 0<β := couplingThreshold_pos.trans_le ((le_max_left _ _).trans hβ)
  let d := WilsonMaxwellBlock.Spatial.separation p q
  let H := 2*thermalProtectionScale+6
  let A := 16*thermalLinkMoment 2
  let B := (2*energySquareBudget/7)*reconstructionPatchBudget
  have hA : 0≤A := by dsimp [A];have := thermalLinkMoment_pos 2;positivity
  have hB : 0≤B := by dsimp [B];have := energySquareBudget_pos;have := reconstructionPatchBudget_nonneg;positivity
  have hexp : Real.exp (-reconstructionRate*(d-H))=
      Real.exp (reconstructionRate*H)*Real.exp (-reconstructionRate*d) := by
    rw [←Real.exp_add]
    congr 1
    ring
  by_cases hnear : d≤H
  · apply (conditional_plaquette_covariance_abs_le n hb0 p q).trans
    have he : 1≤Real.exp (-reconstructionRate*(d-H)) := Real.one_le_exp (by have := reconstructionRate_pos;nlinarith)
    calc
      A ≤A+B := le_add_of_nonneg_right hB
      _ ≤(A+B)*Real.exp (-reconstructionRate*(d-H)) := le_mul_of_one_le_right (add_nonneg hA hB) he
      _ =_ := by
        rw [hexp]
        unfold originalPlaquetteDecayConstant
        dsimp only [A,B,H,d]
        ring
  · have hfar : H<d := lt_of_not_ge hnear
    have hr := thermalRadius_pos thermalReconstructionAmplitude_pos hb0
    have hrπ : thermalRadius thermalReconstructionAmplitude β<Real.pi :=
      ((thermalRadius_le_working thermalReconstructionAmplitude_pos hβ).trans
        (workingRadius_le.trans fluctuationRadius_le_one)).trans_lt (by linarith [Real.two_le_pi])
    let e := Fintype.equivFin (CoTreeLink n)
    rw [conditionalPlaquette_covariance_eq_reduced]
    have h := reducedPlaquette_covariance_far_le n hβ hr hrπ e p q hfar
    apply h.trans
    have hc : ((reconstructionPatch n thermalProtectionScale p).card:ℝ)≤reconstructionPatchBudget := by
      unfold reconstructionPatchBudget
      exact_mod_cast reconstructionPatch_card_le n thermalProtectionScale p
    calc
      _ ≤B*Real.exp (-reconstructionRate*(d-H)) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (by have := energySquareBudget_pos;positivity)) (Real.exp_nonneg _)
      _ ≤(A+B)*Real.exp (-reconstructionRate*(d-H)) := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hA) (Real.exp_nonneg _)
      _ =_ := by
        rw [hexp]
        unfold originalPlaquetteDecayConstant
        dsimp only [A,B,H,d]
        ring

/-- The first complete volume-uniform spatial covariance row bound under the
original identity-fiber law, with no whole-volume small-chart conditioning. -/
theorem conditional_plaquette_covariance_weighted_sum (n : ℕ) {β : ℝ}
    (hβ : thermalCouplingThreshold thermalReconstructionAmplitude≤β)
    (p : Plaquette 4 (doubleIndex n)) :
    (∑q : Plaquette 4 (doubleIndex n),Real.exp (originalPlaquetteSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)*
      |_root_.ProbabilityTheory.covariance
        (fun f => β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p (chart n (1,f)))
        (fun f => β*SU2WilsonAssembly.ScaleTwo.plaquetteAction q (chart n (1,f))) (conditionalLaw n β 1)|)≤
      originalPlaquetteSpatialConstant := by
  calc
    _ ≤∑q : Plaquette 4 (doubleIndex n),Real.exp (originalPlaquetteSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)*
        (originalPlaquetteDecayConstant*Real.exp (-reconstructionRate*WilsonMaxwellBlock.Spatial.separation p q)) :=
      Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left (conditional_plaquette_covariance_decay n hβ p q) (Real.exp_nonneg _))
    _ =originalPlaquetteDecayConstant*(∑q : Plaquette 4 (doubleIndex n),
        Real.exp (-originalPlaquetteSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      rw [mul_left_comm,←Real.exp_add]
      congr 2
      unfold originalPlaquetteSpatialRate
      ring
    _ ≤_ := mul_le_mul_of_nonneg_left
      (WilsonMaxwellBlock.Spatial.sum_exp_separation_le originalPlaquetteSpatialRate_pos p) originalPlaquetteDecayConstant_pos.le

/-- Rate, finite prefactor and positive coupling threshold are fixed before
all lattice volumes, couplings and plaquette positions. -/
theorem exists_original_spatial_covariance_bounds :
    ∃η C βLF : ℝ,0<η ∧ 0<C ∧ 0<βLF ∧ ∀n : ℕ,∀β : ℝ,βLF≤β →
      ∀p : Plaquette 4 (doubleIndex n),
      (∑q : Plaquette 4 (doubleIndex n),Real.exp (η*WilsonMaxwellBlock.Spatial.separation p q)*
        |_root_.ProbabilityTheory.covariance
          (fun f => β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p (chart n (1,f)))
          (fun f => β*SU2WilsonAssembly.ScaleTwo.plaquetteAction q (chart n (1,f))) (conditionalLaw n β 1)|)≤C := by
  refine ⟨originalPlaquetteSpatialRate,originalPlaquetteSpatialConstant,
    thermalCouplingThreshold thermalReconstructionAmplitude,originalPlaquetteSpatialRate_pos,
    originalPlaquetteSpatialConstant_pos,?_,?_⟩
  · exact couplingThreshold_pos.trans_le (le_max_left _ _)
  · intro n β hβ p
    exact conditional_plaquette_covariance_weighted_sum n hβ p


open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonLocalResponse
open _root_.ProbabilityTheory

/-- A plaquette controlled by the original-law bounds has strictly positive
variance; the reconstructed observable family is not constant. -/
theorem exists_conditional_plaquette_variance_pos (n : ℕ) {β : ℝ} (hβ : 0<β) :
    ∃p : Plaquette 4 (doubleIndex n),
      0<variance (fun f => β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p (chart n (1,f))) (conditionalLaw n β 1) := by
  obtain ⟨p,hp,hvar⟩ := exists_original_plaquette_variance_pos n hβ
  have he : variance (reducedPlaquette n β p) (reducedLaw n β 1)=
      variance (fun A => β*SU2WilsonSmallField.plaquetteAction n p A) (law n β 1) := by
    have hm : MeasurePreserving (expField n) (law n β 1) (reducedLaw n β 1) :=
      ⟨(continuous_expField n).measurable,map_expField_law n β 1⟩
    simpa only [reducedPlaquette_exp] using
      (hm.variance_fun_comp (reducedPlaquette n β p).continuous.measurable.aemeasurable).symm
  refine ⟨p,?_⟩
  rw [←covariance_self,conditionalPlaquette_covariance_eq_reduced,covariance_self,he]
  · exact hvar
  · exact (reducedPlaquette n β p).continuous.measurable.aemeasurable
  · exact (by fun_prop : Measurable (fun f => β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p (chart n (1,f)))).aemeasurable


/-- Averaging over the actual coarse law retains a nonconstant physical fluctuation. -/
theorem exists_averaged_conditional_plaquette_variance_pos (n : ℕ) {β : ℝ} (hβ : 0<β) :
    ∃p : Plaquette 4 (doubleIndex n),
      0<∫c,variance (fun f => β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p (chart n (c,f)))
        (conditionalLaw n β c) ∂coarseLaw n β := by
  obtain ⟨p,hp⟩ := exists_conditional_plaquette_variance_pos n hβ
  let F : C(FineConfig n,ℝ) := β • SU2WilsonAssembly.ScaleTwo.plaquetteAction p
  let V : C(CoarseConfig n,ℝ) := projected n β (F*F)-projected n β F*projected n β F
  have hV (c : CoarseConfig n) : V c=variance (fun f => F (chart n (c,f))) (conditionalLaw n β c) := by
    rw [←covariance_self (by fun_prop : Measurable (fun f => F (chart n (c,f)))).aemeasurable,
      conditional_covariance_eq_projected]
    rfl
  have hV0 (c : CoarseConfig n) : 0≤V c := by rw [hV];exact variance_nonneg _ _
  have hV1 : 0<V 1 := by rw [hV];exact hp
  let G : C(CoarseConfig n,ℝ) := coarseDensity n β*V
  have hG0 (c : CoarseConfig n) : 0≤G c := mul_nonneg (coarseDensity_pos n β c).le (hV0 c)
  have hG1 : 0<G 1 := mul_pos (coarseDensity_pos n β 1) hV1
  have hGI : 0<∫c,G c := by
    apply (integral_pos_iff_support_of_nonneg hG0 (IntegralKernel.integrable_continuous_fun volume G.continuous)).mpr
    exact (isOpen_ne_fun G.continuous continuous_const).measure_pos volume ⟨1,hG1.ne'⟩
  refine ⟨p,?_⟩
  change 0<∫c,variance (fun f => F (chart n (c,f))) (conditionalLaw n β c) ∂coarseLaw n β
  simp_rw [←hV]
  rw [coarseLaw,integral_normalizedLaw volume (coarseDensity n β) (coarseDensity_pos n β) V]
  exact div_pos hGI (partition_pos volume (coarseDensity n β) (coarseDensity_pos n β))


end OriginalCovarianceReconstruction

/-! ## Joint original-measure costs at retained backgrounds -/

namespace Retained
set_option synthInstance.maxSize 512
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonAssembly
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonBlockElimination
open CompactTransferGap Mettapedia.ProbabilityTheory.ConditionalMoments
open Mettapedia.ProbabilityTheory.FiniteWitnesses

/-- Rooted independent coordinates relative to the actual retained reference. -/
def relativeField (n : ℕ) (U : FineConfig n) : Field n :=
  fun l => gaugeFix U l.val.val*(referenceField n (blockField U) l)⁻¹

lemma continuous_relativeField (n : ℕ) : Continuous (relativeField n) := by
  have hb : Continuous (blockField (d:=4) (n:=n) (E:=SU2)) :=
    (PairedLinks.blockMap (blockIndexEquiv 4 n)).continuous
  have href (l : CoTreeLink n) : Continuous (fun c : CoarseConfig n => referenceField n c l) := by
    unfold referenceField referenceLift
    split_ifs <;> fun_prop
  apply continuous_pi
  intro l
  have hg : Continuous (fun U : FineConfig n => gaugeFix U l.val.val) :=
    (continuous_apply l.val.val).comp (show Continuous (fun U : FineConfig n => gaugeFix U) from continuous_gaugeFix)
  have hc := (href l).comp hb
  exact hg.mul hc.inv

/-- The original curvature controls relative logarithmic fluctuations without
restricting coarse links or global holonomies. -/
lemma logarithmic_link_square_le (n : ℕ) (U : FineConfig n) (l : CoTreeLink n) :
    ‖logChart (relativeField n U l)‖^2≤512*∑p∈linkNeighborhood l.val.val,plaquetteAction p U := by
  have h:=gaugeFix_relative_local_le length length_conjugate U l.val.val
  change length (relativeField n U l)^2≤
    64*∑p∈linkNeighborhood l.val.val,length (holonomy (fun i => U (linkAt p i)))^2 at h
  simp only [length_sq_potential,←plaquetteAction_apply,←Finset.mul_sum] at h
  have hl:=norm_logChart_sq_le_potential (relativeField n U l)
  nlinarith

lemma logCoordinateSet_square_le (n : ℕ) (S : Finset (CoTreeLink n)) (U : FineConfig n) :
    (∑l∈S,‖logChart (relativeField n U l)‖^2)≤
      262144*∑p∈S.biUnion (fun l => linkNeighborhood l.val.val),plaquetteAction p U := by
  apply (Finset.sum_le_sum (fun l _ => logarithmic_link_square_le n U l)).trans
  rw [←Finset.mul_sum]
  have h:=sum_neighborhoods_le_incidence (fun l : CoTreeLink n => linkNeighborhood l.val.val)
    (fun p => plaquetteAction p U) (fun p => by rw [plaquetteAction_apply];exact (potential_bounds _).1)
    (coTree_neighborhood_incidence_le n) S
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤512)).trans_eq
  ring

lemma measurable_logCoordinateSet (n : ℕ) (S : Finset (CoTreeLink n)) :
    Measurable (fun U : FineConfig n => ∑l∈S,‖logChart (relativeField n U l)‖^2) := by
  exact Finset.measurable_sum S (fun l _ =>
    (((measurable_logChart.comp ((continuous_apply l).comp (continuous_relativeField n)).measurable).norm).pow_const 2))

lemma measurable_exp_logCoordinateSet (n : ℕ) (β t : ℝ) (S : Finset (CoTreeLink n)) :
    Measurable (fun U : FineConfig n => Real.exp (t*β*∑l∈S,‖logChart (relativeField n U l)‖^2)) := by
  exact ((measurable_logCoordinateSet n S).const_mul (t*β)).exp

lemma integrable_exp_logCoordinateSet (n : ℕ) {β t : ℝ} (hβ : 0≤β) (ht : 0≤t)
    (S : Finset (CoTreeLink n)) :
    Integrable (fun U : FineConfig n => Real.exp (t*β*∑l∈S,‖logChart (relativeField n U l)‖^2)) (fineLaw n β) := by
  have hm:=measurable_exp_logCoordinateSet n β t S
  apply (MemLp.of_bound (p:=1) hm.aestronglyMeasurable
    (Real.exp (t*β*((S.card:ℝ)*Real.pi^2))) (ae_of_all _ ?_)).integrable le_rfl
  intro U
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg ht hβ)
  calc
    _ ≤ ∑_l∈S,Real.pi^2 := Finset.sum_le_sum (fun l _ =>
      (sq_le_sq₀ (norm_nonneg _) Real.pi_pos.le).mpr (norm_logChart_lt_pi _).le)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]

/-- A simultaneous relative-coordinate source under the full Wilson law. -/
theorem logCoordinateSet_source_le (n : ℕ) {β : ℝ} (hβ : 0<β) (S : Finset (CoTreeLink n)) :
    (∫U,Real.exp (jointLogSourceScale*β*∑l∈S,‖logChart (relativeField n U l)‖^2) ∂fineLaw n β)≤
      Real.exp ((S.card:ℝ)*(8*Periodic.partitionCost)) := by
  let T:=S.biUnion (fun l => linkNeighborhood l.val.val)
  have hi : Integrable (fun U => Real.exp (jointSourceScale*β*∑p∈T,plaquetteAction p U)) (fineLaw n β) :=
    IntegralKernel.integrable_continuous_fun _
      (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum T (fun p _ => (plaquetteAction p).continuous))))
  have hbound : (∫U,Real.exp (jointLogSourceScale*β*∑l∈S,‖logChart (relativeField n U l)‖^2) ∂fineLaw n β)≤
      ∫U,Real.exp (jointSourceScale*β*∑p∈T,plaquetteAction p U) ∂fineLaw n β := by
    apply integral_mono (integrable_exp_logCoordinateSet n hβ.le jointLogSourceScale_pos.le S) hi
    intro U
    apply Real.exp_le_exp.mpr
    apply (mul_le_mul_of_nonneg_left (logCoordinateSet_square_le n S U)
      (mul_nonneg jointLogSourceScale_pos.le hβ.le)).trans_eq
    unfold jointLogSourceScale
    ring
  apply hbound.trans ((FullSource.plaquette_set_source_le n hβ T).trans _)
  apply Real.exp_le_exp.mpr
  have hc : (T.card:ℝ)≤8*S.card := by
    have h:=Finset.card_biUnion_le_card_mul S (fun l => linkNeighborhood l.val.val) 8
      (fun l _ => card_linkNeighborhood_le l.val.val)
    dsimp only [T]
    exact_mod_cast (h.trans_eq (Nat.mul_comm _ _))
  have h:=mul_le_mul_of_nonneg_right hc Periodic.partitionCost_pos.le
  nlinarith only [h]

/-- Joint control of relative logarithmic fluctuations and retained curvature,
under the original Wilson law. -/
theorem mixedCoordinate_source_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (S : Finset (CoTreeLink n)) (T : Finset (Plaquette 4 n)) :
    (∫U,Real.exp ((jointLogSourceScale/2)*β*(∑l∈S,‖logChart (relativeField n U l)‖^2)+
      (FullSource.coarseSourceScale/2)*β*(∑p∈T,plaquetteAction p (blockField U))) ∂fineLaw n β)≤
      Real.exp ((S.card:ℝ)*(8*Periodic.partitionCost)+(T.card:ℝ)*(4*Periodic.partitionCost)) := by
  let F (U : FineConfig n) := (jointLogSourceScale/2)*β*(∑l∈S,‖logChart (relativeField n U l)‖^2)
  let G (c : CoarseConfig n) := (FullSource.coarseSourceScale/2)*β*(∑p∈T,plaquetteAction p c)
  have hF : Measurable F := (measurable_logCoordinateSet n S).const_mul _
  have hG : Continuous G := by dsimp [G];fun_prop
  have heF (U : FineConfig n) : 2*F U=jointLogSourceScale*β*(∑l∈S,‖logChart (relativeField n U l)‖^2) := by dsimp [F];ring
  have heG (c : CoarseConfig n) : 2*G c=FullSource.coarseSourceScale*β*(∑p∈T,plaquetteAction p c) := by dsimp [G];ring
  have hiF : Integrable (fun U => Real.exp (2*F U)) (fineLaw n β) := by
    simp_rw [heF]
    exact integrable_exp_logCoordinateSet n hβ.le jointLogSourceScale_pos.le S
  have hiG : Integrable (fun U => Real.exp (2*G (blockField U))) (fineLaw n β) :=
    (measurePreserving_blockField_coarseLaw n β).integrable_comp_of_integrable
      (IntegralKernel.integrable_continuous_fun _ (Real.continuous_exp.comp (continuous_const.mul hG)))
  have hbF : (∫U,Real.exp (2*F U) ∂fineLaw n β)≤Real.exp ((S.card:ℝ)*(8*Periodic.partitionCost)) := by
    simp_rw [heF]
    exact logCoordinateSet_source_le n hβ S
  have hbG : (∫U,Real.exp (2*G (blockField U)) ∂fineLaw n β)≤Real.exp ((T.card:ℝ)*(4*Periodic.partitionCost)) := by
    have hm:=measurePreserving_blockField_coarseLaw n β
    have hh:=integral_map_of_stronglyMeasurable (μ:=fineLaw n β) hm.measurable
      (Real.continuous_exp.comp (hG.const_mul 2)).stronglyMeasurable
    rw [hm.map_eq] at hh
    simp only [Function.comp_apply] at hh
    rw [←hh]
    simp_rw [heG]
    exact FullSource.coarse_plaquette_set_source_le n hβ T
  exact integral_exp_add_le_of_sources (fineLaw n β) F (fun U => G (blockField U)) hF
    (hG.measurable.comp (measurePreserving_blockField_coarseLaw n β).measurable) hiF hiG
    (by positivity [Periodic.partitionCost_pos]) (by positivity [Periodic.partitionCost_pos]) hbF hbG

/-- The two relative fields and their common retained curvature are controlled
jointly. No independence after coarse averaging is used. -/
theorem replica_mixedCoordinate_source_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (S : Finset (CoTreeLink n)) (T : Finset (Plaquette 4 n)) :
    (∫p,Real.exp ((jointLogSourceScale/4)*β*
      ((∑l∈S,‖logChart (relativeField n (chart n (p.1,p.2.1)) l)‖^2)+
       (∑l∈S,‖logChart (relativeField n (chart n (p.1,p.2.2)) l)‖^2))+
      (FullSource.coarseSourceScale/2)*β*(∑q∈T,plaquetteAction q p.1)) ∂replicaLaw n β)≤
      Real.exp ((S.card:ℝ)*(8*Periodic.partitionCost)+(T.card:ℝ)*(4*Periodic.partitionCost)) := by
  let F (U : FineConfig n) := (jointLogSourceScale/4)*β*(∑l∈S,‖logChart (relativeField n U l)‖^2)+
    (FullSource.coarseSourceScale/4)*β*(∑q∈T,plaquetteAction q (blockField U))
  have hF : Measurable F := by
    dsimp [F]
    exact ((measurable_logCoordinateSet n S).const_mul _).add
      (((continuous_finsetSum T (fun p _ => (plaquetteAction p).continuous)).measurable.comp
        (measurePreserving_blockField_coarseLaw n β).measurable).const_mul _)
  have he (U : FineConfig n) : 2*F U=(jointLogSourceScale/2)*β*(∑l∈S,‖logChart (relativeField n U l)‖^2)+
    (FullSource.coarseSourceScale/2)*β*(∑q∈T,plaquetteAction q (blockField U)) := by dsimp [F];ring
  have hiF : Integrable (fun U => Real.exp (2*F U)) (fineLaw n β) := by
    simp_rw [he]
    apply integrable_exp_add_of_exp_double
    · exact (measurable_logCoordinateSet n S).const_mul _
    · exact (((continuous_finsetSum T (fun p _ => (plaquetteAction p).continuous)).measurable.comp
        (measurePreserving_blockField_coarseLaw n β).measurable).const_mul _)
    · convert integrable_exp_logCoordinateSet n hβ.le jointLogSourceScale_pos.le S using 1
      funext U;congr 1;ring
    · have hb : Continuous (blockField (d:=4) (n:=n) (E:=SU2)) :=
        (PairedLinks.blockMap (blockIndexEquiv 4 n)).continuous
      exact IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have h:=integral_exp_pair_le_of_marginals (replicaLaw n β) (fineLaw n β) (fineLaw n β)
    _ _ (measurePreserving_replica_left n β) (measurePreserving_replica_right n β) F F hF hF hiF hiF
  have heL (p : CoarseConfig n × (Fluctuation n × Fluctuation n)) :
      F (chart n (p.1,p.2.1))+F (chart n (p.1,p.2.2))=
      (jointLogSourceScale/4)*β*((∑l∈S,‖logChart (relativeField n (chart n (p.1,p.2.1)) l)‖^2)+
        (∑l∈S,‖logChart (relativeField n (chart n (p.1,p.2.2)) l)‖^2))+
      (FullSource.coarseSourceScale/2)*β*(∑q∈T,plaquetteAction q p.1) := by
    dsimp only [F];rw [block_chart,block_chart];ring
  simp_rw [heL,he] at h
  have hb:=mixedCoordinate_source_le n hβ S T
  linarith

def relativeReplicaSquare (n : ℕ) (l : CoTreeLink n)
    (p : CoarseConfig n × (Fluctuation n × Fluctuation n)) : ℝ :=
  ‖logChart (relativeField n (chart n (p.1,p.2.1)) l)‖^2+
    ‖logChart (relativeField n (chart n (p.1,p.2.2)) l)‖^2

lemma relativeReplicaSquare_nonneg (n : ℕ) (l : CoTreeLink n)
    (p : CoarseConfig n × (Fluctuation n × Fluctuation n)) : 0≤relativeReplicaSquare n l p := by
  unfold relativeReplicaSquare;positivity
lemma relativeReplicaSquare_le (n : ℕ) (l : CoTreeLink n)
    (p : CoarseConfig n × (Fluctuation n × Fluctuation n)) : relativeReplicaSquare n l p≤2*Real.pi^2 := by
  have h₁:=(sq_le_sq₀ (norm_nonneg _) Real.pi_pos.le).mpr (norm_logChart_lt_pi (relativeField n (chart n (p.1,p.2.1)) l)).le
  have h₂:=(sq_le_sq₀ (norm_nonneg _) Real.pi_pos.le).mpr (norm_logChart_lt_pi (relativeField n (chart n (p.1,p.2.2)) l)).le
  unfold relativeReplicaSquare
  linarith
lemma measurable_relativeReplicaSquare (n : ℕ) (l : CoTreeLink n) : Measurable (relativeReplicaSquare n l) := by
  have h:=measurable_logCoordinateSet n ({l} : Finset (CoTreeLink n))
  simp only [Finset.sum_singleton] at h
  exact (h.comp (measurePreserving_replica_left n 0).measurable).add
    (h.comp (measurePreserving_replica_right n 0).measurable)

def mixedReplicaSource (n : ℕ) (β : ℝ) (S : Finset (CoTreeLink n)) (T : Finset (Plaquette 4 n))
    (p : CoarseConfig n × (Fluctuation n × Fluctuation n)) : ℝ :=
  (jointLogSourceScale/4)*β*(∑l∈S,relativeReplicaSquare n l p)+
    (FullSource.coarseSourceScale/2)*β*(∑q∈T,plaquetteAction q p.1)

lemma measurable_mixedReplicaSource (n : ℕ) (β : ℝ)
    (S : Finset (CoTreeLink n)) (T : Finset (Plaquette 4 n)) : Measurable (mixedReplicaSource n β S T) := by
  exact ((Finset.measurable_sum S (fun l _ => measurable_relativeReplicaSquare n l)).const_mul _).add
    (((continuous_finsetSum T (fun q _ => (plaquetteAction q).continuous)).measurable.comp measurable_fst).const_mul _)

lemma integrable_exp_mixedReplicaSource (n : ℕ) {β : ℝ} (hβ : 0≤β)
    (S : Finset (CoTreeLink n)) (T : Finset (Plaquette 4 n)) :
    Integrable (fun p => Real.exp (mixedReplicaSource n β S T p)) (replicaLaw n β) := by
  apply (MemLp.of_bound (p:=1) (measurable_mixedReplicaSource n β S T).exp.aestronglyMeasurable
    (Real.exp ((jointLogSourceScale/4)*β*((S.card:ℝ)*(2*Real.pi^2))+
      (FullSource.coarseSourceScale/2)*β*((T.card:ℝ)*2))) (ae_of_all _ ?_)).integrable le_rfl
  intro p
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have hs : (∑l∈S,relativeReplicaSquare n l p)≤(S.card:ℝ)*(2*Real.pi^2) := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s:=S) (fun l _ => relativeReplicaSquare_le n l p)
  have ht : (∑q∈T,plaquetteAction q p.1)≤(T.card:ℝ)*2 := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s:=T) (fun q _ => show plaquetteAction q p.1≤2 from by
      rw [plaquetteAction_apply];exact (potential_bounds _).2)
  exact add_le_add (mul_le_mul_of_nonneg_left hs (by positivity [jointLogSourceScale_pos]))
    (mul_le_mul_of_nonneg_left ht (by positivity [FullSource.coarseSourceScale_pos]))

lemma mixedReplicaSource_bound (n : ℕ) {β : ℝ} (hβ : 0<β)
    (S : Finset (CoTreeLink n)) (T : Finset (Plaquette 4 n)) :
    (∫p,Real.exp (mixedReplicaSource n β S T p) ∂replicaLaw n β)≤
      Real.exp ((S.card:ℝ)*(8*Periodic.partitionCost)+(T.card:ℝ)*(4*Periodic.partitionCost)) := by
  simpa only [mixedReplicaSource,relativeReplicaSquare,Finset.sum_add_distrib] using
    replica_mixedCoordinate_source_le n hβ S T

/-- Simultaneous relative-coordinate and retained-curvature tails under the
shared-background law. The cost is local to the selected witnesses. -/
theorem replica_mixed_bad_le (n : ℕ) {β : ℝ} (hβ : 0<β) (A B : ℝ)
    (S : Finset (CoTreeLink n)) (T : Finset (Plaquette 4 n)) :
    (replicaLaw n β).real {p | (∀l∈S,A≤β*relativeReplicaSquare n l p) ∧
      (∀q∈T,B≤β*plaquetteAction q p.1)}≤
      Real.exp ((S.card:ℝ)*(8*Periodic.partitionCost-(jointLogSourceScale/4)*A)+
        (T.card:ℝ)*(4*Periodic.partitionCost-(FullSource.coarseSourceScale/2)*B)) := by
  let a : ℝ := (jointLogSourceScale/4)*((S.card:ℝ)*A)+
    (FullSource.coarseSourceScale/2)*((T.card:ℝ)*B)
  have hi : Integrable (fun p => Real.exp (1*mixedReplicaSource n β S T p)) (replicaLaw n β) := by
    simpa only [one_mul] using integrable_exp_mixedReplicaSource n hβ.le S T
  have h:=_root_.ProbabilityTheory.measure_ge_le_exp_mul_mgf a (by norm_num : (0:ℝ)≤1) hi
  have hsub : {p | (∀l∈S,A≤β*relativeReplicaSquare n l p) ∧(∀q∈T,B≤β*plaquetteAction q p.1)}⊆
      {p | a≤mixedReplicaSource n β S T p} := by
    intro p hp
    have hs:=Finset.sum_le_sum (s:=S) (fun l hl => hp.1 l hl)
    have ht:=Finset.sum_le_sum (s:=T) (fun q hq => hp.2 q hq)
    simp only [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at hs ht
    have hh:=add_le_add (mul_le_mul_of_nonneg_left hs (by positivity [jointLogSourceScale_pos] : 0≤jointLogSourceScale/4))
      (mul_le_mul_of_nonneg_left ht (by positivity [FullSource.coarseSourceScale_pos] : 0≤FullSource.coarseSourceScale/2))
    simpa only [a,mixedReplicaSource,mul_assoc,Set.mem_ofPred_eq] using hh
  apply (measureReal_mono (μ:=replicaLaw n β) hsub).trans (h.trans _)
  unfold _root_.ProbabilityTheory.mgf
  simp only [one_mul,neg_mul]
  apply (mul_le_mul_of_nonneg_left (mixedReplicaSource_bound n hβ S T) (Real.exp_pos _).le).trans_eq
  rw [←Real.exp_add]
  congr 1
  dsimp only [a]
  ring

def relativeThreshold (ρ : ℝ) : ℝ := (8*Periodic.partitionCost+ρ)/(jointLogSourceScale/4)
def retainedThreshold (ρ : ℝ) : ℝ := (4*Periodic.partitionCost+ρ)/(FullSource.coarseSourceScale/2)

lemma relativeThreshold_pos {ρ : ℝ} (hρ : 0<ρ) : 0<relativeThreshold ρ := by
  unfold relativeThreshold
  positivity [Periodic.partitionCost_pos,jointLogSourceScale_pos]
lemma retainedThreshold_pos {ρ : ℝ} (hρ : 0<ρ) : 0<retainedThreshold ρ := by
  unfold retainedThreshold
  positivity [Periodic.partitionCost_pos,FullSource.coarseSourceScale_pos]

/-- Any fixed exponential witness cost is available at explicit thermal
thresholds, chosen before coupling, volume and the witness sets. -/
theorem replica_mixed_bad_le_exp (ρ : ℝ) (n : ℕ) {β : ℝ} (hβ : 0<β)
    (S : Finset (CoTreeLink n)) (T : Finset (Plaquette 4 n)) :
    (replicaLaw n β).real {p | (∀l∈S,relativeThreshold ρ≤β*relativeReplicaSquare n l p) ∧
      (∀q∈T,retainedThreshold ρ≤β*plaquetteAction q p.1)}≤
      Real.exp (-ρ*((S.card:ℝ)+(T.card:ℝ))) := by
  have h:=replica_mixed_bad_le n hβ (relativeThreshold ρ) (retainedThreshold ρ) S T
  have ha : 8*Periodic.partitionCost-(jointLogSourceScale/4)*relativeThreshold ρ= -ρ := by
    unfold relativeThreshold
    rw [mul_div_cancel₀ _ (div_pos jointLogSourceScale_pos (by norm_num)).ne']
    ring
  have hb : 4*Periodic.partitionCost-(FullSource.coarseSourceScale/2)*retainedThreshold ρ= -ρ := by
    unfold retainedThreshold
    rw [mul_div_cancel₀ _ (div_pos FullSource.coarseSourceScale_pos (by norm_num)).ne']
    ring
  rw [ha,hb] at h
  convert h using 1
  congr 1
  ring

def replicaPlaquetteMark (n : ℕ) (β : ℝ) (p q : Plaquette 4 (doubleIndex n)) :
    C(CoarseConfig n × (Fluctuation n × Fluctuation n),ℝ) :=
  ⟨fun z => (β*plaquetteAction p (chart n (z.1,z.2.1))-β*plaquetteAction p (chart n (z.1,z.2.2)))*
    (β*plaquetteAction q (chart n (z.1,z.2.1))-β*plaquetteAction q (chart n (z.1,z.2.2))),by
    have hc : Continuous (chart n) := PairedLinks.continuous_chart (blockIndexEquiv 4 n)
    fun_prop⟩

/-- A physical mark budget for the shared-background replica measure. -/
def replicaMarkBudget : ℝ := 4*Real.sqrt ((24:ℝ)*Real.exp Periodic.partitionCost/jointSourceScale^4)
lemma replicaMarkBudget_pos : 0<replicaMarkBudget := by
  unfold replicaMarkBudget
  positivity [jointSourceScale_pos]

theorem replicaPlaquetteMark_second_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (p q : Plaquette 4 (doubleIndex n)) :
    (∫z,(replicaPlaquetteMark n β p q z)^2 ∂replicaLaw n β)≤replicaMarkBudget^2 := by
  have hi (p : Plaquette 4 (doubleIndex n)) : Integrable (fun U : FineConfig n => (β*plaquetteAction p U)^4) (fineLaw n β) :=
    IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have h:=replica_product_second_moment_le_of_marginals (replicaLaw n β) (fineLaw n β)
    _ _ (measurePreserving_replica_left n β) (measurePreserving_replica_right n β)
    (fun U => β*plaquetteAction p U) (fun U => β*plaquetteAction q U) (hi p) (hi q)
    (IntegralKernel.integrable_continuous_fun _ ((replicaPlaquetteMark n β p q)^2).continuous)
    (FullSource.fine_plaquette_moment_le n hβ p 4) (FullSource.fine_plaquette_moment_le n hβ q 4)
  apply h.trans_eq
  norm_num only [Nat.factorial]
  unfold replicaMarkBudget
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  ring

/-- Physical replica marks pay the square-root witness loss under the actual
shared-background law, with the absolute mark retained. -/
theorem replica_marked_mixed_bad_le (ρ : ℝ) (n : ℕ) {β : ℝ} (hβ : 0<β)
    (p q : Plaquette 4 (doubleIndex n)) (S : Finset (CoTreeLink n)) (T : Finset (Plaquette 4 n)) :
    ((replicaLaw n β).withDensity (fun z => ENNReal.ofReal |replicaPlaquetteMark n β p q z|)).real
      {z | (∀l∈S,relativeThreshold ρ≤β*relativeReplicaSquare n l z) ∧
        (∀v∈T,retainedThreshold ρ≤β*plaquetteAction v z.1)}≤
      replicaMarkBudget*Real.exp (-(ρ/2)*((S.card:ℝ)+(T.card:ℝ))) := by
  have hm : MeasurableSet {z | (∀l∈S,relativeThreshold ρ≤β*relativeReplicaSquare n l z) ∧
      (∀v∈T,retainedThreshold ρ≤β*plaquetteAction v z.1)} := by
    have hs:=S.measurableSet_biInter (fun l _ => measurableSet_le (measurable_const (a:=relativeThreshold ρ))
      ((measurable_relativeReplicaSquare n l).const_mul β))
    have hv (v : Plaquette 4 n) : Measurable (fun z : CoarseConfig n × (Fluctuation n × Fluctuation n) =>
        β*plaquetteAction v z.1) := by fun_prop
    have ht:=T.measurableSet_biInter (fun v _ => measurableSet_le (measurable_const (a:=retainedThreshold ρ)) (hv v))
    simpa only [←Set.ofPred_forall,←Set.ofPred_and] using hs.inter ht
  have hF : MemLp (replicaPlaquetteMark n β p q) 2 (replicaLaw n β) := by
    exact MemLp.of_bound (replicaPlaquetteMark n β p q).continuous.measurable.aestronglyMeasurable
      ‖replicaPlaquetteMark n β p q‖ (ae_of_all _ (fun z => (replicaPlaquetteMark n β p q).norm_coe_le_norm z))
  apply abs_marked_measure_tail_le _ hF replicaMarkBudget_pos.le (Real.exp_pos _).le
    (replicaPlaquetteMark_second_le n hβ p q) _ hm
  apply (replica_mixed_bad_le_exp ρ n hβ S T).trans_eq
  rw [←Real.exp_nat_mul]
  congr 1
  ring


/-! ## Protected relative fields and generated normalizer supports -/
open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.ConditionalMoments
open Mettapedia.ProbabilityTheory.FiniteWitnesses
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonLocalResponse
open SU2WilsonSmallField SU2WilsonSmallField.Spatial WilsonMaxwellBlock

/-- Physical Wilson marks in the same relative coordinates. -/
def groupPlaquette (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    (p : Plaquette 4 (doubleIndex n)) : C(Field n,ℝ) :=
  (β • restrictMark n c (SU2WilsonAssembly.ScaleTwo.plaquetteAction p)).comp
    ⟨fun v => v*u,continuous_id.mul continuous_const⟩

lemma groupPlaquette_local (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    (p : Plaquette 4 (doubleIndex n)) : DependsOn (coTreePlaquetteSupport p) (groupPlaquette n β c u p) := by
  intro v w h
  simp only [groupPlaquette,ContinuousMap.comp_apply,ContinuousMap.coe_mk,ContinuousMap.smul_apply,
    smul_eq_mul,restrictMark,SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
  apply congrArg (fun a : Fin 4 → SU2 => β*SU2WilsonBlockIntegration.potential (holonomy a))
  funext i
  apply sectionField_congr_at
  intro l hl
  change v l*u l=w l*u l
  rw [h l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    rw [hl];exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)]

lemma log_groupWeight_eq_sum (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u v : Field n) :
    Real.log (RelativeBackground.groupWeight n β c u v)=-(∑p : Plaquette 4 (doubleIndex n),groupPlaquette n β c u p v) := by
  change Real.log (reducedWeight n β c (v*u))=_
  rw [reducedWeight_eq_exp_action,Real.log_exp]
  simp only [totalAction,ContinuousMap.sum_apply,groupPlaquette,ContinuousMap.comp_apply,
    ContinuousMap.smul_apply,smul_eq_mul,restrictMark,ContinuousMap.coe_mk]
  rw [←Finset.mul_sum]
  ring

/-- Clipping includes a prescribed core as well as large relative fields. -/
def forcedClippedGroupField (n : ℕ) (r : ℝ) (C : Finset (CoTreeLink n)) (v : Field n) : Field n :=
  pin C 1 (clippedGroupField n r v)

lemma forcedClippedGroupField_core (n : ℕ) (r : ℝ) (C : Finset (CoTreeLink n))
    (v : Field n) (l : CoTreeLink n) (hl : l∈C) : forcedClippedGroupField n r C v l=1 := by
  simp [forcedClippedGroupField,pin,hl]

lemma forcedClippedGroupField_good (n : ℕ) (r : ℝ) (C : Finset (CoTreeLink n))
    (v : Field n) (l : CoTreeLink n) (hl : l∉C∪groupBad n r v) :
    forcedClippedGroupField n r C v l=v l := by
  have hC : l∉C := fun h => hl (Finset.mem_union_left _ h)
  have hB : l∉groupBad n r v := fun h => hl (Finset.mem_union_right _ h)
  simp only [forcedClippedGroupField,pin,hC,↓reduceIte]
  exact clippedGroupField_good n r v l hB

lemma measurable_forcedClippedGroupField (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi)
    (C : Finset (CoTreeLink n)) : Measurable (forcedClippedGroupField n r C) := by
  apply measurable_pi_lambda
  intro l
  by_cases hl : l∈C
  · simpa only [forcedClippedGroupField,pin,hl,↓reduceIte,Pi.one_apply,Function.comp_def] using (measurable_const (a:=(1:SU2)))
  · simpa only [forcedClippedGroupField,pin,hl,↓reduceIte,Pi.one_apply,Function.comp_def] using
      (measurable_pi_apply l).comp (measurable_clippedGroupField n hrπ)

/-- Every action change caused by forced clipping factors out of a protected
integration region, with no restriction on distant group fields. -/
theorem log_groupWeight_forcedClipped_difference (n : ℕ) (β r : ℝ) (c : CoarseConfig n)
    (u : Field n) (C : Finset (CoTreeLink n)) (v w : Field n)
    (s : Finset (CoTreeLink n)) (hs : s⊆patternGoodRegion n (C∪groupBad n r v)) :
    Real.log (RelativeBackground.groupWeight n β c u (pin sᶜ v w))-
      Real.log (RelativeBackground.groupWeight n β c u (pin sᶜ (forcedClippedGroupField n r C v) w))=
      Real.log (RelativeBackground.groupWeight n β c u v)-Real.log (RelativeBackground.groupWeight n β c u (forcedClippedGroupField n r C v)) := by
  have h := sum_local_difference_pin s (C∪groupBad n r v) coTreePlaquetteSupport
    (fun p => groupPlaquette n β c u p) (groupPlaquette_local n β c u)
    (fun p hp => bad_plaquette_disjoint_goodRegion n (C∪groupBad n r v) s hs p hp)
    v (forcedClippedGroupField n r C v) w (fun l hl => (forcedClippedGroupField_good n r C v l hl).symm)
  simp_rw [log_groupWeight_eq_sum]
  linarith

theorem groupWeight_pin_forcedClipped (n : ℕ) (β r : ℝ) (c : CoarseConfig n)
    (u : Field n) (C : Finset (CoTreeLink n)) (v w : Field n)
    (s : Finset (CoTreeLink n)) (hs : s⊆patternGoodRegion n (C∪groupBad n r v)) :
    RelativeBackground.groupWeight n β c u (pin sᶜ v w)=
      (RelativeBackground.groupWeight n β c u v/RelativeBackground.groupWeight n β c u (forcedClippedGroupField n r C v))*
        RelativeBackground.groupWeight n β c u (pin sᶜ (forcedClippedGroupField n r C v) w) := by
  have h := congrArg Real.exp (log_groupWeight_forcedClipped_difference n β r c u C v w s hs)
  simp only [Real.exp_sub,Real.exp_log (RelativeBackground.groupWeight_pos n β c u _)] at h
  exact (div_eq_iff (RelativeBackground.groupWeight_pos n β c u _).ne').mp h

/-- Exact forced-clipping factorization of the small-Haar marginal. -/
theorem average_smallHaar_forcedClipped (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi) (C : Finset (CoTreeLink n))
    (v : Field n) (s : Finset (CoTreeLink n)) (hs : s⊆patternGoodRegion n (C∪groupBad n r v)) :
    let _ := smallHaar_probability hr hrπ
    average (smallHaar r) sᶜ (RelativeBackground.groupWeight n β c u) v=
      (RelativeBackground.groupWeight n β c u v/RelativeBackground.groupWeight n β c u (forcedClippedGroupField n r C v))*
        average (smallHaar r) sᶜ (RelativeBackground.groupWeight n β c u) (forcedClippedGroupField n r C v) := by
  have := smallHaar_probability hr hrπ
  simp only [average_apply]
  simp_rw [groupWeight_pin_forcedClipped n β r c u C v _ s hs]
  exact integral_const_mul _ _

def forcedCompactField (n : ℕ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (C : Finset (CoTreeLink n)) (v : Field n) : Spatial.CompactField n r :=
  pin C (fun _ => compactZero hr.le) (compactClippedField n hr hrπ v)

lemma forcedCompactField_core (n : ℕ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (C : Finset (CoTreeLink n)) (v : Field n) (l : CoTreeLink n) (hl : l∈C) :
    forcedCompactField n hr hrπ C v l=compactZero hr.le := by
  simp [forcedCompactField,pin,hl]

lemma expField_forcedCompactField (n : ℕ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (C : Finset (CoTreeLink n)) (v : Field n) :
    expField n (closedBallPiInclusion r (forcedCompactField n hr hrπ C v))=forcedClippedGroupField n r C v := by
  funext l
  by_cases hl : l∈C
  · simp [forcedCompactField,forcedClippedGroupField,pin,hl,expField,closedBallPiInclusion,compactZero]
  · have h := congrFun (expField_compactClippedField n hr hrπ v) l
    simpa only [forcedCompactField,forcedClippedGroupField,pin,hl,↓reduceIte,expField,closedBallPiInclusion] using h

/-- A background-dependent core containing every independent link of each
reference plaquette that violates the local curvature hypothesis. -/
def referenceBadCore (n : ℕ) (c : CoarseConfig n) : Finset (CoTreeLink n) :=
  Finset.univ.filter (fun l => ∃p : Plaquette 4 (doubleIndex n),l.val.val∈support p ∧
    RelativeBackground.curvatureRadius<RelativeBackground.curvatureSize n c (referenceField n c) p)

lemma referenceBadCore_admissible (n : ℕ) (c : CoarseConfig n) :
    RelativeBackground.CurvatureAdmissible n c (referenceField n c) (referenceBadCore n c)ᶜ := by
  rintro p ⟨l,hl,hp⟩
  apply le_of_not_gt
  intro hc
  exact (Finset.mem_compl.mp hl) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,hp,hc⟩)

lemma referenceBadCore_witness (n : ℕ) (c : CoarseConfig n) (l : CoTreeLink n)
    (hl : l∈referenceBadCore n c) {β B : ℝ} (hβ : 0<β)
    (hB : 2*B≤β*RelativeBackground.curvatureRadius^2) :
    ∃p : Plaquette 4 (doubleIndex n),l∈coTreePlaquetteSupport p ∧
      B≤β*SU2WilsonAssembly.ScaleTwo.plaquetteAction (lowerSite p.1,p.2) c := by
  obtain ⟨p,hp,hcurv⟩ := (Finset.mem_filter.mp hl).2
  refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,?_⟩
  have hr := RelativeBackground.curvatureRadius_pos
  have he := RelativeBackground.curvatureSize_reference_le n c p
  have hs : RelativeBackground.curvatureRadius^2≤
      (RelativeBackground.curvatureSize n c (referenceField n c) p)^2 := by nlinarith
  have hb := mul_le_mul_of_nonneg_left (hs.trans he) hβ.le
  nlinarith

open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.ConditionalMoments
open Mettapedia.ProbabilityTheory.FiniteWitnesses
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonLocalResponse
open SU2WilsonSmallField SU2WilsonSmallField.Spatial WilsonMaxwellBlock

theorem average_smallHaar_eq_frozenPartition (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u₀ : Field n) {r : ℝ}
    (hr : 0<r) (hrπ : r≤Real.pi) (s : Finset (CoTreeLink n)) (b : LogField n)
    (hb : ∀l∉s,‖b l‖<Real.pi) :
    let _ := smallHaar_probability hr hrπ
    average (smallHaar r) sᶜ (RelativeBackground.groupWeight n β c u₀) (expField n b)=
      Real.exp (-(∑l∈sᶜ,Real.log (haarJacobian (b l))))*
        (∫A in Metric.ball (0 : s → Vector) r,Real.exp (-RelativeBackground.translatedHamiltonian n β c u₀ (freezeCoordinates s b A)))/
          (∫A in Metric.ball (0 : s → Vector) r,productJacobian A) := by
  have := smallHaar_probability hr hrπ
  let μ : Measure (s → Vector) := volume.restrict (Metric.ball 0 r)
  let J := ∫A in Metric.ball (0 : s → Vector) r,productJacobian A
  let C := ∑l∈sᶜ,Real.log (haarJacobian (b l))
  let W := RelativeBackground.frozenGroupWeight n β c u₀ s (expField n b)
  have hm := measurePreserving_pi (fun _ : s => ProbabilityTheory.cond logHaar (Metric.ball (0:Vector) r))
    (fun _ : s => smallHaar r) (fun _ => measurePreserving_smallHaar hrπ)
  have hmap := integral_map (μ := Measure.pi (fun _ : s => ProbabilityTheory.cond logHaar (Metric.ball (0:Vector) r))) hm.measurable.aemeasurable W.continuous.measurable.aestronglyMeasurable
  rw [hm.map_eq,pi_cond_logHaar_ball_eq hr hrπ] at hmap
  dsimp only
  rw [average_apply,integral_pin_compl]
  change (∫u,W u ∂Measure.pi (fun _ : s => smallHaar r))=_
  rw [hmap,integral_tilted]
  have hp : ∀ᵐA ∂μ,0<productJacobian A := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
    apply productJacobian_pos
    intro l hl
    have hn : ‖A‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hA
    simpa only [Metric.mem_ball,dist_zero_right] using ((norm_le_pi_norm A l).trans_lt hn).trans_le hrπ
  have heJ : (∫A,Real.exp (Real.log (productJacobian A)) ∂μ)=J :=
    integral_congr_ae (hp.mono (fun A hA => Real.exp_log hA))
  change (∫A,(Real.exp (Real.log (productJacobian A))/(∫A,Real.exp (Real.log (productJacobian A)) ∂μ))*
    W (fun l => expChart (A l)) ∂μ)=_
  rw [heJ]
  have hprod : (fun A : s → Vector => (Real.exp (Real.log (productJacobian A))/J)*W (fun l => expChart (A l)))=ᵐ[μ]
      (fun A => Real.exp (-C)*Real.exp (-RelativeBackground.translatedHamiltonian n β c u₀ (freezeCoordinates s b A))/J) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
    have ha : ∀l : s,‖A l‖<Real.pi := by
      intro l
      have hn : ‖A‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hA
      exact ((norm_le_pi_norm A l).trans_lt hn).trans_le hrπ
    have hW : W (fun l => expChart (A l))=Real.exp (-β*RelativeBackground.translatedAction n c u₀ (freezeCoordinates s b A)) := by
      change reducedWeight n β c (Function.updateFinset (expField n b) s (fun l => expChart (A l))*u₀)=_
      rw [←expField_freeze]
      exact reducedWeight_eq_exp_action n β c _
    rw [hW]
    have hexp : Real.exp (Real.log (productJacobian A))*Real.exp (-β*RelativeBackground.translatedAction n c u₀ (freezeCoordinates s b A))=
        Real.exp (-C)*Real.exp (-RelativeBackground.translatedHamiltonian n β c u₀ (freezeCoordinates s b A)) := by
      rw [←Real.exp_add,←Real.exp_add]
      congr 1
      simp only [RelativeBackground.translatedHamiltonian,log_productJacobian_freeze_finset s b hb A ha,C]
      ring
    calc
      _ = (Real.exp (Real.log (productJacobian A))*Real.exp (-β*RelativeBackground.translatedAction n c u₀ (freezeCoordinates s b A)))/J := by ring
      _ = _ := by rw [hexp]
  rw [integral_congr_ae hprod,integral_div,integral_const_mul]

/-- Exact conversion of the retained-background small-Haar integral. The held
Jacobian and product reference-volume correction remain explicit. -/
theorem log_average_smallHaar_eq_compactLogNormalizer (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (CoTreeLink n)) (b : CompactField n r) :
    let _ := smallHaar_probability hr hrπ.le
    Real.log (average (smallHaar r) sᶜ (RelativeBackground.groupWeight n β c u) (expField n (closedBallPiInclusion r b)))=
      RelativeBackground.compactLogNormalizer n β c u hr hrπ s b-
        ∑l∈sᶜ,Real.log (haarJacobian (closedBallPiInclusion r b l))+
          (s.card:ℝ)*haarReferenceLogRatio r := by
  have := smallHaar_probability hr hrπ.le
  dsimp only
  have hb : ∀l∉s,‖closedBallPiInclusion r b l‖<Real.pi := fun l _ =>
    ((norm_le_pi_norm _ l).trans (closedBallPiInclusion_norm_le hr.le b)).trans_lt hrπ
  have hJ := integral_productJacobian_ball_pos (ι:=s) hr hrπ.le
  have hpos := average_pos (smallHaar r) sᶜ (RelativeBackground.groupWeight n β c u) (RelativeBackground.groupWeight_pos n β c u) (expField n (closedBallPiInclusion r b))
  rw [average_smallHaar_eq_frozenPartition n β c u hr hrπ.le s _ hb] at hpos ⊢
  have hpos' := mul_pos hpos hJ
  rw [div_mul_cancel₀ _ hJ.ne'] at hpos'
  have hZ := (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hpos'
  rw [Real.log_div (mul_ne_zero (Real.exp_ne_zero _) hZ.ne') hJ.ne',
    Real.log_mul (Real.exp_ne_zero _) hZ.ne',Real.log_exp]
  have he := RelativeBackground.neg_log_average_compact n β c u hr hrπ s b
  change -RelativeBackground.compactLogNormalizer n β c u hr hrπ s b=
    RelativeBackground.frozenLogPartition n β r c u s (closedBallPiInclusion r b)+_ at he
  simp only [RelativeBackground.frozenLogPartition,volume_real_pi_ball_eq_pow hr,Real.log_pow,Fintype.card_coe] at he
  rw [integral_productJacobian_ball_eq_pow hr,Real.log_pow,Fintype.card_coe]
  unfold haarReferenceLogRatio
  linarith

lemma continuous_referenceCurvature (n : ℕ) (p : Plaquette 4 (doubleIndex n)) :
    Continuous (fun c : CoarseConfig n => RelativeBackground.curvatureSize n c (referenceField n c) p) := by
  have href (k : Link 4 (doubleIndex n)) : Continuous (fun c : CoarseConfig n => WilsonBlockGauge.referenceLift c k) := by
    unfold WilsonBlockGauge.referenceLift
    split_ifs <;> fun_prop
  unfold RelativeBackground.curvatureSize RelativeBackground.backgroundPlaquette
  simp only [sectionField_referenceField]
  unfold StrongCouplingCrossing.holonomy
  fun_prop


lemma measurable_referenceBadCore (n : ℕ) : Measurable (referenceBadCore n) := by
  apply measurable_to_countable'
  intro B
  have hm (l : CoTreeLink n) : MeasurableSet {c | l∈referenceBadCore n c} := by
    simp only [referenceBadCore,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro p
    by_cases hp : l.val.val∈support p
    · simpa only [hp,true_and] using
        (isOpen_lt continuous_const (continuous_referenceCurvature n p)).measurableSet
    · simp only [hp,false_and,Set.ofPred_false]
      exact MeasurableSet.empty
  have he : {c | referenceBadCore n c=B}=⋂l : CoTreeLink n,{c | (l∈referenceBadCore n c)↔l∈B} := by
    ext c
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Finset.ext_iff]
  change MeasurableSet {c | referenceBadCore n c=B}
  rw [he]
  apply MeasurableSet.iInter
  intro l
  by_cases hl : l∈B
  · simpa only [hl,iff_true] using hm l
  · simpa only [hl,iff_false,Set.compl_ofPred] using (hm l).compl

theorem heldNormalizer_remote_le (n : ℕ) {β r R : ℝ} (hβ : RelativeBackground.couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤RelativeBackground.chartRadius) (hrπ : r<Real.pi) (c : CoarseConfig n) (u : Field n)
    (H Q : Finset (CoTreeLink n)) (hc : RelativeBackground.CurvatureAdmissible n c u Hᶜ) (j : CoTreeLink n)
    (hHQ : Disjoint H Q) (hjH : j∉H) (hjQ : j∉Q) (b : CompactField n r)
    (hfar : ∀k∈Q,R≤dist j.val.val k.val.val) :
    |RelativeBackground.heldNormalizerAnchor n β c u hr hrπ (H∪Q) j b-RelativeBackground.heldNormalizerAnchor n β c u hr hrπ H j b|≤
      4*β*r^2*RelativeBackground.boundaryPatchDecay R := by
  have h := RelativeBackground.compact_held_patch_logNormalizer_le n hβ hr hrr hrπ c u H {j} Q hc
    (by simpa only [Finset.disjoint_singleton_right] using hjH) hHQ
    (by simpa only [Finset.disjoint_singleton_left] using hjQ) b
  simp only [Finset.union_singleton,Finset.insert_union,Finset.sum_singleton] at h
  have hβ0 := (RelativeBackground.couplingThreshold_pos.trans_le hβ).le
  have hsum : (∑k∈Q,4*β*r^2*RelativeBackground.boundaryPartitionCoefficient*Real.exp (-RelativeBackground.covarianceRate*dist j.val.val k.val.val))≤
      4*β*r^2*RelativeBackground.boundaryPatchDecay R := by
    simp only [mul_assoc (4*β*r^2)]
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (RelativeBackground.sum_boundary_coefficient_le n j Q R hfar) (by positivity)
  have h' := h.trans hsum
  unfold RelativeBackground.heldNormalizerAnchor
  convert h' using 1
  congr 1
  ring

/-- The core is held and clipped throughout every intermediate integral. -/
theorem maskedNormalizerAnchor_localization_le (n : ℕ) {β r R : ℝ} (hβ : RelativeBackground.couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤RelativeBackground.chartRadius) (hrπ : r<Real.pi) (c : CoarseConfig n) (u : Field n)
    (C T : Finset (CoTreeLink n)) (hc : RelativeBackground.CurvatureAdmissible n c u Cᶜ) (hCT : Disjoint C T)
    (j : CoTreeLink n) (hjC : j∉C) (hjT : j∉T) (b : CompactField n r) :
    |RelativeBackground.maskedNormalizerAnchor n β c u hr hrπ C T j b-
      RelativeBackground.maskedNormalizerAnchor n β c u hr hrπ C (T∩SU2WilsonLargeField.coTreeBall R j) j b|≤4*β*r^2*RelativeBackground.boundaryPatchDecay R := by
  let H := C∪(T∩SU2WilsonLargeField.coTreeBall R j)
  let Q := T\SU2WilsonLargeField.coTreeBall R j
  have he : H∪Q=C∪T := by
    ext k
    simp only [H,Q,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    constructor
    · rintro ((hC|⟨hT,_⟩)|⟨hT,_⟩)
      · exact Or.inl hC
      · exact Or.inr hT
      · exact Or.inr hT
    · rintro (hC|hT)
      · exact Or.inl (Or.inl hC)
      · by_cases hk : k∈SU2WilsonLargeField.coTreeBall R j
        · exact Or.inl (Or.inr ⟨hT,hk⟩)
        · exact Or.inr ⟨hT,hk⟩
  have hHQ : Disjoint H Q := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    rcases Finset.mem_union.mp hk with hC|ht
    · exact Finset.disjoint_left.mp hCT hC (Finset.mem_sdiff.mp hk').1
    · exact (Finset.mem_sdiff.mp hk').2 (Finset.mem_inter.mp ht).2
  have hjH : j∉H := by
    intro hj
    rcases Finset.mem_union.mp hj with hj|hj
    · exact hjC hj
    · exact hjT (Finset.mem_inter.mp hj).1
  have hjQ : j∉Q := fun h => hjT (Finset.mem_sdiff.mp h).1
  have hfar : ∀k∈Q,R≤dist j.val.val k.val.val := by
    intro k hk
    have hn := (Finset.mem_sdiff.mp hk).2
    have hn' : ¬dist j.val.val k.val.val≤R := by
      intro hd
      apply hn
      simpa only [SU2WilsonLargeField.coTreeBall,Finset.mem_filter,Finset.mem_univ,true_and,dist_comm] using hd
    exact (lt_of_not_ge hn').le
  have hcH : RelativeBackground.CurvatureAdmissible n c u Hᶜ := hc.mono (by
    intro l hl
    exact Finset.mem_compl.mpr (fun hlC => (Finset.mem_compl.mp hl) (Finset.mem_union_left _ hlC)))
  have h := heldNormalizer_remote_le n hβ hr hrr hrπ c u H Q hcH j hHQ hjH hjQ
    (pin C (fun _ => compactZero hr.le) b) hfar
  simpa only [he,H,RelativeBackground.maskedNormalizerAnchor] using h

/-- Supported shell with the clipped retained-background core unchanged. -/
def maskedNormalizerShell (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C T : Finset (CoTreeLink n))
    (j : CoTreeLink n) (b : CompactField n r) (R : ℝ) (m : ℕ) : ℝ :=
  RelativeBackground.maskedNormalizerAnchor n β c u hr hrπ C (T∩SU2WilsonLargeField.coTreeBall (R+((m+1:ℕ):ℝ)) j) j b-
    RelativeBackground.maskedNormalizerAnchor n β c u hr hrπ C (T∩SU2WilsonLargeField.coTreeBall (R+(m:ℝ)) j) j b

theorem maskedNormalizerShell_local (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (C T T' : Finset (CoTreeLink n)) (j : CoTreeLink n) (b b' : Spatial.CompactField n r)
    {R : ℝ} (hR : 0≤R) (m : ℕ)
    (hmask : T∩SU2WilsonLargeField.coTreeBall (R+((m+1:ℕ):ℝ)) j=T'∩SU2WilsonLargeField.coTreeBall (R+((m+1:ℕ):ℝ)) j)
    (hfield : ∀l∈SU2WilsonLargeField.coTreeBall (R+((m+1:ℕ):ℝ)) j,b l=b' l) :
    maskedNormalizerShell n β c u hr hrπ C T j b R m=maskedNormalizerShell n β c u hr hrπ C T' j b' R m := by
  have hmono : SU2WilsonLargeField.coTreeBall (R+(m:ℝ)) j⊆SU2WilsonLargeField.coTreeBall (R+((m+1:ℕ):ℝ)) j :=
    coTreeBall_mono (by norm_num) j
  have hmask' : T∩SU2WilsonLargeField.coTreeBall (R+(m:ℝ)) j=T'∩SU2WilsonLargeField.coTreeBall (R+(m:ℝ)) j := by
    have h := congrArg (fun S : Finset (CoTreeLink n) => S∩SU2WilsonLargeField.coTreeBall (R+(m:ℝ)) j) hmask
    simpa only [Finset.inter_assoc,Finset.inter_eq_right.mpr hmono] using h
  have hj := coTreeBall_self (by positivity : 0≤R+((m+1:ℕ):ℝ)) j
  have hlocal (U : Finset (CoTreeLink n)) (hU : U⊆SU2WilsonLargeField.coTreeBall (R+((m+1:ℕ):ℝ)) j) :
      RelativeBackground.maskedNormalizerAnchor n β c u hr hrπ C U j b=RelativeBackground.maskedNormalizerAnchor n β c u hr hrπ C U j b' := by
    apply RelativeBackground.maskedNormalizerAnchor_local
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact hfield _ hj
    · exact hfield l (hU hl)
  unfold maskedNormalizerShell
  rw [hlocal _ (Finset.inter_subset_right),hlocal _ (Finset.inter_subset_right.trans hmono),hmask,hmask']

theorem sum_maskedNormalizerShell (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (C T : Finset (CoTreeLink n)) (j : CoTreeLink n) (b : Spatial.CompactField n r) (R : ℝ) (N : ℕ) :
    (∑m∈Finset.range N,maskedNormalizerShell n β c u hr hrπ C T j b R m)=
      RelativeBackground.maskedNormalizerAnchor n β c u hr hrπ C (T∩SU2WilsonLargeField.coTreeBall (R+(N:ℝ)) j) j b-
        RelativeBackground.maskedNormalizerAnchor n β c u hr hrπ C (T∩SU2WilsonLargeField.coTreeBall R j) j b := by
  simpa only [maskedNormalizerShell,Nat.cast_zero,add_zero] using
    Finset.sum_range_sub (fun m : ℕ => RelativeBackground.maskedNormalizerAnchor n β c u hr hrπ C (T∩SU2WilsonLargeField.coTreeBall (R+(m:ℝ)) j) j b) N

theorem maskedNormalizerAnchor_eq_shell_sum (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (C T : Finset (CoTreeLink n)) (j : CoTreeLink n) (b : Spatial.CompactField n r) (R : ℝ) (N : ℕ)
    (hcover : ∀k∈T,dist j.val.val k.val.val≤R+(N:ℝ)) :
    RelativeBackground.maskedNormalizerAnchor n β c u hr hrπ C T j b=
      RelativeBackground.maskedNormalizerAnchor n β c u hr hrπ C (T∩SU2WilsonLargeField.coTreeBall R j) j b+
        ∑m∈Finset.range N,maskedNormalizerShell n β c u hr hrπ C T j b R m := by
  rw [sum_maskedNormalizerShell]
  have hT : T∩SU2WilsonLargeField.coTreeBall (R+(N:ℝ)) j=T := Finset.inter_eq_left.mpr
    (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcover k hk⟩)
  rw [hT]
  ring


theorem abs_maskedNormalizerShell_le (n : ℕ) {β r : ℝ} (hβ : RelativeBackground.couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤RelativeBackground.chartRadius) (hrπ : r<Real.pi) (c : CoarseConfig n) (u : Field n)
    (C T : Finset (CoTreeLink n)) (hc : RelativeBackground.CurvatureAdmissible n c u Cᶜ) (hCT : Disjoint C T)
    (j : CoTreeLink n) (hjC : j∉C) (hjT : j∉T) (b : CompactField n r) (R : ℝ) (m : ℕ) :
    |maskedNormalizerShell n β c u hr hrπ C T j b R m|≤8*β*r^2*RelativeBackground.boundaryPatchDecay (R+(m:ℝ)) := by
  have h1 := maskedNormalizerAnchor_localization_le n (R:=R+(m:ℝ)) hβ hr hrr hrπ c u C T hc hCT j hjC hjT b
  have h2 := maskedNormalizerAnchor_localization_le n (R:=R+((m+1:ℕ):ℝ)) hβ hr hrr hrπ c u C T hc hCT j hjC hjT b
  have hβ0 := (RelativeBackground.couplingThreshold_pos.trans_le hβ).le
  have hg : RelativeBackground.boundaryPatchDecay (R+((m+1:ℕ):ℝ))≤RelativeBackground.boundaryPatchDecay (R+(m:ℝ)) := by
    unfold RelativeBackground.boundaryPatchDecay
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) RelativeBackground.boundaryPatchCoefficient_pos.le
    have hη := RelativeBackground.boundaryRate_pos
    norm_num only [Nat.cast_add,Nat.cast_one]
    nlinarith
  have h3 := h2.trans (mul_le_mul_of_nonneg_left hg (by positivity : 0≤4*β*r^2))
  unfold maskedNormalizerShell
  calc
    _ = |(RelativeBackground.maskedNormalizerAnchor n β c u hr hrπ C T j b-
          RelativeBackground.maskedNormalizerAnchor n β c u hr hrπ C (T∩SU2WilsonLargeField.coTreeBall (R+(m:ℝ)) j) j b)-
        (RelativeBackground.maskedNormalizerAnchor n β c u hr hrπ C T j b-
          RelativeBackground.maskedNormalizerAnchor n β c u hr hrπ C (T∩SU2WilsonLargeField.coTreeBall (R+((m+1:ℕ):ℝ)) j) j b)| := by congr 1;ring
    _ ≤_ := (abs_sub _ _).trans (by nlinarith)

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge WilsonMaxwellBlock SU2WilsonBlockPilot
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.ConditionalMoments

def coarsePlaquetteLabel {n : ℕ} (p : Plaquette 4 (doubleIndex n)) : Plaquette 4 n := (lowerSite p.1,p.2)

/-- Fine plaquette labels sharing a coarse base and orientation have at most
sixteen parity corners, uniformly on the periodic torus. -/
lemma card_coarsePlaquetteLabel_image (n : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    T.card≤16*(T.image coarsePlaquetteLabel).card := by
  let f : T → {q // q∈T.image coarsePlaquetteLabel} × Cell.Corner :=
    fun p => (⟨coarsePlaquetteLabel p.val,Finset.mem_image.mpr ⟨p.val,p.property,rfl⟩⟩,parity p.val.1)
  have hf : Function.Injective f := by
    intro p q he
    have hbase : lowerSite p.val.1=lowerSite q.val.1 := congrArg (fun z => z.1.val.1) he
    have hplane : p.val.2=q.val.2 := congrArg (fun z => z.1.val.2) he
    have hpar : parity p.val.1=parity q.val.1 := congrArg Prod.snd he
    apply Subtype.ext
    apply Prod.ext _ hplane
    calc
      p.val.1=embed (lowerSite p.val.1) (Cell.corner (parity p.val.1)) := (embed_lowerSite_parity _).symm
      _=embed (lowerSite q.val.1) (Cell.corner (parity q.val.1)) := by rw [hbase,hpar]
      _=q.val.1 := embed_lowerSite_parity _
  have h:=Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe,Fintype.card_prod,Cell.Corner,Fintype.card_fun,Fintype.card_fin,
    show (2:ℕ)^4=16 by norm_num,mul_comm] using h

/-- Joint costs remain exponential when retained witnesses are labelled by
fine plaquettes. The sixteen-fold coarse projection loss is explicit. -/
theorem replica_fineWitness_bad_le (n : ℕ) {β ρ : ℝ} (hβ : 0<β) (hρ : 0≤ρ)
    (S : Finset (CoTreeLink n)) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (replicaLaw n β).real {z | (∀l∈S,relativeThreshold ρ≤β*relativeReplicaSquare n l z) ∧
      (∀p∈T,retainedThreshold ρ≤β*plaquetteAction (coarsePlaquetteLabel p) z.1)}≤
      Real.exp (-(ρ/16)*((S.card:ℝ)+T.card)) := by
  have h:=replica_mixed_bad_le_exp ρ n hβ S (T.image coarsePlaquetteLabel)
  simp only [Finset.forall_mem_image] at h
  apply h.trans
  apply Real.exp_le_exp.mpr
  have hc : (T.card:ℝ)≤16*((T.image coarsePlaquetteLabel).card:ℝ) := by exact_mod_cast card_coarsePlaquetteLabel_image n T
  have hs : (0:ℝ)≤S.card := Nat.cast_nonneg _
  nlinarith

/-- Absolute physical marks retain the same original shared-background law;
only the proved square-root and coarse-label multiplicity losses are paid. -/
theorem replica_marked_fineWitness_bad_le (n : ℕ) {β ρ : ℝ} (hβ : 0<β) (hρ : 0≤ρ)
    (p q : Plaquette 4 (doubleIndex n)) (S : Finset (CoTreeLink n))
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    ((replicaLaw n β).withDensity (fun z => ENNReal.ofReal |replicaPlaquetteMark n β p q z|)).real
      {z | (∀l∈S,relativeThreshold ρ≤β*relativeReplicaSquare n l z) ∧
        (∀v∈T,retainedThreshold ρ≤β*plaquetteAction (coarsePlaquetteLabel v) z.1)}≤
      replicaMarkBudget*Real.exp (-(ρ/32)*((S.card:ℝ)+T.card)) := by
  have h:=replica_marked_mixed_bad_le ρ n hβ p q S (T.image coarsePlaquetteLabel)
  simp only [Finset.forall_mem_image] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) replicaMarkBudget_pos.le
  have hc : (T.card:ℝ)≤16*((T.image coarsePlaquetteLabel).card:ℝ) := by exact_mod_cast card_coarsePlaquetteLabel_image n T
  have hs : (0:ℝ)≤S.card := Nat.cast_nonneg _
  nlinarith



/-! ## Exact shared-background pair reconstruction -/
open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonBlockElimination CompactTransferGap WilsonBlockGauge SU2WilsonSmallField.RelativeBackground
open Mettapedia.ProbabilityTheory.ConditionalMoments
open scoped ENNReal

abbrev PairField (n : ℕ) := CoTreeLink n → SU2 × SU2

def pairFieldEquiv (n : ℕ) : Field n × Field n ≃ᵐ PairField n :=
  (MeasurableEquiv.arrowProdEquivProdArrow SU2 SU2 (CoTreeLink n)).symm
lemma measurePreserving_pairFieldEquiv (n : ℕ) :
    MeasurePreserving (fun p : Field n × Field n => pairFieldEquiv n p)
      ((volume : Measure (Field n)).prod (volume : Measure (Field n)))
      (Measure.pi fun _ : CoTreeLink n => (volume : Measure SU2).prod (volume : Measure SU2)) :=
  (volume_measurePreserving_arrowProdEquivProdArrow SU2 SU2 (CoTreeLink n)).symm
lemma continuous_pairFieldEquiv (n : ℕ) : Continuous (pairFieldEquiv n) := by
  change Continuous (fun p : Field n × Field n => fun l => (p.1 l,p.2 l))
  fun_prop

def pairGood (r : ℝ) : Set (SU2 × SU2) := chartBall r ×ˢ chartBall r
lemma measurableSet_pairGood {r : ℝ} (hrπ : r≤Real.pi) : MeasurableSet (pairGood r) :=
  (measurableSet_chartBall hrπ).prod (measurableSet_chartBall hrπ)
lemma cond_pairGood (r : ℝ) : ProbabilityTheory.cond (su2Haar.prod su2Haar) (pairGood r)=
    (smallHaar r).prod (smallHaar r) :=
  cond_prod_rectangle su2Haar su2Haar (chartBall r) (chartBall r)
lemma pairGood_probability {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi) :
    IsProbabilityMeasure (ProbabilityTheory.cond (su2Haar.prod su2Haar) (pairGood r)) := by
  rw [cond_pairGood]
  have := smallHaar_probability hr hrπ
  infer_instance
lemma pairBad_probability {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) :
    IsProbabilityMeasure (ProbabilityTheory.cond (su2Haar.prod su2Haar) (pairGood r)ᶜ) := by
  apply ProbabilityTheory.cond_isProbabilityMeasure
  apply ne_of_gt
  have hsub : (chartBall r)ᶜ ×ˢ (Set.univ : Set SU2)⊆(pairGood r)ᶜ := by
    intro p hp hg
    exact hp.1 hg.1
  have hpos : 0<(su2Haar.prod su2Haar) ((chartBall r)ᶜ ×ˢ (Set.univ : Set SU2)) := by
    rw [Measure.prod_prod,measure_univ,mul_one]
    exact chartBall_compl_pos hr.le hrπ
  exact hpos.trans_le (measure_mono hsub)

/-- Both actual Wilson factors share the same retained field. -/
def pairWeight (n : ℕ) (β : ℝ) (c : CoarseConfig n) : C(PairField n,ℝ) :=
  ⟨fun v => groupWeight n β c (referenceField n c) (fun l => (v l).1)*
    groupWeight n β c (referenceField n c) (fun l => (v l).2),by
    have hp : Continuous (fun v : PairField n => fun l => (v l).1) := by fun_prop
    have hq : Continuous (fun v : PairField n => fun l => (v l).2) := by fun_prop
    have hc := (groupWeight n β c (referenceField n c)).continuous
    have h := (hc.comp hp).mul (hc.comp hq)
    exact h⟩
lemma pairWeight_pos (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : PairField n) : 0<pairWeight n β c v :=
  mul_pos (groupWeight_pos n β c _ _) (groupWeight_pos n β c _ _)

lemma integral_pairWeight (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    (∫v,pairWeight n β c v)=(coarseDensity n β c)^2 := by
  change (∫v,pairWeight n β c v ∂Measure.pi fun _ : CoTreeLink n =>
    (volume : Measure SU2).prod (volume : Measure SU2))=_
  rw [←(measurePreserving_pairFieldEquiv n).integral_comp (pairFieldEquiv n).measurableEmbedding (pairWeight n β c)]
  change (∫p : Field n × Field n,groupWeight n β c (referenceField n c) p.1*
    groupWeight n β c (referenceField n c) p.2 ∂volume.prod volume)=_
  rw [integral_prod_mul,integral_groupWeight,pow_two]

def pairLogDensity (n : ℕ) (β : ℝ) (p : CoarseConfig n × PairField n) : ℝ :=
  logGroupDensity n β (p.1,fun l => (p.2 l).1)+logGroupDensity n β (p.1,fun l => (p.2 l).2)-
    Real.log (coarseDensity n β p.1)
lemma continuous_pairLogDensity (n : ℕ) (β : ℝ) : Continuous (pairLogDensity n β) := by
  apply Continuous.sub
  · apply Continuous.add
    · exact (continuous_logGroupDensity n β).comp (by fun_prop)
    · exact (continuous_logGroupDensity n β).comp (by fun_prop)
  · exact ((coarseDensity n β).continuous.comp continuous_fst).log (fun p => (coarseDensity_pos n β p.1).ne')
lemma exp_pairLogDensity (n : ℕ) (β : ℝ) (p : CoarseConfig n × PairField n) :
    Real.exp (pairLogDensity n β p)=pairWeight n β p.1 p.2/coarseDensity n β p.1 := by
  simp only [pairLogDensity,Real.exp_sub,Real.exp_add,logGroupDensity,
    Real.exp_log (groupWeight_pos n β _ _ _),Real.exp_log (coarseDensity_pos n β _),pairWeight,ContinuousMap.coe_mk]

def pairReplicaLaw (n : ℕ) (β : ℝ) : Measure (CoarseConfig n × PairField n) :=
  (volume : Measure (CoarseConfig n × PairField n)).tilted (pairLogDensity n β)
instance pairReplicaLaw_probability (n : ℕ) (β : ℝ) : IsProbabilityMeasure (pairReplicaLaw n β) :=
  isProbabilityMeasure_tilted (IntegralKernel.integrable_continuous_fun _ (continuous_pairLogDensity n β).rexp)

lemma measurePreserving_pair_groupReplicaLaw (n : ℕ) (β : ℝ) :
    MeasurePreserving (fun p : CoarseConfig n × (Field n × Field n) => (p.1,pairFieldEquiv n p.2))
      (groupReplicaLaw n β) (pairReplicaLaw n β) := by
  have hm := (MeasurePreserving.id (volume : Measure (CoarseConfig n))).prod (measurePreserving_pairFieldEquiv n)
  have h:=measurePreserving_tilted_measurable hm (pairLogDensity n β) (continuous_pairLogDensity n β).measurable
  have he : pairLogDensity n β ∘ Prod.map id (pairFieldEquiv n)=
      sharedReplicaLogWeight volume (logGroupDensity n β) := by
    funext p
    simp only [Function.comp_apply,Prod.map_apply,id_eq,pairLogDensity,pairFieldEquiv,
      sharedReplicaLogWeight,fiberLogPartition_logGroupDensity]
    rfl
  rw [he] at h
  exact h

lemma integral_exp_pairLogDensity (n : ℕ) (β : ℝ) :
    (∫p,Real.exp (pairLogDensity n β p))=∫U,fineDensity n β U := by
  rw [Measure.volume_eq_prod,integral_prod _
    (IntegralKernel.integrable_continuous_fun _ (continuous_pairLogDensity n β).rexp)]
  simp_rw [exp_pairLogDensity,integral_div,integral_pairWeight]
  have he (c : CoarseConfig n) : (coarseDensity n β c)^2/coarseDensity n β c=coarseDensity n β c := by
    rw [pow_two,mul_div_cancel_right₀ _ (coarseDensity_pos n β c).ne']
  simp_rw [he]
  exact partition_preserved n β

/-- The joint law still has one inverse conditional partition, even after
pairing coordinates and reducing redundant gauge variables. -/
theorem pairReplicaLaw_eq (n : ℕ) (β : ℝ) :
    pairReplicaLaw n β=volume.withDensity (fun p => ENNReal.ofReal
      (pairWeight n β p.1 p.2/(coarseDensity n β p.1*(∫U,fineDensity n β U)))) := by
  unfold pairReplicaLaw Measure.tilted
  rw [integral_exp_pairLogDensity]
  congr 1
  funext p
  rw [exp_pairLogDensity,div_div]

open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonBlockGauge
open SU2WilsonSmallField.RelativeBackground WilsonLocalResponse

/-- The common mask is invariant under every coordinatewise replica exchange. -/
def pairBad (n : ℕ) (r : ℝ) (v : PairField n) : Finset (CoTreeLink n) := CoordinatePattern.bad (pairGood r) v
lemma pairBad_eq (n : ℕ) (r : ℝ) (v : PairField n) :
    pairBad n r v=replicaBad n r (fun l => (v l).1,fun l => (v l).2) := by
  ext l
  simp only [pairBad,CoordinatePattern.bad,pairGood,Finset.mem_filter,Finset.mem_univ,true_and,
    Set.mem_prod,not_and_or,replicaBad,Finset.mem_union,groupBad]

def pairSwap (n : ℕ) (S : Finset (CoTreeLink n)) (v : PairField n) : PairField n :=
  fun l => if l∈S then (v l).swap else v l
lemma pairBad_swap (n : ℕ) (r : ℝ) (S : Finset (CoTreeLink n)) (v : PairField n) :
    pairBad n r (pairSwap n S v)=pairBad n r v := by
  ext l
  simp only [pairBad,CoordinatePattern.bad,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases hl : l∈S
  · change (if l∈S then (v l).swap else v l)∉pairGood r ↔ v l∉pairGood r
    rw [ite_eq_left hl]
    change (¬((v l).2∈chartBall r ∧ (v l).1∈chartBall r)) ↔
      ¬((v l).1∈chartBall r ∧ (v l).2∈chartBall r)
    exact not_congr and_comm
  · simp only [pairSwap,hl,↓reduceIte]
lemma measurePreserving_pairSwap (n : ℕ) (S : Finset (CoTreeLink n)) :
    MeasurePreserving (pairSwap n S) (volume : Measure (PairField n)) volume := by
  change MeasurePreserving (fun v : PairField n => fun l => if l∈S then (v l).swap else v l)
    (Measure.pi fun _ : CoTreeLink n => (su2Haar.prod su2Haar))
    (Measure.pi fun _ : CoTreeLink n => (su2Haar.prod su2Haar))
  apply measurePreserving_pi (fun _ : CoTreeLink n => (su2Haar.prod su2Haar))
    (fun _ : CoTreeLink n => (su2Haar.prod su2Haar))
    (f:=fun l (z : SU2 × SU2) => if l∈S then z.swap else z)
  intro l
  by_cases hl : l∈S
  · simp only [hl,↓reduceIte]
    exact Measure.measurePreserving_swap
  · simp only [hl,↓reduceIte]
    exact MeasurePreserving.id (su2Haar.prod su2Haar)

/-- Conditional pair law at one fixed retained background. -/
def pairConditionalLaw (n : ℕ) (β : ℝ) (c : CoarseConfig n) : Measure (PairField n) :=
  volume.tilted (fun v => Real.log (pairWeight n β c v))
instance pairConditionalLaw_probability (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    IsProbabilityMeasure (pairConditionalLaw n β c) := by
  apply isProbabilityMeasure_tilted
  simpa only [Real.exp_log (pairWeight_pos n β c _)] using (integrable_continuous volume (pairWeight n β c))

lemma measurePreserving_pair_conditionalLaw (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    MeasurePreserving (pairFieldEquiv n)
      ((groupLaw n β c (referenceField n c)).prod (groupLaw n β c (referenceField n c)))
      (pairConditionalLaw n β c) := by
  have hm:=measurePreserving_pairFieldEquiv n
  have h:=measurePreserving_tilted_measurable hm (fun v => Real.log (pairWeight n β c v))
    (pairWeight n β c).continuous.measurable.log
  have he : (fun v => Real.log (pairWeight n β c v)) ∘ pairFieldEquiv n=
      (fun p : Field n × Field n => logGroupDensity n β (c,p.1)+logGroupDensity n β (c,p.2)) := by
    funext p
    change Real.log (groupWeight n β c (referenceField n c) p.1*groupWeight n β c (referenceField n c) p.2)=_
    rw [Real.log_mul (groupWeight_pos n β c _ _).ne' (groupWeight_pos n β c _ _).ne']
    rfl
  rw [he] at h
  have hf:=sharedReplica_fiber (volume : Measure (Field n)) (logGroupDensity n β)
    (continuous_logGroupDensity n β) c
  change (volume.prod volume).tilted
    (fun p : Field n × Field n => (logGroupDensity n β (c,p.1)+logGroupDensity n β (c,p.2))+
      (-fiberLogPartition volume (logGroupDensity n β) c))=_ at hf
  rw [tilted_add_const,←groupLaw_eq_tilted_logGroupDensity] at hf
  rw [hf] at h
  exact h

/-- The paired conditional representation is exact before the coarse average. -/
theorem integral_pairReplicaLaw (n : ℕ) (β : ℝ)
    (F : CoarseConfig n × PairField n → ℝ) (hF : Measurable F) (C : ℝ) (hFC : ∀p,‖F p‖≤C) :
    (∫p,F p ∂pairReplicaLaw n β)=∫c,∫v,F (c,v) ∂pairConditionalLaw n β c ∂coarseLaw n β := by
  have hm:=measurePreserving_pair_groupReplicaLaw n β
  have he:=integral_map (μ:=groupReplicaLaw n β) hm.measurable.aemeasurable hF.aestronglyMeasurable
  rw [hm.map_eq] at he
  rw [he,integral_groupReplicaLaw n β (fun p => F (p.1,pairFieldEquiv n p.2))
    (hF.comp hm.measurable) C (fun p => hFC (p.1,pairFieldEquiv n p.2))]
  apply integral_congr_ae
  apply ae_of_all
  intro c
  have hc:=measurePreserving_pair_conditionalLaw n β c
  have hcF : Measurable (fun v => F (c,v)) := hF.comp (measurable_const.prodMk measurable_id)
  have hcI:=integral_map (μ:=(groupLaw n β c (referenceField n c)).prod (groupLaw n β c (referenceField n c)))
    hc.measurable.aemeasurable hcF.aestronglyMeasurable
  rw [hc.map_eq] at hcI
  exact hcI.symm

/-- Exact elimination of a common good region, leaving the original pair
pattern and all held physical coordinates available. -/
def pairEliminatedWeight (n : ℕ) (β : ℝ) (c : CoarseConfig n) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (v : PairField n) : ℝ :=
  let _ := pairGood_probability hr hrπ.le
  CoordinatePattern.eliminatedWeight (su2Haar.prod su2Haar) (pairGood r) s (pairWeight n β c) v

def pairEliminatedLaw (n : ℕ) (β : ℝ) (c : CoarseConfig n) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) : Measure (PairField n) :=
  volume.tilted (fun v => Real.log (pairEliminatedWeight n β c hr hrπ s v))

lemma integral_pairEliminatedWeight (n : ℕ) (β : ℝ) (c : CoarseConfig n) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (hs : ∀B,Disjoint (s B) B) :
    (∫v,pairEliminatedWeight n β c hr hrπ s v)=(coarseDensity n β c)^2 := by
  have := pairGood_probability hr hrπ.le
  have := pairBad_probability hr hrπ
  have h:=CoordinatePattern.integral_eliminatedWeight (su2Haar.prod su2Haar) (pairGood r)
    (measurableSet_pairGood hrπ.le) s hs (pairWeight n β c)
  have hμ : (Measure.pi fun _ : CoTreeLink n => su2Haar.prod su2Haar)=(volume : Measure (PairField n)) := rfl
  rw [hμ] at h
  exact h.trans (integral_pairWeight n β c)

lemma pairEliminatedLaw_probability (n : ℕ) (β : ℝ) (c : CoarseConfig n) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) : IsProbabilityMeasure (pairEliminatedLaw n β c hr hrπ s) := by
  have := pairGood_probability hr hrπ.le
  have := pairBad_probability hr hrπ
  exact CoordinatePattern.eliminatedLaw_probability _ _ (measurableSet_pairGood hrπ.le) s
    (pairWeight n β c) (pairWeight_pos n β c)

/-- Patternwise retained moments preserve the original conditional Wilson pair
law; the bad-coordinate reference is not split into independent replicas. -/
theorem setIntegral_pairEliminatedLaw_pattern (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (hs : ∀B,Disjoint (s B) B)
    (F : C(PairField n,ℝ)) (B : Finset (CoTreeLink n)) (hF : DependsOn (s B)ᶜ F) :
    (∫v in {v | pairBad n r v=B},F v ∂pairEliminatedLaw n β c hr hrπ s)=
      ∫v in {v | pairBad n r v=B},F v ∂pairConditionalLaw n β c := by
  have := pairGood_probability hr hrπ.le
  have := pairBad_probability hr hrπ
  exact CoordinatePattern.setIntegral_eliminatedLaw_pattern _ _ (measurableSet_pairGood hrπ.le) s hs
    (pairWeight n β c) F (pairWeight_pos n β c) B hF


end Retained

lemma coTreePlaquette_incidence_le (n : ℕ) (j : CoTreeLink n) :
    Fintype.card {p : Plaquette 4 (doubleIndex n) // j∈coTreePlaquetteSupport p}≤64 := by
  have h:=card_incident_le 4 (doubleIndex n) j.val.val
  simpa only [Fintype.card_subtype,coTreePlaquetteSupport,Finset.mem_filter,
    Finset.mem_univ,true_and,show 4*(4*4)=64 by norm_num] using h

/-- Enlarging all plaquette supports pays both the entire enlarged support
and the number of supports incident to the observation link. -/
lemma sum_plaquetteBall_card_incidence_le (n : ℕ) {a : ℝ} (ha : 0<a) (t : ℝ) (x : CoTreeLink n) :
    (∑p : Plaquette 4 (doubleIndex n),
      if x∈(coTreePlaquetteSupport p).biUnion (coTreeBall t) then
        (((coTreePlaquetteSupport p).biUnion (coTreeBall t)).card:ℝ) else 0)≤
      256*(Real.exp (a*t)*exponentialVolumeBound 4 a)^2 := by
  let C := Real.exp (a*t)*exponentialVolumeBound 4 a
  have hC : 0≤C := by dsimp [C,exponentialVolumeBound];positivity
  have hc (p : Plaquette 4 (doubleIndex n)) :
      (((coTreePlaquetteSupport p).biUnion (coTreeBall t)).card:ℝ)≤4*C := by
    calc
      _ ≤∑j∈coTreePlaquetteSupport p,((coTreeBall t j).card:ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le :
          ((coTreePlaquetteSupport p).biUnion (coTreeBall t)).card≤∑j∈coTreePlaquetteSupport p,(coTreeBall t j).card)
      _ ≤∑j∈coTreePlaquetteSupport p,C :=
        Finset.sum_le_sum (fun j _ => card_coTreeBall_le_weighted ha t j)
      _ =((coTreePlaquetteSupport p).card:ℝ)*C := by simp
      _ ≤4*C := mul_le_mul_of_nonneg_right (by exact_mod_cast card_coTreePlaquetteSupport_le p) hC
  let f := fun j : CoTreeLink n => if x∈coTreeBall t j then (1:ℝ) else 0
  have hf : ∀j,0≤f j := by intro j;dsimp [f];split_ifs <;> norm_num
  have hs : (∑p : Plaquette 4 (doubleIndex n),∑j∈coTreePlaquetteSupport p,f j)≤64*C := by
    have h:=Mettapedia.ProbabilityTheory.FiniteWitnesses.sum_neighborhoods_le_incidence
      (fun p : Plaquette 4 (doubleIndex n) => coTreePlaquetteSupport p) f hf
      (coTreePlaquette_incidence_le n) Finset.univ
    apply h.trans
    apply (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hf j))
      (show (0:ℝ)≤64 by norm_num)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤64)
    have he : (Finset.univ.filter (fun j : CoTreeLink n => x∈coTreeBall t j))=coTreeBall t x := by
      ext j
      simp only [coTreeBall,Finset.mem_filter,Finset.mem_univ,true_and,dist_comm]
    change (∑j : CoTreeLink n,if x∈coTreeBall t j then (1:ℝ) else 0)≤C
    rw [←Finset.sum_filter,he]
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using card_coTreeBall_le_weighted ha t x
  calc
    _ ≤∑p : Plaquette 4 (doubleIndex n),(4*C)*(∑j∈coTreePlaquetteSupport p,f j) := by
      apply Finset.sum_le_sum
      intro p _
      split_ifs with hp
      · obtain ⟨j,hj,hjx⟩:=Finset.mem_biUnion.mp hp
        have h1 : (1:ℝ)≤∑j∈coTreePlaquetteSupport p,f j := by
          have h:=Finset.single_le_sum (fun k _ => hf k) hj
          simpa only [f,ite_eq_left hjx] using h
        exact (hc p).trans (le_mul_of_one_le_right (mul_nonneg (by norm_num) hC) h1)
      · exact mul_nonneg (mul_nonneg (by norm_num) hC) (Finset.sum_nonneg (fun j _ => hf j))
    _ =(4*C)*(∑p : Plaquette 4 (doubleIndex n),∑j∈coTreePlaquetteSupport p,f j) := (Finset.mul_sum _ _ _).symm
    _ ≤(4*C)*(64*C) := mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num) hC)
    _ =_ := by dsimp [C];ring

namespace Retained


open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonBlockGauge
open SU2WilsonSmallField.RelativeBackground WilsonLocalResponse
open Mettapedia.ProbabilityTheory.ConditionalMoments
open scoped ENNReal

/-- The actual unnormalized shared-background density, including one inverse
conditional partition. -/
def jointPairWeight (n : ℕ) (β : ℝ) : C(CoarseConfig n × PairField n,ℝ) :=
  ⟨fun p => Real.exp (pairLogDensity n β p),(continuous_pairLogDensity n β).rexp⟩
lemma jointPairWeight_pos (n : ℕ) (β : ℝ) (p : CoarseConfig n × PairField n) :
    0<jointPairWeight n β p := Real.exp_pos _

/-- A background-dependent protected region retains the physical mark support
and a collar around both the bad reference curvature and the common pair mask. -/
def relativeMarkedGoodRegion (n : ℕ) (K : Finset (CoTreeLink n)) (c : CoarseConfig n)
    (B : Finset (CoTreeLink n)) : Finset (CoTreeLink n) :=
  markedGoodRegion n K (referenceBadCore n c∪B)
lemma relativeMarkedGoodRegion_disjoint (n : ℕ) (K : Finset (CoTreeLink n))
    (c : CoarseConfig n) (B : Finset (CoTreeLink n)) : Disjoint (relativeMarkedGoodRegion n K c B) B :=
  (markedGoodRegion_disjoint n K (referenceBadCore n c∪B)).mono_right Finset.subset_union_right
lemma measurable_relativeMarkedGoodRegion (n : ℕ) (K B D : Finset (CoTreeLink n)) :
    MeasurableSet {c | relativeMarkedGoodRegion n K c B=D} := by
  have hm : Measurable (fun C : Finset (CoTreeLink n) => markedGoodRegion n K (C∪B)) :=
    measurable_of_countable _
  exact (measurableSet_singleton D).preimage (hm.comp (measurable_referenceBadCore n))
lemma relativeMarkedGoodRegion_holds (n : ℕ) (K B : Finset (CoTreeLink n)) (c : CoarseConfig n) :
    K⊆(relativeMarkedGoodRegion n K c B)ᶜ := by
  intro l hl
  exact Finset.mem_compl.mpr (fun h => (Finset.mem_sdiff.mp h).2 hl)

/-- Exact joint law after the same selected good coordinates are integrated
in both replicas. The actual coarse marginal is retained. -/
def pairEliminatedReplicaLaw (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : CoarseConfig n → Finset (CoTreeLink n) → Finset (CoTreeLink n)) :
    Measure (CoarseConfig n × PairField n) :=
  let _ := pairGood_probability hr hrπ.le
  let _ := pairBad_probability hr hrπ
  CoordinatePattern.jointEliminatedLaw volume (su2Haar.prod su2Haar) (pairGood r) s (jointPairWeight n β)

lemma pairEliminatedReplicaLaw_probability (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : CoarseConfig n → Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (hs : ∀B D,MeasurableSet {c | s c B=D}) : IsProbabilityMeasure (pairEliminatedReplicaLaw n β hr hrπ s) := by
  have := pairGood_probability hr hrπ.le
  have := pairBad_probability hr hrπ
  exact CoordinatePattern.jointEliminatedLaw_probability _ _ _ (measurableSet_pairGood hrπ.le)
    s hs (jointPairWeight n β) (jointPairWeight_pos n β)

lemma jointEliminatedWeight_eq_pair (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : CoarseConfig n → Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (p : CoarseConfig n × PairField n) :
    let _ := pairGood_probability hr hrπ.le
    CoordinatePattern.jointEliminatedWeight (su2Haar.prod su2Haar) (pairGood r) s (jointPairWeight n β) p=
      pairEliminatedWeight n β p.1 hr hrπ (s p.1) p.2/coarseDensity n β p.1 := by
  have := pairGood_probability hr hrπ.le
  dsimp only [CoordinatePattern.jointEliminatedWeight,CoordinatePattern.eliminatedWeight]
  simp only [average_apply,CoordinatePattern.fiberWeight,ContinuousMap.coe_mk,jointPairWeight,exp_pairLogDensity]
  rw [integral_div]
  rfl

theorem pairEliminatedReplicaLaw_eq (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : CoarseConfig n → Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (hs : ∀B D,MeasurableSet {c | s c B=D}) (hsB : ∀c B,Disjoint (s c B) B) :
    pairEliminatedReplicaLaw n β hr hrπ s=volume.withDensity (fun p => ENNReal.ofReal
      (pairEliminatedWeight n β p.1 hr hrπ (s p.1) p.2/(coarseDensity n β p.1*(∫U,fineDensity n β U)))) := by
  have := pairGood_probability hr hrπ.le
  have := pairBad_probability hr hrπ
  unfold pairEliminatedReplicaLaw CoordinatePattern.jointEliminatedLaw Measure.tilted
  simp only [Real.exp_log (CoordinatePattern.jointEliminatedWeight_pos
    (su2Haar.prod su2Haar) (pairGood r) s (jointPairWeight n β) (jointPairWeight_pos n β) _)]
  rw [CoordinatePattern.integral_jointEliminatedWeight volume (su2Haar.prod su2Haar) (pairGood r)
    (measurableSet_pairGood hrπ.le) s hs hsB (jointPairWeight n β)]
  change volume.withDensity (fun p => ENNReal.ofReal
    (CoordinatePattern.jointEliminatedWeight (su2Haar.prod su2Haar) (pairGood r) s (jointPairWeight n β) p/
      (∫p,jointPairWeight n β p)))=_
  change volume.withDensity (fun p => ENNReal.ofReal
    (CoordinatePattern.jointEliminatedWeight (su2Haar.prod su2Haar) (pairGood r) s (jointPairWeight n β) p/
      (∫p,Real.exp (pairLogDensity n β p))))=_
  rw [integral_exp_pairLogDensity]
  congr 1
  funext p
  rw [jointEliminatedWeight_eq_pair n β hr hrπ s p,div_div]

/-- Coarse events and exact pair patterns retain every held physical moment
under the actual generated joint law. -/
theorem setIntegral_pairEliminatedReplicaLaw_pattern (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi)
    (s : CoarseConfig n → Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (hs : ∀B D,MeasurableSet {c | s c B=D}) (hsB : ∀c B,Disjoint (s c B) B)
    (F : C(CoarseConfig n × PairField n,ℝ)) (U : Set (CoarseConfig n)) (hU : MeasurableSet U)
    (B : Finset (CoTreeLink n)) (hF : ∀c,DependsOn (s c B)ᶜ (fun v => F (c,v))) :
    (∫p in U ×ˢ {v | pairBad n r v=B},F p ∂pairEliminatedReplicaLaw n β hr hrπ s)=
      ∫p in U ×ˢ {v | pairBad n r v=B},F p ∂pairReplicaLaw n β := by
  have := pairGood_probability hr hrπ.le
  have := pairBad_probability hr hrπ
  have h:=CoordinatePattern.setIntegral_jointEliminatedLaw_pattern volume (su2Haar.prod su2Haar)
    (pairGood r) (measurableSet_pairGood hrπ.le) s hs hsB (jointPairWeight n β) F
    (jointPairWeight_pos n β) U hU B hF
  have he : (fun p => Real.log (jointPairWeight n β p))=pairLogDensity n β := by
    funext p
    exact Real.log_exp _
  rw [he] at h
  exact h

open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonBlockGauge
open SU2WilsonSmallField.RelativeBackground WilsonLocalResponse
open Mettapedia.ProbabilityTheory.ConditionalMoments

lemma relativeCoordinates_eq_relativeField (n : ℕ) (c : CoarseConfig n) (f : Fluctuation n) :
    relativeCoordinates n (referenceField n c) f=relativeField n (chart n (c,f)) := by
  funext l
  have h:=congrFun (sectionField_rootedCoordinates n c f) l.val.val
  have he : rootedCoordinates n f l=gaugeFix (chart n (c,f)) l.val.val := by
    simpa only [sectionField,chart_unused,rawJoin_cotree n (1,1) (rootedCoordinates n f) l.val l.property] using h
  simp only [relativeCoordinates,relativeField,Pi.mul_apply,Pi.inv_apply,block_chart,he]

lemma groupPlaquette_relativeCoordinates (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    (p : Plaquette 4 (doubleIndex n)) (f : Fluctuation n) :
    groupPlaquette n β c u p (relativeCoordinates n u f)=β*plaquetteAction p (chart n (c,f)) := by
  change β*plaquetteAction p (sectionField n c ((rootedCoordinates n f*u⁻¹)*u))=_
  rw [inv_mul_cancel_right,sectionField_rootedCoordinates]
  exact congrArg (fun a : ℝ => β*a) (plaquetteAction_gauge p (coordinateGauge (chart n (c,f))) (chart n (c,f)))

lemma continuous_relativeSection (n : ℕ) :
    Continuous (fun z : CoarseConfig n × Field n => sectionField n z.1 (z.2*referenceField n z.1)) := by
  change Continuous (fun p : CoarseConfig n × Field n => chart n (p.1,rawJoin n ((1,1),p.2*referenceField n p.1)))
  exact (PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp
    (continuous_fst.prodMk ((continuous_rawJoin n).comp
      (continuous_const.prodMk (continuous_snd.mul ((continuous_referenceField n).comp continuous_fst)))))

def jointGroupPlaquette (n : ℕ) (β : ℝ) (p : Plaquette 4 (doubleIndex n)) :
    C(CoarseConfig n × Field n,ℝ) :=
  (β • plaquetteAction p).comp
    ⟨fun z => sectionField n z.1 (z.2*referenceField n z.1),continuous_relativeSection n⟩

def pairPlaquetteMark (n : ℕ) (β : ℝ) (p q : Plaquette 4 (doubleIndex n)) :
    C(CoarseConfig n × PairField n,ℝ) :=
  ⟨fun z => (jointGroupPlaquette n β p (z.1,fun l => (z.2 l).1)-
      jointGroupPlaquette n β p (z.1,fun l => (z.2 l).2))*
    (jointGroupPlaquette n β q (z.1,fun l => (z.2 l).1)-
      jointGroupPlaquette n β q (z.1,fun l => (z.2 l).2)),by fun_prop⟩

def pairReplicaCoordinates (n : ℕ) (z : CoarseConfig n × (Fluctuation n × Fluctuation n)) :
    CoarseConfig n × PairField n := (z.1,pairFieldEquiv n (relativeReplicaCoordinates n z).2)

lemma measurePreserving_pairReplicaCoordinates (n : ℕ) (β : ℝ) :
    MeasurePreserving (pairReplicaCoordinates n) (replicaLaw n β) (pairReplicaLaw n β) :=
  (measurePreserving_pair_groupReplicaLaw n β).comp (measurePreserving_relative_replicaLaw n β)

lemma pairPlaquetteMark_coordinates (n : ℕ) (β : ℝ) (p q : Plaquette 4 (doubleIndex n))
    (z : CoarseConfig n × (Fluctuation n × Fluctuation n)) :
    pairPlaquetteMark n β p q (pairReplicaCoordinates n z)=replicaPlaquetteMark n β p q z := by
  change (groupPlaquette n β z.1 (referenceField n z.1) p
      (relativeCoordinates n (referenceField n z.1) z.2.1)-
    groupPlaquette n β z.1 (referenceField n z.1) p
      (relativeCoordinates n (referenceField n z.1) z.2.2))*
    (groupPlaquette n β z.1 (referenceField n z.1) q
      (relativeCoordinates n (referenceField n z.1) z.2.1)-
    groupPlaquette n β z.1 (referenceField n z.1) q
      (relativeCoordinates n (referenceField n z.1) z.2.2))=_
  simp only [groupPlaquette_relativeCoordinates]
  rfl

open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonBlockGauge
open SU2WilsonSmallField.RelativeBackground WilsonLocalResponse
open Mettapedia.ProbabilityTheory.ConditionalMoments

lemma fiberLogPartition_pairLogDensity (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    fiberLogPartition volume (pairLogDensity n β) c=Real.log (coarseDensity n β c) := by
  unfold fiberLogPartition
  simp only [exp_pairLogDensity,integral_div,integral_pairWeight]
  congr 1
  field_simp [(coarseDensity_pos n β c).ne']

lemma coarseLaw_eq_pairMarginal (n : ℕ) (β : ℝ) :
    coarseLaw n β=fiberMarginal volume volume (pairLogDensity n β) := by
  rw [coarseLaw,normalizedLaw_eq_tilted_log volume (coarseDensity n β) (coarseDensity_pos n β)]
  unfold fiberMarginal
  congr 1
  funext c
  exact (fiberLogPartition_pairLogDensity n β c).symm

lemma pairEliminatedLaw_eq_jointFiber (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : CoarseConfig n → Finset (CoTreeLink n) → Finset (CoTreeLink n)) (c : CoarseConfig n) :
    let _:=pairGood_probability hr hrπ.le
    CoordinatePattern.eliminatedLaw (su2Haar.prod su2Haar) (pairGood r) (s c)
      (CoordinatePattern.fiberWeight (jointPairWeight n β) c)=pairEliminatedLaw n β c hr hrπ (s c) := by
  have :=pairGood_probability hr hrπ.le
  dsimp only
  have hQ (v : PairField n) : 0<pairEliminatedWeight n β c hr hrπ (s c) v :=
    CoordinatePattern.eliminatedWeight_pos (su2Haar.prod su2Haar) (pairGood r)
      (s c) (pairWeight n β c) (pairWeight_pos n β c) v
  have he : (fun v => Real.log (CoordinatePattern.eliminatedWeight (su2Haar.prod su2Haar)
      (pairGood r) (s c) (CoordinatePattern.fiberWeight (jointPairWeight n β) c) v))=
      fun v => Real.log (pairEliminatedWeight n β c hr hrπ (s c) v)+(-Real.log (coarseDensity n β c)) := by
    funext v
    change Real.log (CoordinatePattern.jointEliminatedWeight (su2Haar.prod su2Haar)
      (pairGood r) s (jointPairWeight n β) (c,v))=_
    rw [jointEliminatedWeight_eq_pair n β hr hrπ s (c,v),Real.log_div (hQ v).ne' (coarseDensity_pos n β c).ne']
    ring
  rw [CoordinatePattern.eliminatedLaw,he,tilted_add_const]
  rfl

/-- The generated joint law disintegrates over the original coarse Wilson law. -/
theorem integral_pairEliminatedReplicaLaw (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi)
    (s : CoarseConfig n → Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (hs : ∀B D,MeasurableSet {c | s c B=D}) (hsB : ∀c B,Disjoint (s c B) B)
    (F : CoarseConfig n × PairField n → ℝ) (hF : Measurable F) (K : ℝ) (hFK : ∀p,‖F p‖≤K) :
    (∫p,F p ∂pairEliminatedReplicaLaw n β hr hrπ s)=
      ∫c,∫v,F (c,v) ∂pairEliminatedLaw n β c hr hrπ (s c) ∂coarseLaw n β := by
  have :=pairGood_probability hr hrπ.le
  have :=pairBad_probability hr hrπ
  have h:=CoordinatePattern.integral_jointEliminatedLaw_disintegration_bounded volume (su2Haar.prod su2Haar)
    (pairGood r) (measurableSet_pairGood hrπ.le) s hs hsB (jointPairWeight n β) (jointPairWeight_pos n β) F hF K hFK
  have he : (fun p => Real.log (jointPairWeight n β p))=pairLogDensity n β := by
    funext p
    exact Real.log_exp _
  rw [he] at h
  calc
    _ =(∫c,∫v,F (c,v) ∂CoordinatePattern.eliminatedLaw (su2Haar.prod su2Haar) (pairGood r)
      (s c) (CoordinatePattern.fiberWeight (jointPairWeight n β) c)
      ∂fiberMarginal volume volume (pairLogDensity n β)) := h
    _ =_ := by
      rw [coarseLaw_eq_pairMarginal]
      apply integral_congr_ae
      exact ae_of_all _ (fun c => congrArg (fun μ : Measure (PairField n) => ∫v,F (c,v) ∂μ)
        (pairEliminatedLaw_eq_jointFiber n β hr hrπ s c))

theorem integral_pairEliminatedReplicaLaw_retained (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi)
    (s : CoarseConfig n → Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (hs : ∀B D,MeasurableSet {c | s c B=D}) (hsB : ∀c B,Disjoint (s c B) B)
    (F : C(CoarseConfig n × PairField n,ℝ)) (hF : ∀c B,DependsOn (s c B)ᶜ (fun v => F (c,v))) :
    (∫p,F p ∂pairEliminatedReplicaLaw n β hr hrπ s)=∫p,F p ∂pairReplicaLaw n β := by
  have :=pairGood_probability hr hrπ.le
  have :=pairBad_probability hr hrπ
  have h:=CoordinatePattern.integral_jointEliminatedLaw volume (su2Haar.prod su2Haar) (pairGood r)
    (measurableSet_pairGood hrπ.le) s hs hsB (jointPairWeight n β) F (jointPairWeight_pos n β) hF
  have he : (fun p => Real.log (jointPairWeight n β p))=pairLogDensity n β := by
    funext p
    exact Real.log_exp _
  rw [he] at h
  exact h

lemma pairPlaquetteMark_local (n : ℕ) (β : ℝ) (p q : Plaquette 4 (doubleIndex n))
    (K : Finset (CoTreeLink n)) (hp : coTreePlaquetteSupport p⊆K) (hq : coTreePlaquetteSupport q⊆K)
    (c : CoarseConfig n) : DependsOn K (fun v => pairPlaquetteMark n β p q (c,v)) := by
  intro v w hvw
  have he (a : Plaquette 4 (doubleIndex n)) (ha : coTreePlaquetteSupport a⊆K) (i : Bool) :
      groupPlaquette n β c (referenceField n c) a (fun l => if i then (v l).1 else (v l).2)=
        groupPlaquette n β c (referenceField n c) a (fun l => if i then (w l).1 else (w l).2) := by
    apply groupPlaquette_local n β c (referenceField n c) a
    intro l hl
    rw [hvw l (ha hl)]
  have hp1:=he p hp true
  have hp2:=he p hp false
  have hq1:=he q hq true
  have hq2:=he q hq false
  simp only [↓reduceIte,Bool.false_eq_true] at hp1 hp2 hq1 hq2
  change (groupPlaquette n β c (referenceField n c) p (fun l => (v l).1)-
      groupPlaquette n β c (referenceField n c) p (fun l => (v l).2))*
    (groupPlaquette n β c (referenceField n c) q (fun l => (v l).1)-
      groupPlaquette n β c (referenceField n c) q (fun l => (v l).2))=_
  rw [hp1,hp2,hq1,hq2]
  rfl

theorem pairPlaquetteMark_second_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (p q : Plaquette 4 (doubleIndex n)) :
    (∫z,(pairPlaquetteMark n β p q z)^2 ∂pairReplicaLaw n β)≤replicaMarkBudget^2 := by
  have hm:=measurePreserving_pairReplicaCoordinates n β
  have h:=integral_map (μ:=replicaLaw n β) hm.measurable.aemeasurable
    ((pairPlaquetteMark n β p q)^2).continuous.aestronglyMeasurable
  rw [hm.map_eq] at h
  simp only [ContinuousMap.pow_apply,pairPlaquetteMark_coordinates] at h
  rw [h]
  exact replicaPlaquetteMark_second_le n hβ p q

theorem pairEliminatedReplicaLaw_mark_second_le (n : ℕ) {β : ℝ} (hβ : 0<β) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (p q : Plaquette 4 (doubleIndex n)) (K : Finset (CoTreeLink n))
    (hp : coTreePlaquetteSupport p⊆K) (hq : coTreePlaquetteSupport q⊆K) :
    (∫z,(pairPlaquetteMark n β p q z)^2 ∂pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K))≤
      replicaMarkBudget^2 := by
  have h:=integral_pairEliminatedReplicaLaw_retained n β hr hrπ (relativeMarkedGoodRegion n K)
    (measurable_relativeMarkedGoodRegion n K) (relativeMarkedGoodRegion_disjoint n K)
    ((pairPlaquetteMark n β p q)^2) (fun c B => ?_)
  · simp only [ContinuousMap.pow_apply] at h
    rw [h]
    exact pairPlaquetteMark_second_le n hβ p q
  · intro v w hvw
    change (pairPlaquetteMark n β p q (c,v))^2=(pairPlaquetteMark n β p q (c,w))^2
    exact congrArg (fun a : ℝ => a^2) ((pairPlaquetteMark_local n β p q K hp hq c).mono (relativeMarkedGoodRegion_holds n K B c) v w hvw)

open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonBlockGauge
open SU2WilsonSmallField.RelativeBackground WilsonLocalResponse

theorem pairEliminatedReplicaLaw_event (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : CoarseConfig n → Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (hs : ∀B D,MeasurableSet {c | s c B=D}) (hsB : ∀c B,Disjoint (s c B) B)
    (U : Set (CoarseConfig n)) (hU : MeasurableSet U) (Q : Finset (CoTreeLink n) → Prop) :
    pairEliminatedReplicaLaw n β hr hrπ s (U ×ˢ {v | Q (pairBad n r v)})=
      pairReplicaLaw n β (U ×ˢ {v | Q (pairBad n r v)}) := by
  have :=pairGood_probability hr hrπ.le
  have :=pairBad_probability hr hrπ
  have h:=CoordinatePattern.measure_jointEliminatedLaw_event volume (su2Haar.prod su2Haar)
    (pairGood r) (measurableSet_pairGood hrπ.le) s hs hsB (jointPairWeight n β) (jointPairWeight_pos n β) U hU Q
  have he : (fun p => Real.log (jointPairWeight n β p))=pairLogDensity n β := by
    funext p
    exact Real.log_exp _
  rw [he] at h
  exact h

open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonBlockGauge
open SU2WilsonSmallField.RelativeBackground WilsonLocalResponse
open Mettapedia.ProbabilityTheory.ConditionalMoments

lemma ae_pairReplica_inverse (n : ℕ) (β : ℝ) :
    ∀ᵐz ∂pairReplicaLaw n β,∀l : CoTreeLink n,
      expChart (logChart (z.2 l).1)=(z.2 l).1 ∧ expChart (logChart (z.2 l).2)=(z.2 l).2 := by
  have ha : ∀ᵐu ∂su2Haar.prod su2Haar,
      (expChart (logChart u.1),expChart (logChart u.2))=u := by
    filter_upwards [(measurePreserving_fst (μ:=su2Haar) (ν:=su2Haar)).quasiMeasurePreserving.ae ae_expChart_logChart,
      (measurePreserving_snd (μ:=su2Haar) (ν:=su2Haar)).quasiMeasurePreserving.ae ae_expChart_logChart] with u hu hv
    exact Prod.ext hu hv
  have hp : ∀ᵐv ∂(volume : Measure (PairField n)),
      (fun l => (expChart (logChart (v l).1),expChart (logChart (v l).2)))=v :=
    Measure.ae_eq_pi (fun _ => ha)
  have hj:= (measurePreserving_snd (μ:=(volume : Measure (CoarseConfig n)))
    (ν:=(volume : Measure (PairField n)))).quasiMeasurePreserving.ae hp
  have ht := (tilted_absolutelyContinuous volume (pairLogDensity n β)).ae_le hj
  filter_upwards [ht] with z hz
  intro l
  have h:=congrFun hz l
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

def pairLogSquare (n : ℕ) (l : CoTreeLink n) (v : PairField n) : ℝ :=
  ‖logChart (v l).1‖^2+‖logChart (v l).2‖^2

lemma pairLogSquare_coordinates (n : ℕ) (l : CoTreeLink n)
    (z : CoarseConfig n × (Fluctuation n × Fluctuation n)) :
    pairLogSquare n l (pairReplicaCoordinates n z).2=relativeReplicaSquare n l z := by
  change ‖logChart (relativeCoordinates n (referenceField n z.1) z.2.1 l)‖^2+
    ‖logChart (relativeCoordinates n (referenceField n z.1) z.2.2 l)‖^2=_
  rw [relativeCoordinates_eq_relativeField,relativeCoordinates_eq_relativeField]
  rfl

lemma pairBad_square_le (n : ℕ) {r : ℝ} (hr : 0<r) (v : PairField n) (l : CoTreeLink n)
    (hbad : l∈pairBad n r v)
    (hinv : expChart (logChart (v l).1)=(v l).1 ∧ expChart (logChart (v l).2)=(v l).2) :
    r^2≤pairLogSquare n l v := by
  have hn (u : SU2) (hu : u∉chartBall r) (hi : expChart (logChart u)=u) : r≤‖logChart u‖ := by
    by_contra h
    exact hu ⟨logChart u,by simpa only [Metric.mem_ball,dist_zero_right] using lt_of_not_ge h,hi⟩
  have hb : ¬((v l).1∈chartBall r ∧ (v l).2∈chartBall r) := (Finset.mem_filter.mp hbad).2
  by_cases h1 : (v l).1∈chartBall r
  · have h2 : (v l).2∉chartBall r := fun h => hb ⟨h1,h⟩
    have hsq := (sq_le_sq₀ hr.le (norm_nonneg _)).mpr (hn _ h2 hinv.2)
    dsimp [pairLogSquare]
    nlinarith [sq_nonneg ‖logChart (v l).1‖]
  · have hsq := (sq_le_sq₀ hr.le (norm_nonneg _)).mpr (hn _ h1 hinv.1)
    dsimp [pairLogSquare]
    nlinarith [sq_nonneg ‖logChart (v l).2‖]

def retainedCurvatureEvent (n : ℕ) (β ρ : ℝ) (T : Finset (Plaquette 4 (doubleIndex n))) : Set (CoarseConfig n) :=
  {c | ∀p∈T,retainedThreshold ρ≤β*plaquetteAction (coarsePlaquetteLabel p) c}
lemma measurableSet_retainedCurvatureEvent (n : ℕ) (β ρ : ℝ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    MeasurableSet (retainedCurvatureEvent n β ρ T) := by
  have hm:=T.measurableSet_biInter (fun p _ => measurableSet_le (measurable_const (a:=retainedThreshold ρ))
    ((plaquetteAction (coarsePlaquetteLabel p)).continuous.measurable.const_mul β))
  simpa only [retainedCurvatureEvent,←Set.ofPred_forall] using hm

lemma measurableSet_pairBad_subset (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi) (S : Finset (CoTreeLink n)) :
    MeasurableSet {v : PairField n | S⊆pairBad n r v} := by
  have hm : Measurable (pairBad n r) := measurable_to_countable'
    (CoordinatePattern.measurableSet_bad (measurableSet_pairGood hrπ))
  exact (Set.to_countable {B : Finset (CoTreeLink n) | S⊆B}).measurableSet.preimage hm

/-- Original joint costs control the exact common pair mask and retained
curvature witnesses. The logarithmic inverse is used only almost everywhere. -/
theorem pairReplica_bad_tail_le (n : ℕ) {β ρ r : ℝ} (hβ : 0<β) (hρ : 0≤ρ)
    (hr : 0<r) (hrπ : r≤Real.pi) (hthermal : relativeThreshold ρ≤β*r^2)
    (S : Finset (CoTreeLink n)) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (pairReplicaLaw n β).real (retainedCurvatureEvent n β ρ T ×ˢ {v | S⊆pairBad n r v})≤
      Real.exp (-(ρ/16)*((S.card:ℝ)+(T.card:ℝ))) := by
  let E:=retainedCurvatureEvent n β ρ T ×ˢ {v | S⊆pairBad n r v}
  have hE : MeasurableSet E := (measurableSet_retainedCurvatureEvent n β ρ T).prod
    (measurableSet_pairBad_subset n hrπ S)
  have hm:=measurePreserving_pairReplicaCoordinates n β
  have he : (pairReplicaLaw n β).real E=(replicaLaw n β).real {z | pairReplicaCoordinates n z∈E} := by
    rw [measureReal_def,←hm.map_eq,Measure.map_apply hm.measurable hE]
    rfl
  rw [he]
  apply le_trans ?_ (replica_fineWitness_bad_le n hβ hρ S T)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hm.quasiMeasurePreserving.ae (ae_pairReplica_inverse n β)] with z hz
  intro hze
  refine ⟨?_,hze.1⟩
  intro l hl
  have hsq:=pairBad_square_le n hr (pairReplicaCoordinates n z).2 l (hze.2 hl) (hz l)
  rw [pairLogSquare_coordinates] at hsq
  exact hthermal.trans (mul_le_mul_of_nonneg_left hsq hβ.le)

theorem pairEliminatedReplicaLaw_bad_tail_le (n : ℕ) {β ρ r : ℝ} (hβ : 0<β) (hρ : 0≤ρ)
    (hr : 0<r) (hrπ : r<Real.pi) (hthermal : relativeThreshold ρ≤β*r^2)
    (s : CoarseConfig n → Finset (CoTreeLink n) → Finset (CoTreeLink n))
    (hs : ∀B D,MeasurableSet {c | s c B=D}) (hsB : ∀c B,Disjoint (s c B) B)
    (S : Finset (CoTreeLink n)) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (pairEliminatedReplicaLaw n β hr hrπ s).real
      (retainedCurvatureEvent n β ρ T ×ˢ {v | S⊆pairBad n r v})≤
        Real.exp (-(ρ/16)*((S.card:ℝ)+(T.card:ℝ))) := by
  rw [measureReal_def,pairEliminatedReplicaLaw_event n β hr hrπ s hs hsB
    (retainedCurvatureEvent n β ρ T) (measurableSet_retainedCurvatureEvent n β ρ T) (fun B => S⊆B)]
  exact pairReplica_bad_tail_le n hβ hρ hr hrπ.le hthermal S T

/-- The actual physical mark pays the square-root cost after protected
integration over the original generated coarse distribution. -/
theorem pairEliminatedReplicaLaw_marked_bad_tail_le (n : ℕ) {β ρ r : ℝ} (hβ : 0<β) (hρ : 0≤ρ)
    (hr : 0<r) (hrπ : r<Real.pi) (hthermal : relativeThreshold ρ≤β*r^2)
    (p q : Plaquette 4 (doubleIndex n)) (K : Finset (CoTreeLink n))
    (hp : coTreePlaquetteSupport p⊆K) (hq : coTreePlaquetteSupport q⊆K)
    (S : Finset (CoTreeLink n)) (T : Finset (Plaquette 4 (doubleIndex n))) :
    ((pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K)).withDensity
      (fun z => ENNReal.ofReal |pairPlaquetteMark n β p q z|)).real
      (retainedCurvatureEvent n β ρ T ×ˢ {v | S⊆pairBad n r v})≤
        replicaMarkBudget*Real.exp (-(ρ/32)*((S.card:ℝ)+(T.card:ℝ))) := by
  have :=pairEliminatedReplicaLaw_probability n β hr hrπ (relativeMarkedGoodRegion n K)
    (measurable_relativeMarkedGoodRegion n K)
  have hF : MemLp (pairPlaquetteMark n β p q) 2
      (pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K)) :=
    MemLp.of_bound (pairPlaquetteMark n β p q).continuous.measurable.aestronglyMeasurable
      ‖pairPlaquetteMark n β p q‖ (ae_of_all _ (pairPlaquetteMark n β p q).norm_coe_le_norm)
  apply abs_marked_measure_tail_le _ hF replicaMarkBudget_pos.le (Real.exp_pos _).le
    (pairEliminatedReplicaLaw_mark_second_le n hβ hr hrπ p q K hp hq) _
    ((measurableSet_retainedCurvatureEvent n β ρ T).prod (measurableSet_pairBad_subset n hrπ.le S))
  apply (pairEliminatedReplicaLaw_bad_tail_le n hβ hρ hr hrπ hthermal (relativeMarkedGoodRegion n K)
    (measurable_relativeMarkedGoodRegion n K) (relativeMarkedGoodRegion_disjoint n K) S T).trans_eq
  rw [←Real.exp_nat_mul]
  congr 1
  ring

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open SU2WilsonSmallField.RelativeBackground
open Mettapedia.ProbabilityTheory.FiniteWitnesses

lemma relativeThreshold_le_linear {ρ : ℝ} (hρ : 0≤ρ) :
    relativeThreshold ρ≤relativeThreshold 1*(1+ρ) := by
  unfold relativeThreshold
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity [jointLogSourceScale_pos])
  nlinarith [SU2WilsonAssembly.Periodic.partitionCost_pos]

def retainedSpatialRate : ℝ := boundaryRate/16
lemma retainedSpatialRate_pos : 0<retainedSpatialRate := div_pos boundaryRate_pos (by norm_num)
def retainedVolumeBound : ℝ := exponentialVolumeBound 4 retainedSpatialRate
lemma retainedVolumeBound_pos : 0<retainedVolumeBound := by
  unfold retainedVolumeBound exponentialVolumeBound
  norm_num only [Nat.cast_ofNat]
  have h : 0<1-Real.exp (-(retainedSpatialRate/4)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [retainedSpatialRate_pos]))
  positivity

def retainedCountingCoefficient : ℝ :=
  1+32*relativeThreshold 1*boundaryPatchCoefficient+
    retainedVolumeBound^2*Real.exp boundaryRate+
    256*retainedVolumeBound^2*Real.exp (17*boundaryRate/16)+
    Real.sqrt (96*relativeThreshold 1*boundaryPatchCoefficient)*retainedVolumeBound^2*
      Real.exp (3*boundaryRate/4)/(1-Real.exp (-boundaryRate/4))

lemma retainedCountingCoefficient_bounds :
    1≤retainedCountingCoefficient ∧
    32*relativeThreshold 1*boundaryPatchCoefficient≤retainedCountingCoefficient ∧
    retainedVolumeBound^2*Real.exp boundaryRate≤retainedCountingCoefficient ∧
    256*retainedVolumeBound^2*Real.exp (17*boundaryRate/16)≤retainedCountingCoefficient ∧
    Real.sqrt (96*relativeThreshold 1*boundaryPatchCoefficient)*retainedVolumeBound^2*
      Real.exp (3*boundaryRate/4)/(1-Real.exp (-boundaryRate/4))≤retainedCountingCoefficient := by
  have hA := relativeThreshold_pos (by norm_num : (0:ℝ)<1)
  have hK := boundaryPatchCoefficient_pos
  have hd : 0<1-Real.exp (-boundaryRate/4) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [boundaryRate_pos]))
  have h1 : 0≤32*relativeThreshold 1*boundaryPatchCoefficient := by positivity
  have h2 : 0≤retainedVolumeBound^2*Real.exp boundaryRate := by positivity
  have h3 : 0≤256*retainedVolumeBound^2*Real.exp (17*boundaryRate/16) := by positivity
  have h4 : 0≤Real.sqrt (96*relativeThreshold 1*boundaryPatchCoefficient)*retainedVolumeBound^2*
      Real.exp (3*boundaryRate/4)/(1-Real.exp (-boundaryRate/4)) := by positivity
  unfold retainedCountingCoefficient
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

def retainedWitnessCost : ℝ := 4194304*retainedCountingCoefficient
lemma retainedWitnessCost_one_le : 1≤retainedWitnessCost := by
  unfold retainedWitnessCost
  linarith [retainedCountingCoefficient_bounds.1]
lemma retainedWitnessCost_pos : 0<retainedWitnessCost := zero_lt_one.trans_le retainedWitnessCost_one_le
def retainedProtectionScale : ℝ := retainedWitnessCost/(32*boundaryRate)
lemma retainedProtectionScale_pos : 0<retainedProtectionScale :=
  div_pos retainedWitnessCost_pos (mul_pos (by norm_num) boundaryRate_pos)
lemma boundaryRate_mul_retainedProtectionScale :
    boundaryRate*retainedProtectionScale=retainedWitnessCost/32 := by
  unfold retainedProtectionScale
  field_simp [boundaryRate_pos.ne']

def retainedThermalBudget : ℝ := relativeThreshold retainedWitnessCost
lemma retainedThermalBudget_pos : 0<retainedThermalBudget := relativeThreshold_pos retainedWitnessCost_pos
lemma retainedThermalBudget_le :
    retainedThermalBudget≤relativeThreshold 1*(1+retainedWitnessCost) :=
  relativeThreshold_le_linear retainedWitnessCost_pos.le

lemma retained_prefactor_budget {P t : ℝ} (_hP : 0≤P)
    (hPD : P≤retainedCountingCoefficient*(1+retainedWitnessCost))
    (ht : retainedWitnessCost/128≤t) : P*Real.exp (-t)≤1/64 := by
  apply (mul_le_mul hPD (Real.exp_le_exp.mpr (neg_le_neg ht))
    (Real.exp_nonneg _) (by positivity [retainedCountingCoefficient_bounds.1,retainedWitnessCost_pos])).trans
  simpa only [neg_div] using linear_exp_budget (by linarith [retainedCountingCoefficient_bounds.1]) retainedWitnessCost_one_le le_rfl

lemma retained_shell_small :
    32*retainedThermalBudget*boundaryPatchCoefficient*
      Real.exp (-boundaryRate*retainedProtectionScale)≤1 := by
  have hP : 32*retainedThermalBudget*boundaryPatchCoefficient≤
      retainedCountingCoefficient*(1+retainedWitnessCost) := by
    calc
      _ ≤32*(relativeThreshold 1*(1+retainedWitnessCost))*boundaryPatchCoefficient :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left retainedThermalBudget_le (by norm_num))
          boundaryPatchCoefficient_pos.le
      _ =(32*relativeThreshold 1*boundaryPatchCoefficient)*(1+retainedWitnessCost) := by ring
      _ ≤_ := mul_le_mul_of_nonneg_right retainedCountingCoefficient_bounds.2.1 (by positivity [retainedWitnessCost_pos])
  have h:=retained_prefactor_budget (by positivity [retainedThermalBudget_pos,boundaryPatchCoefficient_pos])
    hP (show retainedWitnessCost/128≤retainedWitnessCost/32 by linarith [retainedWitnessCost_pos])
  rw [show -boundaryRate*retainedProtectionScale=-(retainedWitnessCost/32) by
    rw [neg_mul,boundaryRate_mul_retainedProtectionScale]]
  exact h.trans (by norm_num)

lemma retained_bad_scalar_budget :
    retainedVolumeBound^2*Real.exp boundaryRate*Real.exp (-3*retainedWitnessCost/128)≤1/64 := by
  have h:=retained_prefactor_budget (P:=retainedVolumeBound^2*Real.exp boundaryRate)
    (t:=3*retainedWitnessCost/128) (by positivity)
    (retainedCountingCoefficient_bounds.2.2.1.trans
      (le_mul_of_one_le_right (by linarith [retainedCountingCoefficient_bounds.1]) (by linarith [retainedWitnessCost_pos])))
    (by linarith [retainedWitnessCost_pos])
  simpa only [neg_mul,neg_div] using h

lemma retained_curvature_scalar_budget :
    256*retainedVolumeBound^2*Real.exp (17*boundaryRate/16)*Real.exp (-3*retainedWitnessCost/128)≤1/64 := by
  have h:=retained_prefactor_budget (P:=256*retainedVolumeBound^2*Real.exp (17*boundaryRate/16))
    (t:=3*retainedWitnessCost/128) (by positivity)
    (retainedCountingCoefficient_bounds.2.2.2.1.trans
      (le_mul_of_one_le_right (by linarith [retainedCountingCoefficient_bounds.1]) (by linarith [retainedWitnessCost_pos])))
    (by linarith [retainedWitnessCost_pos])
  simpa only [neg_mul,neg_div] using h

lemma sqrt_retainedThermalBudget_le :
    Real.sqrt (96*retainedThermalBudget*boundaryPatchCoefficient)≤
      Real.sqrt (96*relativeThreshold 1*boundaryPatchCoefficient)*(1+retainedWitnessCost) := by
  have hA := relativeThreshold_pos (by norm_num : (0:ℝ)<1)
  have hK := boundaryPatchCoefficient_pos
  have hρ := retainedWitnessCost_pos
  have hlin : 96*retainedThermalBudget*boundaryPatchCoefficient≤
      (96*relativeThreshold 1*boundaryPatchCoefficient)*(1+retainedWitnessCost) := by
    nlinarith [mul_le_mul_of_nonneg_right retainedThermalBudget_le hK.le]
  have hsq : 96*retainedThermalBudget*boundaryPatchCoefficient≤
      (96*relativeThreshold 1*boundaryPatchCoefficient)*(1+retainedWitnessCost)^2 := by
    apply hlin.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  apply (Real.sqrt_le_sqrt hsq).trans_eq
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity : 0≤1+retainedWitnessCost)]

lemma retained_shell_scalar_budget :
    Real.sqrt (96*retainedThermalBudget*boundaryPatchCoefficient)*retainedVolumeBound^2*
      Real.exp (3*boundaryRate/4)*Real.exp (-retainedWitnessCost/128)/
        (1-Real.exp (-boundaryRate/4))≤1/64 := by
  have hd : 0<1-Real.exp (-boundaryRate/4) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [boundaryRate_pos]))
  let P := Real.sqrt (96*retainedThermalBudget*boundaryPatchCoefficient)*retainedVolumeBound^2*
      Real.exp (3*boundaryRate/4)/(1-Real.exp (-boundaryRate/4))
  have hp : P≤retainedCountingCoefficient*(1+retainedWitnessCost) := by
    calc
      P ≤(Real.sqrt (96*relativeThreshold 1*boundaryPatchCoefficient)*(1+retainedWitnessCost))*
          retainedVolumeBound^2*Real.exp (3*boundaryRate/4)/(1-Real.exp (-boundaryRate/4)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right sqrt_retainedThermalBudget_le (sq_nonneg _)) (Real.exp_nonneg _)) hd.le
      _ =(Real.sqrt (96*relativeThreshold 1*boundaryPatchCoefficient)*retainedVolumeBound^2*
          Real.exp (3*boundaryRate/4)/(1-Real.exp (-boundaryRate/4)))*(1+retainedWitnessCost) := by ring
      _ ≤_ := mul_le_mul_of_nonneg_right retainedCountingCoefficient_bounds.2.2.2.2 (by positivity [retainedWitnessCost_pos])
  have h:=retained_prefactor_budget (P:=P) (t:=retainedWitnessCost/128) (by dsimp [P];positivity) hp le_rfl
  convert h using 1
  dsimp only [P]
  rw [neg_div]
  ring

lemma retained_plaquetteBall_dist_le (n : ℕ) (p : Plaquette 4 (doubleIndex n))
    {t : ℝ} {x y : CoTreeLink n}
    (hx : x∈(coTreePlaquetteSupport p).biUnion (coTreeBall t))
    (hy : y∈(coTreePlaquetteSupport p).biUnion (coTreeBall t)) :
    dist x.val.val y.val.val≤2*t+1 := by
  obtain ⟨j,hj,hx⟩:=Finset.mem_biUnion.mp hx
  obtain ⟨k,hk,hy⟩:=Finset.mem_biUnion.mp hy
  have hjk := (Finset.mem_filter.mp (coTreePlaquetteSupport_subset_ball p hj hk)).2
  have hxj := (Finset.mem_filter.mp hx).2
  have hky := (Finset.mem_filter.mp hy).2
  have htri := dist_triangle x.val.val j.val.val y.val.val
  have htri' := dist_triangle j.val.val k.val.val y.val.val
  rw [dist_comm x.val.val j.val.val] at htri
  linarith

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open SU2WilsonSmallField.RelativeBackground
open Mettapedia.ProbabilityTheory.FiniteWitnesses

def retainedBadActivity : ℝ := Real.exp (-retainedWitnessCost/32)
def retainedShellBound (m : ℕ) : ℝ :=
  8*retainedThermalBudget*boundaryPatchCoefficient*Real.exp (-boundaryRate*(retainedProtectionScale+(m:ℝ)))
def retainedShellActivity (m : ℕ) : ℝ := Real.sqrt (Real.exp (4*retainedShellBound m)-1)

lemma retainedShellActivity_envelope (m : ℕ) :
    retainedShellActivity m≤Real.sqrt (96*retainedThermalBudget*boundaryPatchCoefficient)*
      Real.exp (-(boundaryRate/2)*(retainedProtectionScale+(m:ℝ))) := by
  have h:=sqrt_exp_shell_envelope boundaryRate_pos.le retainedThermalBudget_pos.le
    boundaryPatchCoefficient_pos.le retained_shell_small m
  convert h using 1
  unfold retainedShellActivity retainedShellBound
  congr 3
  ring

theorem retained_bad_support_row_le (n : ℕ) (x : CoTreeLink n) :
    (∑j : CoTreeLink n,if x∈coTreeBall (retainedProtectionScale+4) j then
      (Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+4)))*retainedBadActivity)*
        ((coTreeBall (retainedProtectionScale+4) j).card:ℝ) else 0)≤1/64 := by
  have h:=sum_coTreeBall_card_incidence_le n retainedSpatialRate_pos (retainedProtectionScale+4) x
  have he : (∑j : CoTreeLink n,if x∈coTreeBall (retainedProtectionScale+4) j then
      (Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+4)))*retainedBadActivity)*
        ((coTreeBall (retainedProtectionScale+4) j).card:ℝ) else 0)=
      (∑j : CoTreeLink n,if x∈coTreeBall (retainedProtectionScale+4) j then
        ((coTreeBall (retainedProtectionScale+4) j).card:ℝ) else 0)*
          (Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+4)))*retainedBadActivity) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  rw [he]
  apply (mul_le_mul_of_nonneg_right h (by unfold retainedBadActivity;positivity)).trans
  have heq : (Real.exp (retainedSpatialRate*(retainedProtectionScale+4))*retainedVolumeBound)^2*
      (Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+4)))*retainedBadActivity)=
      retainedVolumeBound^2*Real.exp boundaryRate*Real.exp (-3*retainedWitnessCost/128) := by
    unfold retainedBadActivity
    rw [mul_pow]
    have hexp : (Real.exp (retainedSpatialRate*(retainedProtectionScale+4)))^2*
        Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+4)))*Real.exp (-retainedWitnessCost/32)=
        Real.exp boundaryRate*Real.exp (-3*retainedWitnessCost/128) := by
      rw [←Real.exp_nat_mul]
      simp only [←Real.exp_add]
      congr 1
      unfold retainedSpatialRate
      nlinarith [boundaryRate_mul_retainedProtectionScale]
    calc
      _ =retainedVolumeBound^2*((Real.exp (retainedSpatialRate*(retainedProtectionScale+4)))^2*
        Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+4)))*Real.exp (-retainedWitnessCost/32)) := by ring
      _ =_ := by rw [hexp];ring
  change _≤1/64
  rw [show exponentialVolumeBound 4 retainedSpatialRate=retainedVolumeBound from rfl,heq]
  exact retained_bad_scalar_budget

theorem retained_curvature_support_row_le (n : ℕ) (x : CoTreeLink n) :
    (∑p : Plaquette 4 (doubleIndex n),
      if x∈(coTreePlaquetteSupport p).biUnion (coTreeBall (retainedProtectionScale+4)) then
        (Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+4)+1))*retainedBadActivity)*
          (((coTreePlaquetteSupport p).biUnion (coTreeBall (retainedProtectionScale+4))).card:ℝ) else 0)≤1/64 := by
  have h:=sum_plaquetteBall_card_incidence_le n retainedSpatialRate_pos (retainedProtectionScale+4) x
  have he : (∑p : Plaquette 4 (doubleIndex n),
      if x∈(coTreePlaquetteSupport p).biUnion (coTreeBall (retainedProtectionScale+4)) then
        (Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+4)+1))*retainedBadActivity)*
          (((coTreePlaquetteSupport p).biUnion (coTreeBall (retainedProtectionScale+4))).card:ℝ) else 0)=
      (∑p : Plaquette 4 (doubleIndex n),
        if x∈(coTreePlaquetteSupport p).biUnion (coTreeBall (retainedProtectionScale+4)) then
          (((coTreePlaquetteSupport p).biUnion (coTreeBall (retainedProtectionScale+4))).card:ℝ) else 0)*
      (Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+4)+1))*retainedBadActivity) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> ring
  rw [he]
  apply (mul_le_mul_of_nonneg_right h (by unfold retainedBadActivity;positivity)).trans
  have hexp : (Real.exp (retainedSpatialRate*(retainedProtectionScale+4)))^2*
      Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+4)+1))*Real.exp (-retainedWitnessCost/32)=
      Real.exp (17*boundaryRate/16)*Real.exp (-3*retainedWitnessCost/128) := by
    rw [←Real.exp_nat_mul]
    simp only [←Real.exp_add]
    congr 1
    unfold retainedSpatialRate
    nlinarith [boundaryRate_mul_retainedProtectionScale]
  have heq : 256*(Real.exp (retainedSpatialRate*(retainedProtectionScale+4))*retainedVolumeBound)^2*
      (Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+4)+1))*retainedBadActivity)=
      256*retainedVolumeBound^2*Real.exp (17*boundaryRate/16)*Real.exp (-3*retainedWitnessCost/128) := by
    unfold retainedBadActivity
    rw [mul_pow]
    calc
      _ =256*retainedVolumeBound^2*((Real.exp (retainedSpatialRate*(retainedProtectionScale+4)))^2*
        Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+4)+1))*Real.exp (-retainedWitnessCost/32)) := by ring
      _ =_ := by rw [hexp];ring
  rw [show exponentialVolumeBound 4 retainedSpatialRate=retainedVolumeBound from rfl,heq]
  exact retained_curvature_scalar_budget

theorem retained_shell_support_row_le (n : ℕ) (x : CoTreeLink n) (N : ℕ) :
    (∑m∈Finset.range N,∑j : CoTreeLink n,
      if x∈coTreeBall (retainedProtectionScale+(m:ℝ)+3) j then
        ((coTreeBall (retainedProtectionScale+(m:ℝ)+3) j).card:ℝ)*
          Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+(m:ℝ)+3)))*retainedShellActivity m else 0)≤1/64 := by
  have h:=shell_support_row_le_of_rate n boundaryRate_pos
    (Real.sqrt_nonneg (96*retainedThermalBudget*boundaryPatchCoefficient)) retainedShellActivity
    (fun _ => Real.sqrt_nonneg _) retainedShellActivity_envelope x N
  apply h.trans
  change Real.sqrt (96*retainedThermalBudget*boundaryPatchCoefficient)*retainedVolumeBound^2*
    Real.exp (3*boundaryRate/4)*Real.exp (-(boundaryRate/4)*retainedProtectionScale)/
      (1-Real.exp (-boundaryRate/4))≤1/64
  rw [show -(boundaryRate/4)*retainedProtectionScale= -retainedWitnessCost/128 by
    nlinarith [boundaryRate_mul_retainedProtectionScale]]
  exact retained_shell_scalar_budget

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open SU2WilsonSmallField.RelativeBackground
open Mettapedia.ProbabilityTheory.FiniteWitnesses

/-- Empty fine supports do not create an arbitrary connecting anchor. -/
abbrev CurvatureWitness (n : ℕ) := {p : Plaquette 4 (doubleIndex n) // (coTreePlaquetteSupport p).Nonempty}
abbrev RetainedReconstructionLabel (n : ℕ) :=
  CoTreeLink n⊕(CurvatureWitness n⊕(CoTreeLink n×Fin (n+3)))

def retainedReconstructionSupport (n : ℕ) : RetainedReconstructionLabel n → Finset (CoTreeLink n)
  | .inl j => coTreeBall (retainedProtectionScale+4) j
  | .inr (.inl p) => (coTreePlaquetteSupport p.val).biUnion (coTreeBall (retainedProtectionScale+4))
  | .inr (.inr (j,m)) => coTreeBall (retainedProtectionScale+(m.val:ℝ)+3) j
def retainedReconstructionDiameter (n : ℕ) : RetainedReconstructionLabel n → ℝ
  | .inl _ => 2*(retainedProtectionScale+4)
  | .inr (.inl _) => 2*(retainedProtectionScale+4)+1
  | .inr (.inr (_,m)) => 2*(retainedProtectionScale+(m.val:ℝ)+3)
def retainedReconstructionActivity (n : ℕ) : RetainedReconstructionLabel n → ℝ
  | .inl _ => retainedBadActivity
  | .inr (.inl _) => retainedBadActivity
  | .inr (.inr (_,m)) => retainedShellActivity m.val

lemma retainedReconstructionActivity_nonneg (n : ℕ) (i : RetainedReconstructionLabel n) :
    0≤retainedReconstructionActivity n i := by
  rcases i with j|p|⟨j,m⟩
  · exact Real.exp_nonneg _
  · exact Real.exp_nonneg _
  · exact Real.sqrt_nonneg _
lemma retainedReconstructionSupport_nonempty (n : ℕ) (i : RetainedReconstructionLabel n) :
    (retainedReconstructionSupport n i).Nonempty := by
  rcases i with j|p|⟨j,m⟩
  · exact ⟨j,coTreeBall_self (by linarith [retainedProtectionScale_pos]) j⟩
  · obtain ⟨j,hj⟩:=p.property
    exact ⟨j,Finset.mem_biUnion.mpr ⟨j,hj,coTreeBall_self (by linarith [retainedProtectionScale_pos]) j⟩⟩
  · exact ⟨j,coTreeBall_self (by have :=retainedProtectionScale_pos;positivity) j⟩
lemma retainedReconstructionSupport_dist_le (n : ℕ) (i : RetainedReconstructionLabel n)
    {x y : CoTreeLink n} (hx : x∈retainedReconstructionSupport n i) (hy : y∈retainedReconstructionSupport n i) :
    dist x.val.val y.val.val≤retainedReconstructionDiameter n i := by
  rcases i with j|p|⟨j,m⟩
  · exact coTreeBall_dist_le j hx hy
  · exact retained_plaquetteBall_dist_le n p.val hx hy
  · exact coTreeBall_dist_le j hx hy

/-- Full support size, incidence and spatial diameter are paid for all three
retained-background interaction classes, uniformly in the torus volume. -/
theorem retained_reconstruction_support_row_le (n : ℕ) (x : CoTreeLink n) :
    (∑i : RetainedReconstructionLabel n,if x∈retainedReconstructionSupport n i then
      (Real.exp (retainedSpatialRate*retainedReconstructionDiameter n i)*retainedReconstructionActivity n i)*
        ((retainedReconstructionSupport n i).card:ℝ) else 0)≤1/8 := by
  have hb:=retained_bad_support_row_le n x
  have hc:=retained_curvature_support_row_le n x
  have hs:=retained_shell_support_row_le n x (n+3)
  let f : Plaquette 4 (doubleIndex n) → ℝ := fun p =>
    if x∈(coTreePlaquetteSupport p).biUnion (coTreeBall (retainedProtectionScale+4)) then
      (Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+4)+1))*retainedBadActivity)*
        (((coTreePlaquetteSupport p).biUnion (coTreeBall (retainedProtectionScale+4))).card:ℝ) else 0
  have hf : ∀p,0≤f p := by intro p;dsimp [f,retainedBadActivity];split_ifs <;> positivity
  have hc' : (∑p : CurvatureWitness n,f p.val)≤1/64 := by
    apply le_trans ?_ hc
    change (∑p : CurvatureWitness n,f p.val)≤∑p : Plaquette 4 (doubleIndex n),f p
    rw [←Fintype.sum_subtype_add_sum_subtype (fun p : Plaquette 4 (doubleIndex n) => (coTreePlaquetteSupport p).Nonempty) f]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun p _ => hf p.val))
  have he : (∑j : CoTreeLink n,∑m : Fin (n+3),
      if x∈coTreeBall (retainedProtectionScale+(m.val:ℝ)+3) j then
        (Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+(m.val:ℝ)+3)))*retainedShellActivity m.val)*
          ((coTreeBall (retainedProtectionScale+(m.val:ℝ)+3) j).card:ℝ) else 0)=
      ∑m∈Finset.range (n+3),∑j : CoTreeLink n,
        if x∈coTreeBall (retainedProtectionScale+(m:ℝ)+3) j then
          ((coTreeBall (retainedProtectionScale+(m:ℝ)+3) j).card:ℝ)*
            Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+(m:ℝ)+3)))*retainedShellActivity m else 0 := by
    rw [Finset.sum_comm]
    rw [←Fin.sum_univ_eq_sum_range (fun m => ∑j : CoTreeLink n,
      if x∈coTreeBall (retainedProtectionScale+(m:ℝ)+3) j then
        ((coTreeBall (retainedProtectionScale+(m:ℝ)+3) j).card:ℝ)*
          Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+(m:ℝ)+3)))*retainedShellActivity m else 0) (n+3)]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  dsimp only [retainedReconstructionSupport,retainedReconstructionDiameter,retainedReconstructionActivity]
  rw [he]
  change _+((∑p : CurvatureWitness n,f p.val)+_)≤_
  linarith

def retainedCouplingThreshold : ℝ :=
  max RelativeBackground.couplingThreshold (max (4*retainedThermalBudget/chartRadius^2)
    (2*retainedThreshold retainedWitnessCost/curvatureRadius^2))
lemma retainedCouplingThreshold_pos : 0<retainedCouplingThreshold :=
  RelativeBackground.couplingThreshold_pos.trans_le (le_max_left _ _)

theorem retained_thermal_validity {β : ℝ} (hβ : retainedCouplingThreshold≤β) :
    RelativeBackground.couplingThreshold≤β ∧ 0<thermalRadius retainedThermalBudget β ∧
    β*(thermalRadius retainedThermalBudget β)^2=retainedThermalBudget ∧
    2*thermalRadius retainedThermalBudget β≤chartRadius ∧
    thermalRadius retainedThermalBudget β<Real.pi ∧
    2*retainedThreshold retainedWitnessCost≤β*curvatureRadius^2 := by
  have hb : 0<β:=retainedCouplingThreshold_pos.trans_le hβ
  have hbc : RelativeBackground.couplingThreshold≤β:=(le_max_left _ _).trans hβ
  have hright := (le_max_right RelativeBackground.couplingThreshold _).trans hβ
  have hA : 4*retainedThermalBudget≤β*chartRadius^2 :=
    (div_le_iff₀ (sq_pos_of_pos chartRadius_pos)).mp ((le_max_left _ _).trans hright)
  have hB : 2*retainedThreshold retainedWitnessCost≤β*curvatureRadius^2 :=
    (div_le_iff₀ (sq_pos_of_pos curvatureRadius_pos)).mp ((le_max_right _ _).trans hright)
  have hr:=thermalRadius_pos retainedThermalBudget_pos hb
  have hsq:=thermalRadius_scaled_sq retainedThermalBudget_pos.le hb
  have hrr : (2*thermalRadius retainedThermalBudget β)^2≤chartRadius^2 := by
    apply (mul_le_mul_iff_right₀ hb).mp
    nlinarith
  have h2r : 2*thermalRadius retainedThermalBudget β≤chartRadius := by
    nlinarith [chartRadius_pos]
  exact ⟨hbc,hr,hsq,h2r,by linarith [chartRadius_lt_one,Real.two_le_pi],hB⟩

end Retained

namespace Retained

/-! ## Fixed-background selected-density cancellation -/
open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonBlockGauge WilsonLocalResponse
open SU2WilsonSmallField SU2WilsonSmallField.RelativeBackground
open SU2WilsonSmallField.Spatial (compactZero)
open Mettapedia.ProbabilityTheory.LogConcave (closedBallPiInclusion)
open Mettapedia.ProbabilityTheory.FiniteWitnesses Mettapedia.Combinatorics.PolymerGas


lemma pairEliminatedWeight_factor (n : ℕ) (β : ℝ) (c : CoarseConfig n) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (v : PairField n) :
    let _:=smallHaar_probability hr hrπ.le
    pairEliminatedWeight n β c hr hrπ s v=
      average (smallHaar r) (s (pairBad n r v))ᶜ (groupWeight n β c (referenceField n c)) (fun l => (v l).1)*
      average (smallHaar r) (s (pairBad n r v))ᶜ (groupWeight n β c (referenceField n c)) (fun l => (v l).2) := by
  have :=smallHaar_probability hr hrπ.le
  have :=pairGood_probability hr hrπ.le
  dsimp only
  change average (ProbabilityTheory.cond (su2Haar.prod su2Haar) (pairGood r))
    (s (pairBad n r v))ᶜ (pairWeight n β c) v=_
  simp only [average_apply]
  rw [cond_pairGood]
  have h:=average_pairProduct (smallHaar r) (smallHaar r) (s (pairBad n r v))ᶜ
    (groupWeight n β c (referenceField n c)) (groupWeight n β c (referenceField n c)) v
  simpa only [average_apply,pairProduct,pairWeight,ContinuousMap.coe_mk] using h

theorem compactLogNormalizer_masked_ordered_sum (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C T : Finset (CoTreeLink n))
    (b : SU2WilsonSmallField.Spatial.CompactField n r)
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) :
    RelativeBackground.compactLogNormalizer n β c u hr hrπ (C∪T)ᶜ (pin C (fun _ => compactZero hr.le) b)-
      RelativeBackground.compactLogNormalizer n β c u hr hrπ Cᶜ (fun _ => compactZero hr.le)=
      ∑i : Fin (Fintype.card (CoTreeLink n)),if e.symm i∈T then
        RelativeBackground.maskedNormalizerAnchor n β c u hr hrπ C (orderedPrefix e i.val∩T) (e.symm i) b else 0 := by
  have h:=sum_ordered_increments e (fun U => RelativeBackground.compactLogNormalizer n β c u hr hrπ (C∪(U∩T))ᶜ
    (pin C (fun _ => compactZero hr.le) b))
  simp only [Finset.univ_inter,Finset.empty_inter,Finset.union_empty,
    compactLogNormalizer_forcedCore_baseline] at h
  rw [←h]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hj : e.symm i∈T
  · simp only [hj,↓reduceIte,Finset.insert_inter_of_mem hj,RelativeBackground.maskedNormalizerAnchor,RelativeBackground.heldNormalizerAnchor,
      Finset.union_insert]
  · simp only [hj,↓reduceIte,Finset.insert_inter_of_notMem hj,sub_self]



/-- Held coordinates outside the clipped core, in the fixed insertion order. -/
def coreHeldPrefix (n : ℕ) (C H : Finset (CoTreeLink n))
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (j : CoTreeLink n) : Finset (CoTreeLink n) :=
  orderedPrefix e (e j).val∩(H\C)
lemma coreHeldPrefix_not_mem (n : ℕ) (C H : Finset (CoTreeLink n))
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (j : CoTreeLink n) :
    j∉coreHeldPrefix n C H e j := by
  intro hj
  have h:= (Finset.mem_inter.mp hj).1
  have hn : j∉orderedPrefix e (e j).val := by
    simpa only [Equiv.symm_apply_apply] using orderedPrefix_not_mem e (e j)
  exact hn h
lemma coreHeldPrefix_disjoint (n : ℕ) (C H : Finset (CoTreeLink n))
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (j : CoTreeLink n) :
    Disjoint C (coreHeldPrefix n C H e j) := by
  apply Finset.disjoint_left.mpr
  intro k hk hk'
  exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hk').2).2 hk

/-- Short normalizer anchor at fixed held and clipped-core sets. -/
def coreNearAnchor (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C H : Finset (CoTreeLink n))
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (j : CoTreeLink n)
    (R : ℝ) (v : Field n) : ℝ :=
  if j∈H\C then RelativeBackground.maskedNormalizerAnchor n β c u hr hrπ C
    (coreHeldPrefix n C H e j∩coTreeBall R j) j (compactClippedField n hr hrπ.le v) else 0

/-- Long normalizer shell with the retained-background core fixed. -/
def coreNormalizerShell (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C H : Finset (CoTreeLink n))
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (j : CoTreeLink n)
    (R : ℝ) (m : ℕ) (v : Field n) : ℝ :=
  if j∈H\C then maskedNormalizerShell n β c u hr hrπ C
    (coreHeldPrefix n C H e j) j (compactClippedField n hr hrπ.le v) R m else 0

/-- The held Jacobian and reference-volume correction remain explicit. -/
def coreReferenceTerm (n : ℕ) (r : ℝ) (C H : Finset (CoTreeLink n)) (j : CoTreeLink n)
    (v : Field n) : ℝ :=
  if j∈H then -Real.log (haarJacobian (logChart (forcedClippedGroupField n r C v j)))-
    Spatial.haarReferenceLogRatio r else 0

/-- Every original action change caused by clipping is retained. -/
def corePlaquetteCorrection (n : ℕ) (β r : ℝ) (c : CoarseConfig n) (u : Field n)
    (C : Finset (CoTreeLink n)) (p : Plaquette 4 (doubleIndex n)) (v : Field n) : ℝ :=
  -groupPlaquette n β c u p v+groupPlaquette n β c u p (forcedClippedGroupField n r C v)

lemma sum_coreReferenceTerm (n : ℕ) (r : ℝ) (C H : Finset (CoTreeLink n)) (v : Field n) :
    (∑j,coreReferenceTerm n r C H j v)=
      -(∑j∈H,Real.log (haarJacobian (logChart (forcedClippedGroupField n r C v j))))-
        (H.card:ℝ)*Spatial.haarReferenceLogRatio r := by
  simp only [coreReferenceTerm,←Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
    Finset.sum_const,nsmul_eq_mul]
lemma sum_corePlaquetteCorrection (n : ℕ) (β r : ℝ) (c : CoarseConfig n) (u : Field n)
    (C : Finset (CoTreeLink n)) (v : Field n) :
    (∑p,corePlaquetteCorrection n β r c u C p v)=
      Real.log (groupWeight n β c u v)-Real.log (groupWeight n β c u (forcedClippedGroupField n r C v)) := by
  simp only [corePlaquetteCorrection,Finset.sum_add_distrib,Finset.sum_neg_distrib,log_groupWeight_eq_sum]
  ring

/-- Exact normalizer decomposition around the fixed clipped core. -/
theorem compactLogNormalizer_core_sum (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C H : Finset (CoTreeLink n)) (hCH : C⊆H)
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (R : ℝ) (N : ℕ)
    (hcover : ∀j k : CoTreeLink n,dist j.val.val k.val.val≤R+(N:ℝ)) (v : Field n) :
    RelativeBackground.compactLogNormalizer n β c u hr hrπ Hᶜ (forcedCompactField n hr hrπ.le C v)=
      RelativeBackground.compactLogNormalizer n β c u hr hrπ Cᶜ (fun _ => compactZero hr.le)+
      (∑j,coreNearAnchor n β c u hr hrπ C H e j R v)+
      ∑j,∑m∈Finset.range N,coreNormalizerShell n β c u hr hrπ C H e j R m v := by
  let T:=H\C
  let b:=compactClippedField n hr hrπ.le v
  have h:=compactLogNormalizer_masked_ordered_sum n β c u hr hrπ C T b e
  have hCT : C∪T=H := by
    dsimp only [T]
    exact Finset.union_sdiff_of_subset hCH
  rw [hCT] at h
  let F : CoTreeLink n → ℝ := fun j => if j∈T then
    RelativeBackground.maskedNormalizerAnchor n β c u hr hrπ C (coreHeldPrefix n C H e j) j b else 0
  have he : (∑i : Fin (Fintype.card (CoTreeLink n)),if e.symm i∈T then
      RelativeBackground.maskedNormalizerAnchor n β c u hr hrπ C (orderedPrefix e i.val∩T) (e.symm i) b else 0)=∑j,F j := by
    simpa only [F,coreHeldPrefix,T,Equiv.apply_symm_apply] using e.symm.sum_comp F
  rw [he] at h
  have hF (j : CoTreeLink n) : F j=coreNearAnchor n β c u hr hrπ C H e j R v+
      ∑m∈Finset.range N,coreNormalizerShell n β c u hr hrπ C H e j R m v := by
    by_cases hj : j∈T
    · simp only [F,coreNearAnchor,coreNormalizerShell,T] at hj ⊢
      simp only [hj,↓reduceIte]
      exact maskedNormalizerAnchor_eq_shell_sum n β c u hr hrπ C _ j b R N (fun k _ => hcover j k)
    · simp only [F,coreNearAnchor,coreNormalizerShell,T] at hj ⊢
      simp only [hj,↓reduceIte,Finset.sum_const_zero,add_zero]
  simp_rw [hF] at h
  rw [Finset.sum_add_distrib] at h
  change RelativeBackground.compactLogNormalizer n β c u hr hrπ Hᶜ (pin C (fun _ => compactZero hr.le) b)=_
  linarith

/-- Original action, held Jacobian, and compact normalizer for the actual
small-Haar integral around an arbitrary retained background. -/
theorem log_average_smallHaar_forcedCore (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C s : Finset (CoTreeLink n)) (v : Field n)
    (hs : s⊆patternGoodRegion n (C∪groupBad n r v)) :
    let _:=smallHaar_probability hr hrπ.le
    Real.log (average (smallHaar r) sᶜ (groupWeight n β c u) v)=
      Real.log (groupWeight n β c u v)-Real.log (groupWeight n β c u (forcedClippedGroupField n r C v))+
      RelativeBackground.compactLogNormalizer n β c u hr hrπ s (forcedCompactField n hr hrπ.le C v)-
      (∑j∈sᶜ,Real.log (haarJacobian (logChart (forcedClippedGroupField n r C v j))))+
      (s.card:ℝ)*Spatial.haarReferenceLogRatio r := by
  have :=smallHaar_probability hr hrπ.le
  dsimp only
  rw [average_smallHaar_forcedClipped n β c u hr hrπ.le C v s hs]
  rw [Real.log_mul (div_ne_zero (groupWeight_pos n β c u _).ne' (groupWeight_pos n β c u _).ne')
      (average_pos (smallHaar r) _ _ (groupWeight_pos n β c u) _).ne',
    Real.log_div (groupWeight_pos n β c u _).ne' (groupWeight_pos n β c u _).ne']
  have hcalc:=log_average_smallHaar_eq_compactLogNormalizer n β c u hr hrπ s
    (forcedCompactField n hr hrπ.le C v)
  rw [expField_forcedCompactField] at hcalc
  have he (j : CoTreeLink n) : closedBallPiInclusion r (forcedCompactField n hr hrπ.le C v) j=
      logChart (forcedClippedGroupField n r C v j) := by
    by_cases hj : j∈C
    · simp [forcedCompactField,forcedClippedGroupField,pin,hj,closedBallPiInclusion,compactZero]
    · simp only [forcedCompactField,forcedClippedGroupField,pin,hj,↓reduceIte,closedBallPiInclusion,compactClippedField]
  simp_rw [he] at hcalc
  rw [hcalc]
  ring

/-- Complete supported density with the background-dependent vacuum scalar
and all finite normalizer shells retained exactly. -/
theorem log_average_smallHaar_core_supported_sum (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C s : Finset (CoTreeLink n)) (hCs : C⊆sᶜ)
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (R : ℝ) (N : ℕ)
    (hcover : ∀j k : CoTreeLink n,dist j.val.val k.val.val≤R+(N:ℝ)) (v : Field n)
    (hs : s⊆patternGoodRegion n (C∪groupBad n r v)) :
    let _:=smallHaar_probability hr hrπ.le
    Real.log (average (smallHaar r) sᶜ (groupWeight n β c u) v)=
      RelativeBackground.compactLogNormalizer n β c u hr hrπ Cᶜ (fun _ => compactZero hr.le)+
      (Fintype.card (CoTreeLink n):ℝ)*Spatial.haarReferenceLogRatio r+
      (∑j,coreNearAnchor n β c u hr hrπ C sᶜ e j R v)+
      (∑j,coreReferenceTerm n r C sᶜ j v)+
      (∑p,corePlaquetteCorrection n β r c u C p v)+
      ∑j,∑m∈Finset.range N,coreNormalizerShell n β c u hr hrπ C sᶜ e j R m v := by
  have :=smallHaar_probability hr hrπ.le
  dsimp only
  have hnormal:=compactLogNormalizer_core_sum n β c u hr hrπ C sᶜ hCs e R N hcover v
  simp only [compl_compl] at hnormal
  rw [log_average_smallHaar_forcedCore n β c u hr hrπ C s v hs,hnormal,
    sum_coreReferenceTerm,sum_corePlaquetteCorrection]
  have hc' : (s.card:ℝ)+(sᶜ.card:ℝ)=Fintype.card (CoTreeLink n) := by
    exact_mod_cast Finset.card_add_card_compl s
  rw [←hc']
  ring



lemma coreNearAnchor_local (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r R : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (hR : 0≤R) (C H : Finset (CoTreeLink n))
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (j : CoTreeLink n) :
    DependsOn (coTreeBall R j) (coreNearAnchor n β c u hr hrπ C H e j R) := by
  intro v w he
  unfold coreNearAnchor
  split_ifs
  · apply maskedNormalizerAnchor_local
    intro l hl
    apply compactClippedField_congr_at
    apply he
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact coTreeBall_self hR _
    · exact (Finset.mem_inter.mp hl).2
  · rfl

lemma coreNormalizerShell_local (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r R : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (hR : 0≤R) (C H : Finset (CoTreeLink n))
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (j : CoTreeLink n) (m : ℕ) :
    DependsOn (coTreeBall (R+((m+1:ℕ):ℝ)) j) (coreNormalizerShell n β c u hr hrπ C H e j R m) := by
  intro v w he
  unfold coreNormalizerShell
  split_ifs
  · apply maskedNormalizerShell_local n β c u hr hrπ C _ _ j _ _ hR m rfl
    intro l hl
    exact compactClippedField_congr_at n hr hrπ.le v w l (he l hl)
  · rfl

lemma coreReferenceTerm_local (n : ℕ) (r : ℝ) (C H : Finset (CoTreeLink n)) (j : CoTreeLink n) :
    DependsOn {j} (coreReferenceTerm n r C H j) := by
  intro v w he
  have hj:=he j (Finset.mem_singleton_self j)
  simp only [coreReferenceTerm,forcedClippedGroupField,pin,clippedGroupField,hj]

lemma corePlaquetteCorrection_local (n : ℕ) (β r : ℝ) (c : CoarseConfig n) (u : Field n)
    (C : Finset (CoTreeLink n)) (p : Plaquette 4 (doubleIndex n)) :
    DependsOn (coTreePlaquetteSupport p) (corePlaquetteCorrection n β r c u C p) := by
  intro v w he
  have hclip : ∀l∈coTreePlaquetteSupport p,forcedClippedGroupField n r C v l=forcedClippedGroupField n r C w l := by
    intro l hl
    simp only [forcedClippedGroupField,pin,clippedGroupField,he l hl]
  simp only [corePlaquetteCorrection,groupPlaquette_local n β c u p v w he,
    groupPlaquette_local n β c u p (forcedClippedGroupField n r C v) (forcedClippedGroupField n r C w) hclip]

lemma corePlaquetteCorrection_zero (n : ℕ) (β r : ℝ) (c : CoarseConfig n) (u : Field n)
    (C : Finset (CoTreeLink n)) (p : Plaquette 4 (doubleIndex n)) (v : Field n)
    (hgood : Disjoint (coTreePlaquetteSupport p) (C∪groupBad n r v)) :
    corePlaquetteCorrection n β r c u C p v=0 := by
  have he : groupPlaquette n β c u p (forcedClippedGroupField n r C v)=groupPlaquette n β c u p v := by
    apply groupPlaquette_local
    intro l hl
    exact forcedClippedGroupField_good n r C v l (Finset.disjoint_left.mp hgood hl)
  simp only [corePlaquetteCorrection,he,neg_add_cancel]

/-- Shell smallness requires curvature control only outside the fixed core. -/
lemma coreNormalizerShell_bound (n : ℕ) {β r : ℝ} (hβ : RelativeBackground.couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (hrπ : r<Real.pi) (c : CoarseConfig n) (u : Field n)
    (C H : Finset (CoTreeLink n)) (hc : CurvatureAdmissible n c u Cᶜ)
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (j : CoTreeLink n) (R : ℝ) (m : ℕ) (v : Field n) :
    |coreNormalizerShell n β c u hr hrπ C H e j R m v|≤8*β*r^2*RelativeBackground.boundaryPatchDecay (R+(m:ℝ)) := by
  unfold coreNormalizerShell
  split_ifs with hj
  · exact abs_maskedNormalizerShell_le n hβ hr hrr hrπ c u C _ hc
      (coreHeldPrefix_disjoint n C H e j) j (Finset.mem_sdiff.mp hj).2
      (coreHeldPrefix_not_mem n C H e j) _ R m
  · simp only [abs_zero]
    exact mul_nonneg (by have hβ0 := RelativeBackground.couplingThreshold_pos.trans_le hβ;positivity)
      (RelativeBackground.boundaryPatchDecay_pos _).le

/-- The exact short part, including its background-dependent scalar. -/
def coreReferenceLog (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C H : Finset (CoTreeLink n))
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (R : ℝ) (v : Field n) : ℝ :=
  RelativeBackground.compactLogNormalizer n β c u hr hrπ Cᶜ (fun _ => compactZero hr.le)+
    (Fintype.card (CoTreeLink n):ℝ)*Spatial.haarReferenceLogRatio r+
    (∑j,coreNearAnchor n β c u hr hrπ C H e j R v)+
    (∑j,coreReferenceTerm n r C H j v)+
    ∑p,corePlaquetteCorrection n β r c u C p v

lemma log_average_smallHaar_core_reference_shells (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r R : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (hR : 0≤R) (C s : Finset (CoTreeLink n)) (hCs : C⊆sᶜ)
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (v : Field n)
    (hs : s⊆patternGoodRegion n (C∪groupBad n r v)) :
    let _:=smallHaar_probability hr hrπ.le
    Real.log (average (smallHaar r) sᶜ (groupWeight n β c u) v)=
      coreReferenceLog n β c u hr hrπ C sᶜ e R v+
      ∑i : ReconstructionShell n,coreNormalizerShell n β c u hr hrπ C sᶜ e i.1 R i.2.val v := by
  have :=smallHaar_probability hr hrπ.le
  dsimp only
  rw [log_average_smallHaar_core_supported_sum n β c u hr hrπ C s hCs e R (n+3) (coTree_shell_cover n hR) v hs]
  unfold coreReferenceLog
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  exact (Fin.sum_univ_eq_sum_range (fun m => coreNormalizerShell n β c u hr hrπ C sᶜ e j R m v) (n+3)).symm



lemma patternGoodRegion_antitone (n : ℕ) {B D : Finset (CoTreeLink n)} (hBD : B⊆D) :
    patternGoodRegion n D⊆patternGoodRegion n B := by
  intro j hj
  by_contra h
  have he: j∈(patternGoodRegion n B)ᶜ:=Finset.mem_compl.mpr h
  obtain ⟨k,hk,hkb⟩:=(mem_patternGoodRegion_compl n B j).mp he
  have he': j∈(patternGoodRegion n D)ᶜ:=(mem_patternGoodRegion_compl n D j).mpr ⟨k,hk,hBD hkb⟩
  exact (Finset.mem_compl.mp he') hj

lemma core_subset_marked_held (n : ℕ) (C K B : Finset (CoTreeLink n)) :
    C⊆(markedGoodRegion n K (C∪B))ᶜ := by
  intro j hj
  exact Finset.mem_compl.mpr (fun h =>
    Finset.disjoint_left.mp (markedGoodRegion_disjoint n K (C∪B)) h (Finset.mem_union_left _ hj))

lemma core_markedGoodRegion_subset (n : ℕ) (C K B : Finset (CoTreeLink n)) (r : ℝ) (v : Field n)
    (hv : groupBad n r v⊆B) :
    markedGoodRegion n K (C∪B)⊆patternGoodRegion n (C∪groupBad n r v) :=
  (markedGoodRegion_subset n K (C∪B)).trans (patternGoodRegion_antitone n (Finset.union_subset_union_right hv))

/-- Short held supports are enclosed by an active bad/core support or an
endpoint patch. The common bad pattern is fixed in this statement. -/
lemma core_held_support_cut (n : ℕ) (R : ℝ) (C K B S : Finset (CoTreeLink n))
    (hbad : ∀k∈C∪B,coTreeBall (R+4) k⊆S ∨ Disjoint (coTreeBall (R+4) k) S)
    (hmarked : ∀k∈K,coTreeBall (R+2) k⊆S ∨ Disjoint (coTreeBall (R+2) k) S)
    (j : CoTreeLink n) (hj : j∈(markedGoodRegion n K (C∪B))ᶜ) :
    coTreeBall (R+2) j⊆S ∨ Disjoint (coTreeBall (R+2) j) S := by
  rw [markedGoodRegion_compl] at hj
  rcases Finset.mem_union.mp hj with hj|hj
  · obtain ⟨k,hk,hkb⟩:=(mem_patternGoodRegion_compl n (C∪B) j).mp hj
    have hs : coTreeBall (R+2) j⊆coTreeBall (R+4) k := by
      simpa only [show R+2+2=R+4 by ring] using
        coTreeBall_translate_subset j k (Finset.mem_filter.mp hk).2 (t:=R+2)
    rcases hbad k hkb with h|h
    · exact Or.inl (hs.trans h)
    · exact Or.inr (h.mono_left hs)
  · exact hmarked j hj

lemma corePlaquetteCorrection_replica_swap (n : ℕ) (β r : ℝ) (c : CoarseConfig n) (u : Field n)
    {R : ℝ} (hR : 0≤R) (C B S : Finset (CoTreeLink n)) (q : Plaquette 4 (doubleIndex n))
    (p : Field n×Field n) (hB : replicaBad n r p⊆B)
    (hbad : ∀k∈C∪B,coTreeBall (R+4) k⊆S ∨ Disjoint (coTreeBall (R+4) k) S) :
    corePlaquetteCorrection n β r c u C q (replicaSwap S p).1+
      corePlaquetteCorrection n β r c u C q (replicaSwap S p).2=
    corePlaquetteCorrection n β r c u C q p.1+corePlaquetteCorrection n β r c u C q p.2 := by
  let P := fun v => ¬Disjoint (coTreePlaquetteSupport q) (C∪groupBad n r v)
  have hactivity (z : Field n×Field n) : (P z.1 ∨ P z.2) ↔
      ¬Disjoint (coTreePlaquetteSupport q) (C∪replicaBad n r z) := by
    simp only [P,replicaBad,Finset.disjoint_union_right]
    tauto
  apply replica_sum_swap_of_activity P
    (fun v hv => corePlaquetteCorrection_zero n β r c u C q v (not_not.mp hv))
    (corePlaquetteCorrection_local n β r c u C q) p
  · rw [hactivity,hactivity,replicaBad_swap]
  · intro hp
    obtain ⟨k,hk,hkb⟩:=Finset.not_disjoint_iff.mp ((hactivity p).mp hp)
    have hs := (coTreePlaquetteSupport_subset_ball q hk).trans
      (coTreeBall_mono (by linarith : (1:ℝ)≤R+4) k)
    have hkB : k∈C∪B := (Finset.union_subset_union_right hB) hkb
    rcases hbad k hkB with h|h
    · exact Or.inl (hs.trans h)
    · exact Or.inr (h.mono_left hs)

/-- The complete short part is replica-swap invariant without any smallness
assumption on its action or Jacobian corrections. -/
theorem coreReferenceLog_replica_swap (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r R : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (hR : 0≤R) (C K B S : Finset (CoTreeLink n))
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (p : Field n×Field n)
    (hB : replicaBad n r p⊆B)
    (hbad : ∀k∈C∪B,coTreeBall (R+4) k⊆S ∨ Disjoint (coTreeBall (R+4) k) S)
    (hmarked : ∀k∈K,coTreeBall (R+2) k⊆S ∨ Disjoint (coTreeBall (R+2) k) S) :
    coreReferenceLog n β c u hr hrπ C (markedGoodRegion n K (C∪B))ᶜ e R (replicaSwap S p).1+
      coreReferenceLog n β c u hr hrπ C (markedGoodRegion n K (C∪B))ᶜ e R (replicaSwap S p).2=
    coreReferenceLog n β c u hr hrπ C (markedGoodRegion n K (C∪B))ᶜ e R p.1+
      coreReferenceLog n β c u hr hrπ C (markedGoodRegion n K (C∪B))ᶜ e R p.2 := by
  let H:=(markedGoodRegion n K (C∪B))ᶜ
  have hnear (j : CoTreeLink n) :
      coreNearAnchor n β c u hr hrπ C H e j R (replicaSwap S p).1+
        coreNearAnchor n β c u hr hrπ C H e j R (replicaSwap S p).2=
      coreNearAnchor n β c u hr hrπ C H e j R p.1+coreNearAnchor n β c u hr hrπ C H e j R p.2 := by
    by_cases hj : j∈H\C
    · exact replica_sum_swap ((coreNearAnchor_local n β c u hr hrπ hR C H e j).mono
        (coTreeBall_mono (by linarith : R≤R+2) j))
        (core_held_support_cut n R C K B S hbad hmarked j (Finset.mem_sdiff.mp hj).1) p
    · simp only [coreNearAnchor,hj,↓reduceIte]
  have href (j : CoTreeLink n) :
      coreReferenceTerm n r C H j (replicaSwap S p).1+coreReferenceTerm n r C H j (replicaSwap S p).2=
      coreReferenceTerm n r C H j p.1+coreReferenceTerm n r C H j p.2 := by
    by_cases hj : j∈H
    · have hs : ({j} : Finset (CoTreeLink n))⊆coTreeBall (R+2) j :=
        Finset.singleton_subset_iff.mpr (coTreeBall_self (by linarith : 0≤R+2) j)
      exact replica_sum_swap ((coreReferenceTerm_local n r C H j).mono hs)
        (core_held_support_cut n R C K B S hbad hmarked j hj) p
    · simp only [coreReferenceTerm,hj,↓reduceIte]
  have hn:=Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl (fun j _ => hnear j)
  have hr':=Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl (fun j _ => href j)
  have hp:=Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
    (fun q _ => corePlaquetteCorrection_replica_swap n β r c u hR C B S q p hB hbad)
  simp only [Finset.sum_add_distrib] at hn hr' hp
  unfold coreReferenceLog
  change _=_
  dsimp only [H] at hn hr'
  linarith



/-- On an invariant common defect pattern, the complete selected density
is preserved by exchanging any unsplit core/bad, endpoint and selected-shell
supports. All unselected shell normalizers cancel exactly. -/
theorem core_selected_density_swap (n : ℕ) {β r R : ℝ}
    (hβ : RelativeBackground.couplingThreshold≤β) (hr : 0<r) (hrr : 2*r≤chartRadius)
    (hrπ : r<Real.pi) (hR : 0≤R) (c : CoarseConfig n) (u : Field n)
    (C K B S : Finset (CoTreeLink n)) (hc : CurvatureAdmissible n c u Cᶜ)
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (a : ReconstructionShell n → Bool) (p : Field n×Field n) (hB : replicaBad n r p⊆B)
    (hbad : ∀k∈C∪B,coTreeBall (R+4) k⊆S ∨ Disjoint (coTreeBall (R+4) k) S)
    (hmarked : ∀k∈K,coTreeBall (R+2) k⊆S ∨ Disjoint (coTreeBall (R+2) k) S)
    (hshell : ∀i,a i=true → coTreeBall (R+(i.2.val:ℝ)+3) i.1⊆S ∨
      Disjoint (coTreeBall (R+(i.2.val:ℝ)+3) i.1) S) :
    let _:=smallHaar_probability hr hrπ.le
    let H:=(markedGoodRegion n K (C∪B))ᶜ
    let W:=average (smallHaar r) H (groupWeight n β c u)
    let φ:=fun i : ReconstructionShell n => coreNormalizerShell n β c u hr hrπ C H e i.1 R i.2.val
    let b:=fun i : ReconstructionShell n => 8*β*r^2*RelativeBackground.boundaryPatchDecay (R+(i.2.val:ℝ))
    W (replicaSwap S p).1*W (replicaSwap S p).2*
      activationWeight (fun i => factorActivation (pairRemainder φ b i (replicaSwap S p))) a=
    W p.1*W p.2*activationWeight (fun i => factorActivation (pairRemainder φ b i p)) a := by
  have :=smallHaar_probability hr hrπ.le
  let s:=markedGoodRegion n K (C∪B)
  let H:=sᶜ
  let W:=average (smallHaar r) H (groupWeight n β c u)
  let φ:=fun i : ReconstructionShell n => coreNormalizerShell n β c u hr hrπ C H e i.1 R i.2.val
  let b:=fun i : ReconstructionShell n => 8*β*r^2*RelativeBackground.boundaryPatchDecay (R+(i.2.val:ℝ))
  let Q:=coreReferenceLog n β c u hr hrπ C H e R
  have hb (i : ReconstructionShell n) (v : Field n) : |φ i v|≤b i :=
    coreNormalizerShell_bound n hβ hr hrr hrπ c u C H hc e i.1 R i.2.val v
  have hlog (v : Field n) (hv : groupBad n r v⊆B) : Real.log (W v)=Q v+∑i,φ i v :=
    log_average_smallHaar_core_reference_shells n β c u hr hrπ hR C s
      (core_subset_marked_held n C K B) e v (core_markedGoodRegion_subset n C K B r v hv)
  have hswap : replicaBad n r (replicaSwap S p)⊆B := by rw [replicaBad_swap];exact hB
  dsimp only
  apply density_pair_activation_congr_at W Q
    (fun v => average_pos (smallHaar r) H (groupWeight n β c u) (groupWeight_pos n β c u) v)
    φ b hb a (replicaSwap S p) p
    (hlog _ (Finset.subset_union_left.trans hswap))
    (hlog _ (Finset.subset_union_right.trans hswap))
    (hlog _ (Finset.subset_union_left.trans hB))
    (hlog _ (Finset.subset_union_right.trans hB))
  · exact coreReferenceLog_replica_swap n β c u hr hrπ hR C K B S e p hB hbad hmarked
  · intro i hi
    apply replica_sum_swap _ (hshell i hi) p
    have h:=coreNormalizerShell_local n β c u hr hrπ hR C H e i.1 i.2.val
    apply h.mono
    apply coTreeBall_mono
    norm_num only [Nat.cast_add,Nat.cast_one]
    linarith



/-- Physical curvature witnesses, the common pair defects, and selected
normalizer shells remain distinct labels. -/
def retainedReconstructionActive (n : ℕ) (c : CoarseConfig n) (B : Finset (CoTreeLink n))
    (a : ReconstructionShell n → Bool) : RetainedReconstructionLabel n → Prop
  | .inl j => j∈B
  | .inr (.inl p) => curvatureRadius<curvatureSize n c (referenceField n c) p.val
  | .inr (.inr i) => a i=true

def retainedReconstructionConnection (n : ℕ) (c : CoarseConfig n) (B : Finset (CoTreeLink n))
    (a : ReconstructionShell n → Bool) (p q : Plaquette 4 (doubleIndex n)) : Prop :=
  ∃x∈reconstructionPatch n retainedProtectionScale p,∃y∈reconstructionPatch n retainedProtectionScale q,
    (selectedSupportGraph (retainedReconstructionSupport n) (retainedReconstructionActive n c B a)).Reachable x y

def retainedReconstructionCut (n : ℕ) (c : CoarseConfig n) (B : Finset (CoTreeLink n))
    (a : ReconstructionShell n → Bool) (p : Plaquette 4 (doubleIndex n)) : Finset (CoTreeLink n) :=
  selectedSupportCut (retainedReconstructionSupport n) (retainedReconstructionActive n c B a)
    (reconstructionPatch n retainedProtectionScale p)

lemma retainedReconstructionCut_bad (n : ℕ) (c : CoarseConfig n) (B : Finset (CoTreeLink n))
    (a : ReconstructionShell n → Bool) (p : Plaquette 4 (doubleIndex n)) (j : CoTreeLink n) (hj : j∈B) :
    coTreeBall (retainedProtectionScale+4) j⊆retainedReconstructionCut n c B a p ∨
      Disjoint (coTreeBall (retainedProtectionScale+4) j) (retainedReconstructionCut n c B a p) :=
  selectedSupportCut_whole (retainedReconstructionSupport n) (retainedReconstructionActive n c B a)
    (reconstructionPatch n retainedProtectionScale p) (.inl j) hj

lemma retainedReconstructionCut_core (n : ℕ) (c : CoarseConfig n) (B : Finset (CoTreeLink n))
    (a : ReconstructionShell n → Bool) (p : Plaquette 4 (doubleIndex n)) (j : CoTreeLink n)
    (hj : j∈referenceBadCore n c) :
    coTreeBall (retainedProtectionScale+4) j⊆retainedReconstructionCut n c B a p ∨
      Disjoint (coTreeBall (retainedProtectionScale+4) j) (retainedReconstructionCut n c B a p) := by
  obtain ⟨q,hjq,hq⟩:=(Finset.mem_filter.mp hj).2
  have hjq' : j∈coTreePlaquetteSupport q:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjq⟩
  let v : CurvatureWitness n:=⟨q,⟨j,hjq'⟩⟩
  have hs : coTreeBall (retainedProtectionScale+4) j⊆retainedReconstructionSupport n (.inr (.inl v)) := by
    intro k hk
    exact Finset.mem_biUnion.mpr ⟨j,hjq',hk⟩
  have hcut:=selectedSupportCut_whole (retainedReconstructionSupport n) (retainedReconstructionActive n c B a)
    (reconstructionPatch n retainedProtectionScale p) (.inr (.inl v)) hq
  rcases hcut with h|h
  · exact Or.inl (hs.trans h)
  · exact Or.inr (h.mono_left hs)

lemma retainedReconstructionCut_core_bad (n : ℕ) (c : CoarseConfig n) (B : Finset (CoTreeLink n))
    (a : ReconstructionShell n → Bool) (p : Plaquette 4 (doubleIndex n)) (j : CoTreeLink n)
    (hj : j∈referenceBadCore n c∪B) :
    coTreeBall (retainedProtectionScale+4) j⊆retainedReconstructionCut n c B a p ∨
      Disjoint (coTreeBall (retainedProtectionScale+4) j) (retainedReconstructionCut n c B a p) := by
  rcases Finset.mem_union.mp hj with h|h
  · exact retainedReconstructionCut_core n c B a p j h
  · exact retainedReconstructionCut_bad n c B a p j h

lemma retainedReconstructionCut_shell (n : ℕ) (c : CoarseConfig n) (B : Finset (CoTreeLink n))
    (a : ReconstructionShell n → Bool) (p : Plaquette 4 (doubleIndex n)) (i : ReconstructionShell n)
    (hi : a i=true) :
    coTreeBall (retainedProtectionScale+(i.2.val:ℝ)+3) i.1⊆retainedReconstructionCut n c B a p ∨
      Disjoint (coTreeBall (retainedProtectionScale+(i.2.val:ℝ)+3) i.1) (retainedReconstructionCut n c B a p) :=
  selectedSupportCut_whole (retainedReconstructionSupport n) (retainedReconstructionActive n c B a)
    (reconstructionPatch n retainedProtectionScale p) (.inr (.inr i)) hi

lemma retainedReconstructionCut_source (n : ℕ) (c : CoarseConfig n) (B : Finset (CoTreeLink n))
    (a : ReconstructionShell n → Bool) (p : Plaquette 4 (doubleIndex n)) :
    reconstructionPatch n retainedProtectionScale p⊆retainedReconstructionCut n c B a p :=
  subset_selectedSupportCut _ _ _

lemma retainedReconstructionCut_target (n : ℕ) (c : CoarseConfig n) (B : Finset (CoTreeLink n))
    (a : ReconstructionShell n → Bool) (p q : Plaquette 4 (doubleIndex n))
    (hno : ¬retainedReconstructionConnection n c B a p q) :
    Disjoint (reconstructionPatch n retainedProtectionScale q) (retainedReconstructionCut n c B a p) :=
  selectedSupportCut_separates _ _ _ _ hno

lemma retainedReconstructionCut_marked (n : ℕ) (c : CoarseConfig n) (B : Finset (CoTreeLink n))
    (a : ReconstructionShell n → Bool) (p q : Plaquette 4 (doubleIndex n))
    (hno : ¬retainedReconstructionConnection n c B a p q)
    (j : CoTreeLink n) (hj : j∈coTreePlaquetteSupport p∪coTreePlaquetteSupport q) :
    coTreeBall (retainedProtectionScale+2) j⊆retainedReconstructionCut n c B a p ∨
      Disjoint (coTreeBall (retainedProtectionScale+2) j) (retainedReconstructionCut n c B a p) := by
  rcases Finset.mem_union.mp hj with h|h
  · exact Or.inl ((reconstructionPatch_ball_subset n _ p h).trans (retainedReconstructionCut_source n c B a p))
  · exact Or.inr ((retainedReconstructionCut_target n c B a p q hno).mono_left (reconstructionPatch_ball_subset n _ q h))



lemma measurable_coreNormalizerShell (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C H : Finset (CoTreeLink n))
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (j : CoTreeLink n) (R : ℝ) (m : ℕ) :
    Measurable (coreNormalizerShell n β c u hr hrπ C H e j R m) := by
  have hpin : Measurable (fun v : Field n => pin C (fun _ => compactZero hr.le) (compactClippedField n hr hrπ.le v)) :=
    (pinMap C).continuous.measurable.comp (measurable_const.prodMk (measurable_compactClippedField n hr hrπ.le))
  have ha (T : Finset (CoTreeLink n)) : Measurable (fun v : Field n =>
      RelativeBackground.maskedNormalizerAnchor n β c u hr hrπ C T j (compactClippedField n hr hrπ.le v)) :=
    ((RelativeBackground.continuous_compactLogNormalizer n β c u hr hrπ (insert j (C∪T))ᶜ).measurable.comp hpin).sub
      ((RelativeBackground.continuous_compactLogNormalizer n β c u hr hrπ (C∪T)ᶜ).measurable.comp hpin)
  unfold coreNormalizerShell
  split_ifs
  · exact (ha _).sub (ha _)
  · exact measurable_const

def coreShellActivation (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C H : Finset (CoTreeLink n))
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (R : ℝ)
    (i : ReconstructionShell n) (z : Field n×Field n) : ℝ :=
  factorActivation (pairRemainder
    (fun j : ReconstructionShell n => coreNormalizerShell n β c u hr hrπ C H e j.1 R j.2.val)
    (fun j : ReconstructionShell n => 8*β*r^2*RelativeBackground.boundaryPatchDecay (R+(j.2.val:ℝ))) i z)

lemma measurable_coreShellActivation (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C H : Finset (CoTreeLink n))
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (R : ℝ) (i : ReconstructionShell n) :
    Measurable (coreShellActivation n β c u hr hrπ C H e R i) := by
  have hm:=measurable_coreNormalizerShell n β c u hr hrπ C H e i.1 R i.2.val
  unfold coreShellActivation factorActivation pairRemainder
  fun_prop

lemma coreShellActivation_bounds (n : ℕ) {β r : ℝ} (hβ : RelativeBackground.couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (hrπ : r<Real.pi) (c : CoarseConfig n) (u : Field n)
    (C H : Finset (CoTreeLink n)) (hc : CurvatureAdmissible n c u Cᶜ)
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (R : ℝ)
    (i : ReconstructionShell n) (z : Field n×Field n) :
    0≤coreShellActivation n β c u hr hrπ C H e R i z ∧
    coreShellActivation n β c u hr hrπ C H e R i z≤1 ∧
    coreShellActivation n β c u hr hrπ C H e R i z≤
      Real.exp (4*(8*β*r^2*RelativeBackground.boundaryPatchDecay (R+(i.2.val:ℝ))))-1 := by
  let φ:=fun j : ReconstructionShell n => coreNormalizerShell n β c u hr hrπ C H e j.1 R j.2.val
  let b:=fun j : ReconstructionShell n => 8*β*r^2*RelativeBackground.boundaryPatchDecay (R+(j.2.val:ℝ))
  have hb (j : ReconstructionShell n) (v : Field n) : |φ j v|≤b j :=
    coreNormalizerShell_bound n hβ hr hrr hrπ c u C H hc e j.1 R j.2.val v
  exact ⟨factorActivation_nonneg (pairRemainder_nonneg φ b hb i z),
    factorActivation_le_one (pairRemainder_nonneg φ b hb i z),pairActivation_le φ b hb i z⟩

lemma integrable_core_selected_pair (n : ℕ) {β r : ℝ} (hβ : RelativeBackground.couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (hrπ : r<Real.pi) (c : CoarseConfig n) (u : Field n)
    (C H : Finset (CoTreeLink n)) (hc : CurvatureAdmissible n c u Cᶜ)
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (R : ℝ)
    (a : ReconstructionShell n → Bool) (F : C(Field n×Field n,ℝ)) :
    let _:=smallHaar_probability hr hrπ.le
    let W:=average (smallHaar r) H (groupWeight n β c u)
    Integrable (fun z => F z*(W z.1*W z.2*
      activationWeight (fun i => coreShellActivation n β c u hr hrπ C H e R i z) a))
      ((volume : Measure (Field n)).prod volume) := by
  have :=smallHaar_probability hr hrπ.le
  let W:=average (smallHaar r) H (groupWeight n β c u)
  let w:=fun z : Field n×Field n => activationWeight (fun i => coreShellActivation n β c u hr hrπ C H e R i z) a
  have hmw : Measurable w:=measurable_activationWeight _ (measurable_coreShellActivation n β c u hr hrπ C H e R) a
  have hb (z : Field n×Field n) : ‖w z‖≤1 := by
    have hn:=activationWeight_nonneg (fun i => (coreShellActivation_bounds n hβ hr hrr hrπ c u C H hc e R i z).1)
      (fun i => (coreShellActivation_bounds n hβ hr hrr hrπ c u C H hc e R i z).2.1) a
    have hu:=activationWeight_le_one (fun i => (coreShellActivation_bounds n hβ hr hrr hrπ c u C H hc e R i z).1)
      (fun i => (coreShellActivation_bounds n hβ hr hrr hrπ c u C H hc e R i z).2.1) a
    simpa only [w,Real.norm_eq_abs,abs_of_nonneg hn] using hu
  have hi : Integrable (fun z : Field n×Field n => F z*(W z.1*W z.2))
      ((volume : Measure (Field n)).prod volume) :=
    IntegralKernel.integrable_continuous_fun _ (F.continuous.mul
      ((W.continuous.comp continuous_fst).mul (W.continuous.comp continuous_snd)))
  simpa only [mul_assoc] using hi.mul_bdd hmw.aestronglyMeasurable (ae_of_all _ hb)

/-- Disconnected selected contributions cancel at each fixed retained coarse
field, before any absolute value or coarse-field averaging. -/
theorem retained_disconnected_pair_integral (n : ℕ) {β : ℝ} (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (c : CoarseConfig n) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (B : Finset (CoTreeLink n)) (a : ReconstructionShell n → Bool)
    (p q : Plaquette 4 (doubleIndex n)) (hno : ¬retainedReconstructionConnection n c B a p q) :
    let _:=smallHaar_probability hr hrπ.le
    let C:=referenceBadCore n c
    let K:=coTreePlaquetteSupport p∪coTreePlaquetteSupport q
    let H:=(markedGoodRegion n K (C∪B))ᶜ
    let W:=average (smallHaar (thermalRadius retainedThermalBudget β)) H
      (groupWeight n β c (referenceField n c))
    (∫z in {z : Field n×Field n | replicaBad n (thermalRadius retainedThermalBudget β) z=B},
      (groupPlaquette n β c (referenceField n c) p z.1-groupPlaquette n β c (referenceField n c) p z.2)*
      (groupPlaquette n β c (referenceField n c) q z.1-groupPlaquette n β c (referenceField n c) q z.2)*
      (W z.1*W z.2*activationWeight
        (fun i => coreShellActivation n β c (referenceField n c) hr hrπ C H e retainedProtectionScale i z) a)
      ∂(volume : Measure (Field n)).prod volume)=0 := by
  have :=smallHaar_probability hr hrπ.le
  let C:=referenceBadCore n c
  let K:=coTreePlaquetteSupport p∪coTreePlaquetteSupport q
  let H:=(markedGoodRegion n K (C∪B))ᶜ
  let S:=retainedReconstructionCut n c B a p
  have hvalid:=retained_thermal_validity hβ
  have hc : CurvatureAdmissible n c (referenceField n c) Cᶜ:=referenceBadCore_admissible n c
  have hP : coTreePlaquetteSupport p⊆S :=
    (reconstructionPatch_contains n retainedProtectionScale_pos.le p).trans
      (retainedReconstructionCut_source n c B a p)
  have hQ : Disjoint (coTreePlaquetteSupport q) S :=
    (retainedReconstructionCut_target n c B a p q hno).mono_left
      (reconstructionPatch_contains n retainedProtectionScale_pos.le q)
  dsimp only
  apply replica_event_cancellation (volume : Measure SU2) S (coTreePlaquetteSupport p) (coTreePlaquetteSupport q)
    (groupPlaquette n β c (referenceField n c) p) (groupPlaquette n β c (referenceField n c) q)
    (groupPlaquette_local n β c (referenceField n c) p) (groupPlaquette_local n β c (referenceField n c) q)
    hP hQ _ (measurableSet_replicaBad_event n hrπ.le B)
  · intro z
    simp only [Set.mem_ofPred_eq,replicaBad_swap]
  · intro z hz
    apply core_selected_density_swap n hvalid.1 hr hvalid.2.2.2.1 hrπ retainedProtectionScale_pos.le
      c (referenceField n c) C K B S hc e a z
    · rw [show replicaBad n (thermalRadius retainedThermalBudget β) z=B from hz]
    · exact retainedReconstructionCut_core_bad n c B a p
    · exact retainedReconstructionCut_marked n c B a p q hno
    · exact retainedReconstructionCut_shell n c B a p
  · let F : C(Field n×Field n,ℝ) := ⟨fun z =>
      (groupPlaquette n β c (referenceField n c) p z.1-groupPlaquette n β c (referenceField n c) p z.2)*
      (groupPlaquette n β c (referenceField n c) q z.1-groupPlaquette n β c (referenceField n c) q z.2),by fun_prop⟩
    exact (integrable_core_selected_pair n hvalid.1 hr hvalid.2.2.2.1 hrπ c (referenceField n c)
      C H hc e retainedProtectionScale a F).integrableOn



lemma pairBad_pairFieldEquiv (n : ℕ) (r : ℝ) (z : Field n×Field n) :
    pairBad n r (pairFieldEquiv n z)=replicaBad n r z := by rw [pairBad_eq];rfl
lemma pairPlaquetteMark_pairFieldEquiv (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (p q : Plaquette 4 (doubleIndex n)) (z : Field n×Field n) :
    pairPlaquetteMark n β p q (c,pairFieldEquiv n z)=
      (groupPlaquette n β c (referenceField n c) p z.1-groupPlaquette n β c (referenceField n c) p z.2)*
      (groupPlaquette n β c (referenceField n c) q z.1-groupPlaquette n β c (referenceField n c) q z.2) := rfl

lemma pairEliminatedWeight_pos (n : ℕ) (β : ℝ) (c : CoarseConfig n) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (CoTreeLink n) → Finset (CoTreeLink n)) (v : PairField n) :
    0<pairEliminatedWeight n β c hr hrπ s v := by
  have :=pairGood_probability hr hrπ.le
  exact CoordinatePattern.eliminatedWeight_pos _ _ s (pairWeight n β c) (pairWeight_pos n β c) v

lemma pairEliminatedWeight_common_pattern (n : ℕ) (β : ℝ) (c : CoarseConfig n) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (K B : Finset (CoTreeLink n)) (z : Field n×Field n)
    (hz : replicaBad n r z=B) :
    let _:=smallHaar_probability hr hrπ.le
    let W:=average (smallHaar r) (relativeMarkedGoodRegion n K c B)ᶜ (groupWeight n β c (referenceField n c))
    pairEliminatedWeight n β c hr hrπ (relativeMarkedGoodRegion n K c) (pairFieldEquiv n z)=W z.1*W z.2 := by
  have :=smallHaar_probability hr hrπ.le
  have h:=pairEliminatedWeight_factor n β c hr hrπ (relativeMarkedGoodRegion n K c) (pairFieldEquiv n z)
  dsimp only at h ⊢
  rw [pairBad_pairFieldEquiv,hz] at h
  exact h

/-- The exact generated numerator, rather than an auxiliary replacement
weight, cancels on each disconnected common pair pattern. -/
theorem retained_disconnected_generated_numerator (n : ℕ) {β : ℝ} (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (c : CoarseConfig n) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (B : Finset (CoTreeLink n)) (a : ReconstructionShell n → Bool)
    (p q : Plaquette 4 (doubleIndex n)) (hno : ¬retainedReconstructionConnection n c B a p q) :
    let K:=coTreePlaquetteSupport p∪coTreePlaquetteSupport q
    let H:=(relativeMarkedGoodRegion n K c B)ᶜ
    (∫z in {z : Field n×Field n | replicaBad n (thermalRadius retainedThermalBudget β) z=B},
      pairPlaquetteMark n β p q (c,pairFieldEquiv n z)*
      (pairEliminatedWeight n β c hr hrπ (relativeMarkedGoodRegion n K c) (pairFieldEquiv n z)*
        activationWeight (fun i => coreShellActivation n β c (referenceField n c) hr hrπ
          (referenceBadCore n c) H e retainedProtectionScale i z) a)
      ∂(volume : Measure (Field n)).prod volume)=0 := by
  have :=smallHaar_probability hr hrπ.le
  dsimp only
  have h:=retained_disconnected_pair_integral n hβ hr hrπ c e B a p q hno
  dsimp only at h
  rw [←h]
  apply setIntegral_congr_fun (measurableSet_replicaBad_event n hrπ.le B)
  intro z hz
  dsimp only
  have he:=pairEliminatedWeight_common_pattern n β c hr hrπ
    (coTreePlaquetteSupport p∪coTreePlaquetteSupport q) B z hz
  dsimp only at he
  rw [he,pairPlaquetteMark_pairFieldEquiv]
  rfl

/-- Normalized conditional cancellation holds for every retained background.
The conditional partition and the shared coarse field are unchanged. -/
theorem retained_disconnected_generated_integral (n : ℕ) {β : ℝ} (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (c : CoarseConfig n) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (B : Finset (CoTreeLink n)) (a : ReconstructionShell n → Bool)
    (p q : Plaquette 4 (doubleIndex n)) (hno : ¬retainedReconstructionConnection n c B a p q) :
    let K:=coTreePlaquetteSupport p∪coTreePlaquetteSupport q
    let H:=(relativeMarkedGoodRegion n K c B)ᶜ
    (∫v in {v : PairField n | pairBad n (thermalRadius retainedThermalBudget β) v=B},
      pairPlaquetteMark n β p q (c,v)*activationWeight
        (fun i => coreShellActivation n β c (referenceField n c) hr hrπ (referenceBadCore n c) H e
          retainedProtectionScale i ((pairFieldEquiv n).symm v)) a
      ∂pairEliminatedLaw n β c hr hrπ (relativeMarkedGoodRegion n K c))=0 := by
  let K:=coTreePlaquetteSupport p∪coTreePlaquetteSupport q
  let H:=(relativeMarkedGoodRegion n K c B)ᶜ
  let W:=pairEliminatedWeight n β c hr hrπ (relativeMarkedGoodRegion n K c)
  let w:=fun v : PairField n => activationWeight
    (fun i => coreShellActivation n β c (referenceField n c) hr hrπ (referenceBadCore n c) H e
      retainedProtectionScale i ((pairFieldEquiv n).symm v)) a
  let E:={v : PairField n | pairBad n (thermalRadius retainedThermalBudget β) v=B}
  have hE : MeasurableSet E:=CoordinatePattern.measurableSet_bad (measurableSet_pairGood hrπ.le) B
  change (∫v in E,pairPlaquetteMark n β p q (c,v)*w v ∂(volume.tilted (fun v => Real.log (W v))))=0
  rw [setIntegral_tilted' _ _ hE]
  have hpos (v : PairField n) : 0<W v := pairEliminatedWeight_pos n β c hr hrπ _ v
  have hExp (v : PairField n) : Real.exp (Real.log (W v))=W v := Real.exp_log (hpos v)
  simp only [hExp,smul_eq_mul]
  change (∫v in E,(W v/(∫v,W v))*((pairPlaquetteMark n β p q (c,v))*w v))=0
  have he (v : PairField n) : (W v/(∫v,W v))*((pairPlaquetteMark n β p q (c,v))*w v)=
      (pairPlaquetteMark n β p q (c,v)*(W v*w v))/(∫v,W v) := by ring
  simp_rw [he]
  rw [integral_div]
  suffices hn : (∫v in E,pairPlaquetteMark n β p q (c,v)*(W v*w v))=0 by rw [hn,zero_div]
  change (∫v in E,pairPlaquetteMark n β p q (c,v)*(W v*w v)
    ∂Measure.pi (fun _ : CoTreeLink n => (volume : Measure SU2).prod volume))=0
  have hmap:=(measurePreserving_pairFieldEquiv n).setIntegral_preimage_emb (pairFieldEquiv n).measurableEmbedding
    (fun v : PairField n => pairPlaquetteMark n β p q (c,v)*(W v*w v)) E
  rw [←hmap]
  have hpre : (pairFieldEquiv n) ⁻¹' E={z : Field n×Field n | replicaBad n (thermalRadius retainedThermalBudget β) z=B} := by
    ext z
    exact congrArg (fun T : Finset (CoTreeLink n) => T=B) (pairBad_pairFieldEquiv n _ z) |>.to_iff
  rw [hpre]
  have hn:=retained_disconnected_generated_numerator n hβ hr hrπ c e B a p q hno
  simpa only [W,w,H,K,Equiv.symm_apply_apply,MeasurableEquiv.symm_apply_apply] using hn




/-- All nonempty physical fine-plaquette witnesses for the clipped core. -/
def curvatureBad (n : ℕ) (c : CoarseConfig n) : Finset (CurvatureWitness n) :=
  Finset.univ.filter (fun p => curvatureRadius<curvatureSize n c (referenceField n c) p.val)
lemma measurable_curvatureBad (n : ℕ) : Measurable (curvatureBad n) := by
  apply measurable_finset_iff.mpr
  intro p
  apply measurableSet_setOfPred.mp
  simpa only [curvatureBad,Finset.mem_filter,Finset.mem_univ,true_and] using
    (isOpen_lt continuous_const (continuous_referenceCurvature n p.val)).measurableSet

abbrev RetainedDefect (n : ℕ) := CoTreeLink n⊕CurvatureWitness n
def retainedDefects (n : ℕ) (r : ℝ) (z : CoarseConfig n × PairField n) : Finset (RetainedDefect n) :=
  (pairBad n r z.2).disjSum (curvatureBad n z.1)
lemma measurable_retainedDefects (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi) : Measurable (retainedDefects n r) := by
  have hp : Measurable (pairBad n r) := measurable_to_countable'
    (CoordinatePattern.measurableSet_bad (measurableSet_pairGood hrπ))
  apply measurable_finset_iff.mpr
  intro j
  cases j with
  | inl l =>
    have h : Measurable (fun z : CoarseConfig n × PairField n => l∈pairBad n r z.2) :=
      (measurable_finset_mem l).comp (hp.comp measurable_snd)
    simpa only [retainedDefects,Finset.inl_mem_disjSum] using h
  | inr p =>
    have h : Measurable (fun z : CoarseConfig n × PairField n => p∈curvatureBad n z.1) :=
      (measurable_finset_mem p).comp ((measurable_curvatureBad n).comp measurable_fst)
    simpa only [retainedDefects,Finset.inr_mem_disjSum] using h

lemma curvatureBad_energy (n : ℕ) {β B : ℝ} (hβ : 0<β)
    (hB : 2*B≤β*curvatureRadius^2) (c : CoarseConfig n) (p : CurvatureWitness n)
    (hp : p∈curvatureBad n c) : B≤β*plaquetteAction (coarsePlaquetteLabel p.val) c := by
  have hc:=(Finset.mem_filter.mp hp).2
  have he:=curvatureSize_reference_le n c p.val
  have hs : curvatureRadius^2≤(curvatureSize n c (referenceField n c) p.val)^2 := by
    nlinarith [curvatureRadius_pos]
  have hb:=mul_le_mul_of_nonneg_left (hs.trans he) hβ.le
  change B≤β*plaquetteAction (lowerSite p.val.1,p.val.2) c
  nlinarith

/-- The complete physical defect mask has a joint exponential cost under
the actual generated coarse/pair law, without conditional independence. -/
theorem pairEliminatedReplicaLaw_defect_tail_le (n : ℕ) {β ρ r : ℝ} (hβ : 0<β) (hρ : 0≤ρ)
    (hr : 0<r) (hrπ : r<Real.pi) (hthermal : relativeThreshold ρ≤β*r^2)
    (hcurv : 2*retainedThreshold ρ≤β*curvatureRadius^2)
    (K : Finset (CoTreeLink n)) (S : Finset (RetainedDefect n)) :
    (pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K)).real
      {z | S⊆retainedDefects n r z}≤(Real.exp (-(ρ/16)))^S.card := by
  have :=pairEliminatedReplicaLaw_probability n β hr hrπ (relativeMarkedGoodRegion n K)
    (measurable_relativeMarkedGoodRegion n K)
  let T := S.toRight.image (fun p : CurvatureWitness n => p.val)
  have hsub : {z | S⊆retainedDefects n r z}⊆
      retainedCurvatureEvent n β ρ T ×ˢ {v | S.toLeft⊆pairBad n r v} := by
    intro z hz
    have hparts : S.toLeft⊆pairBad n r z.2 ∧ S.toRight⊆curvatureBad n z.1 :=
      Finset.subset_disjSum.mp hz
    refine ⟨?_,hparts.1⟩
    intro p hp
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hp
    exact curvatureBad_energy n hβ hcurv z.1 v (hparts.2 hv)
  have htail:=pairEliminatedReplicaLaw_bad_tail_le n hβ hρ hr hrπ hthermal (relativeMarkedGoodRegion n K)
    (measurable_relativeMarkedGoodRegion n K) (relativeMarkedGoodRegion_disjoint n K) S.toLeft T
  apply (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
  apply htail.trans_eq
  have hT : T.card=S.toRight.card := Finset.card_image_of_injective _ Subtype.val_injective
  rw [hT,←Real.exp_nat_mul]
  congr 1
  have hc : (S.toLeft.card:ℝ)+(S.toRight.card:ℝ)=(S.card:ℝ) := by
    exact_mod_cast Finset.card_toLeft_add_card_toRight (u:=S)
  rw [hc]
  ring


end Retained


namespace Retained
open _root_.ProbabilityTheory
open scoped NNReal ENNReal

section JointNormalizerMeasurability
open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonBlockGauge WilsonLocalResponse
open SU2WilsonSmallField SU2WilsonSmallField.RelativeBackground
open SU2WilsonSmallField.Spatial (CompactField compactZero)
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.ProbabilityTheory.ConditionalMoments

lemma continuous_referenceCompactWeight (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) :
    Continuous (fun z : CoarseConfig n × CompactField n r =>
      RelativeBackground.compactWeight n β z.1 (referenceField n z.1) hr hrπ z.2) := by
  have he (z : CoarseConfig n × CompactField n r) :
      RelativeBackground.compactWeight n β z.1 (referenceField n z.1) hr hrπ z.2=
      Real.exp (logGroupDensity n β (z.1,expField n (closedBallPiInclusion r z.2)))*
        productJacobian (closedBallPiInclusion r z.2) := by
    have hA : closedBallPiInclusion r z.2∈logDomain (CoTreeLink n) := by
      intro l _
      simpa only [Metric.mem_ball,dist_zero_right] using
        ((norm_le_pi_norm _ l).trans (closedBallPiInclusion_norm_le hr.le z.2)).trans_lt hrπ
    change Real.exp (-translatedHamiltonian n β z.1 (referenceField n z.1) (closedBallPiInclusion r z.2))=_
    rw [exp_neg_translatedHamiltonian β z.1 (referenceField n z.1) hA,
      logGroupDensity,Real.exp_log (groupWeight_pos n β _ _ _)]
    rfl
  simp_rw [he]
  have hfield : Continuous (fun z : CoarseConfig n × CompactField n r =>
      (z.1,expField n (closedBallPiInclusion r z.2))) :=
    continuous_fst.prodMk ((continuous_expField n).comp ((continuous_closedBallPiInclusion r).comp continuous_snd))
  apply ((continuous_logGroupDensity n β).comp hfield).rexp.mul
  have hj : Continuous (fun A : CoTreeLink n → Vector => productJacobian A) := by
    unfold productJacobian
    fun_prop
  exact hj.comp ((continuous_closedBallPiInclusion r).comp continuous_snd)

set_option backward.isDefEq.respectTransparency true in
lemma continuous_referenceCompactLogNormalizer (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (CoTreeLink n)) :
    Continuous (fun z : CoarseConfig n × CompactField n r =>
      RelativeBackground.compactLogNormalizer n β z.1 (referenceField n z.1) hr hrπ s z.2) := by
  have :=closedBallProbability_probability (E:=Vector) hr
  have hpin : Continuous (fun z : (CoarseConfig n × CompactField n r) × CompactField n r =>
      pin sᶜ z.1.2 z.2) := by
    apply continuous_pi
    intro j
    by_cases hj : j∈sᶜ
    · have h₁ : Continuous (fun z : (CoarseConfig n × CompactField n r) × CompactField n r => z.1.2) := continuous_fst.snd
      have he : Continuous (fun v : CompactField n r => v j) := continuous_apply j
      simpa only [pin,hj,↓reduceIte,Function.comp_def] using he.comp h₁
    · have h₂ : Continuous (fun z : (CoarseConfig n × CompactField n r) × CompactField n r => z.2) := continuous_snd
      have he : Continuous (fun v : CompactField n r => v j) := continuous_apply j
      simpa only [pin,hj,↓reduceIte,Function.comp_def] using he.comp h₂
  have harg : Continuous (fun z : (CoarseConfig n × CompactField n r) × CompactField n r =>
      (z.1.1,pin sᶜ z.1.2 z.2)) := continuous_fst.fst.prodMk hpin
  have hh : Continuous (fun z : (CoarseConfig n × CompactField n r) × CompactField n r =>
      RelativeBackground.compactWeight n β z.1.1 (referenceField n z.1.1) hr hrπ (pin sᶜ z.1.2 z.2)) :=
    by simpa only [Function.comp_def] using (continuous_referenceCompactWeight n β hr hrπ).comp harg
  have havg : Continuous (fun z : CoarseConfig n × CompactField n r =>
      average (closedBallProbability (E:=Vector) r) sᶜ
        (RelativeBackground.compactWeight n β z.1 (referenceField n z.1) hr hrπ) z.2) := by
    simp only [average_apply]
    exact continuous_integral_compact
      (Measure.pi fun _ : CoTreeLink n => closedBallProbability (E:=Vector) r)
      (fun z : (CoarseConfig n × CompactField n r) × CompactField n r =>
        RelativeBackground.compactWeight n β z.1.1 (referenceField n z.1.1) hr hrπ (pin sᶜ z.1.2 z.2)) hh
  change Continuous (fun z : CoarseConfig n × CompactField n r => Real.log
    (average (closedBallProbability (E:=Vector) r) sᶜ
      (RelativeBackground.compactWeight n β z.1 (referenceField n z.1) hr hrπ) z.2))
  exact havg.log (fun z => (average_pos _ _ _
    (RelativeBackground.compactWeight_pos n β z.1 (referenceField n z.1) hr hrπ) z.2).ne')

set_option backward.isDefEq.respectTransparency true in
lemma measurable_jointCoreNormalizerShell (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (C H : Finset (CoTreeLink n))
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (j : CoTreeLink n) (R : ℝ) (m : ℕ) :
    Measurable (fun z : CoarseConfig n × Field n =>
      coreNormalizerShell n β z.1 (referenceField n z.1) hr hrπ C H e j R m z.2) := by
  have hpin : Measurable (fun z : CoarseConfig n × Field n =>
      (z.1,pin C (fun _ => compactZero hr.le) (compactClippedField n hr hrπ.le z.2))) :=
    measurable_fst.prodMk ((pinMap C).continuous.measurable.comp
      (measurable_const.prodMk ((measurable_compactClippedField n hr hrπ.le).comp measurable_snd)))
  have ha (T : Finset (CoTreeLink n)) : Measurable (fun z : CoarseConfig n × Field n =>
      RelativeBackground.maskedNormalizerAnchor n β z.1 (referenceField n z.1) hr hrπ C T j (compactClippedField n hr hrπ.le z.2)) :=
    by
      unfold RelativeBackground.maskedNormalizerAnchor RelativeBackground.heldNormalizerAnchor
      convert ((continuous_referenceCompactLogNormalizer n β hr hrπ (insert j (C∪T))ᶜ).measurable.comp hpin).sub
        ((continuous_referenceCompactLogNormalizer n β hr hrπ (C∪T)ᶜ).measurable.comp hpin) using 1
      rfl
  unfold coreNormalizerShell
  split_ifs
  · unfold maskedNormalizerShell
    convert (ha _).sub (ha _) using 1 <;> rfl
  · exact measurable_const
end JointNormalizerMeasurability

section RetainedActivationLaw
open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonBlockGauge WilsonLocalResponse
open SU2WilsonSmallField SU2WilsonSmallField.RelativeBackground
open Mettapedia.ProbabilityTheory.ConditionalMoments Mettapedia.ProbabilityTheory.FiniteWitnesses
set_option backward.isDefEq.respectTransparency true

lemma measurable_jointCoreShellActivation (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (C H : Finset (CoTreeLink n))
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (R : ℝ) (i : ReconstructionShell n) :
    Measurable (fun z : CoarseConfig n × (Field n×Field n) =>
      coreShellActivation n β z.1 (referenceField n z.1) hr hrπ C H e R i z.2) := by
  have h₁ : Measurable (fun z : CoarseConfig n × (Field n×Field n) =>
      coreNormalizerShell n β z.1 (referenceField n z.1) hr hrπ C H e i.1 R i.2.val z.2.1) :=
    by simpa only [Function.comp_def] using
      (measurable_jointCoreNormalizerShell n β hr hrπ C H e i.1 R i.2.val).comp
        (measurable_fst.prodMk measurable_snd.fst)
  have h₂ : Measurable (fun z : CoarseConfig n × (Field n×Field n) =>
      coreNormalizerShell n β z.1 (referenceField n z.1) hr hrπ C H e i.1 R i.2.val z.2.2) :=
    by simpa only [Function.comp_def] using
      (measurable_jointCoreNormalizerShell n β hr hrπ C H e i.1 R i.2.val).comp
        (measurable_fst.prodMk measurable_snd.snd)
  unfold coreShellActivation factorActivation pairRemainder
  exact ((h₁.add h₂).add measurable_const).exp.sub_const 1 |>.div
    (measurable_const.add (((h₁.add h₂).add measurable_const).exp.sub_const 1))

/-- Auxiliary shell probabilities for the actual background-dependent common
pair integration region. -/
def retainedShellActivation (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (i : ReconstructionShell n) (z : CoarseConfig n × PairField n) : ℝ :=
  coreShellActivation n β z.1 (referenceField n z.1) hr hrπ (referenceBadCore n z.1)
    (relativeMarkedGoodRegion n K z.1 (pairBad n r z.2))ᶜ e retainedProtectionScale i
      ((pairFieldEquiv n).symm z.2)

lemma measurable_retainedShellActivation (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (i : ReconstructionShell n) : Measurable (retainedShellActivation n β hr hrπ K e i) := by
  have hf (C H : Finset (CoTreeLink n)) : Measurable (fun z : CoarseConfig n × PairField n =>
      coreShellActivation n β z.1 (referenceField n z.1) hr hrπ C H e retainedProtectionScale i
        ((pairFieldEquiv n).symm z.2)) :=
    by simpa only [Function.comp_def] using
      (measurable_jointCoreShellActivation n β hr hrπ C H e retainedProtectionScale i).comp
        (measurable_fst.prodMk ((pairFieldEquiv n).symm.measurable.comp measurable_snd))
  have hall : Measurable (fun z : (CoarseConfig n × PairField n) ×
      (Finset (CoTreeLink n)×Finset (CoTreeLink n)) =>
      coreShellActivation n β z.1.1 (referenceField n z.1.1) hr hrπ z.2.1 z.2.2 e
        retainedProtectionScale i ((pairFieldEquiv n).symm z.1.2)) :=
    measurable_from_prod_countable_left (fun T => hf T.1 T.2)
  have hbad : Measurable (pairBad n r) := measurable_to_countable'
    (CoordinatePattern.measurableSet_bad (measurableSet_pairGood hrπ.le))
  have hcore : Measurable (fun z : CoarseConfig n × PairField n => referenceBadCore n z.1) :=
    (measurable_referenceBadCore n).comp measurable_fst
  have hheld : Measurable (fun z : CoarseConfig n × PairField n =>
      (relativeMarkedGoodRegion n K z.1 (pairBad n r z.2))ᶜ) :=
    by
      have hmap : Measurable (fun T : Finset (CoTreeLink n)×Finset (CoTreeLink n) =>
          (markedGoodRegion n K (T.1∪T.2))ᶜ) := measurable_of_countable _
      have harg : Measurable (fun z : CoarseConfig n × PairField n =>
          (referenceBadCore n z.1,pairBad n r z.2)) := hcore.prodMk (hbad.comp measurable_snd)
      simpa only [Function.comp_def,relativeMarkedGoodRegion] using hmap.comp harg
  unfold retainedShellActivation
  simpa only [Function.comp_def,id_eq] using hall.comp (measurable_id.prodMk (hcore.prodMk hheld))

lemma retainedShellActivation_bounds (n : ℕ) {β : ℝ} (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (i : ReconstructionShell n) (z : CoarseConfig n × PairField n) :
    0≤retainedShellActivation n β hr hrπ K e i z ∧
    retainedShellActivation n β hr hrπ K e i z≤1 ∧
    retainedShellActivation n β hr hrπ K e i z≤Real.exp (4*retainedShellBound i.2.val)-1 := by
  have hv:=retained_thermal_validity hβ
  have h:=coreShellActivation_bounds n hv.1 hr hv.2.2.2.1 hrπ z.1 (referenceField n z.1)
    (referenceBadCore n z.1) (relativeMarkedGoodRegion n K z.1 (pairBad n (thermalRadius retainedThermalBudget β) z.2))ᶜ
    (referenceBadCore_admissible n z.1) e retainedProtectionScale i ((pairFieldEquiv n).symm z.2)
  refine ⟨h.1,h.2.1,h.2.2.trans_eq ?_⟩
  congr 2
  unfold retainedShellBound RelativeBackground.boundaryPatchDecay
  rw [show 8*β*(thermalRadius retainedThermalBudget β)^2=8*retainedThermalBudget by
    nlinarith [hv.2.2.1]]
  ring

/-- The shell labels extend the exact generated coarse/pair law. -/
def retainedReconstructionLaw (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) :
    Measure ((CoarseConfig n × PairField n) × (ReconstructionShell n → Bool)) :=
  activationLaw (pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K))
    (retainedShellActivation n β hr hrπ K e)

lemma retainedReconstructionLaw_probability (n : ℕ) {β : ℝ} (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) :
    IsProbabilityMeasure (retainedReconstructionLaw n β hr hrπ K e) := by
  have :=pairEliminatedReplicaLaw_probability n β hr hrπ (relativeMarkedGoodRegion n K)
    (measurable_relativeMarkedGoodRegion n K)
  exact activationLaw_probability _ _ (measurable_retainedShellActivation n β hr hrπ K e)
    (fun i z => (retainedShellActivation_bounds n hβ hr hrπ K e i z).1)
    (fun i z => (retainedShellActivation_bounds n hβ hr hrπ K e i z).2.1)

theorem integral_retainedReconstructionLaw_fst (n : ℕ) {β : ℝ} (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (F : CoarseConfig n × PairField n → ℝ)
    (hF : Integrable F (pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K))) :
    (∫z,F z.1 ∂retainedReconstructionLaw n β hr hrπ K e)=
      ∫z,F z ∂pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K) := by
  have :=pairEliminatedReplicaLaw_probability n β hr hrπ (relativeMarkedGoodRegion n K)
    (measurable_relativeMarkedGoodRegion n K)
  exact integral_finiteWeightedExtension_fst _ _
    (measurable_activationWeight _ (measurable_retainedShellActivation n β hr hrπ K e))
    (fun z a => activationWeight_nonneg (fun i => (retainedShellActivation_bounds n hβ hr hrπ K e i z).1)
      (fun i => (retainedShellActivation_bounds n hβ hr hrπ K e i z).2.1) a)
    (fun z => sum_activationWeight _) F hF

lemma retainedReconstructionLaw_mark_memLp (n : ℕ) {β : ℝ} (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (p q : Plaquette 4 (doubleIndex n)) :
    MemLp (fun z => pairPlaquetteMark n β p q z.1) 2 (retainedReconstructionLaw n β hr hrπ K e) := by
  have :=retainedReconstructionLaw_probability n hβ hr hrπ K e
  exact MemLp.of_bound ((pairPlaquetteMark n β p q).continuous.measurable.comp measurable_fst).aestronglyMeasurable
    ‖pairPlaquetteMark n β p q‖ (ae_of_all _ (fun z => (pairPlaquetteMark n β p q).norm_coe_le_norm z.1))

theorem retainedReconstructionLaw_mark_second_le (n : ℕ) {β : ℝ} (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (p q : Plaquette 4 (doubleIndex n)) (hp : coTreePlaquetteSupport p⊆K) (hq : coTreePlaquetteSupport q⊆K) :
    (∫z,(pairPlaquetteMark n β p q z.1)^2 ∂retainedReconstructionLaw n β hr hrπ K e)≤replicaMarkBudget^2 := by
  have :=pairEliminatedReplicaLaw_probability n β hr hrπ (relativeMarkedGoodRegion n K)
    (measurable_relativeMarkedGoodRegion n K)
  have h:=integral_retainedReconstructionLaw_fst n hβ hr hrπ K e
    (fun z => (pairPlaquetteMark n β p q z)^2)
    (IntegralKernel.integrable_continuous_fun _ ((pairPlaquetteMark n β p q).continuous.pow 2))
  rw [h]
  exact pairEliminatedReplicaLaw_mark_second_le n (retainedCouplingThreshold_pos.trans_le hβ) hr hrπ p q K hp hq
end RetainedActivationLaw

section MarkedJointCosts
open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonBlockGauge WilsonLocalResponse
open SU2WilsonSmallField SU2WilsonSmallField.RelativeBackground
open Mettapedia.ProbabilityTheory.ConditionalMoments Mettapedia.ProbabilityTheory.FiniteWitnesses

lemma retainedShellBound_pos (m : ℕ) : 0<retainedShellBound m := by
  unfold retainedShellBound
  positivity [retainedThermalBudget_pos,RelativeBackground.boundaryPatchCoefficient_pos]

def retainedLabelEquiv (n : ℕ) : (RetainedDefect n⊕ReconstructionShell n)≃RetainedReconstructionLabel n :=
  Equiv.sumAssoc _ _ _

lemma retainedReconstructionActive_combined (n : ℕ) (r : ℝ)
    (z : (CoarseConfig n × PairField n) × (ReconstructionShell n → Bool))
    (i : RetainedReconstructionLabel n) :
    retainedReconstructionActive n z.1.1 (pairBad n r z.1.2) z.2 i ↔
      combinedActivation (retainedDefects n r) z ((retainedLabelEquiv n).symm i) := by
  rcases i with j|p|k
  · simp only [retainedReconstructionActive,retainedLabelEquiv,Equiv.sumAssoc,
      Equiv.coe_fn_symm_mk,Sum.elim_inl,Function.comp_apply,combinedActivation,retainedDefects,Finset.inl_mem_disjSum]
  · simp only [retainedReconstructionActive,retainedLabelEquiv,Equiv.sumAssoc,
      Equiv.coe_fn_symm_mk,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,combinedActivation,retainedDefects,Finset.inr_mem_disjSum,
      curvatureBad,Finset.mem_filter,Finset.mem_univ,true_and]
  · rfl

/-- The marked cost includes relative defects, physical curvature witnesses,
and all selected normalizer shells under the actual generated joint law. -/
theorem retainedReconstructionLaw_marked_joint_tail_le (n : ℕ) {β : ℝ} (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (K : Finset (CoTreeLink n)) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (p q : Plaquette 4 (doubleIndex n)) (hp : coTreePlaquetteSupport p⊆K) (hq : coTreePlaquetteSupport q⊆K)
    (S : Finset (RetainedReconstructionLabel n)) :
    ((retainedReconstructionLaw n β hr hrπ K e).withDensity
      (fun z => ENNReal.ofReal |pairPlaquetteMark n β p q z.1|)).real
      {z | ∀i∈S,retainedReconstructionActive n z.1.1
        (pairBad n (thermalRadius retainedThermalBudget β) z.1.2) z.2 i}≤
      replicaMarkBudget*(∏i∈S,retainedReconstructionActivity n i) := by
  have :=pairEliminatedReplicaLaw_probability n β hr hrπ (relativeMarkedGoodRegion n K)
    (measurable_relativeMarkedGoodRegion n K)
  have hv:=retained_thermal_validity hβ
  have hb0 : 0<β:=retainedCouplingThreshold_pos.trans_le hβ
  let ρ:=Real.exp (-(retainedWitnessCost/16))
  let b:=fun i : ReconstructionShell n => Real.exp (4*retainedShellBound i.2.val)-1
  have hb (i : ReconstructionShell n) : 0≤b i :=
    sub_nonneg.mpr (Real.one_le_exp (by have :=retainedShellBound_pos i.2.val;positivity))
  have hthermal : relativeThreshold retainedWitnessCost≤β*(thermalRadius retainedThermalBudget β)^2 := by
    rw [hv.2.2.1]
    exact le_rfl
  have htail:=pairEliminatedReplicaLaw_defect_tail_le n hb0 retainedWitnessCost_pos.le
    hr hrπ hthermal hv.2.2.2.2.2 K
  let T:=S.image (retainedLabelEquiv n).symm
  have h:=combinedActivation_marked_tail_le
    (pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K))
    (retainedDefects n (thermalRadius retainedThermalBudget β)) (measurable_retainedDefects n hrπ.le)
    (ρ:=ρ) (Real.exp_nonneg _) htail
    (retainedShellActivation n β hr hrπ K e) (measurable_retainedShellActivation n β hr hrπ K e)
    (fun i z => (retainedShellActivation_bounds n hβ hr hrπ K e i z).1)
    (fun i z => (retainedShellActivation_bounds n hβ hr hrπ K e i z).2.1)
    b hb (fun i z => (retainedShellActivation_bounds n hβ hr hrπ K e i z).2.2)
    (retainedReconstructionLaw_mark_memLp n hβ hr hrπ K e p q) replicaMarkBudget_pos.le
    (retainedReconstructionLaw_mark_second_le n hβ hr hrπ K e p q hp hq) T
  have he : {z : (CoarseConfig n × PairField n) × (ReconstructionShell n → Bool) |
      ∀i∈T,combinedActivation (retainedDefects n (thermalRadius retainedThermalBudget β)) z i}=
      {z | ∀i∈S,retainedReconstructionActive n z.1.1
        (pairBad n (thermalRadius retainedThermalBudget β) z.1.2) z.2 i} := by
    ext z
    constructor
    · intro hz i hi
      exact (retainedReconstructionActive_combined n _ z i).mpr
        (hz _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩))
    · intro hz j hj
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
      exact (retainedReconstructionActive_combined n _ z i).mp (hz i hi)
  have hw (i : RetainedReconstructionLabel n) :
      Real.sqrt (Sum.elim (fun _ : RetainedDefect n => ρ) b ((retainedLabelEquiv n).symm i))=
        retainedReconstructionActivity n i := by
    rcases i with j|v|k
    · change Real.sqrt (Real.exp (-(retainedWitnessCost/16)))=Real.exp (-retainedWitnessCost/32)
      rw [←Real.exp_half]
      congr 1
      ring
    · change Real.sqrt (Real.exp (-(retainedWitnessCost/16)))=Real.exp (-retainedWitnessCost/32)
      rw [←Real.exp_half]
      congr 1
      ring
    · rfl
  have hprod : (∏i∈T,Real.sqrt (Sum.elim (fun _ : RetainedDefect n => ρ) b i))=
      ∏i∈S,retainedReconstructionActivity n i := by
    rw [Finset.prod_image (fun x _ y _ h => (retainedLabelEquiv n).symm.injective h)]
    exact Finset.prod_congr rfl (fun i _ => hw i)
  rw [he,hprod] at h
  exact h
end MarkedJointCosts

section MarkedConnections
open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonBlockGauge WilsonLocalResponse
open SU2WilsonSmallField SU2WilsonSmallField.RelativeBackground
open Mettapedia.ProbabilityTheory.ConditionalMoments Mettapedia.ProbabilityTheory.FiniteWitnesses

def retainedReconstructionConnectedEvent (n : ℕ) (r : ℝ) (p q : Plaquette 4 (doubleIndex n)) :
    Set ((CoarseConfig n × PairField n) × (ReconstructionShell n → Bool)) :=
  {z | retainedReconstructionConnection n z.1.1 (pairBad n r z.1.2) z.2 p q}

lemma measurableSet_retainedReconstructionConnectedEvent (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi)
    (p q : Plaquette 4 (doubleIndex n)) : MeasurableSet (retainedReconstructionConnectedEvent n r p q) := by
  let A := fun (T : Finset (RetainedDefect n)) (a : ReconstructionShell n → Bool)
      (i : RetainedReconstructionLabel n) =>
    Sum.elim (fun j => j∈T) (fun j => a j=true) ((retainedLabelEquiv n).symm i)
  let D := {w : Finset (RetainedDefect n) × (ReconstructionShell n → Bool) |
    ∃x∈reconstructionPatch n retainedProtectionScale p,∃y∈reconstructionPatch n retainedProtectionScale q,
      (selectedSupportGraph (retainedReconstructionSupport n) (A w.1 w.2)).Reachable x y}
  have he : retainedReconstructionConnectedEvent n r p q=
      (fun z : (CoarseConfig n × PairField n) × (ReconstructionShell n → Bool) =>
        (retainedDefects n r z.1,z.2)) ⁻¹' D := by
    ext z
    have ha : retainedReconstructionActive n z.1.1 (pairBad n r z.1.2) z.2=
        A (retainedDefects n r z.1) z.2 := by
      funext i
      apply propext
      have h:=retainedReconstructionActive_combined n r z i
      apply h.trans
      cases hidx : (retainedLabelEquiv n).symm i <;> simp only [combinedActivation,A,hidx,Sum.elim_inl,Sum.elim_inr]
    change (∃x∈reconstructionPatch n retainedProtectionScale p,∃y∈reconstructionPatch n retainedProtectionScale q,
      (selectedSupportGraph (retainedReconstructionSupport n)
        (retainedReconstructionActive n z.1.1 (pairBad n r z.1.2) z.2)).Reachable x y)↔_
    rw [ha]
    rfl
  rw [he]
  exact (Set.toFinite D).measurableSet.preimage
    (((measurable_retainedDefects n hrπ).comp measurable_fst).prodMk measurable_snd)

/-- The exact generated-law marked connection has a volume-independent
exponential spatial bound. -/
theorem retainedReconstructionLaw_marked_connection_le (n : ℕ) {β : ℝ} (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (p q : Plaquette 4 (doubleIndex n))
    (hfar : 2*retainedProtectionScale+6<WilsonMaxwellBlock.Spatial.separation p q) :
    let K:=coTreePlaquetteSupport p∪coTreePlaquetteSupport q
    ((retainedReconstructionLaw n β hr hrπ K e).withDensity
      (fun z => ENNReal.ofReal |pairPlaquetteMark n β p q z.1|)).real
      (retainedReconstructionConnectedEvent n (thermalRadius retainedThermalBudget β) p q)≤
        (replicaMarkBudget/7)*((reconstructionPatch n retainedProtectionScale p).card:ℝ)*
          Real.exp (-retainedSpatialRate*(WilsonMaxwellBlock.Spatial.separation p q-(2*retainedProtectionScale+6))) := by
  dsimp only
  let K:=coTreePlaquetteSupport p∪coTreePlaquetteSupport q
  let μ:=retainedReconstructionLaw n β hr hrπ K e
  have :=retainedReconstructionLaw_probability n hβ hr hrπ K e
  have hN:=retainedReconstructionLaw_mark_memLp n hβ hr hrπ K e p q
  have hi : Integrable (fun z => |pairPlaquetteMark n β p q z.1|) μ := by
    simpa only [Real.norm_eq_abs] using (hN.integrable (by norm_num)).norm
  have :=finite_withDensity_of_nonneg_integrable μ hi (fun z => abs_nonneg _)
  have h:=support_patch_connection_le (μ.withDensity (fun z => ENNReal.ofReal |pairPlaquetteMark n β p q z.1|))
    (retainedReconstructionSupport n) (retainedReconstructionSupport_nonempty n)
    (fun z => retainedReconstructionActive n z.1.1 (pairBad n (thermalRadius retainedThermalBudget β) z.1.2) z.2)
    (fun x : CoTreeLink n => x.val.val) (retainedReconstructionDiameter n) (retainedReconstructionActivity n)
    (fun i x hx y hy => retainedReconstructionSupport_dist_le n i hx hy) (retainedReconstructionActivity_nonneg n)
    (δ:=retainedSpatialRate) (M:=replicaMarkBudget) (q:=1/8)
    (s:=WilsonMaxwellBlock.Spatial.separation p q-(2*retainedProtectionScale+6))
    retainedSpatialRate_pos.le replicaMarkBudget_pos.le (by norm_num) (by norm_num)
    (retained_reconstruction_support_row_le n)
    (retainedReconstructionLaw_marked_joint_tail_le n hβ hr hrπ K e p q Finset.subset_union_left Finset.subset_union_right)
    (reconstructionPatch n retainedProtectionScale p) (reconstructionPatch n retainedProtectionScale q)
    (reconstructionPatch_disjoint_of_separation n retainedProtectionScale p q hfar)
    (fun x hx y hy => reconstructionPatch_separation n retainedProtectionScale p q hx hy)
  apply h.trans_eq
  norm_num
  ring
end MarkedConnections

section ConditionalPatternCancellation
open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonBlockGauge WilsonLocalResponse
open SU2WilsonSmallField SU2WilsonSmallField.RelativeBackground
open Mettapedia.ProbabilityTheory.ConditionalMoments Mettapedia.ProbabilityTheory.FiniteWitnesses
open scoped Classical

lemma measurableSet_retainedDisconnected_fiber (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi)
    (c : CoarseConfig n) (a : ReconstructionShell n → Bool) (p q : Plaquette 4 (doubleIndex n)) :
    MeasurableSet {v : PairField n | ¬retainedReconstructionConnection n c (pairBad n r v) a p q} := by
  have hm : Measurable (pairBad n r) := measurable_to_countable'
    (CoordinatePattern.measurableSet_bad (measurableSet_pairGood hrπ))
  exact hm (Set.toFinite {B | ¬retainedReconstructionConnection n c B a p q}).measurableSet

/-- Summing all common bad patterns preserves the exact conditional cancellation. -/
theorem retained_disconnected_label_integral (n : ℕ) {β : ℝ} (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (c : CoarseConfig n) (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n)))
    (a : ReconstructionShell n → Bool) (p q : Plaquette 4 (doubleIndex n)) :
    let K:=coTreePlaquetteSupport p∪coTreePlaquetteSupport q
    (∫v in {v : PairField n | ¬retainedReconstructionConnection n c
        (pairBad n (thermalRadius retainedThermalBudget β) v) a p q},
      pairPlaquetteMark n β p q (c,v)*activationWeight
        (fun i => retainedShellActivation n β hr hrπ K e i (c,v)) a
      ∂pairEliminatedLaw n β c hr hrπ (relativeMarkedGoodRegion n K c))=0 := by
  dsimp only
  let K:=coTreePlaquetteSupport p∪coTreePlaquetteSupport q
  let μ:=pairEliminatedLaw n β c hr hrπ (relativeMarkedGoodRegion n K c)
  have : IsProbabilityMeasure μ:=pairEliminatedLaw_probability n β c hr hrπ _
  let w:=fun v : PairField n => activationWeight (fun i => retainedShellActivation n β hr hrπ K e i (c,v)) a
  let F:=fun v : PairField n => pairPlaquetteMark n β p q (c,v)*w v
  let D:={v : PairField n | ¬retainedReconstructionConnection n c (pairBad n (thermalRadius retainedThermalBudget β) v) a p q}
  have hD:=measurableSet_retainedDisconnected_fiber n hrπ.le c a p q
  have hw : Measurable w:=measurable_activationWeight _
    (fun i => (measurable_retainedShellActivation n β hr hrπ K e i).comp (measurable_const.prodMk measurable_id)) a
  have hw1 (v : PairField n) : ‖w v‖≤1 := by
    have h0:=activationWeight_nonneg (fun i => (retainedShellActivation_bounds n hβ hr hrπ K e i (c,v)).1)
      (fun i => (retainedShellActivation_bounds n hβ hr hrπ K e i (c,v)).2.1) a
    simpa only [w,Real.norm_eq_abs,abs_of_nonneg h0] using
      activationWeight_le_one (fun i => (retainedShellActivation_bounds n hβ hr hrπ K e i (c,v)).1)
        (fun i => (retainedShellActivation_bounds n hβ hr hrπ K e i (c,v)).2.1) a
  have hi : Integrable F μ :=
    (IntegralKernel.integrable_continuous_fun μ ((pairPlaquetteMark n β p q).continuous.comp
      (continuous_const.prodMk continuous_id))).mul_bdd hw.aestronglyMeasurable (ae_of_all _ hw1)
  change (∫v in D,F v ∂μ)=0
  rw [←integral_indicator hD,setIntegral_finite_fibers
    (pairBad n (thermalRadius retainedThermalBudget β))
    (CoordinatePattern.measurableSet_bad (measurableSet_pairGood hrπ.le)) (hi.indicator hD)]
  apply Finset.sum_eq_zero
  intro B hB
  by_cases hno : ¬retainedReconstructionConnection n c B a p q
  · have he : (∫v in {v : PairField n | pairBad n (thermalRadius retainedThermalBudget β) v=B},D.indicator F v ∂μ)=
        ∫v in {v : PairField n | pairBad n (thermalRadius retainedThermalBudget β) v=B},F v ∂μ := by
      apply setIntegral_congr_fun (CoordinatePattern.measurableSet_bad (measurableSet_pairGood hrπ.le) B)
      intro v hv
      apply Set.indicator_of_mem
      change ¬retainedReconstructionConnection n c (pairBad n (thermalRadius retainedThermalBudget β) v) a p q
      rw [show pairBad n (thermalRadius retainedThermalBudget β) v=B from hv]
      exact hno
    rw [he]
    have h:=retained_disconnected_generated_integral n hβ hr hrπ c e B a p q hno
    dsimp only at h
    rw [←h]
    apply setIntegral_congr_fun (CoordinatePattern.measurableSet_bad (measurableSet_pairGood hrπ.le) B)
    intro v hv
    dsimp only [F,w,retainedShellActivation]
    rw [show pairBad n (thermalRadius retainedThermalBudget β) v=B from hv]
  · apply setIntegral_eq_zero_of_forall_eq_zero
    intro v hv
    apply Set.indicator_of_notMem
    change ¬¬retainedReconstructionConnection n c (pairBad n (thermalRadius retainedThermalBudget β) v) a p q
    rw [show pairBad n (thermalRadius retainedThermalBudget β) v=B from hv]
    exact hno
end ConditionalPatternCancellation

section SignedCoarseCancellation
open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonBlockGauge WilsonLocalResponse
open SU2WilsonSmallField SU2WilsonSmallField.RelativeBackground
open Mettapedia.ProbabilityTheory.ConditionalMoments Mettapedia.ProbabilityTheory.FiniteWitnesses
open scoped Classical

set_option backward.isDefEq.respectTransparency true

/-- Every bounded measurable retained-field multiplier preserves disconnected
cancellation. In particular the multiplier may select the sign of each fiber's
covariance before the coarse-field average. -/
theorem retainedReconstructionLaw_disconnected_signed_integral (n : ℕ) {β : ℝ}
    (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (p q : Plaquette 4 (doubleIndex n))
    (σ : CoarseConfig n → ℝ) (hσ : Measurable σ) (hσ1 : ∀c,‖σ c‖≤1) :
    let K:=coTreePlaquetteSupport p∪coTreePlaquetteSupport q
    (∫z in (retainedReconstructionConnectedEvent n (thermalRadius retainedThermalBudget β) p q)ᶜ,
      σ z.1.1*pairPlaquetteMark n β p q z.1 ∂retainedReconstructionLaw n β hr hrπ K e)=0 := by
  dsimp only
  let K:=coTreePlaquetteSupport p∪coTreePlaquetteSupport q
  let μ:=pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K)
  have : IsProbabilityMeasure μ:=pairEliminatedReplicaLaw_probability n β hr hrπ _
    (measurable_relativeMarkedGoodRegion n K)
  let N:=pairPlaquetteMark n β p q
  let F:=fun z : CoarseConfig n × PairField n => σ z.1*N z
  have hF : Measurable F:=(hσ.comp measurable_fst).mul N.continuous.measurable
  have hF1 (z : CoarseConfig n × PairField n) : ‖F z‖≤‖N‖ := by
    calc
      ‖F z‖=‖σ z.1‖*‖N z‖ := norm_mul _ _
      _ ≤1*‖N z‖ := mul_le_mul_of_nonneg_right (hσ1 z.1) (norm_nonneg _)
      _ ≤‖N‖ := by simpa only [one_mul] using N.norm_coe_le_norm z
  have hiF : Integrable F μ := (MemLp.of_bound (p:=1) hF.aestronglyMeasurable ‖N‖ (ae_of_all _ hF1)).integrable le_rfl
  let w:=fun z : CoarseConfig n × PairField n => fun a : ReconstructionShell n → Bool =>
    activationWeight (fun i => retainedShellActivation n β hr hrπ K e i z) a
  have hw (a : ReconstructionShell n → Bool) : Measurable (fun z => w z a):=
    measurable_activationWeight _ (measurable_retainedShellActivation n β hr hrπ K e) a
  have hw0 (z : CoarseConfig n × PairField n) (a : ReconstructionShell n → Bool) : 0≤w z a :=
    activationWeight_nonneg (fun i => (retainedShellActivation_bounds n hβ hr hrπ K e i z).1)
      (fun i => (retainedShellActivation_bounds n hβ hr hrπ K e i z).2.1) a
  have hw1 (z : CoarseConfig n × PairField n) (a : ReconstructionShell n → Bool) : w z a≤1 :=
    activationWeight_le_one (fun i => (retainedShellActivation_bounds n hβ hr hrπ K e i z).1)
      (fun i => (retainedShellActivation_bounds n hβ hr hrπ K e i z).2.1) a
  have hE:=(measurableSet_retainedReconstructionConnectedEvent n hrπ.le p q).compl
  apply setIntegral_finiteWeightedExtension_fst_eq_zero μ w hw hw0
    (fun z => sum_activationWeight _) F hiF _ hE
  intro a
  let D:={z : CoarseConfig n × PairField n | ¬retainedReconstructionConnection n z.1
    (pairBad n (thermalRadius retainedThermalBudget β) z.2) a p q}
  have hD : MeasurableSet D := by
    simpa only [D,retainedReconstructionConnectedEvent,Set.compl_ofPred,Set.preimage_ofPred_eq,id_eq] using
      hE.preimage (measurable_id.prodMk measurable_const)
  let G:=D.indicator (fun z => w z a*F z)
  have hG : Measurable G:=((hw a).mul hF).indicator hD
  have hG1 (z : CoarseConfig n × PairField n) : ‖G z‖≤‖N‖ := by
    by_cases hz : z∈D
    · calc
        ‖G z‖=w z a*‖F z‖ := by
          simp only [G,Set.indicator_of_mem hz,norm_mul,Real.norm_eq_abs,abs_of_nonneg (hw0 z a)]
        _ ≤1*‖F z‖ := mul_le_mul_of_nonneg_right (hw1 z a) (norm_nonneg (F z))
        _ ≤‖N‖ := by simpa only [one_mul] using hF1 z
    · simp only [G,Set.indicator_of_notMem hz,norm_zero,norm_nonneg]
  change (∫z in D,w z a*F z ∂μ)=0
  rw [←integral_indicator hD]
  change (∫z,G z ∂μ)=0
  rw [integral_pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K)
    (measurable_relativeMarkedGoodRegion n K) (relativeMarkedGoodRegion_disjoint n K) G hG ‖N‖ hG1]
  apply integral_eq_zero_of_ae
  apply ae_of_all
  intro c
  let Dc:={v : PairField n | ¬retainedReconstructionConnection n c
    (pairBad n (thermalRadius retainedThermalBudget β) v) a p q}
  have hDc:=measurableSet_retainedDisconnected_fiber n hrπ.le c a p q
  have he (v : PairField n) : G (c,v)=Dc.indicator
      (fun v => σ c*(N (c,v)*w (c,v) a)) v := by
    by_cases hv : v∈Dc
    · have hz : (c,v)∈D:=hv
      simp only [G,Set.indicator_of_mem hz,Set.indicator_of_mem hv,F]
      ring
    · have hz : (c,v)∉D:=hv
      simp only [G,Set.indicator_of_notMem hz,Set.indicator_of_notMem hv]
  simp_rw [he]
  rw [integral_indicator hDc,integral_const_mul]
  have hc:=retained_disconnected_label_integral n hβ hr hrπ c e a p q
  change (∫v in Dc,N (c,v)*w (c,v) a ∂pairEliminatedLaw n β c hr hrπ (relativeMarkedGoodRegion n K c))=0 at hc
  rw [hc,mul_zero]
  rfl
end SignedCoarseCancellation

section PhysicalReplicaIdentification
open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonBlockGauge WilsonLocalResponse
open SU2WilsonSmallField SU2WilsonSmallField.RelativeBackground
open Mettapedia.ProbabilityTheory.ConditionalMoments Mettapedia.ProbabilityTheory.FiniteWitnesses

/-- Physical plaquette covariance has its exact original conditional pair
representation at every retained background and every real coupling. -/
theorem conditional_plaquette_covariance_eq_pair (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (p q : Plaquette 4 (doubleIndex n)) :
    _root_.ProbabilityTheory.covariance
      (fun f => β*plaquetteAction p (chart n (c,f)))
      (fun f => β*plaquetteAction q (chart n (c,f))) (conditionalLaw n β c)=
      (1/2:ℝ)*∫v,pairPlaquetteMark n β p q (c,v) ∂pairConditionalLaw n β c := by
  have hc (t : Plaquette 4 (doubleIndex n)) : Continuous (fun f => β*plaquetteAction t (chart n (c,f))) :=
    ((β • plaquetteAction t).continuous).comp
      ((PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp (continuous_const.prodMk continuous_id))
  have hcov:=covariance_eq_replica_integral (conditionalLaw n β c)
    (ContinuousMap.memLp (p:=2) (conditionalLaw n β c) ℝ (⟨_,hc p⟩ : C(Fluctuation n,ℝ)))
    (ContinuousMap.memLp (p:=2) (conditionalLaw n β c) ℝ (⟨_,hc q⟩ : C(Fluctuation n,ℝ)))
  have hm:=(measurePreserving_pair_conditionalLaw n β c).comp
    (measurePreserving_relative_replica_fiber n β c (referenceField n c))
  have hF : Measurable (fun v => pairPlaquetteMark n β p q (c,v)) :=
    (pairPlaquetteMark n β p q).continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have hi:=integral_map (μ:=(conditionalLaw n β c).prod (conditionalLaw n β c))
    hm.measurable.aemeasurable hF.aestronglyMeasurable
  rw [hm.map_eq] at hi
  simp only [Function.comp_apply,pairPlaquetteMark_pairFieldEquiv,groupPlaquette_relativeCoordinates] at hi
  simp only [ContinuousMap.coe_mk] at hcov
  rw [←hi] at hcov
  exact hcov

/-- Holding the physical plaquette supports preserves their full conditional
replica numerator through the common-pattern integration. -/
theorem integral_pairEliminatedLaw_plaquetteMark (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (K : Finset (CoTreeLink n))
    (p q : Plaquette 4 (doubleIndex n)) (hp : coTreePlaquetteSupport p⊆K) (hq : coTreePlaquetteSupport q⊆K) :
    (∫v,pairPlaquetteMark n β p q (c,v) ∂pairEliminatedLaw n β c hr hrπ (relativeMarkedGoodRegion n K c))=
      ∫v,pairPlaquetteMark n β p q (c,v) ∂pairConditionalLaw n β c := by
  have :=pairGood_probability hr hrπ.le
  have :=pairBad_probability hr hrπ
  let F : C(PairField n,ℝ):=⟨fun v => pairPlaquetteMark n β p q (c,v),
    (pairPlaquetteMark n β p q).continuous.comp (continuous_const.prodMk continuous_id)⟩
  exact CoordinatePattern.integral_eliminatedLaw (su2Haar.prod su2Haar) (pairGood r)
    (measurableSet_pairGood hrπ.le) (relativeMarkedGoodRegion n K c) (relativeMarkedGoodRegion_disjoint n K c)
    (pairWeight n β c) F (pairWeight_pos n β c) (fun B =>
      (pairPlaquetteMark_local n β p q K hp hq c).mono (relativeMarkedGoodRegion_holds n K B c))
end PhysicalReplicaIdentification

section AbsoluteCovarianceIdentification
open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonBlockGauge WilsonLocalResponse
open SU2WilsonSmallField SU2WilsonSmallField.RelativeBackground
open Mettapedia.ProbabilityTheory.ConditionalMoments Mettapedia.ProbabilityTheory.FiniteWitnesses
open scoped Classical

/-- A sign is selected separately in each original conditional covariance.
Its exact generated-law representation therefore retains the absolute value
inside the coarse-field average. -/
theorem averaged_abs_conditional_covariance_eq_signedPair (n : ℕ) (β : ℝ)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (p q : Plaquette 4 (doubleIndex n)) :
    let C:=fun c : CoarseConfig n => _root_.ProbabilityTheory.covariance
      (fun f => β*plaquetteAction p (chart n (c,f)))
      (fun f => β*plaquetteAction q (chart n (c,f))) (conditionalLaw n β c)
    let σ:=fun c => if 0≤C c then (1:ℝ) else -1
    let K:=coTreePlaquetteSupport p∪coTreePlaquetteSupport q
    (∫c,|C c| ∂coarseLaw n β)=(1/2:ℝ)*∫z,σ z.1*pairPlaquetteMark n β p q z
      ∂pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K) := by
  let C:=fun c : CoarseConfig n => _root_.ProbabilityTheory.covariance
    (fun f => β*plaquetteAction p (chart n (c,f)))
    (fun f => β*plaquetteAction q (chart n (c,f))) (conditionalLaw n β c)
  let σ:=fun c => if 0≤C c then (1:ℝ) else -1
  let K:=coTreePlaquetteSupport p∪coTreePlaquetteSupport q
  have hC : Continuous C:=continuous_conditional_covariance n β (β • plaquetteAction p) (β • plaquetteAction q)
  have hσ : Measurable σ:=measurable_const.ite (isClosed_le continuous_const hC).measurableSet measurable_const
  have hσ1 (c : CoarseConfig n) : ‖σ c‖=1 := by dsimp [σ];split_ifs <;> norm_num
  have hσC (c : CoarseConfig n) : σ c*C c=|C c| := by
    by_cases hc : 0≤C c
    · simp only [σ,hc,↓reduceIte,one_mul,abs_of_nonneg hc]
    · simp only [σ,hc,↓reduceIte,neg_one_mul,abs_of_neg (lt_of_not_ge hc)]
  let N:=pairPlaquetteMark n β p q
  have hm : Measurable (fun z : CoarseConfig n × PairField n => σ z.1*N z):=
    (hσ.comp measurable_fst).mul N.continuous.measurable
  have hb (z : CoarseConfig n × PairField n) : ‖σ z.1*N z‖≤‖N‖ := by
    rw [norm_mul,hσ1,one_mul]
    exact N.norm_coe_le_norm z
  dsimp only
  rw [integral_pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K)
    (measurable_relativeMarkedGoodRegion n K) (relativeMarkedGoodRegion_disjoint n K) _ hm ‖N‖ hb,
    ←integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro c
  change |C c|=(1/2:ℝ)*∫v,σ c*pairPlaquetteMark n β p q (c,v)
    ∂pairEliminatedLaw n β c hr hrπ (relativeMarkedGoodRegion n K c)
  rw [integral_const_mul,integral_pairEliminatedLaw_plaquetteMark n β c hr hrπ K p q
    Finset.subset_union_left Finset.subset_union_right,←hσC c]
  have hc:=conditional_plaquette_covariance_eq_pair n β c p q
  change C c=(1/2:ℝ)*_ at hc
  rw [hc]
  ring
end AbsoluteCovarianceIdentification

section ConnectedCovarianceBounds
open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonBlockGauge WilsonLocalResponse
open SU2WilsonSmallField SU2WilsonSmallField.RelativeBackground
open Mettapedia.ProbabilityTheory.ConditionalMoments Mettapedia.ProbabilityTheory.FiniteWitnesses
open scoped Classical

/-- The absolute conditional covariance, averaged over the original coarse
law, equals a connected signed physical replica integral. -/
theorem averaged_abs_conditional_covariance_connected_integral (n : ℕ) {β : ℝ}
    (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (p q : Plaquette 4 (doubleIndex n)) :
    let C:=fun c : CoarseConfig n => _root_.ProbabilityTheory.covariance
      (fun f => β*plaquetteAction p (chart n (c,f)))
      (fun f => β*plaquetteAction q (chart n (c,f))) (conditionalLaw n β c)
    let σ:=fun c => if 0≤C c then (1:ℝ) else -1
    let K:=coTreePlaquetteSupport p∪coTreePlaquetteSupport q
    (∫c,|C c| ∂coarseLaw n β)=(1/2:ℝ)*
      ∫z in retainedReconstructionConnectedEvent n (thermalRadius retainedThermalBudget β) p q,
        σ z.1.1*pairPlaquetteMark n β p q z.1 ∂retainedReconstructionLaw n β hr hrπ K e := by
  let C:=fun c : CoarseConfig n => _root_.ProbabilityTheory.covariance
    (fun f => β*plaquetteAction p (chart n (c,f)))
    (fun f => β*plaquetteAction q (chart n (c,f))) (conditionalLaw n β c)
  let σ:=fun c => if 0≤C c then (1:ℝ) else -1
  let K:=coTreePlaquetteSupport p∪coTreePlaquetteSupport q
  let N:=pairPlaquetteMark n β p q
  let μ:=pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K)
  let ν:=retainedReconstructionLaw n β hr hrπ K e
  have : IsProbabilityMeasure μ:=pairEliminatedReplicaLaw_probability n β hr hrπ _
    (measurable_relativeMarkedGoodRegion n K)
  have : IsProbabilityMeasure ν:=retainedReconstructionLaw_probability n hβ hr hrπ K e
  have hC : Continuous C:=continuous_conditional_covariance n β (β • plaquetteAction p) (β • plaquetteAction q)
  have hσ : Measurable σ:=measurable_const.ite (isClosed_le continuous_const hC).measurableSet measurable_const
  have hσ1 (c : CoarseConfig n) : ‖σ c‖=1 := by dsimp [σ];split_ifs <;> norm_num
  have hm : Measurable (fun z : CoarseConfig n × PairField n => σ z.1*N z):=
    (hσ.comp measurable_fst).mul N.continuous.measurable
  have hb (z : CoarseConfig n × PairField n) : ‖σ z.1*N z‖≤‖N‖ := by
    rw [norm_mul,hσ1,one_mul]
    exact N.norm_coe_le_norm z
  have hi : Integrable (fun z : CoarseConfig n × PairField n => σ z.1*N z) μ:=
    (MemLp.of_bound (p:=1) hm.aestronglyMeasurable ‖N‖ (ae_of_all _ hb)).integrable le_rfl
  have hi' : Integrable (fun z => σ z.1.1*N z.1) ν:=
    (MemLp.of_bound (p:=1) (hm.comp measurable_fst).aestronglyMeasurable ‖N‖
      (ae_of_all _ (fun z => hb z.1))).integrable le_rfl
  have he:=averaged_abs_conditional_covariance_eq_signedPair n β hr hrπ p q
  change (∫c,|C c| ∂coarseLaw n β)=(1/2:ℝ)*∫z,σ z.1*N z ∂μ at he
  change (∫c,|C c| ∂coarseLaw n β)=(1/2:ℝ)*∫z in
    retainedReconstructionConnectedEvent n (thermalRadius retainedThermalBudget β) p q,
      σ z.1.1*N z.1 ∂ν
  rw [he,←integral_retainedReconstructionLaw_fst n hβ hr hrπ K e _ hi]
  congr 1
  have hs:=integral_add_compl (measurableSet_retainedReconstructionConnectedEvent n hrπ.le p q) hi'
  rw [retainedReconstructionLaw_disconnected_signed_integral n hβ hr hrπ e p q σ hσ
    (fun c => (hσ1 c).le),add_zero] at hs
  exact hs.symm

/-- Connected marked mass controls the average of absolute fiber covariances,
including overlapping and coincident insertions. -/
theorem averaged_abs_conditional_covariance_le_marked_connection (n : ℕ) {β : ℝ}
    (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (e : CoTreeLink n ≃ Fin (Fintype.card (CoTreeLink n))) (p q : Plaquette 4 (doubleIndex n)) :
    let K:=coTreePlaquetteSupport p∪coTreePlaquetteSupport q
    (∫c,|_root_.ProbabilityTheory.covariance
      (fun f => β*plaquetteAction p (chart n (c,f)))
      (fun f => β*plaquetteAction q (chart n (c,f))) (conditionalLaw n β c)| ∂coarseLaw n β)≤
      (1/2:ℝ)*((retainedReconstructionLaw n β hr hrπ K e).withDensity
        (fun z => ENNReal.ofReal |pairPlaquetteMark n β p q z.1|)).real
        (retainedReconstructionConnectedEvent n (thermalRadius retainedThermalBudget β) p q) := by
  let C:=fun c : CoarseConfig n => _root_.ProbabilityTheory.covariance
    (fun f => β*plaquetteAction p (chart n (c,f)))
    (fun f => β*plaquetteAction q (chart n (c,f))) (conditionalLaw n β c)
  let σ:=fun c => if 0≤C c then (1:ℝ) else -1
  let K:=coTreePlaquetteSupport p∪coTreePlaquetteSupport q
  let N:=pairPlaquetteMark n β p q
  let μ:=retainedReconstructionLaw n β hr hrπ K e
  let E:=retainedReconstructionConnectedEvent n (thermalRadius retainedThermalBudget β) p q
  have : IsProbabilityMeasure μ:=retainedReconstructionLaw_probability n hβ hr hrπ K e
  have hC : Continuous C:=continuous_conditional_covariance n β (β • plaquetteAction p) (β • plaquetteAction q)
  have hσ : Measurable σ:=measurable_const.ite (isClosed_le continuous_const hC).measurableSet measurable_const
  have hσ1 (c : CoarseConfig n) : |σ c|=1 := by dsimp [σ];split_ifs <;> norm_num
  have hN:=retainedReconstructionLaw_mark_memLp n hβ hr hrπ K e p q
  have hi : Integrable (fun z => |N z.1|) μ := by
    simpa only [Real.norm_eq_abs] using (hN.integrable (by norm_num)).norm
  have hm : Measurable (fun z : (CoarseConfig n × PairField n) × (ReconstructionShell n → Bool) => σ z.1.1*N z.1):=
    (hσ.comp measurable_fst.fst).mul (N.continuous.measurable.comp measurable_fst)
  have hi' : Integrable (fun z => σ z.1.1*N z.1) μ := by
    apply (integrable_const ‖N‖).mono' hm.aestronglyMeasurable
    apply ae_of_all
    intro z
    simpa only [norm_mul,Real.norm_eq_abs,hσ1,one_mul] using N.norm_coe_le_norm z.1
  have hE:=measurableSet_retainedReconstructionConnectedEvent n hrπ.le p q
  have he:=averaged_abs_conditional_covariance_connected_integral n hβ hr hrπ e p q
  change (∫c,|C c| ∂coarseLaw n β)=(1/2:ℝ)*∫z in E,σ z.1.1*N z.1 ∂μ at he
  change (∫c,|C c| ∂coarseLaw n β)≤(1/2:ℝ)*(μ.withDensity (fun z => ENNReal.ofReal |N z.1|)).real E
  rw [he,measureReal_withDensity_of_nonneg μ hi (fun z => abs_nonneg _) E hE]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤1/2)
  apply integral_mono_ae hi'.integrableOn hi.integrableOn
  apply ae_of_all
  intro z
  calc
    σ z.1.1*N z.1≤|σ z.1.1*N z.1|:=le_abs_self _
    _ =|N z.1|:=by rw [abs_mul,hσ1,one_mul]

/-- The original physical moment budget pays near and diagonal marks after
averaging over the actual retained-field distribution. -/
theorem averaged_abs_conditional_covariance_le (n : ℕ) {β : ℝ}
    (hβ : retainedCouplingThreshold≤β) (p q : Plaquette 4 (doubleIndex n)) :
    (∫c,|_root_.ProbabilityTheory.covariance
      (fun f => β*plaquetteAction p (chart n (c,f)))
      (fun f => β*plaquetteAction q (chart n (c,f))) (conditionalLaw n β c)| ∂coarseLaw n β)≤replicaMarkBudget/2 := by
  have hv:=retained_thermal_validity hβ
  let hr:=hv.2.1
  let hrπ:=hv.2.2.2.2.1
  let e:=Fintype.equivFin (CoTreeLink n)
  let K:=coTreePlaquetteSupport p∪coTreePlaquetteSupport q
  let μ:=retainedReconstructionLaw n β hr hrπ K e
  have : IsProbabilityMeasure μ:=retainedReconstructionLaw_probability n hβ hr hrπ K e
  have hN:=retainedReconstructionLaw_mark_memLp n hβ hr hrπ K e p q
  have hi : Integrable (fun z => |pairPlaquetteMark n β p q z.1|) μ := by
    simpa only [Real.norm_eq_abs] using (hN.integrable (by norm_num)).norm
  have :=finite_withDensity_of_nonneg_integrable μ hi (fun z => abs_nonneg _)
  have h:=retainedReconstructionLaw_marked_joint_tail_le n hβ hr hrπ K e p q
    Finset.subset_union_left Finset.subset_union_right ∅
  simp only [Finset.notMem_empty,IsEmpty.forall_iff,implies_true,Set.ofPred_true,Finset.prod_empty,mul_one] at h
  have hc:=averaged_abs_conditional_covariance_le_marked_connection n hβ hr hrπ e p q
  apply hc.trans
  have hm:=measureReal_mono (μ:=μ.withDensity (fun z => ENNReal.ofReal |pairPlaquetteMark n β p q z.1|))
    (Set.subset_univ (retainedReconstructionConnectedEvent n (thermalRadius retainedThermalBudget β) p q))
  exact (mul_le_mul_of_nonneg_left (hm.trans h) (by norm_num : (0:ℝ)≤1/2)).trans_eq (by ring)

theorem averaged_abs_conditional_covariance_far_le (n : ℕ) {β : ℝ}
    (hβ : retainedCouplingThreshold≤β) (p q : Plaquette 4 (doubleIndex n))
    (hfar : 2*retainedProtectionScale+6<WilsonMaxwellBlock.Spatial.separation p q) :
    (∫c,|_root_.ProbabilityTheory.covariance
      (fun f => β*plaquetteAction p (chart n (c,f)))
      (fun f => β*plaquetteAction q (chart n (c,f))) (conditionalLaw n β c)| ∂coarseLaw n β)≤
      (replicaMarkBudget/14)*((reconstructionPatch n retainedProtectionScale p).card:ℝ)*
        Real.exp (-retainedSpatialRate*(WilsonMaxwellBlock.Spatial.separation p q-(2*retainedProtectionScale+6))) := by
  have hv:=retained_thermal_validity hβ
  let hr:=hv.2.1
  let hrπ:=hv.2.2.2.2.1
  let e:=Fintype.equivFin (CoTreeLink n)
  have hc:=averaged_abs_conditional_covariance_le_marked_connection n hβ hr hrπ e p q
  have hm:=retainedReconstructionLaw_marked_connection_le n hβ hr hrπ e p q hfar
  exact hc.trans ((mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤1/2)).trans_eq (by ring))
end ConnectedCovarianceBounds

section AveragedSpatialReconstruction
open SU2WilsonBlockPilot SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonBlockGauge WilsonLocalResponse
open SU2WilsonSmallField SU2WilsonSmallField.RelativeBackground
open Mettapedia.ProbabilityTheory.ConditionalMoments Mettapedia.ProbabilityTheory.FiniteWitnesses
open scoped Classical

/-- Uniform size budget for an enlarged retained-background endpoint patch. -/
def retainedReconstructionPatchBudget : ℝ := 4*(ballCardBound (retainedProtectionScale+2):ℝ)
/-- Contact and connected contributions under the actual coarse marginal. -/
def averagedPlaquetteDecayConstant : ℝ :=
  (replicaMarkBudget/2+(replicaMarkBudget/14)*retainedReconstructionPatchBudget)*
    Real.exp (retainedSpatialRate*(2*retainedProtectionScale+6))
def averagedPlaquetteSpatialRate : ℝ := retainedSpatialRate/2
def averagedPlaquetteSpatialConstant : ℝ :=
  averagedPlaquetteDecayConstant*(16*exponentialVolumeBound 4 averagedPlaquetteSpatialRate)
lemma retainedReconstructionPatchBudget_nonneg : 0≤retainedReconstructionPatchBudget := by
  unfold retainedReconstructionPatchBudget
  positivity
lemma averagedPlaquetteDecayConstant_pos : 0<averagedPlaquetteDecayConstant := by
  unfold averagedPlaquetteDecayConstant
  have :=replicaMarkBudget_pos
  have :=retainedReconstructionPatchBudget_nonneg
  positivity
lemma averagedPlaquetteSpatialRate_pos : 0<averagedPlaquetteSpatialRate :=
  div_pos retainedSpatialRate_pos (by norm_num)
lemma averagedPlaquetteSpatialConstant_pos : 0<averagedPlaquetteSpatialConstant := by
  unfold averagedPlaquetteSpatialConstant exponentialVolumeBound
  norm_num only [Nat.cast_ofNat]
  have hden : 0<1-Real.exp (-(averagedPlaquetteSpatialRate/4)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by have :=averagedPlaquetteSpatialRate_pos;linarith))
  have :=averagedPlaquetteDecayConstant_pos
  positivity

/-- Spatial decay averaged over the actual retained coarse law, with the
absolute value inside the average and with nearby and diagonal marks included. -/
theorem averaged_conditional_plaquette_covariance_decay (n : ℕ) {β : ℝ}
    (hβ : retainedCouplingThreshold≤β) (p q : Plaquette 4 (doubleIndex n)) :
    (∫c,|_root_.ProbabilityTheory.covariance
      (fun f => β*plaquetteAction p (chart n (c,f)))
      (fun f => β*plaquetteAction q (chart n (c,f))) (conditionalLaw n β c)| ∂coarseLaw n β)≤
      averagedPlaquetteDecayConstant*Real.exp (-retainedSpatialRate*WilsonMaxwellBlock.Spatial.separation p q) := by
  let d:=WilsonMaxwellBlock.Spatial.separation p q
  let H:=2*retainedProtectionScale+6
  let A:=replicaMarkBudget/2
  let B:=(replicaMarkBudget/14)*retainedReconstructionPatchBudget
  have hA : 0≤A := by dsimp [A];have :=replicaMarkBudget_pos;positivity
  have hB : 0≤B := by dsimp [B];have :=replicaMarkBudget_pos;have :=retainedReconstructionPatchBudget_nonneg;positivity
  have hexp : Real.exp (-retainedSpatialRate*(d-H))=
      Real.exp (retainedSpatialRate*H)*Real.exp (-retainedSpatialRate*d) := by
    rw [←Real.exp_add]
    congr 1
    ring
  by_cases hnear : d≤H
  · apply (averaged_abs_conditional_covariance_le n hβ p q).trans
    have he : 1≤Real.exp (-retainedSpatialRate*(d-H)) :=
      Real.one_le_exp (by have :=retainedSpatialRate_pos;nlinarith)
    calc
      A ≤A+B :=le_add_of_nonneg_right hB
      _ ≤(A+B)*Real.exp (-retainedSpatialRate*(d-H)) :=le_mul_of_one_le_right (add_nonneg hA hB) he
      _ =_ :=by
        rw [hexp]
        unfold averagedPlaquetteDecayConstant
        dsimp only [A,B,H,d]
        ring
  · have hfar : H<d:=lt_of_not_ge hnear
    have h:=averaged_abs_conditional_covariance_far_le n hβ p q hfar
    apply h.trans
    have hc : ((reconstructionPatch n retainedProtectionScale p).card:ℝ)≤retainedReconstructionPatchBudget := by
      unfold retainedReconstructionPatchBudget
      exact_mod_cast reconstructionPatch_card_le n retainedProtectionScale p
    calc
      _ ≤B*Real.exp (-retainedSpatialRate*(d-H)) :=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (by have :=replicaMarkBudget_pos;positivity)) (Real.exp_nonneg _)
      _ ≤(A+B)*Real.exp (-retainedSpatialRate*(d-H)) :=mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hA) (Real.exp_nonneg _)
      _ =_ :=by
        rw [hexp]
        unfold averagedPlaquetteDecayConstant
        dsimp only [A,B,H,d]
        ring

/-- Volume-uniform spatial summability of physical conditional covariances,
averaged in absolute value over the exact generated coarse distribution. -/
theorem averaged_conditional_plaquette_covariance_weighted_sum (n : ℕ) {β : ℝ}
    (hβ : retainedCouplingThreshold≤β) (p : Plaquette 4 (doubleIndex n)) :
    (∑q : Plaquette 4 (doubleIndex n),Real.exp (averagedPlaquetteSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)*
      (∫c,|_root_.ProbabilityTheory.covariance
        (fun f => β*plaquetteAction p (chart n (c,f)))
        (fun f => β*plaquetteAction q (chart n (c,f))) (conditionalLaw n β c)| ∂coarseLaw n β))≤
      averagedPlaquetteSpatialConstant := by
  calc
    _ ≤∑q : Plaquette 4 (doubleIndex n),Real.exp (averagedPlaquetteSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)*
        (averagedPlaquetteDecayConstant*Real.exp (-retainedSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)) :=
      Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left
        (averaged_conditional_plaquette_covariance_decay n hβ p q) (Real.exp_nonneg _))
    _ =averagedPlaquetteDecayConstant*(∑q : Plaquette 4 (doubleIndex n),
        Real.exp (-averagedPlaquetteSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      rw [mul_left_comm,←Real.exp_add]
      congr 2
      unfold averagedPlaquetteSpatialRate
      ring
    _ ≤_ :=mul_le_mul_of_nonneg_left
      (WilsonMaxwellBlock.Spatial.sum_exp_separation_le averagedPlaquetteSpatialRate_pos p)
      averagedPlaquetteDecayConstant_pos.le

/-- Constants are chosen before every volume, coupling and insertion.
The conditional covariance is integrated in absolute value under the original
coarse law; no global small-field event is imposed. -/
theorem exists_averaged_spatial_covariance_bounds :
    ∃η C βav : ℝ,0<η ∧ 0<C ∧ 0<βav ∧ ∀n : ℕ,∀β : ℝ,βav≤β →
      ∀p : Plaquette 4 (doubleIndex n),
      (∑q : Plaquette 4 (doubleIndex n),Real.exp (η*WilsonMaxwellBlock.Spatial.separation p q)*
        (∫c,|_root_.ProbabilityTheory.covariance
          (fun f => β*plaquetteAction p (chart n (c,f)))
          (fun f => β*plaquetteAction q (chart n (c,f))) (conditionalLaw n β c)| ∂coarseLaw n β))≤C := by
  refine ⟨averagedPlaquetteSpatialRate,averagedPlaquetteSpatialConstant,retainedCouplingThreshold,
    averagedPlaquetteSpatialRate_pos,averagedPlaquetteSpatialConstant_pos,retainedCouplingThreshold_pos,?_⟩
  intro n β hβ p
  exact averaged_conditional_plaquette_covariance_weighted_sum n hβ p

/-- Exact blocking leaves the covariance of transported means explicit.
The discarded physical plaquette covariance obeys the proved spatial bound. -/
theorem plaquette_covariance_transport_remainder_decay (n : ℕ) {β : ℝ}
    (hβ : retainedCouplingThreshold≤β) (p q : Plaquette 4 (doubleIndex n)) :
    |_root_.ProbabilityTheory.covariance (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction p : C(FineConfig n,ℝ)) (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction q : C(FineConfig n,ℝ)) (fineLaw n β)-
      _root_.ProbabilityTheory.covariance (projected n β (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction p : C(FineConfig n,ℝ)))
        (projected n β (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction q : C(FineConfig n,ℝ))) (coarseLaw n β)|≤
      averagedPlaquetteDecayConstant*Real.exp (-retainedSpatialRate*WilsonMaxwellBlock.Spatial.separation p q) := by
  have he:=covariance_fineLaw_decomposition n β (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction p : C(FineConfig n,ℝ)) (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction q : C(FineConfig n,ℝ))
  rw [he,add_sub_cancel_left]
  have h:=norm_integral_le_integral_norm (μ:=coarseLaw n β)
    (fun c => _root_.ProbabilityTheory.covariance
      (fun f => β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p (chart n (c,f)))
      (fun f => β*SU2WilsonAssembly.ScaleTwo.plaquetteAction q (chart n (c,f))) (conditionalLaw n β c))
  simp only [Real.norm_eq_abs] at h
  simpa only [ContinuousMap.smul_apply,smul_eq_mul] using
    h.trans (averaged_conditional_plaquette_covariance_decay n hβ p q)

/-- A spatial row budget for the exact difference between fine covariance and
covariance of its conditional expectations. -/
theorem plaquette_covariance_transport_remainder_weighted_sum (n : ℕ) {β : ℝ}
    (hβ : retainedCouplingThreshold≤β) (p : Plaquette 4 (doubleIndex n)) :
    (∑q : Plaquette 4 (doubleIndex n),Real.exp (averagedPlaquetteSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)*
      |_root_.ProbabilityTheory.covariance (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction p : C(FineConfig n,ℝ)) (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction q : C(FineConfig n,ℝ)) (fineLaw n β)-
        _root_.ProbabilityTheory.covariance (projected n β (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction p : C(FineConfig n,ℝ)))
          (projected n β (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction q : C(FineConfig n,ℝ))) (coarseLaw n β)|)≤averagedPlaquetteSpatialConstant := by
  apply (Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left
    (show |_root_.ProbabilityTheory.covariance (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction p : C(FineConfig n,ℝ)) (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction q : C(FineConfig n,ℝ)) (fineLaw n β)-
      _root_.ProbabilityTheory.covariance (projected n β (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction p : C(FineConfig n,ℝ)))
        (projected n β (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction q : C(FineConfig n,ℝ))) (coarseLaw n β)|≤
      ∫c,|_root_.ProbabilityTheory.covariance
        (fun f => β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p (chart n (c,f)))
        (fun f => β*SU2WilsonAssembly.ScaleTwo.plaquetteAction q (chart n (c,f))) (conditionalLaw n β c)| ∂coarseLaw n β from by
          rw [covariance_fineLaw_decomposition n β (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction p : C(FineConfig n,ℝ)) (β • SU2WilsonAssembly.ScaleTwo.plaquetteAction q : C(FineConfig n,ℝ)),add_sub_cancel_left]
          simpa only [Real.norm_eq_abs,ContinuousMap.smul_apply,smul_eq_mul] using norm_integral_le_integral_norm (μ:=coarseLaw n β)
            (fun c => _root_.ProbabilityTheory.covariance
              (fun f => β*SU2WilsonAssembly.ScaleTwo.plaquetteAction p (chart n (c,f)))
              (fun f => β*SU2WilsonAssembly.ScaleTwo.plaquetteAction q (chart n (c,f))) (conditionalLaw n β c)))
    (Real.exp_nonneg _))).trans
  exact averaged_conditional_plaquette_covariance_weighted_sum n hβ p
end AveragedSpatialReconstruction

end Retained

end Mettapedia.QuantumTheory.YangMills.SU2WilsonLargeField

open scoped Classical BigOperators ENNReal
open MeasureTheory Set

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonLargeField.TwoScale
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAssembly SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open CompactTransferGap WilsonBlockElimination Mettapedia.ProbabilityTheory.ConditionalMoments

abbrev GroupField (n : ℕ):=SU2WilsonSmallField.TwoScale.Coordinate n → SU2

def groupConfiguration (n : ℕ) (c : CoarseConfig n) (a : GroupField n) : FineConfig (doubleIndex n):=
  twoRelativeSection n c (fun l=>a (.inl l)) (fun l=>a (.inr l))

lemma continuous_groupConfiguration (n : ℕ) :
    Continuous (fun z : CoarseConfig n × GroupField n=>groupConfiguration n z.1 z.2) :=by
  have hl : Continuous (fun z : CoarseConfig n × GroupField n=>(fun l : CoTreeLink n=>z.2 (.inl l))):=
    continuous_pi (fun l=>(continuous_apply (Sum.inl l : SU2WilsonSmallField.TwoScale.Coordinate n)).comp continuous_snd)
  have hr : Continuous (fun z : CoarseConfig n × GroupField n=>(fun l : CoTreeLink (doubleIndex n)=>z.2 (.inr l))):=
    continuous_pi (fun l=>(continuous_apply (Sum.inr l : SU2WilsonSmallField.TwoScale.Coordinate n)).comp continuous_snd)
  have hpm : Continuous (fun z : CoarseConfig n × GroupField n=>
      ((z.1,(fun l : CoTreeLink n=>z.2 (Sum.inl l))) : CoarseConfig n × Field n)) :=
    continuous_fst.prodMk hl
  have hm := (Retained.continuous_relativeSection n).comp hpm

  change Continuous (fun z : CoarseConfig n × GroupField n=>
    sectionField (doubleIndex n) (sectionField n z.1 ((fun l=>z.2 (.inl l))*referenceField n z.1))
      ((fun l=>z.2 (.inr l))*referenceField (doubleIndex n)
        (sectionField n z.1 ((fun l=>z.2 (.inl l))*referenceField n z.1))))
  have hpf : Continuous (fun z : CoarseConfig n × GroupField n=>
      ((sectionField n z.1 ((fun l=>z.2 (Sum.inl l))*referenceField n z.1),
       (fun l : CoTreeLink (doubleIndex n)=>z.2 (Sum.inr l))) :
        CoarseConfig (doubleIndex n) × Field (doubleIndex n))) :=hm.prodMk hr
  have hf := (Retained.continuous_relativeSection (doubleIndex n)).comp hpf
  simpa only [Function.comp_def] using hf


lemma integral_groupConfiguration (n : ℕ) (c : CoarseConfig n)
    (F : C(FineConfig (doubleIndex n),ℝ)) :
    (∫a : GroupField n,F (groupConfiguration n c a))=
      ∫v : Field n,∫w : Field (doubleIndex n),F (twoRelativeSection n c v w) :=by
  let e:=MeasurableEquiv.sumPiEquivProdPi (fun _ : SU2WilsonSmallField.TwoScale.Coordinate n=>SU2)
  have hm:=volume_measurePreserving_sumPiEquivProdPi (fun _ : SU2WilsonSmallField.TwoScale.Coordinate n=>SU2)
  have he:=hm.integral_comp e.measurableEmbedding
    (fun z : Field n × Field (doubleIndex n)=>F (twoRelativeSection n c z.1 z.2))
  have hs : Continuous (fun z : Field n × Field (doubleIndex n)=>Sum.elim z.1 z.2) :=by
    apply continuous_pi
    rintro (l|l)
    · exact (continuous_apply l).comp continuous_fst
    · exact (continuous_apply l).comp continuous_snd
  have hc : Continuous (fun z : Field n × Field (doubleIndex n)=>F (twoRelativeSection n c z.1 z.2)) :=by
    change Continuous (fun z : Field n × Field (doubleIndex n)=>F (groupConfiguration n c (Sum.elim z.1 z.2)))
    have hp : Continuous (fun z : Field n × Field (doubleIndex n)=>
        ((c,Sum.elim z.1 z.2) : CoarseConfig n × GroupField n)):=continuous_const.prodMk hs
    have hg := (continuous_groupConfiguration n).comp hp
    simpa only [Function.comp_def] using F.continuous.comp hg

  exact he.trans (integral_prod _ (IntegralKernel.integrable_continuous_fun _ hc))

/-- The rooted joint fiber has exactly the two-block physical integrals. -/
theorem integral_groupConfiguration_invariant (n : ℕ) (c : CoarseConfig n)
    (F : C(FineConfig (doubleIndex n),ℝ))
    (hF : ∀(g : Site 4 (doubleIndex (doubleIndex n)) → SU2) U,F (gaugeAct g U)=F U) :
    (∫a : GroupField n,F (groupConfiguration n c a))=directDensity n 2 F c :=by
  rw [integral_groupConfiguration,←integral_twoRelativeSection_invariant n c F hF]
  rw [directDensity_succ,directDensity_succ,directDensity_zero]
  rfl

def groupWeight (n : ℕ) (β : ℝ) (c : CoarseConfig n) : C(GroupField n,ℝ):=
  ⟨fun a=>fineDensity (doubleIndex n) β (groupConfiguration n c a),by
    apply (fineDensity (doubleIndex n) β).continuous.comp
    have hp : Continuous (fun a : GroupField n=>(c,a)):=continuous_const.prodMk continuous_id
    have hc := (continuous_groupConfiguration n).comp hp
    simpa only [Function.comp_def] using hc⟩

lemma groupWeight_pos (n : ℕ) (β : ℝ) (c : CoarseConfig n) (a : GroupField n) :
    0<groupWeight n β c a:=fineDensity_pos (doubleIndex n) β _

lemma integral_groupWeight (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    (∫a,groupWeight n β c a)=directDensity n 2 (fineDensity (doubleIndex n) β) c :=by
  have h := integral_groupConfiguration_invariant n c (fineDensity (doubleIndex n) β)
    (fineDensity_gauge (doubleIndex n) β)
  simpa only [groupWeight, ContinuousMap.coe_mk] using h

def logGroupDensity (n : ℕ) (β : ℝ) (z : CoarseConfig n × GroupField n) : ℝ:=
  Real.log (groupWeight n β z.1 z.2)
lemma continuous_logGroupDensity (n : ℕ) (β : ℝ) : Continuous (logGroupDensity n β):=
  ((fineDensity (doubleIndex n) β).continuous.comp (continuous_groupConfiguration n)).log
    (fun z=>(groupWeight_pos n β z.1 z.2).ne')

lemma fiberLogPartition_logGroupDensity (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    fiberLogPartition volume (logGroupDensity n β) c=
      Real.log (directDensity n 2 (fineDensity (doubleIndex n) β) c) :=by
  unfold fiberLogPartition logGroupDensity
  simp_rw [Real.exp_log (groupWeight_pos n β c _)]
  rw [integral_groupWeight]

lemma integral_logGroupDensity (n : ℕ) (β : ℝ) :
    (∫z,Real.exp (logGroupDensity n β z) ∂volume.prod volume)=∫U,fineDensity (doubleIndex n) β U :=by
  rw [integral_prod _ (IntegralKernel.integrable_continuous_fun _ (continuous_logGroupDensity n β).rexp)]
  simp only [logGroupDensity,Real.exp_log (groupWeight_pos n β _ _),integral_groupWeight]
  exact integral_directDensity n 2 _

lemma directLaw_eq_groupMarginal (n : ℕ) (β : ℝ) :
    directLaw n 2 (fineDensity (doubleIndex n) β)=fiberMarginal volume volume (logGroupDensity n β) :=by
  rw [directLaw,normalizedLaw_eq_tilted_log volume _ (directDensity_pos n 2 _ (fineDensity_pos (doubleIndex n) β))]
  unfold fiberMarginal
  congr 1
  funext c
  exact (fiberLogPartition_logGroupDensity n β c).symm

/-- Both replicas share the actual twice-generated coarse field. -/
def groupReplicaLaw (n : ℕ) (β : ℝ) : Measure (CoarseConfig n × (GroupField n × GroupField n)):=
  sharedReplicaLaw volume volume (logGroupDensity n β)
instance groupReplicaLaw_probability (n : ℕ) (β : ℝ) : IsProbabilityMeasure (groupReplicaLaw n β):=
  isProbabilityMeasure_sharedReplicaLaw volume volume _ (continuous_logGroupDensity n β)

/-- The coarse-dependent inverse partition and original partition are explicit. -/
theorem groupReplicaLaw_eq (n : ℕ) (β : ℝ) :
    groupReplicaLaw n β=(volume.prod (volume.prod volume)).withDensity (fun z=>ENNReal.ofReal
      (groupWeight n β z.1 z.2.1*groupWeight n β z.1 z.2.2/
        (directDensity n 2 (fineDensity (doubleIndex n) β) z.1*(∫U,fineDensity (doubleIndex n) β U)))) :=by
  rw [groupReplicaLaw,sharedReplicaLaw_eq_withDensity volume volume _ (continuous_logGroupDensity n β)]
  congr 1
  funext z
  rw [integral_logGroupDensity]
  simp only [logGroupDensity,Real.exp_log (groupWeight_pos n β _ _),integral_groupWeight]


/-- The exact physical joint law in the two independent rooted Haar families. -/
def groupJointLaw (n : ℕ) (β : ℝ) : Measure (CoarseConfig n × GroupField n):=
  (volume.prod volume).tilted (logGroupDensity n β)
instance groupJointLaw_probability (n : ℕ) (β : ℝ) : IsProbabilityMeasure (groupJointLaw n β):=
  isProbabilityMeasure_tilted (IntegralKernel.integrable_continuous_fun _ (continuous_logGroupDensity n β).rexp)

lemma integral_jointGroupConfiguration_invariant (n : ℕ)
    (F : C(FineConfig (doubleIndex n),ℝ))
    (hF : ∀(g : Site 4 (doubleIndex (doubleIndex n)) → SU2) U,F (gaugeAct g U)=F U) :
    (∫z : CoarseConfig n × GroupField n,F (groupConfiguration n z.1 z.2) ∂volume.prod volume)=∫U,F U :=by
  have hc : Continuous (fun z : CoarseConfig n × GroupField n=>F (groupConfiguration n z.1 z.2)):=
    F.continuous.comp (continuous_groupConfiguration n)
  rw [integral_prod _ (IntegralKernel.integrable_continuous_fun _ hc)]
  simp_rw [integral_groupConfiguration_invariant n _ F hF]
  exact integral_directDensity n 2 F

/-- Continuous gauge-invariant physical integrals agree with the original Wilson law. -/
theorem integral_groupJointLaw_invariant (n : ℕ) (β : ℝ)
    (F : C(FineConfig (doubleIndex n),ℝ))
    (hF : ∀(g : Site 4 (doubleIndex (doubleIndex n)) → SU2) U,F (gaugeAct g U)=F U) :
    (∫z : CoarseConfig n × GroupField n,F (groupConfiguration n z.1 z.2) ∂groupJointLaw n β)=
      ∫U,F U ∂SU2WilsonAssembly.ScaleTwo.fineLaw (doubleIndex n) β :=by
  rw [groupJointLaw,integral_tilted_eq_ratio,integral_logGroupDensity,
    SU2WilsonAssembly.ScaleTwo.fineLaw,integral_normalizedLaw volume _ (fineDensity_pos (doubleIndex n) β)]
  change _=(∫U,(fineDensity (doubleIndex n) β*F) U)/(∫U,fineDensity (doubleIndex n) β U)
  congr 1
  simp only [logGroupDensity,Real.exp_log (groupWeight_pos n β _ _)]
  exact integral_jointGroupConfiguration_invariant n (fineDensity (doubleIndex n) β*F) (by
    intro g U
    simp only [ContinuousMap.mul_apply,fineDensity_gauge,hF])

/-- The exact normalized composite fiber before averaging over retained fields. -/
def groupConditionalLaw (n : ℕ) (β : ℝ) (c : CoarseConfig n) : Measure (GroupField n):=
  volume.tilted (fun a=>logGroupDensity n β (c,a))
instance groupConditionalLaw_probability (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    IsProbabilityMeasure (groupConditionalLaw n β c):=
  isProbabilityMeasure_tilted (IntegralKernel.integrable_continuous_fun _
    ((continuous_logGroupDensity n β).comp (continuous_const.prodMk continuous_id)).rexp)

theorem integral_groupConditionalLaw_invariant (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (F : C(FineConfig (doubleIndex n),ℝ))
    (hF : ∀(g : Site 4 (doubleIndex (doubleIndex n)) → SU2) U,F (gaugeAct g U)=F U) :
    (∫a,F (groupConfiguration n c a) ∂groupConditionalLaw n β c)=
      directProject n 2 (fineDensity (doubleIndex n) β) (fineDensity_pos (doubleIndex n) β) F c :=by
  rw [groupConditionalLaw,integral_tilted_eq_ratio]
  simp only [logGroupDensity,Real.exp_log (groupWeight_pos n β _ _),integral_groupWeight]
  have he:=integral_groupConfiguration_invariant n c (fineDensity (doubleIndex n) β*F) (by
    intro g U
    simp only [ContinuousMap.mul_apply,fineDensity_gauge,hF])
  change (∫a,(fineDensity (doubleIndex n) β*F) (groupConfiguration n c a))/_=_
  rw [he]
  rfl

lemma groupConfiguration_twoBlocks (n : ℕ) (c : CoarseConfig n) (a : GroupField n) :
    blockField (blockField (groupConfiguration n c a))=c :=by
  simp only [groupConfiguration,twoRelativeSection,twoSectionField,block_sectionField]

lemma measurePreserving_groupReplica_left (n : ℕ) (β : ℝ) :
    MeasurePreserving (fun z : CoarseConfig n × (GroupField n × GroupField n)=>(z.1,z.2.1))
      (groupReplicaLaw n β) (groupJointLaw n β):=
  measurePreserving_sharedReplica_left volume volume _ (continuous_logGroupDensity n β)
lemma measurePreserving_groupReplica_right (n : ℕ) (β : ℝ) :
    MeasurePreserving (fun z : CoarseConfig n × (GroupField n × GroupField n)=>(z.1,z.2.2))
      (groupReplicaLaw n β) (groupJointLaw n β):=
  measurePreserving_sharedReplica_right volume volume _ (continuous_logGroupDensity n β)


end Mettapedia.QuantumTheory.YangMills.SU2WilsonLargeField.TwoScale

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonLargeField.TwoScale
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonAssembly
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open SU2WilsonAssembly.ScaleTwo.FullSource
open Retained CompactTransferGap Mettapedia.ProbabilityTheory.ConditionalMoments

lemma sectionField_cotree (n : ℕ) (c : CoarseConfig n) (v : Field n) (l : CoTreeLink n) :
    sectionField n c v l.val.val=v l :=by
  change chart n (c,rawJoin n ((1,1),v)) l.val.val=v l
  rw [chart_unused,rawJoin_cotree n (1,1) v l.val l.property]

/-- Fine relative coordinates of the rooted two-step section are literally its
fine independent coordinates. -/
lemma relativeField_twoRelativeSection (n : ℕ) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) :
    relativeField (doubleIndex n) (twoRelativeSection n c v w)=w :=by
  funext l
  simp only [relativeField,twoRelativeSection,twoSectionField,gaugeFix_sectionField,
    block_sectionField,sectionField_cotree,Pi.mul_apply,mul_inv_cancel_right]

/-- The same exact identification holds for the middle independent coordinates. -/
lemma relativeField_block_twoRelativeSection (n : ℕ) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) :
    relativeField n (blockField (twoRelativeSection n c v w))=v :=by
  funext l
  simp only [twoRelativeSection,twoSectionField,block_sectionField,relativeField,
    gaugeFix_sectionField,sectionField_cotree,Pi.mul_apply,mul_inv_cancel_right]

lemma fine_logCoordinateSet_square_le (n : ℕ) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) (S : Finset (CoTreeLink (doubleIndex n))) :
    (∑l∈S,‖logChart (w l)‖^2)≤
      262144*∑p∈S.biUnion (fun l=>linkNeighborhood l.val.val),plaquetteAction p (twoRelativeSection n c v w) :=by
  simpa only [relativeField_twoRelativeSection] using
    logCoordinateSet_square_le (doubleIndex n) S (twoRelativeSection n c v w)

/-- The middle coordinate cost is paid by local original plaquettes. The
factor four is the exact two-link block's ordered four-tile comparison. -/
lemma middle_logCoordinateSet_square_le (n : ℕ) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) (S : Finset (CoTreeLink n)) :
    (∑l∈S,‖logChart (v l)‖^2)≤
      1048576*∑p∈plaquetteTileSet (S.biUnion (fun l=>linkNeighborhood l.val.val)),
        plaquetteAction p (twoRelativeSection n c v w) :=by
  have h1:=logCoordinateSet_square_le n S (blockField (twoRelativeSection n c v w))
  rw [relativeField_block_twoRelativeSection] at h1
  have h0:=sum_plaquetteAction_blockField_le (doubleIndex n)
    (S.biUnion (fun l=>linkNeighborhood l.val.val)) (twoRelativeSection n c v w)
  linarith

end Mettapedia.QuantumTheory.YangMills.SU2WilsonLargeField.TwoScale

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonLargeField.TwoScale
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration SU2WilsonAssembly
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge SU2WilsonAssembly.ScaleTwo.FullSource
open Retained CompactTransferGap Mettapedia.ProbabilityTheory.ConditionalMoments

open SU2WilsonAssembly.ScaleTwo.FullSource

/-- Original physical plaquettes that pay the two coordinate families and
second-coarse curvature. Overlaps are retained through a union. -/
def sourceFootprint (n : ℕ) (S : Finset (CoTreeLink n))
    (T : Finset (CoTreeLink (doubleIndex n))) (P : Finset (Plaquette 4 n)) :
    Finset (Plaquette 4 (doubleIndex (doubleIndex n))) :=
  (T.biUnion (fun l=>linkNeighborhood l.val.val))∪
    plaquetteTileSet (S.biUnion (fun l=>linkNeighborhood l.val.val))∪
      plaquetteTileSet (plaquetteTileSet P)

lemma card_sourceFootprint_le (n : ℕ) (S : Finset (CoTreeLink n))
    (T : Finset (CoTreeLink (doubleIndex n))) (P : Finset (Plaquette 4 n)) :
    (sourceFootprint n S T P).card≤32*S.card+8*T.card+16*P.card :=by
  have hs:=Finset.card_biUnion_le_card_mul S (fun l=>linkNeighborhood l.val.val) 8
    (fun l _=>card_linkNeighborhood_le l.val.val)
  have ht:=Finset.card_biUnion_le_card_mul T (fun l=>linkNeighborhood l.val.val) 8
    (fun l _=>card_linkNeighborhood_le l.val.val)
  have h1:=Finset.card_union_le (T.biUnion (fun l=>linkNeighborhood l.val.val))
    (plaquetteTileSet (S.biUnion (fun l=>linkNeighborhood l.val.val)))
  have h2:=Finset.card_union_le
    ((T.biUnion (fun l=>linkNeighborhood l.val.val))∪plaquetteTileSet (S.biUnion (fun l=>linkNeighborhood l.val.val)))
    (plaquetteTileSet (plaquetteTileSet P))
  rw [card_plaquetteTileSet] at h1
  rw [card_plaquetteTileSet,card_plaquetteTileSet] at h2
  unfold sourceFootprint
  omega

/-- The cost contains both logarithmic families and actual retained curvature. -/
def coordinateCurvatureCost (n : ℕ) (S : Finset (CoTreeLink n))
    (T : Finset (CoTreeLink (doubleIndex n))) (P : Finset (Plaquette 4 n))
    (z : CoarseConfig n × GroupField n) : ℝ:=
  (∑l∈S,‖logChart (z.2 (.inl l))‖^2)+(∑l∈T,‖logChart (z.2 (.inr l))‖^2)+
    ∑p∈P,plaquetteAction p z.1

lemma coordinateCurvatureCost_nonneg (n : ℕ) (S : Finset (CoTreeLink n))
    (T : Finset (CoTreeLink (doubleIndex n))) (P : Finset (Plaquette 4 n))
    (z : CoarseConfig n × GroupField n) : 0≤coordinateCurvatureCost n S T P z :=by
  unfold coordinateCurvatureCost
  have h : 0≤∑p∈P,plaquetteAction p z.1:=Finset.sum_nonneg (fun p _=>by
    rw [plaquetteAction_apply];exact (potential_bounds _).1)
  positivity

lemma measurable_coordinateCurvatureCost (n : ℕ) (S : Finset (CoTreeLink n))
    (T : Finset (CoTreeLink (doubleIndex n))) (P : Finset (Plaquette 4 n)) :
    Measurable (coordinateCurvatureCost n S T P) :=by
  apply Measurable.add
  · apply Measurable.add
    · exact Finset.measurable_sum S (fun l _=>
        ((measurable_logChart.comp ((measurable_pi_apply (Sum.inl l : SU2WilsonSmallField.TwoScale.Coordinate n)).comp measurable_snd)).norm).pow_const 2)
    · exact Finset.measurable_sum T (fun l _=>
        ((measurable_logChart.comp ((measurable_pi_apply (Sum.inr l : SU2WilsonSmallField.TwoScale.Coordinate n)).comp measurable_snd)).norm).pow_const 2)
  · exact Finset.measurable_sum P (fun p _=>(plaquetteAction p).continuous.measurable.comp measurable_fst)

lemma coordinateCurvatureCost_le (n : ℕ) (S : Finset (CoTreeLink n))
    (T : Finset (CoTreeLink (doubleIndex n))) (P : Finset (Plaquette 4 n))
    (z : CoarseConfig n × GroupField n) :
    coordinateCurvatureCost n S T P z≤((S.card:ℝ)+T.card)*Real.pi^2+2*P.card :=by
  have hs:=Finset.sum_le_sum (s:=S) (fun l _=>
    (sq_le_sq₀ (norm_nonneg _) Real.pi_pos.le).mpr (norm_logChart_lt_pi (z.2 (.inl l))).le)
  have ht:=Finset.sum_le_sum (s:=T) (fun l _=>
    (sq_le_sq₀ (norm_nonneg _) Real.pi_pos.le).mpr (norm_logChart_lt_pi (z.2 (.inr l))).le)
  have hp:=Finset.sum_le_sum (s:=P) (fun p _=>show plaquetteAction p z.1≤2 by
    rw [plaquetteAction_apply];exact (potential_bounds _).2)
  simp only [Finset.sum_const,nsmul_eq_mul] at hs ht hp
  unfold coordinateCurvatureCost
  nlinarith only [hs,ht,hp]

/-- The local physical energy pays all three costs simultaneously. -/
theorem coordinateCurvatureCost_le_source (n : ℕ) (S : Finset (CoTreeLink n))
    (T : Finset (CoTreeLink (doubleIndex n))) (P : Finset (Plaquette 4 n))
    (z : CoarseConfig n × GroupField n) :
    coordinateCurvatureCost n S T P z≤4194304*
      ∑p∈sourceFootprint n S T P,plaquetteAction p (groupConfiguration n z.1 z.2) :=by
  let U:=groupConfiguration n z.1 z.2
  have hp (p : Plaquette 4 (doubleIndex (doubleIndex n))) : 0≤plaquetteAction p U:=by
    rw [plaquetteAction_apply];exact (potential_bounds _).1
  have hsum (A : Finset (Plaquette 4 (doubleIndex (doubleIndex n))))
      (hA : A⊆sourceFootprint n S T P) :
      (∑p∈A,plaquetteAction p U)≤∑p∈sourceFootprint n S T P,plaquetteAction p U:=
    Finset.sum_le_sum_of_subset_of_nonneg hA (fun p _ _=>hp p)
  have ht:=fine_logCoordinateSet_square_le n z.1 (fun l=>z.2 (.inl l)) (fun l=>z.2 (.inr l)) T
  have hs:=middle_logCoordinateSet_square_le n z.1 (fun l=>z.2 (.inl l)) (fun l=>z.2 (.inr l)) S
  have hc:=sum_plaquetteAction_twoBlocks_le n P U
  have he : blockField (blockField U)=z.1:=groupConfiguration_twoBlocks n z.1 z.2
  rw [he] at hc
  have hst:=hsum _ (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
  have hss:=hsum _ (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
  have hsc:=hsum _ Finset.subset_union_right
  have hN : 0≤∑p∈sourceFootprint n S T P,plaquetteAction p U:=Finset.sum_nonneg (fun p _=>hp p)
  change (∑l∈S,‖logChart (z.2 (.inl l))‖^2)+(∑l∈T,‖logChart (z.2 (.inr l))‖^2)+
    (∑p∈P,plaquetteAction p z.1)≤4194304*∑p∈sourceFootprint n S T P,plaquetteAction p U
  change (∑l∈T,‖logChart (z.2 (.inr l))‖^2)≤262144*∑p∈_,plaquetteAction p U at ht
  change (∑l∈S,‖logChart (z.2 (.inl l))‖^2)≤1048576*∑p∈_,plaquetteAction p U at hs
  nlinarith only [ht,hs,hc,hst,hss,hsc,hN]

def jointCostSourceScale : ℝ:=jointSourceScale/4194304
lemma jointCostSourceScale_pos : 0<jointCostSourceScale:=div_pos jointSourceScale_pos (by norm_num)

lemma integrable_exp_coordinateCurvatureCost (n : ℕ) (β : ℝ) {t : ℝ} (ht : 0≤t)
    (S : Finset (CoTreeLink n)) (T : Finset (CoTreeLink (doubleIndex n))) (P : Finset (Plaquette 4 n)) :
    Integrable (fun z=>Real.exp (t*coordinateCurvatureCost n S T P z)) (groupJointLaw n β) :=by
  apply (MemLp.of_bound (p:=1) ((measurable_coordinateCurvatureCost n S T P).const_mul t).exp.aestronglyMeasurable
    (Real.exp (t*(((S.card:ℝ)+T.card)*Real.pi^2+2*P.card))) (ae_of_all _ ?_)).integrable le_rfl
  intro z
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (coordinateCurvatureCost_le n S T P z) ht)

/-- An actual joint-law source, uniform in volume and all selected supports. -/
theorem joint_coordinateCurvature_source_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (S : Finset (CoTreeLink n)) (T : Finset (CoTreeLink (doubleIndex n))) (P : Finset (Plaquette 4 n)) :
    (∫z,Real.exp (jointCostSourceScale*β*coordinateCurvatureCost n S T P z) ∂groupJointLaw n β)≤
      Real.exp ((32*(S.card:ℝ)+8*T.card+16*P.card)*Periodic.partitionCost) :=by
  let Q:=sourceFootprint n S T P
  let F : C(FineConfig (doubleIndex n),ℝ):=
    ⟨fun U=>Real.exp (jointSourceScale*β*∑p∈Q,plaquetteAction p U),by fun_prop⟩
  have hF : ∀(g : Site 4 (doubleIndex (doubleIndex n)) → SU2) U,F (gaugeAct g U)=F U:=by
    intro g U
    dsimp only [F,ContinuousMap.coe_mk]
    simp_rw [plaquetteAction_gauge]
  have hcont : Continuous (fun z : CoarseConfig n × GroupField n=>F (groupConfiguration n z.1 z.2)):=
    F.continuous.comp (continuous_groupConfiguration n)
  have hi:=IntegralKernel.integrable_continuous_fun (groupJointLaw n β) hcont
  have hm:=integral_mono (integrable_exp_coordinateCurvatureCost n β
      (show 0≤jointCostSourceScale*β by positivity [jointCostSourceScale_pos]) S T P) hi (fun z=>by
    apply Real.exp_le_exp.mpr
    have h:=mul_le_mul_of_nonneg_left (coordinateCurvatureCost_le_source n S T P z)
      (show 0≤jointCostSourceScale*β by positivity [jointCostSourceScale_pos])
    exact h.trans_eq (by unfold jointCostSourceScale;ring))
  rw [integral_groupJointLaw_invariant n β F hF] at hm
  apply hm.trans ((plaquette_set_source_le (doubleIndex n) hβ Q).trans _)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ Periodic.partitionCost_pos.le
  exact_mod_cast card_sourceFootprint_le n S T P

/-- Exact replica marginals pay the joint cost without independence after
coarse averaging. Each cost includes the same retained curvature. -/
theorem replica_coordinateCurvature_source_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (S : Finset (CoTreeLink n)) (T : Finset (CoTreeLink (doubleIndex n))) (P : Finset (Plaquette 4 n)) :
    (∫z : CoarseConfig n × (GroupField n × GroupField n),
      Real.exp ((jointCostSourceScale/2)*β*(coordinateCurvatureCost n S T P (z.1,z.2.1)+
        coordinateCurvatureCost n S T P (z.1,z.2.2))) ∂groupReplicaLaw n β)≤
      Real.exp ((32*(S.card:ℝ)+8*T.card+16*P.card)*Periodic.partitionCost) :=by
  let F (z : CoarseConfig n × GroupField n):=(jointCostSourceScale/2)*β*coordinateCurvatureCost n S T P z
  have hF : Measurable F:=(measurable_coordinateCurvatureCost n S T P).const_mul _
  have he (z : CoarseConfig n × GroupField n) : 2*F z=jointCostSourceScale*β*coordinateCurvatureCost n S T P z:=by
    dsimp only [F];ring
  have hi : Integrable (fun z=>Real.exp (2*F z)) (groupJointLaw n β):=by
    simp_rw [he]
    exact integrable_exp_coordinateCurvatureCost n β (by positivity [jointCostSourceScale_pos]) S T P
  have h:=integral_exp_pair_le_of_marginals (groupReplicaLaw n β) (groupJointLaw n β) (groupJointLaw n β)
    _ _ (measurePreserving_groupReplica_left n β) (measurePreserving_groupReplica_right n β) F F hF hF hi hi
  have he' (z : CoarseConfig n × (GroupField n × GroupField n)) :
      F (z.1,z.2.1)+F (z.1,z.2.2)=(jointCostSourceScale/2)*β*
        (coordinateCurvatureCost n S T P (z.1,z.2.1)+coordinateCurvatureCost n S T P (z.1,z.2.2)):=by
    dsimp only [F];ring
  simp_rw [he,he'] at h
  have hb:=joint_coordinateCurvature_source_le n hβ S T P
  linarith


end Mettapedia.QuantumTheory.YangMills.SU2WilsonLargeField.TwoScale
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonLargeField.TwoScale
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge WilsonMaxwellBlock SU2WilsonBlockPilot
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge

def secondCoarsePlaquetteLabel {n : ℕ} (p : Plaquette 4 (doubleIndex (doubleIndex n))) : Plaquette 4 n:=
  Retained.coarsePlaquetteLabel (Retained.coarsePlaquetteLabel p)

/-- The periodic two-level label has at most 256 parity preimages. -/
lemma card_secondCoarsePlaquetteLabel_image (n : ℕ)
    (T : Finset (Plaquette 4 (doubleIndex (doubleIndex n)))) :
    T.card≤256*(T.image secondCoarsePlaquetteLabel).card :=by
  have h0:=Retained.card_coarsePlaquetteLabel_image (doubleIndex n) T
  have h1:=Retained.card_coarsePlaquetteLabel_image n (T.image Retained.coarsePlaquetteLabel)
  rw [Finset.image_image] at h1
  change (T.image Retained.coarsePlaquetteLabel).card≤16*(T.image secondCoarsePlaquetteLabel).card at h1
  omega

end Mettapedia.QuantumTheory.YangMills.SU2WilsonLargeField.TwoScale

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonLargeField.TwoScale
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAssembly SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge SU2WilsonAssembly.ScaleTwo.FullSource
open CompactTransferGap WilsonBlockElimination Mettapedia.ProbabilityTheory.ConditionalMoments

open Mettapedia.ProbabilityTheory.LogConcave WilsonPinnedIntegral
open SU2WilsonSmallField.TwoScale
local instance (n : ℕ) : Fintype (Coordinate n) :=
  ⟨Finset.univ.disjSum Finset.univ,by rintro (i|i) <;> simp⟩

lemma groupWeight_exp (n : ℕ) (β : ℝ) (c : CoarseConfig n) (A : Coordinate n → Vector) :
    groupWeight n β c (fun l=>expChart (A l))=
      Real.exp (-β*SU2WilsonSmallField.TwoScale.action n c 1 1 (coordinatePair n A)) :=by
  have he : configuration n c 1 1 (coordinatePair n A)=groupConfiguration n c (fun l=>expChart (A l)):=by
    unfold configuration groupConfiguration
    congr 1 <;> funext l <;> simp only [SU2WilsonSmallField.RelativeBackground.translatedField,
      coordinatePair_fst,coordinatePair_snd,Pi.one_apply,mul_one]
  change fineDensity (doubleIndex n) β (groupConfiguration n c (fun l=>expChart (A l)))=_
  rw [SU2WilsonSmallField.TwoScale.action,he,←log_fineDensity_totalAction,Real.exp_log (fineDensity_pos _ _ _)]

def frozenGroupWeight (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (s : Finset (Coordinate n)) (b : GroupField n) : C(s → SU2,ℝ):=
  ⟨fun a=>groupWeight n β c (Function.updateFinset b s a),
    (groupWeight n β c).continuous.comp (continuous_updateFinset b s)⟩
lemma frozenGroupWeight_pos (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (s : Finset (Coordinate n)) (b : GroupField n) (a : s → SU2) :
    0<frozenGroupWeight n β c s b a:=groupWeight_pos n β c _

/-- Exact conditional Haar identification for the composite chart. The held
Jacobian is an explicit constant and cancels only after normalization. -/
theorem measurePreserving_frozenLaw (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r≤Real.pi) (c : CoarseConfig n)
    (s : Finset (Coordinate n)) (b : Coordinate n → Vector) (hb : ∀l∉s,‖b l‖<Real.pi) :
    MeasurePreserving (fun A : s → Vector => fun l => expChart (A l))
      (SU2WilsonSmallField.TwoScale.frozenLaw n β r c 1 1 s b)
      (normalizedLaw (Measure.pi (fun _ : s => smallHaar r))
        (frozenGroupWeight n β c s (fun l=>expChart (b l)))) := by
  have := smallHaar_probability hr hrπ
  have hm := measurePreserving_pi (fun _ : s => ProbabilityTheory.cond logHaar (Metric.ball (0:Vector) r))
    (fun _ : s => smallHaar r) (fun _ => measurePreserving_smallHaar hrπ)
  let W := frozenGroupWeight n β c s (fun l=>expChart (b l))
  have hw := frozenGroupWeight_pos n β c s (fun l=>expChart (b l))
  have h := measurePreserving_tilted_measurable hm (fun u => Real.log (W u)) W.continuous.measurable.log
  rw [pi_cond_logHaar_ball_eq hr hrπ] at h
  have hj : Continuous (productJacobian (ι := s)) := by unfold productJacobian;fun_prop
  have hp : ∀ᵐA ∂volume.restrict (Metric.ball (0:s→Vector) r),0<productJacobian A := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
    apply productJacobian_pos
    intro l hl
    have hn : ‖A‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hA
    simpa only [Metric.mem_ball,dist_zero_right] using ((norm_le_pi_norm A l).trans_lt hn).trans_le hrπ
  have hi : Integrable (fun A : s → Vector => Real.exp (Real.log (productJacobian A)))
      (volume.restrict (Metric.ball 0 r)) :=
    ((hj.continuousOn.integrableOn_compact (isCompact_closedBall (0:s→Vector) r)).mono_set
      Metric.ball_subset_closedBall).congr (hp.mono (fun A hA => (Real.exp_log hA).symm))
  rw [tilted_tilted hi] at h
  have he : (volume.restrict (Metric.ball (0:s→Vector) r)).tilted
      ((fun A => Real.log (productJacobian A))+(fun u => Real.log (W u)) ∘ (fun A l => expChart (A l)))=
      SU2WilsonSmallField.TwoScale.frozenLaw n β r c 1 1 s b := by
    rw [SU2WilsonSmallField.TwoScale.frozenLaw,←tilted_add_const _
      (fun A => -hamiltonian n β c 1 1 (coordinatePair n (freezeCoordinates s b A)))
      (-(∑l : {l : Coordinate n // l∉s},Real.log (haarJacobian (b l))))]
    apply tilted_congr
    filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
    have ha : ∀l : s,‖A l‖<Real.pi := by
      intro l
      have hn : ‖A‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hA
      exact ((norm_le_pi_norm A l).trans_lt hn).trans_le hrπ
    have hall : ∀l,‖freezeCoordinates s b A l‖<Real.pi:=by
      intro l
      by_cases hl : l∈s
      · simpa only [freezeCoordinates_apply,dite_eq_left hl] using ha ⟨l,hl⟩
      · simpa only [freezeCoordinates_apply,dite_eq_right hl] using hb l hl
    have hW : W (fun l=>expChart (A l))=
        Real.exp (-β*SU2WilsonSmallField.TwoScale.action n c 1 1 (coordinatePair n (freezeCoordinates s b A))) :=by
      change groupWeight n β c (Function.updateFinset (fun l=>expChart (b l)) s (fun l=>expChart (A l)))=_
      rw [show Function.updateFinset (fun l=>expChart (b l)) s (fun l=>expChart (A l))=
        (fun l=>expChart (freezeCoordinates s b A l)) by
          funext l
          by_cases hl : l∈s <;> simp only [Function.updateFinset,freezeCoordinates_apply,hl,↓reduceDIte]]
      exact groupWeight_exp n β c _
    have hH:=coordinateHamiltonian_eq n β c 1 1 (freezeCoordinates s b A) hall
    change hamiltonian n β c 1 1 (coordinatePair n (freezeCoordinates s b A))=_ at hH
    simp only [Pi.add_apply,Function.comp_apply,hW,Real.log_exp,hH,
      SU2WilsonSmallField.log_productJacobian_freeze s b hb A ha]
    ring
  rw [he] at h
  rw [normalizedLaw_eq_tilted_log _ _ hw]
  exact h


end Mettapedia.QuantumTheory.YangMills.SU2WilsonLargeField.TwoScale

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonLargeField.TwoScale
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAssembly SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge SU2WilsonAssembly.ScaleTwo.FullSource
open CompactTransferGap WilsonBlockElimination Mettapedia.ProbabilityTheory.ConditionalMoments
open _root_.ProbabilityTheory
open SU2WilsonSmallField.TwoScale
local instance (n : ℕ) : Fintype (Coordinate n) :=
  ⟨Finset.univ.disjSum Finset.univ,by rintro (i|i) <;> simp⟩

abbrev ReplicaSpace (n : ℕ):=CoarseConfig n × (GroupField n × GroupField n)

def replicaCost (n : ℕ) (S : Finset (CoTreeLink n))
    (T : Finset (CoTreeLink (doubleIndex n))) (P : Finset (Plaquette 4 n)) (z : ReplicaSpace n) : ℝ:=
  coordinateCurvatureCost n S T P (z.1,z.2.1)+coordinateCurvatureCost n S T P (z.1,z.2.2)

lemma measurable_replicaCost (n : ℕ) (S : Finset (CoTreeLink n))
    (T : Finset (CoTreeLink (doubleIndex n))) (P : Finset (Plaquette 4 n)) :
    Measurable (replicaCost n S T P):=
  ((measurable_coordinateCurvatureCost n S T P).comp (measurable_fst.prodMk measurable_snd.fst)).add
    ((measurable_coordinateCurvatureCost n S T P).comp (measurable_fst.prodMk measurable_snd.snd))

lemma integrable_exp_replicaCost (n : ℕ) {β : ℝ} (hβ : 0≤β)
    (S : Finset (CoTreeLink n)) (T : Finset (CoTreeLink (doubleIndex n))) (P : Finset (Plaquette 4 n)) :
    Integrable (fun z=>Real.exp ((jointCostSourceScale/2)*β*replicaCost n S T P z)) (groupReplicaLaw n β) :=by
  let F:=fun z=> (jointCostSourceScale/2)*β*coordinateCurvatureCost n S T P z
  have he (z : CoarseConfig n × GroupField n) : 2*F z=jointCostSourceScale*β*coordinateCurvatureCost n S T P z:=by
    dsimp only [F];ring
  have hi : Integrable (fun z=>Real.exp (2*F z)) (groupJointLaw n β):=by
    simp_rw [he]
    exact integrable_exp_coordinateCurvatureCost n β (by positivity [jointCostSourceScale_pos]) S T P
  have hF : Measurable F:=(measurable_coordinateCurvatureCost n S T P).const_mul _
  have ha:=measurePreserving_groupReplica_left n β
  have hb:=measurePreserving_groupReplica_right n β
  have hh:=integrable_exp_add_of_exp_double (groupReplicaLaw n β)
    (fun z=>F (z.1,z.2.1)) (fun z=>F (z.1,z.2.2)) (hF.comp ha.measurable) (hF.comp hb.measurable)
    (ha.integrable_comp_of_integrable hi) (hb.integrable_comp_of_integrable hi)
  convert! hh using 1
  funext z
  congr 1
  dsimp only [F,replicaCost]
  ring

/-- The tail retains all coordinate and retained-curvature costs in the exact
shared-background law. No coarse-field supremum is inserted. -/
theorem replica_cost_tail_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (S : Finset (CoTreeLink n)) (T : Finset (CoTreeLink (doubleIndex n))) (P : Finset (Plaquette 4 n))
    (A : ℝ) :
    (groupReplicaLaw n β).real {z | A≤β*replicaCost n S T P z}≤
      Real.exp ((32*(S.card:ℝ)+8*T.card+16*P.card)*Periodic.partitionCost-(jointCostSourceScale/2)*A) :=by
  let F:=fun z=>β*replicaCost n S T P z
  have hi : Integrable (fun z=>Real.exp ((jointCostSourceScale/2)*F z)) (groupReplicaLaw n β):=by
    simpa only [F,mul_assoc] using integrable_exp_replicaCost n hβ.le S T P
  have h:=measure_ge_le_exp_mul_mgf A (by positivity [jointCostSourceScale_pos] : 0≤jointCostSourceScale/2) hi
  apply h.trans
  unfold mgf
  have hb:=replica_coordinateCurvature_source_le n hβ S T P
  change (∫z,Real.exp ((jointCostSourceScale/2)*β*replicaCost n S T P z) ∂groupReplicaLaw n β)≤_ at hb
  dsimp only [F]
  simp only [←mul_assoc]
  apply (mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)).trans_eq
  rw [←Real.exp_add]
  congr 1
  ring

def coordinateThreshold (ρ : ℝ) : ℝ:=(32*Periodic.partitionCost+ρ)/(jointCostSourceScale/2)
def curvatureThreshold (ρ : ℝ) : ℝ:=(16*Periodic.partitionCost+ρ)/jointCostSourceScale
lemma coordinateThreshold_pos {ρ : ℝ} (hρ : 0<ρ) : 0<coordinateThreshold ρ:=by
  unfold coordinateThreshold
  positivity [Periodic.partitionCost_pos,jointCostSourceScale_pos]
lemma curvatureThreshold_pos {ρ : ℝ} (hρ : 0<ρ) : 0<curvatureThreshold ρ:=by
  unfold curvatureThreshold
  positivity [Periodic.partitionCost_pos,jointCostSourceScale_pos]

def replicaSquare (n : ℕ) (l : Coordinate n) (z : ReplicaSpace n) : ℝ:=
  ‖logChart (z.2.1 l)‖^2+‖logChart (z.2.2 l)‖^2
lemma measurable_replicaSquare (n : ℕ) (l : Coordinate n) : Measurable (replicaSquare n l):=
  (((measurable_logChart.comp ((measurable_pi_apply l).comp measurable_snd.fst)).norm).pow_const 2).add
    (((measurable_logChart.comp ((measurable_pi_apply l).comp measurable_snd.snd)).norm).pow_const 2)

/-- Arbitrary requested per-witness decay is paid at an explicit thermal
threshold chosen before volume, coupling and witness sets. -/
theorem replica_mixed_bad_le_exp (ρ : ℝ) (n : ℕ) {β : ℝ} (hβ : 0<β)
    (S : Finset (CoTreeLink n)) (T : Finset (CoTreeLink (doubleIndex n))) (P : Finset (Plaquette 4 n)) :
    (groupReplicaLaw n β).real {z | (∀l∈S,coordinateThreshold ρ≤β*replicaSquare n (.inl l) z) ∧
      (∀l∈T,coordinateThreshold ρ≤β*replicaSquare n (.inr l) z) ∧
      (∀p∈P,curvatureThreshold ρ≤β*plaquetteAction p z.1)}≤
      Real.exp (-ρ*((S.card:ℝ)+T.card+P.card)) :=by
  let A:=coordinateThreshold ρ*((S.card:ℝ)+T.card)+2*curvatureThreshold ρ*P.card
  have hsub : {z : ReplicaSpace n | (∀l∈S,coordinateThreshold ρ≤β*replicaSquare n (.inl l) z) ∧
      (∀l∈T,coordinateThreshold ρ≤β*replicaSquare n (.inr l) z) ∧
      (∀p∈P,curvatureThreshold ρ≤β*plaquetteAction p z.1)}⊆{z | A≤β*replicaCost n S T P z}:=by
    intro z hz
    have hs:=Finset.sum_le_sum (s:=S) (fun l hl=>hz.1 l hl)
    have ht:=Finset.sum_le_sum (s:=T) (fun l hl=>hz.2.1 l hl)
    have hp:=Finset.sum_le_sum (s:=P) (fun l hl=>hz.2.2 l hl)
    simp only [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at hs ht hp
    have he : replicaCost n S T P z=(∑l∈S,replicaSquare n (.inl l) z)+
        (∑l∈T,replicaSquare n (.inr l) z)+2*∑p∈P,plaquetteAction p z.1:=by
      simp only [replicaCost,coordinateCurvatureCost,replicaSquare,Finset.sum_add_distrib]
      ring
    change A≤β*replicaCost n S T P z
    rw [he]
    dsimp only [A]
    nlinarith only [hs,ht,hp]
  apply (measureReal_mono (μ:=groupReplicaLaw n β) hsub).trans ((replica_cost_tail_le n hβ S T P A).trans _)
  apply Real.exp_le_exp.mpr
  have hc : (jointCostSourceScale/2)*coordinateThreshold ρ=32*Periodic.partitionCost+ρ:=by
    unfold coordinateThreshold
    field_simp [jointCostSourceScale_pos.ne']
  have hp : jointCostSourceScale*curvatureThreshold ρ=16*Periodic.partitionCost+ρ:=by
    unfold curvatureThreshold
    field_simp [jointCostSourceScale_pos.ne']
  have he : (jointCostSourceScale/2)*A=(32*Periodic.partitionCost+ρ)*((S.card:ℝ)+T.card)+
      (16*Periodic.partitionCost+ρ)*P.card:=by
    dsimp only [A]
    rw [mul_add]
    calc
      _ = ((jointCostSourceScale/2)*coordinateThreshold ρ)*((S.card:ℝ)+T.card)+
        (jointCostSourceScale*curvatureThreshold ρ)*P.card:=by ring
      _ = _:=by rw [hc,hp]
  rw [he]
  have :=Periodic.partitionCost_pos
  have ht : 0≤(T.card:ℝ):=Nat.cast_nonneg _
  nlinarith

/-- The mark is the difference product of actual original plaquette energies. -/
def jointPlaquette (n : ℕ) (β : ℝ) (p : Plaquette 4 (doubleIndex (doubleIndex n))) : C(CoarseConfig n × GroupField n,ℝ):=
  ⟨fun z=>β*plaquetteAction p (groupConfiguration n z.1 z.2),
    continuous_const.mul ((plaquetteAction p).continuous.comp (continuous_groupConfiguration n))⟩

def replicaPlaquetteMark (n : ℕ) (β : ℝ) (p q : Plaquette 4 (doubleIndex (doubleIndex n))) : C(ReplicaSpace n,ℝ):=
  ⟨fun z=>(jointPlaquette n β p (z.1,z.2.1)-jointPlaquette n β p (z.1,z.2.2))*
    (jointPlaquette n β q (z.1,z.2.1)-jointPlaquette n β q (z.1,z.2.2)),by fun_prop⟩

theorem jointPlaquette_moment_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (p : Plaquette 4 (doubleIndex (doubleIndex n))) (k : ℕ) :
    (∫z,(jointPlaquette n β p z)^k ∂groupJointLaw n β)≤
      (k.factorial:ℝ)*Real.exp Periodic.partitionCost/jointSourceScale^k :=by
  let F : C(FineConfig (doubleIndex n),ℝ):=⟨fun U=>(β*plaquetteAction p U)^k,by fun_prop⟩
  have he:=integral_groupJointLaw_invariant n β F (by
    intro g U;change (β*plaquetteAction p (gaugeAct g U))^k=_;rw [plaquetteAction_gauge];rfl)
  change (∫z,F (groupConfiguration n z.1 z.2) ∂groupJointLaw n β)≤_
  rw [he]
  exact fine_plaquette_moment_le (doubleIndex n) hβ p k

theorem replicaPlaquetteMark_second_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (p q : Plaquette 4 (doubleIndex (doubleIndex n))) :
    (∫z,(replicaPlaquetteMark n β p q z)^2 ∂groupReplicaLaw n β)≤Retained.replicaMarkBudget^2 :=by
  have hi (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
      Integrable (fun z=>(jointPlaquette n β p z)^4) (groupJointLaw n β):=
    IntegralKernel.integrable_continuous_fun _ ((jointPlaquette n β p)^4).continuous
  have h:=replica_product_second_moment_le_of_marginals (groupReplicaLaw n β) (groupJointLaw n β)
    _ _ (measurePreserving_groupReplica_left n β) (measurePreserving_groupReplica_right n β)
    (jointPlaquette n β p) (jointPlaquette n β q) (hi p) (hi q)
    (IntegralKernel.integrable_continuous_fun _ ((replicaPlaquetteMark n β p q)^2).continuous)
    (jointPlaquette_moment_le n hβ p 4) (jointPlaquette_moment_le n hβ q 4)
  apply h.trans_eq
  norm_num only [Nat.factorial]
  unfold Retained.replicaMarkBudget
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  ring



/-- Physical marks pay the square-root tail cost under the actual shared law. -/
theorem replica_marked_mixed_bad_le (ρ : ℝ) (n : ℕ) {β : ℝ} (hβ : 0<β)
    (p q : Plaquette 4 (doubleIndex (doubleIndex n)))
    (S : Finset (CoTreeLink n)) (T : Finset (CoTreeLink (doubleIndex n))) (P : Finset (Plaquette 4 n)) :
    ((groupReplicaLaw n β).withDensity (fun z=>ENNReal.ofReal |replicaPlaquetteMark n β p q z|)).real
      {z | (∀l∈S,coordinateThreshold ρ≤β*replicaSquare n (.inl l) z) ∧
        (∀l∈T,coordinateThreshold ρ≤β*replicaSquare n (.inr l) z) ∧
        (∀p∈P,curvatureThreshold ρ≤β*plaquetteAction p z.1)}≤
      Retained.replicaMarkBudget*Real.exp (-(ρ/2)*((S.card:ℝ)+T.card+P.card)) :=by
  have hm : MeasurableSet {z : ReplicaSpace n | (∀l∈S,coordinateThreshold ρ≤β*replicaSquare n (.inl l) z) ∧
      (∀l∈T,coordinateThreshold ρ≤β*replicaSquare n (.inr l) z) ∧
      (∀p∈P,curvatureThreshold ρ≤β*plaquetteAction p z.1)}:=by
    have hs:=S.measurableSet_biInter (fun l _=>measurableSet_le (measurable_const (a:=coordinateThreshold ρ))
      ((measurable_replicaSquare n (.inl l)).const_mul β))
    have ht:=T.measurableSet_biInter (fun l _=>measurableSet_le (measurable_const (a:=coordinateThreshold ρ))
      ((measurable_replicaSquare n (.inr l)).const_mul β))
    have hv (p : Plaquette 4 n) : Measurable (fun z : ReplicaSpace n=>β*plaquetteAction p z.1):=by fun_prop
    have hp:=P.measurableSet_biInter (fun p _=>measurableSet_le (measurable_const (a:=curvatureThreshold ρ)) (hv p))
    simpa only [←Set.ofPred_forall,←Set.ofPred_and] using hs.inter (ht.inter hp)
  have hF : MemLp (replicaPlaquetteMark n β p q) 2 (groupReplicaLaw n β):=
    MemLp.of_bound (replicaPlaquetteMark n β p q).continuous.measurable.aestronglyMeasurable
      ‖replicaPlaquetteMark n β p q‖ (ae_of_all _ (replicaPlaquetteMark n β p q).norm_coe_le_norm)
  apply abs_marked_measure_tail_le _ hF Retained.replicaMarkBudget_pos.le (Real.exp_pos _).le
    (replicaPlaquetteMark_second_le n hβ p q) _ hm
  apply (replica_mixed_bad_le_exp ρ n hβ S T P).trans_eq
  rw [←Real.exp_nat_mul]
  congr 1
  ring

lemma ae_groupJoint_inverse (n : ℕ) (β : ℝ) :
    ∀ᵐz ∂groupJointLaw n β,∀l : Coordinate n,expChart (logChart (z.2 l))=z.2 l :=by
  have hp := (measurePreserving_snd (μ:=(volume : Measure (CoarseConfig n)))
    (ν:=(volume : Measure (GroupField n)))).quasiMeasurePreserving.ae (ae_pi_expChart_logChart (ι:=Coordinate n))
  have ht := (tilted_absolutelyContinuous (volume.prod volume) (logGroupDensity n β)).ae_le hp
  filter_upwards [ht] with z hz
  exact fun l=>congrFun hz l

lemma ae_groupReplica_inverse (n : ℕ) (β : ℝ) :
    ∀ᵐz ∂groupReplicaLaw n β,∀l : Coordinate n,
      expChart (logChart (z.2.1 l))=z.2.1 l ∧ expChart (logChart (z.2.2 l))=z.2.2 l :=by
  filter_upwards [(measurePreserving_groupReplica_left n β).quasiMeasurePreserving.ae (ae_groupJoint_inverse n β),
    (measurePreserving_groupReplica_right n β).quasiMeasurePreserving.ae (ae_groupJoint_inverse n β)] with z h1 h2
  exact fun l=>⟨h1 l,h2 l⟩

def replicaBad (n : ℕ) (r : ℝ) (z : ReplicaSpace n) : Finset (Coordinate n):=
  Finset.univ.filter (fun l=>¬(z.2.1 l∈chartBall r ∧ z.2.2 l∈chartBall r))

lemma replicaBad_square_le (n : ℕ) {r : ℝ} (hr : 0<r) (z : ReplicaSpace n)
    (l : Coordinate n) (hl : l∈replicaBad n r z)
    (hi : expChart (logChart (z.2.1 l))=z.2.1 l ∧ expChart (logChart (z.2.2 l))=z.2.2 l) :
    r^2≤replicaSquare n l z :=by
  have hn (u : SU2) (hu : u∉chartBall r) (hu' : expChart (logChart u)=u) : r≤‖logChart u‖ :=by
    by_contra h
    exact hu ⟨logChart u,by simpa only [Metric.mem_ball,dist_zero_right] using lt_of_not_ge h,hu'⟩
  have hb:=(Finset.mem_filter.mp hl).2
  by_cases h1 : z.2.1 l∈chartBall r
  · have h2 : z.2.2 l∉chartBall r:=fun h=>hb ⟨h1,h⟩
    have hsq:=(sq_le_sq₀ hr.le (norm_nonneg _)).mpr (hn _ h2 hi.2)
    dsimp only [replicaSquare]
    nlinarith [sq_nonneg ‖logChart (z.2.1 l)‖]
  · have hsq:=(sq_le_sq₀ hr.le (norm_nonneg _)).mpr (hn _ h1 hi.1)
    dsimp only [replicaSquare]
    nlinarith [sq_nonneg ‖logChart (z.2.2 l)‖]

/-- The true two-family chart mask has the paid simultaneous tail. The chart
inverse is required only almost everywhere under the exact replica law. -/
theorem replicaBad_tail_le (n : ℕ) {β ρ r : ℝ} (hβ : 0<β) (hr : 0<r)
    (hthermal : coordinateThreshold ρ≤β*r^2)
    (S : Finset (CoTreeLink n)) (T : Finset (CoTreeLink (doubleIndex n))) (P : Finset (Plaquette 4 n)) :
    (groupReplicaLaw n β).real {z | (∀l∈S,Sum.inl l∈replicaBad n r z) ∧
      (∀l∈T,Sum.inr l∈replicaBad n r z) ∧ (∀p∈P,curvatureThreshold ρ≤β*plaquetteAction p z.1)}≤
      Real.exp (-ρ*((S.card:ℝ)+T.card+P.card)) :=by
  apply le_trans ?_ (replica_mixed_bad_le_exp ρ n hβ S T P)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_groupReplica_inverse n β] with z hz
  intro he
  refine ⟨?_,?_,he.2.2⟩
  · intro l hl
    exact hthermal.trans (mul_le_mul_of_nonneg_left (replicaBad_square_le n hr z (.inl l) (he.1 l hl) (hz _)) hβ.le)
  · intro l hl
    exact hthermal.trans (mul_le_mul_of_nonneg_left (replicaBad_square_le n hr z (.inr l) (he.2.1 l hl) (hz _)) hβ.le)



end Mettapedia.QuantumTheory.YangMills.SU2WilsonLargeField.TwoScale

/-! ## Protected two-scale integration and spatial counting -/

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonLargeField.TwoScale
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonBlockPilot SU2WilsonCoordinates WilsonPatchGeometry
open SU2WilsonAssembly SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open CompactTransferGap WilsonBlockElimination WilsonPinnedIntegral WilsonLocalResponse
open Mettapedia.ProbabilityTheory.ConditionalMoments Mettapedia.ProbabilityTheory.FiniteWitnesses
open SU2WilsonSmallField.TwoScale
open SU2WilsonSmallField.Spatial (compactZero)
local instance (n : ℕ) : Fintype (Coordinate n) :=
  ⟨Finset.univ.disjSum Finset.univ,by rintro (i|i) <;> simp⟩

open Mettapedia.ProbabilityTheory.LogConcave
open SU2WilsonSmallField (log_productJacobian_freeze_finset)
open SU2WilsonSmallField.Spatial (haarReferenceLogRatio)
open Retained (pairGood measurableSet_pairGood cond_pairGood pairGood_probability pairBad_probability)

/-- Original physical plaquettes in the ordered composite group chart. -/
def groupPlaquette (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (p : Plaquette 4 (doubleIndex (doubleIndex n))) : C(GroupField n,ℝ):=
  ⟨fun a=>β*plaquetteAction p (groupConfiguration n c a),by
    have hp : Continuous (fun a : GroupField n=>(c,a)):=continuous_const.prodMk continuous_id
    have hg:=(continuous_groupConfiguration n).comp hp
    exact continuous_const.mul ((plaquetteAction p).continuous.comp hg)⟩

lemma groupPlaquette_local (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
    DependsOn (coordinateSupport n p) (groupPlaquette n β c p) :=by
  intro a b hab
  have he (i : Fin 4) : groupConfiguration n c a (linkAt p i)=groupConfiguration n c b (linkAt p i):=by
    have hf:=sectionField_congr_at (doubleIndex n) 1 (fun l=>a (.inr l)) (fun l=>b (.inr l)) (linkAt p i) (by
      intro j hj
      apply hab (.inr j)
      simp only [coordinateSupport,Finset.mem_filter,Finset.mem_univ,true_and]
      rw [hj]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    have hm:=sectionField_congr_at n 1 (fun l=>a (.inl l)) (fun l=>b (.inl l))
      (WilsonMaxwellBlock.lowerSite (linkAt p i).1,(linkAt p i).2) (by
        intro j hj
        apply hab (.inl j)
        simp only [coordinateSupport,Finset.mem_filter,Finset.mem_univ,true_and]
        rw [hj]
        exact lower_linkAt_mem_support p i)
    simp only [groupConfiguration,twoRelativeSection_eq_ordered,Pi.mul_apply,hf,referenceLift]
    split_ifs <;> simp only [hm]
  change β*plaquetteAction p (groupConfiguration n c a)=β*plaquetteAction p (groupConfiguration n c b)
  simp only [plaquetteAction_apply]
  rw [show (fun i=>groupConfiguration n c a (linkAt p i))=(fun i=>groupConfiguration n c b (linkAt p i)) from funext he]

lemma log_groupWeight_eq_sum (n : ℕ) (β : ℝ) (c : CoarseConfig n) (a : GroupField n) :
    Real.log (groupWeight n β c a)= -∑p,groupPlaquette n β c p a :=by
  change Real.log (fineDensity (doubleIndex n) β (groupConfiguration n c a))=_
  rw [log_fineDensity_totalAction,totalAction_apply]
  simp only [groupPlaquette,ContinuousMap.coe_mk,plaquetteAction_apply,←Finset.mul_sum]
  ring

/-- Coordinates outside the interaction collar of an arbitrary held set. -/
def patternGoodRegion (n : ℕ) (B : Finset (Coordinate n)) : Finset (Coordinate n):=
  Finset.univ.filter (fun j=>∀k∈B,10<dist (coordinatePosition n j) (coordinatePosition n k))

lemma patternGoodRegion_disjoint (n : ℕ) (B : Finset (Coordinate n)) :
    Disjoint (patternGoodRegion n B) B:=by
  apply Finset.disjoint_left.mpr
  intro j hj hB
  have h:=(Finset.mem_filter.mp hj).2 j hB
  norm_num only [dist_self] at h

lemma bad_plaquette_disjoint_goodRegion (n : ℕ) (B s : Finset (Coordinate n)) (hs : s⊆patternGoodRegion n B)
    (p : Plaquette 4 (doubleIndex (doubleIndex n))) (hp : ¬Disjoint (coordinateSupport n p) B) :
    Disjoint (coordinateSupport n p) s :=by
  obtain ⟨k,hkp,hkB⟩:=Finset.not_disjoint_iff.mp hp
  apply Finset.disjoint_left.mpr
  intro j hjp hjs
  have h:=(Finset.mem_filter.mp (hs hjs)).2 k hkB
  exact (not_lt_of_ge (coordinateSupport_dist_le n p hjp hkp)) h

abbrev CurvatureWitness (n : ℕ):=
  Plaquette 4 (doubleIndex (doubleIndex n)) ⊕ Plaquette 4 (doubleIndex n)

def witnessFinePlaquette {n : ℕ} : CurvatureWitness n → Plaquette 4 (doubleIndex (doubleIndex n))
  | .inl p=>p
  | .inr p=>blockPlaquetteTile p (1,1)
def witnessCoarseLabel {n : ℕ} (w : CurvatureWitness n) : Plaquette 4 n:=
  secondCoarsePlaquetteLabel (witnessFinePlaquette w)

def curvatureSupport (n : ℕ) : CurvatureWitness n → Finset (Coordinate n)
  | .inl p=>coordinateSupport n p
  | .inr p=>Finset.univ.filter (fun j=>dist (coordinatePosition n j) (blockPlaquetteBridge p)≤2)

def curvatureBad (n : ℕ) (c : CoarseConfig n) : Finset (CurvatureWitness n):=
  Finset.univ.filter (fun w=>referenceActionThreshold<plaquetteAction (witnessCoarseLabel w) c)
def referenceBadCore (n : ℕ) (c : CoarseConfig n) : Finset (Coordinate n):=
  (curvatureBad n c).biUnion (curvatureSupport n)

/-- Both original action curvature and the changed middle-bridge correction
are protected by one retained-background core. -/
lemma referenceBadCore_admissible (n : ℕ) (c : CoarseConfig n) :
    CurvatureAdmissible n c 1 1 (referenceBadCore n c)ᶜ :=by
  apply curvatureAdmissible_reference_of_action_le
  · intro p hp
    obtain ⟨j,hj,hp⟩:=hp
    apply le_of_not_gt
    intro h
    apply (Finset.mem_compl.mp hj)
    apply Finset.mem_biUnion.mpr
    refine ⟨.inl p,?_,hp⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  · intro p hp
    obtain ⟨j,hj,hp⟩:=hp
    apply le_of_not_gt
    intro h
    apply (Finset.mem_compl.mp hj)
    apply Finset.mem_biUnion.mpr
    exact ⟨.inr p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩

lemma card_witnessFinePlaquette_image (n : ℕ) (T : Finset (CurvatureWitness n)) :
    T.card≤2*(T.image witnessFinePlaquette).card :=by
  let f : T → {p // p∈T.image witnessFinePlaquette} × Bool:=
    fun w=>(⟨witnessFinePlaquette w.val,Finset.mem_image.mpr ⟨w.val,w.property,rfl⟩⟩,
      match w.val with | .inl _=>false | .inr _=>true)
  have hf : Function.Injective f:=by
    intro w z h
    have he:=congrArg (fun x=>x.1.val) h
    have hb:=congrArg Prod.snd h
    apply Subtype.ext
    rcases w with ⟨p,hp⟩
    rcases z with ⟨q,hq⟩
    cases p with
    | inl p=>cases q with
      | inl q=>exact congrArg Sum.inl he
      | inr q=>simp [f] at hb
    | inr p=>cases q with
      | inl q=>simp [f] at hb
      | inr q=>
        apply congrArg Sum.inr
        change blockPlaquetteTile p (1,1)=blockPlaquetteTile q (1,1) at he
        have hh : (p,((1,1) : Fin 2 × Fin 2))=(q,((1,1) : Fin 2 × Fin 2)) :=
          @blockPlaquetteTile_injective (doubleIndex n) (p,(1,1)) (q,(1,1)) he
        exact congrArg Prod.fst hh
  have h:=Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,mul_comm] using h

/-- Curvature and bridge witnesses have a controlled retained-label overlap. -/
lemma card_witnessCoarseLabel_image (n : ℕ) (T : Finset (CurvatureWitness n)) :
    T.card≤512*(T.image witnessCoarseLabel).card :=by
  have h0:=card_witnessFinePlaquette_image n T
  have h1:=card_secondCoarsePlaquetteLabel_image n (T.image witnessFinePlaquette)
  rw [Finset.image_image] at h1
  change (T.image witnessFinePlaquette).card≤256*(T.image witnessCoarseLabel).card at h1
  omega



def coordinateBall {n : ℕ} (t : ℝ) (j : Coordinate n) : Finset (Coordinate n):=
  Finset.univ.filter (fun k=>dist (coordinatePosition n j) (coordinatePosition n k)≤t)
lemma card_coordinateBall_bound {n : ℕ} (t : ℝ) (j : Coordinate n) :
    (coordinateBall t j).card≤ballCardBound t:=by
  let e : Coordinate n ↪ Link 4 (doubleIndex (doubleIndex n)):=⟨coordinatePosition n,coordinatePosition_injective n⟩
  have hs : (coordinateBall t j).map e⊆linkBall t (coordinatePosition n j):=by
    intro k hk
    obtain ⟨l,hl,rfl⟩:=Finset.mem_map.mp hk
    exact mem_linkBall.mpr (Finset.mem_filter.mp hl).2
  have h:=(Finset.card_le_card hs).trans (card_linkBall_bound t (coordinatePosition n j))
  simpa only [Finset.card_map] using h
lemma coordinateBall_mono {n : ℕ} {R R' : ℝ} (h : R≤R') (j : Coordinate n) :
    coordinateBall R j⊆coordinateBall R' j:=by
  intro k hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.trans h⟩
lemma coordinateBall_self {n : ℕ} {R : ℝ} (hR : 0≤R) (j : Coordinate n) : j∈coordinateBall R j:=by
  simpa only [coordinateBall,Finset.mem_filter,Finset.mem_univ,true_and,dist_self] using hR

theorem heldNormalizer_remote_le (n : ℕ) {β r R : ℝ} (hβ : SU2WilsonSmallField.TwoScale.couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤SU2WilsonSmallField.TwoScale.chartRadius) (hrπ : r<Real.pi) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n))
    (H Q : Finset (Coordinate n)) (hc : SU2WilsonSmallField.TwoScale.CurvatureAdmissible n c u w₀ Hᶜ) (j : Coordinate n)
    (hHQ : Disjoint H Q) (hjH : j∉H) (hjQ : j∉Q) (b : CompactField n r)
    (hfar : ∀k∈Q,R≤dist (coordinatePosition n j) (coordinatePosition n k)) :
    |SU2WilsonSmallField.TwoScale.heldNormalizerAnchor n β c u w₀ hr hrπ (H∪Q) j b-SU2WilsonSmallField.TwoScale.heldNormalizerAnchor n β c u w₀ hr hrπ H j b|≤
      4*β*r^2*SU2WilsonSmallField.TwoScale.boundaryPatchDecay R := by
  have h := SU2WilsonSmallField.TwoScale.compact_held_patch_logNormalizer_le n hβ hr hrr hrπ c u w₀ H {j} Q hc
    (by simpa only [Finset.disjoint_singleton_right] using hjH) hHQ
    (by simpa only [Finset.disjoint_singleton_left] using hjQ) b
  simp only [Finset.union_singleton,Finset.insert_union,Finset.sum_singleton] at h
  have hβ0 := (SU2WilsonSmallField.TwoScale.couplingThreshold_pos.trans_le hβ).le
  have hsum : (∑k∈Q,4*β*r^2*SU2WilsonSmallField.TwoScale.boundaryPartitionCoefficient*Real.exp (-SU2WilsonSmallField.TwoScale.covarianceRate*dist (coordinatePosition n j) (coordinatePosition n k)))≤
      4*β*r^2*SU2WilsonSmallField.TwoScale.boundaryPatchDecay R := by
    simp only [mul_assoc (4*β*r^2)]
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (SU2WilsonSmallField.TwoScale.sum_boundary_coefficient_le n j Q R hfar) (by positivity)
  have h' := h.trans hsum
  unfold SU2WilsonSmallField.TwoScale.heldNormalizerAnchor
  convert h' using 1
  congr 1
  ring

/-- The core is held and clipped throughout every intermediate integral. -/
theorem maskedNormalizerAnchor_localization_le (n : ℕ) {β r R : ℝ} (hβ : SU2WilsonSmallField.TwoScale.couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤SU2WilsonSmallField.TwoScale.chartRadius) (hrπ : r<Real.pi) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n))
    (C T : Finset (Coordinate n)) (hc : SU2WilsonSmallField.TwoScale.CurvatureAdmissible n c u w₀ Cᶜ) (hCT : Disjoint C T)
    (j : Coordinate n) (hjC : j∉C) (hjT : j∉T) (b : CompactField n r) :
    |SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor n β c u w₀ hr hrπ C T j b-
      SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor n β c u w₀ hr hrπ C (T∩coordinateBall R j) j b|≤4*β*r^2*SU2WilsonSmallField.TwoScale.boundaryPatchDecay R := by
  let H := C∪(T∩coordinateBall R j)
  let Q := T\coordinateBall R j
  have he : H∪Q=C∪T := by
    ext k
    simp only [H,Q,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    constructor
    · rintro ((hC|⟨hT,_⟩)|⟨hT,_⟩)
      · exact Or.inl hC
      · exact Or.inr hT
      · exact Or.inr hT
    · rintro (hC|hT)
      · exact Or.inl (Or.inl hC)
      · by_cases hk : k∈coordinateBall R j
        · exact Or.inl (Or.inr ⟨hT,hk⟩)
        · exact Or.inr ⟨hT,hk⟩
  have hHQ : Disjoint H Q := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    rcases Finset.mem_union.mp hk with hC|ht
    · exact Finset.disjoint_left.mp hCT hC (Finset.mem_sdiff.mp hk').1
    · exact (Finset.mem_sdiff.mp hk').2 (Finset.mem_inter.mp ht).2
  have hjH : j∉H := by
    intro hj
    rcases Finset.mem_union.mp hj with hj|hj
    · exact hjC hj
    · exact hjT (Finset.mem_inter.mp hj).1
  have hjQ : j∉Q := fun h => hjT (Finset.mem_sdiff.mp h).1
  have hfar : ∀k∈Q,R≤dist (coordinatePosition n j) (coordinatePosition n k) := by
    intro k hk
    have hn := (Finset.mem_sdiff.mp hk).2
    have hn' : ¬dist (coordinatePosition n j) (coordinatePosition n k)≤R := by
      intro hd
      apply hn
      simpa only [coordinateBall,Finset.mem_filter,Finset.mem_univ,true_and,dist_comm] using hd
    exact (lt_of_not_ge hn').le
  have hcH : SU2WilsonSmallField.TwoScale.CurvatureAdmissible n c u w₀ Hᶜ := hc.mono (by
    intro l hl
    exact Finset.mem_compl.mpr (fun hlC => (Finset.mem_compl.mp hl) (Finset.mem_union_left _ hlC)))
  have h := heldNormalizer_remote_le n hβ hr hrr hrπ c u w₀ H Q hcH j hHQ hjH hjQ
    (pin C (fun _ => compactZero hr.le) b) hfar
  simpa only [he,H,SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor] using h

/-- Supported shell with the clipped retained-background core unchanged. -/
def maskedNormalizerShell (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n))
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C T : Finset (Coordinate n))
    (j : Coordinate n) (b : CompactField n r) (R : ℝ) (m : ℕ) : ℝ :=
  SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor n β c u w₀ hr hrπ C (T∩coordinateBall (R+((m+1:ℕ):ℝ)) j) j b-
    SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor n β c u w₀ hr hrπ C (T∩coordinateBall (R+(m:ℝ)) j) j b

theorem maskedNormalizerShell_local (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n)) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (C T T' : Finset (Coordinate n)) (j : Coordinate n) (b b' : SU2WilsonSmallField.TwoScale.CompactField n r)
    {R : ℝ} (hR : 0≤R) (m : ℕ)
    (hmask : T∩coordinateBall (R+((m+1:ℕ):ℝ)) j=T'∩coordinateBall (R+((m+1:ℕ):ℝ)) j)
    (hfield : ∀l∈coordinateBall (R+((m+1:ℕ):ℝ)) j,b l=b' l) :
    maskedNormalizerShell n β c u w₀ hr hrπ C T j b R m=maskedNormalizerShell n β c u w₀ hr hrπ C T' j b' R m := by
  have hmono : coordinateBall (R+(m:ℝ)) j⊆coordinateBall (R+((m+1:ℕ):ℝ)) j :=
    coordinateBall_mono (by norm_num) j
  have hmask' : T∩coordinateBall (R+(m:ℝ)) j=T'∩coordinateBall (R+(m:ℝ)) j := by
    have h := congrArg (fun S : Finset (Coordinate n) => S∩coordinateBall (R+(m:ℝ)) j) hmask
    simpa only [Finset.inter_assoc,Finset.inter_eq_right.mpr hmono] using h
  have hj := coordinateBall_self (by positivity : 0≤R+((m+1:ℕ):ℝ)) j
  have hlocal (U : Finset (Coordinate n)) (hU : U⊆coordinateBall (R+((m+1:ℕ):ℝ)) j) :
      SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor n β c u w₀ hr hrπ C U j b=SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor n β c u w₀ hr hrπ C U j b' := by
    apply SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor_local
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact hfield _ hj
    · exact hfield l (hU hl)
  unfold maskedNormalizerShell
  rw [hlocal _ (Finset.inter_subset_right),hlocal _ (Finset.inter_subset_right.trans hmono),hmask,hmask']

theorem sum_maskedNormalizerShell (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n)) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (C T : Finset (Coordinate n)) (j : Coordinate n) (b : SU2WilsonSmallField.TwoScale.CompactField n r) (R : ℝ) (N : ℕ) :
    (∑m∈Finset.range N,maskedNormalizerShell n β c u w₀ hr hrπ C T j b R m)=
      SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor n β c u w₀ hr hrπ C (T∩coordinateBall (R+(N:ℝ)) j) j b-
        SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor n β c u w₀ hr hrπ C (T∩coordinateBall R j) j b := by
  simpa only [maskedNormalizerShell,Nat.cast_zero,add_zero] using
    Finset.sum_range_sub (fun m : ℕ => SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor n β c u w₀ hr hrπ C (T∩coordinateBall (R+(m:ℝ)) j) j b) N

theorem maskedNormalizerAnchor_eq_shell_sum (n : ℕ) (β : ℝ) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n)) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (C T : Finset (Coordinate n)) (j : Coordinate n) (b : SU2WilsonSmallField.TwoScale.CompactField n r) (R : ℝ) (N : ℕ)
    (hcover : ∀k∈T,dist (coordinatePosition n j) (coordinatePosition n k)≤R+(N:ℝ)) :
    SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor n β c u w₀ hr hrπ C T j b=
      SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor n β c u w₀ hr hrπ C (T∩coordinateBall R j) j b+
        ∑m∈Finset.range N,maskedNormalizerShell n β c u w₀ hr hrπ C T j b R m := by
  rw [sum_maskedNormalizerShell]
  have hT : T∩coordinateBall (R+(N:ℝ)) j=T := Finset.inter_eq_left.mpr
    (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcover k hk⟩)
  rw [hT]
  ring


theorem abs_maskedNormalizerShell_le (n : ℕ) {β r : ℝ} (hβ : SU2WilsonSmallField.TwoScale.couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤SU2WilsonSmallField.TwoScale.chartRadius) (hrπ : r<Real.pi) (c : CoarseConfig n) (u : Field n) (w₀ : Field (doubleIndex n))
    (C T : Finset (Coordinate n)) (hc : SU2WilsonSmallField.TwoScale.CurvatureAdmissible n c u w₀ Cᶜ) (hCT : Disjoint C T)
    (j : Coordinate n) (hjC : j∉C) (hjT : j∉T) (b : CompactField n r) (R : ℝ) (m : ℕ) :
    |maskedNormalizerShell n β c u w₀ hr hrπ C T j b R m|≤8*β*r^2*SU2WilsonSmallField.TwoScale.boundaryPatchDecay (R+(m:ℝ)) := by
  have h1 := maskedNormalizerAnchor_localization_le n (R:=R+(m:ℝ)) hβ hr hrr hrπ c u w₀ C T hc hCT j hjC hjT b
  have h2 := maskedNormalizerAnchor_localization_le n (R:=R+((m+1:ℕ):ℝ)) hβ hr hrr hrπ c u w₀ C T hc hCT j hjC hjT b
  have hβ0 := (SU2WilsonSmallField.TwoScale.couplingThreshold_pos.trans_le hβ).le
  have hg : SU2WilsonSmallField.TwoScale.boundaryPatchDecay (R+((m+1:ℕ):ℝ))≤SU2WilsonSmallField.TwoScale.boundaryPatchDecay (R+(m:ℝ)) := by
    unfold SU2WilsonSmallField.TwoScale.boundaryPatchDecay
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) SU2WilsonSmallField.TwoScale.boundaryPatchCoefficient_pos.le
    have hη := SU2WilsonSmallField.TwoScale.boundaryRate_pos
    norm_num only [Nat.cast_add,Nat.cast_one]
    nlinarith
  have h3 := h2.trans (mul_le_mul_of_nonneg_left hg (by positivity : 0≤4*β*r^2))
  unfold maskedNormalizerShell
  calc
    _ = |(SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor n β c u w₀ hr hrπ C T j b-
          SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor n β c u w₀ hr hrπ C (T∩coordinateBall (R+(m:ℝ)) j) j b)-
        (SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor n β c u w₀ hr hrπ C T j b-
          SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor n β c u w₀ hr hrπ C (T∩coordinateBall (R+((m+1:ℕ):ℝ)) j) j b)| := by congr 1;ring
    _ ≤_ := (abs_sub _ _).trans (by nlinarith)


def expCoordinates (n : ℕ) (A : Coordinate n → Vector) : GroupField n:=fun l=>expChart (A l)
lemma expCoordinates_freeze (n : ℕ) (s : Finset (Coordinate n)) (b : Coordinate n → Vector) (A : s → Vector) :
    expCoordinates n (freezeCoordinates s b A)=Function.updateFinset (expCoordinates n b) s (fun l=>expChart (A l)):=by
  funext l
  by_cases hl : l∈s <;> simp only [expCoordinates,freezeCoordinates_apply,Function.updateFinset,hl,↓reduceDIte]

theorem average_smallHaar_eq_frozenPartition (n : ℕ) (β : ℝ) (c : CoarseConfig n) {r : ℝ}
    (hr : 0<r) (hrπ : r≤Real.pi) (s : Finset (Coordinate n)) (b : (Coordinate n → Vector))
    (hb : ∀l∉s,‖b l‖<Real.pi) :
    let _ := smallHaar_probability hr hrπ
    average (smallHaar r) sᶜ (groupWeight n β c) (expCoordinates n b)=
      Real.exp (-(∑l∈sᶜ,Real.log (haarJacobian (b l))))*
        (∫A in Metric.ball (0 : s → Vector) r,Real.exp (-coordinateHamiltonian n β c 1 1 (freezeCoordinates s b A)))/
          (∫A in Metric.ball (0 : s → Vector) r,productJacobian A) := by
  have := smallHaar_probability hr hrπ
  let μ : Measure (s → Vector) := volume.restrict (Metric.ball 0 r)
  let J := ∫A in Metric.ball (0 : s → Vector) r,productJacobian A
  let C := ∑l∈sᶜ,Real.log (haarJacobian (b l))
  let W := frozenGroupWeight n β c s (expCoordinates n b)
  have hm := measurePreserving_pi (fun _ : s => ProbabilityTheory.cond logHaar (Metric.ball (0:Vector) r))
    (fun _ : s => smallHaar r) (fun _ => measurePreserving_smallHaar hrπ)
  have hmap := integral_map (μ := Measure.pi (fun _ : s => ProbabilityTheory.cond logHaar (Metric.ball (0:Vector) r))) hm.measurable.aemeasurable W.continuous.measurable.aestronglyMeasurable
  rw [hm.map_eq,pi_cond_logHaar_ball_eq hr hrπ] at hmap
  dsimp only
  rw [average_apply,integral_pin_compl]
  change (∫u,W u ∂Measure.pi (fun _ : s => smallHaar r))=_
  rw [hmap,integral_tilted]
  have hp : ∀ᵐA ∂μ,0<productJacobian A := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
    apply productJacobian_pos
    intro l hl
    have hn : ‖A‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hA
    simpa only [Metric.mem_ball,dist_zero_right] using ((norm_le_pi_norm A l).trans_lt hn).trans_le hrπ
  have heJ : (∫A,Real.exp (Real.log (productJacobian A)) ∂μ)=J :=
    integral_congr_ae (hp.mono (fun A hA => Real.exp_log hA))
  change (∫A,(Real.exp (Real.log (productJacobian A))/(∫A,Real.exp (Real.log (productJacobian A)) ∂μ))*
    W (fun l => expChart (A l)) ∂μ)=_
  rw [heJ]
  have hprod : (fun A : s → Vector => (Real.exp (Real.log (productJacobian A))/J)*W (fun l => expChart (A l)))=ᵐ[μ]
      (fun A => Real.exp (-C)*Real.exp (-coordinateHamiltonian n β c 1 1 (freezeCoordinates s b A))/J) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
    have ha : ∀l : s,‖A l‖<Real.pi := by
      intro l
      have hn : ‖A‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hA
      exact ((norm_le_pi_norm A l).trans_lt hn).trans_le hrπ
    have hW : W (fun l => expChart (A l))=Real.exp (-β*SU2WilsonSmallField.TwoScale.action n c 1 1 (coordinatePair n (freezeCoordinates s b A))) := by
      change groupWeight n β c (Function.updateFinset (expCoordinates n b) s (fun l=>expChart (A l)))=_
      rw [←expCoordinates_freeze]
      exact groupWeight_exp n β c _
    rw [hW]
    have hexp : Real.exp (Real.log (productJacobian A))*Real.exp (-β*SU2WilsonSmallField.TwoScale.action n c 1 1 (coordinatePair n (freezeCoordinates s b A)))=
        Real.exp (-C)*Real.exp (-coordinateHamiltonian n β c 1 1 (freezeCoordinates s b A)) := by
      rw [←Real.exp_add,←Real.exp_add]
      congr 1
      have hall : ∀l,‖freezeCoordinates s b A l‖<Real.pi:=by
        intro l
        by_cases hl : l∈s
        · simpa only [freezeCoordinates_apply,dite_eq_left hl] using ha ⟨l,hl⟩
        · simpa only [freezeCoordinates_apply,dite_eq_right hl] using hb l hl
      rw [coordinateHamiltonian_eq n β c 1 1 _ hall,
        SU2WilsonSmallField.log_productJacobian_freeze_finset s b hb A ha]
      dsimp only [C]
      ring
    calc
      _ = (Real.exp (Real.log (productJacobian A))*Real.exp (-β*SU2WilsonSmallField.TwoScale.action n c 1 1 (coordinatePair n (freezeCoordinates s b A))))/J := by ring
      _ = _ := by rw [hexp]
  rw [integral_congr_ae hprod,integral_div,integral_const_mul]

/-- Exact conversion of the retained-background small-Haar integral. The held
Jacobian and product reference-volume correction remain explicit. -/
theorem log_average_smallHaar_eq_compactLogNormalizer (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (Coordinate n)) (b : CompactField n r) :
    let _ := smallHaar_probability hr hrπ.le
    Real.log (average (smallHaar r) sᶜ (groupWeight n β c) (expCoordinates n (closedBallPiInclusion r b)))=
      SU2WilsonSmallField.TwoScale.compactLogNormalizer n β c 1 1 hr hrπ s b-
        ∑l∈sᶜ,Real.log (haarJacobian (closedBallPiInclusion r b l))+
          (s.card:ℝ)*haarReferenceLogRatio r := by
  have := smallHaar_probability hr hrπ.le
  dsimp only
  have hb : ∀l∉s,‖closedBallPiInclusion r b l‖<Real.pi := fun l _ =>
    ((norm_le_pi_norm _ l).trans (closedBallPiInclusion_norm_le hr.le b)).trans_lt hrπ
  have hJ := integral_productJacobian_ball_pos (ι:=s) hr hrπ.le
  have hpos := average_pos (smallHaar r) sᶜ (groupWeight n β c) (groupWeight_pos n β c) (expCoordinates n (closedBallPiInclusion r b))
  rw [average_smallHaar_eq_frozenPartition n β c hr hrπ.le s _ hb] at hpos ⊢
  have hpos' := mul_pos hpos hJ
  rw [div_mul_cancel₀ _ hJ.ne'] at hpos'
  have hZ := (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hpos'
  rw [Real.log_div (mul_ne_zero (Real.exp_ne_zero _) hZ.ne') hJ.ne',
    Real.log_mul (Real.exp_ne_zero _) hZ.ne',Real.log_exp]
  have he := SU2WilsonSmallField.TwoScale.neg_log_average_compact n β c 1 1 hr hrπ s b
  change -SU2WilsonSmallField.TwoScale.compactLogNormalizer n β c 1 1 hr hrπ s b=
    SU2WilsonSmallField.TwoScale.frozenLogPartition n β r c 1 1 s (closedBallPiInclusion r b)+_ at he
  simp only [SU2WilsonSmallField.TwoScale.frozenLogPartition,volume_real_pi_ball_eq_pow hr,Real.log_pow,Fintype.card_coe] at he
  rw [integral_productJacobian_ball_eq_pow hr,Real.log_pow,Fintype.card_coe]
  unfold haarReferenceLogRatio
  linarith


def groupBad (n : ℕ) (r : ℝ) (v : GroupField n) : Finset (Coordinate n):=
  Finset.univ.filter (fun l=>v l∉chartBall r)

def clippedGroupField (n : ℕ) (r : ℝ) (v : GroupField n) : GroupField n :=
  fun l => if v l∈chartBall r then v l else 1
lemma clippedGroupField_good (n : ℕ) (r : ℝ) (v : GroupField n) (l : Coordinate n)
    (hl : l∉groupBad n r v) : clippedGroupField n r v l=v l := by
  have hv : v l∈chartBall r := by simpa only [groupBad,Finset.mem_filter,Finset.mem_univ,true_and,not_not] using hl
  simp only [clippedGroupField,hv,↓reduceIte]

lemma measurable_clippedGroupField (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi) :
    Measurable (clippedGroupField n r) := by
  apply measurable_pi_lambda
  intro l
  exact Measurable.ite ((measurableSet_chartBall hrπ).preimage (measurable_pi_apply l))
    (measurable_pi_apply l) measurable_const

lemma norm_logChart_clippedGroupField_lt (n : ℕ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (v : GroupField n) (l : Coordinate n) : ‖logChart (clippedGroupField n r v l)‖<r := by
  by_cases hl : v l∈chartBall r
  · simpa only [clippedGroupField,hl,↓reduceIte] using norm_logChart_lt_of_mem_chartBall hrπ hl
  · simpa only [clippedGroupField,hl,↓reduceIte,logChart_one,norm_zero] using hr

/-- A pointwise compact logarithmic representative obtained by replacing only
bad coordinates by the identity. The original group field is unrestricted. -/
def compactClippedField (n : ℕ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (v : GroupField n) : SU2WilsonSmallField.TwoScale.CompactField n r := fun l =>
  ⟨logChart (clippedGroupField n r v l),by
    simpa only [Metric.mem_closedBall,dist_zero_right] using (norm_logChart_clippedGroupField_lt n hr hrπ v l).le⟩

lemma measurable_compactClippedField (n : ℕ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi) :
    Measurable (compactClippedField n hr hrπ) := by
  apply measurable_pi_lambda
  intro l
  exact (measurable_logChart.comp ((measurable_pi_apply l).comp (measurable_clippedGroupField n hrπ))).subtype_mk

lemma expCoordinates_compactClippedField (n : ℕ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi) (v : GroupField n) :
    expCoordinates n (closedBallPiInclusion r (compactClippedField n hr hrπ v))=clippedGroupField n r v := by
  funext l
  change expChart (logChart (clippedGroupField n r v l))=clippedGroupField n r v l
  by_cases hl : v l∈chartBall r
  · simp only [clippedGroupField,hl,↓reduceIte]
    obtain ⟨a,ha,hea⟩ := hl
    rw [←hea,logChart_expChart (by
      exact (show ‖a‖<r by simpa only [Metric.mem_ball,dist_zero_right] using ha).trans_le hrπ)]
  · simp only [clippedGroupField,hl,↓reduceIte,logChart_one,expChart_zero]

lemma compactClippedField_congr_at (n : ℕ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (v w : GroupField n) (l : Coordinate n) (hl : v l=w l) :
    compactClippedField n hr hrπ v l=compactClippedField n hr hrπ w l := by
  apply Subtype.ext
  change logChart (if v l∈chartBall r then v l else 1)=logChart (if w l∈chartBall r then w l else 1)
  rw [hl]

def forcedClippedGroupField (n : ℕ) (r : ℝ) (C : Finset (Coordinate n)) (v : GroupField n) : GroupField n :=
  pin C 1 (clippedGroupField n r v)

lemma forcedClippedGroupField_core (n : ℕ) (r : ℝ) (C : Finset (Coordinate n))
    (v : GroupField n) (l : Coordinate n) (hl : l∈C) : forcedClippedGroupField n r C v l=1 := by
  simp [forcedClippedGroupField,pin,hl]

lemma forcedClippedGroupField_good (n : ℕ) (r : ℝ) (C : Finset (Coordinate n))
    (v : GroupField n) (l : Coordinate n) (hl : l∉C∪groupBad n r v) :
    forcedClippedGroupField n r C v l=v l := by
  have hC : l∉C := fun h => hl (Finset.mem_union_left _ h)
  have hB : l∉groupBad n r v := fun h => hl (Finset.mem_union_right _ h)
  simp only [forcedClippedGroupField,pin,hC,↓reduceIte]
  exact clippedGroupField_good n r v l hB

lemma measurable_forcedClippedGroupField (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi)
    (C : Finset (Coordinate n)) : Measurable (forcedClippedGroupField n r C) := by
  apply measurable_pi_lambda
  intro l
  by_cases hl : l∈C
  · simpa only [forcedClippedGroupField,pin,hl,↓reduceIte,Pi.one_apply,Function.comp_def] using (measurable_const (a:=(1:SU2)))
  · simpa only [forcedClippedGroupField,pin,hl,↓reduceIte,Pi.one_apply,Function.comp_def] using
      (measurable_pi_apply l).comp (measurable_clippedGroupField n hrπ)

/-- Every action change caused by forced clipping factors out of a protected
integration region, with no restriction on distant group fields. -/
theorem log_groupWeight_forcedClipped_difference (n : ℕ) (β r : ℝ) (c : CoarseConfig n)
    (C : Finset (Coordinate n)) (v w : GroupField n)
    (s : Finset (Coordinate n)) (hs : s⊆patternGoodRegion n (C∪groupBad n r v)) :
    Real.log (groupWeight n β c (pin sᶜ v w))-
      Real.log (groupWeight n β c (pin sᶜ (forcedClippedGroupField n r C v) w))=
      Real.log (groupWeight n β c v)-Real.log (groupWeight n β c (forcedClippedGroupField n r C v)) := by
  have h := sum_local_difference_pin s (C∪groupBad n r v) (coordinateSupport n)
    (fun p => groupPlaquette n β c p) (groupPlaquette_local n β c)
    (fun p hp => bad_plaquette_disjoint_goodRegion n (C∪groupBad n r v) s hs p (Finset.not_disjoint_iff.mpr hp))
    v (forcedClippedGroupField n r C v) w (fun l hl => (forcedClippedGroupField_good n r C v l hl).symm)
  simp_rw [log_groupWeight_eq_sum]
  linarith

theorem groupWeight_pin_forcedClipped (n : ℕ) (β r : ℝ) (c : CoarseConfig n)
    (C : Finset (Coordinate n)) (v w : GroupField n)
    (s : Finset (Coordinate n)) (hs : s⊆patternGoodRegion n (C∪groupBad n r v)) :
    groupWeight n β c (pin sᶜ v w)=
      (groupWeight n β c v/groupWeight n β c (forcedClippedGroupField n r C v))*
        groupWeight n β c (pin sᶜ (forcedClippedGroupField n r C v) w) := by
  have h := congrArg Real.exp (log_groupWeight_forcedClipped_difference n β r c C v w s hs)
  simp only [Real.exp_sub,Real.exp_log (groupWeight_pos n β c _)] at h
  exact (div_eq_iff (groupWeight_pos n β c _).ne').mp h

/-- Exact forced-clipping factorization of the small-Haar marginal. -/
theorem average_smallHaar_forcedClipped (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi) (C : Finset (Coordinate n))
    (v : GroupField n) (s : Finset (Coordinate n)) (hs : s⊆patternGoodRegion n (C∪groupBad n r v)) :
    let _ := smallHaar_probability hr hrπ
    average (smallHaar r) sᶜ (groupWeight n β c) v=
      (groupWeight n β c v/groupWeight n β c (forcedClippedGroupField n r C v))*
        average (smallHaar r) sᶜ (groupWeight n β c) (forcedClippedGroupField n r C v) := by
  have := smallHaar_probability hr hrπ
  simp only [average_apply]
  simp_rw [groupWeight_pin_forcedClipped n β r c C v _ s hs]
  exact integral_const_mul _ _

def forcedCompactField (n : ℕ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (C : Finset (Coordinate n)) (v : GroupField n) : SU2WilsonSmallField.TwoScale.CompactField n r :=
  pin C (fun _ => compactZero hr.le) (compactClippedField n hr hrπ v)

lemma forcedCompactField_core (n : ℕ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (C : Finset (Coordinate n)) (v : GroupField n) (l : Coordinate n) (hl : l∈C) :
    forcedCompactField n hr hrπ C v l=compactZero hr.le := by
  simp [forcedCompactField,pin,hl]

lemma expCoordinates_forcedCompactField (n : ℕ) {r : ℝ} (hr : 0<r) (hrπ : r≤Real.pi)
    (C : Finset (Coordinate n)) (v : GroupField n) :
    expCoordinates n (closedBallPiInclusion r (forcedCompactField n hr hrπ C v))=forcedClippedGroupField n r C v := by
  funext l
  by_cases hl : l∈C
  · simp [forcedCompactField,forcedClippedGroupField,pin,hl,expCoordinates,closedBallPiInclusion,compactZero]
  · have h := congrFun (expCoordinates_compactClippedField n hr hrπ v) l
    simpa only [forcedCompactField,forcedClippedGroupField,pin,hl,↓reduceIte,expCoordinates,closedBallPiInclusion] using h



lemma measurable_curvatureBad (n : ℕ) : Measurable (curvatureBad n):=by
  apply measurable_to_countable'
  intro B
  have he : {c | curvatureBad n c=B}=⋂w : CurvatureWitness n,
      {c | (referenceActionThreshold<plaquetteAction (witnessCoarseLabel w) c)↔w∈B}:=by
    ext c
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Finset.ext_iff,curvatureBad,Finset.mem_filter,Finset.mem_univ,true_and]
  change MeasurableSet {c | curvatureBad n c=B}
  rw [he]
  apply MeasurableSet.iInter
  intro w
  by_cases hw : w∈B
  · simpa only [hw,iff_true] using
      (isOpen_lt continuous_const (plaquetteAction (witnessCoarseLabel w)).continuous).measurableSet
  · simpa only [hw,iff_false,Set.compl_ofPred] using
      (isOpen_lt continuous_const (plaquetteAction (witnessCoarseLabel w)).continuous).measurableSet.compl

lemma measurable_referenceBadCore (n : ℕ) : Measurable (referenceBadCore n):=
  (measurable_of_countable (fun B : Finset (CurvatureWitness n)=>B.biUnion (curvatureSupport n))).comp
    (measurable_curvatureBad n)

def markedGoodRegion (n : ℕ) (K B : Finset (Coordinate n)) : Finset (Coordinate n):=
  patternGoodRegion n B\K
lemma markedGoodRegion_disjoint (n : ℕ) (K B : Finset (Coordinate n)) :
    Disjoint (markedGoodRegion n K B) B:=
  (patternGoodRegion_disjoint n B).mono_left Finset.sdiff_subset

def relativeMarkedGoodRegion (n : ℕ) (K : Finset (Coordinate n)) (c : CoarseConfig n)
    (B : Finset (Coordinate n)) : Finset (Coordinate n):=
  markedGoodRegion n K (referenceBadCore n c∪B)
lemma relativeMarkedGoodRegion_disjoint (n : ℕ) (K : Finset (Coordinate n))
    (c : CoarseConfig n) (B : Finset (Coordinate n)) : Disjoint (relativeMarkedGoodRegion n K c B) B:=
  (markedGoodRegion_disjoint n K (referenceBadCore n c∪B)).mono_right Finset.subset_union_right
lemma measurable_relativeMarkedGoodRegion (n : ℕ) (K B D : Finset (Coordinate n)) :
    MeasurableSet {c | relativeMarkedGoodRegion n K c B=D}:=by
  have hm : Measurable (fun C : Finset (Coordinate n)=>markedGoodRegion n K (C∪B)):=measurable_of_countable _
  exact (measurableSet_singleton D).preimage (hm.comp (measurable_referenceBadCore n))
lemma relativeMarkedGoodRegion_holds (n : ℕ) (K B : Finset (Coordinate n)) (c : CoarseConfig n) :
    K⊆(relativeMarkedGoodRegion n K c B)ᶜ:=by
  intro l hl
  exact Finset.mem_compl.mpr (fun h=>(Finset.mem_sdiff.mp h).2 hl)
lemma relativeMarkedGoodRegion_admissible (n : ℕ) (K B : Finset (Coordinate n)) (c : CoarseConfig n) :
    CurvatureAdmissible n c 1 1 (relativeMarkedGoodRegion n K c B):=by
  apply (referenceBadCore_admissible n c).mono
  intro l hl
  exact Finset.mem_compl.mpr (fun h=>Finset.disjoint_left.mp
    (markedGoodRegion_disjoint n K (referenceBadCore n c∪B)) hl (Finset.mem_union_left _ h))

abbrev secondDensity (n : ℕ) (β : ℝ) : C(CoarseConfig n,ℝ):=
  directDensity n 2 (fineDensity (doubleIndex n) β)
lemma secondDensity_pos (n : ℕ) (β : ℝ) (c : CoarseConfig n) : 0<secondDensity n β c:=
  directDensity_pos n 2 _ (fineDensity_pos (doubleIndex n) β) c

lemma integral_groupReplicaLaw (n : ℕ) (β : ℝ)
    (F : ReplicaSpace n → ℝ) (hF : Measurable F) (C : ℝ) (hFC : ∀p,‖F p‖≤C) :
    (∫p,F p ∂groupReplicaLaw n β)=∫c,∫v,F (c,v) ∂(groupConditionalLaw n β c).prod (groupConditionalLaw n β c)
      ∂directLaw n 2 (fineDensity (doubleIndex n) β) :=by
  rw [directLaw_eq_groupMarginal]
  exact integral_sharedReplicaLaw_bounded volume volume _ (continuous_logGroupDensity n β) F hF C hFC

abbrev PairField (n : ℕ) := Coordinate n → SU2 × SU2

def pairFieldEquiv (n : ℕ) : GroupField n × GroupField n ≃ᵐ PairField n :=
  (MeasurableEquiv.arrowProdEquivProdArrow SU2 SU2 (Coordinate n)).symm
lemma measurePreserving_pairFieldEquiv (n : ℕ) :
    MeasurePreserving (fun p : GroupField n × GroupField n => pairFieldEquiv n p)
      ((volume : Measure (GroupField n)).prod (volume : Measure (GroupField n)))
      (Measure.pi fun _ : Coordinate n => (volume : Measure SU2).prod (volume : Measure SU2)) :=
  (volume_measurePreserving_arrowProdEquivProdArrow SU2 SU2 (Coordinate n)).symm
lemma continuous_pairFieldEquiv (n : ℕ) : Continuous (pairFieldEquiv n) := by
  change Continuous (fun p : GroupField n × GroupField n => fun l => (p.1 l,p.2 l))
  fun_prop

/-- Both actual Wilson factors share the same retained field. -/
def pairWeight (n : ℕ) (β : ℝ) (c : CoarseConfig n) : C(PairField n,ℝ) :=
  ⟨fun v => groupWeight n β c (fun l => (v l).1)*
    groupWeight n β c (fun l => (v l).2),by
    apply Continuous.mul
    · exact (groupWeight n β c).continuous.comp (by fun_prop)
    · exact (groupWeight n β c).continuous.comp (by fun_prop)⟩
lemma pairWeight_pos (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : PairField n) : 0<pairWeight n β c v :=
  mul_pos (groupWeight_pos n β c _) (groupWeight_pos n β c _)

lemma integral_pairWeight (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    (∫v,pairWeight n β c v)=(secondDensity n β c)^2 := by
  change (∫v,pairWeight n β c v ∂Measure.pi fun _ : Coordinate n =>
    (volume : Measure SU2).prod (volume : Measure SU2))=_
  rw [←(measurePreserving_pairFieldEquiv n).integral_comp (pairFieldEquiv n).measurableEmbedding (pairWeight n β c)]
  change (∫p : GroupField n × GroupField n,groupWeight n β c p.1*
    groupWeight n β c p.2 ∂volume.prod volume)=_
  rw [integral_prod_mul,integral_groupWeight,pow_two]

def pairLogDensity (n : ℕ) (β : ℝ) (p : CoarseConfig n × PairField n) : ℝ :=
  logGroupDensity n β (p.1,fun l => (p.2 l).1)+logGroupDensity n β (p.1,fun l => (p.2 l).2)-
    Real.log (secondDensity n β p.1)
lemma continuous_pairLogDensity (n : ℕ) (β : ℝ) : Continuous (pairLogDensity n β) := by
  apply Continuous.sub
  · apply Continuous.add
    · exact (continuous_logGroupDensity n β).comp (by fun_prop)
    · exact (continuous_logGroupDensity n β).comp (by fun_prop)
  · exact ((secondDensity n β).continuous.comp continuous_fst).log (fun p => (secondDensity_pos n β p.1).ne')
lemma exp_pairLogDensity (n : ℕ) (β : ℝ) (p : CoarseConfig n × PairField n) :
    Real.exp (pairLogDensity n β p)=pairWeight n β p.1 p.2/secondDensity n β p.1 := by
  simp only [pairLogDensity,Real.exp_sub,Real.exp_add,logGroupDensity,
    Real.exp_log (groupWeight_pos n β _ _),Real.exp_log (secondDensity_pos n β _),pairWeight,ContinuousMap.coe_mk]

def pairReplicaLaw (n : ℕ) (β : ℝ) : Measure (CoarseConfig n × PairField n) :=
  (volume : Measure (CoarseConfig n × PairField n)).tilted (pairLogDensity n β)
instance pairReplicaLaw_probability (n : ℕ) (β : ℝ) : IsProbabilityMeasure (pairReplicaLaw n β) :=
  isProbabilityMeasure_tilted (IntegralKernel.integrable_continuous_fun _ (continuous_pairLogDensity n β).rexp)

lemma measurePreserving_pair_groupReplicaLaw (n : ℕ) (β : ℝ) :
    MeasurePreserving (fun p : CoarseConfig n × (GroupField n × GroupField n) => (p.1,pairFieldEquiv n p.2))
      (groupReplicaLaw n β) (pairReplicaLaw n β) := by
  have hm := (MeasurePreserving.id (volume : Measure (CoarseConfig n))).prod (measurePreserving_pairFieldEquiv n)
  have h:=measurePreserving_tilted_measurable hm (pairLogDensity n β) (continuous_pairLogDensity n β).measurable
  have he : pairLogDensity n β ∘ Prod.map id (pairFieldEquiv n)=
      sharedReplicaLogWeight volume (logGroupDensity n β) := by
    funext p
    simp only [Function.comp_apply,pairLogDensity,pairFieldEquiv,
      sharedReplicaLogWeight,fiberLogPartition_logGroupDensity]
    rfl
  rw [he] at h
  exact h

lemma integral_exp_pairLogDensity (n : ℕ) (β : ℝ) :
    (∫p,Real.exp (pairLogDensity n β p))=∫U,fineDensity (doubleIndex n) β U := by
  rw [Measure.volume_eq_prod,integral_prod _
    (IntegralKernel.integrable_continuous_fun _ (continuous_pairLogDensity n β).rexp)]
  simp_rw [exp_pairLogDensity,integral_div,integral_pairWeight]
  have he (c : CoarseConfig n) : (secondDensity n β c)^2/secondDensity n β c=secondDensity n β c := by
    rw [pow_two,mul_div_cancel_right₀ _ (secondDensity_pos n β c).ne']
  simp_rw [he]
  exact integral_directDensity n 2 (fineDensity (doubleIndex n) β)

/-- The joint law still has one inverse conditional partition, even after
pairing coordinates and reducing redundant gauge variables. -/
theorem pairReplicaLaw_eq (n : ℕ) (β : ℝ) :
    pairReplicaLaw n β=volume.withDensity (fun p => ENNReal.ofReal
      (pairWeight n β p.1 p.2/(secondDensity n β p.1*(∫U,fineDensity (doubleIndex n) β U)))) := by
  unfold pairReplicaLaw Measure.tilted
  rw [integral_exp_pairLogDensity]
  congr 1
  funext p
  rw [exp_pairLogDensity,div_div]

open WilsonPinnedIntegral WilsonBlockElimination CompactTransferGap WilsonBlockGauge
open WilsonLocalResponse

/-- The common mask is invariant under every coordinatewise replica exchange. -/
def pairBad (n : ℕ) (r : ℝ) (v : PairField n) : Finset (Coordinate n) := CoordinatePattern.bad (pairGood r) v
lemma pairBad_eq (n : ℕ) (r : ℝ) (c : CoarseConfig n) (v : PairField n) :
    pairBad n r v=replicaBad n r (c,((fun l=>(v l).1),(fun l=>(v l).2))) :=by
  ext l
  simp only [pairBad,replicaBad,CoordinatePattern.bad,Retained.pairGood,Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_prod]

def pairSwap (n : ℕ) (S : Finset (Coordinate n)) (v : PairField n) : PairField n :=
  fun l => if l∈S then (v l).swap else v l
lemma pairBad_swap (n : ℕ) (r : ℝ) (S : Finset (Coordinate n)) (v : PairField n) :
    pairBad n r (pairSwap n S v)=pairBad n r v := by
  ext l
  simp only [pairBad,CoordinatePattern.bad,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases hl : l∈S
  · change (if l∈S then (v l).swap else v l)∉pairGood r ↔ v l∉pairGood r
    rw [ite_eq_left hl]
    change (¬((v l).2∈chartBall r ∧ (v l).1∈chartBall r)) ↔
      ¬((v l).1∈chartBall r ∧ (v l).2∈chartBall r)
    exact not_congr and_comm
  · simp only [pairSwap,hl,↓reduceIte]
lemma measurePreserving_pairSwap (n : ℕ) (S : Finset (Coordinate n)) :
    MeasurePreserving (pairSwap n S) (volume : Measure (PairField n)) volume := by
  change MeasurePreserving (fun v : PairField n => fun l => if l∈S then (v l).swap else v l)
    (Measure.pi fun _ : Coordinate n => (su2Haar.prod su2Haar))
    (Measure.pi fun _ : Coordinate n => (su2Haar.prod su2Haar))
  apply measurePreserving_pi (fun _ : Coordinate n => (su2Haar.prod su2Haar))
    (fun _ : Coordinate n => (su2Haar.prod su2Haar))
    (f:=fun l (z : SU2 × SU2) => if l∈S then z.swap else z)
  intro l
  by_cases hl : l∈S
  · simp only [hl,↓reduceIte]
    exact Measure.measurePreserving_swap
  · simp only [hl,↓reduceIte]
    exact MeasurePreserving.id (su2Haar.prod su2Haar)

/-- Conditional pair law at one fixed retained background. -/
def pairConditionalLaw (n : ℕ) (β : ℝ) (c : CoarseConfig n) : Measure (PairField n) :=
  volume.tilted (fun v => Real.log (pairWeight n β c v))
instance pairConditionalLaw_probability (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    IsProbabilityMeasure (pairConditionalLaw n β c) := by
  apply isProbabilityMeasure_tilted
  simpa only [Real.exp_log (pairWeight_pos n β c _)] using (integrable_continuous volume (pairWeight n β c))

lemma measurePreserving_pair_conditionalLaw (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    MeasurePreserving (pairFieldEquiv n)
      ((groupConditionalLaw n β c).prod (groupConditionalLaw n β c))
      (pairConditionalLaw n β c) := by
  have hm:=measurePreserving_pairFieldEquiv n
  have h:=measurePreserving_tilted_measurable hm (fun v => Real.log (pairWeight n β c v))
    (pairWeight n β c).continuous.measurable.log
  have he : (fun v => Real.log (pairWeight n β c v)) ∘ pairFieldEquiv n=
      (fun p : GroupField n × GroupField n => logGroupDensity n β (c,p.1)+logGroupDensity n β (c,p.2)) := by
    funext p
    change Real.log (groupWeight n β c p.1*groupWeight n β c p.2)=_
    rw [Real.log_mul (groupWeight_pos n β c _).ne' (groupWeight_pos n β c _).ne']
    rfl
  rw [he] at h
  have hf:=sharedReplica_fiber (volume : Measure (GroupField n)) (logGroupDensity n β)
    (continuous_logGroupDensity n β) c
  change (volume.prod volume).tilted
    (fun p : GroupField n × GroupField n => (logGroupDensity n β (c,p.1)+logGroupDensity n β (c,p.2))+
      (-fiberLogPartition volume (logGroupDensity n β) c))=_ at hf
  rw [tilted_add_const] at hf
  rw [hf] at h
  exact h

/-- The paired conditional representation is exact before the coarse average. -/
theorem integral_pairReplicaLaw (n : ℕ) (β : ℝ)
    (F : CoarseConfig n × PairField n → ℝ) (hF : Measurable F) (C : ℝ) (hFC : ∀p,‖F p‖≤C) :
    (∫p,F p ∂pairReplicaLaw n β)=∫c,∫v,F (c,v) ∂pairConditionalLaw n β c ∂directLaw n 2 (fineDensity (doubleIndex n) β) := by
  have hm:=measurePreserving_pair_groupReplicaLaw n β
  have he:=integral_map (μ:=groupReplicaLaw n β) hm.measurable.aemeasurable hF.aestronglyMeasurable
  rw [hm.map_eq] at he
  rw [he,integral_groupReplicaLaw n β (fun p => F (p.1,pairFieldEquiv n p.2))
    (hF.comp hm.measurable) C (fun p => hFC (p.1,pairFieldEquiv n p.2))]
  apply integral_congr_ae
  apply ae_of_all
  intro c
  have hc:=measurePreserving_pair_conditionalLaw n β c
  have hcF : Measurable (fun v => F (c,v)) := hF.comp (measurable_const.prodMk measurable_id)
  have hcI:=integral_map (μ:=(groupConditionalLaw n β c).prod (groupConditionalLaw n β c))
    hc.measurable.aemeasurable hcF.aestronglyMeasurable
  rw [hc.map_eq] at hcI
  exact hcI.symm


/-- Exact elimination of a common good region, leaving the original pair
pattern and all held physical coordinates available. -/
def pairEliminatedWeight (n : ℕ) (β : ℝ) (c : CoarseConfig n) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (Coordinate n) → Finset (Coordinate n)) (v : PairField n) : ℝ :=
  let _ := pairGood_probability hr hrπ.le
  CoordinatePattern.eliminatedWeight (su2Haar.prod su2Haar) (pairGood r) s (pairWeight n β c) v

def pairEliminatedLaw (n : ℕ) (β : ℝ) (c : CoarseConfig n) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (Coordinate n) → Finset (Coordinate n)) : Measure (PairField n) :=
  volume.tilted (fun v => Real.log (pairEliminatedWeight n β c hr hrπ s v))

lemma integral_pairEliminatedWeight (n : ℕ) (β : ℝ) (c : CoarseConfig n) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (Coordinate n) → Finset (Coordinate n)) (hs : ∀B,Disjoint (s B) B) :
    (∫v,pairEliminatedWeight n β c hr hrπ s v)=(secondDensity n β c)^2 := by
  have := pairGood_probability hr hrπ.le
  have := pairBad_probability hr hrπ
  have h:=CoordinatePattern.integral_eliminatedWeight (su2Haar.prod su2Haar) (pairGood r)
    (measurableSet_pairGood hrπ.le) s hs (pairWeight n β c)
  have hμ : (Measure.pi fun _ : Coordinate n => su2Haar.prod su2Haar)=(volume : Measure (PairField n)) := rfl
  rw [hμ] at h
  exact h.trans (integral_pairWeight n β c)

lemma pairEliminatedLaw_probability (n : ℕ) (β : ℝ) (c : CoarseConfig n) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (Coordinate n) → Finset (Coordinate n)) : IsProbabilityMeasure (pairEliminatedLaw n β c hr hrπ s) := by
  have := pairGood_probability hr hrπ.le
  have := pairBad_probability hr hrπ
  exact CoordinatePattern.eliminatedLaw_probability _ _ (measurableSet_pairGood hrπ.le) s
    (pairWeight n β c) (pairWeight_pos n β c)

/-- Patternwise retained moments preserve the original conditional Wilson pair
law; the bad-coordinate reference is not split into independent replicas. -/
theorem setIntegral_pairEliminatedLaw_pattern (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : Finset (Coordinate n) → Finset (Coordinate n)) (hs : ∀B,Disjoint (s B) B)
    (F : C(PairField n,ℝ)) (B : Finset (Coordinate n)) (hF : DependsOn (s B)ᶜ F) :
    (∫v in {v | pairBad n r v=B},F v ∂pairEliminatedLaw n β c hr hrπ s)=
      ∫v in {v | pairBad n r v=B},F v ∂pairConditionalLaw n β c := by
  have := pairGood_probability hr hrπ.le
  have := pairBad_probability hr hrπ
  exact CoordinatePattern.setIntegral_eliminatedLaw_pattern _ _ (measurableSet_pairGood hrπ.le) s hs
    (pairWeight n β c) F (pairWeight_pos n β c) B hF
/-- The actual unnormalized shared-background density, including one inverse
conditional partition. -/
def jointPairWeight (n : ℕ) (β : ℝ) : C(CoarseConfig n × PairField n,ℝ) :=
  ⟨fun p => Real.exp (pairLogDensity n β p),(continuous_pairLogDensity n β).rexp⟩
lemma jointPairWeight_pos (n : ℕ) (β : ℝ) (p : CoarseConfig n × PairField n) :
    0<jointPairWeight n β p := Real.exp_pos _

/-- Exact joint law after the same selected good coordinates are integrated
in both replicas. The actual coarse marginal is retained. -/
def pairEliminatedReplicaLaw (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : CoarseConfig n → Finset (Coordinate n) → Finset (Coordinate n)) :
    Measure (CoarseConfig n × PairField n) :=
  let _ := pairGood_probability hr hrπ.le
  let _ := pairBad_probability hr hrπ
  CoordinatePattern.jointEliminatedLaw volume (su2Haar.prod su2Haar) (pairGood r) s (jointPairWeight n β)

lemma pairEliminatedReplicaLaw_probability (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : CoarseConfig n → Finset (Coordinate n) → Finset (Coordinate n))
    (hs : ∀B D,MeasurableSet {c | s c B=D}) : IsProbabilityMeasure (pairEliminatedReplicaLaw n β hr hrπ s) := by
  have := pairGood_probability hr hrπ.le
  have := pairBad_probability hr hrπ
  exact CoordinatePattern.jointEliminatedLaw_probability _ _ _ (measurableSet_pairGood hrπ.le)
    s hs (jointPairWeight n β) (jointPairWeight_pos n β)

lemma jointEliminatedWeight_eq_pair (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : CoarseConfig n → Finset (Coordinate n) → Finset (Coordinate n))
    (p : CoarseConfig n × PairField n) :
    let _ := pairGood_probability hr hrπ.le
    CoordinatePattern.jointEliminatedWeight (su2Haar.prod su2Haar) (pairGood r) s (jointPairWeight n β) p=
      pairEliminatedWeight n β p.1 hr hrπ (s p.1) p.2/secondDensity n β p.1 := by
  have := pairGood_probability hr hrπ.le
  dsimp only [CoordinatePattern.jointEliminatedWeight,CoordinatePattern.eliminatedWeight]
  simp only [average_apply,CoordinatePattern.fiberWeight,ContinuousMap.coe_mk,jointPairWeight,exp_pairLogDensity]
  rw [integral_div]
  rfl

theorem pairEliminatedReplicaLaw_eq (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : CoarseConfig n → Finset (Coordinate n) → Finset (Coordinate n))
    (hs : ∀B D,MeasurableSet {c | s c B=D}) (hsB : ∀c B,Disjoint (s c B) B) :
    pairEliminatedReplicaLaw n β hr hrπ s=volume.withDensity (fun p => ENNReal.ofReal
      (pairEliminatedWeight n β p.1 hr hrπ (s p.1) p.2/(secondDensity n β p.1*(∫U,fineDensity (doubleIndex n) β U)))) := by
  have := pairGood_probability hr hrπ.le
  have := pairBad_probability hr hrπ
  unfold pairEliminatedReplicaLaw CoordinatePattern.jointEliminatedLaw Measure.tilted
  simp only [Real.exp_log (CoordinatePattern.jointEliminatedWeight_pos
    (su2Haar.prod su2Haar) (pairGood r) s (jointPairWeight n β) (jointPairWeight_pos n β) _)]
  rw [CoordinatePattern.integral_jointEliminatedWeight volume (su2Haar.prod su2Haar) (pairGood r)
    (measurableSet_pairGood hrπ.le) s hs hsB (jointPairWeight n β)]
  change volume.withDensity (fun p => ENNReal.ofReal
    (CoordinatePattern.jointEliminatedWeight (su2Haar.prod su2Haar) (pairGood r) s (jointPairWeight n β) p/
      (∫p,jointPairWeight n β p)))=_
  change volume.withDensity (fun p => ENNReal.ofReal
    (CoordinatePattern.jointEliminatedWeight (su2Haar.prod su2Haar) (pairGood r) s (jointPairWeight n β) p/
      (∫p,Real.exp (pairLogDensity n β p))))=_
  rw [integral_exp_pairLogDensity]
  congr 1
  funext p
  rw [jointEliminatedWeight_eq_pair n β hr hrπ s p,div_div]

/-- Coarse events and exact pair patterns retain every held physical moment
under the actual generated joint law. -/
theorem setIntegral_pairEliminatedReplicaLaw_pattern (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi)
    (s : CoarseConfig n → Finset (Coordinate n) → Finset (Coordinate n))
    (hs : ∀B D,MeasurableSet {c | s c B=D}) (hsB : ∀c B,Disjoint (s c B) B)
    (F : C(CoarseConfig n × PairField n,ℝ)) (U : Set (CoarseConfig n)) (hU : MeasurableSet U)
    (B : Finset (Coordinate n)) (hF : ∀c,DependsOn (s c B)ᶜ (fun v => F (c,v))) :
    (∫p in U ×ˢ {v | pairBad n r v=B},F p ∂pairEliminatedReplicaLaw n β hr hrπ s)=
      ∫p in U ×ˢ {v | pairBad n r v=B},F p ∂pairReplicaLaw n β := by
  have := pairGood_probability hr hrπ.le
  have := pairBad_probability hr hrπ
  have h:=CoordinatePattern.setIntegral_jointEliminatedLaw_pattern volume (su2Haar.prod su2Haar)
    (pairGood r) (measurableSet_pairGood hrπ.le) s hs hsB (jointPairWeight n β) F
    (jointPairWeight_pos n β) U hU B hF
  have he : (fun p => Real.log (jointPairWeight n β p))=pairLogDensity n β := by
    funext p
    exact Real.log_exp _
  rw [he] at h
  exact h

def pairPlaquetteMark (n : ℕ) (β : ℝ) (p q : Plaquette 4 (doubleIndex (doubleIndex n))) :
    C(CoarseConfig n × PairField n,ℝ):=
  ⟨fun z=>(jointPlaquette n β p (z.1,fun l=>(z.2 l).1)-jointPlaquette n β p (z.1,fun l=>(z.2 l).2))*
    (jointPlaquette n β q (z.1,fun l=>(z.2 l).1)-jointPlaquette n β q (z.1,fun l=>(z.2 l).2)),by fun_prop⟩
lemma pairPlaquetteMark_coordinates (n : ℕ) (β : ℝ) (p q : Plaquette 4 (doubleIndex (doubleIndex n)))
    (z : ReplicaSpace n) :
    pairPlaquetteMark n β p q (z.1,pairFieldEquiv n z.2)=replicaPlaquetteMark n β p q z:=rfl
lemma fiberLogPartition_pairLogDensity (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    fiberLogPartition volume (pairLogDensity n β) c=Real.log (secondDensity n β c) := by
  unfold fiberLogPartition
  simp only [exp_pairLogDensity,integral_div,integral_pairWeight]
  congr 1
  field_simp [(secondDensity_pos n β c).ne']

lemma directLaw_eq_pairMarginal (n : ℕ) (β : ℝ) :
    directLaw n 2 (fineDensity (doubleIndex n) β)=fiberMarginal volume volume (pairLogDensity n β) := by
  rw [directLaw,normalizedLaw_eq_tilted_log volume (secondDensity n β) (secondDensity_pos n β)]
  unfold fiberMarginal
  congr 1
  funext c
  exact (fiberLogPartition_pairLogDensity n β c).symm

lemma pairEliminatedLaw_eq_jointFiber (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : CoarseConfig n → Finset (Coordinate n) → Finset (Coordinate n)) (c : CoarseConfig n) :
    let _:=pairGood_probability hr hrπ.le
    CoordinatePattern.eliminatedLaw (su2Haar.prod su2Haar) (pairGood r) (s c)
      (CoordinatePattern.fiberWeight (jointPairWeight n β) c)=pairEliminatedLaw n β c hr hrπ (s c) := by
  have :=pairGood_probability hr hrπ.le
  dsimp only
  have hQ (v : PairField n) : 0<pairEliminatedWeight n β c hr hrπ (s c) v :=
    CoordinatePattern.eliminatedWeight_pos (su2Haar.prod su2Haar) (pairGood r)
      (s c) (pairWeight n β c) (pairWeight_pos n β c) v
  have he : (fun v => Real.log (CoordinatePattern.eliminatedWeight (su2Haar.prod su2Haar)
      (pairGood r) (s c) (CoordinatePattern.fiberWeight (jointPairWeight n β) c) v))=
      fun v => Real.log (pairEliminatedWeight n β c hr hrπ (s c) v)+(-Real.log (secondDensity n β c)) := by
    funext v
    change Real.log (CoordinatePattern.jointEliminatedWeight (su2Haar.prod su2Haar)
      (pairGood r) s (jointPairWeight n β) (c,v))=_
    rw [jointEliminatedWeight_eq_pair n β hr hrπ s (c,v),Real.log_div (hQ v).ne' (secondDensity_pos n β c).ne']
    ring
  rw [CoordinatePattern.eliminatedLaw,he,tilted_add_const]
  rfl

/-- The generated joint law disintegrates over the original coarse Wilson law. -/
theorem integral_pairEliminatedReplicaLaw (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi)
    (s : CoarseConfig n → Finset (Coordinate n) → Finset (Coordinate n))
    (hs : ∀B D,MeasurableSet {c | s c B=D}) (hsB : ∀c B,Disjoint (s c B) B)
    (F : CoarseConfig n × PairField n → ℝ) (hF : Measurable F) (K : ℝ) (hFK : ∀p,‖F p‖≤K) :
    (∫p,F p ∂pairEliminatedReplicaLaw n β hr hrπ s)=
      ∫c,∫v,F (c,v) ∂pairEliminatedLaw n β c hr hrπ (s c) ∂directLaw n 2 (fineDensity (doubleIndex n) β) := by
  have :=pairGood_probability hr hrπ.le
  have :=pairBad_probability hr hrπ
  have h:=CoordinatePattern.integral_jointEliminatedLaw_disintegration_bounded volume (su2Haar.prod su2Haar)
    (pairGood r) (measurableSet_pairGood hrπ.le) s hs hsB (jointPairWeight n β) (jointPairWeight_pos n β) F hF K hFK
  have he : (fun p => Real.log (jointPairWeight n β p))=pairLogDensity n β := by
    funext p
    exact Real.log_exp _
  rw [he] at h
  calc
    _ =(∫c,∫v,F (c,v) ∂CoordinatePattern.eliminatedLaw (su2Haar.prod su2Haar) (pairGood r)
      (s c) (CoordinatePattern.fiberWeight (jointPairWeight n β) c)
      ∂fiberMarginal volume volume (pairLogDensity n β)) := h
    _ =_ := by
      rw [directLaw_eq_pairMarginal]
      apply integral_congr_ae
      exact ae_of_all _ (fun c => congrArg (fun μ : Measure (PairField n) => ∫v,F (c,v) ∂μ)
        (pairEliminatedLaw_eq_jointFiber n β hr hrπ s c))

theorem integral_pairEliminatedReplicaLaw_retained (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi)
    (s : CoarseConfig n → Finset (Coordinate n) → Finset (Coordinate n))
    (hs : ∀B D,MeasurableSet {c | s c B=D}) (hsB : ∀c B,Disjoint (s c B) B)
    (F : C(CoarseConfig n × PairField n,ℝ)) (hF : ∀c B,DependsOn (s c B)ᶜ (fun v => F (c,v))) :
    (∫p,F p ∂pairEliminatedReplicaLaw n β hr hrπ s)=∫p,F p ∂pairReplicaLaw n β := by
  have :=pairGood_probability hr hrπ.le
  have :=pairBad_probability hr hrπ
  have h:=CoordinatePattern.integral_jointEliminatedLaw volume (su2Haar.prod su2Haar) (pairGood r)
    (measurableSet_pairGood hrπ.le) s hs hsB (jointPairWeight n β) F (jointPairWeight_pos n β) hF
  have he : (fun p => Real.log (jointPairWeight n β p))=pairLogDensity n β := by
    funext p
    exact Real.log_exp _
  rw [he] at h
  exact h

lemma pairPlaquetteMark_local (n : ℕ) (β : ℝ) (p q : Plaquette 4 (doubleIndex (doubleIndex n)))
    (K : Finset (Coordinate n)) (hp : coordinateSupport n p⊆K) (hq : coordinateSupport n q⊆K)
    (c : CoarseConfig n) : DependsOn K (fun v => pairPlaquetteMark n β p q (c,v)) := by
  intro v w hvw
  have he (a : Plaquette 4 (doubleIndex (doubleIndex n))) (ha : coordinateSupport n a⊆K) (i : Bool) :
      groupPlaquette n β c a (fun l => if i then (v l).1 else (v l).2)=
        groupPlaquette n β c a (fun l => if i then (w l).1 else (w l).2) := by
    apply groupPlaquette_local n β c a
    intro l hl
    rw [hvw l (ha hl)]
  have hp1:=he p hp true
  have hp2:=he p hp false
  have hq1:=he q hq true
  have hq2:=he q hq false
  simp only [↓reduceIte,Bool.false_eq_true] at hp1 hp2 hq1 hq2
  change (groupPlaquette n β c p (fun l => (v l).1)-
      groupPlaquette n β c p (fun l => (v l).2))*
    (groupPlaquette n β c q (fun l => (v l).1)-
      groupPlaquette n β c q (fun l => (v l).2))=_
  rw [hp1,hp2,hq1,hq2]
  rfl

theorem pairPlaquetteMark_second_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (p q : Plaquette 4 (doubleIndex (doubleIndex n))) :
    (∫z,(pairPlaquetteMark n β p q z)^2 ∂pairReplicaLaw n β)≤Retained.replicaMarkBudget^2 := by
  have hm:=measurePreserving_pair_groupReplicaLaw n β
  have h:=integral_map (μ:=groupReplicaLaw n β) hm.measurable.aemeasurable
    ((pairPlaquetteMark n β p q)^2).continuous.aestronglyMeasurable
  rw [hm.map_eq] at h
  simp only [ContinuousMap.pow_apply,pairPlaquetteMark_coordinates] at h
  rw [h]
  exact replicaPlaquetteMark_second_le n hβ p q

theorem pairEliminatedReplicaLaw_mark_second_le (n : ℕ) {β : ℝ} (hβ : 0<β) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (p q : Plaquette 4 (doubleIndex (doubleIndex n))) (K : Finset (Coordinate n))
    (hp : coordinateSupport n p⊆K) (hq : coordinateSupport n q⊆K) :
    (∫z,(pairPlaquetteMark n β p q z)^2 ∂pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K))≤
      Retained.replicaMarkBudget^2 := by
  have h:=integral_pairEliminatedReplicaLaw_retained n β hr hrπ (relativeMarkedGoodRegion n K)
    (measurable_relativeMarkedGoodRegion n K) (relativeMarkedGoodRegion_disjoint n K)
    ((pairPlaquetteMark n β p q)^2) (fun c B => ?_)
  · simp only [ContinuousMap.pow_apply] at h
    rw [h]
    exact pairPlaquetteMark_second_le n hβ p q
  · intro v w hvw
    change (pairPlaquetteMark n β p q (c,v))^2=(pairPlaquetteMark n β p q (c,w))^2
    exact congrArg (fun a : ℝ => a^2) ((pairPlaquetteMark_local n β p q K hp hq c).mono (relativeMarkedGoodRegion_holds n K B c) v w hvw)

theorem pairEliminatedReplicaLaw_event (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (s : CoarseConfig n → Finset (Coordinate n) → Finset (Coordinate n))
    (hs : ∀B D,MeasurableSet {c | s c B=D}) (hsB : ∀c B,Disjoint (s c B) B)
    (U : Set (CoarseConfig n)) (hU : MeasurableSet U) (Q : Finset (Coordinate n) → Prop) :
    pairEliminatedReplicaLaw n β hr hrπ s (U ×ˢ {v | Q (pairBad n r v)})=
      pairReplicaLaw n β (U ×ˢ {v | Q (pairBad n r v)}) := by
  have :=pairGood_probability hr hrπ.le
  have :=pairBad_probability hr hrπ
  have h:=CoordinatePattern.measure_jointEliminatedLaw_event volume (su2Haar.prod su2Haar)
    (pairGood r) (measurableSet_pairGood hrπ.le) s hs hsB (jointPairWeight n β) (jointPairWeight_pos n β) U hU Q
  have he : (fun p => Real.log (jointPairWeight n β p))=pairLogDensity n β := by
    funext p
    exact Real.log_exp _
  rw [he] at h
  exact h


def retainedCurvatureEvent (n : ℕ) (β ρ : ℝ) (T : Finset (CurvatureWitness n)) : Set (CoarseConfig n):=
  {c | ∀w∈T,curvatureThreshold ρ≤β*plaquetteAction (witnessCoarseLabel w) c}
lemma measurableSet_retainedCurvatureEvent (n : ℕ) (β ρ : ℝ) (T : Finset (CurvatureWitness n)) :
    MeasurableSet (retainedCurvatureEvent n β ρ T):=by
  have hm:=T.measurableSet_biInter (fun w _=>measurableSet_le (measurable_const (a:=curvatureThreshold ρ))
    ((plaquetteAction (witnessCoarseLabel w)).continuous.measurable.const_mul β))
  simpa only [retainedCurvatureEvent,←Set.ofPred_forall] using hm

lemma measurableSet_pairBad_subset (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi) (S : Finset (Coordinate n)) :
    MeasurableSet {v : PairField n | S⊆pairBad n r v} :=by
  have hm : Measurable (pairBad n r):=measurable_to_countable'
    (CoordinatePattern.measurableSet_bad (measurableSet_pairGood hrπ))
  exact (Set.to_countable {B : Finset (Coordinate n) | S⊆B}).measurableSet.preimage hm

/-- The common pair mask and both curvature witness families are paid under
one exact coarse average. The factor 512 records the retained-label overlap. -/
theorem pairReplica_bad_tail_le (n : ℕ) {β ρ r : ℝ} (hβ : 0<β) (hρ : 0≤ρ)
    (hr : 0<r) (hrπ : r≤Real.pi) (hthermal : coordinateThreshold ρ≤β*r^2)
    (S : Finset (Coordinate n)) (T : Finset (CurvatureWitness n)) :
    (pairReplicaLaw n β).real (retainedCurvatureEvent n β ρ T ×ˢ {v | S⊆pairBad n r v})≤
      Real.exp (-(ρ/512)*((S.card:ℝ)+(T.card:ℝ))) :=by
  let E:=retainedCurvatureEvent n β ρ T ×ˢ {v | S⊆pairBad n r v}
  have hE : MeasurableSet E:=(measurableSet_retainedCurvatureEvent n β ρ T).prod
    (measurableSet_pairBad_subset n hrπ S)
  have hm:=measurePreserving_pair_groupReplicaLaw n β
  have he : (pairReplicaLaw n β).real E=(groupReplicaLaw n β).real
      {z | (z.1,pairFieldEquiv n z.2)∈E}:=by
    rw [measureReal_def,←hm.map_eq,Measure.map_apply hm.measurable hE]
    rfl
  change (pairReplicaLaw n β).real E≤_
  rw [he]
  have htail:=replicaBad_tail_le n hβ hr hthermal S.toLeft S.toRight (T.image witnessCoarseLabel)
  apply le_trans ?_ (htail.trans ?_)
  · apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro z hz
    have hbad : S⊆replicaBad n r z:=by
      have hh:=hz.2
      change S⊆pairBad n r (pairFieldEquiv n z.2) at hh
      rw [pairBad_eq n r z.1 (pairFieldEquiv n z.2)] at hh
      exact hh
    refine ⟨?_,?_,?_⟩
    · intro l hl
      exact hbad (Finset.mem_toLeft.mp hl)
    · intro l hl
      exact hbad (Finset.mem_toRight.mp hl)
    · intro p hp
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hp
      exact hz.1 w hw
  · apply Real.exp_le_exp.mpr
    have hST : (S.card:ℝ)+(T.card:ℝ)≤512*((S.toLeft.card:ℝ)+S.toRight.card+(T.image witnessCoarseLabel).card):=by
      have hT:=card_witnessCoarseLabel_image n T
      have hS:=Finset.card_toLeft_add_card_toRight (u:=S)
      exact_mod_cast (show S.card+T.card≤512*(S.toLeft.card+S.toRight.card+(T.image witnessCoarseLabel).card) by omega)
    nlinarith [mul_nonneg hρ (sub_nonneg.mpr hST)]

theorem pairEliminatedReplicaLaw_bad_tail_le (n : ℕ) {β ρ r : ℝ} (hβ : 0<β) (hρ : 0≤ρ)
    (hr : 0<r) (hrπ : r<Real.pi) (hthermal : coordinateThreshold ρ≤β*r^2)
    (s : CoarseConfig n → Finset (Coordinate n) → Finset (Coordinate n))
    (hs : ∀B D,MeasurableSet {c | s c B=D}) (hsB : ∀c B,Disjoint (s c B) B)
    (S : Finset (Coordinate n)) (T : Finset (CurvatureWitness n)) :
    (pairEliminatedReplicaLaw n β hr hrπ s).real
      (retainedCurvatureEvent n β ρ T ×ˢ {v | S⊆pairBad n r v})≤
        Real.exp (-(ρ/512)*((S.card:ℝ)+(T.card:ℝ))) :=by
  rw [measureReal_def,pairEliminatedReplicaLaw_event n β hr hrπ s hs hsB
    (retainedCurvatureEvent n β ρ T) (measurableSet_retainedCurvatureEvent n β ρ T) (fun B=>S⊆B)]
  exact pairReplica_bad_tail_le n hβ hρ hr hrπ.le hthermal S T

/-- Protected integration preserves the physical fourth-moment payment.
The absolute mark therefore pays the square-root witness tail. -/
theorem pairEliminatedReplicaLaw_marked_bad_tail_le (n : ℕ) {β ρ r : ℝ} (hβ : 0<β) (hρ : 0≤ρ)
    (hr : 0<r) (hrπ : r<Real.pi) (hthermal : coordinateThreshold ρ≤β*r^2)
    (p q : Plaquette 4 (doubleIndex (doubleIndex n))) (K : Finset (Coordinate n))
    (hp : coordinateSupport n p⊆K) (hq : coordinateSupport n q⊆K)
    (S : Finset (Coordinate n)) (T : Finset (CurvatureWitness n)) :
    ((pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K)).withDensity
      (fun z=>ENNReal.ofReal |pairPlaquetteMark n β p q z|)).real
      (retainedCurvatureEvent n β ρ T ×ˢ {v | S⊆pairBad n r v})≤
        Retained.replicaMarkBudget*Real.exp (-(ρ/1024)*((S.card:ℝ)+(T.card:ℝ))) :=by
  have :=pairEliminatedReplicaLaw_probability n β hr hrπ (relativeMarkedGoodRegion n K)
    (measurable_relativeMarkedGoodRegion n K)
  have hF : MemLp (pairPlaquetteMark n β p q) 2
      (pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K)):=
    MemLp.of_bound (pairPlaquetteMark n β p q).continuous.measurable.aestronglyMeasurable
      ‖pairPlaquetteMark n β p q‖ (ae_of_all _ (pairPlaquetteMark n β p q).norm_coe_le_norm)
  apply abs_marked_measure_tail_le _ hF Retained.replicaMarkBudget_pos.le (Real.exp_pos _).le
    (pairEliminatedReplicaLaw_mark_second_le n hβ hr hrπ p q K hp hq) _
    ((measurableSet_retainedCurvatureEvent n β ρ T).prod (measurableSet_pairBad_subset n hrπ.le S))
  apply (pairEliminatedReplicaLaw_bad_tail_le n hβ hρ hr hrπ hthermal (relativeMarkedGoodRegion n K)
    (measurable_relativeMarkedGoodRegion n K) (relativeMarkedGoodRegion_disjoint n K) S T).trans_eq
  rw [←Real.exp_nat_mul]
  congr 1
  ring


lemma card_coordinateBall_le_weighted {n : ℕ} {a : ℝ} (ha : 0<a) (t : ℝ) (j : Coordinate n) :
    ((coordinateBall t j).card:ℝ)≤Real.exp (a*t)*exponentialVolumeBound 4 a := by
  calc
    _ =∑k∈coordinateBall t j,(1:ℝ) := by simp
    _ ≤∑k∈coordinateBall t j,Real.exp (a*t)*Real.exp (-a*dist (coordinatePosition n j) (coordinatePosition n k)) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [←Real.exp_add]
      exact Real.one_le_exp (by nlinarith [(Finset.mem_filter.mp hk).2])
    _ ≤∑k : Coordinate n,Real.exp (a*t)*Real.exp (-a*dist (coordinatePosition n j) (coordinatePosition n k)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    _ =Real.exp (a*t)*(∑k : Coordinate n,Real.exp (-a*dist (coordinatePosition n j) (coordinatePosition n k))) := (Finset.mul_sum _ _ _).symm
    _ ≤_ := mul_le_mul_of_nonneg_left (sum_exp_coordinate_dist_le n ha j) (Real.exp_nonneg _)

/-- Both the number of centers touching a link and the full hyperedge sizes
are paid in a spatial row norm. -/
lemma sum_coordinateBall_card_incidence_le (n : ℕ) {a : ℝ} (ha : 0<a) (t : ℝ) (x : Coordinate n) :
    (∑j : Coordinate n,if x∈coordinateBall t j then ((coordinateBall t j).card:ℝ) else 0)≤
      (Real.exp (a*t)*exponentialVolumeBound 4 a)^2 := by
  let C := Real.exp (a*t)*exponentialVolumeBound 4 a
  have hC : 0≤C := by
    dsimp only [C,exponentialVolumeBound];positivity
  have he : (Finset.univ.filter (fun j : Coordinate n => x∈coordinateBall t j))=coordinateBall t x := by
    ext j
    simp only [coordinateBall,Finset.mem_filter,Finset.mem_univ,true_and,dist_comm]
  calc
    _ ≤∑j : Coordinate n,if x∈coordinateBall t j then C else 0 := by
      apply Finset.sum_le_sum
      intro j hj
      split_ifs
      · exact card_coordinateBall_le_weighted ha t j
      · exact le_rfl
    _ =((coordinateBall t x).card:ℝ)*C := by rw [←Finset.sum_filter,he];simp
    _ ≤C*C := mul_le_mul_of_nonneg_right (card_coordinateBall_le_weighted ha t x) hC
    _ =_ := by ring

/-- A geometric shell envelope pays the complete support-incidence norm,
without any dependence on the finite truncation or torus volume. -/
theorem shell_support_row_le_of_rate (n : ℕ) {a : ℝ} (ha : 0<a) {R H : ℝ} (hH : 0≤H) (w : ℕ → ℝ)
    (hw : ∀m,0≤w m) (hbound : ∀m,w m≤H*Real.exp (-(a/2)*(R+(m:ℝ))))
    (x : Coordinate n) (N : ℕ) :
    (∑m∈Finset.range N,∑j : Coordinate n,if x∈coordinateBall (R+(m:ℝ)+3) j then
      ((coordinateBall (R+(m:ℝ)+3) j).card:ℝ)*Real.exp ((a/16)*(2*(R+(m:ℝ)+3)))*w m else 0)≤
      H*(exponentialVolumeBound 4 (a/16))^2*Real.exp (3*a/4)*
        Real.exp (-(a/4)*R)/(1-Real.exp (-a/4)) := by
  let K := H*(exponentialVolumeBound 4 (a/16))^2*Real.exp (3*a/4)*
    Real.exp (-(a/4)*R)
  have hK : 0≤K := by dsimp [K];positivity
  have hterm (m : ℕ) :
      (∑j : Coordinate n,if x∈coordinateBall (R+(m:ℝ)+3) j then
        ((coordinateBall (R+(m:ℝ)+3) j).card:ℝ)*Real.exp ((a/16)*(2*(R+(m:ℝ)+3)))*w m else 0)≤
        K*(Real.exp (-a/4))^m := by
    let t := R+(m:ℝ)+3
    have he : (∑j : Coordinate n,if x∈coordinateBall t j then
        ((coordinateBall t j).card:ℝ)*Real.exp ((a/16)*(2*t))*w m else 0)=
        (∑j : Coordinate n,if x∈coordinateBall t j then ((coordinateBall t j).card:ℝ) else 0)*
          (Real.exp ((a/16)*(2*t))*w m) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      split_ifs <;> ring
    rw [he]
    apply (mul_le_mul_of_nonneg_right (sum_coordinateBall_card_incidence_le n (div_pos ha (by norm_num : (0:ℝ)<16)) t x)
      (mul_nonneg (Real.exp_nonneg _) (hw m))).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbound m) (Real.exp_nonneg _)) (sq_nonneg _)).trans_eq
    have hexp : (Real.exp ((a/16)*t))^2*Real.exp ((a/16)*(2*t))*
        Real.exp (-(a/2)*(R+(m:ℝ)))=
        Real.exp (3*a/4)*Real.exp (-(a/4)*R)*
          (Real.exp (-a/4))^m := by
      rw [←Real.exp_nat_mul,←Real.exp_nat_mul]
      simp only [←Real.exp_add]
      congr 1
      dsimp only [t]
      ring
    calc
      _ = H*(exponentialVolumeBound 4 (a/16))^2*
        ((Real.exp ((a/16)*t))^2*Real.exp ((a/16)*(2*t))*
          Real.exp (-(a/2)*(R+(m:ℝ)))) := by ring
      _ = _ := by rw [hexp];dsimp only [K];ring
  apply (Finset.sum_le_sum (fun m _ => hterm m)).trans
  rw [←Finset.mul_sum]
  have hq0 : 0≤Real.exp (-a/4) := (Real.exp_pos _).le
  have hq : Real.exp (-a/4)<1 := Real.exp_lt_one_iff.mpr (by linarith [ha])
  have hg : (∑m∈Finset.range N,(Real.exp (-a/4))^m)≤1/(1-Real.exp (-a/4)) := by
    apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
    have hh := geom_sum_mul (Real.exp (-a/4)) N
    nlinarith [pow_nonneg hq0 N]
  exact (mul_le_mul_of_nonneg_left hg hK).trans_eq (by dsimp [K];ring)


lemma coordinateBall_dist_le {n : ℕ} {t : ℝ} (j : Coordinate n) {x y : Coordinate n}
    (hx : x∈coordinateBall t j) (hy : y∈coordinateBall t j) :
    dist (coordinatePosition n x) (coordinatePosition n y)≤2*t:=by
  have h1:=(Finset.mem_filter.mp hx).2
  have h2:=(Finset.mem_filter.mp hy).2
  have h:=dist_triangle (coordinatePosition n x) (coordinatePosition n j) (coordinatePosition n y)
  rw [dist_comm (coordinatePosition n j) (coordinatePosition n x)] at h1
  linarith
lemma coordinate_shell_cover (n : ℕ) {R : ℝ} (hR : 0≤R) (j k : Coordinate n) :
    dist (coordinatePosition n j) (coordinatePosition n k)≤R+((2*(n+3):ℕ):ℝ):=by
  have h:=dist_link_le_half_period (coordinatePosition n j) (coordinatePosition n k)
  norm_num only [doubleIndex,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h ⊢
  linarith

lemma coordinateSupport_eq (n : ℕ) (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
    coordinateSupport n p=(coTreePlaquetteSupport (lowerPlaquette p)).disjSum (coTreePlaquetteSupport p):=by
  ext j
  cases j <;> simp [coordinateSupport,coTreePlaquetteSupport]
lemma card_coordinateSupport_le (n : ℕ) (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
    (coordinateSupport n p).card≤8:=by
  rw [coordinateSupport_eq,Finset.card_disjSum]
  have h1:=card_coTreePlaquetteSupport_le (lowerPlaquette p)
  have h2:=card_coTreePlaquetteSupport_le p
  omega

lemma bridge_tile_dist_le (n : ℕ) (p : Plaquette 4 (doubleIndex n)) :
    dist (blockPlaquetteBridge p) (linkAt (blockPlaquetteTile p (1,1)) 0)≤2:=by
  have he : blockPlaquetteBridge p=linkAt (blockPlaquetteTile p (0,1)) 0:=by
    simp [blockPlaquetteBridge,linkAt,blockPlaquetteTile]
  rw [he]
  change dist ((blockPlaquetteTile p (0,1)).1,p.2.1.1) ((blockPlaquetteTile p (1,1)).1,p.2.1.1)≤2
  rw [blockPlaquetteTile_eq_embed,blockPlaquetteTile_eq_embed]
  exact dist_embed_le_two _ _ _ _ _
lemma curvatureSupport_position_dist_le (n : ℕ) (w : CurvatureWitness n) (j : Coordinate n)
    (hj : j∈curvatureSupport n w) :
    dist (coordinatePosition n j) (linkAt (witnessFinePlaquette w) 0)≤5:=by
  cases w with
  | inl p=>exact coordinateSupport_position_dist_le n p j hj
  | inr p=>
    have h1:=(Finset.mem_filter.mp hj).2
    have h2:=bridge_tile_dist_le n p
    have h:=dist_triangle (coordinatePosition n j) (blockPlaquetteBridge p) (linkAt (blockPlaquetteTile p (1,1)) 0)
    change dist (coordinatePosition n j) (linkAt (blockPlaquetteTile p (1,1)) 0)≤5
    linarith
lemma curvatureSupport_dist_le (n : ℕ) (w : CurvatureWitness n) {j k : Coordinate n}
    (hj : j∈curvatureSupport n w) (hk : k∈curvatureSupport n w) :
    dist (coordinatePosition n j) (coordinatePosition n k)≤10:=by
  have h1:=curvatureSupport_position_dist_le n w j hj
  have h2:=curvatureSupport_position_dist_le n w k hk
  have h:=dist_triangle (coordinatePosition n j) (linkAt (witnessFinePlaquette w) 0) (coordinatePosition n k)
  rw [dist_comm (linkAt (witnessFinePlaquette w) 0)] at h
  linarith

lemma sum_witnessFinePlaquette_le (n : ℕ)
    (f : Plaquette 4 (doubleIndex (doubleIndex n)) → ℝ) (hf : ∀p,0≤f p) :
    (∑w : CurvatureWitness n,f (witnessFinePlaquette w))≤2*∑p,f p:=by
  let g : Plaquette 4 (doubleIndex n) → Plaquette 4 (doubleIndex (doubleIndex n)):=fun p=>blockPlaquetteTile p (1,1)
  have hg : Function.Injective g:=by
    intro p q he
    have hh : (p,((1,1):Fin 2 × Fin 2))=(q,((1,1):Fin 2 × Fin 2)):=
      @blockPlaquetteTile_injective (doubleIndex n) (p,(1,1)) (q,(1,1)) he
    exact congrArg Prod.fst hh
  have hs : (∑p : Plaquette 4 (doubleIndex n),f (g p))≤∑p,f p:=by
    rw [←Finset.sum_image (fun p _ q _ he=>hg he)]
    exact Finset.sum_le_univ_sum_of_nonneg hf
  rw [Fintype.sum_sum_type]
  change (∑p : Plaquette 4 (doubleIndex (doubleIndex n)),f p)+(∑p : Plaquette 4 (doubleIndex n),f (g p))≤_
  linarith

lemma sum_exp_witness_dist_le (n : ℕ) {a : ℝ} (ha : 0<a) (x : Link 4 (doubleIndex (doubleIndex n))) :
    (∑w : CurvatureWitness n,Real.exp (-a*dist x (linkAt (witnessFinePlaquette w) 0)))≤32*exponentialVolumeBound 4 a:=by
  have hw:=sum_witnessFinePlaquette_le n (fun p=>Real.exp (-a*dist x (linkAt p 0))) (fun _=>Real.exp_nonneg _)
  have hp:=sum_linkAt_weight_le (fun l : Link 4 (doubleIndex (doubleIndex n))=>Real.exp (-a*dist x l))
    (fun _=>Real.exp_nonneg _) (0:Fin 4)
  norm_num only [Nat.cast_ofNat] at hp
  have hx:=sum_exp_dist_le (by norm_num : 0<4) ha x
  linarith

lemma sum_exp_position_dist_le (n : ℕ) {a : ℝ} (ha : 0<a) (x : Link 4 (doubleIndex (doubleIndex n))) :
    (∑j : Coordinate n,Real.exp (-a*dist x (coordinatePosition n j)))≤exponentialVolumeBound 4 a:=by
  apply le_trans _ (sum_exp_dist_le (by norm_num : 0<4) ha x)
  exact Finset.sum_le_sum_of_injOn (coordinatePosition n)
    (fun j _ k _ he=>coordinatePosition_injective n he) (Finset.subset_univ _)
    (fun _ _=>le_rfl) (fun _ _ _=>Real.exp_nonneg _)

lemma card_coordinate_set_le {n : ℕ} {a : ℝ} (ha : 0<a) (t : ℝ)
    (x : Link 4 (doubleIndex (doubleIndex n))) (S : Finset (Coordinate n))
    (hS : ∀j∈S,dist x (coordinatePosition n j)≤t) :
    (S.card:ℝ)≤Real.exp (a*t)*exponentialVolumeBound 4 a:=by
  calc
    _ =∑j∈S,(1:ℝ):=by simp
    _ ≤∑j∈S,Real.exp (a*t)*Real.exp (-a*dist x (coordinatePosition n j)):=by
      apply Finset.sum_le_sum
      intro j hj
      rw [←Real.exp_add]
      exact Real.one_le_exp (by nlinarith [hS j hj])
    _ ≤∑j : Coordinate n,Real.exp (a*t)*Real.exp (-a*dist x (coordinatePosition n j)):=
      Finset.sum_le_univ_sum_of_nonneg (fun j=>by positivity)
    _ =Real.exp (a*t)*(∑j : Coordinate n,Real.exp (-a*dist x (coordinatePosition n j))):=
      (Finset.mul_sum _ _ _).symm
    _ ≤_:=mul_le_mul_of_nonneg_left (sum_exp_position_dist_le n ha x) (Real.exp_nonneg _)

lemma curvatureBall_position_dist_le (n : ℕ) (w : CurvatureWitness n) {t : ℝ} {j : Coordinate n}
    (hj : j∈(curvatureSupport n w).biUnion (coordinateBall t)) :
    dist (linkAt (witnessFinePlaquette w) 0) (coordinatePosition n j)≤t+5:=by
  obtain ⟨k,hk,hj⟩:=Finset.mem_biUnion.mp hj
  have hd:=curvatureSupport_position_dist_le n w k hk
  have hb:=(Finset.mem_filter.mp hj).2
  have ht:=dist_triangle (linkAt (witnessFinePlaquette w) 0) (coordinatePosition n k) (coordinatePosition n j)
  rw [dist_comm (coordinatePosition n k) (linkAt (witnessFinePlaquette w) 0)] at hd
  linarith

lemma sum_curvatureBall_card_incidence_le (n : ℕ) {a : ℝ} (ha : 0<a) (t : ℝ) (x : Coordinate n) :
    (∑w : CurvatureWitness n,if x∈(curvatureSupport n w).biUnion (coordinateBall t) then
      (((curvatureSupport n w).biUnion (coordinateBall t)).card:ℝ) else 0)≤
      32*(Real.exp (a*(t+5))*exponentialVolumeBound 4 a)^2:=by
  let C:=Real.exp (a*(t+5))*exponentialVolumeBound 4 a
  have hC : 0≤C:=by dsimp [C,exponentialVolumeBound];positivity
  have hc (w : CurvatureWitness n) : (((curvatureSupport n w).biUnion (coordinateBall t)).card:ℝ)≤C:=
    card_coordinate_set_le ha (t+5) _ _ (fun j hj=>curvatureBall_position_dist_le n w hj)
  calc
    _ ≤∑w : CurvatureWitness n,C*(Real.exp (a*(t+5))*Real.exp (-a*dist (coordinatePosition n x) (linkAt (witnessFinePlaquette w) 0))):=by
      apply Finset.sum_le_sum
      intro w _
      split_ifs with hw
      · have hd:=curvatureBall_position_dist_le n w hw
        rw [dist_comm] at hd
        have he : 1≤Real.exp (a*(t+5))*Real.exp (-a*dist (coordinatePosition n x) (linkAt (witnessFinePlaquette w) 0)):=by
          rw [←Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        exact (hc w).trans (le_mul_of_one_le_right hC he)
      · positivity
    _ =(C*Real.exp (a*(t+5)))*(∑w : CurvatureWitness n,Real.exp (-a*dist (coordinatePosition n x) (linkAt (witnessFinePlaquette w) 0))):=by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro w _;ring
    _ ≤(C*Real.exp (a*(t+5)))*(32*exponentialVolumeBound 4 a):=
      mul_le_mul_of_nonneg_left (sum_exp_witness_dist_le n ha _) (by positivity)
    _ =_:=by dsimp only [C];ring


end Mettapedia.QuantumTheory.YangMills.SU2WilsonLargeField.TwoScale

/-! ## Spatial reconstruction at the second generated scale -/

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonLargeField.TwoScale
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonBlockPilot SU2WilsonCoordinates WilsonPatchGeometry
open SU2WilsonAssembly SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open CompactTransferGap WilsonBlockElimination WilsonPinnedIntegral WilsonLocalResponse
open Mettapedia.ProbabilityTheory.ConditionalMoments Mettapedia.ProbabilityTheory.FiniteWitnesses
open SU2WilsonSmallField.TwoScale
open SU2WilsonSmallField.Spatial (compactZero)
local instance (n : ℕ) : Fintype (Coordinate n) :=
  ⟨Finset.univ.disjSum Finset.univ,by rintro (i|i) <;> simp⟩

open Mettapedia.ProbabilityTheory.LogConcave
open SU2WilsonSmallField (log_productJacobian_freeze_finset)
open SU2WilsonSmallField.Spatial (haarReferenceLogRatio)
open Retained (pairGood measurableSet_pairGood cond_pairGood pairGood_probability pairBad_probability)

open Mettapedia.Combinatorics.PolymerGas


abbrev ReconstructionShell (n : ℕ):=Coordinate n × Fin (2*(n+3))
lemma mem_patternGoodRegion_compl (n : ℕ) (B : Finset (Coordinate n)) (j : Coordinate n) :
    j∈(patternGoodRegion n B)ᶜ ↔ ∃k∈coordinateBall 10 j,k∈B:=by
  simp only [Finset.mem_compl,patternGoodRegion,Finset.mem_filter,Finset.mem_univ,true_and,
    not_forall,not_lt,coordinateBall,exists_prop]
  constructor
  · rintro ⟨k,hk,hd⟩
    exact ⟨k,hd,hk⟩
  · rintro ⟨k,hk,hB⟩
    exact ⟨k,hB,hk⟩
lemma markedGoodRegion_subset (n : ℕ) (K B : Finset (Coordinate n)) :
    markedGoodRegion n K B⊆patternGoodRegion n B:=Finset.sdiff_subset
lemma markedGoodRegion_compl (n : ℕ) (K B : Finset (Coordinate n)) :
    (markedGoodRegion n K B)ᶜ=(patternGoodRegion n B)ᶜ∪K:=by
  ext l
  simp only [markedGoodRegion,Finset.mem_compl,Finset.mem_sdiff,Finset.mem_union]
  tauto
lemma coordinateBall_translate_subset {n : ℕ} (j k : Coordinate n) {d : ℝ}
    (hd : dist (coordinatePosition n j) (coordinatePosition n k)≤d) {t : ℝ} :
    coordinateBall t j⊆coordinateBall (t+d) k:=by
  intro l hl
  have h:=(Finset.mem_filter.mp hl).2
  apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have ht:=dist_triangle (coordinatePosition n k) (coordinatePosition n j) (coordinatePosition n l)
  rw [dist_comm (coordinatePosition n j) (coordinatePosition n k)] at hd
  linarith
lemma coordinateSupport_subset_ball {n : ℕ} (p : Plaquette 4 (doubleIndex (doubleIndex n)))
    {j : Coordinate n} (hj : j∈coordinateSupport n p) : coordinateSupport n p⊆coordinateBall 10 j:=by
  intro k hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,coordinateSupport_dist_le n p hj hk⟩
def fieldReplicaBad (n : ℕ) (r : ℝ) (p : GroupField n×GroupField n) : Finset (Coordinate n):=
  groupBad n r p.1∪groupBad n r p.2
lemma fieldReplicaBad_swap (n : ℕ) (r : ℝ) (S : Finset (Coordinate n)) (p : GroupField n×GroupField n) :
    fieldReplicaBad n r (replicaSwap S p)=fieldReplicaBad n r p:=by
  ext l
  simp only [fieldReplicaBad,groupBad,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
  change ((if l∈S then p.2 l else p.1 l)∉chartBall r ∨
    (if l∈S then p.1 l else p.2 l)∉chartBall r) ↔ (p.1 l∉chartBall r ∨ p.2 l∉chartBall r)
  by_cases hl : l∈S
  · simp only [ite_eq_left hl,or_comm]
  · simp only [ite_eq_right hl]
lemma pairBad_fieldReplicaBad (n : ℕ) (r : ℝ) (v : PairField n) :
    pairBad n r v=fieldReplicaBad n r ((fun l=>(v l).1),(fun l=>(v l).2)):=by
  ext l
  simp only [pairBad,CoordinatePattern.bad,Retained.pairGood,fieldReplicaBad,groupBad,
    Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,Set.mem_prod,not_and_or]
lemma pairEliminatedWeight_factor (n : ℕ) (β : ℝ) (c : CoarseConfig n) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (Coordinate n) → Finset (Coordinate n)) (v : PairField n) :
    let _:=smallHaar_probability hr hrπ.le
    pairEliminatedWeight n β c hr hrπ s v=
      average (smallHaar r) (s (pairBad n r v))ᶜ (groupWeight n β c) (fun l => (v l).1)*
      average (smallHaar r) (s (pairBad n r v))ᶜ (groupWeight n β c) (fun l => (v l).2) := by
  have :=smallHaar_probability hr hrπ.le
  have :=pairGood_probability hr hrπ.le
  dsimp only
  change average (ProbabilityTheory.cond (su2Haar.prod su2Haar) (pairGood r))
    (s (pairBad n r v))ᶜ (pairWeight n β c) v=_
  simp only [average_apply]
  rw [cond_pairGood]
  have h:=average_pairProduct (smallHaar r) (smallHaar r) (s (pairBad n r v))ᶜ
    (groupWeight n β c) (groupWeight n β c) v
  simpa only [average_apply,pairProduct,pairWeight,ContinuousMap.coe_mk] using h

theorem compactLogNormalizer_masked_ordered_sum (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C T : Finset (Coordinate n))
    (b : SU2WilsonSmallField.TwoScale.CompactField n r)
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) :
    SU2WilsonSmallField.TwoScale.compactLogNormalizer n β c 1 1 hr hrπ (C∪T)ᶜ (pin C (fun _ => compactZero hr.le) b)-
      SU2WilsonSmallField.TwoScale.compactLogNormalizer n β c 1 1 hr hrπ Cᶜ (fun _ => compactZero hr.le)=
      ∑i : Fin (Fintype.card (Coordinate n)),if e.symm i∈T then
        SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor n β c 1 1 hr hrπ C (orderedPrefix e i.val∩T) (e.symm i) b else 0 := by
  have h:=sum_ordered_increments e (fun U => SU2WilsonSmallField.TwoScale.compactLogNormalizer n β c 1 1 hr hrπ (C∪(U∩T))ᶜ
    (pin C (fun _ => compactZero hr.le) b))
  simp only [Finset.univ_inter,Finset.empty_inter,Finset.union_empty,
    compactLogNormalizer_forcedCore_baseline] at h
  rw [←h]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hj : e.symm i∈T
  · simp only [hj,↓reduceIte,Finset.insert_inter_of_mem hj,SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor,SU2WilsonSmallField.TwoScale.heldNormalizerAnchor,
      Finset.union_insert]
  · simp only [hj,↓reduceIte,Finset.insert_inter_of_notMem hj,sub_self]



/-- Held coordinates outside the clipped core, in the fixed insertion order. -/
def coreHeldPrefix (n : ℕ) (C H : Finset (Coordinate n))
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) (j : Coordinate n) : Finset (Coordinate n) :=
  orderedPrefix e (e j).val∩(H\C)
lemma coreHeldPrefix_not_mem (n : ℕ) (C H : Finset (Coordinate n))
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) (j : Coordinate n) :
    j∉coreHeldPrefix n C H e j := by
  intro hj
  have h:= (Finset.mem_inter.mp hj).1
  have hn : j∉orderedPrefix e (e j).val := by
    simpa only [Equiv.symm_apply_apply] using orderedPrefix_not_mem e (e j)
  exact hn h
lemma coreHeldPrefix_disjoint (n : ℕ) (C H : Finset (Coordinate n))
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) (j : Coordinate n) :
    Disjoint C (coreHeldPrefix n C H e j) := by
  apply Finset.disjoint_left.mpr
  intro k hk hk'
  exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hk').2).2 hk

/-- Short normalizer anchor at fixed held and clipped-core sets. -/
def coreNearAnchor (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C H : Finset (Coordinate n))
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) (j : Coordinate n)
    (R : ℝ) (v : GroupField n) : ℝ :=
  if j∈H\C then SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor n β c 1 1 hr hrπ C
    (coreHeldPrefix n C H e j∩coordinateBall R j) j (compactClippedField n hr hrπ.le v) else 0

/-- Long normalizer shell with the retained-background core fixed. -/
def coreNormalizerShell (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C H : Finset (Coordinate n))
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) (j : Coordinate n)
    (R : ℝ) (m : ℕ) (v : GroupField n) : ℝ :=
  if j∈H\C then maskedNormalizerShell n β c 1 1 hr hrπ C
    (coreHeldPrefix n C H e j) j (compactClippedField n hr hrπ.le v) R m else 0

/-- The held Jacobian and reference-volume correction remain explicit. -/
def coreReferenceTerm (n : ℕ) (r : ℝ) (C H : Finset (Coordinate n)) (j : Coordinate n)
    (v : GroupField n) : ℝ :=
  if j∈H then -Real.log (haarJacobian (logChart (forcedClippedGroupField n r C v j)))-
    SU2WilsonSmallField.Spatial.haarReferenceLogRatio r else 0

/-- Every original action change caused by clipping is retained. -/
def corePlaquetteCorrection (n : ℕ) (β r : ℝ) (c : CoarseConfig n)
    (C : Finset (Coordinate n)) (p : Plaquette 4 (doubleIndex (doubleIndex n))) (v : GroupField n) : ℝ :=
  -groupPlaquette n β c p v+groupPlaquette n β c p (forcedClippedGroupField n r C v)

lemma sum_coreReferenceTerm (n : ℕ) (r : ℝ) (C H : Finset (Coordinate n)) (v : GroupField n) :
    (∑j,coreReferenceTerm n r C H j v)=
      -(∑j∈H,Real.log (haarJacobian (logChart (forcedClippedGroupField n r C v j))))-
        (H.card:ℝ)*SU2WilsonSmallField.Spatial.haarReferenceLogRatio r := by
  simp only [coreReferenceTerm,←Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
    Finset.sum_const,nsmul_eq_mul]
lemma sum_corePlaquetteCorrection (n : ℕ) (β r : ℝ) (c : CoarseConfig n)
    (C : Finset (Coordinate n)) (v : GroupField n) :
    (∑p,corePlaquetteCorrection n β r c C p v)=
      Real.log (groupWeight n β c v)-Real.log (groupWeight n β c (forcedClippedGroupField n r C v)) := by
  simp only [corePlaquetteCorrection,Finset.sum_add_distrib,Finset.sum_neg_distrib,log_groupWeight_eq_sum]
  ring

/-- Exact normalizer decomposition around the fixed clipped core. -/
theorem compactLogNormalizer_core_sum (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C H : Finset (Coordinate n)) (hCH : C⊆H)
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) (R : ℝ) (N : ℕ)
    (hcover : ∀j k : Coordinate n,dist (coordinatePosition n j) (coordinatePosition n k)≤R+(N:ℝ)) (v : GroupField n) :
    SU2WilsonSmallField.TwoScale.compactLogNormalizer n β c 1 1 hr hrπ Hᶜ (forcedCompactField n hr hrπ.le C v)=
      SU2WilsonSmallField.TwoScale.compactLogNormalizer n β c 1 1 hr hrπ Cᶜ (fun _ => compactZero hr.le)+
      (∑j,coreNearAnchor n β c hr hrπ C H e j R v)+
      ∑j,∑m∈Finset.range N,coreNormalizerShell n β c hr hrπ C H e j R m v := by
  let T:=H\C
  let b:=compactClippedField n hr hrπ.le v
  have h:=compactLogNormalizer_masked_ordered_sum n β c hr hrπ C T b e
  have hCT : C∪T=H := by
    dsimp only [T]
    exact Finset.union_sdiff_of_subset hCH
  rw [hCT] at h
  let F : Coordinate n → ℝ := fun j => if j∈T then
    SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor n β c 1 1 hr hrπ C (coreHeldPrefix n C H e j) j b else 0
  have he : (∑i : Fin (Fintype.card (Coordinate n)),if e.symm i∈T then
      SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor n β c 1 1 hr hrπ C (orderedPrefix e i.val∩T) (e.symm i) b else 0)=∑j,F j := by
    simpa only [F,coreHeldPrefix,T,Equiv.apply_symm_apply] using e.symm.sum_comp F
  rw [he] at h
  have hF (j : Coordinate n) : F j=coreNearAnchor n β c hr hrπ C H e j R v+
      ∑m∈Finset.range N,coreNormalizerShell n β c hr hrπ C H e j R m v := by
    by_cases hj : j∈T
    · simp only [F,coreNearAnchor,coreNormalizerShell,T] at hj ⊢
      simp only [hj,↓reduceIte]
      exact maskedNormalizerAnchor_eq_shell_sum n β c 1 1 hr hrπ C _ j b R N (fun k _ => hcover j k)
    · simp only [F,coreNearAnchor,coreNormalizerShell,T] at hj ⊢
      simp only [hj,↓reduceIte,Finset.sum_const_zero,add_zero]
  simp_rw [hF] at h
  rw [Finset.sum_add_distrib] at h
  change SU2WilsonSmallField.TwoScale.compactLogNormalizer n β c 1 1 hr hrπ Hᶜ (pin C (fun _ => compactZero hr.le) b)=_
  linarith

/-- Original action, held Jacobian, and compact normalizer for the actual
small-Haar integral around an arbitrary retained background. -/
theorem log_average_smallHaar_forcedCore (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C s : Finset (Coordinate n)) (v : GroupField n)
    (hs : s⊆patternGoodRegion n (C∪groupBad n r v)) :
    let _:=smallHaar_probability hr hrπ.le
    Real.log (average (smallHaar r) sᶜ (groupWeight n β c) v)=
      Real.log (groupWeight n β c v)-Real.log (groupWeight n β c (forcedClippedGroupField n r C v))+
      SU2WilsonSmallField.TwoScale.compactLogNormalizer n β c 1 1 hr hrπ s (forcedCompactField n hr hrπ.le C v)-
      (∑j∈sᶜ,Real.log (haarJacobian (logChart (forcedClippedGroupField n r C v j))))+
      (s.card:ℝ)*SU2WilsonSmallField.Spatial.haarReferenceLogRatio r := by
  have :=smallHaar_probability hr hrπ.le
  dsimp only
  rw [average_smallHaar_forcedClipped n β c hr hrπ.le C v s hs]
  rw [Real.log_mul (div_ne_zero (groupWeight_pos n β c _).ne' (groupWeight_pos n β c _).ne')
      (average_pos (smallHaar r) _ _ (groupWeight_pos n β c) _).ne',
    Real.log_div (groupWeight_pos n β c _).ne' (groupWeight_pos n β c _).ne']
  have hcalc:=log_average_smallHaar_eq_compactLogNormalizer n β c hr hrπ s
    (forcedCompactField n hr hrπ.le C v)
  rw [expCoordinates_forcedCompactField] at hcalc
  have he (j : Coordinate n) : closedBallPiInclusion r (forcedCompactField n hr hrπ.le C v) j=
      logChart (forcedClippedGroupField n r C v j) := by
    by_cases hj : j∈C
    · simp [forcedCompactField,forcedClippedGroupField,pin,hj,closedBallPiInclusion,compactZero]
    · simp only [forcedCompactField,forcedClippedGroupField,pin,hj,↓reduceIte,closedBallPiInclusion,compactClippedField]
  simp_rw [he] at hcalc
  rw [hcalc]
  ring

/-- Complete supported density with the background-dependent vacuum scalar
and all finite normalizer shells retained exactly. -/
theorem log_average_smallHaar_core_supported_sum (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C s : Finset (Coordinate n)) (hCs : C⊆sᶜ)
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) (R : ℝ) (N : ℕ)
    (hcover : ∀j k : Coordinate n,dist (coordinatePosition n j) (coordinatePosition n k)≤R+(N:ℝ)) (v : GroupField n)
    (hs : s⊆patternGoodRegion n (C∪groupBad n r v)) :
    let _:=smallHaar_probability hr hrπ.le
    Real.log (average (smallHaar r) sᶜ (groupWeight n β c) v)=
      SU2WilsonSmallField.TwoScale.compactLogNormalizer n β c 1 1 hr hrπ Cᶜ (fun _ => compactZero hr.le)+
      (Fintype.card (Coordinate n):ℝ)*SU2WilsonSmallField.Spatial.haarReferenceLogRatio r+
      (∑j,coreNearAnchor n β c hr hrπ C sᶜ e j R v)+
      (∑j,coreReferenceTerm n r C sᶜ j v)+
      (∑p,corePlaquetteCorrection n β r c C p v)+
      ∑j,∑m∈Finset.range N,coreNormalizerShell n β c hr hrπ C sᶜ e j R m v := by
  have :=smallHaar_probability hr hrπ.le
  dsimp only
  have hnormal:=compactLogNormalizer_core_sum n β c hr hrπ C sᶜ hCs e R N hcover v
  simp only [compl_compl] at hnormal
  rw [log_average_smallHaar_forcedCore n β c hr hrπ C s v hs,hnormal,
    sum_coreReferenceTerm,sum_corePlaquetteCorrection]
  have hc' : (s.card:ℝ)+(sᶜ.card:ℝ)=Fintype.card (Coordinate n) := by
    exact_mod_cast Finset.card_add_card_compl s
  rw [←hc']
  ring



lemma coreNearAnchor_local (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    {r R : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (hR : 0≤R) (C H : Finset (Coordinate n))
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) (j : Coordinate n) :
    DependsOn (coordinateBall R j) (coreNearAnchor n β c hr hrπ C H e j R) := by
  intro v w he
  unfold coreNearAnchor
  split_ifs
  · apply maskedNormalizerAnchor_local
    intro l hl
    apply compactClippedField_congr_at
    apply he
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact coordinateBall_self hR _
    · exact (Finset.mem_inter.mp hl).2
  · rfl

lemma coreNormalizerShell_local (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    {r R : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (hR : 0≤R) (C H : Finset (Coordinate n))
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) (j : Coordinate n) (m : ℕ) :
    DependsOn (coordinateBall (R+((m+1:ℕ):ℝ)) j) (coreNormalizerShell n β c hr hrπ C H e j R m) := by
  intro v w he
  unfold coreNormalizerShell
  split_ifs
  · apply maskedNormalizerShell_local n β c 1 1 hr hrπ C _ _ j _ _ hR m rfl
    intro l hl
    exact compactClippedField_congr_at n hr hrπ.le v w l (he l hl)
  · rfl

lemma coreReferenceTerm_local (n : ℕ) (r : ℝ) (C H : Finset (Coordinate n)) (j : Coordinate n) :
    DependsOn {j} (coreReferenceTerm n r C H j) := by
  intro v w he
  have hj:=he j (Finset.mem_singleton_self j)
  simp only [coreReferenceTerm,forcedClippedGroupField,pin,clippedGroupField,hj]

lemma corePlaquetteCorrection_local (n : ℕ) (β r : ℝ) (c : CoarseConfig n)
    (C : Finset (Coordinate n)) (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
    DependsOn (coordinateSupport n p) (corePlaquetteCorrection n β r c C p) := by
  intro v w he
  have hclip : ∀l∈coordinateSupport n p,forcedClippedGroupField n r C v l=forcedClippedGroupField n r C w l := by
    intro l hl
    simp only [forcedClippedGroupField,pin,clippedGroupField,he l hl]
  simp only [corePlaquetteCorrection,groupPlaquette_local n β c p v w he,
    groupPlaquette_local n β c p (forcedClippedGroupField n r C v) (forcedClippedGroupField n r C w) hclip]

lemma corePlaquetteCorrection_zero (n : ℕ) (β r : ℝ) (c : CoarseConfig n)
    (C : Finset (Coordinate n)) (p : Plaquette 4 (doubleIndex (doubleIndex n))) (v : GroupField n)
    (hgood : Disjoint (coordinateSupport n p) (C∪groupBad n r v)) :
    corePlaquetteCorrection n β r c C p v=0 := by
  have he : groupPlaquette n β c p (forcedClippedGroupField n r C v)=groupPlaquette n β c p v := by
    apply groupPlaquette_local
    intro l hl
    exact forcedClippedGroupField_good n r C v l (Finset.disjoint_left.mp hgood hl)
  simp only [corePlaquetteCorrection,he,neg_add_cancel]

/-- Shell smallness requires curvature control only outside the fixed core. -/
lemma coreNormalizerShell_bound (n : ℕ) {β r : ℝ} (hβ : SU2WilsonSmallField.TwoScale.couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (hrπ : r<Real.pi) (c : CoarseConfig n)
    (C H : Finset (Coordinate n)) (hc : CurvatureAdmissible n c 1 1 Cᶜ)
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) (j : Coordinate n) (R : ℝ) (m : ℕ) (v : GroupField n) :
    |coreNormalizerShell n β c hr hrπ C H e j R m v|≤8*β*r^2*SU2WilsonSmallField.TwoScale.boundaryPatchDecay (R+(m:ℝ)) := by
  unfold coreNormalizerShell
  split_ifs with hj
  · exact abs_maskedNormalizerShell_le n hβ hr hrr hrπ c 1 1 C _ hc
      (coreHeldPrefix_disjoint n C H e j) j (Finset.mem_sdiff.mp hj).2
      (coreHeldPrefix_not_mem n C H e j) _ R m
  · simp only [abs_zero]
    exact mul_nonneg (by have hβ0 := SU2WilsonSmallField.TwoScale.couplingThreshold_pos.trans_le hβ;positivity)
      (SU2WilsonSmallField.TwoScale.boundaryPatchDecay_pos _).le

/-- The exact short part, including its background-dependent scalar. -/
def coreReferenceLog (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C H : Finset (Coordinate n))
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) (R : ℝ) (v : GroupField n) : ℝ :=
  SU2WilsonSmallField.TwoScale.compactLogNormalizer n β c 1 1 hr hrπ Cᶜ (fun _ => compactZero hr.le)+
    (Fintype.card (Coordinate n):ℝ)*SU2WilsonSmallField.Spatial.haarReferenceLogRatio r+
    (∑j,coreNearAnchor n β c hr hrπ C H e j R v)+
    (∑j,coreReferenceTerm n r C H j v)+
    ∑p,corePlaquetteCorrection n β r c C p v

lemma log_average_smallHaar_core_reference_shells (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    {r R : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (hR : 0≤R) (C s : Finset (Coordinate n)) (hCs : C⊆sᶜ)
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) (v : GroupField n)
    (hs : s⊆patternGoodRegion n (C∪groupBad n r v)) :
    let _:=smallHaar_probability hr hrπ.le
    Real.log (average (smallHaar r) sᶜ (groupWeight n β c) v)=
      coreReferenceLog n β c hr hrπ C sᶜ e R v+
      ∑i : ReconstructionShell n,coreNormalizerShell n β c hr hrπ C sᶜ e i.1 R i.2.val v := by
  have :=smallHaar_probability hr hrπ.le
  dsimp only
  rw [log_average_smallHaar_core_supported_sum n β c hr hrπ C s hCs e R (2*(n+3)) (coordinate_shell_cover n hR) v hs]
  unfold coreReferenceLog
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  exact (Fin.sum_univ_eq_sum_range (fun m => coreNormalizerShell n β c hr hrπ C sᶜ e j R m v) (2*(n+3))).symm



lemma patternGoodRegion_antitone (n : ℕ) {B D : Finset (Coordinate n)} (hBD : B⊆D) :
    patternGoodRegion n D⊆patternGoodRegion n B := by
  intro j hj
  by_contra h
  have he: j∈(patternGoodRegion n B)ᶜ:=Finset.mem_compl.mpr h
  obtain ⟨k,hk,hkb⟩:=(mem_patternGoodRegion_compl n B j).mp he
  have he': j∈(patternGoodRegion n D)ᶜ:=(mem_patternGoodRegion_compl n D j).mpr ⟨k,hk,hBD hkb⟩
  exact (Finset.mem_compl.mp he') hj

lemma core_subset_marked_held (n : ℕ) (C K B : Finset (Coordinate n)) :
    C⊆(markedGoodRegion n K (C∪B))ᶜ := by
  intro j hj
  exact Finset.mem_compl.mpr (fun h =>
    Finset.disjoint_left.mp (markedGoodRegion_disjoint n K (C∪B)) h (Finset.mem_union_left _ hj))

lemma core_markedGoodRegion_subset (n : ℕ) (C K B : Finset (Coordinate n)) (r : ℝ) (v : GroupField n)
    (hv : groupBad n r v⊆B) :
    markedGoodRegion n K (C∪B)⊆patternGoodRegion n (C∪groupBad n r v) :=
  (markedGoodRegion_subset n K (C∪B)).trans (patternGoodRegion_antitone n (Finset.union_subset_union_right hv))

/-- Short held supports are enclosed by an active bad/core support or an
endpoint patch. The common bad pattern is fixed in this statement. -/
lemma core_held_support_cut (n : ℕ) (R : ℝ) (C K B S : Finset (Coordinate n))
    (hbad : ∀k∈C∪B,coordinateBall (R+12) k⊆S ∨ Disjoint (coordinateBall (R+12) k) S)
    (hmarked : ∀k∈K,coordinateBall (R+2) k⊆S ∨ Disjoint (coordinateBall (R+2) k) S)
    (j : Coordinate n) (hj : j∈(markedGoodRegion n K (C∪B))ᶜ) :
    coordinateBall (R+2) j⊆S ∨ Disjoint (coordinateBall (R+2) j) S := by
  rw [markedGoodRegion_compl] at hj
  rcases Finset.mem_union.mp hj with hj|hj
  · obtain ⟨k,hk,hkb⟩:=(mem_patternGoodRegion_compl n (C∪B) j).mp hj
    have hs : coordinateBall (R+2) j⊆coordinateBall (R+12) k := by
      simpa only [show R+2+10=R+12 by ring] using
        coordinateBall_translate_subset j k (Finset.mem_filter.mp hk).2 (t:=R+2)
    rcases hbad k hkb with h|h
    · exact Or.inl (hs.trans h)
    · exact Or.inr (h.mono_left hs)
  · exact hmarked j hj

lemma corePlaquetteCorrection_replica_swap (n : ℕ) (β r : ℝ) (c : CoarseConfig n)
    {R : ℝ} (hR : 0≤R) (C B S : Finset (Coordinate n)) (q : Plaquette 4 (doubleIndex (doubleIndex n)))
    (p : GroupField n×GroupField n) (hB : fieldReplicaBad n r p⊆B)
    (hbad : ∀k∈C∪B,coordinateBall (R+12) k⊆S ∨ Disjoint (coordinateBall (R+12) k) S) :
    corePlaquetteCorrection n β r c C q (replicaSwap S p).1+
      corePlaquetteCorrection n β r c C q (replicaSwap S p).2=
    corePlaquetteCorrection n β r c C q p.1+corePlaquetteCorrection n β r c C q p.2 := by
  let P := fun v => ¬Disjoint (coordinateSupport n q) (C∪groupBad n r v)
  have hactivity (z : GroupField n×GroupField n) : (P z.1 ∨ P z.2) ↔
      ¬Disjoint (coordinateSupport n q) (C∪fieldReplicaBad n r z) := by
    simp only [P,fieldReplicaBad,Finset.disjoint_union_right]
    tauto
  apply replica_sum_swap_of_activity P
    (fun v hv => corePlaquetteCorrection_zero n β r c C q v (not_not.mp hv))
    (corePlaquetteCorrection_local n β r c C q) p
  · rw [hactivity,hactivity,fieldReplicaBad_swap]
  · intro hp
    obtain ⟨k,hk,hkb⟩:=Finset.not_disjoint_iff.mp ((hactivity p).mp hp)
    have hs := (coordinateSupport_subset_ball q hk).trans
      (coordinateBall_mono (by linarith : (10:ℝ)≤R+12) k)
    have hkB : k∈C∪B := (Finset.union_subset_union_right hB) hkb
    rcases hbad k hkB with h|h
    · exact Or.inl (hs.trans h)
    · exact Or.inr (h.mono_left hs)

/-- The complete short part is replica-swap invariant without any smallness
assumption on its action or Jacobian corrections. -/
theorem coreReferenceLog_replica_swap (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    {r R : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (hR : 0≤R) (C K B S : Finset (Coordinate n))
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) (p : GroupField n×GroupField n)
    (hB : fieldReplicaBad n r p⊆B)
    (hbad : ∀k∈C∪B,coordinateBall (R+12) k⊆S ∨ Disjoint (coordinateBall (R+12) k) S)
    (hmarked : ∀k∈K,coordinateBall (R+2) k⊆S ∨ Disjoint (coordinateBall (R+2) k) S) :
    coreReferenceLog n β c hr hrπ C (markedGoodRegion n K (C∪B))ᶜ e R (replicaSwap S p).1+
      coreReferenceLog n β c hr hrπ C (markedGoodRegion n K (C∪B))ᶜ e R (replicaSwap S p).2=
    coreReferenceLog n β c hr hrπ C (markedGoodRegion n K (C∪B))ᶜ e R p.1+
      coreReferenceLog n β c hr hrπ C (markedGoodRegion n K (C∪B))ᶜ e R p.2 := by
  let H:=(markedGoodRegion n K (C∪B))ᶜ
  have hnear (j : Coordinate n) :
      coreNearAnchor n β c hr hrπ C H e j R (replicaSwap S p).1+
        coreNearAnchor n β c hr hrπ C H e j R (replicaSwap S p).2=
      coreNearAnchor n β c hr hrπ C H e j R p.1+coreNearAnchor n β c hr hrπ C H e j R p.2 := by
    by_cases hj : j∈H\C
    · exact replica_sum_swap ((coreNearAnchor_local n β c hr hrπ hR C H e j).mono
        (coordinateBall_mono (by linarith : R≤R+2) j))
        (core_held_support_cut n R C K B S hbad hmarked j (Finset.mem_sdiff.mp hj).1) p
    · simp only [coreNearAnchor,hj,↓reduceIte]
  have href (j : Coordinate n) :
      coreReferenceTerm n r C H j (replicaSwap S p).1+coreReferenceTerm n r C H j (replicaSwap S p).2=
      coreReferenceTerm n r C H j p.1+coreReferenceTerm n r C H j p.2 := by
    by_cases hj : j∈H
    · have hs : ({j} : Finset (Coordinate n))⊆coordinateBall (R+2) j :=
        Finset.singleton_subset_iff.mpr (coordinateBall_self (by linarith : 0≤R+2) j)
      exact replica_sum_swap ((coreReferenceTerm_local n r C H j).mono hs)
        (core_held_support_cut n R C K B S hbad hmarked j hj) p
    · simp only [coreReferenceTerm,hj,↓reduceIte]
  have hn:=Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl (fun j _ => hnear j)
  have hr':=Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl (fun j _ => href j)
  have hp:=Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
    (fun q _ => corePlaquetteCorrection_replica_swap n β r c hR C B S q p hB hbad)
  simp only [Finset.sum_add_distrib] at hn hr' hp
  unfold coreReferenceLog
  change _=_
  dsimp only [H] at hn hr'
  linarith



/-- On an invariant common defect pattern, the complete selected density
is preserved by exchanging any unsplit core/bad, endpoint and selected-shell
supports. All unselected shell normalizers cancel exactly. -/
theorem core_selected_density_swap (n : ℕ) {β r R : ℝ}
    (hβ : SU2WilsonSmallField.TwoScale.couplingThreshold≤β) (hr : 0<r) (hrr : 2*r≤chartRadius)
    (hrπ : r<Real.pi) (hR : 0≤R) (c : CoarseConfig n)
    (C K B S : Finset (Coordinate n)) (hc : CurvatureAdmissible n c 1 1 Cᶜ)
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n)))
    (a : ReconstructionShell n → Bool) (p : GroupField n×GroupField n) (hB : fieldReplicaBad n r p⊆B)
    (hbad : ∀k∈C∪B,coordinateBall (R+12) k⊆S ∨ Disjoint (coordinateBall (R+12) k) S)
    (hmarked : ∀k∈K,coordinateBall (R+2) k⊆S ∨ Disjoint (coordinateBall (R+2) k) S)
    (hshell : ∀i,a i=true → coordinateBall (R+(i.2.val:ℝ)+3) i.1⊆S ∨
      Disjoint (coordinateBall (R+(i.2.val:ℝ)+3) i.1) S) :
    let _:=smallHaar_probability hr hrπ.le
    let H:=(markedGoodRegion n K (C∪B))ᶜ
    let W:=average (smallHaar r) H (groupWeight n β c)
    let φ:=fun i : ReconstructionShell n => coreNormalizerShell n β c hr hrπ C H e i.1 R i.2.val
    let b:=fun i : ReconstructionShell n => 8*β*r^2*SU2WilsonSmallField.TwoScale.boundaryPatchDecay (R+(i.2.val:ℝ))
    W (replicaSwap S p).1*W (replicaSwap S p).2*
      activationWeight (fun i => factorActivation (pairRemainder φ b i (replicaSwap S p))) a=
    W p.1*W p.2*activationWeight (fun i => factorActivation (pairRemainder φ b i p)) a := by
  have :=smallHaar_probability hr hrπ.le
  let s:=markedGoodRegion n K (C∪B)
  let H:=sᶜ
  let W:=average (smallHaar r) H (groupWeight n β c)
  let φ:=fun i : ReconstructionShell n => coreNormalizerShell n β c hr hrπ C H e i.1 R i.2.val
  let b:=fun i : ReconstructionShell n => 8*β*r^2*SU2WilsonSmallField.TwoScale.boundaryPatchDecay (R+(i.2.val:ℝ))
  let Q:=coreReferenceLog n β c hr hrπ C H e R
  have hb (i : ReconstructionShell n) (v : GroupField n) : |φ i v|≤b i :=
    coreNormalizerShell_bound n hβ hr hrr hrπ c C H hc e i.1 R i.2.val v
  have hlog (v : GroupField n) (hv : groupBad n r v⊆B) : Real.log (W v)=Q v+∑i,φ i v :=
    log_average_smallHaar_core_reference_shells n β c hr hrπ hR C s
      (core_subset_marked_held n C K B) e v (core_markedGoodRegion_subset n C K B r v hv)
  have hswap : fieldReplicaBad n r (replicaSwap S p)⊆B := by rw [fieldReplicaBad_swap];exact hB
  dsimp only
  apply density_pair_activation_congr_at W Q
    (fun v => average_pos (smallHaar r) H (groupWeight n β c) (groupWeight_pos n β c) v)
    φ b hb a (replicaSwap S p) p
    (hlog _ (Finset.subset_union_left.trans hswap))
    (hlog _ (Finset.subset_union_right.trans hswap))
    (hlog _ (Finset.subset_union_left.trans hB))
    (hlog _ (Finset.subset_union_right.trans hB))
  · exact coreReferenceLog_replica_swap n β c hr hrπ hR C K B S e p hB hbad hmarked
  · intro i hi
    apply replica_sum_swap _ (hshell i hi) p
    have h:=coreNormalizerShell_local n β c hr hrπ hR C H e i.1 i.2.val
    apply h.mono
    apply coordinateBall_mono
    norm_num only [Nat.cast_add,Nat.cast_one]
    linarith




lemma measurable_coreNormalizerShell (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C H : Finset (Coordinate n))
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) (j : Coordinate n) (R : ℝ) (m : ℕ) :
    Measurable (coreNormalizerShell n β c hr hrπ C H e j R m) := by
  have hpin : Measurable (fun v : GroupField n => pin C (fun _ => compactZero hr.le) (compactClippedField n hr hrπ.le v)) :=
    (pinMap C).continuous.measurable.comp (measurable_const.prodMk (measurable_compactClippedField n hr hrπ.le))
  have ha (T : Finset (Coordinate n)) : Measurable (fun v : GroupField n =>
      SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor n β c 1 1 hr hrπ C T j (compactClippedField n hr hrπ.le v)) :=
    ((SU2WilsonSmallField.TwoScale.continuous_compactLogNormalizer n β c 1 1 hr hrπ (insert j (C∪T))ᶜ).measurable.comp hpin).sub
      ((SU2WilsonSmallField.TwoScale.continuous_compactLogNormalizer n β c 1 1 hr hrπ (C∪T)ᶜ).measurable.comp hpin)
  unfold coreNormalizerShell
  split_ifs
  · exact (ha _).sub (ha _)
  · exact measurable_const

def coreShellActivation (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C H : Finset (Coordinate n))
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) (R : ℝ)
    (i : ReconstructionShell n) (z : GroupField n×GroupField n) : ℝ :=
  factorActivation (pairRemainder
    (fun j : ReconstructionShell n => coreNormalizerShell n β c hr hrπ C H e j.1 R j.2.val)
    (fun j : ReconstructionShell n => 8*β*r^2*SU2WilsonSmallField.TwoScale.boundaryPatchDecay (R+(j.2.val:ℝ))) i z)

lemma measurable_coreShellActivation (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (C H : Finset (Coordinate n))
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) (R : ℝ) (i : ReconstructionShell n) :
    Measurable (coreShellActivation n β c hr hrπ C H e R i) := by
  have hm:=measurable_coreNormalizerShell n β c hr hrπ C H e i.1 R i.2.val
  unfold coreShellActivation factorActivation pairRemainder
  fun_prop

lemma coreShellActivation_bounds (n : ℕ) {β r : ℝ} (hβ : SU2WilsonSmallField.TwoScale.couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (hrπ : r<Real.pi) (c : CoarseConfig n)
    (C H : Finset (Coordinate n)) (hc : CurvatureAdmissible n c 1 1 Cᶜ)
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) (R : ℝ)
    (i : ReconstructionShell n) (z : GroupField n×GroupField n) :
    0≤coreShellActivation n β c hr hrπ C H e R i z ∧
    coreShellActivation n β c hr hrπ C H e R i z≤1 ∧
    coreShellActivation n β c hr hrπ C H e R i z≤
      Real.exp (4*(8*β*r^2*SU2WilsonSmallField.TwoScale.boundaryPatchDecay (R+(i.2.val:ℝ))))-1 := by
  let φ:=fun j : ReconstructionShell n => coreNormalizerShell n β c hr hrπ C H e j.1 R j.2.val
  let b:=fun j : ReconstructionShell n => 8*β*r^2*SU2WilsonSmallField.TwoScale.boundaryPatchDecay (R+(j.2.val:ℝ))
  have hb (j : ReconstructionShell n) (v : GroupField n) : |φ j v|≤b j :=
    coreNormalizerShell_bound n hβ hr hrr hrπ c C H hc e j.1 R j.2.val v
  exact ⟨factorActivation_nonneg (pairRemainder_nonneg φ b hb i z),
    factorActivation_le_one (pairRemainder_nonneg φ b hb i z),pairActivation_le φ b hb i z⟩

lemma integrable_core_selected_pair (n : ℕ) {β r : ℝ} (hβ : SU2WilsonSmallField.TwoScale.couplingThreshold≤β)
    (hr : 0<r) (hrr : 2*r≤chartRadius) (hrπ : r<Real.pi) (c : CoarseConfig n)
    (C H : Finset (Coordinate n)) (hc : CurvatureAdmissible n c 1 1 Cᶜ)
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) (R : ℝ)
    (a : ReconstructionShell n → Bool) (F : C(GroupField n×GroupField n,ℝ)) :
    let _:=smallHaar_probability hr hrπ.le
    let W:=average (smallHaar r) H (groupWeight n β c)
    Integrable (fun z => F z*(W z.1*W z.2*
      activationWeight (fun i => coreShellActivation n β c hr hrπ C H e R i z) a))
      ((volume : Measure (GroupField n)).prod volume) := by
  have :=smallHaar_probability hr hrπ.le
  let W:=average (smallHaar r) H (groupWeight n β c)
  let w:=fun z : GroupField n×GroupField n => activationWeight (fun i => coreShellActivation n β c hr hrπ C H e R i z) a
  have hmw : Measurable w:=measurable_activationWeight _ (measurable_coreShellActivation n β c hr hrπ C H e R) a
  have hb (z : GroupField n×GroupField n) : ‖w z‖≤1 := by
    have hn:=activationWeight_nonneg (fun i => (coreShellActivation_bounds n hβ hr hrr hrπ c C H hc e R i z).1)
      (fun i => (coreShellActivation_bounds n hβ hr hrr hrπ c C H hc e R i z).2.1) a
    have hu:=activationWeight_le_one (fun i => (coreShellActivation_bounds n hβ hr hrr hrπ c C H hc e R i z).1)
      (fun i => (coreShellActivation_bounds n hβ hr hrr hrπ c C H hc e R i z).2.1) a
    simpa only [w,Real.norm_eq_abs,abs_of_nonneg hn] using hu
  have hi : Integrable (fun z : GroupField n×GroupField n => F z*(W z.1*W z.2))
      ((volume : Measure (GroupField n)).prod volume) :=
    IntegralKernel.integrable_continuous_fun _ (F.continuous.mul
      ((W.continuous.comp continuous_fst).mul (W.continuous.comp continuous_snd)))
  simpa only [mul_assoc] using hi.mul_bdd hmw.aestronglyMeasurable (ae_of_all _ hb)



lemma coordinateThreshold_scaled_le_linear {ρ : ℝ} (hρ : 0≤ρ) :
    coordinateThreshold (32*ρ)≤coordinateThreshold 32*(1+ρ) := by
  unfold coordinateThreshold
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity [jointCostSourceScale_pos])
  nlinarith [SU2WilsonAssembly.Periodic.partitionCost_pos]

def retainedSpatialRate : ℝ := boundaryRate/16
lemma retainedSpatialRate_pos : 0<retainedSpatialRate := div_pos boundaryRate_pos (by norm_num)
def retainedVolumeBound : ℝ := exponentialVolumeBound 4 retainedSpatialRate
lemma retainedVolumeBound_pos : 0<retainedVolumeBound := by
  unfold retainedVolumeBound exponentialVolumeBound
  norm_num only [Nat.cast_ofNat]
  have h : 0<1-Real.exp (-(retainedSpatialRate/4)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [retainedSpatialRate_pos]))
  positivity

def retainedCountingCoefficient : ℝ :=
  1+32*coordinateThreshold 32*boundaryPatchCoefficient+
    retainedVolumeBound^2*Real.exp (3*boundaryRate)+
    32*retainedVolumeBound^2*Real.exp (17*boundaryRate/4)+
    Real.sqrt (96*coordinateThreshold 32*boundaryPatchCoefficient)*retainedVolumeBound^2*
      Real.exp (3*boundaryRate/4)/(1-Real.exp (-boundaryRate/4))

lemma retainedCountingCoefficient_bounds :
    1≤retainedCountingCoefficient ∧
    32*coordinateThreshold 32*boundaryPatchCoefficient≤retainedCountingCoefficient ∧
    retainedVolumeBound^2*Real.exp (3*boundaryRate)≤retainedCountingCoefficient ∧
    32*retainedVolumeBound^2*Real.exp (17*boundaryRate/4)≤retainedCountingCoefficient ∧
    Real.sqrt (96*coordinateThreshold 32*boundaryPatchCoefficient)*retainedVolumeBound^2*
      Real.exp (3*boundaryRate/4)/(1-Real.exp (-boundaryRate/4))≤retainedCountingCoefficient := by
  have hA := coordinateThreshold_pos (by norm_num : (0:ℝ)<32)
  have hK := boundaryPatchCoefficient_pos
  have hd : 0<1-Real.exp (-boundaryRate/4) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [boundaryRate_pos]))
  have h1 : 0≤32*coordinateThreshold 32*boundaryPatchCoefficient := by positivity
  have h2 : 0≤retainedVolumeBound^2*Real.exp (3*boundaryRate) := by positivity
  have h3 : 0≤32*retainedVolumeBound^2*Real.exp (17*boundaryRate/4) := by positivity
  have h4 : 0≤Real.sqrt (96*coordinateThreshold 32*boundaryPatchCoefficient)*retainedVolumeBound^2*
      Real.exp (3*boundaryRate/4)/(1-Real.exp (-boundaryRate/4)) := by positivity
  unfold retainedCountingCoefficient
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

def retainedWitnessCost : ℝ := 4194304*retainedCountingCoefficient
lemma retainedWitnessCost_one_le : 1≤retainedWitnessCost := by
  unfold retainedWitnessCost
  linarith [retainedCountingCoefficient_bounds.1]
lemma retainedWitnessCost_pos : 0<retainedWitnessCost := zero_lt_one.trans_le retainedWitnessCost_one_le
def retainedProtectionScale : ℝ := retainedWitnessCost/(32*boundaryRate)
lemma retainedProtectionScale_pos : 0<retainedProtectionScale :=
  div_pos retainedWitnessCost_pos (mul_pos (by norm_num) boundaryRate_pos)
lemma boundaryRate_mul_retainedProtectionScale :
    boundaryRate*retainedProtectionScale=retainedWitnessCost/32 := by
  unfold retainedProtectionScale
  field_simp [boundaryRate_pos.ne']

def retainedThermalBudget : ℝ := coordinateThreshold (32*retainedWitnessCost)
lemma retainedThermalBudget_pos : 0<retainedThermalBudget := coordinateThreshold_pos (by positivity [retainedWitnessCost_pos])
lemma retainedThermalBudget_le :
    retainedThermalBudget≤coordinateThreshold 32*(1+retainedWitnessCost) :=
  coordinateThreshold_scaled_le_linear retainedWitnessCost_pos.le

lemma retained_prefactor_budget {P t : ℝ} (_hP : 0≤P)
    (hPD : P≤retainedCountingCoefficient*(1+retainedWitnessCost))
    (ht : retainedWitnessCost/128≤t) : P*Real.exp (-t)≤1/64 := by
  apply (mul_le_mul hPD (Real.exp_le_exp.mpr (neg_le_neg ht))
    (Real.exp_nonneg _) (by positivity [retainedCountingCoefficient_bounds.1,retainedWitnessCost_pos])).trans
  simpa only [neg_div] using linear_exp_budget (by linarith [retainedCountingCoefficient_bounds.1]) retainedWitnessCost_one_le le_rfl

lemma retained_shell_small :
    32*retainedThermalBudget*boundaryPatchCoefficient*
      Real.exp (-boundaryRate*retainedProtectionScale)≤1 := by
  have hP : 32*retainedThermalBudget*boundaryPatchCoefficient≤
      retainedCountingCoefficient*(1+retainedWitnessCost) := by
    calc
      _ ≤32*(coordinateThreshold 32*(1+retainedWitnessCost))*boundaryPatchCoefficient :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left retainedThermalBudget_le (by norm_num))
          boundaryPatchCoefficient_pos.le
      _ =(32*coordinateThreshold 32*boundaryPatchCoefficient)*(1+retainedWitnessCost) := by ring
      _ ≤_ := mul_le_mul_of_nonneg_right retainedCountingCoefficient_bounds.2.1 (by positivity [retainedWitnessCost_pos])
  have h:=retained_prefactor_budget (by positivity [retainedThermalBudget_pos,boundaryPatchCoefficient_pos])
    hP (show retainedWitnessCost/128≤retainedWitnessCost/32 by linarith [retainedWitnessCost_pos])
  rw [show -boundaryRate*retainedProtectionScale=-(retainedWitnessCost/32) by
    rw [neg_mul,boundaryRate_mul_retainedProtectionScale]]
  exact h.trans (by norm_num)

lemma retained_bad_scalar_budget :
    retainedVolumeBound^2*Real.exp (3*boundaryRate)*Real.exp (-3*retainedWitnessCost/128)≤1/64 := by
  have h:=retained_prefactor_budget (P:=retainedVolumeBound^2*Real.exp (3*boundaryRate))
    (t:=3*retainedWitnessCost/128) (by positivity)
    (retainedCountingCoefficient_bounds.2.2.1.trans
      (le_mul_of_one_le_right (by linarith [retainedCountingCoefficient_bounds.1]) (by linarith [retainedWitnessCost_pos])))
    (by linarith [retainedWitnessCost_pos])
  simpa only [neg_mul,neg_div] using h

lemma retained_curvature_scalar_budget :
    32*retainedVolumeBound^2*Real.exp (17*boundaryRate/4)*Real.exp (-3*retainedWitnessCost/128)≤1/64 := by
  have h:=retained_prefactor_budget (P:=32*retainedVolumeBound^2*Real.exp (17*boundaryRate/4))
    (t:=3*retainedWitnessCost/128) (by positivity)
    (retainedCountingCoefficient_bounds.2.2.2.1.trans
      (le_mul_of_one_le_right (by linarith [retainedCountingCoefficient_bounds.1]) (by linarith [retainedWitnessCost_pos])))
    (by linarith [retainedWitnessCost_pos])
  simpa only [neg_mul,neg_div] using h

lemma sqrt_retainedThermalBudget_le :
    Real.sqrt (96*retainedThermalBudget*boundaryPatchCoefficient)≤
      Real.sqrt (96*coordinateThreshold 32*boundaryPatchCoefficient)*(1+retainedWitnessCost) := by
  have hA := coordinateThreshold_pos (by norm_num : (0:ℝ)<32)
  have hK := boundaryPatchCoefficient_pos
  have hρ := retainedWitnessCost_pos
  have hlin : 96*retainedThermalBudget*boundaryPatchCoefficient≤
      (96*coordinateThreshold 32*boundaryPatchCoefficient)*(1+retainedWitnessCost) := by
    nlinarith [mul_le_mul_of_nonneg_right retainedThermalBudget_le hK.le]
  have hsq : 96*retainedThermalBudget*boundaryPatchCoefficient≤
      (96*coordinateThreshold 32*boundaryPatchCoefficient)*(1+retainedWitnessCost)^2 := by
    apply hlin.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  apply (Real.sqrt_le_sqrt hsq).trans_eq
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity : 0≤1+retainedWitnessCost)]

lemma retained_shell_scalar_budget :
    Real.sqrt (96*retainedThermalBudget*boundaryPatchCoefficient)*retainedVolumeBound^2*
      Real.exp (3*boundaryRate/4)*Real.exp (-retainedWitnessCost/128)/
        (1-Real.exp (-boundaryRate/4))≤1/64 := by
  have hd : 0<1-Real.exp (-boundaryRate/4) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [boundaryRate_pos]))
  let P := Real.sqrt (96*retainedThermalBudget*boundaryPatchCoefficient)*retainedVolumeBound^2*
      Real.exp (3*boundaryRate/4)/(1-Real.exp (-boundaryRate/4))
  have hp : P≤retainedCountingCoefficient*(1+retainedWitnessCost) := by
    calc
      P ≤(Real.sqrt (96*coordinateThreshold 32*boundaryPatchCoefficient)*(1+retainedWitnessCost))*
          retainedVolumeBound^2*Real.exp (3*boundaryRate/4)/(1-Real.exp (-boundaryRate/4)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right sqrt_retainedThermalBudget_le (sq_nonneg _)) (Real.exp_nonneg _)) hd.le
      _ =(Real.sqrt (96*coordinateThreshold 32*boundaryPatchCoefficient)*retainedVolumeBound^2*
          Real.exp (3*boundaryRate/4)/(1-Real.exp (-boundaryRate/4)))*(1+retainedWitnessCost) := by ring
      _ ≤_ := mul_le_mul_of_nonneg_right retainedCountingCoefficient_bounds.2.2.2.2 (by positivity [retainedWitnessCost_pos])
  have h:=retained_prefactor_budget (P:=P) (t:=retainedWitnessCost/128) (by dsimp [P];positivity) hp le_rfl
  convert h using 1
  dsimp only [P]
  rw [neg_div]
  ring

def retainedBadActivity : ℝ := Real.exp (-retainedWitnessCost/32)
def retainedShellBound (m : ℕ) : ℝ :=
  8*retainedThermalBudget*boundaryPatchCoefficient*Real.exp (-boundaryRate*(retainedProtectionScale+(m:ℝ)))
def retainedShellActivity (m : ℕ) : ℝ := Real.sqrt (Real.exp (4*retainedShellBound m)-1)

lemma retainedShellActivity_envelope (m : ℕ) :
    retainedShellActivity m≤Real.sqrt (96*retainedThermalBudget*boundaryPatchCoefficient)*
      Real.exp (-(boundaryRate/2)*(retainedProtectionScale+(m:ℝ))) := by
  have h:=sqrt_exp_shell_envelope boundaryRate_pos.le retainedThermalBudget_pos.le
    boundaryPatchCoefficient_pos.le retained_shell_small m
  convert h using 1
  unfold retainedShellActivity retainedShellBound
  congr 3
  ring

theorem retained_bad_support_row_le (n : ℕ) (x : Coordinate n) :
    (∑j : Coordinate n,if x∈coordinateBall (retainedProtectionScale+12) j then
      (Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+12)))*retainedBadActivity)*
        ((coordinateBall (retainedProtectionScale+12) j).card:ℝ) else 0)≤1/64 := by
  have h:=sum_coordinateBall_card_incidence_le n retainedSpatialRate_pos (retainedProtectionScale+12) x
  have he : (∑j : Coordinate n,if x∈coordinateBall (retainedProtectionScale+12) j then
      (Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+12)))*retainedBadActivity)*
        ((coordinateBall (retainedProtectionScale+12) j).card:ℝ) else 0)=
      (∑j : Coordinate n,if x∈coordinateBall (retainedProtectionScale+12) j then
        ((coordinateBall (retainedProtectionScale+12) j).card:ℝ) else 0)*
          (Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+12)))*retainedBadActivity) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  rw [he]
  apply (mul_le_mul_of_nonneg_right h (by unfold retainedBadActivity;positivity)).trans
  have heq : (Real.exp (retainedSpatialRate*(retainedProtectionScale+12))*retainedVolumeBound)^2*
      (Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+12)))*retainedBadActivity)=
      retainedVolumeBound^2*Real.exp (3*boundaryRate)*Real.exp (-3*retainedWitnessCost/128) := by
    unfold retainedBadActivity
    rw [mul_pow]
    have hexp : (Real.exp (retainedSpatialRate*(retainedProtectionScale+12)))^2*
        Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+12)))*Real.exp (-retainedWitnessCost/32)=
        Real.exp (3*boundaryRate)*Real.exp (-3*retainedWitnessCost/128) := by
      rw [←Real.exp_nat_mul]
      simp only [←Real.exp_add]
      congr 1
      unfold retainedSpatialRate
      nlinarith [boundaryRate_mul_retainedProtectionScale]
    calc
      _ =retainedVolumeBound^2*((Real.exp (retainedSpatialRate*(retainedProtectionScale+12)))^2*
        Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+12)))*Real.exp (-retainedWitnessCost/32)) := by ring
      _ =_ := by rw [hexp];ring
  change _≤1/64
  rw [show exponentialVolumeBound 4 retainedSpatialRate=retainedVolumeBound from rfl,heq]
  exact retained_bad_scalar_budget

theorem retained_curvature_support_row_le (n : ℕ) (x : Coordinate n) :
    (∑p : CurvatureWitness n,
      if x∈(curvatureSupport n p).biUnion (coordinateBall (retainedProtectionScale+12)) then
        (Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+12)+10))*retainedBadActivity)*
          (((curvatureSupport n p).biUnion (coordinateBall (retainedProtectionScale+12))).card:ℝ) else 0)≤1/64 := by
  have h:=sum_curvatureBall_card_incidence_le n retainedSpatialRate_pos (retainedProtectionScale+12) x
  have he : (∑p : CurvatureWitness n,
      if x∈(curvatureSupport n p).biUnion (coordinateBall (retainedProtectionScale+12)) then
        (Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+12)+10))*retainedBadActivity)*
          (((curvatureSupport n p).biUnion (coordinateBall (retainedProtectionScale+12))).card:ℝ) else 0)=
      (∑p : CurvatureWitness n,
        if x∈(curvatureSupport n p).biUnion (coordinateBall (retainedProtectionScale+12)) then
          (((curvatureSupport n p).biUnion (coordinateBall (retainedProtectionScale+12))).card:ℝ) else 0)*
      (Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+12)+10))*retainedBadActivity) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> ring
  rw [he]
  apply (mul_le_mul_of_nonneg_right h (by unfold retainedBadActivity;positivity)).trans
  have hexp : (Real.exp (retainedSpatialRate*(retainedProtectionScale+17)))^2*
      Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+12)+10))*Real.exp (-retainedWitnessCost/32)=
      Real.exp (17*boundaryRate/4)*Real.exp (-3*retainedWitnessCost/128) := by
    rw [←Real.exp_nat_mul]
    simp only [←Real.exp_add]
    congr 1
    unfold retainedSpatialRate
    nlinarith [boundaryRate_mul_retainedProtectionScale]
  have heq : 32*(Real.exp (retainedSpatialRate*(retainedProtectionScale+17))*retainedVolumeBound)^2*
      (Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+12)+10))*retainedBadActivity)=
      32*retainedVolumeBound^2*Real.exp (17*boundaryRate/4)*Real.exp (-3*retainedWitnessCost/128) := by
    unfold retainedBadActivity
    rw [mul_pow]
    calc
      _ =32*retainedVolumeBound^2*((Real.exp (retainedSpatialRate*(retainedProtectionScale+17)))^2*
        Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+12)+10))*Real.exp (-retainedWitnessCost/32)) := by ring
      _ =_ := by rw [hexp];ring
  rw [show retainedProtectionScale+12+5=retainedProtectionScale+17 by ring,
    show exponentialVolumeBound 4 retainedSpatialRate=retainedVolumeBound from rfl,heq]
  exact retained_curvature_scalar_budget

theorem retained_shell_support_row_le (n : ℕ) (x : Coordinate n) (N : ℕ) :
    (∑m∈Finset.range N,∑j : Coordinate n,
      if x∈coordinateBall (retainedProtectionScale+(m:ℝ)+3) j then
        ((coordinateBall (retainedProtectionScale+(m:ℝ)+3) j).card:ℝ)*
          Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+(m:ℝ)+3)))*retainedShellActivity m else 0)≤1/64 := by
  have h:=shell_support_row_le_of_rate n boundaryRate_pos
    (Real.sqrt_nonneg (96*retainedThermalBudget*boundaryPatchCoefficient)) retainedShellActivity
    (fun _ => Real.sqrt_nonneg _) retainedShellActivity_envelope x N
  apply h.trans
  change Real.sqrt (96*retainedThermalBudget*boundaryPatchCoefficient)*retainedVolumeBound^2*
    Real.exp (3*boundaryRate/4)*Real.exp (-(boundaryRate/4)*retainedProtectionScale)/
      (1-Real.exp (-boundaryRate/4))≤1/64
  rw [show -(boundaryRate/4)*retainedProtectionScale= -retainedWitnessCost/128 by
    nlinarith [boundaryRate_mul_retainedProtectionScale]]
  exact retained_shell_scalar_budget

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonBlockPilot
open SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAssembly.ScaleTwo SU2WilsonAssembly.ScaleTwo.TreeGauge
open Mettapedia.ProbabilityTheory.FiniteWitnesses


lemma retained_curvatureBall_dist_le (n : ℕ) (w : CurvatureWitness n) {t : ℝ} {x y : Coordinate n}
    (hx : x∈(curvatureSupport n w).biUnion (coordinateBall t))
    (hy : y∈(curvatureSupport n w).biUnion (coordinateBall t)) :
    dist (coordinatePosition n x) (coordinatePosition n y)≤2*t+10:=by
  have h1:=curvatureBall_position_dist_le n w hx
  have h2:=curvatureBall_position_dist_le n w hy
  have h:=dist_triangle (coordinatePosition n x) (linkAt (witnessFinePlaquette w) 0) (coordinatePosition n y)
  rw [dist_comm (linkAt (witnessFinePlaquette w) 0) (coordinatePosition n x)] at h1
  linarith
abbrev ActiveCurvatureWitness (n : ℕ):={w : CurvatureWitness n // (curvatureSupport n w).Nonempty}
abbrev RetainedReconstructionLabel (n : ℕ) :=
  Coordinate n⊕(ActiveCurvatureWitness n⊕(Coordinate n×Fin (2*(n+3))))

def retainedReconstructionSupport (n : ℕ) : RetainedReconstructionLabel n → Finset (Coordinate n)
  | .inl j => coordinateBall (retainedProtectionScale+12) j
  | .inr (.inl p) => (curvatureSupport n p.val).biUnion (coordinateBall (retainedProtectionScale+12))
  | .inr (.inr (j,m)) => coordinateBall (retainedProtectionScale+(m.val:ℝ)+3) j
def retainedReconstructionDiameter (n : ℕ) : RetainedReconstructionLabel n → ℝ
  | .inl _ => 2*(retainedProtectionScale+12)
  | .inr (.inl _) => 2*(retainedProtectionScale+12)+10
  | .inr (.inr (_,m)) => 2*(retainedProtectionScale+(m.val:ℝ)+3)
def retainedReconstructionActivity (n : ℕ) : RetainedReconstructionLabel n → ℝ
  | .inl _ => retainedBadActivity
  | .inr (.inl _) => retainedBadActivity
  | .inr (.inr (_,m)) => retainedShellActivity m.val

lemma retainedReconstructionActivity_nonneg (n : ℕ) (i : RetainedReconstructionLabel n) :
    0≤retainedReconstructionActivity n i := by
  rcases i with j|p|⟨j,m⟩
  · exact Real.exp_nonneg _
  · exact Real.exp_nonneg _
  · exact Real.sqrt_nonneg _
lemma retainedReconstructionSupport_nonempty (n : ℕ) (i : RetainedReconstructionLabel n) :
    (retainedReconstructionSupport n i).Nonempty := by
  rcases i with j|p|⟨j,m⟩
  · exact ⟨j,coordinateBall_self (by linarith [retainedProtectionScale_pos]) j⟩
  · obtain ⟨j,hj⟩:=p.property
    exact ⟨j,Finset.mem_biUnion.mpr ⟨j,hj,coordinateBall_self (by linarith [retainedProtectionScale_pos]) j⟩⟩
  · exact ⟨j,coordinateBall_self (by have :=retainedProtectionScale_pos;positivity) j⟩
lemma retainedReconstructionSupport_dist_le (n : ℕ) (i : RetainedReconstructionLabel n)
    {x y : Coordinate n} (hx : x∈retainedReconstructionSupport n i) (hy : y∈retainedReconstructionSupport n i) :
    dist (coordinatePosition n x) (coordinatePosition n y)≤retainedReconstructionDiameter n i := by
  rcases i with j|p|⟨j,m⟩
  · exact coordinateBall_dist_le j hx hy
  · exact retained_curvatureBall_dist_le n p.val hx hy
  · exact coordinateBall_dist_le j hx hy

/-- Full support size, incidence and spatial diameter are paid for all three
retained-background interaction classes, uniformly in the torus volume. -/
theorem retained_reconstruction_support_row_le (n : ℕ) (x : Coordinate n) :
    (∑i : RetainedReconstructionLabel n,if x∈retainedReconstructionSupport n i then
      (Real.exp (retainedSpatialRate*retainedReconstructionDiameter n i)*retainedReconstructionActivity n i)*
        ((retainedReconstructionSupport n i).card:ℝ) else 0)≤1/8 := by
  have hb:=retained_bad_support_row_le n x
  have hc:=retained_curvature_support_row_le n x
  have hs:=retained_shell_support_row_le n x (2*(n+3))
  let f : CurvatureWitness n → ℝ := fun p =>
    if x∈(curvatureSupport n p).biUnion (coordinateBall (retainedProtectionScale+12)) then
      (Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+12)+10))*retainedBadActivity)*
        (((curvatureSupport n p).biUnion (coordinateBall (retainedProtectionScale+12))).card:ℝ) else 0
  have hf : ∀p,0≤f p := by intro p;dsimp [f,retainedBadActivity];split_ifs <;> positivity
  have hc' : (∑p : ActiveCurvatureWitness n,f p.val)≤1/64 := by
    apply le_trans ?_ hc
    change (∑p : ActiveCurvatureWitness n,f p.val)≤∑p : CurvatureWitness n,f p
    rw [←Fintype.sum_subtype_add_sum_subtype (fun p : CurvatureWitness n => (curvatureSupport n p).Nonempty) f]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun p _ => hf p.val))
  have he : (∑j : Coordinate n,∑m : Fin (2*(n+3)),
      if x∈coordinateBall (retainedProtectionScale+(m.val:ℝ)+3) j then
        (Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+(m.val:ℝ)+3)))*retainedShellActivity m.val)*
          ((coordinateBall (retainedProtectionScale+(m.val:ℝ)+3) j).card:ℝ) else 0)=
      ∑m∈Finset.range (2*(n+3)),∑j : Coordinate n,
        if x∈coordinateBall (retainedProtectionScale+(m:ℝ)+3) j then
          ((coordinateBall (retainedProtectionScale+(m:ℝ)+3) j).card:ℝ)*
            Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+(m:ℝ)+3)))*retainedShellActivity m else 0 := by
    rw [Finset.sum_comm]
    rw [←Fin.sum_univ_eq_sum_range (fun m => ∑j : Coordinate n,
      if x∈coordinateBall (retainedProtectionScale+(m:ℝ)+3) j then
        ((coordinateBall (retainedProtectionScale+(m:ℝ)+3) j).card:ℝ)*
          Real.exp (retainedSpatialRate*(2*(retainedProtectionScale+(m:ℝ)+3)))*retainedShellActivity m else 0) (2*(n+3))]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  rw [Fintype.sum_sum_type]
  conv_lhs => rhs; rw [Fintype.sum_sum_type]
  conv_lhs => rhs; rhs; rw [Fintype.sum_prod_type]
  dsimp only [retainedReconstructionSupport,retainedReconstructionDiameter,retainedReconstructionActivity]
  rw [he]
  change _+((∑p : ActiveCurvatureWitness n,f p.val)+_)≤_
  linarith


/-- Threshold for the actual composite-fiber reconstruction. The source-tail
parameter is amplified by 32 to pay the 512-fold retained-label overlap. -/
def retainedCouplingThreshold : ℝ:=
  max SU2WilsonSmallField.TwoScale.couplingThreshold (max (4*retainedThermalBudget/chartRadius^2)
    (curvatureThreshold (32*retainedWitnessCost)/referenceActionThreshold))
lemma retainedCouplingThreshold_pos : 0<retainedCouplingThreshold:=
  SU2WilsonSmallField.TwoScale.couplingThreshold_pos.trans_le (le_max_left _ _)
theorem retained_thermal_validity {β : ℝ} (hβ : retainedCouplingThreshold≤β) :
    SU2WilsonSmallField.TwoScale.couplingThreshold≤β ∧ 0<thermalRadius retainedThermalBudget β ∧
    β*(thermalRadius retainedThermalBudget β)^2=retainedThermalBudget ∧
    2*thermalRadius retainedThermalBudget β≤chartRadius ∧
    thermalRadius retainedThermalBudget β<Real.pi ∧
    curvatureThreshold (32*retainedWitnessCost)≤β*referenceActionThreshold:=by
  have hb : 0<β:=retainedCouplingThreshold_pos.trans_le hβ
  have hbc : SU2WilsonSmallField.TwoScale.couplingThreshold≤β:=(le_max_left _ _).trans hβ
  have hright:=(le_max_right SU2WilsonSmallField.TwoScale.couplingThreshold _).trans hβ
  have hA : 4*retainedThermalBudget≤β*chartRadius^2:=
    (div_le_iff₀ (sq_pos_of_pos chartRadius_pos)).mp ((le_max_left _ _).trans hright)
  have hB : curvatureThreshold (32*retainedWitnessCost)≤β*referenceActionThreshold:=
    (div_le_iff₀ referenceActionThreshold_pos).mp ((le_max_right _ _).trans hright)
  have hr:=thermalRadius_pos retainedThermalBudget_pos hb
  have hsq:=thermalRadius_scaled_sq retainedThermalBudget_pos.le hb
  have hrr : (2*thermalRadius retainedThermalBudget β)^2≤chartRadius^2:=by
    apply (mul_le_mul_iff_right₀ hb).mp
    nlinarith
  have h2r : 2*thermalRadius retainedThermalBudget β≤chartRadius:=by nlinarith [chartRadius_pos]
  exact ⟨hbc,hr,hsq,h2r,by linarith [chartRadius_lt_one,Real.two_le_pi],hB⟩


/-- Conditional covariance of the original physical insertions in the exact
composite fiber, before the second-coarse field is averaged. -/
def compositePlaquetteCovariance (n : ℕ) (β : ℝ)
    (p q : Plaquette 4 (doubleIndex (doubleIndex n))) : C(CoarseConfig n,ℝ):=
  ⟨fun c=>_root_.ProbabilityTheory.covariance (groupPlaquette n β c p) (groupPlaquette n β c q)
    (groupConditionalLaw n β c),
    continuous_covariance_tilted_fiber volume (logGroupDensity n β) (jointPlaquette n β p)
      (jointPlaquette n β q) (continuous_logGroupDensity n β) (jointPlaquette n β p).continuous
      (jointPlaquette n β q).continuous⟩

/-- Gauge reduction preserves all three conditional moments used by covariance. -/
theorem covariance_groupConditionalLaw_invariant (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (F G : C(FineConfig (doubleIndex n),ℝ))
    (hF : ∀(g : Site 4 (doubleIndex (doubleIndex n)) → SU2) U,F (gaugeAct g U)=F U)
    (hG : ∀(g : Site 4 (doubleIndex (doubleIndex n)) → SU2) U,G (gaugeAct g U)=G U) :
    _root_.ProbabilityTheory.covariance (fun a=>F (groupConfiguration n c a))
      (fun a=>G (groupConfiguration n c a)) (groupConditionalLaw n β c)=
      directProject n 2 (fineDensity (doubleIndex n) β) (fineDensity_pos (doubleIndex n) β) (F*G) c-
        directProject n 2 (fineDensity (doubleIndex n) β) (fineDensity_pos (doubleIndex n) β) F c*
          directProject n 2 (fineDensity (doubleIndex n) β) (fineDensity_pos (doubleIndex n) β) G c:=by
  have hp : Continuous (fun a : GroupField n=>(c,a)):=continuous_const.prodMk continuous_id
  have hg:=(continuous_groupConfiguration n).comp hp
  have hcfg : Continuous (fun a : GroupField n=>groupConfiguration n c a):=by
    simpa only [Function.comp_def] using hg
  have hmF : MemLp (fun a : GroupField n=>F (groupConfiguration n c a)) 2 (groupConditionalLaw n β c):=by
    simpa only [ContinuousMap.coe_mk,Function.comp_def] using
      ContinuousMap.memLp (p:=2) (groupConditionalLaw n β c) ℝ
        (⟨_,F.continuous.comp hcfg⟩ : C(GroupField n,ℝ))
  have hmG : MemLp (fun a : GroupField n=>G (groupConfiguration n c a)) 2 (groupConditionalLaw n β c):=by
    simpa only [ContinuousMap.coe_mk,Function.comp_def] using
      ContinuousMap.memLp (p:=2) (groupConditionalLaw n β c) ℝ
        (⟨_,G.continuous.comp hcfg⟩ : C(GroupField n,ℝ))
  have hm:=integral_groupConditionalLaw_invariant n β c (F*G) (by
    intro g U
    simp only [ContinuousMap.mul_apply,hF,hG])
  calc
    _ =(∫a,(F*G) (groupConfiguration n c a) ∂groupConditionalLaw n β c)-
        (∫a,F (groupConfiguration n c a) ∂groupConditionalLaw n β c)*
        (∫a,G (groupConfiguration n c a) ∂groupConditionalLaw n β c):=
      _root_.ProbabilityTheory.covariance_eq_sub hmF hmG
    _ =_:=by
      rw [hm,integral_groupConditionalLaw_invariant n β c F hF,integral_groupConditionalLaw_invariant n β c G hG]


lemma compositePlaquetteCovariance_eq_direct (n : ℕ) (β : ℝ)
    (p q : Plaquette 4 (doubleIndex (doubleIndex n))) :
    compositePlaquetteCovariance n β p q=
      directProject n 2 (fineDensity (doubleIndex n) β) (fineDensity_pos (doubleIndex n) β)
        ((β • plaquetteAction p)*(β • plaquetteAction q))-
      directProject n 2 (fineDensity (doubleIndex n) β) (fineDensity_pos (doubleIndex n) β) (β • plaquetteAction p)*
      directProject n 2 (fineDensity (doubleIndex n) β) (fineDensity_pos (doubleIndex n) β) (β • plaquetteAction q):=by
  ext c
  exact covariance_groupConditionalLaw_invariant n β c (β • plaquetteAction p) (β • plaquetteAction q)
    (by intro g U;simp only [ContinuousMap.smul_apply,smul_eq_mul,plaquetteAction_gauge])
    (by intro g U;simp only [ContinuousMap.smul_apply,smul_eq_mul,plaquetteAction_gauge])

/-- Exact conditional pair representation at every retained field and coupling. -/
theorem conditional_plaquette_covariance_eq_pair (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (p q : Plaquette 4 (doubleIndex (doubleIndex n))) :
    compositePlaquetteCovariance n β p q c=
      (1/2:ℝ)*∫v,pairPlaquetteMark n β p q (c,v) ∂pairConditionalLaw n β c:=by
  have hcov:=covariance_tilted_fiber_eq_replica volume (logGroupDensity n β) (jointPlaquette n β p)
    (jointPlaquette n β q) (continuous_logGroupDensity n β) (jointPlaquette n β p).continuous
      (jointPlaquette n β q).continuous c
  have hm:=measurePreserving_pair_conditionalLaw n β c
  have hF : Measurable (fun v : PairField n=>pairPlaquetteMark n β p q (c,v)):=
    (pairPlaquetteMark n β p q).continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have hi:=integral_map (μ:=(groupConditionalLaw n β c).prod (groupConditionalLaw n β c))
    hm.measurable.aemeasurable hF.aestronglyMeasurable
  rw [hm.map_eq] at hi
  change (∫v,pairPlaquetteMark n β p q (c,v) ∂pairConditionalLaw n β c)=
    ∫z,(jointPlaquette n β p (c,z.1)-jointPlaquette n β p (c,z.2))*
      (jointPlaquette n β q (c,z.1)-jointPlaquette n β q (c,z.2))
      ∂(groupConditionalLaw n β c).prod (groupConditionalLaw n β c) at hi
  rw [hi]
  exact hcov

/-- Both discarded terms remain in the exact two-step covariance identity. -/
lemma compositePlaquetteCovariance_tower (n : ℕ) (β : ℝ)
    (p q : Plaquette 4 (doubleIndex (doubleIndex n))) :
    secondGeneratedCovariance n β (β • plaquetteAction p) (β • plaquetteAction q)+
      PairedLinks.blockedProject volume (blockIndexEquiv 4 n)
        (coarseDensity (doubleIndex n) β) (coarseDensity_pos (doubleIndex n) β)
        (conditionalCovariance (doubleIndex n) β (β • plaquetteAction p) (β • plaquetteAction q))=
      compositePlaquetteCovariance n β p q:=by
  rw [compositePlaquetteCovariance_eq_direct]
  exact secondGeneratedCovariance_identity n β (β • plaquetteAction p) (β • plaquetteAction q)


/-- The short reference terms anchored in a marked plaquette are kept inside
its explicit enlarged endpoint patch. -/
def reconstructionPatch (n : ℕ) (R : ℝ) (p : Plaquette 4 (doubleIndex (doubleIndex n))) : Finset (Coordinate n) :=
  (coordinateSupport n p).biUnion (coordinateBall (R+2))
lemma reconstructionPatch_contains (n : ℕ) {R : ℝ} (hR : 0≤R) (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
    coordinateSupport n p⊆reconstructionPatch n R p := by
  intro j hj
  exact Finset.mem_biUnion.mpr ⟨j,hj,coordinateBall_self (by linarith) j⟩
lemma reconstructionPatch_ball_subset (n : ℕ) (R : ℝ) (p : Plaquette 4 (doubleIndex (doubleIndex n)))
    {j : Coordinate n} (hj : j∈coordinateSupport n p) : coordinateBall (R+2) j⊆reconstructionPatch n R p :=
  fun _ hk => Finset.mem_biUnion.mpr ⟨j,hj,hk⟩
lemma reconstructionPatch_base_dist (n : ℕ) (R : ℝ) (p : Plaquette 4 (doubleIndex (doubleIndex n)))
    {j : Coordinate n} (hj : j∈reconstructionPatch n R p) : dist (linkAt p 0) (coordinatePosition n j)≤R+7 := by
  obtain ⟨k,hk,hkj⟩ := Finset.mem_biUnion.mp hj
  have hd:=coordinateSupport_position_dist_le n p k hk
  rw [dist_comm (coordinatePosition n k) (linkAt p 0)] at hd
  have ht := dist_triangle (linkAt p 0) (coordinatePosition n k) (coordinatePosition n j)
  have h2 := (Finset.mem_filter.mp hkj).2
  linarith
lemma reconstructionPatch_separation (n : ℕ) (R : ℝ) (p q : Plaquette 4 (doubleIndex (doubleIndex n)))
    {x y : Coordinate n} (hx : x∈reconstructionPatch n R p) (hy : y∈reconstructionPatch n R q) :
    WilsonMaxwellBlock.Spatial.separation p q-(2*R+14)≤dist (coordinatePosition n x) (coordinatePosition n y) := by
  have h1 := reconstructionPatch_base_dist n R p hx
  have h2 := reconstructionPatch_base_dist n R q hy
  have h3 := dist_triangle (linkAt p 0) (coordinatePosition n x) (linkAt q 0)
  have h4 := dist_triangle (coordinatePosition n x) (coordinatePosition n y) (linkAt q 0)
  rw [dist_comm (coordinatePosition n y) (linkAt q 0)] at h4
  unfold WilsonMaxwellBlock.Spatial.separation
  linarith

lemma reconstructionPatch_card_le (n : ℕ) (R : ℝ) (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
    (reconstructionPatch n R p).card≤8*ballCardBound (R+2) := by
  apply Finset.card_biUnion_le.trans
  calc
    (∑j∈coordinateSupport n p,(coordinateBall (R+2) j).card)≤∑_j∈coordinateSupport n p,ballCardBound (R+2) :=
      Finset.sum_le_sum (fun j _ => card_coordinateBall_bound _ j)
    _ =(coordinateSupport n p).card*ballCardBound (R+2) := by simp
    _ ≤_ := Nat.mul_le_mul_right _ (card_coordinateSupport_le n p)

lemma reconstructionPatch_disjoint_of_separation (n : ℕ) (R : ℝ) (p q : Plaquette 4 (doubleIndex (doubleIndex n)))
    (hsep : 2*R+14<WilsonMaxwellBlock.Spatial.separation p q) :
    Disjoint (reconstructionPatch n R p) (reconstructionPatch n R q) := by
  apply Finset.disjoint_left.mpr
  intro j hjp hjq
  have h := reconstructionPatch_separation n R p q hjp hjq
  rw [dist_self] at h
  linarith



lemma measurableSet_fieldReplicaBad_event (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi) (B : Finset (Coordinate n)) :
    MeasurableSet {z : GroupField n×GroupField n | fieldReplicaBad n r z=B}:=by
  have hm : Measurable (pairBad n r):=measurable_to_countable'
    (CoordinatePattern.measurableSet_bad (measurableSet_pairGood hrπ))
  have he : fieldReplicaBad n r=(fun z=>pairBad n r (pairFieldEquiv n z)):=by
    funext z
    rw [pairBad_fieldReplicaBad]
    rfl
  rw [he]
  exact (measurableSet_singleton B).preimage (hm.comp (pairFieldEquiv n).measurable)
/-- Physical curvature witnesses, the common pair defects, and selected
normalizer shells remain distinct labels. -/
def retainedReconstructionActive (n : ℕ) (c : CoarseConfig n) (B : Finset (Coordinate n))
    (a : ReconstructionShell n → Bool) : RetainedReconstructionLabel n → Prop
  | .inl j => j∈B
  | .inr (.inl p) => p.val∈curvatureBad n c
  | .inr (.inr i) => a i=true

def retainedReconstructionConnection (n : ℕ) (c : CoarseConfig n) (B : Finset (Coordinate n))
    (a : ReconstructionShell n → Bool) (p q : Plaquette 4 (doubleIndex (doubleIndex n))) : Prop :=
  ∃x∈reconstructionPatch n retainedProtectionScale p,∃y∈reconstructionPatch n retainedProtectionScale q,
    (selectedSupportGraph (retainedReconstructionSupport n) (retainedReconstructionActive n c B a)).Reachable x y

def retainedReconstructionCut (n : ℕ) (c : CoarseConfig n) (B : Finset (Coordinate n))
    (a : ReconstructionShell n → Bool) (p : Plaquette 4 (doubleIndex (doubleIndex n))) : Finset (Coordinate n) :=
  selectedSupportCut (retainedReconstructionSupport n) (retainedReconstructionActive n c B a)
    (reconstructionPatch n retainedProtectionScale p)

lemma retainedReconstructionCut_bad (n : ℕ) (c : CoarseConfig n) (B : Finset (Coordinate n))
    (a : ReconstructionShell n → Bool) (p : Plaquette 4 (doubleIndex (doubleIndex n))) (j : Coordinate n) (hj : j∈B) :
    coordinateBall (retainedProtectionScale+12) j⊆retainedReconstructionCut n c B a p ∨
      Disjoint (coordinateBall (retainedProtectionScale+12) j) (retainedReconstructionCut n c B a p) :=
  selectedSupportCut_whole (retainedReconstructionSupport n) (retainedReconstructionActive n c B a)
    (reconstructionPatch n retainedProtectionScale p) (.inl j) hj

lemma retainedReconstructionCut_core (n : ℕ) (c : CoarseConfig n) (B : Finset (Coordinate n))
    (a : ReconstructionShell n → Bool) (p : Plaquette 4 (doubleIndex (doubleIndex n))) (j : Coordinate n)
    (hj : j∈referenceBadCore n c) :
    coordinateBall (retainedProtectionScale+12) j⊆retainedReconstructionCut n c B a p ∨
      Disjoint (coordinateBall (retainedProtectionScale+12) j) (retainedReconstructionCut n c B a p) := by
  obtain ⟨q,hq,hjq'⟩:=Finset.mem_biUnion.mp hj
  let v : ActiveCurvatureWitness n:=⟨q,⟨j,hjq'⟩⟩
  have hs : coordinateBall (retainedProtectionScale+12) j⊆retainedReconstructionSupport n (.inr (.inl v)) := by
    intro k hk
    exact Finset.mem_biUnion.mpr ⟨j,hjq',hk⟩
  have hcut:=selectedSupportCut_whole (retainedReconstructionSupport n) (retainedReconstructionActive n c B a)
    (reconstructionPatch n retainedProtectionScale p) (.inr (.inl v)) hq
  rcases hcut with h|h
  · exact Or.inl (hs.trans h)
  · exact Or.inr (h.mono_left hs)

lemma retainedReconstructionCut_core_bad (n : ℕ) (c : CoarseConfig n) (B : Finset (Coordinate n))
    (a : ReconstructionShell n → Bool) (p : Plaquette 4 (doubleIndex (doubleIndex n))) (j : Coordinate n)
    (hj : j∈referenceBadCore n c∪B) :
    coordinateBall (retainedProtectionScale+12) j⊆retainedReconstructionCut n c B a p ∨
      Disjoint (coordinateBall (retainedProtectionScale+12) j) (retainedReconstructionCut n c B a p) := by
  rcases Finset.mem_union.mp hj with h|h
  · exact retainedReconstructionCut_core n c B a p j h
  · exact retainedReconstructionCut_bad n c B a p j h

lemma retainedReconstructionCut_shell (n : ℕ) (c : CoarseConfig n) (B : Finset (Coordinate n))
    (a : ReconstructionShell n → Bool) (p : Plaquette 4 (doubleIndex (doubleIndex n))) (i : ReconstructionShell n)
    (hi : a i=true) :
    coordinateBall (retainedProtectionScale+(i.2.val:ℝ)+3) i.1⊆retainedReconstructionCut n c B a p ∨
      Disjoint (coordinateBall (retainedProtectionScale+(i.2.val:ℝ)+3) i.1) (retainedReconstructionCut n c B a p) :=
  selectedSupportCut_whole (retainedReconstructionSupport n) (retainedReconstructionActive n c B a)
    (reconstructionPatch n retainedProtectionScale p) (.inr (.inr i)) hi

lemma retainedReconstructionCut_source (n : ℕ) (c : CoarseConfig n) (B : Finset (Coordinate n))
    (a : ReconstructionShell n → Bool) (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
    reconstructionPatch n retainedProtectionScale p⊆retainedReconstructionCut n c B a p :=
  subset_selectedSupportCut _ _ _

lemma retainedReconstructionCut_target (n : ℕ) (c : CoarseConfig n) (B : Finset (Coordinate n))
    (a : ReconstructionShell n → Bool) (p q : Plaquette 4 (doubleIndex (doubleIndex n)))
    (hno : ¬retainedReconstructionConnection n c B a p q) :
    Disjoint (reconstructionPatch n retainedProtectionScale q) (retainedReconstructionCut n c B a p) :=
  selectedSupportCut_separates _ _ _ _ hno

lemma retainedReconstructionCut_marked (n : ℕ) (c : CoarseConfig n) (B : Finset (Coordinate n))
    (a : ReconstructionShell n → Bool) (p q : Plaquette 4 (doubleIndex (doubleIndex n)))
    (hno : ¬retainedReconstructionConnection n c B a p q)
    (j : Coordinate n) (hj : j∈coordinateSupport n p∪coordinateSupport n q) :
    coordinateBall (retainedProtectionScale+2) j⊆retainedReconstructionCut n c B a p ∨
      Disjoint (coordinateBall (retainedProtectionScale+2) j) (retainedReconstructionCut n c B a p) := by
  rcases Finset.mem_union.mp hj with h|h
  · exact Or.inl ((reconstructionPatch_ball_subset n _ p h).trans (retainedReconstructionCut_source n c B a p))
  · exact Or.inr ((retainedReconstructionCut_target n c B a p q hno).mono_left (reconstructionPatch_ball_subset n _ q h))



/-- Disconnected selected contributions cancel at each fixed retained coarse
field, before any absolute value or coarse-field averaging. -/
theorem retained_disconnected_pair_integral (n : ℕ) {β : ℝ} (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (c : CoarseConfig n) (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n)))
    (B : Finset (Coordinate n)) (a : ReconstructionShell n → Bool)
    (p q : Plaquette 4 (doubleIndex (doubleIndex n))) (hno : ¬retainedReconstructionConnection n c B a p q) :
    let _:=smallHaar_probability hr hrπ.le
    let C:=referenceBadCore n c
    let K:=coordinateSupport n p∪coordinateSupport n q
    let H:=(markedGoodRegion n K (C∪B))ᶜ
    let W:=average (smallHaar (thermalRadius retainedThermalBudget β)) H
      (groupWeight n β c )
    (∫z in {z : GroupField n×GroupField n | fieldReplicaBad n (thermalRadius retainedThermalBudget β) z=B},
      (groupPlaquette n β c p z.1-groupPlaquette n β c p z.2)*
      (groupPlaquette n β c q z.1-groupPlaquette n β c q z.2)*
      (W z.1*W z.2*activationWeight
        (fun i => coreShellActivation n β c hr hrπ C H e retainedProtectionScale i z) a)
      ∂(volume : Measure (GroupField n)).prod volume)=0 := by
  have :=smallHaar_probability hr hrπ.le
  let C:=referenceBadCore n c
  let K:=coordinateSupport n p∪coordinateSupport n q
  let H:=(markedGoodRegion n K (C∪B))ᶜ
  let S:=retainedReconstructionCut n c B a p
  have hvalid:=retained_thermal_validity hβ
  have hc : CurvatureAdmissible n c 1 1 Cᶜ:=referenceBadCore_admissible n c
  have hP : coordinateSupport n p⊆S :=
    (reconstructionPatch_contains n retainedProtectionScale_pos.le p).trans
      (retainedReconstructionCut_source n c B a p)
  have hQ : Disjoint (coordinateSupport n q) S :=
    (retainedReconstructionCut_target n c B a p q hno).mono_left
      (reconstructionPatch_contains n retainedProtectionScale_pos.le q)
  dsimp only
  apply replica_event_cancellation (volume : Measure SU2) S (coordinateSupport n p) (coordinateSupport n q)
    (groupPlaquette n β c p) (groupPlaquette n β c q)
    (groupPlaquette_local n β c p) (groupPlaquette_local n β c q)
    hP hQ _ (measurableSet_fieldReplicaBad_event n hrπ.le B)
  · intro z
    simp only [Set.mem_ofPred_eq,fieldReplicaBad_swap]
  · intro z hz
    apply core_selected_density_swap n hvalid.1 hr hvalid.2.2.2.1 hrπ retainedProtectionScale_pos.le
      c C K B S hc e a z
    · rw [show fieldReplicaBad n (thermalRadius retainedThermalBudget β) z=B from hz]
    · exact retainedReconstructionCut_core_bad n c B a p
    · exact retainedReconstructionCut_marked n c B a p q hno
    · exact retainedReconstructionCut_shell n c B a p
  · let F : C(GroupField n×GroupField n,ℝ) := ⟨fun z =>
      (groupPlaquette n β c p z.1-groupPlaquette n β c p z.2)*
      (groupPlaquette n β c q z.1-groupPlaquette n β c q z.2),by fun_prop⟩
    exact (integrable_core_selected_pair n hvalid.1 hr hvalid.2.2.2.1 hrπ c
      C H hc e retainedProtectionScale a F).integrableOn



lemma pairBad_pairFieldEquiv (n : ℕ) (r : ℝ) (z : GroupField n×GroupField n) :
    pairBad n r (pairFieldEquiv n z)=fieldReplicaBad n r z := by rw [pairBad_fieldReplicaBad];rfl
lemma pairPlaquetteMark_pairFieldEquiv (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (p q : Plaquette 4 (doubleIndex (doubleIndex n))) (z : GroupField n×GroupField n) :
    pairPlaquetteMark n β p q (c,pairFieldEquiv n z)=
      (groupPlaquette n β c p z.1-groupPlaquette n β c p z.2)*
      (groupPlaquette n β c q z.1-groupPlaquette n β c q z.2) := rfl

lemma pairEliminatedWeight_pos (n : ℕ) (β : ℝ) (c : CoarseConfig n) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (Coordinate n) → Finset (Coordinate n)) (v : PairField n) :
    0<pairEliminatedWeight n β c hr hrπ s v := by
  have :=pairGood_probability hr hrπ.le
  exact CoordinatePattern.eliminatedWeight_pos _ _ s (pairWeight n β c) (pairWeight_pos n β c) v

lemma pairEliminatedWeight_common_pattern (n : ℕ) (β : ℝ) (c : CoarseConfig n) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (K B : Finset (Coordinate n)) (z : GroupField n×GroupField n)
    (hz : fieldReplicaBad n r z=B) :
    let _:=smallHaar_probability hr hrπ.le
    let W:=average (smallHaar r) (relativeMarkedGoodRegion n K c B)ᶜ (groupWeight n β c )
    pairEliminatedWeight n β c hr hrπ (relativeMarkedGoodRegion n K c) (pairFieldEquiv n z)=W z.1*W z.2 := by
  have :=smallHaar_probability hr hrπ.le
  have h:=pairEliminatedWeight_factor n β c hr hrπ (relativeMarkedGoodRegion n K c) (pairFieldEquiv n z)
  dsimp only at h ⊢
  rw [pairBad_pairFieldEquiv,hz] at h
  exact h

/-- The exact generated numerator, rather than an auxiliary replacement
weight, cancels on each disconnected common pair pattern. -/
theorem retained_disconnected_generated_numerator (n : ℕ) {β : ℝ} (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (c : CoarseConfig n) (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n)))
    (B : Finset (Coordinate n)) (a : ReconstructionShell n → Bool)
    (p q : Plaquette 4 (doubleIndex (doubleIndex n))) (hno : ¬retainedReconstructionConnection n c B a p q) :
    let K:=coordinateSupport n p∪coordinateSupport n q
    let H:=(relativeMarkedGoodRegion n K c B)ᶜ
    (∫z in {z : GroupField n×GroupField n | fieldReplicaBad n (thermalRadius retainedThermalBudget β) z=B},
      pairPlaquetteMark n β p q (c,pairFieldEquiv n z)*
      (pairEliminatedWeight n β c hr hrπ (relativeMarkedGoodRegion n K c) (pairFieldEquiv n z)*
        activationWeight (fun i => coreShellActivation n β c hr hrπ
          (referenceBadCore n c) H e retainedProtectionScale i z) a)
      ∂(volume : Measure (GroupField n)).prod volume)=0 := by
  have :=smallHaar_probability hr hrπ.le
  dsimp only
  have h:=retained_disconnected_pair_integral n hβ hr hrπ c e B a p q hno
  dsimp only at h
  rw [←h]
  apply setIntegral_congr_fun (measurableSet_fieldReplicaBad_event n hrπ.le B)
  intro z hz
  dsimp only
  have he:=pairEliminatedWeight_common_pattern n β c hr hrπ
    (coordinateSupport n p∪coordinateSupport n q) B z hz
  dsimp only at he
  rw [he,pairPlaquetteMark_pairFieldEquiv]
  rfl

/-- Normalized conditional cancellation holds for every retained background.
The conditional partition and the shared coarse field are unchanged. -/
theorem retained_disconnected_generated_integral (n : ℕ) {β : ℝ} (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (c : CoarseConfig n) (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n)))
    (B : Finset (Coordinate n)) (a : ReconstructionShell n → Bool)
    (p q : Plaquette 4 (doubleIndex (doubleIndex n))) (hno : ¬retainedReconstructionConnection n c B a p q) :
    let K:=coordinateSupport n p∪coordinateSupport n q
    let H:=(relativeMarkedGoodRegion n K c B)ᶜ
    (∫v in {v : PairField n | pairBad n (thermalRadius retainedThermalBudget β) v=B},
      pairPlaquetteMark n β p q (c,v)*activationWeight
        (fun i => coreShellActivation n β c hr hrπ (referenceBadCore n c) H e
          retainedProtectionScale i ((pairFieldEquiv n).symm v)) a
      ∂pairEliminatedLaw n β c hr hrπ (relativeMarkedGoodRegion n K c))=0 := by
  let K:=coordinateSupport n p∪coordinateSupport n q
  let H:=(relativeMarkedGoodRegion n K c B)ᶜ
  let W:=pairEliminatedWeight n β c hr hrπ (relativeMarkedGoodRegion n K c)
  let w:=fun v : PairField n => activationWeight
    (fun i => coreShellActivation n β c hr hrπ (referenceBadCore n c) H e
      retainedProtectionScale i ((pairFieldEquiv n).symm v)) a
  let E:={v : PairField n | pairBad n (thermalRadius retainedThermalBudget β) v=B}
  have hE : MeasurableSet E:=CoordinatePattern.measurableSet_bad (measurableSet_pairGood hrπ.le) B
  change (∫v in E,pairPlaquetteMark n β p q (c,v)*w v ∂(volume.tilted (fun v => Real.log (W v))))=0
  rw [setIntegral_tilted' _ _ hE]
  have hpos (v : PairField n) : 0<W v := pairEliminatedWeight_pos n β c hr hrπ _ v
  have hExp (v : PairField n) : Real.exp (Real.log (W v))=W v := Real.exp_log (hpos v)
  simp only [hExp,smul_eq_mul]
  change (∫v in E,(W v/(∫v,W v))*((pairPlaquetteMark n β p q (c,v))*w v))=0
  have he (v : PairField n) : (W v/(∫v,W v))*((pairPlaquetteMark n β p q (c,v))*w v)=
      (pairPlaquetteMark n β p q (c,v)*(W v*w v))/(∫v,W v) := by ring
  simp_rw [he]
  rw [integral_div]
  suffices hn : (∫v in E,pairPlaquetteMark n β p q (c,v)*(W v*w v))=0 by rw [hn,zero_div]
  change (∫v in E,pairPlaquetteMark n β p q (c,v)*(W v*w v)
    ∂Measure.pi (fun _ : Coordinate n => (volume : Measure SU2).prod volume))=0
  have hmap:=(measurePreserving_pairFieldEquiv n).setIntegral_preimage_emb (pairFieldEquiv n).measurableEmbedding
    (fun v : PairField n => pairPlaquetteMark n β p q (c,v)*(W v*w v)) E
  rw [←hmap]
  have hpre : (pairFieldEquiv n) ⁻¹' E={z : GroupField n×GroupField n | fieldReplicaBad n (thermalRadius retainedThermalBudget β) z=B} := by
    ext z
    exact congrArg (fun T : Finset (Coordinate n) => T=B) (pairBad_pairFieldEquiv n _ z) |>.to_iff
  rw [hpre]
  have hn:=retained_disconnected_generated_numerator n hβ hr hrπ c e B a p q hno
  simpa only [W,w,H,K,Equiv.symm_apply_apply,MeasurableEquiv.symm_apply_apply] using hn





/-- All nonempty direct and bridge-curvature witnesses for the clipped core. -/
def activeCurvatureBad (n : ℕ) (c : CoarseConfig n) : Finset (ActiveCurvatureWitness n) :=
  Finset.univ.filter (fun p => p.val∈curvatureBad n c)
lemma measurable_activeCurvatureBad (n : ℕ) : Measurable (activeCurvatureBad n):=by
  apply measurable_finset_iff.mpr
  intro p
  have h : Measurable (fun c=>p.val∈curvatureBad n c):=(measurable_finset_mem p.val).comp (measurable_curvatureBad n)
  simpa only [activeCurvatureBad,Finset.mem_filter,Finset.mem_univ,true_and] using h

abbrev RetainedDefect (n : ℕ) := Coordinate n⊕ActiveCurvatureWitness n
def retainedDefects (n : ℕ) (r : ℝ) (z : CoarseConfig n × PairField n) : Finset (RetainedDefect n) :=
  (pairBad n r z.2).disjSum (activeCurvatureBad n z.1)
lemma measurable_retainedDefects (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi) : Measurable (retainedDefects n r) := by
  have hp : Measurable (pairBad n r) := measurable_to_countable'
    (CoordinatePattern.measurableSet_bad (measurableSet_pairGood hrπ))
  apply measurable_finset_iff.mpr
  intro j
  cases j with
  | inl l =>
    have h : Measurable (fun z : CoarseConfig n × PairField n => l∈pairBad n r z.2) :=
      (measurable_finset_mem l).comp (hp.comp measurable_snd)
    simpa only [retainedDefects,Finset.inl_mem_disjSum] using h
  | inr p =>
    have h : Measurable (fun z : CoarseConfig n × PairField n => p∈activeCurvatureBad n z.1) :=
      (measurable_finset_mem p).comp ((measurable_activeCurvatureBad n).comp measurable_fst)
    simpa only [retainedDefects,Finset.inr_mem_disjSum] using h

lemma activeCurvatureBad_energy (n : ℕ) {β B : ℝ} (hβ : 0<β)
    (hB : B≤β*referenceActionThreshold) (c : CoarseConfig n) (p : ActiveCurvatureWitness n)
    (hp : p∈activeCurvatureBad n c) : B≤β*plaquetteAction (witnessCoarseLabel p.val) c:=by
  have hr:=(Finset.mem_filter.mp ((Finset.mem_filter.mp hp).2)).2
  exact hB.trans (mul_le_mul_of_nonneg_left hr.le hβ.le)

/-- The complete physical defect mask has a joint exponential cost under
the actual generated coarse/pair law, without conditional independence. -/
theorem pairEliminatedReplicaLaw_defect_tail_le (n : ℕ) {β ρ r : ℝ} (hβ : 0<β) (hρ : 0≤ρ)
    (hr : 0<r) (hrπ : r<Real.pi) (hthermal : coordinateThreshold (32*ρ)≤β*r^2)
    (hcurv : curvatureThreshold (32*ρ)≤β*referenceActionThreshold)
    (K : Finset (Coordinate n)) (S : Finset (RetainedDefect n)) :
    (pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K)).real
      {z | S⊆retainedDefects n r z}≤(Real.exp (-(ρ/16)))^S.card := by
  have :=pairEliminatedReplicaLaw_probability n β hr hrπ (relativeMarkedGoodRegion n K)
    (measurable_relativeMarkedGoodRegion n K)
  let T := S.toRight.image (fun p : ActiveCurvatureWitness n => p.val)
  have hsub : {z | S⊆retainedDefects n r z}⊆
      retainedCurvatureEvent n β (32*ρ) T ×ˢ {v | S.toLeft⊆pairBad n r v} := by
    intro z hz
    have hparts : S.toLeft⊆pairBad n r z.2 ∧ S.toRight⊆activeCurvatureBad n z.1 :=
      Finset.subset_disjSum.mp hz
    refine ⟨?_,hparts.1⟩
    intro p hp
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hp
    exact activeCurvatureBad_energy n hβ hcurv z.1 v (hparts.2 hv)
  have htail:=pairEliminatedReplicaLaw_bad_tail_le n (ρ:=32*ρ) hβ (by positivity) hr hrπ hthermal (relativeMarkedGoodRegion n K)
    (measurable_relativeMarkedGoodRegion n K) (relativeMarkedGoodRegion_disjoint n K) S.toLeft T
  apply (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
  apply htail.trans_eq
  have hT : T.card=S.toRight.card := Finset.card_image_of_injective _ Subtype.val_injective
  rw [hT,←Real.exp_nat_mul]
  congr 1
  have hc : (S.toLeft.card:ℝ)+(S.toRight.card:ℝ)=(S.card:ℝ) := by
    exact_mod_cast Finset.card_toLeft_add_card_toRight (u:=S)
  rw [hc]
  ring

lemma continuous_expCoordinates (n : ℕ) : Continuous (expCoordinates n):=by
  apply continuous_pi
  intro l
  exact continuous_expChart.comp (continuous_apply l)

lemma continuous_referenceCompactWeight (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) :
    Continuous (fun z : CoarseConfig n × CompactField n r =>
      SU2WilsonSmallField.TwoScale.compactWeight n β z.1 1 1  hr hrπ z.2) := by
  have he (z : CoarseConfig n × CompactField n r) :
      SU2WilsonSmallField.TwoScale.compactWeight n β z.1 1 1  hr hrπ z.2=
      Real.exp (logGroupDensity n β (z.1,expCoordinates n (closedBallPiInclusion r z.2)))*
        productJacobian (closedBallPiInclusion r z.2) := by
    have hA : ∀l,‖closedBallPiInclusion r z.2 l‖<Real.pi:=fun l=>
      ((norm_le_pi_norm _ l).trans (closedBallPiInclusion_norm_le hr.le z.2)).trans_lt hrπ
    change Real.exp (-coordinateHamiltonian n β z.1 1 1 (closedBallPiInclusion r z.2))=_
    rw [coordinateHamiltonian_eq n β z.1 1 1 _ hA]
    have heq:=groupWeight_exp n β z.1 (closedBallPiInclusion r z.2)
    change groupWeight n β z.1 (expCoordinates n (closedBallPiInclusion r z.2))=_ at heq
    rw [logGroupDensity,Real.exp_log (groupWeight_pos n β _ _),heq]
    rw [neg_sub,sub_eq_add_neg,Real.exp_add,Real.exp_log (productJacobian_pos (fun l _=>by
      simpa only [Metric.mem_ball,dist_zero_right] using hA l))]
    rw [neg_mul]
    ring
  simp_rw [he]
  have hfield : Continuous (fun z : CoarseConfig n × CompactField n r =>
      (z.1,expCoordinates n (closedBallPiInclusion r z.2))) :=
    continuous_fst.prodMk ((continuous_expCoordinates n).comp ((continuous_closedBallPiInclusion r).comp continuous_snd))
  apply ((continuous_logGroupDensity n β).comp hfield).rexp.mul
  have hj : Continuous (fun A : Coordinate n → Vector => productJacobian A) := by
    unfold productJacobian
    fun_prop
  exact hj.comp ((continuous_closedBallPiInclusion r).comp continuous_snd)

set_option backward.isDefEq.respectTransparency true in
lemma continuous_referenceCompactLogNormalizer (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (s : Finset (Coordinate n)) :
    Continuous (fun z : CoarseConfig n × CompactField n r =>
      SU2WilsonSmallField.TwoScale.compactLogNormalizer n β z.1 1 1  hr hrπ s z.2) := by
  have :=closedBallProbability_probability (E:=Vector) hr
  have hpin : Continuous (fun z : (CoarseConfig n × CompactField n r) × CompactField n r =>
      pin sᶜ z.1.2 z.2) := by
    apply continuous_pi
    intro j
    by_cases hj : j∈sᶜ
    · have h₁ : Continuous (fun z : (CoarseConfig n × CompactField n r) × CompactField n r => z.1.2) := continuous_fst.snd
      have he : Continuous (fun v : CompactField n r => v j) := continuous_apply j
      simpa only [pin,hj,↓reduceIte,Function.comp_def] using he.comp h₁
    · have h₂ : Continuous (fun z : (CoarseConfig n × CompactField n r) × CompactField n r => z.2) := continuous_snd
      have he : Continuous (fun v : CompactField n r => v j) := continuous_apply j
      simpa only [pin,hj,↓reduceIte,Function.comp_def] using he.comp h₂
  have harg : Continuous (fun z : (CoarseConfig n × CompactField n r) × CompactField n r =>
      (z.1.1,pin sᶜ z.1.2 z.2)) := continuous_fst.fst.prodMk hpin
  have hh : Continuous (fun z : (CoarseConfig n × CompactField n r) × CompactField n r =>
      SU2WilsonSmallField.TwoScale.compactWeight n β z.1.1 1 1  hr hrπ (pin sᶜ z.1.2 z.2)) :=
    by simpa only [Function.comp_def] using (continuous_referenceCompactWeight n β hr hrπ).comp harg
  have havg : Continuous (fun z : CoarseConfig n × CompactField n r =>
      average (closedBallProbability (E:=Vector) r) sᶜ
        (SU2WilsonSmallField.TwoScale.compactWeight n β z.1 1 1  hr hrπ) z.2) := by
    simp only [average_apply]
    exact continuous_integral_compact
      (Measure.pi fun _ : Coordinate n => closedBallProbability (E:=Vector) r)
      (fun z : (CoarseConfig n × CompactField n r) × CompactField n r =>
        SU2WilsonSmallField.TwoScale.compactWeight n β z.1.1 1 1  hr hrπ (pin sᶜ z.1.2 z.2)) hh
  change Continuous (fun z : CoarseConfig n × CompactField n r => Real.log
    (average (closedBallProbability (E:=Vector) r) sᶜ
      (SU2WilsonSmallField.TwoScale.compactWeight n β z.1 1 1  hr hrπ) z.2))
  exact havg.log (fun z => (average_pos _ _ _
    (SU2WilsonSmallField.TwoScale.compactWeight_pos n β z.1 1 1 hr hrπ) z.2).ne')

set_option backward.isDefEq.respectTransparency true in
lemma measurable_jointCoreNormalizerShell (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (C H : Finset (Coordinate n))
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) (j : Coordinate n) (R : ℝ) (m : ℕ) :
    Measurable (fun z : CoarseConfig n × GroupField n =>
      coreNormalizerShell n β z.1  hr hrπ C H e j R m z.2) := by
  have hpin : Measurable (fun z : CoarseConfig n × GroupField n =>
      (z.1,pin C (fun _ => compactZero hr.le) (compactClippedField n hr hrπ.le z.2))) :=
    measurable_fst.prodMk ((pinMap C).continuous.measurable.comp
      (measurable_const.prodMk ((measurable_compactClippedField n hr hrπ.le).comp measurable_snd)))
  have ha (T : Finset (Coordinate n)) : Measurable (fun z : CoarseConfig n × GroupField n =>
      SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor n β z.1 1 1  hr hrπ C T j (compactClippedField n hr hrπ.le z.2)) :=
    by
      unfold SU2WilsonSmallField.TwoScale.maskedNormalizerAnchor SU2WilsonSmallField.TwoScale.heldNormalizerAnchor
      convert ((continuous_referenceCompactLogNormalizer n β hr hrπ (insert j (C∪T))ᶜ).measurable.comp hpin).sub
        ((continuous_referenceCompactLogNormalizer n β hr hrπ (C∪T)ᶜ).measurable.comp hpin) using 1
      rfl
  unfold coreNormalizerShell
  split_ifs
  · unfold maskedNormalizerShell
    convert (ha _).sub (ha _) using 1 <;> rfl
  · exact measurable_const

set_option backward.isDefEq.respectTransparency true

lemma measurable_jointCoreShellActivation (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (C H : Finset (Coordinate n))
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) (R : ℝ) (i : ReconstructionShell n) :
    Measurable (fun z : CoarseConfig n × (GroupField n×GroupField n) =>
      coreShellActivation n β z.1  hr hrπ C H e R i z.2) := by
  have h₁ : Measurable (fun z : CoarseConfig n × (GroupField n×GroupField n) =>
      coreNormalizerShell n β z.1  hr hrπ C H e i.1 R i.2.val z.2.1) :=
    by simpa only [Function.comp_def] using
      (measurable_jointCoreNormalizerShell n β hr hrπ C H e i.1 R i.2.val).comp
        (measurable_fst.prodMk measurable_snd.fst)
  have h₂ : Measurable (fun z : CoarseConfig n × (GroupField n×GroupField n) =>
      coreNormalizerShell n β z.1  hr hrπ C H e i.1 R i.2.val z.2.2) :=
    by simpa only [Function.comp_def] using
      (measurable_jointCoreNormalizerShell n β hr hrπ C H e i.1 R i.2.val).comp
        (measurable_fst.prodMk measurable_snd.snd)
  unfold coreShellActivation factorActivation pairRemainder
  exact ((h₁.add h₂).add measurable_const).exp.sub_const 1 |>.div
    (measurable_const.add (((h₁.add h₂).add measurable_const).exp.sub_const 1))

/-- Auxiliary shell probabilities for the actual background-dependent common
pair integration region. -/
def retainedShellActivation (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (K : Finset (Coordinate n)) (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n)))
    (i : ReconstructionShell n) (z : CoarseConfig n × PairField n) : ℝ :=
  coreShellActivation n β z.1  hr hrπ (referenceBadCore n z.1)
    (relativeMarkedGoodRegion n K z.1 (pairBad n r z.2))ᶜ e retainedProtectionScale i
      ((pairFieldEquiv n).symm z.2)

lemma measurable_retainedShellActivation (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (K : Finset (Coordinate n)) (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n)))
    (i : ReconstructionShell n) : Measurable (retainedShellActivation n β hr hrπ K e i) := by
  have hf (C H : Finset (Coordinate n)) : Measurable (fun z : CoarseConfig n × PairField n =>
      coreShellActivation n β z.1  hr hrπ C H e retainedProtectionScale i
        ((pairFieldEquiv n).symm z.2)) :=
    by simpa only [Function.comp_def] using
      (measurable_jointCoreShellActivation n β hr hrπ C H e retainedProtectionScale i).comp
        (measurable_fst.prodMk ((pairFieldEquiv n).symm.measurable.comp measurable_snd))
  have hall : Measurable (fun z : (CoarseConfig n × PairField n) ×
      (Finset (Coordinate n)×Finset (Coordinate n)) =>
      coreShellActivation n β z.1.1  hr hrπ z.2.1 z.2.2 e
        retainedProtectionScale i ((pairFieldEquiv n).symm z.1.2)) :=
    measurable_from_prod_countable_left (fun T => hf T.1 T.2)
  have hbad : Measurable (pairBad n r) := measurable_to_countable'
    (CoordinatePattern.measurableSet_bad (measurableSet_pairGood hrπ.le))
  have hcore : Measurable (fun z : CoarseConfig n × PairField n => referenceBadCore n z.1) :=
    (measurable_referenceBadCore n).comp measurable_fst
  have hheld : Measurable (fun z : CoarseConfig n × PairField n =>
      (relativeMarkedGoodRegion n K z.1 (pairBad n r z.2))ᶜ) :=
    by
      have hmap : Measurable (fun T : Finset (Coordinate n)×Finset (Coordinate n) =>
          (markedGoodRegion n K (T.1∪T.2))ᶜ) := measurable_of_countable _
      have harg : Measurable (fun z : CoarseConfig n × PairField n =>
          (referenceBadCore n z.1,pairBad n r z.2)) := hcore.prodMk (hbad.comp measurable_snd)
      simpa only [Function.comp_def,relativeMarkedGoodRegion] using hmap.comp harg
  unfold retainedShellActivation
  simpa only [Function.comp_def,id_eq] using hall.comp (measurable_id.prodMk (hcore.prodMk hheld))

lemma retainedShellActivation_bounds (n : ℕ) {β : ℝ} (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (K : Finset (Coordinate n)) (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n)))
    (i : ReconstructionShell n) (z : CoarseConfig n × PairField n) :
    0≤retainedShellActivation n β hr hrπ K e i z ∧
    retainedShellActivation n β hr hrπ K e i z≤1 ∧
    retainedShellActivation n β hr hrπ K e i z≤Real.exp (4*retainedShellBound i.2.val)-1 := by
  have hv:=retained_thermal_validity hβ
  have h:=coreShellActivation_bounds n hv.1 hr hv.2.2.2.1 hrπ z.1
    (referenceBadCore n z.1) (relativeMarkedGoodRegion n K z.1 (pairBad n (thermalRadius retainedThermalBudget β) z.2))ᶜ
    (referenceBadCore_admissible n z.1) e retainedProtectionScale i ((pairFieldEquiv n).symm z.2)
  refine ⟨h.1,h.2.1,h.2.2.trans_eq ?_⟩
  congr 2
  unfold retainedShellBound SU2WilsonSmallField.TwoScale.boundaryPatchDecay
  rw [show 8*β*(thermalRadius retainedThermalBudget β)^2=8*retainedThermalBudget by
    nlinarith [hv.2.2.1]]
  ring

/-- The shell labels extend the exact generated coarse/pair law. -/
def retainedReconstructionLaw (n : ℕ) (β : ℝ) {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi)
    (K : Finset (Coordinate n)) (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) :
    Measure ((CoarseConfig n × PairField n) × (ReconstructionShell n → Bool)) :=
  activationLaw (pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K))
    (retainedShellActivation n β hr hrπ K e)

lemma retainedReconstructionLaw_probability (n : ℕ) {β : ℝ} (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (K : Finset (Coordinate n)) (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) :
    IsProbabilityMeasure (retainedReconstructionLaw n β hr hrπ K e) := by
  have :=pairEliminatedReplicaLaw_probability n β hr hrπ (relativeMarkedGoodRegion n K)
    (measurable_relativeMarkedGoodRegion n K)
  exact activationLaw_probability _ _ (measurable_retainedShellActivation n β hr hrπ K e)
    (fun i z => (retainedShellActivation_bounds n hβ hr hrπ K e i z).1)
    (fun i z => (retainedShellActivation_bounds n hβ hr hrπ K e i z).2.1)

theorem integral_retainedReconstructionLaw_fst (n : ℕ) {β : ℝ} (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (K : Finset (Coordinate n)) (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n)))
    (F : CoarseConfig n × PairField n → ℝ)
    (hF : Integrable F (pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K))) :
    (∫z,F z.1 ∂retainedReconstructionLaw n β hr hrπ K e)=
      ∫z,F z ∂pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K) := by
  have :=pairEliminatedReplicaLaw_probability n β hr hrπ (relativeMarkedGoodRegion n K)
    (measurable_relativeMarkedGoodRegion n K)
  exact integral_finiteWeightedExtension_fst _ _
    (measurable_activationWeight _ (measurable_retainedShellActivation n β hr hrπ K e))
    (fun z a => activationWeight_nonneg (fun i => (retainedShellActivation_bounds n hβ hr hrπ K e i z).1)
      (fun i => (retainedShellActivation_bounds n hβ hr hrπ K e i z).2.1) a)
    (fun z => sum_activationWeight _) F hF

lemma retainedReconstructionLaw_mark_memLp (n : ℕ) {β : ℝ} (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (K : Finset (Coordinate n)) (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n)))
    (p q : Plaquette 4 (doubleIndex (doubleIndex n))) :
    MemLp (fun z => pairPlaquetteMark n β p q z.1) 2 (retainedReconstructionLaw n β hr hrπ K e) := by
  have :=retainedReconstructionLaw_probability n hβ hr hrπ K e
  exact MemLp.of_bound ((pairPlaquetteMark n β p q).continuous.measurable.comp measurable_fst).aestronglyMeasurable
    ‖pairPlaquetteMark n β p q‖ (ae_of_all _ (fun z => (pairPlaquetteMark n β p q).norm_coe_le_norm z.1))

theorem retainedReconstructionLaw_mark_second_le (n : ℕ) {β : ℝ} (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (K : Finset (Coordinate n)) (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n)))
    (p q : Plaquette 4 (doubleIndex (doubleIndex n))) (hp : coordinateSupport n p⊆K) (hq : coordinateSupport n q⊆K) :
    (∫z,(pairPlaquetteMark n β p q z.1)^2 ∂retainedReconstructionLaw n β hr hrπ K e)≤Retained.replicaMarkBudget^2 := by
  have :=pairEliminatedReplicaLaw_probability n β hr hrπ (relativeMarkedGoodRegion n K)
    (measurable_relativeMarkedGoodRegion n K)
  have h:=integral_retainedReconstructionLaw_fst n hβ hr hrπ K e
    (fun z => (pairPlaquetteMark n β p q z)^2)
    (IntegralKernel.integrable_continuous_fun _ ((pairPlaquetteMark n β p q).continuous.pow 2))
  rw [h]
  exact pairEliminatedReplicaLaw_mark_second_le n (retainedCouplingThreshold_pos.trans_le hβ) hr hrπ p q K hp hq


lemma retainedShellBound_pos (m : ℕ) : 0<retainedShellBound m := by
  unfold retainedShellBound
  positivity [retainedThermalBudget_pos,SU2WilsonSmallField.TwoScale.boundaryPatchCoefficient_pos]

def retainedLabelEquiv (n : ℕ) : (RetainedDefect n⊕ReconstructionShell n)≃RetainedReconstructionLabel n :=
  Equiv.sumAssoc _ _ _

lemma retainedReconstructionActive_combined (n : ℕ) (r : ℝ)
    (z : (CoarseConfig n × PairField n) × (ReconstructionShell n → Bool))
    (i : RetainedReconstructionLabel n) :
    retainedReconstructionActive n z.1.1 (pairBad n r z.1.2) z.2 i ↔
      combinedActivation (retainedDefects n r) z ((retainedLabelEquiv n).symm i) := by
  rcases i with j|p|k
  · simp only [retainedReconstructionActive,retainedLabelEquiv,Equiv.sumAssoc,
      Equiv.coe_fn_symm_mk,Sum.elim_inl,Function.comp_apply,combinedActivation,retainedDefects,Finset.inl_mem_disjSum]
  · simp only [retainedReconstructionActive,retainedLabelEquiv,Equiv.sumAssoc,
      Equiv.coe_fn_symm_mk,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,combinedActivation,retainedDefects,Finset.inr_mem_disjSum,
      activeCurvatureBad,Finset.mem_filter,Finset.mem_univ,true_and]
  · rfl

/-- The marked cost includes relative defects, physical curvature witnesses,
and all selected normalizer shells under the actual generated joint law. -/
theorem retainedReconstructionLaw_marked_joint_tail_le (n : ℕ) {β : ℝ} (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (K : Finset (Coordinate n)) (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n)))
    (p q : Plaquette 4 (doubleIndex (doubleIndex n))) (hp : coordinateSupport n p⊆K) (hq : coordinateSupport n q⊆K)
    (S : Finset (RetainedReconstructionLabel n)) :
    ((retainedReconstructionLaw n β hr hrπ K e).withDensity
      (fun z => ENNReal.ofReal |pairPlaquetteMark n β p q z.1|)).real
      {z | ∀i∈S,retainedReconstructionActive n z.1.1
        (pairBad n (thermalRadius retainedThermalBudget β) z.1.2) z.2 i}≤
      Retained.replicaMarkBudget*(∏i∈S,retainedReconstructionActivity n i) := by
  have :=pairEliminatedReplicaLaw_probability n β hr hrπ (relativeMarkedGoodRegion n K)
    (measurable_relativeMarkedGoodRegion n K)
  have hv:=retained_thermal_validity hβ
  have hb0 : 0<β:=retainedCouplingThreshold_pos.trans_le hβ
  let ρ:=Real.exp (-(retainedWitnessCost/16))
  let b:=fun i : ReconstructionShell n => Real.exp (4*retainedShellBound i.2.val)-1
  have hb (i : ReconstructionShell n) : 0≤b i :=
    sub_nonneg.mpr (Real.one_le_exp (by have :=retainedShellBound_pos i.2.val;positivity))
  have hthermal : coordinateThreshold (32*retainedWitnessCost)≤β*(thermalRadius retainedThermalBudget β)^2 := by
    rw [hv.2.2.1]
    exact le_rfl
  have htail:=pairEliminatedReplicaLaw_defect_tail_le n hb0 retainedWitnessCost_pos.le
    hr hrπ hthermal hv.2.2.2.2.2 K
  let T:=S.image (retainedLabelEquiv n).symm
  have h:=combinedActivation_marked_tail_le
    (pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K))
    (retainedDefects n (thermalRadius retainedThermalBudget β)) (measurable_retainedDefects n hrπ.le)
    (ρ:=ρ) (Real.exp_nonneg _) htail
    (retainedShellActivation n β hr hrπ K e) (measurable_retainedShellActivation n β hr hrπ K e)
    (fun i z => (retainedShellActivation_bounds n hβ hr hrπ K e i z).1)
    (fun i z => (retainedShellActivation_bounds n hβ hr hrπ K e i z).2.1)
    b hb (fun i z => (retainedShellActivation_bounds n hβ hr hrπ K e i z).2.2)
    (retainedReconstructionLaw_mark_memLp n hβ hr hrπ K e p q) Retained.replicaMarkBudget_pos.le
    (retainedReconstructionLaw_mark_second_le n hβ hr hrπ K e p q hp hq) T
  have he : {z : (CoarseConfig n × PairField n) × (ReconstructionShell n → Bool) |
      ∀i∈T,combinedActivation (retainedDefects n (thermalRadius retainedThermalBudget β)) z i}=
      {z | ∀i∈S,retainedReconstructionActive n z.1.1
        (pairBad n (thermalRadius retainedThermalBudget β) z.1.2) z.2 i} := by
    ext z
    constructor
    · intro hz i hi
      exact (retainedReconstructionActive_combined n _ z i).mpr
        (hz _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩))
    · intro hz j hj
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
      exact (retainedReconstructionActive_combined n _ z i).mp (hz i hi)
  have hw (i : RetainedReconstructionLabel n) :
      Real.sqrt (Sum.elim (fun _ : RetainedDefect n => ρ) b ((retainedLabelEquiv n).symm i))=
        retainedReconstructionActivity n i := by
    rcases i with j|v|k
    · change Real.sqrt (Real.exp (-(retainedWitnessCost/16)))=Real.exp (-retainedWitnessCost/32)
      rw [←Real.exp_half]
      congr 1
      ring
    · change Real.sqrt (Real.exp (-(retainedWitnessCost/16)))=Real.exp (-retainedWitnessCost/32)
      rw [←Real.exp_half]
      congr 1
      ring
    · rfl
  have hprod : (∏i∈T,Real.sqrt (Sum.elim (fun _ : RetainedDefect n => ρ) b i))=
      ∏i∈S,retainedReconstructionActivity n i := by
    rw [Finset.prod_image (fun x _ y _ h => (retainedLabelEquiv n).symm.injective h)]
    exact Finset.prod_congr rfl (fun i _ => hw i)
  rw [he,hprod] at h
  exact h


def retainedReconstructionConnectedEvent (n : ℕ) (r : ℝ) (p q : Plaquette 4 (doubleIndex (doubleIndex n))) :
    Set ((CoarseConfig n × PairField n) × (ReconstructionShell n → Bool)) :=
  {z | retainedReconstructionConnection n z.1.1 (pairBad n r z.1.2) z.2 p q}

lemma measurableSet_retainedReconstructionConnectedEvent (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi)
    (p q : Plaquette 4 (doubleIndex (doubleIndex n))) : MeasurableSet (retainedReconstructionConnectedEvent n r p q) := by
  let A := fun (T : Finset (RetainedDefect n)) (a : ReconstructionShell n → Bool)
      (i : RetainedReconstructionLabel n) =>
    Sum.elim (fun j => j∈T) (fun j => a j=true) ((retainedLabelEquiv n).symm i)
  let D := {w : Finset (RetainedDefect n) × (ReconstructionShell n → Bool) |
    ∃x∈reconstructionPatch n retainedProtectionScale p,∃y∈reconstructionPatch n retainedProtectionScale q,
      (selectedSupportGraph (retainedReconstructionSupport n) (A w.1 w.2)).Reachable x y}
  have he : retainedReconstructionConnectedEvent n r p q=
      (fun z : (CoarseConfig n × PairField n) × (ReconstructionShell n → Bool) =>
        (retainedDefects n r z.1,z.2)) ⁻¹' D := by
    ext z
    have ha : retainedReconstructionActive n z.1.1 (pairBad n r z.1.2) z.2=
        A (retainedDefects n r z.1) z.2 := by
      funext i
      apply propext
      have h:=retainedReconstructionActive_combined n r z i
      apply h.trans
      cases hidx : (retainedLabelEquiv n).symm i <;> simp only [combinedActivation,A,hidx,Sum.elim_inl,Sum.elim_inr]
    change (∃x∈reconstructionPatch n retainedProtectionScale p,∃y∈reconstructionPatch n retainedProtectionScale q,
      (selectedSupportGraph (retainedReconstructionSupport n)
        (retainedReconstructionActive n z.1.1 (pairBad n r z.1.2) z.2)).Reachable x y)↔_
    rw [ha]
    rfl
  rw [he]
  exact (Set.toFinite D).measurableSet.preimage
    (((measurable_retainedDefects n hrπ).comp measurable_fst).prodMk measurable_snd)

/-- The exact generated-law marked connection has a volume-independent
exponential spatial bound. -/
theorem retainedReconstructionLaw_marked_connection_le (n : ℕ) {β : ℝ} (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n)))
    (p q : Plaquette 4 (doubleIndex (doubleIndex n)))
    (hfar : 2*retainedProtectionScale+14<WilsonMaxwellBlock.Spatial.separation p q) :
    let K:=coordinateSupport n p∪coordinateSupport n q
    ((retainedReconstructionLaw n β hr hrπ K e).withDensity
      (fun z => ENNReal.ofReal |pairPlaquetteMark n β p q z.1|)).real
      (retainedReconstructionConnectedEvent n (thermalRadius retainedThermalBudget β) p q)≤
        (Retained.replicaMarkBudget/7)*((reconstructionPatch n retainedProtectionScale p).card:ℝ)*
          Real.exp (-retainedSpatialRate*(WilsonMaxwellBlock.Spatial.separation p q-(2*retainedProtectionScale+14))) := by
  dsimp only
  let K:=coordinateSupport n p∪coordinateSupport n q
  let μ:=retainedReconstructionLaw n β hr hrπ K e
  have :=retainedReconstructionLaw_probability n hβ hr hrπ K e
  have hN:=retainedReconstructionLaw_mark_memLp n hβ hr hrπ K e p q
  have hi : Integrable (fun z => |pairPlaquetteMark n β p q z.1|) μ := by
    simpa only [Real.norm_eq_abs] using (hN.integrable (by norm_num)).norm
  have :=finite_withDensity_of_nonneg_integrable μ hi (fun z => abs_nonneg _)
  have h:=support_patch_connection_le (μ.withDensity (fun z => ENNReal.ofReal |pairPlaquetteMark n β p q z.1|))
    (retainedReconstructionSupport n) (retainedReconstructionSupport_nonempty n)
    (fun z => retainedReconstructionActive n z.1.1 (pairBad n (thermalRadius retainedThermalBudget β) z.1.2) z.2)
    (coordinatePosition n) (retainedReconstructionDiameter n) (retainedReconstructionActivity n)
    (fun i x hx y hy => retainedReconstructionSupport_dist_le n i hx hy) (retainedReconstructionActivity_nonneg n)
    (δ:=retainedSpatialRate) (M:=Retained.replicaMarkBudget) (q:=1/8)
    (s:=WilsonMaxwellBlock.Spatial.separation p q-(2*retainedProtectionScale+14))
    retainedSpatialRate_pos.le Retained.replicaMarkBudget_pos.le (by norm_num) (by norm_num)
    (retained_reconstruction_support_row_le n)
    (retainedReconstructionLaw_marked_joint_tail_le n hβ hr hrπ K e p q Finset.subset_union_left Finset.subset_union_right)
    (reconstructionPatch n retainedProtectionScale p) (reconstructionPatch n retainedProtectionScale q)
    (reconstructionPatch_disjoint_of_separation n retainedProtectionScale p q hfar)
    (fun x hx y hy => reconstructionPatch_separation n retainedProtectionScale p q hx hy)
  apply h.trans_eq
  norm_num
  ring


set_option backward.isDefEq.respectTransparency false
section ConditionalPatternCancellation

lemma measurableSet_retainedDisconnected_fiber (n : ℕ) {r : ℝ} (hrπ : r≤Real.pi)
    (c : CoarseConfig n) (a : ReconstructionShell n → Bool) (p q : Plaquette 4 (doubleIndex (doubleIndex n))) :
    MeasurableSet {v : PairField n | ¬retainedReconstructionConnection n c (pairBad n r v) a p q} := by
  have hm : Measurable (pairBad n r) := measurable_to_countable'
    (CoordinatePattern.measurableSet_bad (measurableSet_pairGood hrπ))
  exact hm (Set.toFinite {B | ¬retainedReconstructionConnection n c B a p q}).measurableSet

/-- Summing all common bad patterns preserves the exact conditional cancellation. -/
theorem retained_disconnected_label_integral (n : ℕ) {β : ℝ} (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (c : CoarseConfig n) (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n)))
    (a : ReconstructionShell n → Bool) (p q : Plaquette 4 (doubleIndex (doubleIndex n))) :
    let K:=coordinateSupport n p∪coordinateSupport n q
    (∫v in {v : PairField n | ¬retainedReconstructionConnection n c
        (pairBad n (thermalRadius retainedThermalBudget β) v) a p q},
      pairPlaquetteMark n β p q (c,v)*activationWeight
        (fun i => retainedShellActivation n β hr hrπ K e i (c,v)) a
      ∂pairEliminatedLaw n β c hr hrπ (relativeMarkedGoodRegion n K c))=0 := by
  dsimp only
  let K:=coordinateSupport n p∪coordinateSupport n q
  let μ:=pairEliminatedLaw n β c hr hrπ (relativeMarkedGoodRegion n K c)
  have : IsProbabilityMeasure μ:=pairEliminatedLaw_probability n β c hr hrπ _
  let w:=fun v : PairField n => activationWeight (fun i => retainedShellActivation n β hr hrπ K e i (c,v)) a
  let F:=fun v : PairField n => pairPlaquetteMark n β p q (c,v)*w v
  let D:={v : PairField n | ¬retainedReconstructionConnection n c (pairBad n (thermalRadius retainedThermalBudget β) v) a p q}
  have hD:=measurableSet_retainedDisconnected_fiber n hrπ.le c a p q
  have hw : Measurable w:=measurable_activationWeight _
    (fun i => (measurable_retainedShellActivation n β hr hrπ K e i).comp (measurable_const.prodMk measurable_id)) a
  have hw1 (v : PairField n) : ‖w v‖≤1 := by
    have h0:=activationWeight_nonneg (fun i => (retainedShellActivation_bounds n hβ hr hrπ K e i (c,v)).1)
      (fun i => (retainedShellActivation_bounds n hβ hr hrπ K e i (c,v)).2.1) a
    simpa only [w,Real.norm_eq_abs,abs_of_nonneg h0] using
      activationWeight_le_one (fun i => (retainedShellActivation_bounds n hβ hr hrπ K e i (c,v)).1)
        (fun i => (retainedShellActivation_bounds n hβ hr hrπ K e i (c,v)).2.1) a
  have hi : Integrable F μ :=
    (IntegralKernel.integrable_continuous_fun μ ((pairPlaquetteMark n β p q).continuous.comp
      (continuous_const.prodMk continuous_id))).mul_bdd hw.aestronglyMeasurable (ae_of_all _ hw1)
  change (∫v in D,F v ∂μ)=0
  rw [←integral_indicator hD,setIntegral_finite_fibers
    (pairBad n (thermalRadius retainedThermalBudget β))
    (CoordinatePattern.measurableSet_bad (measurableSet_pairGood hrπ.le)) (hi.indicator hD)]
  apply Finset.sum_eq_zero
  intro B hB
  by_cases hno : ¬retainedReconstructionConnection n c B a p q
  · have he : (∫v in {v : PairField n | pairBad n (thermalRadius retainedThermalBudget β) v=B},D.indicator F v ∂μ)=
        ∫v in {v : PairField n | pairBad n (thermalRadius retainedThermalBudget β) v=B},F v ∂μ := by
      apply setIntegral_congr_fun (CoordinatePattern.measurableSet_bad (measurableSet_pairGood hrπ.le) B)
      intro v hv
      apply Set.indicator_of_mem
      change ¬retainedReconstructionConnection n c (pairBad n (thermalRadius retainedThermalBudget β) v) a p q
      rw [show pairBad n (thermalRadius retainedThermalBudget β) v=B from hv]
      exact hno
    rw [he]
    have h:=retained_disconnected_generated_integral n hβ hr hrπ c e B a p q hno
    dsimp only at h
    rw [←h]
    apply setIntegral_congr_fun (CoordinatePattern.measurableSet_bad (measurableSet_pairGood hrπ.le) B)
    intro v hv
    dsimp only [F,w,retainedShellActivation]
    rw [show pairBad n (thermalRadius retainedThermalBudget β) v=B from hv]
  · apply setIntegral_eq_zero_of_forall_eq_zero
    intro v hv
    apply Set.indicator_of_notMem
    change ¬¬retainedReconstructionConnection n c (pairBad n (thermalRadius retainedThermalBudget β) v) a p q
    rw [show pairBad n (thermalRadius retainedThermalBudget β) v=B from hv]
    exact hno
end ConditionalPatternCancellation

section SignedCoarseCancellation

set_option backward.isDefEq.respectTransparency true

/-- Every bounded measurable retained-field multiplier preserves disconnected
cancellation. In particular the multiplier may select the sign of each fiber's
covariance before the coarse-field average. -/
theorem retainedReconstructionLaw_disconnected_signed_integral (n : ℕ) {β : ℝ}
    (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) (p q : Plaquette 4 (doubleIndex (doubleIndex n)))
    (σ : CoarseConfig n → ℝ) (hσ : Measurable σ) (hσ1 : ∀c,‖σ c‖≤1) :
    let K:=coordinateSupport n p∪coordinateSupport n q
    (∫z in (retainedReconstructionConnectedEvent n (thermalRadius retainedThermalBudget β) p q)ᶜ,
      σ z.1.1*pairPlaquetteMark n β p q z.1 ∂retainedReconstructionLaw n β hr hrπ K e)=0 := by
  dsimp only
  let K:=coordinateSupport n p∪coordinateSupport n q
  let μ:=pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K)
  have : IsProbabilityMeasure μ:=pairEliminatedReplicaLaw_probability n β hr hrπ _
    (measurable_relativeMarkedGoodRegion n K)
  let N:=pairPlaquetteMark n β p q
  let F:=fun z : CoarseConfig n × PairField n => σ z.1*N z
  have hF : Measurable F:=(hσ.comp measurable_fst).mul N.continuous.measurable
  have hF1 (z : CoarseConfig n × PairField n) : ‖F z‖≤‖N‖ := by
    calc
      ‖F z‖=‖σ z.1‖*‖N z‖ := norm_mul _ _
      _ ≤1*‖N z‖ := mul_le_mul_of_nonneg_right (hσ1 z.1) (norm_nonneg _)
      _ ≤‖N‖ := by simpa only [one_mul] using N.norm_coe_le_norm z
  have hiF : Integrable F μ := (MemLp.of_bound (p:=1) hF.aestronglyMeasurable ‖N‖ (ae_of_all _ hF1)).integrable le_rfl
  let w:=fun z : CoarseConfig n × PairField n => fun a : ReconstructionShell n → Bool =>
    activationWeight (fun i => retainedShellActivation n β hr hrπ K e i z) a
  have hw (a : ReconstructionShell n → Bool) : Measurable (fun z => w z a):=
    measurable_activationWeight _ (measurable_retainedShellActivation n β hr hrπ K e) a
  have hw0 (z : CoarseConfig n × PairField n) (a : ReconstructionShell n → Bool) : 0≤w z a :=
    activationWeight_nonneg (fun i => (retainedShellActivation_bounds n hβ hr hrπ K e i z).1)
      (fun i => (retainedShellActivation_bounds n hβ hr hrπ K e i z).2.1) a
  have hw1 (z : CoarseConfig n × PairField n) (a : ReconstructionShell n → Bool) : w z a≤1 :=
    activationWeight_le_one (fun i => (retainedShellActivation_bounds n hβ hr hrπ K e i z).1)
      (fun i => (retainedShellActivation_bounds n hβ hr hrπ K e i z).2.1) a
  have hE:=(measurableSet_retainedReconstructionConnectedEvent n hrπ.le p q).compl
  apply setIntegral_finiteWeightedExtension_fst_eq_zero μ w hw hw0
    (fun z => sum_activationWeight _) F hiF _ hE
  intro a
  let D:={z : CoarseConfig n × PairField n | ¬retainedReconstructionConnection n z.1
    (pairBad n (thermalRadius retainedThermalBudget β) z.2) a p q}
  have hD : MeasurableSet D := by
    simpa only [D,retainedReconstructionConnectedEvent,Set.compl_ofPred,Set.preimage_ofPred_eq,id_eq] using
      hE.preimage (measurable_id.prodMk measurable_const)
  let G:=D.indicator (fun z => w z a*F z)
  have hG : Measurable G:=((hw a).mul hF).indicator hD
  have hG1 (z : CoarseConfig n × PairField n) : ‖G z‖≤‖N‖ := by
    by_cases hz : z∈D
    · calc
        ‖G z‖=w z a*‖F z‖ := by
          simp only [G,Set.indicator_of_mem hz,norm_mul,Real.norm_eq_abs,abs_of_nonneg (hw0 z a)]
        _ ≤1*‖F z‖ := mul_le_mul_of_nonneg_right (hw1 z a) (norm_nonneg (F z))
        _ ≤‖N‖ := by simpa only [one_mul] using hF1 z
    · simp only [G,Set.indicator_of_notMem hz,norm_zero,norm_nonneg]
  change (∫z in D,w z a*F z ∂μ)=0
  rw [←integral_indicator hD]
  change (∫z,G z ∂μ)=0
  rw [integral_pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K)
    (measurable_relativeMarkedGoodRegion n K) (relativeMarkedGoodRegion_disjoint n K) G hG ‖N‖ hG1]
  apply integral_eq_zero_of_ae
  apply ae_of_all
  intro c
  let Dc:={v : PairField n | ¬retainedReconstructionConnection n c
    (pairBad n (thermalRadius retainedThermalBudget β) v) a p q}
  have hDc:=measurableSet_retainedDisconnected_fiber n hrπ.le c a p q
  have he (v : PairField n) : G (c,v)=Dc.indicator
      (fun v => σ c*(N (c,v)*w (c,v) a)) v := by
    by_cases hv : v∈Dc
    · have hz : (c,v)∈D:=hv
      simp only [G,Set.indicator_of_mem hz,Set.indicator_of_mem hv,F]
      ring
    · have hz : (c,v)∉D:=hv
      simp only [G,Set.indicator_of_notMem hz,Set.indicator_of_notMem hv]
  simp_rw [he]
  rw [integral_indicator hDc,integral_const_mul]
  have hc:=retained_disconnected_label_integral n hβ hr hrπ c e a p q
  change (∫v in Dc,N (c,v)*w (c,v) a ∂pairEliminatedLaw n β c hr hrπ (relativeMarkedGoodRegion n K c))=0 at hc
  rw [hc,mul_zero]
  rfl
end SignedCoarseCancellation

/-- Holding the physical plaquette supports preserves their full conditional
replica numerator through the common-pattern integration. -/
theorem integral_pairEliminatedLaw_plaquetteMark (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (K : Finset (Coordinate n))
    (p q : Plaquette 4 (doubleIndex (doubleIndex n))) (hp : coordinateSupport n p⊆K) (hq : coordinateSupport n q⊆K) :
    (∫v,pairPlaquetteMark n β p q (c,v) ∂pairEliminatedLaw n β c hr hrπ (relativeMarkedGoodRegion n K c))=
      ∫v,pairPlaquetteMark n β p q (c,v) ∂pairConditionalLaw n β c := by
  have :=pairGood_probability hr hrπ.le
  have :=pairBad_probability hr hrπ
  let F : C(PairField n,ℝ):=⟨fun v => pairPlaquetteMark n β p q (c,v),
    (pairPlaquetteMark n β p q).continuous.comp (continuous_const.prodMk continuous_id)⟩
  exact CoordinatePattern.integral_eliminatedLaw (su2Haar.prod su2Haar) (pairGood r)
    (measurableSet_pairGood hrπ.le) (relativeMarkedGoodRegion n K c) (relativeMarkedGoodRegion_disjoint n K c)
    (pairWeight n β c) F (pairWeight_pos n β c) (fun B =>
      (pairPlaquetteMark_local n β p q K hp hq c).mono (relativeMarkedGoodRegion_holds n K B c))
section AbsoluteCovarianceIdentification

/-- A sign is selected separately in each original conditional covariance.
Its exact generated-law representation therefore retains the absolute value
inside the coarse-field average. -/
theorem averaged_abs_conditional_covariance_eq_signedPair (n : ℕ) (β : ℝ)
    {r : ℝ} (hr : 0<r) (hrπ : r<Real.pi) (p q : Plaquette 4 (doubleIndex (doubleIndex n))) :
    let C:=fun c : CoarseConfig n => _root_.ProbabilityTheory.covariance
      (fun f => groupPlaquette n β c p f)
      (fun f => groupPlaquette n β c q f) (groupConditionalLaw n β c)
    let σ:=fun c => if 0≤C c then (1:ℝ) else -1
    let K:=coordinateSupport n p∪coordinateSupport n q
    (∫c,|C c| ∂directLaw n 2 (fineDensity (doubleIndex n) β))=(1/2:ℝ)*∫z,σ z.1*pairPlaquetteMark n β p q z
      ∂pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K) := by
  let C:=fun c : CoarseConfig n => _root_.ProbabilityTheory.covariance
    (fun f => groupPlaquette n β c p f)
    (fun f => groupPlaquette n β c q f) (groupConditionalLaw n β c)
  let σ:=fun c => if 0≤C c then (1:ℝ) else -1
  let K:=coordinateSupport n p∪coordinateSupport n q
  have hC : Continuous C:=(compositePlaquetteCovariance n β p q).continuous
  have hσ : Measurable σ:=measurable_const.ite (isClosed_le continuous_const hC).measurableSet measurable_const
  have hσ1 (c : CoarseConfig n) : ‖σ c‖=1 := by dsimp [σ];split_ifs <;> norm_num
  have hσC (c : CoarseConfig n) : σ c*C c=|C c| := by
    by_cases hc : 0≤C c
    · simp only [σ,hc,↓reduceIte,one_mul,abs_of_nonneg hc]
    · simp only [σ,hc,↓reduceIte,neg_one_mul,abs_of_neg (lt_of_not_ge hc)]
  let N:=pairPlaquetteMark n β p q
  have hm : Measurable (fun z : CoarseConfig n × PairField n => σ z.1*N z):=
    (hσ.comp measurable_fst).mul N.continuous.measurable
  have hb (z : CoarseConfig n × PairField n) : ‖σ z.1*N z‖≤‖N‖ := by
    rw [norm_mul,hσ1,one_mul]
    exact N.norm_coe_le_norm z
  dsimp only
  rw [integral_pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K)
    (measurable_relativeMarkedGoodRegion n K) (relativeMarkedGoodRegion_disjoint n K) _ hm ‖N‖ hb,
    ←integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro c
  change |C c|=(1/2:ℝ)*∫v,σ c*pairPlaquetteMark n β p q (c,v)
    ∂pairEliminatedLaw n β c hr hrπ (relativeMarkedGoodRegion n K c)
  rw [integral_const_mul,integral_pairEliminatedLaw_plaquetteMark n β c hr hrπ K p q
    Finset.subset_union_left Finset.subset_union_right,←hσC c]
  have hc:=conditional_plaquette_covariance_eq_pair n β c p q
  change C c=(1/2:ℝ)*_ at hc
  rw [hc]
  ring
end AbsoluteCovarianceIdentification

section ConnectedCovarianceBounds

/-- The absolute conditional covariance, averaged over the original coarse
law, equals a connected signed physical replica integral. -/
theorem averaged_abs_conditional_covariance_connected_integral (n : ℕ) {β : ℝ}
    (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) (p q : Plaquette 4 (doubleIndex (doubleIndex n))) :
    let C:=fun c : CoarseConfig n => _root_.ProbabilityTheory.covariance
      (fun f => groupPlaquette n β c p f)
      (fun f => groupPlaquette n β c q f) (groupConditionalLaw n β c)
    let σ:=fun c => if 0≤C c then (1:ℝ) else -1
    let K:=coordinateSupport n p∪coordinateSupport n q
    (∫c,|C c| ∂directLaw n 2 (fineDensity (doubleIndex n) β))=(1/2:ℝ)*
      ∫z in retainedReconstructionConnectedEvent n (thermalRadius retainedThermalBudget β) p q,
        σ z.1.1*pairPlaquetteMark n β p q z.1 ∂retainedReconstructionLaw n β hr hrπ K e := by
  let C:=fun c : CoarseConfig n => _root_.ProbabilityTheory.covariance
    (fun f => groupPlaquette n β c p f)
    (fun f => groupPlaquette n β c q f) (groupConditionalLaw n β c)
  let σ:=fun c => if 0≤C c then (1:ℝ) else -1
  let K:=coordinateSupport n p∪coordinateSupport n q
  let N:=pairPlaquetteMark n β p q
  let μ:=pairEliminatedReplicaLaw n β hr hrπ (relativeMarkedGoodRegion n K)
  let ν:=retainedReconstructionLaw n β hr hrπ K e
  have : IsProbabilityMeasure μ:=pairEliminatedReplicaLaw_probability n β hr hrπ _
    (measurable_relativeMarkedGoodRegion n K)
  have : IsProbabilityMeasure ν:=retainedReconstructionLaw_probability n hβ hr hrπ K e
  have hC : Continuous C:=(compositePlaquetteCovariance n β p q).continuous
  have hσ : Measurable σ:=measurable_const.ite (isClosed_le continuous_const hC).measurableSet measurable_const
  have hσ1 (c : CoarseConfig n) : ‖σ c‖=1 := by dsimp [σ];split_ifs <;> norm_num
  have hm : Measurable (fun z : CoarseConfig n × PairField n => σ z.1*N z):=
    (hσ.comp measurable_fst).mul N.continuous.measurable
  have hb (z : CoarseConfig n × PairField n) : ‖σ z.1*N z‖≤‖N‖ := by
    rw [norm_mul,hσ1,one_mul]
    exact N.norm_coe_le_norm z
  have hi : Integrable (fun z : CoarseConfig n × PairField n => σ z.1*N z) μ:=
    (MemLp.of_bound (p:=1) hm.aestronglyMeasurable ‖N‖ (ae_of_all _ hb)).integrable le_rfl
  have hi' : Integrable (fun z => σ z.1.1*N z.1) ν:=
    (MemLp.of_bound (p:=1) (hm.comp measurable_fst).aestronglyMeasurable ‖N‖
      (ae_of_all _ (fun z => hb z.1))).integrable le_rfl
  have he:=averaged_abs_conditional_covariance_eq_signedPair n β hr hrπ p q
  change (∫c,|C c| ∂directLaw n 2 (fineDensity (doubleIndex n) β))=(1/2:ℝ)*∫z,σ z.1*N z ∂μ at he
  change (∫c,|C c| ∂directLaw n 2 (fineDensity (doubleIndex n) β))=(1/2:ℝ)*∫z in
    retainedReconstructionConnectedEvent n (thermalRadius retainedThermalBudget β) p q,
      σ z.1.1*N z.1 ∂ν
  rw [he,←integral_retainedReconstructionLaw_fst n hβ hr hrπ K e _ hi]
  congr 1
  have hs:=integral_add_compl (measurableSet_retainedReconstructionConnectedEvent n hrπ.le p q) hi'
  rw [retainedReconstructionLaw_disconnected_signed_integral n hβ hr hrπ e p q σ hσ
    (fun c => (hσ1 c).le),add_zero] at hs
  exact hs.symm

/-- Connected marked mass controls the average of absolute fiber covariances,
including overlapping and coincident insertions. -/
theorem averaged_abs_conditional_covariance_le_marked_connection (n : ℕ) {β : ℝ}
    (hβ : retainedCouplingThreshold≤β)
    (hr : 0<thermalRadius retainedThermalBudget β) (hrπ : thermalRadius retainedThermalBudget β<Real.pi)
    (e : Coordinate n ≃ Fin (Fintype.card (Coordinate n))) (p q : Plaquette 4 (doubleIndex (doubleIndex n))) :
    let K:=coordinateSupport n p∪coordinateSupport n q
    (∫c,|_root_.ProbabilityTheory.covariance
      (fun f => groupPlaquette n β c p f)
      (fun f => groupPlaquette n β c q f) (groupConditionalLaw n β c)| ∂directLaw n 2 (fineDensity (doubleIndex n) β))≤
      (1/2:ℝ)*((retainedReconstructionLaw n β hr hrπ K e).withDensity
        (fun z => ENNReal.ofReal |pairPlaquetteMark n β p q z.1|)).real
        (retainedReconstructionConnectedEvent n (thermalRadius retainedThermalBudget β) p q) := by
  let C:=fun c : CoarseConfig n => _root_.ProbabilityTheory.covariance
    (fun f => groupPlaquette n β c p f)
    (fun f => groupPlaquette n β c q f) (groupConditionalLaw n β c)
  let σ:=fun c => if 0≤C c then (1:ℝ) else -1
  let K:=coordinateSupport n p∪coordinateSupport n q
  let N:=pairPlaquetteMark n β p q
  let μ:=retainedReconstructionLaw n β hr hrπ K e
  let E:=retainedReconstructionConnectedEvent n (thermalRadius retainedThermalBudget β) p q
  have : IsProbabilityMeasure μ:=retainedReconstructionLaw_probability n hβ hr hrπ K e
  have hC : Continuous C:=(compositePlaquetteCovariance n β p q).continuous
  have hσ : Measurable σ:=measurable_const.ite (isClosed_le continuous_const hC).measurableSet measurable_const
  have hσ1 (c : CoarseConfig n) : |σ c|=1 := by dsimp [σ];split_ifs <;> norm_num
  have hN:=retainedReconstructionLaw_mark_memLp n hβ hr hrπ K e p q
  have hi : Integrable (fun z => |N z.1|) μ := by
    simpa only [Real.norm_eq_abs] using (hN.integrable (by norm_num)).norm
  have hm : Measurable (fun z : (CoarseConfig n × PairField n) × (ReconstructionShell n → Bool) => σ z.1.1*N z.1):=
    (hσ.comp measurable_fst.fst).mul (N.continuous.measurable.comp measurable_fst)
  have hi' : Integrable (fun z => σ z.1.1*N z.1) μ := by
    apply (integrable_const ‖N‖).mono' hm.aestronglyMeasurable
    apply ae_of_all
    intro z
    simpa only [norm_mul,Real.norm_eq_abs,hσ1,one_mul] using N.norm_coe_le_norm z.1
  have hE:=measurableSet_retainedReconstructionConnectedEvent n hrπ.le p q
  have he:=averaged_abs_conditional_covariance_connected_integral n hβ hr hrπ e p q
  change (∫c,|C c| ∂directLaw n 2 (fineDensity (doubleIndex n) β))=(1/2:ℝ)*∫z in E,σ z.1.1*N z.1 ∂μ at he
  change (∫c,|C c| ∂directLaw n 2 (fineDensity (doubleIndex n) β))≤(1/2:ℝ)*(μ.withDensity (fun z => ENNReal.ofReal |N z.1|)).real E
  rw [he,measureReal_withDensity_of_nonneg μ hi (fun z => abs_nonneg _) E hE]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤1/2)
  apply integral_mono_ae hi'.integrableOn hi.integrableOn
  apply ae_of_all
  intro z
  calc
    σ z.1.1*N z.1≤|σ z.1.1*N z.1|:=le_abs_self _
    _ =|N z.1|:=by rw [abs_mul,hσ1,one_mul]

/-- The original physical moment budget pays near and diagonal marks after
averaging over the actual retained-field distribution. -/
theorem averaged_abs_conditional_covariance_le (n : ℕ) {β : ℝ}
    (hβ : retainedCouplingThreshold≤β) (p q : Plaquette 4 (doubleIndex (doubleIndex n))) :
    (∫c,|_root_.ProbabilityTheory.covariance
      (fun f => groupPlaquette n β c p f)
      (fun f => groupPlaquette n β c q f) (groupConditionalLaw n β c)| ∂directLaw n 2 (fineDensity (doubleIndex n) β))≤Retained.replicaMarkBudget/2 := by
  have hv:=retained_thermal_validity hβ
  let hr:=hv.2.1
  let hrπ:=hv.2.2.2.2.1
  let e:=Fintype.equivFin (Coordinate n)
  let K:=coordinateSupport n p∪coordinateSupport n q
  let μ:=retainedReconstructionLaw n β hr hrπ K e
  have : IsProbabilityMeasure μ:=retainedReconstructionLaw_probability n hβ hr hrπ K e
  have hN:=retainedReconstructionLaw_mark_memLp n hβ hr hrπ K e p q
  have hi : Integrable (fun z => |pairPlaquetteMark n β p q z.1|) μ := by
    simpa only [Real.norm_eq_abs] using (hN.integrable (by norm_num)).norm
  have :=finite_withDensity_of_nonneg_integrable μ hi (fun z => abs_nonneg _)
  have h:=retainedReconstructionLaw_marked_joint_tail_le n hβ hr hrπ K e p q
    Finset.subset_union_left Finset.subset_union_right ∅
  simp only [Finset.notMem_empty,IsEmpty.forall_iff,implies_true,Set.ofPred_true,Finset.prod_empty,mul_one] at h
  have hc:=averaged_abs_conditional_covariance_le_marked_connection n hβ hr hrπ e p q
  apply hc.trans
  have hm:=measureReal_mono (μ:=μ.withDensity (fun z => ENNReal.ofReal |pairPlaquetteMark n β p q z.1|))
    (Set.subset_univ (retainedReconstructionConnectedEvent n (thermalRadius retainedThermalBudget β) p q))
  exact (mul_le_mul_of_nonneg_left (hm.trans h) (by norm_num : (0:ℝ)≤1/2)).trans_eq (by ring)

theorem averaged_abs_conditional_covariance_far_le (n : ℕ) {β : ℝ}
    (hβ : retainedCouplingThreshold≤β) (p q : Plaquette 4 (doubleIndex (doubleIndex n)))
    (hfar : 2*retainedProtectionScale+14<WilsonMaxwellBlock.Spatial.separation p q) :
    (∫c,|_root_.ProbabilityTheory.covariance
      (fun f => groupPlaquette n β c p f)
      (fun f => groupPlaquette n β c q f) (groupConditionalLaw n β c)| ∂directLaw n 2 (fineDensity (doubleIndex n) β))≤
      (Retained.replicaMarkBudget/14)*((reconstructionPatch n retainedProtectionScale p).card:ℝ)*
        Real.exp (-retainedSpatialRate*(WilsonMaxwellBlock.Spatial.separation p q-(2*retainedProtectionScale+14))) := by
  have hv:=retained_thermal_validity hβ
  let hr:=hv.2.1
  let hrπ:=hv.2.2.2.2.1
  let e:=Fintype.equivFin (Coordinate n)
  have hc:=averaged_abs_conditional_covariance_le_marked_connection n hβ hr hrπ e p q
  have hm:=retainedReconstructionLaw_marked_connection_le n hβ hr hrπ e p q hfar
  exact hc.trans ((mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤1/2)).trans_eq (by ring))
end ConnectedCovarianceBounds

section AveragedSpatialReconstruction

/-- Uniform size budget for an enlarged retained-background endpoint patch. -/
def retainedReconstructionPatchBudget : ℝ := 8*(ballCardBound (retainedProtectionScale+2):ℝ)
/-- Contact and connected contributions under the actual coarse marginal. -/
def averagedPlaquetteDecayConstant : ℝ :=
  (Retained.replicaMarkBudget/2+(Retained.replicaMarkBudget/14)*retainedReconstructionPatchBudget)*
    Real.exp (retainedSpatialRate*(2*retainedProtectionScale+14))
def averagedPlaquetteSpatialRate : ℝ := retainedSpatialRate/2
def averagedPlaquetteSpatialConstant : ℝ :=
  averagedPlaquetteDecayConstant*(16*exponentialVolumeBound 4 averagedPlaquetteSpatialRate)
lemma retainedReconstructionPatchBudget_nonneg : 0≤retainedReconstructionPatchBudget := by
  unfold retainedReconstructionPatchBudget
  positivity
lemma averagedPlaquetteDecayConstant_pos : 0<averagedPlaquetteDecayConstant := by
  unfold averagedPlaquetteDecayConstant
  have :=Retained.replicaMarkBudget_pos
  have :=retainedReconstructionPatchBudget_nonneg
  positivity
lemma averagedPlaquetteSpatialRate_pos : 0<averagedPlaquetteSpatialRate :=
  div_pos retainedSpatialRate_pos (by norm_num)
lemma averagedPlaquetteSpatialConstant_pos : 0<averagedPlaquetteSpatialConstant := by
  unfold averagedPlaquetteSpatialConstant exponentialVolumeBound
  norm_num only [Nat.cast_ofNat]
  have hden : 0<1-Real.exp (-(averagedPlaquetteSpatialRate/4)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by have :=averagedPlaquetteSpatialRate_pos;linarith))
  have :=averagedPlaquetteDecayConstant_pos
  positivity

/-- Spatial decay averaged over the actual retained coarse law, with the
absolute value inside the average and with nearby and diagonal marks included. -/
theorem averaged_conditional_plaquette_covariance_decay (n : ℕ) {β : ℝ}
    (hβ : retainedCouplingThreshold≤β) (p q : Plaquette 4 (doubleIndex (doubleIndex n))) :
    (∫c,|_root_.ProbabilityTheory.covariance
      (fun f => groupPlaquette n β c p f)
      (fun f => groupPlaquette n β c q f) (groupConditionalLaw n β c)| ∂directLaw n 2 (fineDensity (doubleIndex n) β))≤
      averagedPlaquetteDecayConstant*Real.exp (-retainedSpatialRate*WilsonMaxwellBlock.Spatial.separation p q) := by
  let d:=WilsonMaxwellBlock.Spatial.separation p q
  let H:=2*retainedProtectionScale+14
  let A:=Retained.replicaMarkBudget/2
  let B:=(Retained.replicaMarkBudget/14)*retainedReconstructionPatchBudget
  have hA : 0≤A := by dsimp [A];have :=Retained.replicaMarkBudget_pos;positivity
  have hB : 0≤B := by dsimp [B];have :=Retained.replicaMarkBudget_pos;have :=retainedReconstructionPatchBudget_nonneg;positivity
  have hexp : Real.exp (-retainedSpatialRate*(d-H))=
      Real.exp (retainedSpatialRate*H)*Real.exp (-retainedSpatialRate*d) := by
    rw [←Real.exp_add]
    congr 1
    ring
  by_cases hnear : d≤H
  · apply (averaged_abs_conditional_covariance_le n hβ p q).trans
    have he : 1≤Real.exp (-retainedSpatialRate*(d-H)) :=
      Real.one_le_exp (by have :=retainedSpatialRate_pos;nlinarith)
    calc
      A ≤A+B :=le_add_of_nonneg_right hB
      _ ≤(A+B)*Real.exp (-retainedSpatialRate*(d-H)) :=le_mul_of_one_le_right (add_nonneg hA hB) he
      _ =_ :=by
        rw [hexp]
        unfold averagedPlaquetteDecayConstant
        dsimp only [A,B,H,d]
        ring
  · have hfar : H<d:=lt_of_not_ge hnear
    have h:=averaged_abs_conditional_covariance_far_le n hβ p q hfar
    apply h.trans
    have hc : ((reconstructionPatch n retainedProtectionScale p).card:ℝ)≤retainedReconstructionPatchBudget := by
      unfold retainedReconstructionPatchBudget
      exact_mod_cast reconstructionPatch_card_le n retainedProtectionScale p
    calc
      _ ≤B*Real.exp (-retainedSpatialRate*(d-H)) :=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (by have :=Retained.replicaMarkBudget_pos;positivity)) (Real.exp_nonneg _)
      _ ≤(A+B)*Real.exp (-retainedSpatialRate*(d-H)) :=mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hA) (Real.exp_nonneg _)
      _ =_ :=by
        rw [hexp]
        unfold averagedPlaquetteDecayConstant
        dsimp only [A,B,H,d]
        ring

/-- Volume-uniform spatial summability of physical conditional covariances,
averaged in absolute value over the exact generated coarse distribution. -/
theorem averaged_conditional_plaquette_covariance_weighted_sum (n : ℕ) {β : ℝ}
    (hβ : retainedCouplingThreshold≤β) (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
    (∑q : Plaquette 4 (doubleIndex (doubleIndex n)),Real.exp (averagedPlaquetteSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)*
      (∫c,|_root_.ProbabilityTheory.covariance
        (fun f => groupPlaquette n β c p f)
        (fun f => groupPlaquette n β c q f) (groupConditionalLaw n β c)| ∂directLaw n 2 (fineDensity (doubleIndex n) β)))≤
      averagedPlaquetteSpatialConstant := by
  calc
    _ ≤∑q : Plaquette 4 (doubleIndex (doubleIndex n)),Real.exp (averagedPlaquetteSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)*
        (averagedPlaquetteDecayConstant*Real.exp (-retainedSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)) :=
      Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left
        (averaged_conditional_plaquette_covariance_decay n hβ p q) (Real.exp_nonneg _))
    _ =averagedPlaquetteDecayConstant*(∑q : Plaquette 4 (doubleIndex (doubleIndex n)),
        Real.exp (-averagedPlaquetteSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      rw [mul_left_comm,←Real.exp_add]
      congr 2
      unfold averagedPlaquetteSpatialRate
      ring
    _ ≤_ :=mul_le_mul_of_nonneg_left
      (WilsonMaxwellBlock.Spatial.sum_exp_separation_le averagedPlaquetteSpatialRate_pos p)
      averagedPlaquetteDecayConstant_pos.le

/-- Constants are chosen before every volume, coupling and insertion.
The conditional covariance is integrated in absolute value under the original
coarse law; no global small-field event is imposed. -/
theorem exists_averaged_spatial_covariance_bounds :
    ∃η C βav : ℝ,0<η ∧ 0<C ∧ 0<βav ∧ ∀n : ℕ,∀β : ℝ,βav≤β →
      ∀p : Plaquette 4 (doubleIndex (doubleIndex n)),
      (∑q : Plaquette 4 (doubleIndex (doubleIndex n)),Real.exp (η*WilsonMaxwellBlock.Spatial.separation p q)*
        (∫c,|_root_.ProbabilityTheory.covariance
          (fun f => groupPlaquette n β c p f)
          (fun f => groupPlaquette n β c q f) (groupConditionalLaw n β c)| ∂directLaw n 2 (fineDensity (doubleIndex n) β)))≤C := by
  refine ⟨averagedPlaquetteSpatialRate,averagedPlaquetteSpatialConstant,retainedCouplingThreshold,
    averagedPlaquetteSpatialRate_pos,averagedPlaquetteSpatialConstant_pos,retainedCouplingThreshold_pos,?_⟩
  intro n β hβ p
  exact averaged_conditional_plaquette_covariance_weighted_sum n hβ p


end AveragedSpatialReconstruction


/-- The second discarded fluctuation is controlled by the composite fiber
and the transported first discarded fluctuation, in absolute value. -/
theorem averaged_abs_secondGeneratedPlaquette_le (n : ℕ) (β : ℝ)
    (p q : Plaquette 4 (doubleIndex (doubleIndex n))) :
    (∫c,|secondGeneratedCovariance n β (β • plaquetteAction p) (β • plaquetteAction q) c|
      ∂directLaw n 2 (fineDensity (doubleIndex n) β))≤
    (∫c,|compositePlaquetteCovariance n β p q c| ∂directLaw n 2 (fineDensity (doubleIndex n) β))+
    ∫b,|conditionalCovariance (doubleIndex n) β (β • plaquetteAction p) (β • plaquetteAction q) b|
      ∂coarseLaw (doubleIndex n) β:=by
  have h:=expectation_abs_secondGeneratedCovariance_le n β (β • plaquetteAction p) (β • plaquetteAction q)
  rw [←compositePlaquetteCovariance_eq_direct] at h
  change (∫c,(|secondGeneratedCovariance n β (β • plaquetteAction p) (β • plaquetteAction q)|) c
      ∂directLaw n 2 (fineDensity (doubleIndex n) β))≤
    (∫c,(|compositePlaquetteCovariance n β p q|) c ∂directLaw n 2 (fineDensity (doubleIndex n) β))+
    ∫b,(|conditionalCovariance (doubleIndex n) β (β • plaquetteAction p) (β • plaquetteAction q)|) b
      ∂coarseLaw (doubleIndex n) β
  simp only [directLaw,coarseLaw,integral_normalizedLaw volume _
    (directDensity_pos n 2 (fineDensity (doubleIndex n) β) (fineDensity_pos (doubleIndex n) β)),
    integral_normalizedLaw volume _ (coarseDensity_pos (doubleIndex n) β)]
  exact h

/-- Constants for the actual second generated scale, in original fine-lattice
units. Neither the volume nor the coupling enters their definitions. -/
def secondGeneratedSpatialRate : ℝ:=min averagedPlaquetteSpatialRate Retained.averagedPlaquetteSpatialRate
def secondGeneratedSpatialConstant : ℝ:=averagedPlaquetteSpatialConstant+Retained.averagedPlaquetteSpatialConstant
def secondGeneratedCouplingThreshold : ℝ:=max retainedCouplingThreshold Retained.retainedCouplingThreshold
lemma secondGeneratedSpatialRate_pos : 0<secondGeneratedSpatialRate:=
  lt_min averagedPlaquetteSpatialRate_pos Retained.averagedPlaquetteSpatialRate_pos
lemma secondGeneratedSpatialConstant_pos : 0<secondGeneratedSpatialConstant:=
  add_pos averagedPlaquetteSpatialConstant_pos Retained.averagedPlaquetteSpatialConstant_pos
lemma secondGeneratedCouplingThreshold_pos : 0<secondGeneratedCouplingThreshold:=
  retainedCouplingThreshold_pos.trans_le (le_max_left _ _)

/-- A row bound for the second covariance discarded from the actual
Wilson-generated action and the actually transported original plaquette marks.
The absolute value is taken before the exact second marginal is averaged. -/
theorem secondGenerated_plaquette_covariance_weighted_sum (n : ℕ) {β : ℝ}
    (hβ : secondGeneratedCouplingThreshold≤β)
    (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
    (∑q : Plaquette 4 (doubleIndex (doubleIndex n)),
      Real.exp (secondGeneratedSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)*
        (∫c,|secondGeneratedCovariance n β (β • plaquetteAction p) (β • plaquetteAction q) c|
          ∂directLaw n 2 (fineDensity (doubleIndex n) β)))≤secondGeneratedSpatialConstant:=by
  have hcomp : retainedCouplingThreshold≤β:=(le_max_left _ _).trans hβ
  have hfirst : Retained.retainedCouplingThreshold≤β:=(le_max_right _ _).trans hβ
  let I:=fun q : Plaquette 4 (doubleIndex (doubleIndex n))=>
    ∫c,|compositePlaquetteCovariance n β p q c| ∂directLaw n 2 (fineDensity (doubleIndex n) β)
  let J:=fun q : Plaquette 4 (doubleIndex (doubleIndex n))=>
    ∫b,|conditionalCovariance (doubleIndex n) β (β • plaquetteAction p) (β • plaquetteAction q) b|
      ∂coarseLaw (doubleIndex n) β
  have hI0 (q) : 0≤I q:=integral_nonneg (fun c=>abs_nonneg _)
  have hJ0 (q) : 0≤J q:=integral_nonneg (fun c=>abs_nonneg _)
  have hI : (∑q,Real.exp (averagedPlaquetteSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)*I q)≤
      averagedPlaquetteSpatialConstant:=averaged_conditional_plaquette_covariance_weighted_sum n hcomp p
  have he (q : Plaquette 4 (doubleIndex (doubleIndex n))) (c : CoarseConfig (doubleIndex n)) :
      conditionalCovariance (doubleIndex n) β (β • plaquetteAction p) (β • plaquetteAction q) c=
      _root_.ProbabilityTheory.covariance
        (fun f=>β*plaquetteAction p (chart (doubleIndex n) (c,f)))
        (fun f=>β*plaquetteAction q (chart (doubleIndex n) (c,f)))
        (conditionalLaw (doubleIndex n) β c):=by
    simpa only [ContinuousMap.smul_apply,smul_eq_mul] using
      (covariance_conditionalLaw (doubleIndex n) β c (β • plaquetteAction p) (β • plaquetteAction q)).symm
  have hJ : (∑q,Real.exp (Retained.averagedPlaquetteSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)*J q)≤
      Retained.averagedPlaquetteSpatialConstant:=by
    dsimp only [J]
    simp_rw [he]
    exact Retained.averaged_conditional_plaquette_covariance_weighted_sum (doubleIndex n) hfirst p
  have hwI (q : Plaquette 4 (doubleIndex (doubleIndex n))) :
      Real.exp (secondGeneratedSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)≤
      Real.exp (averagedPlaquetteSpatialRate*WilsonMaxwellBlock.Spatial.separation p q):=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg)
  have hwJ (q : Plaquette 4 (doubleIndex (doubleIndex n))) :
      Real.exp (secondGeneratedSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)≤
      Real.exp (Retained.averagedPlaquetteSpatialRate*WilsonMaxwellBlock.Spatial.separation p q):=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg)
  calc
    _ ≤∑q,Real.exp (secondGeneratedSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)*(I q+J q):=
      Finset.sum_le_sum (fun q _=>mul_le_mul_of_nonneg_left
        (averaged_abs_secondGeneratedPlaquette_le n β p q) (Real.exp_nonneg _))
    _ =(∑q,Real.exp (secondGeneratedSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)*I q)+
        ∑q,Real.exp (secondGeneratedSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)*J q:=by
      simp only [mul_add,Finset.sum_add_distrib]
    _ ≤averagedPlaquetteSpatialConstant+Retained.averagedPlaquetteSpatialConstant:=
      add_le_add ((Finset.sum_le_sum (fun q _=>mul_le_mul_of_nonneg_right (hwI q) (hI0 q))).trans hI)
        ((Finset.sum_le_sum (fun q _=>mul_le_mul_of_nonneg_right (hwJ q) (hJ0 q))).trans hJ)

/-- The covariance is evaluated in the conditional first generated measure,
with both observables transported through the first Haar elimination. -/
theorem secondGenerated_conditional_covariance_weighted_sum (n : ℕ) {β : ℝ}
    (hβ : secondGeneratedCouplingThreshold≤β)
    (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
    (∑q : Plaquette 4 (doubleIndex (doubleIndex n)),
      Real.exp (secondGeneratedSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)*
        (∫c,|_root_.ProbabilityTheory.covariance
          (fun f=>projected (doubleIndex n) β (β • plaquetteAction p) (scaleAssemble n 1 c f))
          (fun f=>projected (doubleIndex n) β (β • plaquetteAction q) (scaleAssemble n 1 c f))
          (directConditionalLaw n 1 (coarseDensity (doubleIndex n) β) c)|
          ∂directLaw n 2 (fineDensity (doubleIndex n) β)))≤secondGeneratedSpatialConstant:=by
  have h:=secondGenerated_plaquette_covariance_weighted_sum n hβ p
  simpa only [secondGeneratedCovariance_eq_covariance] using h

/-- Rates, budgets and thresholds precede every volume, coupling and original
plaquette insertion. No global small-field condition is imposed. -/
theorem exists_secondGenerated_spatial_covariance_bounds :
    ∃η C β₂ : ℝ,0<η ∧ 0<C ∧ 0<β₂ ∧ ∀n : ℕ,∀β : ℝ,β₂≤β →
      ∀p : Plaquette 4 (doubleIndex (doubleIndex n)),
      (∑q : Plaquette 4 (doubleIndex (doubleIndex n)),Real.exp (η*WilsonMaxwellBlock.Spatial.separation p q)*
        (∫c,|_root_.ProbabilityTheory.covariance
          (fun f=>projected (doubleIndex n) β (β • plaquetteAction p) (scaleAssemble n 1 c f))
          (fun f=>projected (doubleIndex n) β (β • plaquetteAction q) (scaleAssemble n 1 c f))
          (directConditionalLaw n 1 (coarseDensity (doubleIndex n) β) c)|
          ∂directLaw n 2 (fineDensity (doubleIndex n) β)))≤C:=by
  refine ⟨secondGeneratedSpatialRate,secondGeneratedSpatialConstant,secondGeneratedCouplingThreshold,
    secondGeneratedSpatialRate_pos,secondGeneratedSpatialConstant_pos,secondGeneratedCouplingThreshold_pos,?_⟩
  intro n β hβ p
  exact secondGenerated_conditional_covariance_weighted_sum n hβ p

/-- Direct two-step integration removes exactly the composite conditional
covariance. The covariance of the final transported means remains explicit. -/
theorem plaquette_covariance_twoStep_identity (n : ℕ) (β : ℝ)
    (p q : Plaquette 4 (doubleIndex (doubleIndex n))) :
    _root_.ProbabilityTheory.covariance (β • plaquetteAction p : C(FineConfig (doubleIndex n),ℝ))
      (β • plaquetteAction q : C(FineConfig (doubleIndex n),ℝ)) (fineLaw (doubleIndex n) β)=
    _root_.ProbabilityTheory.covariance
      (directProject n 2 (fineDensity (doubleIndex n) β) (fineDensity_pos (doubleIndex n) β) (β • plaquetteAction p))
      (directProject n 2 (fineDensity (doubleIndex n) β) (fineDensity_pos (doubleIndex n) β) (β • plaquetteAction q))
      (directLaw n 2 (fineDensity (doubleIndex n) β))+
    ∫c,compositePlaquetteCovariance n β p q c ∂directLaw n 2 (fineDensity (doubleIndex n) β):=by
  have h:=covariance_directLaw_decomposition n 2 (fineDensity (doubleIndex n) β)
    (fineDensity_pos (doubleIndex n) β) (β • plaquetteAction p) (β • plaquetteAction q)
  have he (c : CoarseConfig n) :
      directProject n 2 (fineDensity (doubleIndex n) β) (fineDensity_pos (doubleIndex n) β)
          ((β • plaquetteAction p)*(β • plaquetteAction q)) c-
        directProject n 2 (fineDensity (doubleIndex n) β) (fineDensity_pos (doubleIndex n) β) (β • plaquetteAction p) c*
        directProject n 2 (fineDensity (doubleIndex n) β) (fineDensity_pos (doubleIndex n) β) (β • plaquetteAction q) c=
      compositePlaquetteCovariance n β p q c:=
    congrArg (fun H : C(CoarseConfig n,ℝ)=>H c) (compositePlaquetteCovariance_eq_direct n β p q).symm
  simp_rw [he] at h
  exact h

/-- The total change of physical plaquette covariance has a spatial row
budget in original lattice units. This bounds the two discarded terms together;
it places no decay assumption on the retained covariance. -/
theorem plaquette_covariance_twoStep_remainder_weighted_sum (n : ℕ) {β : ℝ}
    (hβ : retainedCouplingThreshold≤β) (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
    (∑q : Plaquette 4 (doubleIndex (doubleIndex n)),Real.exp (averagedPlaquetteSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)*
      |_root_.ProbabilityTheory.covariance (β • plaquetteAction p : C(FineConfig (doubleIndex n),ℝ))
          (β • plaquetteAction q : C(FineConfig (doubleIndex n),ℝ)) (fineLaw (doubleIndex n) β)-
        _root_.ProbabilityTheory.covariance
          (directProject n 2 (fineDensity (doubleIndex n) β) (fineDensity_pos (doubleIndex n) β) (β • plaquetteAction p))
          (directProject n 2 (fineDensity (doubleIndex n) β) (fineDensity_pos (doubleIndex n) β) (β • plaquetteAction q))
          (directLaw n 2 (fineDensity (doubleIndex n) β))|)≤averagedPlaquetteSpatialConstant:=by
  calc
    _ ≤∑q : Plaquette 4 (doubleIndex (doubleIndex n)),Real.exp (averagedPlaquetteSpatialRate*WilsonMaxwellBlock.Spatial.separation p q)*
        (∫c,|compositePlaquetteCovariance n β p q c| ∂directLaw n 2 (fineDensity (doubleIndex n) β)):=by
      apply Finset.sum_le_sum
      intro q _
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      rw [plaquette_covariance_twoStep_identity n β p q,add_sub_cancel_left]
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ:=directLaw n 2 (fineDensity (doubleIndex n) β)) (compositePlaquetteCovariance n β p q)
    _ ≤_:=averaged_conditional_plaquette_covariance_weighted_sum n hβ p

/-- An actual coarse Wilson loop survives both integrations exactly and
remains nonconstant. Its fine pullback is gauge invariant at every coupling.
This witness is separate from the original fine-plaquette family in the row bound. -/
theorem twoStep_retainedWilsonLoop (n : ℕ) (β : ℝ) (p : Plaquette 4 n) :
    let F:=scaleLift n 2 (SU2BoundaryResponse.plaquetteTrace p)
    (∀(g : Site 4 (doubleIndex (doubleIndex n))→SU2) U,F (gaugeAct g U)=F U) ∧
    directProject n 2 (fineDensity (doubleIndex n) β) (fineDensity_pos (doubleIndex n) β) F=SU2BoundaryResponse.plaquetteTrace p ∧
    ∀r : ℝ,directProject n 2 (fineDensity (doubleIndex n) β) (fineDensity_pos (doubleIndex n) β) F≠ContinuousMap.const _ r:=by
  exact ⟨scaleLift_gauge n 2 (SU2BoundaryResponse.plaquetteTrace p) (plaquetteTrace_gauge p),
    directProject_scaleLift n 2 (fineDensity (doubleIndex n) β) (fineDensity_pos (doubleIndex n) β) (SU2BoundaryResponse.plaquetteTrace p),
    directProject_retainedWilsonLoop_nonconstant n 2 (fineDensity (doubleIndex n) β) (fineDensity_pos (doubleIndex n) β) p⟩


/-- The triangle-envelope bridge weakens the rate and adds a positive budget.
These comparisons state its deterioration; they provide no contraction gain. -/
lemma secondGeneratedSpatialRate_le_first :
    secondGeneratedSpatialRate≤Retained.averagedPlaquetteSpatialRate:=min_le_right _ _
lemma secondGeneratedSpatialRate_le_composite :
    secondGeneratedSpatialRate≤averagedPlaquetteSpatialRate:=min_le_left _ _
lemma firstSpatialConstant_lt_secondGenerated :
    Retained.averagedPlaquetteSpatialConstant<secondGeneratedSpatialConstant:=by
  unfold secondGeneratedSpatialConstant
  linarith [averagedPlaquetteSpatialConstant_pos]
lemma firstCouplingThreshold_le_secondGenerated :
    Retained.retainedCouplingThreshold≤secondGeneratedCouplingThreshold:=le_max_right _ _


end Mettapedia.QuantumTheory.YangMills.SU2WilsonLargeField.TwoScale
