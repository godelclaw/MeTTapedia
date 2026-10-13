import Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField
import Mettapedia.QuantumTheory.YangMills.WilsonPatchGeometry
import Mettapedia.QuantumTheory.YangMills.WilsonPinnedIntegral
import Mettapedia.ProbabilityTheory.FiniteWitnesses

/-!
# Connected large-field costs for the Wilson identity fiber

Rooted logarithmic links have curvature witnesses. The original normalized
identity-fiber measure supplies the joint plaquette tail. Finite witness
counting pays overlap, and a second witness estimate pays a protective layer.
At an explicit volume-independent coupling threshold the resulting suppression
beats connected-set entropy. These are unconditional pattern estimates; no
uniform conditional large-field bound is asserted.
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
      convert h using 1 <;> congr 1 <;> ring) S
  have hsub : {f : Fluctuation n | ∀l∈S,r≤‖logChart (gaugeFix (chart n (1,f)) l)‖}⊆
      {f | ∀l∈S,∃p∈linkNeighborhood l,r^2/4096≤plaquetteAction p (chart n (1,f))} := by
    intro f hf l hl
    exact exists_bad_plaquette_of_logarithmic_link n (chart n (1,f)) (block_chart n _) hr l (hf l hl)
  apply (measureReal_mono (μ := conditionalLaw n β 1) hsub).trans
  convert h using 1 <;> congr 2 <;> congr 1 <;> ring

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
    convert h using 1
    · rfl
    · unfold localHaar
      congr 1
      funext l
      simp only [Finset.mem_compl,ite_not]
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

theorem measurePreserving_patternRegionJointLaw (n : ℕ) (β : ℝ) {r : ℝ}
    (hr : 0<r) (hrπ : r<Real.pi) (B s : Finset (CoTreeLink n)) (hsB : Disjoint s B) :
    MeasurePreserving (fun p : Field n × Field n => pin sᶜ p.1 p.2)
      (patternRegionJointLaw n β r B s)
      (ProbabilityTheory.cond (reducedLaw n β 1) (patternSet n r B)) := by
  have := smallHaar_probability hr hrπ.le
  have := patternCoordinateHaar_probability n hr hrπ B
  have := patternHaar_probability n hr hrπ B
  have hm : MeasurePreserving (fun p : Field n × Field n => pin sᶜ p.1 p.2)
      ((patternHaar n r B).prod (Measure.pi (fun _ : CoTreeLink n => smallHaar r)))
      (patternHaar n r B) := by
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
    apply propext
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

end Mettapedia.QuantumTheory.YangMills.SU2WilsonLargeField
