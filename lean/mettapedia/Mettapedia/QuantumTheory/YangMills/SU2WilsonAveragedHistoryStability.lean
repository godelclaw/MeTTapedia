import Mettapedia.QuantumTheory.YangMills.WilsonActionTaylor
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedForce
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCoercivity

/-!
# Uniform classical stability of actual averaged Wilson soft histories

Put `delta = 2^(-80)`, `C = 2^56 + 48` and
`kappa(alpha) = alpha / (2 * (alpha + C))`. For every positive `alpha`,
every volume, every positive depth and every actual retained field and
soft history, the classical action of the existing normalized kernel obeys

`kappa(alpha) * min(Scoarse, delta) <= H_alpha`.

A history outside the existing `WellCentered` predicate also costs at
least `kappa(alpha) * delta`. Thus centers below one half, including zero
means at any intermediate scale, cannot be reached by histories of
arbitrarily small cost. All constants precede volume, depth and fields.

The proof keeps the actual finest Wilson action and every soft mismatch.
The critical one-step estimate retains its harmonic error. Fine sides
change dyadically, and the resulting amplification is bounded by
`2 - 4^(-J)`, uniformly in depth. The cost with mismatch coefficient `C`
is used only as an algebraic comparison budget; the actual kernel remains
at `s = alpha * beta`, with its generated density and normalizers intact.

The attained classical minimum and the actual absolute generated cost
inherit the bound. For the identity-normalized free energy, a threshold
is proved before the retained field but after volume and depth. It is
not a volume-independent coupling threshold. The truncated classical
bound also does not assert a linear comparison for extensive action
under a local coarse-plaquette hypothesis alone.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open Finset Filter
open scoped Classical Quaternion InnerProductSpace Topology
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability
open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonAveragedPaths
open SU2WilsonAveragedCurvature SU2WilsonAveragedDissipation SU2WilsonBlockIntegration
open WilsonActionTaylor
open SU2WilsonAveragedBlock SU2WilsonAveragedClassical SU2WilsonAveragedLaplace SU2WilsonAveragedLimit

lemma sum_chord_sq_le_softPenalty {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (V : Link 4 n → SU2) (hM : ∀l : Link 4 n,(1/2:ℝ)≤‖mean U l‖) :
    (∑l : Link 4 n,‖quaternion (V l)-quaternion (SU2WilsonAveragedJets.block U l)‖^2)≤
      4*SU2WilsonAveragedClassical.softPenalty V U := by
  have hp (l : Link 4 n) :
      ‖quaternion (V l)-quaternion (SU2WilsonAveragedJets.block U l)‖^2≤4*softGap V U l := by
    have he := SU2WilsonAveragedJets.soft_link_identity (V l) (mean U l)
    change softGap V U l=(‖mean U l‖/2)*
      ‖quaternion (V l)-quaternion (SU2WilsonAveragedJets.block U l)‖^2 at he
    have hc : (1/4:ℝ)≤‖mean U l‖/2 := by linarith only [hM l]
    have h := mul_le_mul_of_nonneg_right hc
      (sq_nonneg ‖quaternion (V l)-quaternion (SU2WilsonAveragedJets.block U l)‖)
    nlinarith only [he,h]
  have h := sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>hp l)
  rw [←mul_sum] at h
  exact h

theorem small_action_soft_comparison {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (hS : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤1/(2:ℝ)^80)
    (V : Link 4 n → SU2) :
    SU2WilsonAssembly.ScaleTwo.totalAction n V+
      (1/2:ℝ)*(SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U-coherentAction U)≤
      SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U+
        2097152*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U*
          Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U)/(doubleIndex n+3:ℝ)^2+
            72057594037927984*SU2WilsonAveragedClassical.softPenalty V U := by
  have hM (l : Link 4 n) : (1/2:ℝ)≤‖mean U l‖ := by
    exact norm_mean_ge_half U (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ U)
      (hS.trans (by norm_num)) (SU2WilsonAssembly.ScaleTwo.plaquette_potential_le_totalAction _ U) l
  have hdist := sum_chord_sq_le_softPenalty U V hM
  have h := action_comparison_force V (SU2WilsonAveragedJets.block U)
    (by norm_num : (0:ℝ)<72057594037927936)
  have hb := SU2WilsonAveragedStability.small_action_force_reserve U hS
  have hs := mul_le_mul_of_nonneg_left hdist
    (by norm_num : (0:ℝ)≤72057594037927936/4+12)
  linarith only [h,hb,hs]

def historyCriticalRadius : ℝ := 1/(2:ℝ)^80
def historySoftCoefficient : ℝ := 72057594037927984

def historyAmplification (J : ℕ) : ℝ := 2-(1/4:ℝ)^J

lemma historyCriticalRadius_pos : 0<historyCriticalRadius := by unfold historyCriticalRadius;positivity
lemma historySoftCoefficient_pos : 0<historySoftCoefficient := by norm_num [historySoftCoefficient]

lemma historyAmplification_one_le (J : ℕ) : 1≤historyAmplification J := by
  have h : (1/4:ℝ)^J≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold historyAmplification
  linarith only [h]

lemma historyAmplification_le_two (J : ℕ) : historyAmplification J≤2 := by
  have h : 0≤(1/4:ℝ)^J := pow_nonneg (by norm_num) _
  unfold historyAmplification
  linarith only [h]

lemma historyAmplification_step (J : ℕ) :
    historyAmplification J*(1+(1/4:ℝ)^(J+1))≤historyAmplification (J+1) := by
  unfold historyAmplification
  rw [pow_succ]
  have hn : 0≤(1/4:ℝ)^J := pow_nonneg (by norm_num) _
  nlinarith only [hn,sq_nonneg ((1/4:ℝ)^J)]

lemma fineAction_le_historyBudget (n j : ℕ) (p : Field n × History n j) :
    SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j p.2)≤
      historyAction n j historySoftCoefficient p := by
  have hn := mul_nonneg historySoftCoefficient_pos.le (historyPenalty_nonneg n j p)
  change _≤SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j p.2)+
    historySoftCoefficient*historyPenalty n j p
  linarith only [hn]

lemma critical_means_ge_half {n : ℕ} (U : Field (doubleIndex n))
    (hS : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤historyCriticalRadius) :
    ∀l : Link 4 n,(1/2:ℝ)≤‖mean U l‖ := by
  intro l
  exact norm_mean_ge_half U (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ U)
    (hS.trans (by norm_num [historyCriticalRadius]))
    (SU2WilsonAssembly.ScaleTwo.plaquette_potential_le_totalAction _ U) l

lemma linear_soft_step (n j : ℕ) (U : Field (scaleIndex n (j+1))) (V : Field (scaleIndex n j))
    (hS : SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) U≤historyCriticalRadius) :
    SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n j) V≤
      (1+(1/4:ℝ)^(j+1))*SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) U+
        historySoftCoefficient*softPenalty V U := by
  let S := SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) U
  let L : ℝ := scaleIndex n (j+1)+3
  have hnS : 0≤S := SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ U
  have hr : Real.sqrt S≤1/2097152 := by
    apply (Real.sqrt_le_left (by norm_num : (0:ℝ)≤1/2097152)).mpr
    change S≤historyCriticalRadius at hS
    exact hS.trans (by norm_num [historyCriticalRadius])
  have hroot : 2097152*Real.sqrt S≤1 := by linarith only [hr]
  have hside : L=(2:ℝ)^(j+1)*(n+3:ℝ) := by
    dsimp only [L]
    exact_mod_cast scaleIndex_side n (j+1)
  have hA : (2:ℝ)^(j+1)≤L := by
    rw [hside]
    have h := mul_le_mul_of_nonneg_left (show (1:ℝ)≤n+3 from by have hn := Nat.cast_nonneg (α:=ℝ) n;linarith only [hn])
      (pow_nonneg (by norm_num : (0:ℝ)≤2) (j+1))
    simpa only [mul_one] using h
  have hpower : ((2:ℝ)^(j+1))^2=(4:ℝ)^(j+1) := by
    calc
      _=(2:ℝ)^((j+1)*2) := (pow_mul _ _ _).symm
      _=(2:ℝ)^(2*(j+1)) := by rw [Nat.mul_comm]
      _=((2:ℝ)^2)^(j+1) := pow_mul _ _ _
      _=_ := by norm_num
  have hL : (4:ℝ)^(j+1)≤L^2 := by
    rw [←hpower]
    exact (sq_le_sq₀ (pow_nonneg (by norm_num : (0:ℝ)≤2) _) (by dsimp only [L];positivity)).mpr hA
  have hnum : 2097152*S*Real.sqrt S≤S := by
    have h := mul_le_mul_of_nonneg_left hroot hnS
    nlinarith only [h]
  have hdiv1 := div_le_div_of_nonneg_right hnum (sq_nonneg L)
  have hdiv2 := div_le_div_of_nonneg_left hnS (pow_pos (by norm_num : (0:ℝ)<4) _) hL
  have he : S/(4:ℝ)^(j+1)=(1/4:ℝ)^(j+1)*S := by rw [one_div_pow];ring
  rw [he] at hdiv2
  have hmean : 2097152*S*Real.sqrt S/L^2≤(1/4:ℝ)^(j+1)*S := hdiv1.trans hdiv2
  have h := small_action_soft_comparison (n:=scaleIndex n j) U hS V
  have hcoh := coherent_energy_le (n:=scaleIndex n j) U
  change coherentAction U≤S at hcoh
  change SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n j) V+
    (1/2:ℝ)*(S-coherentAction U)≤S+2097152*S*Real.sqrt S/L^2+
      historySoftCoefficient*softPenalty V U at h
  change SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n j) V≤
    (1+(1/4:ℝ)^(j+1))*S+historySoftCoefficient*softPenalty V U
  nlinarith only [h,hcoh,hmean]

lemma historyBudget_le_amplified (n j : ℕ) (p : Field n × History n j) :
    historyAction n j historySoftCoefficient p≤
      historyAmplification (j+1)*historyAction n j historySoftCoefficient p := by
  have h := mul_le_mul_of_nonneg_right (historyAmplification_one_le (j+1))
    (historyAction_nonneg n j historySoftCoefficient_pos.le p)
  simpa only [one_mul] using h

theorem history_action_bootstrap (n : ℕ) : ∀ j (p : Field n × History n j),
    historyAmplification (j+1)*historyAction n j historySoftCoefficient p≤historyCriticalRadius →
      SU2WilsonAssembly.ScaleTwo.totalAction n p.1≤
        historyAmplification (j+1)*historyAction n j historySoftCoefficient p ∧
      SU2WilsonAveragedNormalizer.WellCentered n j p.2 := by
  intro j
  induction j with
  | zero =>
    intro p hcap
    let S := SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) p.2
    let B := historyAction n 0 historySoftCoefficient p
    have hnB : 0≤B := historyAction_nonneg n 0 historySoftCoefficient_pos.le p
    have hSB : S≤B := fineAction_le_historyBudget n 0 p
    have hB : B≤historyCriticalRadius := (historyBudget_le_amplified n 0 p).trans hcap
    have hS : S≤historyCriticalRadius := hSB.trans hB
    have hstep := linear_soft_step n 0 p.2 p.1 hS
    have he : B=S+historySoftCoefficient*softPenalty p.1 p.2 := rfl
    have hamp : historyAmplification 1=(7/4:ℝ) := by norm_num [historyAmplification]
    constructor
    · change SU2WilsonAssembly.ScaleTwo.totalAction n p.1≤historyAmplification 1*B
      rw [hamp]
      change SU2WilsonAssembly.ScaleTwo.totalAction n p.1≤(1+(1/4:ℝ)^1)*S+
        historySoftCoefficient*softPenalty p.1 p.2 at hstep
      nlinarith only [hstep,he,hSB,hnB]
    · exact critical_means_ge_half p.2 hS
  | succ j ih =>
    intro p hcap
    let S := SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+2)) p.2.1
    let T := SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j p.2.2)
    let B := historyAction n (j+1) historySoftCoefficient p
    let Bt := historyAction n j historySoftCoefficient (p.1,p.2.2)
    let r : ℝ := (1/4:ℝ)^(j+2)
    have hnB : 0≤B := historyAction_nonneg n (j+1) historySoftCoefficient_pos.le p
    have hSB : S≤B := fineAction_le_historyBudget n (j+1) p
    have hB : B≤historyCriticalRadius := (historyBudget_le_amplified n (j+1) p).trans hcap
    have hS : S≤historyCriticalRadius := hSB.trans hB
    have hstep := linear_soft_step n (j+1) p.2.1 (finestField n j p.2.2) hS
    change T≤(1+r)*S+historySoftCoefficient*softPenalty (finestField n j p.2.2) p.2.1 at hstep
    have he : B=S+historySoftCoefficient*softPenalty (finestField n j p.2.2) p.2.1+Bt-T := by
      have h := historyAction_succ n j historySoftCoefficient p.1 p.2
      exact h
    have h0 : Bt≤B+r*S := by nlinarith only [hstep,he]
    have hm := mul_le_mul_of_nonneg_left hSB (pow_nonneg (by norm_num : (0:ℝ)≤1/4) (j+2))
    have hrest : Bt≤(1+r)*B := by
      change r*S≤r*B at hm
      nlinarith only [h0,hm]
    have hpaid : historyAmplification (j+1)*Bt≤historyAmplification (j+2)*B := by
      calc
        _≤historyAmplification (j+1)*((1+r)*B) :=
          mul_le_mul_of_nonneg_left hrest (le_trans (by norm_num : (0:ℝ)≤1) (historyAmplification_one_le _))
        _=(historyAmplification (j+1)*(1+r))*B := by ring
        _≤_ := mul_le_mul_of_nonneg_right (historyAmplification_step (j+1)) hnB
    have htailcap : historyAmplification (j+1)*Bt≤historyCriticalRadius := hpaid.trans hcap
    have htail := ih (p.1,p.2.2) htailcap
    exact ⟨htail.1.trans hpaid,critical_means_ge_half p.2.1 hS,htail.2⟩

theorem action_le_twice_budget (n j : ℕ) (p : Field n × History n j)
    (hB : historyAction n j historySoftCoefficient p≤historyCriticalRadius/2) :
    SU2WilsonAssembly.ScaleTwo.totalAction n p.1≤2*historyAction n j historySoftCoefficient p ∧
      SU2WilsonAveragedNormalizer.WellCentered n j p.2 := by
  have hn := historyAction_nonneg n j historySoftCoefficient_pos.le p
  have hamp := mul_le_mul_of_nonneg_right (historyAmplification_le_two (j+1)) hn
  have hcap : historyAmplification (j+1)*historyAction n j historySoftCoefficient p≤historyCriticalRadius := by
    linarith only [hamp,hB]
  have h := history_action_bootstrap n j p hcap
  exact ⟨h.1.trans hamp,h.2⟩

attribute [local irreducible] historyCriticalRadius

theorem truncated_action_le_budget (n j : ℕ) (p : Field n × History n j) :
    min (SU2WilsonAssembly.ScaleTwo.totalAction n p.1) historyCriticalRadius≤
      2*historyAction n j historySoftCoefficient p := by
  by_cases hB : historyAction n j historySoftCoefficient p≤historyCriticalRadius/2
  · exact (min_le_left _ _).trans (action_le_twice_budget n j p hB).1
  · have h := lt_of_not_ge hB
    have hd : historyCriticalRadius≤2*historyAction n j historySoftCoefficient p := by linarith only [h]
    exact (min_le_right _ _).trans hd

lemma historyBudget_comparison (n j : ℕ) (α : ℝ) (p : Field n × History n j) :
    α*historyAction n j historySoftCoefficient p≤(α+historySoftCoefficient)*historyAction n j α p := by
  let S := SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j p.2)
  let P := historyPenalty n j p
  have hnS : 0≤S := SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ _
  have hnP : 0≤P := historyPenalty_nonneg n j p
  have h0 := mul_nonneg historySoftCoefficient_pos.le hnS
  have h1 := mul_nonneg (sq_nonneg α) hnP
  change α*(S+historySoftCoefficient*P)≤(α+historySoftCoefficient)*(S+α*P)
  nlinarith only [h0,h1]

def historyBarrierCoefficient (α : ℝ) : ℝ := α/(2*(α+historySoftCoefficient))

lemma historyBarrierCoefficient_pos {α : ℝ} (hα : 0<α) : 0<historyBarrierCoefficient α := by
  unfold historyBarrierCoefficient
  exact div_pos hα (mul_pos (by norm_num) (add_pos hα historySoftCoefficient_pos))

/-- A positive classical coefficient chosen before every volume, depth and actual history. -/
theorem historyAction_uniform_lower {α : ℝ} (hα : 0<α) (n j : ℕ) (p : Field n × History n j) :
    historyBarrierCoefficient α*min (SU2WilsonAssembly.ScaleTwo.totalAction n p.1) historyCriticalRadius≤
      historyAction n j α p := by
  have hm := mul_le_mul_of_nonneg_left (truncated_action_le_budget n j p) hα.le
  have hb := historyBudget_comparison n j α p
  have hn : α*min (SU2WilsonAssembly.ScaleTwo.totalAction n p.1) historyCriticalRadius≤
      (2*(α+historySoftCoefficient))*historyAction n j α p := by nlinarith only [hm,hb]
  calc
    _=(α*min (SU2WilsonAssembly.ScaleTwo.totalAction n p.1) historyCriticalRadius)/
        (2*(α+historySoftCoefficient)) := by unfold historyBarrierCoefficient;ring
    _≤_ := (div_le_iff₀ (mul_pos (by norm_num) (add_pos hα historySoftCoefficient_pos))).mpr (by nlinarith only [hn])

/-- A uniform barrier for the near-zero center region at any intermediate scale. -/
theorem historyAction_lower_of_not_wellCentered {α : ℝ} (hα : 0<α) (n j : ℕ)
    (p : Field n × History n j) (hbad : ¬SU2WilsonAveragedNormalizer.WellCentered n j p.2) :
    historyBarrierCoefficient α*historyCriticalRadius≤historyAction n j α p := by
  have hB : historyCriticalRadius/2≤historyAction n j historySoftCoefficient p := by
    by_contra h
    have hb := (lt_of_not_ge h).le
    exact hbad (action_le_twice_budget n j p hb).2
  have hm := mul_le_mul_of_nonneg_left hB hα.le
  have hb := historyBudget_comparison n j α p
  have hn : α*historyCriticalRadius≤(2*(α+historySoftCoefficient))*historyAction n j α p := by
    nlinarith only [hm,hb]
  calc
    _=(α*historyCriticalRadius)/(2*(α+historySoftCoefficient)) := by unfold historyBarrierCoefficient;ring
    _≤_ := (div_le_iff₀ (mul_pos (by norm_num) (add_pos hα historySoftCoefficient_pos))).mpr
      (by nlinarith only [hn])

theorem historyAction_large_field_uniform_lower {α θ : ℝ} (hα : 0<α) (n j : ℕ)
    (p : Field n × History n j) (hV : θ≤SU2WilsonAssembly.ScaleTwo.totalAction n p.1) :
    historyBarrierCoefficient α*min θ historyCriticalRadius≤historyAction n j α p := by
  have hm := min_le_min hV (le_refl historyCriticalRadius)
  exact (mul_le_mul_of_nonneg_left hm (historyBarrierCoefficient_pos hα).le).trans
    (historyAction_uniform_lower hα n j p)

theorem minimumAction_uniform_lower {α : ℝ} (hα : 0<α) (n j : ℕ) (V : Field n) :
    historyBarrierCoefficient α*min (SU2WilsonAssembly.ScaleTwo.totalAction n V) historyCriticalRadius≤
      minimumAction n j α V :=
  historyAction_uniform_lower hα n j (V,minimizer n j α V)

theorem absoluteCost_uniform_lower {α β θ : ℝ} (hα : 0<α) (hβ : 0<β) (n j : ℕ) (V : Field n)
    (hV : θ≤SU2WilsonAssembly.ScaleTwo.totalAction n V) :
    historyBarrierCoefficient α*min θ historyCriticalRadius≤absoluteCost n j β α V/β := by
  have hm := min_le_min hV (le_refl historyCriticalRadius)
  have h := (mul_le_mul_of_nonneg_left hm (historyBarrierCoefficient_pos hα).le).trans
    (minimumAction_uniform_lower hα n j V)
  exact h.trans (absoluteCost_ge n j hβ hα.le V)

theorem no_cheap_classical_histories {α θ : ℝ} (hα : 0<α) (hθ : 0<θ)
    (n j : ℕ → ℕ) (p : ∀i,Field (n i) × History (n i) (j i))
    (hV : ∀i,θ≤SU2WilsonAssembly.ScaleTwo.totalAction (n i) (p i).1) :
    ¬Tendsto (fun i=>historyAction (n i) (j i) α (p i)) atTop (𝓝 0) := by
  intro hlim
  have hl : ∀i,historyBarrierCoefficient α*min θ historyCriticalRadius≤
      historyAction (n i) (j i) α (p i) := fun i=>historyAction_large_field_uniform_lower hα _ _ _ (hV i)
  have hz : historyBarrierCoefficient α*min θ historyCriticalRadius≤0 :=
    ge_of_tendsto hlim (Eventually.of_forall hl)
  exact (not_le_of_gt (mul_pos (historyBarrierCoefficient_pos hα)
    (lt_min hθ historyCriticalRadius_pos))) hz

/-- The coefficient is uniform; this finite-temperature threshold follows volume and depth. -/
theorem exists_threshold_generatedFreeEnergy_uniform_coefficient {α θ : ℝ}
    (hα : 0<α) (hθ : 0<θ) (n j : ℕ) :
    ∃ B : ℝ, ∀ β : ℝ, B≤β → 0<β ∧ ∀ V : Field n,
      θ≤SU2WilsonAssembly.ScaleTwo.totalAction n V →
      (historyBarrierCoefficient α*min θ historyCriticalRadius)/2≤generatedFreeEnergy n j β α V/β := by
  let ε := (historyBarrierCoefficient α*min θ historyCriticalRadius)/2
  have hε : 0<ε := div_pos (mul_pos (historyBarrierCoefficient_pos hα)
    (lt_min hθ historyCriticalRadius_pos)) (by norm_num)
  obtain ⟨B,hB⟩ := exists_threshold_absoluteCost_le n j hα.le
    (1 : Field n) (unitHistory n j) hε
  refine ⟨B,fun β hβ=>?_⟩
  obtain ⟨hb,hu⟩ := hB β hβ
  rw [historyAction_unitHistory,zero_add] at hu
  refine ⟨hb,fun V hV=>?_⟩
  have hl := absoluteCost_uniform_lower hα hb n j V hV
  rw [SU2WilsonAveragedCoercivity.generatedFreeEnergy_div_eq]
  dsimp only [ε] at hu
  linarith only [hl,hu]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability
