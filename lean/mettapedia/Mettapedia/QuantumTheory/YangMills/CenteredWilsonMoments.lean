import Mettapedia.QuantumTheory.YangMills.CenteredTileMoments

/-!
# Local curvature under the generated Wilson laws

Use the full Wilson chessboard estimate on the initial even torus
and normalized Haar kernels at each later step. The exponent in the
moment has no attenuation with depth. Its logarithmic bound grows
with the number of fine ancestors. The resulting range of useful
tail estimates is stated separately.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Quaternion Classical BigOperators

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange

open CenteredConnectors CenteredWords SU2CenteredBlock
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)
open MeasureTheory
open StrongCouplingCrossing (Plane Plaquette)
open WilsonDyadicGeometry (doubleIndex)
open SU2WilsonAssembly.Periodic (partitionCost partitionCost_pos)
open SU2WilsonAssembly.ScaleTwo (fineDensity fineDensity_pos fineLaw plaquetteAction)
open SU2WilsonAssembly.ScaleTwo.TreeGauge (jointSourceScale thermalSourceScale)
open SU2WilsonAssembly.ScaleTwo.FullSource (plaquette_set_source_le)
open WilsonBlockElimination
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

abbrev evenPeriods (m : ℕ) := fun _ : Axis => doubleIndex m + 3

theorem cube_wilson (β : ℝ) (m : ℕ) :
    wilson (unit (evenPeriods m)) β = fineDensity m β := by
  ext1 U
  rw [← Real.exp_log (fineDensity_pos m β U),
    SU2WilsonAssembly.ScaleTwo.log_fineDensity_totalAction,← cube_action]
  rfl

theorem plaquettes (m : ℕ) (H : Finset (Box (evenPeriods m)))
    (U : Field (Box (evenPeriods m)) SU2) :
    faces U H 2 = 4 * ∑ p ∈ H ×ˢ (univ : Finset (Plane 4)), plaquetteAction
      (p : Plaquette 4 (doubleIndex m)) U := by
  rw [local_action,sum_product]
  simp only [SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
  rfl

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {β t : ℝ} {k : ℕ}

theorem wilson_source (hβ : 0 < β) (ht : 0 ≤ t) (ht' : 32768*t ≤ β)
    (H : Finset (Box n)) (k : ℕ) (he : ∃ m, n = evenPeriods m) :
    moment k (scales k) t H (wilson (unit n) β) ≤ Real.exp (H.card * 6 * partitionCost) *
      ∫ U, wilson (unit n) β U := by
  obtain ⟨m,rfl⟩ := he
  let S : Finset (Plaquette 4 (doubleIndex m)) := H ×ˢ univ
  let F : C(Field (Box (evenPeriods m)) SU2, ℝ) :=
    ⟨fun U => Real.exp (jointSourceScale*β*∑ p ∈ S, plaquetteAction p U), by fun_prop⟩
  have hh := plaquette_set_source_le m hβ S
  change (∫ U, F U ∂fineLaw m β) ≤ _ at hh
  have hc : (S.card:ℝ) = H.card * 6 := by
    rw [show S.card = H.card * 6 from (card_product _ _).trans
      (congrArg (H.card * ·) (show (univ : Finset (Plane 4)).card = 6 by decide))]
    push_cast
    rfl
  rw [fineLaw,integral_normalizedLaw _ _ (fineDensity_pos m β) F,expectation,hc] at hh
  rw [cube_wilson]
  refine le_trans ?_ ((div_le_iff₀ (partition_pos volume _ (fineDensity_pos m β))).mp hh)
  refine integral_mono (integrable_continuous_fun _ ((fineDensity m β).continuous.mul
      (continuous_const.mul (continuous_budget _ H k)).rexp))
    (integrable_continuous_fun _ ((fineDensity m β).continuous.mul F.continuous)) ?_
  intro U
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (fineDensity_pos m β U).le
  have ht0 : t ≤ jointSourceScale*β/4 := by
    unfold jointSourceScale thermalSourceScale
    linarith
  refine (mul_le_mul ht0 (budget_upper _ U H k) (budget_nn _ U H k) (ht.trans ht0)).trans_eq ?_
  rw [plaquettes]
  change jointSourceScale*β/4*(4*∑ p ∈ S, plaquetteAction p U) = jointSourceScale*β*_
  ring


def ancestry (k m : ℕ) := (1+6*partitionCost) * 12^4 * ((2*(k:ℝ)+1)^4)^m

def rate (k : ℕ) := ratio (scales k) / (32768 + 4*noisePrice k)

theorem rate_pos (k : ℕ) : 0 < rate k :=
  div_pos (scales_ratio k) (by have := price_pos k; positivity)

variable (H : Finset (Box n)) (r : List ℝ)

theorem marked_wilson (hk : 1 ≤ k) (hβ : 0 < β) (ht : 0 ≤ t) (ht' : 32768*t ≤ β)
    (hs : ∀ s ∈ r, t * noisePrice k ≤ s/4)
    (he : ∃ m, periods n (schedule k r) = evenPeriods m) :
    moment k (scales k) t H (marked k β t n H r) ≤ Real.exp (ancestry k r.length * H.card) *
      ∫ V, evolve β n (schedule k r) V := by
  have hh := wilson_source hβ ht ht' (roots k n H r) k he
  rw [evolve_partition]
  refine (marked_bound β H r hk ht hs).trans ((mul_le_mul_of_nonneg_left hh
    (Real.exp_pos _).le).trans ?_)
  rw [← mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (integral_nonneg (fun _ => (Real.exp_pos _).le))
  obtain ⟨hc,hl⟩ := cost_bound H r hk
  unfold ancestry
  linarith only [mul_le_mul_of_nonneg_right hc partitionCost_pos.le, hl,
    Nat.cast_nonneg (α := ℝ) H.card]

def generatedLaw (β : ℝ) (k : ℕ) (n : Axis → ℕ) [∀ i, NeZero (n i)] (r : List ℝ) :=
  normalizedLaw volume (evolve β n (schedule k r))

instance probability (β : ℝ) (k : ℕ) (n : Axis → ℕ) [∀ i, NeZero (n i)] (r : List ℝ) :
    IsProbabilityMeasure (generatedLaw β k n r) :=
  isProbabilityMeasure_normalizedLaw _ _ (evolve_pos β _ _)

/-- All the even coarse cubes of side at least six give admissible
initial periods, for every list of precisions. -/
theorem even_start (k : ℕ) (m : ℕ) (r : List ℝ) :
    ∃ i, periods (evenPeriods m) (schedule k r) = evenPeriods i := by
  induction r generalizing m with
  | nil => exact ⟨m,rfl⟩
  | cons s r ih =>
    change ∃ i, periods (dilate k (evenPeriods m)) (schedule k r) = evenPeriods i
    rw [show dilate k (evenPeriods m) = evenPeriods (m+2*k*m+6*k) by
      funext i
      unfold dilate evenPeriods doubleIndex
      ring]
    exact ih _

/-- A common lower bound for the inverse coupling and all the kernel
precisions suffices. The periods restriction is only at the input. -/
theorem generated_moment (hk : 1 ≤ k) {γ : ℝ} (hγ : 0 < γ) (hβ : γ ≤ β)
    (hs : ∀ s ∈ r, γ ≤ s) (he : ∃ m, periods n (schedule k r) = evenPeriods m) :
    (∫ V, Real.exp (rate k * γ * faces V H 2) ∂generatedLaw β k n r) ≤
      Real.exp (ancestry k r.length * H.card) := by
  let t := γ / (32768 + 4*noisePrice k)
  have hn := price_pos k
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : (32768+4*noisePrice k)*t = γ := mul_div_cancel₀ _ (by positivity)
  have h1 : 32768*t ≤ β := by linarith only [hu,mul_nonneg hn.le ht,hβ]
  have h2 (s) (hz : s ∈ r) : t*noisePrice k ≤ s/4 := by linarith only [hu,ht,hs s hz]
  let F : C(Field (Box n) SU2,ℝ) := ⟨fun V => Real.exp (rate k * γ * faces V H 2),
    by unfold faces; fun_prop⟩
  let W := evolve β n (schedule k r)
  change (∫ V, F V ∂normalizedLaw volume W) ≤ _
  rw [integral_normalizedLaw volume _ (evolve_pos β _ _) F,expectation,
    div_le_iff₀ (partition_pos volume W (evolve_pos β _ _))]
  refine le_trans ?_ (marked_wilson H r hk (hγ.trans_le hβ) ht h1 h2 he)
  refine le_trans ?_ (moment_mono _ _ (dominates β H r k ht))
  refine integral_mono (integrable_continuous_fun _ (W.continuous.mul F.continuous))
    (integrable_continuous_fun _ (W.continuous.mul
      (continuous_const.mul (continuous_budget _ H k)).rexp)) ?_
  intro V
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (evolve_pos β _ _ V).le
  have hx := mul_le_mul_of_nonneg_left (budget_lower _ V H (scales_one k) k) ht
  change rate k * γ * faces V H 2 ≤ t * budget k (scales k) V H
  exact le_trans (le_of_eq (by unfold rate t; ring)) hx

theorem generated_tail (hk : 1 ≤ k) {γ : ℝ} (hγ : 0 < γ) (hβ : γ ≤ β)
    (hs : ∀ s ∈ r, γ ≤ s) (he : ∃ m, periods n (schedule k r) = evenPeriods m)
    (u : ℝ) (hm : 2*ancestry k r.length ≤ rate k * γ * u) :
    (generatedLaw β k n r).real {V | H.card * u ≤ faces V H 2} ≤
      Real.exp (-(rate k/2) * γ * u * H.card) := by
  have hi : Integrable (fun V => Real.exp ((rate k*γ) * faces V H 2))
      (generatedLaw β k n r) :=
    integrable_continuous_fun _ (by unfold faces; fun_prop)
  refine (_root_.ProbabilityTheory.measure_ge_le_exp_mul_mgf (H.card*u)
    (mul_nonneg (rate_pos k).le hγ.le) hi).trans ?_
  refine (mul_le_mul_of_nonneg_left (generated_moment H r hk hγ hβ hs he) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) H.card)]

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange
