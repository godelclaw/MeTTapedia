import Mettapedia.Combinatorics.PolymerGas.ConnectedCount
import Mettapedia.QuantumTheory.YangMills.CenteredWilsonMoments
import Mettapedia.QuantumTheory.YangMills.RepairFlux

/-!
# A joint bound for connected choices of observation windows

Include the original Wilson field in the observation and pay for its
sites by the rectangular plaquette moment. The sum over all connected
choices containing a specified root is bounded independently of the
depth or the size of the graph. The window assignment can overlap
arbitrarily. No independence of the experiments is used.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open CenteredTileBound.Exchange
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas
open WilsonBlockElimination
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

variable {k : ℕ} (D : Scheme k) {β t : ℝ} (n : Axis → ℕ) [∀ i, NeZero (n i)]
    (test : ℕ → Bool) (rank : ∀ (a : Axis → ℕ) [∀ i, NeZero (a i)], Box a ↪ ℕ)
    (r : List ℝ)

/-- The input price applies only to the initial window. Later prices
are already included in the weighted transfers. -/
def compensated (β t : ℝ) (window : ∀ a : Axis → ℕ, Finset (Box a)) :=
  let a := periods n (schedule k r)
  Real.exp (-(#(window a) * 6 * squarePrice)) *
    expectation volume (wilson (unit a) β)
      (D.track test rank window t n r (D.finalMark (window n) t))

theorem compensated_le (hβ : 0 < β) (ht : 0 ≤ t) (ht' : 16*t ≤ β)
    (hs : ∀ s ∈ r, t * noisePrice k ≤ s/4) (hn : ∀ i, 2*D.m < dilate k n i)
    (he : ∀ i, Even (n i)) (window : ∀ a : Axis → ℕ, Finset (Box a)) :
    D.compensated n test rank r β t window ≤ 1 := by
  let a := periods n (schedule k r)
  let W := wilson (unit a) β
  let F := D.finalMark (window n) t
  let J := D.track test rank window t n r F
  have hh (V) : F V ≤ Real.exp (t * budget k D.q V (window n)) := by
    apply Real.exp_le_exp.mpr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (budget_lower D.q _ _ D.base_le k) ht
  have hw : ∀ U, 0 < W U := fun _ => Real.exp_pos _
  let c := #(window a) * 6 * squarePrice
  suffices expectation volume W J ≤ Real.exp c by
    exact (mul_le_mul_of_nonneg_left this (Real.exp_pos (-c)).le).trans_eq
      (by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero])
  refine (div_le_iff₀ (partition_pos volume W hw)).mpr ?_
  refine le_trans ?_ (wilson_source_for D.q hβ ht ht' (window a) k (even_start k r he))
  unfold moment
  refine integral_mono (integrable_continuous_fun _ (W.continuous.mul J.continuous))
    (integrable_continuous_fun _ (W.continuous.mul
      ((continuous_const.mul (continuous_budget D.q (window a) k)).rexp))) ?_
  exact fun U => mul_le_mul_of_nonneg_left (D.track_bound F test rank window ht r hs hn hh U)
    (hw U).le

/-- All sizes up to any cutoff. Taking the number of vertices as cutoff
charges every connected set containing the root. -/
theorem anchored {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ x, G.degree x ≤ Δ)
    (root : V) (M : ℕ) (window : Finset V → ∀ a : Axis → ℕ, Finset (Box a))
    (hβ : 0 < β) (ht : 0 ≤ t) (ht' : 16*t ≤ β)
    (hs : ∀ s ∈ r, t * noisePrice k ≤ s/4) (hn : ∀ i, 2*D.m < dilate k n i)
    (he : ∀ i, Even (n i)) :
    let w := 1 / (2 * ((Δ:ℝ)+1)^2)
    ∑ j ∈ range M, ∑ S ∈ rootedConnectedSets G root (j+1),
      w^S.card * D.compensated n test rank r β t (window S) ≤ 1 := by
  intro w
  have hw : 0 ≤ w := by unfold w; positivity
  have hv : ((Δ:ℝ)+1)^2 * w = 1/2 := by
    unfold w
    have hh : (Δ:ℝ)+1 ≠ 0 := by positivity
    field_simp
  have h (S : Finset V) :
      w^S.card * D.compensated n test rank r β t (window S) ≤ 1 * w^S.card := by
    rw [one_mul]
    exact mul_le_of_le_one_right (pow_nonneg hw _)
      (D.compensated_le n test rank r hβ ht ht' hs hn he (window S))
  have hg (j : ℕ) : ∑ i ∈ range j, ((1:ℝ)/2)^(i+1) = 1-(1/2)^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ,ih,pow_succ]; ring
  refine (sum_le_sum (s := range M) fun j _ =>
    sum_rootedConnectedSets_le G hdeg root (j+1) _ zero_le_one hw h).trans ?_
  simp only [hv,one_mul,hg]
  exact sub_le_self _ (by positivity)

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme
