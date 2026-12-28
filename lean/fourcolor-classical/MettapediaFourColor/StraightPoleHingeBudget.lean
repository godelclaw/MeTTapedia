import MettapediaFourColor.StraightPoleHingeHigher

/-!
# What Euler still requires

The same transfer is counted positively at one end of the edge
and negatively at the other. The twelve units of Euler excess
therefore leave at least 120 units of missing contributions.
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t : W}

open Port.Height.Flood

def paidAt (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  ∑ h ∈ G.neighborFinset p, (invoice G p h + premium G p h)

def loss (G : SimpleGraph W) [G.LocallyFinite] (p : W) := 10 - paidAt G p

def margin (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ h ∈ LargeFaces G, spare (G.degree h)

def shortage (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ p ∈ Fives G, loss G p

theorem flip (G : SimpleGraph W) [G.LocallyFinite] (f : W → W → ℤ) :
    (∑ p, ∑ h ∈ G.neighborFinset p, f p h) = ∑ h, ∑ p ∈ G.neighborFinset h, f p h := by
  have nbr (x) : G.neighborFinset x = Finset.univ.filter (G.Adj x) := by
    ext
    simp
  simp only [nbr, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [adj_comm]

theorem total_at (quiet : QuietWings G) :
    ((∑ p ∈ Fives G, paidAt G p : ℕ) : ℤ) = ∑ h ∈ LargeFaces G, budget G h := by
  have f : ∑ p ∈ Fives G, paidAt G p = ∑ p, paidAt G p := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro p _ off
    have d : G.degree p ≠ 5 := by simpa [Fives] using off
    simp [paidAt, invoice, premium, d]
  have g : ∑ h ∈ LargeFaces G, budget G h = ∑ h, budget G h := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro h _ off
    have d : G.degree h < 7 := by simpa [LargeFaces] using off
    refine Finset.sum_eq_zero fun p e => ?_
    have recv : send G p h = 0 := by
      by_contra n
      exact (not_le_of_gt d) (quiet.higher (send_push ((G.mem_neighborFinset _ _).mp e).symm n))
    have no : G.degree h ≠ 7 := by omega
    have low : ¬ 8 ≤ G.degree h := by omega
    have out : send G h p = 0 := by simp [send, no]
    simp [income, slot, invoice, premium, recv, no, low, out]
  have cancel := flip G (fun p h => (send G p h : ℤ))
  rw [f, g]
  unfold paidAt budget income slot
  push_cast
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [flip G (fun p h => (invoice G p h : ℤ)), flip G (fun p h => (premium G p h : ℤ))]
  omega

variable (still : Still R)
include geo still

theorem capacity (high : 7 ≤ G.degree h) :
    budget G h + spare (G.degree h) + 60 ≤ 10 * (G.degree h : ℤ) := by
  by_cases e : G.degree h = 7
  · have eq : budget G h = load G h := by simp [budget, load, income, premium, e]
    have s := seven_load geo still e
    rw [eq, e]
    norm_num [spare]
    omega
  by_cases t : G.degree h = 8
  · have s := Hinge.eight geo t
    rw [t]
    norm_num [spare]
    omega
  exact nine_plus (by omega)

theorem euler : 120 + margin G ≤ shortage G := by
  have dirs : (Directions G).card = ∑ h ∈ LargeFaces G, G.degree h := by
    rw [Directions, Finset.card_sigma]
    exact Finset.sum_congr rfl fun h _ => card_neighborFinset_eq_degree G h
  have bal := still.guards.balance
  rw [dirs] at bal
  have high := Finset.sum_le_sum (s := LargeFaces G) fun h e =>
    Hinge.capacity (h := h) geo still (Finset.mem_filter.mp e).2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← total_at still.quiet, ← Nat.cast_sum, ← Nat.cast_sum] at high
  have low := Finset.sum_le_sum (s := Fives G) fun p _ =>
    (show 10 ≤ paidAt G p + loss G p from by
      unfold loss
      omega)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at low
  unfold margin shortage
  omega

end
end FourColor.Augment.Local.Straight.Surround.Hinge
