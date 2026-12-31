import MettapediaFourColor.StraightDemandTriangle

/-!
# Twelve omitted pentagons or a separated pair

Use direct contacts first and two steps for pentagons with none.
If fewer than
twelve pentagons have been omitted, some high vertex has too many
requests from this set, including two that are not adjacent.
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Singles
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b k x h e c f : W}
  {S T U : Finset W}

def Tested (G : SimpleGraph W) [G.LocallyFinite] (S : Finset W) :=
  ∀ p ∈ S, G.degree p = 5

def SeparatedSupply (G : SimpleGraph W) [G.LocallyFinite] : Prop :=
  ∀ S : Finset W, Tested G S → (Fives G).card < S.card + 12 → Conflict G S

theorem limit (euler : (Fives G).card + 6 * (LargeFaces G).card =
    (Directions G).card + 12) (S : Finset W) :
    budget G S + 12 ≤ (Fives G).card := by
  have dirs : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  have span : 6 * (LargeFaces G).card = ∑ _v ∈ LargeFaces G, (6 : ℕ) := by
    simp [Nat.mul_comm]
  have sub : budget G S ≤ ∑ v ∈ LargeFaces G, (G.degree v - 6) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have cost : (∑ v ∈ LargeFaces G, (G.degree v - 6)) + 6 * (LargeFaces G).card =
      (Directions G).card := by
    rw [dirs,span,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro v hv
    have : 7 ≤ G.degree v := (Finset.mem_filter.mp hv).2
    omega
  omega

include geo in
theorem feasible (safe : PairChecks R) (one : Unique G) (select : Selection G)
    (test : Tested G S) (no : ¬Conflict G S) : S.card ≤ budget G S := by
  by_contra! shortfall
  obtain ⟨T,sub,s⟩ := least_exists shortfall
  have hit := s.clash geo safe one select
    (fun p m => test p (sub m))
  exact no (hit.mono sub)

include geo in
theorem separated_supply (safe : PairChecks R) (one : Unique G) (select : Selection G)
    (euler : (Fives G).card + 6 * (LargeFaces G).card =
      (Directions G).card + 12) : SeparatedSupply G := by
  intro S test many
  by_contra no
  have bound := feasible geo safe one select test no
  have := limit euler S
  omega

theorem surviving [DecidableEq W] (supply : SeparatedSupply G) (deleted : Finset W)
    (few : deleted.card < 12) :
    Conflict G (Fives G \ deleted) := by
  classical
  apply supply
  · intro p m
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp m).1).2
  have split : (Fives G).card ≤ (Fives G \ deleted).card + deleted.card :=
    Finset.card_le_card_sdiff_add_card
  omega

end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
