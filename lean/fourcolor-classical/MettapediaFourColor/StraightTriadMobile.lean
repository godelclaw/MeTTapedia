import MettapediaFourColor.StraightTriadWalk

/-!
# Twelve direct contacts with movable reserve labels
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
  (geo : WheelGeometricDomain.Data R) {p a b k x h e c f : W} {S T U : Finset W} {F : W → W}

namespace Flower

def claimants (G : SimpleGraph W) [G.LocallyFinite] (F : W → W) (T : Finset W) :=
  T.filter (Sends G F T)

structure Network (G : SimpleGraph W) [G.LocallyFinite] (F : W → W) (T : Finset W) : Prop where
  minimal : Tight G F T
  paths : Thin G (quiet G F T)
  many : 12 ≤ (claimants G F T).card
  start : ∀ p ∈ claimants G F T, Packing G F T p

structure Mobile (G : SimpleGraph W) [G.LocallyFinite] : Prop where
  corners : CornerSupply G
  route : ∃ F, Routed G F
  every : ∀ F, Routed G F → ∃ T, Network G F T

include geo in
theorem mobile (rules : LastRules R) (safe : PairChecks R)
    (one : Unique G) (select : Selection G) (closed : ClosedFree R) : Mobile G := by
  classical
  have corner := supply geo safe closed select
  refine ⟨corner, route_all geo rules, ?_⟩
  intro F r
  obtain ⟨T, s⟩ := trim rules.balance r
  have paid : ∀ U ⊆ quiet G F T, U.card ≤ value G F U :=
    fun _ sub => quiet_fit geo s safe one select r sub
  refine ⟨T, s, thin geo s safe corner, ?_, ?_⟩
  · have le := (paid (quiet G F T) Finset.Subset.rfl).trans
      (value_subset (T := T) (Finset.filter_subset _ _))
    have sum : (claimants G F T).card + (quiet G F T).card = T.card :=
      Finset.card_filter_add_card_filter_not ..
    have := s.exactSize
    omega
  · intro p m
    obtain ⟨mp, out⟩ := Finset.mem_filter.mp m
    exact s.assign mp out paid

/-- All claims and all return paths here refer to the same initial assignment. -/
theorem Network.pinned (n : Network G F T) (m : p ∈ claimants G F T) :
    ∃ f, Arrangement G F T f ∧ Marked G F T f ∧
      (∃ i, f ⟨p, (Finset.mem_filter.mp m).1⟩ = .inr i) ∧
      (∀ q : ↥T, Visits G F T f q) ∧
      ∀ (q : ↥T) (h : W) (j : Fin (G.degree h - 6)), send G F q.val h →
        ∃ g, Walk G F T f g ∧ Arrangement G F T g ∧ g q = .inl ⟨h, j⟩ ∧ Walk G F T g f := by
  obtain ⟨f, state, mark, pin⟩ := (n.start p m).start (Finset.mem_filter.mp m).1
  exact ⟨f, state, mark, pin, reachable n.minimal state, occupy n.minimal state⟩

end Flower
end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
