import MettapediaFourColor.ThetaWheelSupplyObstruction

/-!
# A limit of the matched-wheel recognition grammar

The physical spherical example has neither a matched even hub nor a
shared rim edge between any two nonadjacent matched hubs. Consequently
increasing the number of wheel nodes in a connected overlap network does
not supply a move there: every nontrivial network would already contain
one forbidden overlap edge. Separate batches cannot create a missing
primitive. No assertion about other graph operations or minimal
counterexamples is made.
-/

namespace FourColor.ThetaWheelCoverageObstruction

open SimpleGraph
open ThetaWheelSupplyObstruction

/-- Any actual matched even-wheel degree profile would give one of the
degree-six matched hubs already excluded by the complete neighbour test. -/
theorem no_even_primitive (h : V) (large : 5 ≤ graph.degree h)
    (even : Even (graph.degree h)) : ¬ matchedHub h := by
  rcases degree_domain h with five | six | seven
  · rw [five] at even
    norm_num at even
  · exact no_even_profile h six
  · rw [seven] at even
    norm_num at even

/-- Arbitrary connected networks of the declared wheel primitives have
no geometric occurrence in this example. The number of nodes and the
network shape are unrestricted; no finite network census is used. -/
theorem no_overlap_network {I : Type*} [Nontrivial I]
    (network : SimpleGraph I) (connected : network.Connected)
    (centre : I → V) (matched : ∀ i, matchedHub (centre i))
    (overlaps : ∀ i j, network.Adj i j → centre i ≠ centre j ∧
      ¬ graph.Adj (centre i) (centre j) ∧ ∃ a b : V,
        graph.Adj (centre i) a ∧ graph.Adj (centre j) a ∧
        graph.Adj (centre i) b ∧ graph.Adj (centre j) b ∧ graph.Adj a b) : False := by
  classical
  have edge_exists : ∃ i j, network.Adj i j := by
    obtain ⟨i,j,different⟩ := exists_pair_ne I
    obtain ⟨walk⟩ := connected.preconnected i j
    cases walk with
    | nil => exact (different rfl).elim
    | cons edge _ => exact ⟨_,_,edge⟩
  obtain ⟨i,j,edge⟩ := edge_exists
  obtain ⟨different,apart,a,b,ha,ka,hb,kb,ab⟩ := overlaps i j edge
  exact no_paired_rims ⟨centre i,centre j,a,b,matched i,matched j,
    different,apart,ha,ka,hb,kb,ab⟩

/-- These are the two geometric starting forms of the recognition
scheme. Witness-transport changes after recognition cannot create an
absent starting form. -/
def StartingForm : Prop :=
  (∃ h : V, 5 ≤ graph.degree h ∧ Even (graph.degree h) ∧ matchedHub h) ∨
  (∃ h k a b : V, matchedHub h ∧ matchedHub k ∧ h ≠ k ∧ ¬ graph.Adj h k ∧
    graph.Adj h a ∧ graph.Adj k a ∧ graph.Adj h b ∧ graph.Adj k b ∧ graph.Adj a b)

theorem no_starting_form : ¬ StartingForm := by
  rintro (⟨h,large,even,matched⟩ | coupled)
  · exact no_even_primitive h large even matched
  · exact no_paired_rims coupled

end FourColor.ThetaWheelCoverageObstruction
