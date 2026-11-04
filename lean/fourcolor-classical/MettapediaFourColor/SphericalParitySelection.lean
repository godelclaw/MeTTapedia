import MettapediaFourColor.MinimumParityLinkSupply
import MettapediaFourColor.MinimumParityForest
import MettapediaFourColor.FanHoleStar
import MettapediaFourColor.EulerianSimpleColouring

/-!
# A supplied parity selection on degree-five/six spherical triangulations

The sphere's actual rotations enumerate the neighbour cycles. Minimum
edge selection therefore gives one selected edge at each odd vertex and
zero or two at every even vertex. No path system, favourable roots, or
colouring is supplied as an input.
-/

namespace FourColor.SphericalParitySelection

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open EulerianSphere GoertzelV24FaceDualConnectedness MinimumParityEdges

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (d : G.Dart) {n : ℕ} [NeZero n]
  (arity : G.degree d.fst = n) (allowed : n = 5 ∨ n = 6)

def neighbour (i : Fin n) : G.neighborSet d.fst :=
  ⟨FanHoleStar.neighbour rotation.toRotationSystem d i, by
    have h := (FanHoleStar.spoke (n := n) rotation.toRotationSystem d i).adj
    have source := FanHoleStar.spoke_source (n := n) rotation.toRotationSystem d i
    change (FanHoleStar.spoke (n := n) rotation.toRotationSystem d i).fst = d.fst at source
    change G.Adj d.fst (FanHoleStar.spoke (n := n) rotation.toRotationSystem d i).snd
    simpa only [source] using h⟩

include sphere arity allowed

theorem neighbour_injective : Function.Injective (neighbour G rotation d (n := n)) := by
  intro i j same
  apply FanHoleStar.spoke_injective rotation.toRotationSystem d
    (EulerianSphere.ofSimple rotation sphere)
    (by rw [EulerianSimpleColouring.degree]; exact arity) allowed
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · exact (FanHoleStar.spoke_source rotation.toRotationSystem d i).trans
      (FanHoleStar.spoke_source rotation.toRotationSystem d j).symm
  · exact congrArg Subtype.val same

def link : Fin n ≃ G.neighborSet d.fst :=
  Equiv.ofBijective (neighbour G rotation d) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨neighbour_injective G rotation sphere d arity allowed, ?_⟩
    simp [G.card_neighborSet_eq_degree, arity])

theorem link_consecutive (i : Fin n) :
    G.Adj (link G rotation sphere d arity allowed i).val
      (link G rotation sphere d arity allowed (i + 1)).val := by
  let R := rotation.toRotationSystem
  have count : degree R (R.vertOf d) = n := by
    rw [EulerianSimpleColouring.degree]
    exact arity
  have adjacent := (FanHoleStar.rim (n := n) R d (i + 1)).adj
  change G.Adj (R.vertOf (R.rho (FanHoleStar.reverse R d (i + 1))))
    (R.vertOf (FanHoleStar.back R d (i + 1))) at adjacent
  rw [R.vert_rho, FanHoleStar.back_source R d (EulerianSphere.ofSimple rotation sphere)
    count allowed, add_sub_cancel_right] at adjacent
  exact adjacent.symm

omit d arity allowed in
/-- Geometry supplies a minimum parity selection with no branching.
The additional even-subset clause rules out closed unused cycles. -/
theorem supplied_selection (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6) :
    ∃ S : Finset (Sym2 V), IsMinimum G S ∧
      (∀ v, G.degree v = 5 → (incidence S v).card = 1) ∧
      (∀ v, G.degree v = 6 → (incidence S v).card = 0 ∨ (incidence S v).card = 2) ∧
      (∀ T : Finset (Sym2 V), T ⊆ S →
        (∀ v, (incidence T v).card % 2 = 0) → T = ∅) := by
  obtain ⟨S, minimum⟩ := minimum_exists G
  have atVertex (v : V) : ∃ d : G.Dart, d.fst = v := by
    have positive : 0 < G.degree v := by rcases degrees v with h | h <;> omega
    obtain ⟨w, adjacent⟩ := (G.degree_pos_iff_exists_adj v).mp positive
    exact ⟨⟨(v, w), adjacent⟩, rfl⟩
  refine ⟨S, minimum, ?_, ?_, no_even_subset G minimum⟩
  · intro v five
    obtain ⟨d, rfl⟩ := atVertex v
    exact degree_five_one G minimum d.fst
      ((G.degree_instance_independent d.fst _ _).trans five)
      (link G rotation sphere d five (Or.inl rfl))
      (link_consecutive G rotation sphere d five (Or.inl rfl))
  · intro v six
    obtain ⟨d, rfl⟩ := atVertex v
    exact degree_six_zero_or_two G minimum d.fst
      ((G.degree_instance_independent d.fst _ _).trans six)
      (link G rotation sphere d six (Or.inr rfl))
      (link_consecutive G rotation sphere d six (Or.inr rfl))

omit d arity allowed in
/-- The supplied subgraph is an actual forest of maximum degree two.
Its non-isolated endpoints are exactly the degree-five vertices. -/
theorem supplied_forest (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsAcyclic ∧
      (∀ v, H.degree v ≤ 2) ∧
      (∀ v, H.degree v = 1 ↔ G.degree v = 5) ∧
      (∀ v a b, H.Adj v a → H.Adj v b → ¬ G.Adj a b) := by
  obtain ⟨S, minimum, five, six, _⟩ := supplied_selection G rotation sphere degrees
  have exactDegree (v : V) : (graph S).degree v = (incidence S v).card :=
    ((graph S).degree_instance_independent v _ _).trans (graph_degree G minimum v)
  refine ⟨graph S, graph_le G minimum, graph_acyclic G minimum, ?_, ?_, ?_⟩
  · intro v
    rw [exactDegree]
    rcases degrees v with h | h
    · rw [five v h]
      decide
    · rcases six v h with zero | two <;> omega
  · intro v
    rw [exactDegree]
    rcases degrees v with h | h
    · simp [five v h, h]
    · rcases six v h with zero | two
      · simp [zero, h]
      · simp [two, h]
  · intro v a b ha hb adjacent
    exact no_selected_triangle_pair G minimum ha.1 hb.1 adjacent

end
end FourColor.SphericalParitySelection
