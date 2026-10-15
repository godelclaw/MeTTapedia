import Mettapedia.GraphTheory.FourColor.GoertzelV24FinitePathEndpointCount

/-! # Boundary matching forced by actual component endpoints

In a finite graph with degrees one and two, enumerate all degree-one
vertices injectively by boundary ports. Every component meeting the boundary
contains exactly two ports. Its unique other endpoint defines an involutive
matching whose relation is exactly actual graph reachability.

The boundary may have arbitrary finite size. No partner is chosen for its
colouring effect, and closed components remain in the graph.
-/

namespace Mettapedia.GraphTheory.FourColor.DegreeOneBoundaryMatching

open SimpleGraph GoertzelV24FinitePathEndpointCount

variable {V P : Type*} [Fintype V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (port : P → V)

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable

/-- A connected component retains every neighbour of each of its vertices. -/
theorem component_degree (K : G.ConnectedComponent) (v : K) :
    K.toSimpleGraph.degree v = G.degree v.val := by
  let neighbors : K.toSimpleGraph.neighborSet v ≃ G.neighborSet v.val :=
    { toFun := fun w => ⟨w.val.val,w.property⟩
      invFun := fun w => ⟨⟨w.val,(K.mem_supp_congr_adj w.property).mp v.property⟩,w.property⟩
      left_inv := fun w => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun w => by apply Subtype.ext; rfl }
  rw [← K.toSimpleGraph.card_neighborSet_eq_degree,← G.card_neighborSet_eq_degree]
  exact Fintype.card_congr neighbors

/-- Ports in the actual connected component of a specified port. -/
def ComponentPort (p : P) := {q : P // G.Reachable (port p) (port q)}

variable (injective : Function.Injective port)
  (degrees : ∀ v, G.degree v = 1 ∨ G.degree v = 2)
  (endpoints : ∀ v, G.degree v = 1 ↔ ∃ p, port p = v)

include injective degrees endpoints

/-- Endpoint counting supplies two ports in every boundary component. -/
theorem component_port_card (p : P) : Nat.card (ComponentPort G port p) = 2 := by
  classical
  let K := G.connectedComponentMk (port p)
  let root : K := ⟨port p,rfl⟩
  have rootDegree : K.toSimpleGraph.degree root = 1 := by
    rw [component_degree]
    exact (endpoints (port p)).mpr ⟨p,rfl⟩
  have allDegrees (v : K) : K.toSimpleGraph.degree v = 1 ∨ K.toSimpleGraph.degree v = 2 := by
    rw [component_degree]
    exact degrees v.val
  have count := card_degreeOneVertices_eq_two K.toSimpleGraph K.connected_toSimpleGraph
    allDegrees root rootDegree
  let toEndpoint : ComponentPort G port p → {v : K // K.toSimpleGraph.degree v = 1} :=
    fun q => ⟨⟨port q.val,ConnectedComponent.sound q.property.symm⟩,by
      rw [component_degree]
      exact (endpoints (port q.val)).mpr ⟨q.val,rfl⟩⟩
  have toEndpoint_injective : Function.Injective toEndpoint := by
    intro q r same
    apply Subtype.ext
    apply injective
    exact congrArg (fun x => x.val.val) same
  have toEndpoint_surjective : Function.Surjective toEndpoint := by
    intro v
    have hv : G.degree v.val.val = 1 := by
      rw [← component_degree G K v.val]
      exact v.property
    obtain ⟨q,hq⟩ := (endpoints v.val.val).mp hv
    have reach : G.Reachable (port p) (port q) := by
      rw [hq]
      exact ConnectedComponent.exact v.val.property.symm
    refine ⟨⟨q,reach⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hq
  calc
    Nat.card (ComponentPort G port p) =
        Nat.card {v : K // K.toSimpleGraph.degree v = 1} :=
      Nat.card_congr (Equiv.ofBijective toEndpoint ⟨toEndpoint_injective,toEndpoint_surjective⟩)
    _ = (degreeOneVertices K.toSimpleGraph).card := by
      rw [Nat.card_eq_fintype_card]
      simp only [Fintype.card_subtype,degreeOneVertices]
    _ = 2 := count

/-- The other endpoint is supplied independently of any desired repair. -/
theorem existsUnique_other (p : P) : ∃! q, q ≠ p ∧ G.Reachable (port p) (port q) := by
  let root : ComponentPort G port p := ⟨p,.rfl⟩
  obtain ⟨other,ne,unique⟩ := (Nat.card_eq_two_iff' root).mp
    (component_port_card G port injective degrees endpoints p)
  refine ⟨other.val,⟨?_,other.property⟩,?_⟩
  · intro same
    exact ne (Subtype.ext same)
  · intro q hq
    have unequal : (⟨q,hq.2⟩ : ComponentPort G port p) ≠ root := by
      intro same
      exact hq.1 (congrArg Subtype.val same)
    exact congrArg Subtype.val (unique ⟨q,hq.2⟩ unequal)

noncomputable def mate (p : P) : P :=
  Classical.choose (existsUnique_other G port injective degrees endpoints p)

theorem mate_ne (p : P) : mate G port injective degrees endpoints p ≠ p :=
  (Classical.choose_spec (existsUnique_other G port injective degrees endpoints p)).1.1

theorem mate_reachable (p : P) :
    G.Reachable (port p) (port (mate G port injective degrees endpoints p)) :=
  (Classical.choose_spec (existsUnique_other G port injective degrees endpoints p)).1.2

theorem eq_mate_iff (p q : P) :
    q = mate G port injective degrees endpoints p ↔ q ≠ p ∧ G.Reachable (port p) (port q) := by
  constructor
  · rintro rfl
    exact ⟨mate_ne G port injective degrees endpoints p,
      mate_reachable G port injective degrees endpoints p⟩
  · exact (Classical.choose_spec (existsUnique_other G port injective degrees endpoints p)).2 q

theorem mate_involutive : Function.Involutive (mate G port injective degrees endpoints) := by
  intro p
  exact ((eq_mate_iff G port injective degrees endpoints _ p).mpr
    ⟨(mate_ne G port injective degrees endpoints p).symm,
      (mate_reachable G port injective degrees endpoints p).symm⟩).symm

/-- The matching retains exactly the simultaneous boundary connectivity
of the one supplied graph. No independent marginal possibilities are used. -/
theorem reachable_iff (p q : P) : G.Reachable (port p) (port q) ↔
    q = p ∨ q = mate G port injective degrees endpoints p := by
  constructor
  · intro h
    by_cases same : q = p
    · exact Or.inl same
    · exact Or.inr ((eq_mate_iff G port injective degrees endpoints p q).mpr ⟨same,h⟩)
  · rintro (rfl | rfl)
    · rfl
    · exact mate_reachable G port injective degrees endpoints p

end Mettapedia.GraphTheory.FourColor.DegreeOneBoundaryMatching
