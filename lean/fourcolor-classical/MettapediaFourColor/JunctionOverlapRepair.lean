import MettapediaFourColor.JunctionOverlapGeometry
import MettapediaFourColor.PatchBoundaryGluing

/-!
# Ambient reconstruction from the compatible overlapping junction fields

The whole induced patch colouring is constructed from the two actual
component exchanges. An application supplies its faithful ambient geometry
and a matching exterior; neither is inferred from separate port marginals.
-/
namespace FourColor.JunctionOverlapRepair
open TriangularColourFlux JunctionOverlapExchange
open JunctionArmGraph (gridAdjacent)
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

lemma represented (p : Vertex) : ∃ i v, position i v = p.val := by
  rcases Finset.mem_union.mp p.property with left | right
  · obtain ⟨v,_,same⟩ := Finset.mem_image.mp left
    exact ⟨0,v,same⟩
  · obtain ⟨v,_,same⟩ := Finset.mem_image.mp right
    exact ⟨1,v,same⟩

noncomputable def representative (p : Vertex) : Side × JunctionFive.Vertex :=
  ⟨(represented p).choose,((represented p).choose_spec).choose⟩

theorem representative_position (p : Vertex) :
    position (representative p).1 (representative p).2 = p.val :=
  ((represented p).choose_spec).choose_spec

noncomputable def colouring : graph.Coloring Colour :=
  .mk (fun p => value (representative p).1 (representative p).2) (by
    intro p q edge
    apply value_proper
    simpa only [representative_position] using
      (show gridAdjacent p.val q.val from edge))

theorem at_site (i : Side) (v : JunctionFive.Vertex) :
    colouring (site i v) = after i v := by
  rw [after_value]
  exact value_agrees _ _ _ _ (representative_position (site i v))

theorem complete_boundary (i : Side) (v : JunctionFive.Vertex) (a : Colour)
    (fixed : JunctionFive.required 103 (state i) v = a.val) :
    colouring (site i v) = palette i a := by
  rw [at_site]
  exact boundary_contract i v a fixed

/-- Both physical histories and their compatible endpoints are retained. -/
theorem joint_exchange :
    (∀ i, Nonempty (Step (before i) (after i))) ∧
    ∃ C : graph.Coloring Colour, ∀ i v, C (site i v) = after i v :=
  ⟨physical,colouring,at_site⟩

/-- The supplied interior field extends across a faithful actual patch
interface; the exterior itself is an explicit input, not an existence claim. -/
theorem reconstruct {V : Type*} {G : SimpleGraph V} (f : graph →g G)
    (interior : Set Vertex) (injective : Set.InjOn f interior)
    (no_capture : ∀ a, a ∉ interior → f a ∉ f '' interior)
    (covers : ∀ i ∈ interior, ∀ v, G.Adj (f i) v → ∃ a, graph.Adj i a ∧ f a = v)
    (outside : V → Colour)
    (outside_valid : ∀ {v w}, v ∉ f '' interior → w ∉ f '' interior →
      G.Adj v w → outside v ≠ outside w)
    (agree : ∀ a, a ∉ interior → colouring a = outside (f a)) :
    ∃ C : G.Coloring Colour, (∀ a, C (f a) = colouring a) ∧
      ∀ v, v ∉ f '' interior → C v = outside v :=
  PatchBoundaryGluing.reconstruct f interior injective no_capture covers
    colouring outside outside_valid agree

end FourColor.JunctionOverlapRepair
