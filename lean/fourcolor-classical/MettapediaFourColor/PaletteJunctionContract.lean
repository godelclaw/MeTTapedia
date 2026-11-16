import MettapediaFourColor.PaletteJunctionRepair

/-!
# One complete palette field and its three exact adapters

The common word construction supplies the core colouring. Both outgoing
states and every adapter are chosen together with that same field. All
seven colours on each literal interface are retained. This is a bounded
junction result; native spherical occurrence and universal supply are
separate obligations.
-/
namespace FourColor.PaletteJunction
open TriangularColourFlux JunctionStripPatterns
noncomputable section

theorem core_exterior (c : Context) (s : State)
    (admitted : phase s = JunctionFive.portPhase c 0)
    (v : Vertex) (outside : JunctionFive.sector v < 3) :
    coreColouring c s admitted v = JunctionFive.exterior c v :=
  exterior_contract c (scripts c s) (centre c s) (finish c s admitted) v outside

/-- The field and all interfaces are one joint witness, including when
the selected adapters have zero length. -/
theorem joint_repair (c : Context) (s : State)
    (admitted : phase s = JunctionFive.portPhase c 0) :
    ∃ (ports : Port → State) (C : JunctionFive.graph.Coloring Colour)
      (arms : ∀ p, TriangularStripFlux.Colouring (steps c s p) 6),
      ports 0 = s ∧
      (∀ v, JunctionFive.sector v < 3 → C v = JunctionFive.exterior c v) ∧
      ∀ p, phase (ports p) = JunctionFive.portPhase c p ∧ steps c s p ≤ 6 ∧
        ∀ j : Fin 7,
          (arms p).value 0 j.val = C (JunctionFive.atPort p j) ∧
          (arms p).value (steps c s p) j.val = JunctionFive.expected c p (ports p) j := by
  refine ⟨states c s,coreColouring c s admitted,adapter c s admitted,?_,?_,?_⟩
  · simp [states]
  · exact core_exterior c s admitted
  · intro p
    have boundary := boundary_checked c s admitted p
    refine ⟨boundary.2.2.1,boundary.1,?_⟩
    intro j
    exact ⟨adapter_start c s admitted p j,adapter_end c s admitted p j⟩

end
end FourColor.PaletteJunction
