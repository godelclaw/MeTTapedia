import MettapediaFourColor.StripTriangleBlocking

/-!
# Induction colourings supply the complete seven-vertex joint relation

Any actual graph receiving the source with its last vertex omitted supplies
a compatible seven-vertex witness from each of its colourings. The boundary
and the interior come from that same colouring. No favourable colour lists,
chosen interior values or component connections are assumed.

This isolates the final closing problem when a smaller-map operation has
such a source reading. Class preservation, strict decrease and successful
selection remain obligations of the operation consuming this theorem.
-/

namespace FourColor.StripTriangleInput

open SimpleGraph Color TriangleStripAnchors StripResponseSummary
open StripPartialColouring StripSourceExtension

abbrev Source := input0099.graph.induce {v | Live {7} v}
def sourcePort (i : Fin 11) : {v : Fin 19 // Live {7} v} :=
  ⟨port i,live_port {7} i⟩

variable {V : Type*} (H : SimpleGraph V) (read : Source →g H)

def boundary (C : H.Coloring Color) : Boundary := fun i => C (read (sourcePort i))

def pullback (C : H.Coloring Color) : Source.Coloring Color :=
  .mk (fun v => C (read v)) (fun edge => C.valid (read.map_rel' edge))

/-- Every induction colouring supplies one common witness for all seven
retained vertices, with the ordered boundary from that same colouring. -/
theorem supplied (C : H.Coloring Color) :
    ∃ f, ValidExcept (boundary H read C) {7} f :=
  validExcept_of_source (boundary H read C) {7} (pullback H read C) (fun _ => rfl)

theorem prefix_nonempty (C : H.Coloring Color) :
    ∃ a d, r4 (boundary H read C) a d := by
  obtain ⟨f,valid⟩ := supplied H read C
  exact ⟨f 5,f 6,(StripTriangleBlocking.prefix_iff _ _ _).mpr ⟨f,valid,rfl,rfl⟩⟩

theorem proper (C : H.Coloring Color) : ProperBoundary (boundary H read C) := by
  intro i j edge
  exact C.valid (read.map_rel' (show Source.Adj (sourcePort i) (sourcePort j) from edge))

/-- Empty earlier relations cannot obstruct this induction input. If the
full source fails, its final closing has one of the two common-blocker forms. -/
theorem closing_cases (C : H.Coloring Color)
    (no : ¬ ∃ a d, r5 (boundary H read C) a d) :
    (∃ u, (∀ c, unary (boundary H read C) 7 c ↔ c = u) ∧
      SimpleGraph.BinaryConstraints.JointTriangle.Blocks (r4 (boundary H read C)) u) ∨
    (∃ u v, u ≠ v ∧ (∀ c, unary (boundary H read C) 7 c ↔ c = u ∨ c = v) ∧
      ∀ a d, r4 (boundary H read C) a d →
        (a = u ∧ d = v) ∨ (a = v ∧ d = u)) :=
  StripTriangleBlocking.failure_cases _ (prefix_nonempty H read C) no

end FourColor.StripTriangleInput
