import Mettapedia.GraphTheory.FourColor.OriginalCapShortReturns
import Mettapedia.GraphTheory.FourColor.RotationPatchKempe

/-! # Proper original edge fields on retained caps

Only the retained stars need to be proper. The omitted vertices need no
colouring, so a physical cap repair can be read through the exact original
dart correspondence without extending its field over the deleted piece.
-/

namespace Mettapedia.GraphTheory.FourColor.OriginalCapShortReturns

open GoertzelV24OpenTangleComposition GoertzelV24RotationCutDartDecomposition

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (RS : RotationSystem V E) (keep : V → Prop) {k : Nat} [NeZero k]
  (outer : RetainedDart RS keep) (ports : Fin k ⊕ Fin k ≃ BoundaryDart RS keep)

omit [NeZero k] in
/-- Restrict one shared physical edge field, with properness required only
on the original surviving stars. -/
theorem open_field (c : E → Color) (hc : RotationPatchKempe.LocalProper RS keep c) :
    OpenTangleClosedWitness.IsColor (caps RS keep outer ports)
      (fun d => c (RS.edgeOf (reading RS keep ports d))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change c (RS.edgeOf (RS.alpha i.1.1)) = c (RS.edgeOf i.1.1)
    rw [RS.edge_alpha]
  · intro d e hv hne
    apply hc.2 (reading RS keep ports d) (reading RS keep ports e)
    · rw [reading_vertex]
      exact ((caps RS keep outer ports).vertOf d).property
    · rw [reading_vertex, reading_vertex, hv]
    · exact fun h => hne (reading_injective RS keep ports h)
  · intro d
    apply hc.1
    rw [reading_vertex]
    exact ((caps RS keep outer ports).vertOf d).property

end
end Mettapedia.GraphTheory.FourColor.OriginalCapShortReturns
