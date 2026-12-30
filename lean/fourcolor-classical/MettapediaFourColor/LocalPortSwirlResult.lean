import MettapediaFourColor.LocalPortSwirlReach
import MettapediaFourColor.LocalPortSwirlEscape

/-!
# Separation of linear superposition from general exchange
-/
namespace FourColor.Augment.Local.Port.Vertex.Swirl
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Tally Tally.Triad

open Cube Loom
open Spin (wire Stable pull Solitary)
open Port.Dual Binary.Restore
variable {H : SimpleGraph Pt} {u v : Pt} {p q : Pt → Ink}


/-- The palette and the graph are the same in all three statements.
A successful two-step route leaves the family of rim turns immediately. -/
theorem separation :
    (∀ p, ReflTransGen (Solitary outside Rim) (before 0) p ↔ InOrbit p) ∧
    (∀ p q, ReflTransGen (Solitary outside Rim) (before 0) p → Vertex.Step outside p q →
      Spin.Full Rim q) ∧
    (∀ (I : Type) [Fintype I] (F : I → Pt → Pt → Trit), (∀ i, FromTurns (F i)) →
      ∀ c, ¬ Realised source (combine F c)) ∧
    (∃ p q b, Vertex.Step outside (before 0) p ∧ Vertex.Step outside p q ∧
      (∀ i : Pt, i ≠ 0 → q i = b i) ∧ Vertex.Proper source b) := by
  refine ⟨fun _ => orbit_exact limits,fun _ _ => last_blocked limits,
    fun _ _ _ a => no_realisation a,one,two,filled,escape⟩

end
end FourColor.Augment.Local.Port.Vertex.Swirl
