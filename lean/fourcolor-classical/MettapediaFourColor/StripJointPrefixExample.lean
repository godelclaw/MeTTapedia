import MettapediaFourColor.StripJointPrefixTransport
import MettapediaFourColor.StripSixPhaseExample

/-! # Joint-prefix transport on the triangulated sphere

Delete the final core vertex and retain the seven other core vertices with
the exterior. Every colouring and every component of this partial graph
consume the same witness-transport theorem. Finding an update that admits
the deleted vertex remains separate.
-/

namespace FourColor.StripJointPrefixExample

open SimpleGraph Color TriangleStripAnchors StripResponseSummary
open StripPartialColouring StripSixPhaseExample
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

def retained : Set (Fin 39) := {v | v.val < 38}
def partialMap : SimpleGraph retained := ambient.induce retained

def exteriorReading : exterior →g partialMap where
  toFun v := ⟨includeExterior v,by change v.val < 38; omega⟩
  map_rel' := fun edge => (exterior_adj _ _).mp edge

theorem source_retained : ∀ v : Fin 19, Live {7} v →
    (sourceVertex v).val < 38 := by
  intro v
  refine Fin.addCases (m := 11) (n := 8)
    (motive := fun v => Live {7} v → (sourceVertex v).val < 38) ?_ ?_ v
  · intro i _
    simpa [sourceVertex] using (show i.val < 38 by omega)
  · intro i hi
    have small : i ≠ (7 : Fin 8) := by
      simpa only [Finset.mem_singleton] using (live_core {7} i).mp hi
    simpa [sourceVertex] using (show 31 + i.val < 38 by omega)

def sourceReading : (input0099.graph.induce {v | Live {7} v}) →g partialMap where
  toFun v := ⟨sourceVertex v,source_retained v v.property⟩
  map_rel' := fun edge => StripSixPhaseExample.sourceHom.map_adj edge

theorem aligned (i : Fin 11) :
    sourceReading ⟨StripResponseSummary.port i,live_port {7} i⟩ =
      exteriorReading (StripSixPhaseExample.port i) := by
  apply Subtype.ext
  exact boundary_aligned i

/-- A genuine physical switch keeps a joint seven-core-vertex witness and
supplies a physical exterior history for its exact observed endpoint. -/
theorem switch_keeps_prefix (C : partialMap.Coloring Color) (a b : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent) :
    Nonempty (History (C.comp exteriorReading)
      ((C.swapOnKempeComponent a b K).comp exteriorReading)) ∧
      StripSourceExtension.ProperBoundary
        (fun i => C.swapOnKempeComponent a b K
          (exteriorReading (StripSixPhaseExample.port i))) ∧
      ∃ x y, StripPuncturedExtension.r5 {7}
        (fun i => C.swapOnKempeComponent a b K
          (exteriorReading (StripSixPhaseExample.port i))) x y :=
  StripJointPrefixTransport.joint_switch {7} sourceReading exteriorReading
    StripSixPhaseExample.port aligned C a b K

end FourColor.StripJointPrefixExample
