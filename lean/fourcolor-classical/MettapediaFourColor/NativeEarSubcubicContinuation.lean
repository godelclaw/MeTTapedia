import MettapediaFourColor.NativeFewEarFrontier
import MettapediaFourColor.SubcubicRimColouring

/-!
# A subcubic remainder closes an actual native ear child

The joint ear deletion supplies the smaller spherical child. Within it
the subcubic rim construction three-colours an induced subgraph. Every
dart of that subgraph is an old dart. One retained field restores all
independent corners in the fourth colour, then restores the ears via the
actual joint deletion map.
-/

namespace FourColor.NativeEarSubcubicContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
open NativeThreeFringeSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V)
  (F : NativeEarBatch.Form R (threes R core))

def Supplied : Prop := ∃ S : Finset F.Vertex, Nonempty
  (SubcubicRimColouring.Frame (rotationPrimalGraph F.map) (NativeTightEarBatch.marker R core F) S)

theorem reduction (simple : NativeSimpleCore.Simple F.map) (step : Supplied R core F) :
    ∃ S : Finset F.Vertex,
      Nat.card (SubcubicRimColouring.keptGraph (rotationPrimalGraph F.map) S).Dart < Nat.card R.D ∧
      ∃ C : (SubcubicRimColouring.keptGraph (rotationPrimalGraph F.map) S).Coloring (Fin 3),
        ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
          ∀ v : ↥((↑S : Set F.Vertex)ᶜ), full (F.vertexMap v.val) = (C v).castSucc := by
  obtain ⟨S,⟨frame⟩⟩ := step
  let G := rotationPrimalGraph F.map
  obtain ⟨C⟩ := SubcubicRimColouring.retained_colouring frame
  let child := IndependentThreeColourExtension.reconstruct G (↑S : Set F.Vertex) frame.independent C
  obtain ⟨full,values⟩ := F.reconstruct child
  have equate : Nat.card G.Dart = Nat.card F.map.D :=
    Nat.card_congr (NativeSimpleRealization.dartEquiv F.map simple).symm
  have childSize : Nat.card F.map.D ≤ Nat.card R.D := by
    have count := F.dart_count
    simp only [Nat.card_eq_fintype_card]
    omega
  have size := (SubcubicRimColouring.strict_darts frame).trans_le (equate.le.trans childSize)
  refine ⟨S,size,C,full,?_⟩
  intro v
  exact (values v.val).trans (IndependentThreeColourExtension.value_kept G ↑S C v)

theorem colourable (simple : NativeSimpleCore.Simple F.map) (step : Supplied R core F) :
    (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨_,_,_,full,_⟩ := reduction R core F simple step
  exact ⟨full⟩

end
end FourColor.NativeEarSubcubicContinuation
