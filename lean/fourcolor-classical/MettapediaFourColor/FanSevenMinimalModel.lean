import MettapediaFourColor.FanSevenAmbientModel
import MettapediaFourColor.EvenWheelHatPaths

/-!
# Native minimality supplies the complete four-pentagon fan model

Minimum degree, facial triangles and chorded four-cycles come from the
actual graph-backed minimal counterexample. The only local degree input
is a degree-seven hub and four consecutive degree-five neighbours. These
data supply all eight distinct ports, their boundary edges, independence
of the three contracted hats and the whole ambient graph isomorphism.
Transport of the actual ordered rotation remains a separate obligation.
-/

namespace FourColor.FanSevenMinimalModel

open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality GoertzelV24FaceOrbitIncidence
open MinimalExceptionalEmbedding (graph rotation)

noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] (original : Data G)
  (minimal : GraphBackedVertexMinimalTaitCounterexample original)
  (d : (graph original minimal).Dart)
  (degree : (graph original minimal).degree d.fst = 7)

abbrev petal := FanSevenNativePorts.petal (rotation original minimal) d
abbrev Exterior := FanSevenNativePorts.Exterior (rotation original minimal) d
abbrev exterior := FanSevenNativePorts.exterior (rotation original minimal) d

theorem room (i : EvenWheelBoundaryReading.Index 2) :
    5 ≤ (graph original minimal).degree (petal original minimal d i) :=
  EvenWheelHatPaths.minimum_degree original minimal _

abbrev facial := fun a b c => MinimalExceptionalEmbedding.triangle_facial original minimal
  (a := a) (b := b) (c := c)
abbrev chord := fun a b c e => ExceptionalCoreInduced.four_cycle_chord original minimal
  (a := a) (b := b) (c := c) (d := e)

abbrev ports := FanSevenNativePorts.port (rotation original minimal) d
  (MinimalExceptionalEmbedding.cyclic original minimal) degree
  (MinimalExceptionalEmbedding.triangular original minimal) (room original minimal d)
  (facial original minimal)

theorem port_injective : Function.Injective (ports original minimal d degree) :=
  FanSevenNativePorts.port_injective (rotation original minimal) d
    (MinimalExceptionalEmbedding.cyclic original minimal) degree
    (MinimalExceptionalEmbedding.triangular original minimal) (room original minimal d)
    (facial original minimal) (chord original minimal)

theorem independent (i j : Fin 3) :
    ¬ (exterior original minimal d).Adj
      (ports original minimal d degree (FanMixedPairRepair.hats i))
      (ports original minimal d degree (FanMixedPairRepair.hats j)) := by
  have read (k : Fin 3) : (ports original minimal d degree (FanMixedPairRepair.hats k)).val =
      FanSevenHatIndependence.hat original minimal d degree (room original minimal d)
        (FanSevenHatIndependence.selected k) := by
    fin_cases k <;> rfl
  change ¬ (graph original minimal).Adj
    (ports original minimal d degree (FanMixedPairRepair.hats i)).val
    (ports original minimal d degree (FanMixedPairRepair.hats j)).val
  rw [read,read]
  exact FanSevenHatIndependence.selected_independent original minimal d degree
    (room original minimal d) i j

variable (five : ∀ i : Fin 4, (graph original minimal).degree
  (petal original minimal d (FanSevenNativePorts.inner i)) = 5)

include five in
theorem edges (i : Fin 8) : (exterior original minimal d).Adj
    (ports original minimal d degree i) (ports original minimal d degree (i+1)) :=
  FanSevenNativePorts.edges (rotation original minimal) d
    (MinimalExceptionalEmbedding.cyclic original minimal) degree
    (MinimalExceptionalEmbedding.triangular original minimal) (room original minimal d)
    (facial original minimal) five i

abbrev Model := FanSevenNativeSeparation.Full
  (H := exterior original minimal d) (ports original minimal d degree)

def iso : Model original minimal d degree ≃g graph original minimal :=
  FanSevenAmbientModel.iso (rotation original minimal) d
    (MinimalExceptionalEmbedding.cyclic original minimal) degree
    (MinimalExceptionalEmbedding.triangular original minimal) (room original minimal d)
    (facial original minimal) five

theorem iso_exterior (v : Exterior original minimal d) :
    iso original minimal d degree five (.inl v) = v.val := rfl

theorem iso_hub : iso original minimal d degree five (.inr none) = d.fst := rfl

end
end FourColor.FanSevenMinimalModel
