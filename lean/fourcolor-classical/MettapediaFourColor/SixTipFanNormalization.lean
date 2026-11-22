import MettapediaFourColor.SixTipFanNative
import MettapediaFourColor.ClosedFanAllHatDigons
import MettapediaFourColor.NativeNormalizedLabels
import MettapediaFourColor.QuotientDartFieldLift

/-!
# A supplied triangular native child of the actual six-tip fan

The connected cluster quotient supplies a terminating facial normal form
with exact labels and strictly fewer source darts. Every complete native
child colouring reconstructs the whole source. Native degrees are the
original triangular incidence counts, so the remaining admission bounds
can be proved on actual source vertices and their five free exceptions.
-/
namespace FourColor.SixTipFanNormalization

open Color SimpleGraph PairedFanReconstruction ClosedPairedFanConstant
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap EulerianSphere
open SixTipFanNative (P H Model data triangular spherical)

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 11) (tri : Triangular rotation)
  (five : ∀ i : Fin 11, i ≠ 0 → G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := 6) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

abbrev K := ClosedPairedFanQuotient.cluster (m := 5)
  (P rotation d cyclic arity tri five six sphere low)
abbrev q := SingleClusterQuotient.quotient (K rotation d cyclic arity tri five six sphere low)
abbrev Source := SingleClusterQuotient.source (K rotation d cyclic arity tri five six sphere low)
  (Model rotation d cyclic arity tri five six sphere low)
abbrev Form := SingleClusterFacialNormalization.Form
  (data rotation d cyclic arity tri five six sphere low)
  (triangular rotation d cyclic arity tri five six sphere low)
  (K rotation d cyclic arity tri five six sphere low)

include degrees in
theorem faithful : ∀ a b : SixTipFanNative.Dart rotation d cyclic arity tri five six sphere low,
    (SixTipFanNative.carrier rotation d cyclic arity tri five six sphere low).CNode a b ↔
      q rotation d cyclic arity tri five six sphere low a.val.fst =
        q rotation d cyclic arity tri five six sphere low b.val.fst :=
  (ClosedElevenFanCarrier.planar_and_faithful
    (P rotation d cyclic arity tri five six sphere low)
    (data rotation d cyclic arity tri five six sphere low)
    (triangular rotation d cyclic arity tri five six sphere low)
    (spherical rotation d cyclic arity tri five six sphere low)
    (SixTipFanRecognition.injective rotation d cyclic arity tri five six sphere low degrees)
    (SixTipFanNative.connected rotation d cyclic arity tri five six sphere low degrees)).2

include degrees in
theorem colourable_of_source
    (C : (Source rotation d cyclic arity tri five six sphere low).Coloring Color) :
    G.Colorable 4 := by
  let field := QuotientDartFieldLift.value (q rotation d cyclic arity tri five six sphere low) C
  have proper := QuotientDartFieldLift.proper
    (data rotation d cyclic arity tri five six sphere low)
    (triangular rotation d cyclic arity tri five six sphere low)
    (q rotation d cyclic arity tri five six sphere low) C
  obtain ⟨_,_,_,_,_,full,_⟩ := SixTipFanNative.reconstruct rotation d cyclic arity tri
    five six sphere low degrees field proper
  let palette : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
  exact ⟨G.recolorOfEmbedding palette.toEmbedding full⟩

include degrees in
theorem supplied :
    G.Colorable 4 ∨ Nonempty (Form rotation d cyclic arity tri five six sphere low) := by
  rcases SingleClusterFacialNormalization.supplied
      (data rotation d cyclic arity tri five six sphere low)
      (triangular rotation d cyclic arity tri five six sphere low)
      (spherical rotation d cyclic arity tri five six sphere low)
      (K rotation d cyclic arity tri five six sphere low)
      (ClosedPairedFanQuotient.cluster_connected (m := 5) (by decide)
        (P rotation d cyclic arity tri five six sphere low))
      (SixTipFanNative.connected rotation d cyclic arity tri five six sphere low degrees)
      (ClosedPairedFanQuotient.crosses (m := 5) (P rotation d cyclic arity tri five six sphere low)
        (SixTipFanRecognition.injective rotation d cyclic arity tri five six sphere low degrees))
    with solved | normalized
  · exact Or.inl (colourable_of_source rotation d cyclic arity tri five six sphere low degrees
      solved.some)
  · exact Or.inr normalized

variable (N : Form rotation d cyclic arity tri five six sphere low)
local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq

abbrev native (outer : N.Dart) := NativeTriangularRealization.rotation N.toForm outer

def labels := NativeNormalizedLabels.vertices N.toForm
  (faithful rotation d cyclic arity tri five six sphere low degrees)

def core := (labels rotation d cyclic arity tri five six sphere low degrees N).symm none

theorem geometry (outer : N.Dart) :
    Geometry (native rotation d cyclic arity tri five six sphere low N outer) :=
  NativeTriangularRealization.geometry N.toForm outer

include degrees in
theorem strict_darts : Nat.card N.Dart < Nat.card G.Dart :=
  N.size_le.trans_lt (SixTipFanNative.smaller_geometry rotation d cyclic arity tri
    five six sphere low degrees).2

theorem label_value (outer point : N.Dart) :
    labels rotation d cyclic arity tri five six sphere low degrees N
      ((native rotation d cyclic arity tri five six sphere low N outer).vertOf point) =
      q rotation d cyclic arity tri five six sphere low (N.projection point).val.fst := rfl

theorem label_core : labels rotation d cyclic arity tri five six sphere low degrees N
    (core rotation d cyclic arity tri five six sphere low degrees N) = none :=
  Equiv.apply_symm_apply _ _

include degrees in
theorem reconstruct (outer : N.Dart)
    (C : (GoertzelV24FaceDualConnectedness.rotationPrimalGraph
      (native rotation d cyclic arity tri five six sphere low N outer)).Coloring (Fin 4)) :
    G.Colorable 4 := by
  let palette : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
  let source := GoertzelV24FaceDualConnectedness.rotationPrimalGraph
    (native rotation d cyclic arity tri five six sphere low N outer)
  let colour := source.recolorOfEmbedding palette.symm.toEmbedding C
  have field := NativeTriangularRealization.graph_colouring N.toForm outer colour
  obtain ⟨Q,_⟩ := NativeDigonNormalization.reconstruct
    (Source rotation d cyclic arity tri five six sphere low)
    (SixTipFanNative.carrier rotation d cyclic arity tri five six sphere low)
    (SingleClusterFacialNormalization.label (K rotation d cyclic arity tri five six sphere low))
    N.toForm (fun a b same =>
      (faithful rotation d cyclic arity tri five six sphere low degrees a b).mpr
      same) _ field
  exact colourable_of_source rotation d cyclic arity tri five six sphere low degrees Q

end
end FourColor.SixTipFanNormalization
