import MettapediaFourColor.OddFiveNative
import MettapediaFourColor.ClosedFanRetainedHatDigons
import MettapediaFourColor.NativeNormalizedLabels
import MettapediaFourColor.QuotientDartFieldLift

/-!
# A supplied triangular normal form of every odd all-five wheel

Actual connected geometry supplies the faithful planar quotient and its
terminating facial normalization. Complete child colourings reconstruct
the entire source through the same actual exterior Kempe history.
The width is arbitrary; recursive degree and parity admission is separate.
-/
namespace FourColor.OddFiveNormalization

open Color SimpleGraph PairedFanReconstruction ClosedPairedFanConstant
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap EulerianSphere
open OddFiveNative (P H Model data triangular spherical)

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 2 * m + 5) (tri : Triangular rotation)
  (five : ∀ i : Fin (2 * m + 5), G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

abbrev K := ClosedFanRetainedHatQuotient.cluster (k := m + 1)
  (P rotation d cyclic arity tri five sphere low)
abbrev q := SingleClusterQuotient.quotient (K rotation d cyclic arity tri five sphere low)
abbrev Source := SingleClusterQuotient.source (K rotation d cyclic arity tri five sphere low)
  (Model rotation d cyclic arity tri five sphere low)
abbrev Form := SingleClusterFacialNormalization.Form
  (data rotation d cyclic arity tri five sphere low)
  (triangular rotation d cyclic arity tri five sphere low)
  (K rotation d cyclic arity tri five sphere low)

include degrees in
theorem faithful : ∀ a b : OddFiveNative.Dart rotation d cyclic arity tri five sphere low,
    (OddFiveNative.carrier rotation d cyclic arity tri five sphere low).CNode a b ↔
      q rotation d cyclic arity tri five sphere low a.val.fst =
        q rotation d cyclic arity tri five sphere low b.val.fst :=
  (OddFiveNative.planar_and_faithful rotation d cyclic arity tri
    five sphere low degrees).2

include degrees in
theorem colourable_of_source
    (C : (Source rotation d cyclic arity tri five sphere low).Coloring Color) :
    G.Colorable 4 := by
  exact OddFiveNative.colourable_of_source rotation d cyclic arity tri
    five sphere low degrees C

include degrees in
theorem supplied :
    G.Colorable 4 ∨ Nonempty (Form rotation d cyclic arity tri five sphere low) := by
  rcases SingleClusterFacialNormalization.supplied
      (data rotation d cyclic arity tri five sphere low)
      (triangular rotation d cyclic arity tri five sphere low)
      (spherical rotation d cyclic arity tri five sphere low)
      (K rotation d cyclic arity tri five sphere low)
      (ClosedFanRetainedHatQuotient.cluster_connected (k := m + 1)
        (P rotation d cyclic arity tri five sphere low))
      (OddFiveNative.connected rotation d cyclic arity tri five sphere low degrees)
      (ClosedFanRetainedHatQuotient.crosses (k := m + 1)
        (P rotation d cyclic arity tri five sphere low)
        (OddFivePorts.injective rotation d cyclic arity tri five sphere low degrees))
    with solved | normalized
  · exact Or.inl (colourable_of_source rotation d cyclic arity tri five sphere low degrees
      solved.some)
  · exact Or.inr normalized

variable (N : Form rotation d cyclic arity tri five sphere low)
local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq

abbrev native (outer : N.Dart) := NativeTriangularRealization.rotation N.toForm outer

def labels := NativeNormalizedLabels.vertices N.toForm
  (faithful rotation d cyclic arity tri five sphere low degrees)

def core := (labels rotation d cyclic arity tri five sphere low degrees N).symm none

theorem geometry (outer : N.Dart) :
    Geometry (native rotation d cyclic arity tri five sphere low N outer) :=
  NativeTriangularRealization.geometry N.toForm outer

theorem strict_darts : Nat.card N.Dart < Nat.card G.Dart :=
  N.size_le.trans_lt (OddFiveNative.strict_darts rotation d cyclic arity tri
    five sphere low)

theorem label_value (outer point : N.Dart) :
    labels rotation d cyclic arity tri five sphere low degrees N
      ((native rotation d cyclic arity tri five sphere low N outer).vertOf point) =
      q rotation d cyclic arity tri five sphere low (N.projection point).val.fst := rfl

theorem label_core : labels rotation d cyclic arity tri five sphere low degrees N
    (core rotation d cyclic arity tri five sphere low degrees N) = none :=
  Equiv.apply_symm_apply _ _

include degrees in
theorem reconstruct (outer : N.Dart)
    (C : (GoertzelV24FaceDualConnectedness.rotationPrimalGraph
      (native rotation d cyclic arity tri five sphere low N outer)).Coloring (Fin 4)) :
    G.Colorable 4 := by
  let palette : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
  let source := GoertzelV24FaceDualConnectedness.rotationPrimalGraph
    (native rotation d cyclic arity tri five sphere low N outer)
  let colour := source.recolorOfEmbedding palette.symm.toEmbedding C
  have field := NativeTriangularRealization.graph_colouring N.toForm outer colour
  obtain ⟨Q,_⟩ := NativeDigonNormalization.reconstruct
    (Source rotation d cyclic arity tri five sphere low)
    (OddFiveNative.carrier rotation d cyclic arity tri five sphere low)
    (SingleClusterFacialNormalization.label (K rotation d cyclic arity tri five sphere low))
    N.toForm (fun a b same =>
      (faithful rotation d cyclic arity tri five sphere low degrees a b).mpr
      same) _ field
  exact colourable_of_source rotation d cyclic arity tri five sphere low degrees Q

end
end FourColor.OddFiveNormalization
