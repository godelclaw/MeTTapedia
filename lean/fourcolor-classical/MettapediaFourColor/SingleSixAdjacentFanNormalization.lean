import MettapediaFourColor.SingleSixAdjacentFanConnected
import MettapediaFourColor.SingleClusterFacialNormalization
import MettapediaFourColor.NativeNormalizedLabels
import MettapediaFourColor.NativeTriangularRealization

/-!
# The actual adjacent-tip operation supplies a planar triangular child

The supplied cluster and its complement are connected in the original
sphere. Literal retained darts therefore give faithful quotient labels
and planar geometry. Facial normalization preserves the whole quotient
colouring and strictly decreases actual source darts. Recursive degree
and parity admission is a separate obligation.
-/
namespace FourColor.SingleSixAdjacentFanNormalization

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 2 * m + 6) (tri : Triangular rotation)
  (five : ∀ i : Fin (2 * m + 6), i ≠ 0 →
    G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m + 1) i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m + 1) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (minimum : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

abbrev operation := SingleSixAdjacentFanSupply.occurrence rotation d cyclic arity tri
  five six sphere minimum degrees
abbrev K := (operation rotation d cyclic arity tri five six sphere minimum degrees).cluster
abbrev q := SingleClusterQuotient.quotient
  (K rotation d cyclic arity tri five six sphere minimum degrees)
abbrev Source := SingleClusterQuotient.source
  (K rotation d cyclic arity tri five six sphere minimum degrees) G
abbrev carrier := SingleClusterCarrier.carrier rotation tri
  (K rotation d cyclic arity tri five six sphere minimum degrees)
abbrev Form := SingleClusterFacialNormalization.Form rotation tri
  (K rotation d cyclic arity tri five six sphere minimum degrees)

local notation "O" => operation rotation d cyclic arity tri five six sphere minimum degrees
local notation "cluster" => K rotation d cyclic arity tri five six sphere minimum degrees

private theorem crosses : ∃ v ∈ cluster, ∃ w ∉ cluster, G.Adj v w :=
  ⟨(O).hub,(O).hub_inside,(O).start,(O).start_outside,
    ((O).hub_adj _).mpr (Or.inl rfl)⟩

theorem planar_and_faithful :
    (carrier rotation d cyclic arity tri five six sphere minimum degrees).Planar ∧
      ∀ a b : SingleClusterCarrier.Dart (G := G) cluster,
        (carrier rotation d cyclic arity tri five six sphere minimum degrees).CNode a b ↔
          q rotation d cyclic arity tri five six sphere minimum degrees a.val.fst =
            q rotation d cyclic arity tri five six sphere minimum degrees b.val.fst :=
  SingleClusterCarrier.planar_and_faithful rotation tri sphere cluster (O).connected
    (SingleSixAdjacentFanConnected.connected rotation d cyclic arity tri
      five six sphere minimum degrees)
    (crosses rotation d cyclic arity tri five six sphere minimum degrees)

theorem colourable_of_source
    (C : (Source rotation d cyclic arity tri five six sphere minimum degrees).Coloring Color) :
    G.Colorable 4 := by
  obtain ⟨full,_⟩ := SingleSixAdjacentFanSupply.reconstruct rotation d cyclic arity tri
    five six sphere minimum degrees C
  let palette : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
  exact ⟨G.recolorOfEmbedding palette.toEmbedding full⟩

theorem supplied : G.Colorable 4 ∨
    Nonempty (Form rotation d cyclic arity tri five six sphere minimum degrees) := by
  rcases SingleClusterFacialNormalization.supplied rotation tri sphere cluster (O).connected
      (SingleSixAdjacentFanConnected.connected rotation d cyclic arity tri
        five six sphere minimum degrees)
      (crosses rotation d cyclic arity tri five six sphere minimum degrees)
      with solved | normalized
  · exact Or.inl (colourable_of_source rotation d cyclic arity tri
      five six sphere minimum degrees solved.some)
  · exact Or.inr normalized

variable (N : Form rotation d cyclic arity tri five six sphere minimum degrees)
local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq

abbrev native (outer : N.Dart) := NativeTriangularRealization.rotation N.toForm outer

theorem geometry (outer : N.Dart) :
    Geometry (native rotation d cyclic arity tri five six sphere minimum degrees N outer) :=
  NativeTriangularRealization.geometry N.toForm outer

theorem strict_darts : Nat.card N.Dart < Nat.card G.Dart :=
  N.size_le.trans_lt (O).strict_darts

theorem reconstruct (outer : N.Dart)
    (C : (rotationPrimalGraph
      (native rotation d cyclic arity tri five six sphere minimum degrees N outer)).Coloring
      (Fin 4)) :
    G.Colorable 4 := by
  let palette : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
  let source := rotationPrimalGraph
    (native rotation d cyclic arity tri five six sphere minimum degrees N outer)
  let colour := source.recolorOfEmbedding palette.symm.toEmbedding C
  have field := NativeTriangularRealization.graph_colouring N.toForm outer colour
  obtain ⟨Q,_⟩ := NativeDigonNormalization.reconstruct
    (Source rotation d cyclic arity tri five six sphere minimum degrees)
    (carrier rotation d cyclic arity tri five six sphere minimum degrees)
    (SingleClusterFacialNormalization.label cluster) N.toForm
    (fun a b same => (planar_and_faithful rotation d cyclic arity tri
      five six sphere minimum degrees).2 a b |>.mpr same) _ field
  exact colourable_of_source rotation d cyclic arity tri five six sphere minimum degrees Q

end
end FourColor.SingleSixAdjacentFanNormalization
