import MettapediaFourColor.NativeTriangularRealization

/-!
# Exact labels of normalized native vertices

Faithful original node labels and the normal form's node-orbit theorem
identify each actual native vertex with exactly one intended label. All
edge observations transport in both directions, yielding a graph
isomorphism. Actual parallel edge occurrences remain in the rotation.
-/
namespace FourColor.NativeNormalizedLabels

open Equiv Equiv.Perm Hypermap
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness ReferenceRotationRealization

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V D : Type} {G : SimpleGraph V} {H : Hypermap D} {label : D → V}
  (F : NativeDigonNormalization.Form G H label)
  (faithful : ∀ d e, H.CNode d e ↔ label d = label e)

local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq

def vertexLabel : Orbit F.map.node → V :=
  Quotient.lift (fun d => label (F.projection d))
    (fun d e same => (faithful _ _).mp ((F.node_preserved d e).mp same))

def vertices : Orbit F.map.node ≃ V := Equiv.ofBijective (vertexLabel F faithful) (by
  constructor
  · intro x y same
    induction x using Quotient.inductionOn with | h d =>
      induction y using Quotient.inductionOn with | h e =>
        apply Quotient.sound
        exact (F.node_preserved d e).mpr ((faithful _ _).mpr same)
  · intro v
    obtain ⟨d,same⟩ := F.onto v
    exact ⟨orbitMk F.map.node d,same⟩)

theorem vertex_value (outer d : F.Dart) :
    vertices F faithful ((NativeTriangularRealization.rotation F outer).vertOf d) =
      label (F.projection d) := rfl

theorem adjacency (outer : F.Dart) (u v : Orbit F.map.node) :
    (rotationPrimalGraph (NativeTriangularRealization.rotation F outer)).Adj u v ↔
      G.Adj (vertices F faithful u) (vertices F faithful v) := by
  constructor
  · rintro ⟨d,rfl,rfl⟩
    exact (F.edges _ _).mpr ⟨d,rfl,rfl⟩
  · intro edge
    obtain ⟨d,first,second⟩ := (F.edges _ _).mp edge
    refine ⟨d,?_,?_⟩
    · exact (vertices F faithful).injective first
    · exact (vertices F faithful).injective second

def graphIso (outer : F.Dart) :
    rotationPrimalGraph (NativeTriangularRealization.rotation F outer) ≃g G where
  toEquiv := vertices F faithful
  map_rel_iff' := (adjacency F faithful outer _ _).symm

end
end FourColor.NativeNormalizedLabels
