import MettapediaFourColor.NativeDigonNormalization
import MettapediaFourColor.ReferenceRotationGeometry
import MettapediaFourColor.EulerianDartGeometry

/-!
# A normalized triangular carrier is an actual spherical rotation system

The reference realization uses the same darts and the same edge pairing.
Its vertex rotation is the inverse native node permutation. Planarity and
connectedness give Euler's identity, while the proved facial cube gives
exact triangular faces. Parallel edges remain separate edge orbits.
-/
namespace FourColor.NativeTriangularRealization

open Equiv Equiv.Perm Hypermap
open Mettapedia.GraphTheory.FourColor
open ReferenceRotationRealization

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V D : Type} {G : SimpleGraph V} {H : Hypermap D} {label : D → V}
  (F : NativeDigonNormalization.Form G H label)

local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq

abbrev rotation (point : F.Dart) :=
  ReferenceRotationRealization.rotation F.map F.plain F.loopless point

theorem geometry (point : F.Dart) : EulerianSphere.Geometry (rotation F point) where
  connected := primal_connected F.map F.plain F.loopless point F.connected
  cyclic := vertex_rotation_cyclic F.map F.plain F.loopless point
  euler := euler F.map F.plain F.loopless point F.planar F.connected
  triangles := EulerianDartGeometry.triangles_of_cube (rotation F point) (by
    intro d
    rw [show (rotation F point).phi = F.map.face from
      phi_eq_face F.map F.plain F.loopless point]
    exact F.triangles d)

theorem edge_projection (point : F.Dart) (d : F.Dart) :
    F.projection ((rotation F point).alpha d) = H.edge (F.projection d) :=
  F.edge_preserved d

theorem node_projection (point : F.Dart) (d e : F.Dart) :
    (rotation F point).vertOf d = (rotation F point).vertOf e ↔
      H.CNode (F.projection d) (F.projection e) :=
  (orbitMk_eq_iff F.map.node d e).trans (F.node_preserved d e)

theorem dart_count (point : F.Dart) :
    Nat.card (rotation F point).D ≤ Nat.card D := F.size_le

theorem graph_colouring (point : F.Dart)
    (C : (GoertzelV24FaceDualConnectedness.rotationPrimalGraph
      (rotation F point)).Coloring Color) :
    F.map.GraphColoring (fun d => C ((rotation F point).vertOf d)) where
  edge d := (C.valid ⟨d,rfl,rfl⟩).symm
  node d := congrArg C (orbitMk_node F.map d)

end
end FourColor.NativeTriangularRealization
