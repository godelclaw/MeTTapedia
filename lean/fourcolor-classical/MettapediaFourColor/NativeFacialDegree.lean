import MettapediaFourColor.NativeFacialNormalization
import MettapediaFourColor.NativeTriangularRealization

/-!
# Exact native degree from the original triangular faces

Faithful vertex labels identify the native star with its labelled dart
fibre. The facial normalizer identifies that fibre with precisely the
original triangular darts carrying the same label. All parallel edge
incidences remain counted.
-/
namespace FourColor.NativeFacialDegree

open Equiv Equiv.Perm Hypermap Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V D : Type} {G : SimpleGraph V} {H : Hypermap D} {label : D → V}
  (F : NativeFacialNormalization.Form G H label)
  (faithful : ∀ d e, H.CNode d e ↔ label d = label e)

local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq

include faithful in
theorem degree_count (outer point : F.Dart) :
    degree (NativeTriangularRealization.rotation F.toForm outer)
      ((NativeTriangularRealization.rotation F.toForm outer).vertOf point) =
      Nat.card {x : D // H.face (H.face (H.face x)) = x ∧
        label x = label (F.projection point)} := by
  let R := NativeTriangularRealization.rotation F.toForm outer
  have based (d : F.Dart) : R.vertOf d = R.vertOf point ↔
      label (F.projection d) = label (F.projection point) :=
    (NativeTriangularRealization.node_projection F.toForm outer d point).trans (faithful _ _)
  have star : degree R (R.vertOf point) =
      Nat.card {d : F.Dart // R.vertOf d = R.vertOf point} := by
    symm
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype
      (Finset.univ.filter fun d : F.Dart => R.vertOf d = R.vertOf point)
      (fun d => by simp)
  calc
    _ = Nat.card {d : F.Dart // R.vertOf d = R.vertOf point} := star
    _ = Nat.card {d : F.Dart // label (F.projection d) = label (F.projection point)} :=
      Nat.card_congr (Equiv.subtypeEquivRight based)
    _ = _ := NativeFacialNormalization.labelled_triangle_count G H label F _

end
end FourColor.NativeFacialDegree
