import MettapediaFourColor.TwoTipPinchedCone

/-!
# Both physical diagonal caps are instances of one filling operation

The whole output graph, including every retained vertex and edge, is
identified with the already admitted cap. Complete witnesses transport
through this isomorphism. The same structural operation supplies both
diagonal alternatives; the finite interpretation checks concern geometry,
not colouring tables.
-/
namespace FourColor.TwoTipPinchedFilling

open SimpleGraph Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
open TwoTipPinchedCone

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

abbrev map (b : Bool) := QuadrilateralHoleFilling.filled rotation.toRotationSystem
  (chosen b) geometry (four b) (simple b)
abbrev Vertex (b : Bool) := QuadrilateralHoleFilling.Vertex rotation.toRotationSystem
  (chosen b) geometry (four b) (simple b)
abbrev project (b : Bool) := QuadrilateralHoleFilling.project rotation.toRotationSystem
  (chosen b) geometry (four b) (simple b)

theorem kept (b : Bool) (v : Vertex b) : v.val ≠ none := by
  have away := QuadrilateralHoleFilling.retained rotation.toRotationSystem
    (chosen b) geometry (four b) (simple b) v
  change v.val ≠ (chosen b).fst at away
  rwa [chosen_at] at away

def label (b : Bool) (v : Vertex b) : W := v.val.getD (TwoTipPinchedDisk.ports 0)

theorem labelled (b : Bool) (v : Vertex b) : some (label b v) = v.val := by
  cases h : v.val with
  | none => exact ((kept b v) h).elim
  | some w => simp only [label,h,Option.getD_some]

theorem project_some (b : Bool) (v : W) : (project b (some v)).val = some v := by
  apply QuadrilateralHoleFilling.project_value
  change some v ≠ (chosen b).fst
  rw [chosen_at]
  simp

def iso (b : Bool) : rotationPrimalGraph (map b) ≃g TwoTipPinchedCaps.graph b where
  toEquiv := {
    toFun := label b
    invFun := fun v => project b (some v)
    left_inv := fun v => Subtype.ext ((project_some b (label b v)).trans (labelled b v))
    right_inv := by
      intro v
      change (project b (some v)).val.getD _ = v
      rw [project_some]
      rfl }
  map_rel_iff' := by
    intro u v
    have relation := QuadrilateralHoleFilling.adjacency rotation.toRotationSystem
      (chosen b) geometry (four b) (simple b) u v
    rw [← labelled b u,← labelled b v] at relation
    exact (model_edges b (label b u) (label b v)).trans relation.symm

theorem sphere (b : Bool) : EulerianSphere.Geometry (map b) :=
  QuadrilateralHoleFilling.sphere rotation.toRotationSystem (chosen b) geometry (four b) (simple b)

theorem darts (b : Bool) : Nat.card (map b).D = 72 := by
  have count := QuadrilateralHoleFilling.dart_count rotation.toRotationSystem
    (chosen b) geometry (four b) (simple b)
  change Fintype.card (map b).D + 6 = Fintype.card graph.Dart at count
  rw [TwoTipPinchedCone.darts] at count
  rw [Nat.card_eq_fintype_card]
  omega

def transport (b : Bool) (colour : (TwoTipPinchedCaps.graph b).Coloring Color) :
    (rotationPrimalGraph (map b)).Coloring Color :=
  .mk (fun v => colour (iso b v)) (fun edge => colour.valid ((iso b).map_rel_iff.mpr edge))

def shoreColour (b : Bool) (colour : (rotationPrimalGraph (map b)).Coloring Color) :
    (TwoTipPinchedControl.graph.induce
      (TwoTipPinchedControl.left : Set TwoTipPinchedControl.V)).Coloring Color := by
  refine .mk (fun v => colour (project b (some v))) ?_
  intro u v edge
  apply colour.valid
  apply (QuadrilateralHoleFilling.adjacency rotation.toRotationSystem
    (chosen b) geometry (four b) (simple b) _ _).mpr
  rw [project_some,project_some]
  left
  rw [EulerianSimpleColouring.primal]
  exact (TwoTipPinchedCone.shore_edges u v).mp edge

end
end FourColor.TwoTipPinchedFilling
