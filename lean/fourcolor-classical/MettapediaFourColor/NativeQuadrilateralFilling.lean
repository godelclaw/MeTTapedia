import MettapediaFourColor.NativeDiskConeCount
import MettapediaFourColor.QuadrilateralHoleFilling

/-!
# Actual spherical diagonal fillings supplied from quadrilateral disks

Cone the actual outer boundary, flip any one of its four spokes and
delete the artificial apex. The final sphere has just two more actual
darts than the input disk. Its complete colourings transport to the
whole original disk. Restricted degree and parity admission is a separate
obligation; it is not inferred from the existence of this filling.
-/
namespace FourColor.NativeQuadrilateralFilling

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open TriangularDiskDouble EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (disk : DiskGeometry R) (simple : NativeSimpleCore.Simple R)
  (four : (orbitFaceDarts R (outer R)).card = 4)

local instance : Fintype (NativeDiskCone.Vertex R) :=
  FinsetCoe.fintype (NativeDiskCone.vertices R)

include disk four in
theorem large : 3 ≤ Fintype.card V := by
  have injective : Set.InjOn R.vertOf (orbitFaceDarts R (outer R) : Set R.D) := by
    intro a ha b hb same
    exact congrArg Subtype.val (@disk.outer_simple
      ⟨a,(mem_orbitFaceDarts_iff _ _ _).mp ha⟩
      ⟨b,(mem_orbitFaceDarts_iff _ _ _).mp hb⟩ same)
  have count := Finset.card_le_univ ((orbitFaceDarts R (outer R)).image R.vertOf)
  rw [Finset.card_image_of_injOn injective,four] at count
  omega

abbrev coneData := NativeDiskCone.data R disk simple (large R disk four)
abbrev cone := (coneData R disk simple four).toRotationSystem

def spoke (d : OuterDart R) : (NativeDiskCone.graph R).Dart :=
  ⟨(NativeDiskCone.apex R,NativeDiskCone.old R (R.vertOf d.val)),
    (NativeDiskCone.apex_adj R _).mpr ⟨d.val,d.property,rfl⟩⟩

theorem at_apex (d : OuterDart R) :
    (cone R disk simple four).vertOf (spoke R d) = NativeDiskCone.apex R := rfl

theorem cone_geometry : Geometry (cone R disk simple four) :=
  EulerianSphere.ofSimple (coneData R disk simple four)
    (NativeDiskCone.sphere R disk simple (large R disk four))

include disk simple four in
theorem cone_four (d : OuterDart R) :
    degree (cone R disk simple four) ((cone R disk simple four).vertOf (spoke R d)) = 4 := by
  rw [EulerianSimpleColouring.degree]
  exact ((NativeDiskCone.graph R).degree_instance_independent _ _ _).trans
    ((NativeDiskCone.apex_degree R disk).trans four)

theorem cone_simple (d : OuterDart R) :
    TriangularFlip.SimpleAt (cone R disk simple four)
      ((cone R disk simple four).vertOf (spoke R d)) := by
  intro a b first second same
  apply SimpleGraph.Dart.ext
  exact Prod.ext (first.trans second.symm) same

abbrev map (d : OuterDart R) := QuadrilateralHoleFilling.filled
  (cone R disk simple four) (spoke R d) (cone_geometry R disk simple four)
    (cone_four R disk simple four d) (cone_simple R disk simple four d)

abbrev Vertex (d : OuterDart R) := QuadrilateralHoleFilling.Vertex
  (cone R disk simple four) (spoke R d) (cone_geometry R disk simple four)
    (cone_four R disk simple four d) (cone_simple R disk simple four d)

abbrev project (d : OuterDart R) := QuadrilateralHoleFilling.project
  (cone R disk simple four) (spoke R d) (cone_geometry R disk simple four)
    (cone_four R disk simple four d) (cone_simple R disk simple four d)

theorem sphere (d : OuterDart R) : Geometry (map R disk simple four d) :=
  QuadrilateralHoleFilling.sphere (cone R disk simple four) (spoke R d)
    (cone_geometry R disk simple four) (cone_four R disk simple four d)
      (cone_simple R disk simple four d)

theorem darts (d : OuterDart R) :
    Nat.card (map R disk simple four d).D = Nat.card R.D + 2 := by
  have removed := QuadrilateralHoleFilling.dart_count (cone R disk simple four) (spoke R d)
    (cone_geometry R disk simple four) (cone_four R disk simple four d)
      (cone_simple R disk simple four d)
  have added := NativeDiskCone.darts R disk simple (large R disk four)
  rw [four] at added
  change Fintype.card (map R disk simple four d).D + 6 =
    Fintype.card (NativeDiskCone.graph R).Dart at removed
  simp only [Nat.card_eq_fintype_card]
  omega

theorem project_old (d : OuterDart R) (v : V) :
    (project R disk simple four d (NativeDiskCone.old R v)).val = NativeDiskCone.old R v := by
  apply QuadrilateralHoleFilling.project_value
  exact NativeDiskCone.old_ne_apex R v

def retainedColouring {Palette : Type*} (d : OuterDart R)
    (colour : (rotationPrimalGraph (map R disk simple four d)).Coloring Palette) :
    (rotationPrimalGraph R).Coloring Palette := by
  let oldColour := QuadrilateralHoleFilling.retainedColouring
    (cone R disk simple four) (spoke R d) (cone_geometry R disk simple four)
      (cone_four R disk simple four d) (cone_simple R disk simple four d) colour
  refine .mk (fun v => oldColour ⟨NativeDiskCone.old R v,NativeDiskCone.old_ne_apex R v⟩) ?_
  intro u v edge
  apply oldColour.valid
  change (rotationPrimalGraph (cone R disk simple four)).Adj
    (NativeDiskCone.old R u) (NativeDiskCone.old R v)
  rw [EulerianSimpleColouring.primal]
  exact (NativeDiskCone.old_adj R u v).mpr edge

end
end FourColor.NativeQuadrilateralFilling
