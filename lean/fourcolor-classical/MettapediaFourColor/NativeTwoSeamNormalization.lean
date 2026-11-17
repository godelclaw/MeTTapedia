import MettapediaFourColor.NativeRotationFacialNormalization
import MettapediaFourColor.NativeTwoSeamTriangleCounts

/-!
# Actual triangular normalization of the two native shores

The face cut supplies the raw shore geometry. Its two/three facial periods
admit the existing faithful normalizer. Exact original triangular incidence
counts determine the output degrees, and complete colourings transport
through the same labelled graph in both directions.
-/
namespace FourColor.NativeTwoSeamNormalization

open SimpleGraph Equiv Equiv.Perm Hypermap Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere EulerianFourStar ReferenceRotationRealization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (four : EulerianSphere.degree R (R.vertOf d) = 4)
  (repeated : neighbour R d 0 = neighbour R d 2)
  (side : OrbitFace R → Prop) (separates : NativeRepeatedCoreSplit.Cut R d side)

local notation "s" => NativeFaceShores.left R (NativeRepeatedCoreSplit.boundary R d) side
local notation "t" => NativeFaceShores.right R (NativeRepeatedCoreSplit.boundary R d) side

def rawOuter : NativeInducedShore.Dart R s :=
  ⟨d,NativeTwoSeamCapFaces.cut_kept R d repeated side d (by
    change R.edgeOf (spoke R d 0) ∈ NativeRepeatedCoreSplit.cut R d
    simp [NativeRepeatedCoreSplit.cut])⟩

abbrev raw := NativeInducedShore.rotation R s (rawOuter R d repeated side)
abbrev Form := NativeRotationFacialNormalization.Form (raw R d repeated side)

include geometry in
theorem raw_cyclic : VertexRotationCyclic (raw R d repeated side) :=
  EulerianDartDeletion.cyclic R (NativeInducedShore.keep R s) (NativeInducedShore.closed R s)
    geometry (rawOuter R d repeated side)

include geometry four repeated separates in
theorem shore_split : CliqueSeparatorColouring.Split (rotationPrimalGraph R) Finset.univ s t := by
  have small : (NativeRepeatedCoreSplit.boundary R d).card ≤ 3 := by
    have bound := Finset.card_insert_le (R.vertOf d) ({neighbour R d 0} : Finset V)
    rw [Finset.card_singleton] at bound
    exact bound.trans (by decide)
  have first := NativeRepeatedCoreSplit.rim_one_off R d geometry four
  have second := NativeRepeatedCoreSplit.rim_three_off R d geometry four repeated
  rcases NativeRepeatedCoreSplit.rim_sides R d geometry four side separates with forward | backward
  · exact NativeFaceShores.proper_split R geometry (NativeRepeatedCoreSplit.boundary R d)
      (NativeRepeatedCoreSplit.cut R d) side (NativeRepeatedCoreSplit.endpoints R d repeated)
      separates (NativeRepeatedCoreSplit.boundary_clique R d) small _ _ first second
      forward.1 forward.2
  · exact NativeFaceShores.proper_split R geometry (NativeRepeatedCoreSplit.boundary R d)
      (NativeRepeatedCoreSplit.cut R d) side (NativeRepeatedCoreSplit.endpoints R d repeated)
      separates (NativeRepeatedCoreSplit.boundary_clique R d) small _ _ second first
      backward.1 backward.2

include geometry four repeated separates in
theorem normalize : (rotationPrimalGraph (raw R d repeated side)).Colorable 4 ∨
    Nonempty (Form R d repeated side) := by
  have split := shore_split R d geometry four repeated side separates
  have shared := NativeFaceShores.intersection R geometry (NativeRepeatedCoreSplit.boundary R d)
    (NativeRepeatedCoreSplit.cut R d) side (NativeRepeatedCoreSplit.endpoints R d repeated)
    separates
  have connected := NativeTwoSeamShores.connected R d geometry s t split shared
  have euler := NativeTwoSeamShores.euler R d geometry s t split shared
  apply NativeRotationFacialNormalization.normalize (raw R d repeated side)
    (InducedSphericalRotation.vertex_surjective _ connected) connected
    (raw_cyclic R d geometry repeated side) euler
  intro x
  change (NativeTwoSeamFaces.facial R d side)
      ((NativeTwoSeamFaces.facial R d side) x) = x ∨
    (NativeTwoSeamFaces.facial R d side) ((NativeTwoSeamFaces.facial R d side)
      ((NativeTwoSeamFaces.facial R d side) x)) = x
  exact NativeTwoSeamCapFaces.two_or_three R d geometry four repeated side separates x

variable (F : Form R d repeated side)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq

abbrev normalized (outer : F.Dart) := NativeTriangularRealization.rotation F.toForm outer

def rawLabels : Orbit F.map.node ≃ NativeInducedShore.Vertex R s :=
  NativeRotationFacialNormalization.labels (raw R d repeated side) F
    (raw_cyclic R d geometry repeated side)

def labels (v : Orbit F.map.node) : V := (rawLabels R d geometry repeated side F v).val

theorem labels_injective : Function.Injective (labels R d geometry repeated side F) :=
  Subtype.val_injective.comp (rawLabels R d geometry repeated side F).injective

theorem raw_member (v : NativeInducedShore.Vertex R s) : v.val ∈ s := by
  obtain ⟨x,kept,source⟩ := v.property
  exact source ▸ kept.1

theorem label_member (v : Orbit F.map.node) : labels R d geometry repeated side F v ∈ s :=
  raw_member R d side (rawLabels R d geometry repeated side F v)

def core : Orbit F.map.node := (rawLabels R d geometry repeated side F).symm
  ((raw R d repeated side).vertOf ((raw R d repeated side).alpha (rawOuter R d repeated side)))

def hub : Orbit F.map.node := (rawLabels R d geometry repeated side F).symm
  ((raw R d repeated side).vertOf (rawOuter R d repeated side))

theorem label_core : labels R d geometry repeated side F (core R d geometry repeated side F) =
    neighbour R d 0 := by
  unfold labels core
  rw [Equiv.apply_symm_apply]
  rfl

theorem label_hub : labels R d geometry repeated side F (hub R d geometry repeated side F) =
    R.vertOf d := by
  unfold labels hub
  rw [Equiv.apply_symm_apply]
  rfl

theorem raw_adjacency (u v : NativeInducedShore.Vertex R s) :
    (rotationPrimalGraph (raw R d repeated side)).Adj u v ↔
      (rotationPrimalGraph R).Adj u.val v.val := by
  constructor
  · rintro ⟨x,source,target⟩
    exact ⟨x.val,congrArg Subtype.val source,congrArg Subtype.val target⟩
  · rintro ⟨x,source,target⟩
    exact ⟨⟨x,⟨source ▸ raw_member R d side u,target ▸ raw_member R d side v⟩⟩,
      Subtype.ext source,Subtype.ext target⟩

theorem adjacency (outer : F.Dart) (u v : Orbit F.map.node) :
    (rotationPrimalGraph (normalized R d repeated side F outer)).Adj u v ↔
      (rotationPrimalGraph R).Adj (labels R d geometry repeated side F u)
        (labels R d geometry repeated side F v) :=
  (NativeRotationFacialNormalization.adjacency (raw R d repeated side) F
    (raw_cyclic R d geometry repeated side) outer u v).trans (raw_adjacency R d repeated side _ _)

include four separates in
theorem degree_count (outer : F.Dart) (v : Orbit F.map.node) :
    EulerianSphere.degree (normalized R d repeated side F outer) v =
      (NativeTwoSeamTriangleCounts.triangles R side
        (labels R d geometry repeated side F v)).card := by
  obtain ⟨point,rfl⟩ := Quotient.exists_rep v
  have actual := NativeRotationFacialNormalization.degree_count (raw R d repeated side) F
    (raw_cyclic R d geometry repeated side) outer point
  let v := (normalized R d repeated side F outer).vertOf point
  have equality (x : NativeInducedShore.Dart R s) :
      (NativeTwoSeamFaces.facial R d side) ((NativeTwoSeamFaces.facial R d side)
        ((NativeTwoSeamFaces.facial R d side) x)) = x ∧
          (raw R d repeated side).vertOf x = rawLabels R d geometry repeated side F v ↔
      (NativeTwoSeamFaces.facial R d side) ((NativeTwoSeamFaces.facial R d side)
        ((NativeTwoSeamFaces.facial R d side) x)) = x ∧
          R.vertOf x.val = labels R d geometry repeated side F v :=
    and_congr Iff.rfl Subtype.ext_iff
  exact actual.trans ((Nat.card_congr (Equiv.subtypeEquivRight equality)).trans
    (NativeTwoSeamTriangleCounts.labelled_count R d geometry four repeated side separates _))

include four separates in
theorem hub_two (outer : F.Dart) :
    EulerianSphere.degree (normalized R d repeated side F outer)
      (hub R d geometry repeated side F) = 2 := by
  rw [degree_count R d geometry four repeated side separates F outer,label_hub]
  exact NativeTwoSeamTriangleCounts.hub R d geometry four side separates

include four separates in
theorem degree_unchanged (outer : F.Dart) (v : Orbit F.map.node)
    (outside : labels R d geometry repeated side F v ∉ NativeRepeatedCoreSplit.boundary R d) :
    EulerianSphere.degree (normalized R d repeated side F outer) v =
      EulerianSphere.degree R (labels R d geometry repeated side F v) := by
  rw [degree_count R d geometry four repeated side separates F outer]
  exact NativeTwoSeamTriangleCounts.off_boundary R d geometry repeated side separates _
    (label_member R d geometry repeated side F v) outside

include geometry four separates in
theorem strict_darts (outer : F.Dart) :
    Nat.card (normalized R d repeated side F outer).D < Nat.card R.D := by
  have split := shore_split R d geometry four repeated side separates
  have shared := NativeFaceShores.intersection R geometry (NativeRepeatedCoreSplit.boundary R d)
    (NativeRepeatedCoreSplit.cut R d) side (NativeRepeatedCoreSplit.endpoints R d repeated)
    separates
  have strict := NativeTwoSeamShores.strict_darts R d geometry s t split shared
  have le := F.size_le
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at le
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact le.trans_lt strict

end
end FourColor.NativeTwoSeamNormalization
