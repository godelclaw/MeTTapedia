import MettapediaFourColor.NativeParallelCapGeometry
import MettapediaFourColor.NativeTriangularMinimum

/-!
# Source triangular incidences give exact degrees on both parallel caps

Only selected source triangles contribute normalized vertex incidences.
Complementary selections partition each original native star. In particular,
minimum degree two on one normalized cap bounds the seam degree of the other.
-/
namespace FourColor.NativeParallelCapTriangles

open SimpleGraph Equiv Equiv.Perm Hypermap Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere NativeParallelCutSides NativeParallelCapGeometry ReferenceRotationRealization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E)

def triangles (side : OrbitFace R → Prop) (v : V) : Finset R.D :=
  Finset.univ.filter (fun x => side (dartOrbitFace R x) ∧ R.vertOf x = v)

@[simp] theorem mem_triangles (side : OrbitFace R → Prop) (v : V) (x : R.D) :
    x ∈ triangles R side v ↔ side (dartOrbitFace R x) ∧ R.vertOf x = v := by
  simp only [triangles,Finset.mem_filter,Finset.mem_univ,true_and]

theorem complementary_count (side : OrbitFace R → Prop) (v : V) :
    (triangles R side v).card + (triangles R (fun f => ¬ side f) v).card = degree R v := by
  have apart : Disjoint (triangles R side v) (triangles R (fun f => ¬ side f) v) := by
    apply Finset.disjoint_left.mpr
    intro x first second
    exact ((mem_triangles R (fun f => ¬ side f) v x).mp second).1
      ((mem_triangles R side v x).mp first).1
  have union : triangles R side v ∪ triangles R (fun f => ¬ side f) v = R.dartsAt v := by
    ext x
    simp only [Finset.mem_union,mem_triangles,RotationSystem.dartsAt,Finset.mem_filter,
      Finset.mem_univ,true_and]
    tauto
  rw [← Finset.card_union_of_disjoint apart,union]
  rfl

variable (a b : R.D) (geometry : Geometry R) (side : OrbitFace R → Prop)
  (separates : NativeFaceSideRotation.Cut R side (cut R a b))
  (different : R.edgeOf a ≠ R.edgeOf b)

local notation "raw" => NativeParallelCapGeometry.raw R a b side separates
local notation "f" => NativeFaceSideRotation.facial R side
local notation "s" => NativeFaceShores.left R (boundary R a) side

include geometry separates different in
theorem three_iff (x : NativeFaceSideRotation.Dart R side) :
    (f) ((f) ((f) x)) = x ↔ side (dartOrbitFace R x.val) := by
  constructor
  · intro three
    by_contra outside
    have two := NativeFaceSideTwo.opposite_two R side (cut R a b) separates geometry
      (Finset.card_pair different) x outside
    rw [two] at three
    exact NativeFaceSideRotation.face_ne R side x three
  · exact NativeFaceSideRotation.true_period R side geometry x

include geometry separates different in
theorem labelled_count (v : V) :
    Nat.card {x : NativeFaceSideRotation.Dart R side //
      (f) ((f) ((f) x)) = x ∧ R.vertOf x.val = v} = (triangles R side v).card := by
  rw [Nat.card_eq_fintype_card]
  calc
    _ = (Finset.univ.filter (fun x : NativeFaceSideRotation.Dart R side =>
        (f) ((f) ((f) x)) = x ∧ R.vertOf x.val = v)).card :=
      Fintype.card_of_subtype _ (fun _ => by simp)
    _ = _ := by
      apply Finset.card_bij (fun x _ => x.val)
      · intro x member
        obtain ⟨period,label⟩ := (Finset.mem_filter.mp member).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (three_iff R a b geometry side separates different x).mp period,label⟩
      · intro x _ y _ same
        exact Subtype.ext same
      · intro x member
        obtain ⟨inside,label⟩ := (Finset.mem_filter.mp member).2
        let y : NativeFaceSideRotation.Dart R side := ⟨x,Or.inl inside⟩
        exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (three_iff R a b geometry side separates different y).mpr inside,label⟩,rfl⟩

variable (F : NativeParallelCapGeometry.Form R a b side separates)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq

def rawLabels : Orbit F.map.node ≃ NativeFaceSideRotation.Vertex R side :=
  NativeRotationFacialNormalization.labels (raw) F
    (NativeParallelCapGeometry.cyclic R a b geometry side separates)

def labels (v : Orbit F.map.node) : V := (rawLabels R a b geometry side separates F v).val

theorem labels_injective : Function.Injective (labels R a b geometry side separates F) :=
  Subtype.val_injective.comp (rawLabels R a b geometry side separates F).injective

include different in
theorem degree_count (outer : F.Dart) (v : Orbit F.map.node) :
    degree (NativeTriangularRealization.rotation F.toForm outer) v =
      (triangles R side (labels R a b geometry side separates F v)).card := by
  obtain ⟨point,rfl⟩ := Quotient.exists_rep v
  have actual := NativeRotationFacialNormalization.degree_count (raw) F
    (NativeParallelCapGeometry.cyclic R a b geometry side separates) outer point
  let v := (NativeTriangularRealization.rotation F.toForm outer).vertOf point
  have equality (x : NativeFaceSideRotation.Dart R side) :
      (f) ((f) ((f) x)) = x ∧ (raw).vertOf x = rawLabels R a b geometry side separates F v ↔
      (f) ((f) ((f) x)) = x ∧ R.vertOf x.val = labels R a b geometry side separates F v :=
    and_congr Iff.rfl Subtype.ext_iff
  exact actual.trans ((Nat.card_congr (Equiv.subtypeEquivRight equality)).trans
    (labelled_count R a b geometry side separates different _))

include geometry different in
theorem minimum_triangles (outer : F.Dart) (v : V) (member : v ∈ s) :
    2 ≤ (triangles R side v).card := by
  obtain ⟨x,label,kept⟩ := NativeFaceSideShore.incident R (boundary R a) side
    (cut R a b) separates (boundary_incident R a b) v member
  let rawVertex : NativeFaceSideRotation.Vertex R side := ⟨v,⟨x,kept,label⟩⟩
  let vertex := (rawLabels R a b geometry side separates F).symm rawVertex
  have observed : labels R a b geometry side separates F vertex = v := by
    exact congrArg Subtype.val ((rawLabels R a b geometry side separates F).apply_symm_apply _)
  have low := NativeTriangularMinimum.minimum_two
    (NativeTriangularRealization.rotation F.toForm outer)
    (NativeTriangularRealization.geometry F.toForm outer) vertex
  rw [degree_count R a b geometry side separates different F outer vertex,observed] at low
  exact low

def core : Orbit F.map.node := (rawLabels R a b geometry side separates F).symm
  ((raw).vertOf (NativeParallelCapGeometry.outer R a b side separates))

def tip : Orbit F.map.node := (rawLabels R a b geometry side separates F).symm
  ((raw).vertOf ((raw).alpha (NativeParallelCapGeometry.outer R a b side separates)))

theorem label_core : labels R a b geometry side separates F
    (core R a b geometry side separates F) = R.vertOf a := by
  unfold labels core
  rw [Equiv.apply_symm_apply]
  rfl

theorem label_tip : labels R a b geometry side separates F
    (tip R a b geometry side separates F) = R.vertOf (R.alpha a) := by
  unfold labels tip
  rw [Equiv.apply_symm_apply]
  rfl

end
end FourColor.NativeParallelCapTriangles
