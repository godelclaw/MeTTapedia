import MettapediaFourColor.PrescribedDigonNormalization

/-!
# Normalization with the original triangular faces retained

The actual edge projection and the facial correspondence are different
maps. A paired-edge suppression preserves all other face cycles through
an injective, label-preserving correspondence. At the triangular normal
form this correspondence covers exactly the original triangular darts.
It gives exact labelled incidence counts, rather than only degree bounds.
-/
namespace FourColor.NativeFacialNormalization

open Equiv Equiv.Perm Hypermap PairedDartDeletion PairedDigonFaces

noncomputable section
attribute [local instance] Classical.propDecidable

universe u v

structure Form {V : Type v} (G : SimpleGraph V) {D : Type u}
    (H : Hypermap D) (label : D → V) extends NativeDigonNormalization.Form G H label where
  faceProjection : Dart → D
  face_injective : Function.Injective faceProjection
  face_step : ∀ d, faceProjection (map.face d) = H.face (faceProjection d)
  face_label : ∀ d, label (faceProjection d) = label (projection d)
  face_onto_triangles : ∀ x, H.face (H.face (H.face x)) = x →
    ∃ d, faceProjection d = x

variable {V : Type v} {D : Type u} [Finite D] [DecidableEq D]
  (G : SimpleGraph V) (H : Hypermap D) (plain : H.Plain) (a : D) (label : D → V)
  (constant : ∀ d, label (H.node d) = label d)

omit [Finite D] in
include constant in
theorem faceImage_label (d : PairedDartDeletion.Dart H plain a) :
    label (faceImage H plain a d) = label (value H plain a d) := by
  have same : label (H.face a) = label (H.edge a) := by
    have source := constant (H.face a)
    rw [plain.node_face] at source
    exact source.symm
  unfold faceImage
  by_cases first : value H plain a d = H.face a
  · rw [first,swap_apply_left]
    exact same.symm
  · by_cases second : value H plain a d = H.edge a
    · rw [second,swap_apply_right]
      exact same
    · rw [swap_apply_of_ne_of_ne first second]

variable (onto : Function.Surjective label)
  (faithful : ∀ d e, H.CNode d e ↔ label d = label e)
  (edges : ∀ u v, G.Adj u v ↔ ∃ d, label d = u ∧ label (H.edge d) = v)
  (loopless : H.Loopless) (connected : H.Connected) (planar : H.Planar)
  (short : TwoOrThree H) (returns : H.face (H.face a) = a)
  (other_edge : H.face a ≠ H.edge a)

local notation "S" => reduced H plain a
local notation "newLabel" => (fun d => label (value H plain a d))

include constant loopless returns other_edge in
def prepend (F : Form G S newLabel) : Form G H label where
  toForm := PrescribedDigonNormalization.prepend G H plain a label F.toForm
  faceProjection d := faceImage H plain a (F.faceProjection d)
  face_injective := (faceImage_injective H plain a).comp F.face_injective
  face_step d := by
    exact (congrArg (faceImage H plain a) (F.face_step d)).trans
      (faceImage_step H plain a returns (face_ne H plain loopless a) other_edge loopless _)
  face_label d := (faceImage_label H plain a label constant _).trans (F.face_label d)
  face_onto_triangles x triangle := by
    have no_both (y : D) (two : H.face (H.face y) = y)
        (three : H.face (H.face (H.face y)) = y) : False := by
      rw [two] at three
      exact face_ne H plain loopless y three
    have first : x ≠ a := by
      intro same
      rw [same] at triangle
      exact no_both a returns triangle
    have second : x ≠ H.face a := by
      intro same
      rw [same] at triangle
      exact no_both (H.face a) (congrArg H.face returns) triangle
    obtain ⟨y,same⟩ := faceImage_surjective H plain a
      (face_ne H plain loopless a) x first second
    have old : (H.face ^ 3) (faceImage H plain a y) = faceImage H plain a y := by
      rw [same]
      simpa [pow_succ] using triangle
    have new := (face_period_iff H plain a returns (face_ne H plain loopless a)
      other_edge loopless 3 y).mpr old
    have newTriangle : (S).face ((S).face ((S).face y)) = y := by
      simpa [pow_succ] using new
    obtain ⟨d,value⟩ := F.face_onto_triangles y newTriangle
    exact ⟨d,(congrArg (faceImage H plain a) value).trans same⟩

omit [Finite D] [DecidableEq D] in
theorem normalize {D : Type u} [Finite D]
    (H : Hypermap D) (label : D → V)
    (constant : ∀ d, label (H.node d) = label d)
    (onto : Function.Surjective label)
    (faithful : ∀ d e, H.CNode d e ↔ label d = label e)
    (edges : ∀ u v, G.Adj u v ↔ ∃ d, label d = u ∧ label (H.edge d) = v)
    (plain : H.Plain) (old_loopless : H.Loopless) (connected : H.Connected)
    (planar : H.Planar) (short : TwoOrThree H) :
    Nonempty (G.Coloring Color) ∨ Nonempty (Form G H label) := by
  classical
  by_cases triangles : ∀ d, H.face (H.face (H.face d)) = d
  · right
    exact ⟨{
      toForm := {
        Dart := D, finite := inferInstance, decEq := inferInstance, map := H,
        projection := id, injective := Function.injective_id,
        edge_preserved := fun _ => rfl, node_preserved := fun _ _ => Iff.rfl,
        onto := onto, edges := edges, plain := plain, loopless := old_loopless,
        connected := connected, planar := planar, triangles := triangles, size_le := le_rfl },
      faceProjection := id, face_injective := Function.injective_id,
      face_step := fun _ => rfl, face_label := fun _ => rfl,
      face_onto_triangles := fun x _ => ⟨x,rfl⟩ }⟩
  · obtain ⟨a,not_three⟩ := not_forall.mp triangles
    have returns : H.face (H.face a) = a := (short a).resolve_right not_three
    have distinct : H.face a ≠ a := face_ne H plain old_loopless a
    by_cases edge_face : H.face a = H.edge a
    · exact Or.inl (LabelledDigonConnectivity.single_edge_colourable H plain a label
        returns edge_face G edges connected)
    · obtain ⟨b,first,second,source,target⟩ := digon_replacement H plain a label constant
        returns distinct edge_face
      let T := reduced H plain a
      let new_label (d : PairedDartDeletion.Dart H plain a) := label (value H plain a d)
      have new_constant := label_node H plain a label constant
      have new_onto := label_surjective H plain a label b first second source target onto
      have new_faithful := PairedDartDeletion.faithful H plain a label faithful
      have new_edges := realizes H plain a label b first second source target G edges
      have new_connected := LabelledDigonConnectivity.connected H plain a label constant
        b first second source target G edges onto
        (fun x y same => (faithful x y).mpr same) connected
      have strict : Nat.card (PairedDartDeletion.Dart H plain a) < Nat.card D := by
        have loss := PairedDartDeletion.dart_count H plain a
        omega
      rcases normalize T new_label new_constant new_onto new_faithful new_edges
          (plain_reduced H plain a) (PairedDigonFaces.loopless H plain a old_loopless)
          new_connected (PairedDartDeletion.planar H plain a planar)
          (two_or_three H plain a returns distinct edge_face old_loopless short) with
          solved | normalized
      · exact Or.inl solved
      · obtain ⟨F⟩ := normalized
        exact Or.inr ⟨prepend G H plain a label constant old_loopless returns edge_face F⟩
termination_by Nat.card D
decreasing_by exact strict

variable (F : Form G H label)

omit [Finite D] [DecidableEq D] in
theorem projected_triangle (d : F.Dart) :
    H.face (H.face (H.face (F.faceProjection d))) = F.faceProjection d := by
  rw [← F.face_step,← F.face_step,← F.face_step,F.triangles]

def labelledTriangleEquiv (v : V) :
    {d : F.Dart // label (F.projection d) = v} ≃
      {x : D // H.face (H.face (H.face x)) = x ∧ label x = v} :=
  Equiv.ofBijective (fun d => ⟨F.faceProjection d.val,
    projected_triangle G H label F d.val,(F.face_label d.val).trans d.property⟩) (by
    constructor
    · intro a b same
      exact Subtype.ext (F.face_injective (congrArg Subtype.val same))
    · intro x
      obtain ⟨d,same⟩ := F.face_onto_triangles x.val x.property.1
      have observed : label (F.projection d) = v :=
        (F.face_label d).symm.trans ((congrArg label same).trans x.property.2)
      exact ⟨⟨d,observed⟩,Subtype.ext same⟩)

omit [Finite D] [DecidableEq D] in
theorem labelled_triangle_count (v : V) :
    Nat.card {d : F.Dart // label (F.projection d) = v} =
      Nat.card {x : D // H.face (H.face (H.face x)) = x ∧ label x = v} :=
  Nat.card_congr (labelledTriangleEquiv G H label F v)

end
end FourColor.NativeFacialNormalization
