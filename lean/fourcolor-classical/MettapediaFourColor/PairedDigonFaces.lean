import MettapediaFourColor.PairedDartDeletion

/-!
# Exact face cycles after deleting a redundant digon edge

The surviving digon dart replaces the deleted dart on the neighbouring face.
A single transposition supplies an injective correspondence commuting with
the old facial permutation. It preserves the lengths of all remaining faces,
including a neighbouring digon. Actual edge and colouring observations still
use the original-dart projection from `PairedDartDeletion`.
-/
namespace FourColor.PairedDigonFaces

open Equiv Equiv.Perm Hypermap PairedDartDeletion

noncomputable section
attribute [local instance] Classical.propDecidable

variable {D : Type*} [Finite D] [DecidableEq D]
  (H : Hypermap D) (plain : H.Plain) (a : D)

omit [Finite D] in
theorem node_step (d : Dart H plain a)
    (first : H.node (value H plain a d) ≠ a)
    (second : H.node (value H plain a d) ≠ H.edge a) :
    value H plain a ((reduced H plain a).node d) = H.node (value H plain a d) := by
  have inner : ((skip H.node a) d.val).val = H.node d.val.val := skip_val_of_ne first
  have outer : (skip H.node a) d.val ≠ opposite H plain a := by
    intro same
    exact second (inner.symm.trans (congrArg Subtype.val same))
  exact (congrArg Subtype.val (skip_val_of_ne outer)).trans inner

omit [Finite D] in
theorem node_skip_first (d : Dart H plain a)
    (hits : H.node (value H plain a d) = a) (after : H.node a ≠ H.edge a) :
    value H plain a ((reduced H plain a).node d) = H.node a := by
  have inner : ((skip H.node a) d.val).val = H.node a := skip_val_of_eq hits
  have outer : (skip H.node a) d.val ≠ opposite H plain a := by
    intro same
    exact after (inner.symm.trans (congrArg Subtype.val same))
  exact (congrArg Subtype.val (skip_val_of_ne outer)).trans inner

omit [Finite D] in
theorem node_skip_second (d : Dart H plain a)
    (hits : H.node (value H plain a d) = H.edge a) (after : H.node (H.edge a) ≠ a) :
    value H plain a ((reduced H plain a).node d) = H.node (H.edge a) := by
  have first : H.node d.val.val ≠ a := hits ▸ plain.edge_ne a
  have inner : (skip H.node a) d.val = opposite H plain a :=
    Subtype.ext ((skip_val_of_ne first).trans hits)
  have outer : ((reduced H plain a).node d).val = (skip H.node a) (opposite H plain a) :=
    skip_val_of_eq inner
  exact (congrArg Subtype.val outer).trans (skip_val_of_ne after)

omit [Finite D] in
theorem face_of_node (d e : Dart H plain a)
    (equal : value H plain a ((reduced H plain a).node e) = H.edge (value H plain a d)) :
    value H plain a ((reduced H plain a).face d) = value H plain a e := by
  have same : (reduced H plain a).node e = (reduced H plain a).edge d :=
    value_injective H plain a (equal.trans (edge_value H plain a d).symm)
  exact congrArg (value H plain a)
    ((reduced H plain a).node.injective
      (((plain_reduced H plain a).node_face d).trans same.symm))

theorem loopless (old : H.Loopless) : (reduced H plain a).Loopless := by
  intro d same
  have original := (node_iff H plain a _ _).mp same
  rw [edge_value] at original
  exact old (value H plain a d) original

omit [Finite D] [DecidableEq D] in
include plain in
theorem face_ne (old : H.Loopless) (d : D) : H.face d ≠ d := by
  intro same
  have step := plain.node_face d
  rw [same] at step
  exact old d ⟨1,by simpa only [zpow_one] using step⟩

variable (returns : H.face (H.face a) = a)
  (distinct : H.face a ≠ a) (other_edge : H.face a ≠ H.edge a)

omit [Finite D] [DecidableEq D] in
include returns other_edge in
theorem neighbour_first : H.face (H.edge a) ≠ a := by
  intro same
  exact other_edge ((H.face.injective (same.trans returns.symm)).symm)

omit [Finite D] [DecidableEq D] in
include plain in
theorem neighbour_second (old : H.Loopless) : H.face (H.edge a) ≠ H.edge a := by
  intro same
  have step := plain.node_face (H.edge a)
  rw [same] at step
  exact old (H.edge a) ⟨1,by simpa only [zpow_one] using step⟩

omit [Finite D] in
include returns distinct other_edge in
theorem face_value (old : H.Loopless) (d : Dart H plain a) :
    value H plain a ((reduced H plain a).face d) =
      if H.face (value H plain a d) = a then H.face (H.edge a)
      else if H.face (value H plain a d) = H.edge a then H.face a
      else H.face (value H plain a d) := by
  have edge_kept := kept H plain a ((reduced H plain a).edge d)
  rw [edge_value] at edge_kept
  split_ifs with first second
  · have same : value H plain a d = H.face a := H.face.injective (first.trans returns.symm)
    let e := retain H plain a (H.face (H.edge a))
      (neighbour_first H a returns other_edge) (neighbour_second H plain a old)
    apply face_of_node H plain a d e
    have step : H.node (value H plain a e) = a := by
      change H.node (H.face (H.edge a)) = a
      rw [plain.node_face,plain.edge_edge]
    have after : H.node a = H.edge (value H plain a d) := by
      have h := plain.node_face (H.face a)
      simpa only [returns,same] using h
    exact (node_skip_first H plain a e step (after ▸ edge_kept.2)).trans after
  · let e := retain H plain a (H.face a) distinct other_edge
    apply face_of_node H plain a d e
    have step : H.node (value H plain a e) = H.edge a := plain.node_face a
    have after : H.node (H.edge a) = H.edge (value H plain a d) := by
      simpa only [second] using plain.node_face (value H plain a d)
    exact (node_skip_second H plain a e step (after ▸ edge_kept.1)).trans after
  · let e := retain H plain a (H.face (value H plain a d)) first second
    apply face_of_node H plain a d e
    have step : H.node (value H plain a e) = H.edge (value H plain a d) := plain.node_face _
    exact (node_step H plain a e (step ▸ edge_kept.1) (step ▸ edge_kept.2)).trans step

def faceImage (d : Dart H plain a) : D :=
  swap (H.face a) (H.edge a) (value H plain a d)

omit [Finite D] in
theorem faceImage_injective : Function.Injective (faceImage H plain a) :=
  (swap (H.face a) (H.edge a)).injective.comp (value_injective H plain a)

omit [Finite D] in
include returns distinct other_edge in
theorem faceImage_step (old : H.Loopless) (d : Dart H plain a) :
    faceImage H plain a ((reduced H plain a).face d) = H.face (faceImage H plain a d) := by
  unfold faceImage
  rw [face_value H plain a returns distinct other_edge old d]
  split_ifs with first second
  · have same : value H plain a d = H.face a := H.face.injective (first.trans returns.symm)
    have c_ne_b : H.face (H.edge a) ≠ H.face a :=
      fun eq => plain.edge_ne a (H.face.injective eq)
    rw [same,swap_apply_left,
      swap_apply_of_ne_of_ne c_ne_b (neighbour_second H plain a old)]
  · have x_ne_b : value H plain a d ≠ H.face a := by
      intro same
      exact first (by rw [same,returns])
    rw [swap_apply_left,swap_apply_of_ne_of_ne x_ne_b (kept H plain a d).2,second]
  · have x_ne_b : value H plain a d ≠ H.face a := by
      intro same
      exact first (by rw [same,returns])
    have f_ne_b : H.face (value H plain a d) ≠ H.face a :=
      fun eq => (kept H plain a d).1 (H.face.injective eq)
    rw [swap_apply_of_ne_of_ne f_ne_b second,
      swap_apply_of_ne_of_ne x_ne_b (kept H plain a d).2]

omit [Finite D] in
include distinct in
theorem faceImage_surjective (y : D) (first : y ≠ a) (second : y ≠ H.face a) :
    ∃ d : Dart H plain a, faceImage H plain a d = y := by
  let p := swap (H.face a) (H.edge a)
  have fixed : p a = a := swap_apply_of_ne_of_ne distinct.symm (plain.edge_ne a).symm
  have xa : p y ≠ a := fun same => first (p.injective (same.trans fixed.symm))
  have xe : p y ≠ H.edge a := by
    intro same
    exact second (p.injective (same.trans (swap_apply_left _ _).symm))
  refine ⟨retain H plain a (p y) xa xe,?_⟩
  exact swap_apply_self _ _ y

omit [Finite D] in
include returns distinct other_edge in
theorem faceImage_pow (old : H.Loopless) (k : ℕ) (d : Dart H plain a) :
    faceImage H plain a (((reduced H plain a).face ^ k) d) =
      (H.face ^ k) (faceImage H plain a d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Perm.mul_apply,faceImage_step H plain a returns distinct other_edge old,
      ih,pow_succ',Perm.mul_apply]

omit [Finite D] in
include returns distinct other_edge in
theorem face_period_iff (old : H.Loopless) (k : ℕ) (d : Dart H plain a) :
    ((reduced H plain a).face ^ k) d = d ↔
      (H.face ^ k) (faceImage H plain a d) = faceImage H plain a d := by
  rw [← faceImage_pow H plain a returns distinct other_edge old]
  exact (faceImage_injective H plain a).eq_iff.symm

def TwoOrThree : Prop := ∀ d : D,
  H.face (H.face d) = d ∨ H.face (H.face (H.face d)) = d

omit [Finite D] in
include returns distinct other_edge in
theorem two_or_three (old : H.Loopless) (short : TwoOrThree H) :
    TwoOrThree (reduced H plain a) := by
  intro d
  rcases short (faceImage H plain a d) with two | three
  · left
    have h := (face_period_iff H plain a returns distinct other_edge old 2 d).mpr
      (by simpa only [pow_two,Perm.mul_apply] using two)
    simpa only [pow_two,Perm.mul_apply] using h
  · right
    have h := (face_period_iff H plain a returns distinct other_edge old 3 d).mpr
      (by simpa only [pow_succ,pow_two,pow_one,pow_zero,Perm.one_apply,Perm.mul_apply] using three)
    simpa only [pow_succ,pow_two,pow_one,pow_zero,Perm.one_apply,Perm.mul_apply] using h

end
end FourColor.PairedDigonFaces
