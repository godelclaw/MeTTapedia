import Mettapedia.GraphTheory.FourColor.L0FarPairCornerPotential
import Mettapedia.GraphTheory.FourColor.L0FarPairSeparation

/-! # Literal face observations at the three possible far-source returns

Source rotations, known reversals and one proposed return identify actual
facial orbits. No equality of faces is inferred from equal colour values.
The exact corner potential and girth reduce all returns to three pairs.
-/
namespace Mettapedia.GraphTheory.FourColor.L0FarPairReturnFaces

open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24FaceOrbitIncidence L0FarPairTrace L0FarPairSourcePatch
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem return36 {A : Type*} (f : Slot → A)
    (glue : ∀ d e, L0FarPairTrace.flip d=some e → f (rotate e)=f d)
    (front : f (rotate (port 6))=f (port 3))
    (back : f (rotate (port 3))=f (port 6)) :
    f (rotate (port 4))=f (port 5) ∧
    f (rotate (port 5))=f (port 4) := by
  refine ⟨?_,?_⟩
  · calc
      f (7,0)=f (6,2) := (glue (7,0) (6,1) (by decide)).symm
      _=f (8,2) := (glue (6,2) (8,1) (by decide)).symm
      _=f (9,1) := (glue (8,2) (9,0) (by decide)).symm
  · calc
      f (9,2)=f (10,1) := (glue (9,2) (10,0) (by decide)).symm
      _=f (1,0) := (back).symm
      _=f (0,0) := (glue (1,0) (0,2) (by decide)).symm
      _=f (7,2) := (glue (0,0) (7,1) (by decide)).symm

theorem return25 {A : Type*} (f : Slot → A)
    (glue : ∀ d e, L0FarPairTrace.flip d=some e → f (rotate e)=f d)
    (front : f (rotate (port 5))=f (port 2))
    (back : f (rotate (port 2))=f (port 5)) :
    f (rotate (port 4))=f (port 3) ∧
    f (rotate (port 3))=f (port 4) := by
  refine ⟨?_,?_⟩
  · calc
      f (7,0)=f (6,2) := (glue (7,0) (6,1) (by decide)).symm
      _=f (8,2) := (glue (6,2) (8,1) (by decide)).symm
      _=f (9,1) := (glue (8,2) (9,0) (by decide)).symm
      _=f (2,0) := (back).symm
      _=f (1,2) := (glue (2,0) (1,1) (by decide)).symm
  · calc
      f (1,0)=f (0,0) := (glue (1,0) (0,2) (by decide)).symm
      _=f (7,2) := (glue (0,0) (7,1) (by decide)).symm

theorem return16 {A : Type*} (f : Slot → A)
    (glue : ∀ d e, L0FarPairTrace.flip d=some e → f (rotate e)=f d)
    (front : f (rotate (port 6))=f (port 1))
    (back : f (rotate (port 1))=f (port 6)) :
    f (rotate (port 7))=f (port 8) ∧
    f (rotate (port 8))=f (port 0) ∧
    f (rotate (port 0))=f (port 7) := by
  refine ⟨?_,?_,?_⟩
  · calc
      f (10,0)=f (9,0) := (glue (10,0) (9,2) (by decide)).symm
      _=f (8,0) := (glue (9,0) (8,2) (by decide)).symm
  · calc
      f (8,1)=f (6,0) := (glue (8,1) (6,2) (by decide)).symm
      _=f (5,2) := (glue (6,0) (5,1) (by decide)).symm
  · calc
      f (5,0)=f (4,0) := (glue (5,0) (4,2) (by decide)).symm
      _=f (3,2) := (glue (4,0) (3,1) (by decide)).symm
      _=f (10,2) := (front).symm

noncomputable def portCoordinate : Fin 9 ≃ Realization.Unpaired (P := diagram) :=
  Equiv.ofBijective (fun p => ⟨coordinates (.inr p),boundary_flip p⟩) ⟨by
    intro a b same
    exact Sum.inr_injective (coordinates.injective (congrArg Subtype.val same)),by
    intro d
    obtain ⟨x,same⟩ := coordinates.surjective d.val
    cases x with
    | inl i =>
      have impossible := internal_flip i
      rw [same,d.property] at impossible
      contradiction
    | inr p => exact ⟨p,Subtype.ext same⟩⟩

def ReturnPair (p q : Fin 9) : Prop :=
  (p=1 ∧ q=6) ∨ (p=2 ∧ q=5) ∨ (p=3 ∧ q=6) ∨
  (q=1 ∧ p=6) ∨ (q=2 ∧ p=5) ∨ (q=3 ∧ p=6)

private theorem finite_return_cases : ∀ p q : Fin 9,
    colours (port p)=colours (port q) →
    L0FarPairCornerPotential.labels (rotate (port q))=L0FarPairCornerPotential.labels (port p) →
    diagram.pathCheck 1 (port p).1 (port q).1=false →
    diagram.pathCheck 2 (port p).1 (port q).1=false →
    diagram.pathCheck 3 (port p).1 (port q).1=false → ReturnPair p q := by
  unfold ReturnPair
  decide +kernel

noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
  (closing : Closings data root)
local instance returnFaceEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

def face (d : Slot) : OrbitFace data.toRotationSystem :=
  dartOrbitFace data.toRotationSystem (dart data root d)

include cubic in
theorem face_return (d e : Slot) (same : (dart data root d).symm=dart data root e) :
    face data root (rotate e)=face data root d := by
  unfold face
  rw [dart_rotate data root cubic,← same]
  exact dartOrbitFace_phi_eq data.toRotationSystem (dart data root d)

include cubic closing in
theorem face_glue (d e : Slot) (known : L0FarPairTrace.flip d=some e) :
    face data root (rotate e)=face data root d :=
  face_return data root cubic d e (dart_flip data root cubic closing d e known)

include cubic in
theorem right_face (d : Slot) : face data root (rotate d)=
    dartOrbitFace data.toRotationSystem (dart data root d).symm := by
  unfold face
  rw [dart_rotate data root cubic]
  exact dartOrbitFace_phi_eq data.toRotationSystem (dart data root d).symm

include cubic closing in
theorem actual_return_cases
    (C : data.toRotationSystem.EdgeColoring Color)
    (potential : GoertzelV24FaceOrbitIncidence.OrbitFace data.toRotationSystem → Color)
    (hp : RotationConservedFacePotential.IsFacePotential data.toRotationSystem C potential)
    (profile : ∀ d, reading data root C d=colours d)
    (injective : Function.Injective (vertex data root))
    (triangles : Realization.TriangleFree (G := G)) (squares : Realization.FourCycleFree (G := G))
    (p q : Fin 9) (same : (dart data root (port p)).symm=dart data root (port q)) : ReturnPair p q := by
  have colourEq : colours (port p)=colours (port q) :=
    (profile (port p)).symm.trans
      (((congrArg C (data.toRotationSystem.edge_alpha (dart data root (port p)))).symm.trans
        (congrArg (fun d : G.Dart => C (data.toRotationSystem.edgeOf d)) same)).trans (profile (port q)))
  have labels := L0FarPairCornerPotential.return_labels data root cubic closing C potential hp profile
    (port p) (port q) same
  have short := (realization data root cubic closing).unpaired_no_short_path injective triangles squares
    (portCoordinate p) (portCoordinate q) same
  exact finite_return_cases p q colourEq labels short.1 short.2.1 short.2.2

end
end Mettapedia.GraphTheory.FourColor.L0FarPairReturnFaces
