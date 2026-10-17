import Mettapedia.GraphTheory.FourColor.L0FarPairSourcePatch
import Mettapedia.GraphTheory.FourColor.RotationConservedFacePotential

/-! # Exact corner potentials constrain far-source returns

The complete proper source field integrates to one common face potential.
Its known rotations and reversals determine every local corner value up to
one common translation. A returning edge must preserve those actual face
values. The finite labels do not identify faces having equal colours.
-/
namespace Mettapedia.GraphTheory.FourColor.L0FarPairCornerPotential

open _root_.SimpleGraph SimpleGraphDartRotation PartialCubicDartSeparation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open L0FarPairTrace
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def labels (d : Slot) : Color :=
  ![![0,red,blue],![0,blue,purple],![purple,blue,0],![0,blue,purple],![purple,blue,red],![purple,red,0],![0,red,purple],![purple,red,0],![red,0,purple],![red,purple,0],![red,0,purple]] d.1 d.2

theorem labels_turn : ∀ d, labels d+labels (rotate d)=colours d := by decide +kernel
theorem labels_glue : ∀ d e, L0FarPairTrace.flip d=some e → labels (rotate e)=labels d := by decide +kernel

/-- Known stars and internal reversals determine one joint corner field. -/
theorem constant_delta (f : Slot → Color)
    (turn : ∀ d, f d+f (rotate d)=colours d)
    (glue : ∀ d e, L0FarPairTrace.flip d=some e → f (rotate e)=f d) :
    ∀ d, f d+labels d=f (0,0) := by
  let delta := fun d => f d+labels d
  have rotated (d : Slot) : delta (rotate d)=delta d := by
    apply (add_eq_zero_iff_eq _ _).mp
    change (f (rotate d)+labels (rotate d))+(f d+labels d)=0
    calc
      _=(f d+f (rotate d))+(labels d+labels (rotate d)) := by abel
      _=0 := by rw [turn d,labels_turn d,color_add_self]
  have star (v : Vertex) (s : Fin 3) : delta (v,s)=delta (v,0) := by
    fin_cases s
    · rfl
    · exact rotated (v,0)
    · exact (rotated (v,1)).trans (rotated (v,0))
  have edge (d e : Slot) (known : L0FarPairTrace.flip d=some e) : delta (d.1,0)=delta (e.1,0) := by
    have same : delta d=delta (rotate e) := by
      dsimp only [delta]
      rw [glue d e known,labels_glue d e known]
    exact (star d.1 d.2).symm.trans (same.trans ((rotated e).trans (star e.1 e.2)))
  have h1 : delta (1,0)=delta (0,0) :=
    (edge (0,2) (1,0) (by decide)).symm
  have h2 : delta (2,0)=delta (0,0) :=
    (edge (1,1) (2,0) (by decide)).symm.trans h1
  have h3 : delta (3,0)=delta (0,0) :=
    (edge (2,1) (3,0) (by decide)).symm.trans h2
  have h4 : delta (4,0)=delta (0,0) :=
    (edge (0,1) (4,1) (by decide)).symm
  have h5 : delta (5,0)=delta (0,0) :=
    (edge (4,2) (5,0) (by decide)).symm.trans h4
  have h6 : delta (6,0)=delta (0,0) :=
    (edge (5,1) (6,0) (by decide)).symm.trans h5
  have h7 : delta (7,0)=delta (0,0) :=
    (edge (0,0) (7,1) (by decide)).symm
  have h8 : delta (8,0)=delta (0,0) :=
    (edge (6,2) (8,1) (by decide)).symm.trans h6
  have h9 : delta (9,0)=delta (0,0) :=
    (edge (8,2) (9,0) (by decide)).symm.trans h8
  have h10 : delta (10,0)=delta (0,0) :=
    (edge (9,2) (10,0) (by decide)).symm.trans h9
  have vertices (v : Vertex) : delta (v,0)=delta (0,0) := by
    fin_cases v
    · rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
  intro d
  change delta d=f (0,0)
  calc
    _=delta (d.1,0) := star d.1 d.2
    _=delta (0,0) := vertices d.1
    _=f (0,0) := add_zero _

noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (root : G.Dart)
  (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
  (closing : Closings data root)
local instance cornerEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

def corner (p : OrbitFace data.toRotationSystem → Color) (d : Slot) : Color :=
  p (dartOrbitFace data.toRotationSystem (dart data root d))

include cubic in
theorem corner_return (p : OrbitFace data.toRotationSystem → Color) (d e : Slot)
    (same : (dart data root d).symm=dart data root e) :
    corner data root p (rotate e)=corner data root p d := by
  unfold corner
  rw [dart_rotate data root cubic,← same]
  exact congrArg p (dartOrbitFace_phi_eq data.toRotationSystem (dart data root d))

include cubic in
theorem corner_turn (C : data.toRotationSystem.EdgeColoring Color)
    (p : OrbitFace data.toRotationSystem → Color)
    (potential : RotationConservedFacePotential.IsFacePotential data.toRotationSystem C p)
    (profile : ∀ d, reading data root C d=colours d) :
    ∀ d, corner data root p d+corner data root p (rotate d)=colours d := by
  intro d
  have face : dartOrbitFace data.toRotationSystem (data.vertexRotation (dart data root d))=
      dartOrbitFace data.toRotationSystem (dart data root d).symm :=
    dartOrbitFace_phi_eq data.toRotationSystem (dart data root d).symm
  change p (dartOrbitFace data.toRotationSystem (dart data root d))+
    p (dartOrbitFace data.toRotationSystem (dart data root (rotate d)))=_
  rw [dart_rotate data root cubic,face]
  exact (potential (dart data root d)).trans (profile d)

include cubic closing in
/-- An actual return must agree with the shared potential, not merely with
its edge colour. Equal potential values are not asserted to be equal faces. -/
theorem return_labels (C : data.toRotationSystem.EdgeColoring Color)
    (p : OrbitFace data.toRotationSystem → Color)
    (potential : RotationConservedFacePotential.IsFacePotential data.toRotationSystem C p)
    (profile : ∀ d, reading data root C d=colours d)
    (d e : Slot) (same : (dart data root d).symm=dart data root e) :
    labels (rotate e)=labels d := by
  have joined := constant_delta (corner data root p)
    (corner_turn data root cubic C p potential profile)
    (fun a b known => corner_return data root cubic p a b (dart_flip data root cubic closing a b known))
  have shared := corner_return data root cubic p d e same
  have equal := (joined (rotate e)).trans (joined d).symm
  rw [shared] at equal
  exact add_left_cancel equal

omit root cubic closing in
/-- Conservation of the actual Tait field supplies its face potential on
the sphere; no complete colouring theorem or minimality is invoked. -/
theorem exists_potential
    (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (C : data.toRotationSystem.EdgeColoring Color)
    (tait : data.toRotationSystem.IsTaitEdgeColoring C) :
    ∃ p, RotationConservedFacePotential.IsFacePotential data.toRotationSystem C p := by
  have primal : (rotationPrimalGraph data.toRotationSystem).Connected := by
    rwa [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq]
  have dual := orbitFaceInteriorDual_connected data.toRotationSystem sphere.cubic primal rotation
  exact RotationConservedFacePotential.exists_facePotential data.toRotationSystem two dual primal sphere.euler C
    (RotationConservedFacePotential.conserved_of_tait data.toRotationSystem sphere.cubic C tait)

end
end Mettapedia.GraphTheory.FourColor.L0FarPairCornerPotential
