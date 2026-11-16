import MettapediaFourColor.CoreWheelEntrySource
import MettapediaFourColor.QuotientDigonDeletion

/-!
# A native wheel digon is supplied and suppressed with complete witnesses

The actual petal/free/hat triangle supplies the redundant paired edge;
no digon occurrence or favourable colouring is an input. One paired-edge
deletion is planar and strict and retains every simple quotient adjacency.
Every complete colouring of its literal carrier reconstructs the original
source, preserving the same witness at every unmodified vertex.
All-digon termination and native triangularity remain separate obligations.
-/
namespace FourColor.CoreWheelNativeDigon

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap
open EvenWheelBoundaryReading (Index)

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
  (rotation : Data G) (geometry : WheelGeometricDomain.Data rotation)
  {n : ℕ} (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
  (even : Even (n + 5))

local notation "P" => CoreWheelEntry.occurrence rotation geometry d degree profile even
local notation "q" => CoreWheelRemote.quotient P
local notation "tri" => geometry.triangular
local notation "H" => QuotientDartGeometry.carrier rotation tri q

def petalDart (i : Index n) : G.Dart := ⟨((P).petal i,(P).free i),(P).free_adj i⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem live (i : Index n) : QuotientDartGeometry.keep q
    (petalDart rotation geometry d degree profile even i) := by
  change q ((P).petal i) ≠ q ((P).free i)
  have first : q ((P).petal i) = q (P).hub :=
    JointWheelQuotient.quotient_petal (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () i
  rw [first]
  exact (JointWheelQuotient.quotient_free_ne_hub
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () i).symm

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem corner (i : Index n) : Corner rotation ((P).petal i)
    (CoreWheelEntry.point rotation geometry d degree i 3) ((P).free i) := by
  rw [CoreWheelEntry.free_value]
  exact GeometricWheelHatPaths.petal_point_corner rotation geometry d degree i 3

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem same_hat (i : Index n) : q ((P).petal i) =
    q (CoreWheelEntry.point rotation geometry d degree i 3) := by
  have before := EvenWheelAttachmentReading.before rotation d geometry.cyclic degree tri ∅
    (CoreWheelEntry.empty_profile rotation d profile) i
  change CoreWheelEntry.hat rotation geometry d degree profile (i - 1) =
    CoreWheelEntry.point rotation geometry d degree i 3 at before
  have member : CoreWheelEntry.point rotation geometry d degree i 3 ∈ (P).hats := by
    rw [← before]
    exact CoreWheelEntry.hat_member rotation geometry d degree profile even (i - 1)
  exact (JointWheelQuotient.quotient_petal (CoreWheelRemote.family P)
    (CoreWheelRemote.separated P) () i).trans
      (JointWheelQuotient.quotient_hat (CoreWheelRemote.family P)
        (CoreWheelRemote.separated P) () member).symm

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem face_guards (i : Index n) :
    QuotientDartGeometry.keep q ((QuotientDartGeometry.original rotation).face
      (petalDart rotation geometry d degree profile even i)) ∧
    ¬ QuotientDartGeometry.keep q ((QuotientDartGeometry.original rotation).face
      ((QuotientDartGeometry.original rotation).face
        (petalDart rotation geometry d degree profile even i))) :=
  QuotientDigonDeletion.corner_supplier rotation tri q
    (corner rotation geometry d degree profile even i)
    (same_hat rotation geometry d degree profile even i)
    (live rotation geometry d degree profile even i)

abbrev target (i : Index n) := QuotientDigonDeletion.target rotation tri q
  (petalDart rotation geometry d degree profile even i)
  (live rotation geometry d degree profile even i)

abbrev Dart (i : Index n) := PairedDartDeletion.Dart H (QuotientDartGeometry.plain rotation tri q)
  (QuotientDigonDeletion.liveDart q (petalDart rotation geometry d degree profile even i)
    (live rotation geometry d degree profile even i))

def label (i : Index n) (x : Dart rotation geometry d degree profile even i) :
    CoreWheelRemote.Vertex P := QuotientDigonDeletion.label q
      (QuotientDigonDeletion.value rotation tri q
        (petalDart rotation geometry d degree profile even i)
        (live rotation geometry d degree profile even i) x)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem boundary :
    (G.induce (JointWheelExterior.boundary (CoreWheelRemote.family P) ())).Connected :=
  GeometricWheelOpenBoundary.occurrence_boundary rotation geometry d degree ∅
    (CoreWheelEntry.empty_profile rotation d profile) even (by simp)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem apart : JointWheelExterior.NoCross (CoreWheelRemote.family P) := by
  intro i j different
  exact (different (Subsingleton.elim i j)).elim

theorem supplied (sphere : SphericalSixStarSupply.Sphere G rotation) (i : Index n) :
    (target rotation geometry d degree profile even i).Planar ∧
    (target rotation geometry d degree profile even i).Plain ∧
    Nat.card (Dart rotation geometry d degree profile even i) + 2 =
      Nat.card {x : G.Dart // QuotientDartGeometry.keep q x} ∧
    (∀ u v, (CoreWheelRemote.graph P).Adj u v ↔
      ∃ x : Dart rotation geometry d degree profile even i,
        label rotation geometry d degree profile even i x = u ∧
        label rotation geometry d degree profile even i
          ((target rotation geometry d degree profile even i).edge x) = v) := by
  have planar := (JointWheelCarrierPlanar.planar_and_faithful rotation tri sphere
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P)
    (apart rotation geometry d degree profile even)
    (fun _ => boundary rotation geometry d degree profile even)).1
  have guards := face_guards rotation geometry d degree profile even i
  exact QuotientDigonDeletion.suppress rotation tri q
    (petalDart rotation geometry d degree profile even i)
    (live rotation geometry d degree profile even i) guards.1 guards.2 planar

theorem reconstruct (sphere : SphericalSixStarSupply.Sphere G rotation) (i : Index n)
    (k : Dart rotation geometry d degree profile even i → Color)
    (proper : (target rotation geometry d degree profile even i).GraphColoring k) :
    ∃ C : (CoreWheelRemote.graph P).Coloring Color, ∃ full : G.Coloring Color,
      (∀ x, C (label rotation geometry d degree profile even i x) = k x) ∧
      (∀ v, (∀ j, v ≠ (P).petal j) → full v = C (q v)) := by
  have faithful := (JointWheelCarrierPlanar.planar_and_faithful rotation tri sphere
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P)
    (apart rotation geometry d degree profile even)
    (fun _ => boundary rotation geometry d degree profile even)).2
  have onto := JointWheelCarrierPlanar.label_surjective rotation sphere
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P)
  have guards := face_guards rotation geometry d degree profile even i
  obtain ⟨C,observed⟩ := QuotientDigonDeletion.reconstruct rotation tri q
    (petalDart rotation geometry d degree profile even i)
    (live rotation geometry d degree profile even i) guards.1 guards.2 onto
    (fun a b same => (faithful a b).mpr same) k proper
  refine ⟨C,JointWheelReconstruction.reconstruct (CoreWheelRemote.family P)
    (CoreWheelRemote.separated P) C,observed,?_⟩
  intro v not_petal
  exact JointWheelReconstruction.reconstruct_unchanged (CoreWheelRemote.family P)
    (CoreWheelRemote.separated P) C v (fun _ j => not_petal j)

end
end FourColor.CoreWheelNativeDigon
