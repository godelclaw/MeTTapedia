import MettapediaFourColor.CoreWheelNativeDigon
import MettapediaFourColor.AdjacentDigonSuppression

/-!
# The two wheel digons are supplied by actual consecutive source faces

The free vertex lies between the preceding and following hats in the
complete petal star. Both hats are identified with the petal. The two
actual triangles therefore supply digons on opposite sides of its edge
to the petal; the second survives suppression of the first.
-/
namespace FourColor.CoreWheelAdjacentDigons

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
  (rotation : Data G) (geometry : WheelGeometricDomain.Data rotation)
  {n : ℕ} (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : EvenWheelBoundaryReading.Index n,
    G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
  (even : Even (n + 5))

local notation "P" => CoreWheelEntry.occurrence rotation geometry d degree profile even
local notation "q" => CoreWheelRemote.quotient P
local notation "F" => Hypermap.face (QuotientDartGeometry.original rotation)
local notation "H" => QuotientDartGeometry.carrier rotation geometry.triangular q

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem after_corner (i : EvenWheelBoundaryReading.Index n) :
    Corner rotation ((P).petal i) ((P).free i)
      (CoreWheelEntry.point rotation geometry d degree i 5) := by
  rw [CoreWheelEntry.free_value]
  exact GeometricWheelHatPaths.petal_point_corner rotation geometry d degree i 4

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem next_hat (i : EvenWheelBoundaryReading.Index n) :
    q ((P).petal i) = q (CoreWheelEntry.point rotation geometry d degree i 5) := by
  have after : CoreWheelEntry.point rotation geometry d degree i 5 =
      CoreWheelEntry.hat rotation geometry d degree profile i := by
    simpa only [profile i] using EvenWheelAttachmentReading.after rotation d geometry.cyclic
      degree geometry.triangular ∅ (CoreWheelEntry.empty_profile rotation d profile) i
  rw [after]
  exact (JointWheelQuotient.quotient_petal (CoreWheelRemote.family P)
    (CoreWheelRemote.separated P) () i).trans
    (JointWheelQuotient.quotient_hat (CoreWheelRemote.family P)
      (CoreWheelRemote.separated P) ()
      (CoreWheelEntry.hat_member rotation geometry d degree profile even i)).symm

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem opposite_returns (i : EvenWheelBoundaryReading.Index n) :
    let a := QuotientDigonDeletion.liveDart q
      (CoreWheelNativeDigon.petalDart rotation geometry d degree profile even i)
      (CoreWheelNativeDigon.live rotation geometry d degree profile even i)
    (H).face ((H).face ((H).edge a)) = (H).edge a := by
  let old := CoreWheelNativeDigon.petalDart rotation geometry d degree profile even i
  let a := QuotientDigonDeletion.liveDart q old
    (CoreWheelNativeDigon.live rotation geometry d degree profile even i)
  have corner := after_corner rotation geometry d degree profile even i
  have reverse : F old.symm = rotation.vertexRotation old := by
    change rotation.vertexRotation old.symm.symm = rotation.vertexRotation old
    rw [SimpleGraph.Dart.symm_symm]
  have next : (F old.symm).snd = CoreWheelEntry.point rotation geometry d degree i 5 := by
    rw [reverse]
    have endpoint := congrArg (fun e : G.Dart => e.snd) corner.2.2
    exact endpoint
  have first_source : (F old.symm).fst = (P).petal i :=
    QuotientDigonDeletion.original_face_source rotation old.symm
  have second_source : (F (F old.symm)).fst =
      CoreWheelEntry.point rotation geometry d degree i 5 :=
    (QuotientDigonDeletion.original_face_source rotation (F old.symm)).trans next
  have cube := QuotientDartGeometry.triangular rotation geometry.triangular old.symm
  have second_target : (F (F old.symm)).snd = (P).free i :=
    (QuotientDigonDeletion.original_face_source rotation (F (F old.symm))).symm.trans
      (congrArg (fun e : G.Dart => e.fst) cube)
  have first : ¬ QuotientDartGeometry.keep q (F old.symm) := by
    intro live
    exact live (by
      rw [first_source,next]
      exact next_hat rotation geometry d degree profile even i)
  have second : QuotientDartGeometry.keep q (F (F old.symm)) := by
    change q (F (F old.symm)).fst ≠ q (F (F old.symm)).snd
    rw [second_source,second_target,← next_hat rotation geometry d degree profile even i]
    exact CoreWheelNativeDigon.live rotation geometry d degree profile even i
  have live : QuotientDartGeometry.keep q old.symm := a.property.symm
  apply Subtype.ext
  change (TriangleFaceRestriction.next F (QuotientDartGeometry.keep q)
    (TriangleFaceRestriction.next F (QuotientDartGeometry.keep q) ⟨old.symm,live⟩)).val = old.symm
  simp only [TriangleFaceRestriction.next,dite_eq_right first,dite_eq_left second,
    cube,dite_eq_left live]

omit [DecidableRel G.Adj] in
theorem supplied (i : EvenWheelBoundaryReading.Index n) :
    let a := QuotientDigonDeletion.liveDart q
      (CoreWheelNativeDigon.petalDart rotation geometry d degree profile even i)
      (CoreWheelNativeDigon.live rotation geometry d degree profile even i)
    let plain := QuotientDartGeometry.plain rotation geometry.triangular q
    ∃ b : PairedDartDeletion.Dart H plain a,
      PairedDartDeletion.value H plain a b = (H).face a ∧
      (PairedDartDeletion.reduced H plain a).face
        ((PairedDartDeletion.reduced H plain a).face b) = b ∧
      (PairedDartDeletion.reduced H plain a).face b ≠ b := by
  let a := QuotientDigonDeletion.liveDart q
    (CoreWheelNativeDigon.petalDart rotation geometry d degree profile even i)
    (CoreWheelNativeDigon.live rotation geometry d degree profile even i)
  let plain := QuotientDartGeometry.plain rotation geometry.triangular q
  have guards := CoreWheelNativeDigon.face_guards rotation geometry d degree profile even i
  have returns := QuotientDigonDeletion.face_returns rotation geometry.triangular q
    (CoreWheelNativeDigon.petalDart rotation geometry d degree profile even i)
    (CoreWheelNativeDigon.live rotation geometry d degree profile even i) guards.1 guards.2
  have distinct := QuotientDigonDeletion.face_distinct rotation geometry.triangular q
    (CoreWheelNativeDigon.petalDart rotation geometry d degree profile even i)
    (CoreWheelNativeDigon.live rotation geometry d degree profile even i) guards.1
  have other := QuotientDigonDeletion.face_other_edge rotation geometry.triangular q
    (CoreWheelNativeDigon.petalDart rotation geometry d degree profile even i)
    (CoreWheelNativeDigon.live rotation geometry d degree profile even i) guards.1
  have loopless := QuotientDartGeometry.loopless rotation geometry.triangular q
  have opposite := opposite_returns rotation geometry d degree profile even i
  exact ⟨AdjacentDigonSuppression.nextDart H plain a distinct other,rfl,
    AdjacentDigonSuppression.next_returns H plain a returns distinct other loopless opposite,
    AdjacentDigonSuppression.next_distinct H plain a returns distinct other loopless opposite⟩

end
end FourColor.CoreWheelAdjacentDigons
