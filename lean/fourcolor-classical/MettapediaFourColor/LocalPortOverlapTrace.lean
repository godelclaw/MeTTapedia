import MettapediaFourColor.LocalPortOverlapMeet

/-!
# The exact component test for arbitrary length schedules
-/
namespace FourColor.Augment.Local.Port.Dual.Overlap
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided GoertzelV24TwoDefectParity
open Height.Flood Moment.Chamber Moment.Chamber.Layer Moment.Chamber.Layer.Batch
open Moment.Chamber.SideBit.Junction
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} {sph : BridgelessSphericalCubicMapData D.toRotationSystem}
  (g : Geometry G) {H K : SimpleGraph (Face D)} {a b c : Face D → F2}

def Trace (D : Data G) (H J : SimpleGraph (Face D)) : (Face D → F2) → ℕ → Prop
  | a, 0 => EvenParts (available D J a)
  | a, 1 => ∃ b, Joint D H J a b
  | a, n+2 => ∃ b, Meet D H a b ∧ Trace D H J b n

include g in
theorem trace_iff (fits : H ≤ dual D sph) (final : K ≤ dual D sph) (n : ℕ) :
    WalkTo K H a n ↔ Trace D H K a n := by
  induction n using Nat.twoStepInduction generalizing a with
  | zero => rw [WalkTo,Trace,single g final]
  | one =>
    rw [WalkTo,Trace]
    constructor
    · rintro ⟨c,l,h⟩
      change Viable K c at h
      obtain ⟨b,t⟩ := viable_iff.mp h
      exact ⟨b,(joint_iff g fits final).mpr ⟨c,l,split_graph.mp t⟩⟩
    rintro ⟨b,h⟩
    obtain ⟨c,l,t⟩ := (joint_iff g fits final).mp h
    exact ⟨c,l,t.left⟩
  | more n ih _ =>
    rw [WalkTo,Trace]
    constructor
    · rintro ⟨c,l,b,r,h⟩
      exact ⟨b,(joint_iff g fits fits).mpr ⟨c,l,r⟩,ih.mp h⟩
    rintro ⟨b,j,h⟩
    obtain ⟨c,l,r⟩ := (joint_iff g fits fits).mp j
    exact ⟨c,l,b,r,ih.mpr h⟩

variable {p : Face D → Ink} {d : Ink} {ds : List Ink}

include g in
theorem schedule (fits : H ≤ dual D sph) (hp : Vertex.Proper H p) (ok : Reduced d ds) :
    Run (dual D sph) H p d ds ↔ Trace D H (dual D sph) (Batch.cut d p) ds.length :=
  (run_iff fits hp ok).trans (trace_iff g fits le_rfl _)

include g in
theorem route (fits : H ≤ dual D sph) (hp : Vertex.Proper H p) (nz : d ≠ 0) :
    (∃ q, Vertex.Route H p q ∧ Vertex.Proper (dual D sph) q) ↔
      ∃ b, Relation.ReflTransGen (Meet D H) (Batch.cut d p) b ∧
        EvenParts (available D (dual D sph) b) := by
  rw [Batch.route_iff fits hp nz]
  exact exists_congr fun _ =>
    and_congr (path_iff g fits) (single g (sph := sph) le_rfl)

end
end FourColor.Augment.Local.Port.Dual.Overlap
