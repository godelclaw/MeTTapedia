import MettapediaFourColor.LocalPortMomentGain
import MettapediaFourColor.LocalPortOverlapMark
import MettapediaFourColor.LocalPortOverlapWindow

/-!
# A fixed start fails exactly when every reachable cut separates the two odd parts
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

variable {m : G.Dart} {p : Face D → Ink} {d : Ink} {x y : V}

include g in
theorem obstruction (hp : Vertex.Proper (exterior D x y) p) (u : d ≠ 0) :
    (¬∃ q, Vertex.Route (exterior D x y) p q ∧ Vertex.Proper (dual D sph) q) ↔
      ∀ b, Relation.ReflTransGen (Meet D (exterior D x y)) (Batch.cut d p) b →
        Apart (available D (dual D sph) b) x y := by
  rw [route g ext_le hp u]
  constructor
  · intro no b r
    have old := viable_path (cut_viable hp u)
      ((path_iff g (sph := sph) ext_le).mpr r)
    exact apart ((single g (sph := sph) ext_le).mp old) (marked b)
      (fun h => no ⟨b,r,h⟩)
  rintro all ⟨b,r,h⟩
  exact (all b r).2.1 (h x)

include g in
theorem escape (hp : Vertex.Proper (exterior D x y) p) (u : d ≠ 0)
    (r : Relation.ReflTransGen (Meet D (exterior D x y)) (Batch.cut d p) b)
    (ok : Even (part (available D (dual D sph) b) x).card ∨
      (available D (dual D sph) b).Reachable x y) :
    ∃ q, Vertex.Route (exterior D x y) p q ∧ Vertex.Proper (dual D sph) q := by
  by_contra no
  have t := (obstruction g hp u).mp no b r
  exact ok.elim t.2.1 t.1

theorem on_spoke {i j : Face D} (h : Moment.Defect (dual D sph) i j p) :
    Vertex.Proper (Spoke (dual D sph) i j) p := by
  intro l r e eq
  rcases h.2 e.1 eq with ⟨a,b⟩|⟨a,b⟩
  · exact e.2.1 a b
  exact e.2.2 b a

include g in
theorem actual (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
    (all : ∀ i j, G.Adj i j → ∃ f, FourColor.Augment.Local.Single G i j f)
    (m : G.Dart) : ∃ p, Vertex.Proper (exterior D m.fst m.snd) p ∧
        p (left D m) = p (outer D m) := by
  obtain ⟨f,s⟩ := all _ _ m.adj
  obtain ⟨p,h⟩ := Dual.integrate D sph g (Port.entry s)
  exact ⟨p,h.proper (Port.entry s),(h.stalled (Port.entry s) g).mpr s⟩

end
end FourColor.Augment.Local.Port.Dual.Overlap
