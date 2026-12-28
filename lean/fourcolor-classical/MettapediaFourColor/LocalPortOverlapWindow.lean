import MettapediaFourColor.LocalPortOverlapEnds
import MettapediaFourColor.LocalPortBatchSpokes

/-!
# Sharp parity test for synchronizing three opened spokes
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

variable {x : Face D} {y : Fin 3 ↪ Face D} {p : Fin 3 → Face D → Ink}
  {d : Fin 3 → Ink} {e : Ink}

def Window (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
    (x : Face D) (y : Fin 3 ↪ Face D) (b : Fin 3 → Face D → F2) :=
  Gather D (fun i => Spoke (dual D sph) x (y i)) b

include g in
theorem test (b : Fin 3 → Face D → F2) :
    EvenParts (Window D sph x y b) ↔
      ∃ c, (∀ i, Batch.Together (Spoke (dual D sph) x (y i)) (b i) c) ∧
        Viable (dual D sph) c := by
  have covers := common g (fun i => Spoke (dual D sph) x (y i)) b
    (sph := sph) (fun _ => spoke_le)
  constructor
  · intro h
    obtain ⟨c,a⟩ := covers.mpr h
    exact ⟨c,a,three_spokes (fun i => (a i).right)⟩
  rintro ⟨c,a,_⟩
  exact covers.mp ⟨c,a⟩

include g in
theorem restore (hp : ∀ i, Vertex.Proper (Spoke (dual D sph) x (y i)) (p i))
    (nz : ∀ i, d i ≠ 0) (v : e ≠ 0) (ne : ∀ i, d i ≠ e) :
    EvenParts (Window D sph x y (fun i => Batch.cut (d i) (p i))) ↔
      ∃ q, Vertex.Proper (dual D sph) q ∧
        ∀ i, ToTarget (Spoke (dual D sph) x (y i)) (p i) q (d i) e := by
  rw [test g]
  constructor
  · rintro ⟨c,a,h⟩
    obtain ⟨q,r,t⟩ := (lift_bit v).mp h
    refine ⟨q,r,fun i => ?_⟩
    apply (target_iff (hp i) (fun _ _ h => r (spoke_le h)) (nz i) v (ne i)).mpr
    rw [show Batch.cut e q = c from funext t]
    exact a i
  rintro ⟨q,r,t⟩
  refine ⟨Batch.cut e q,fun i => ?_,cut_viable r v⟩
  exact (target_iff (hp i) (fun _ _ h => r (spoke_le h)) (nz i) v (ne i)).mp (t i)

/-- Failure can be witnessed without looking for any terminal colouring. -/
theorem locked {b' : Fin 3 → Face D → F2} (h : ¬ EvenParts (Window D sph x y b')) :
    ∃ S : Finset V, ¬Even S.card ∧ Sealed (Window D sph x y b') S := by
  by_contra no
  exact h (shore.mpr fun S cl => Classical.byContradiction fun n => no ⟨S,n,cl⟩)

end
end FourColor.Augment.Local.Port.Dual.Overlap
