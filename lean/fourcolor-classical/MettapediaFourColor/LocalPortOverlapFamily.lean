import MettapediaFourColor.LocalPortOverlapFree

/-!
# A common second cut for any family of first cuts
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

abbrev available (D : Data G) (H : SimpleGraph (Face D)) (a : Face D → F2) :=
  free D (Layer.graph H a)

theorem split_graph : Split (Layer.graph H a) c ↔ Batch.Together H a c :=
  ⟨fun h _ _ e eq => h ⟨e,eq⟩,fun h _ _ e => h e.1 e.2⟩

include g in
theorem single (fits : H ≤ dual D sph) :
    Viable H a ↔ EvenParts (available D H a) :=
  viable_iff.trans (split_iff g (H := Layer.graph H a) (sph := sph) fun _ _ e => fits e.1)

variable {I : Type*}
theorem union_free [Nonempty I] (D : Data G) (f : I → SimpleGraph (Face D)) :
    free D (⨆ i, f i) = ⨅ i, free D (f i) := by
  ext x y
  rw [SimpleGraph.iInf_adj_of_nonempty]
  constructor
  · rintro ⟨e,no⟩ i
    exact ⟨e,fun t => no (SimpleGraph.iSup_adj.mpr ⟨i,t⟩)⟩
  intro t
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨(t i).choose,fun u => ?_⟩
  obtain ⟨j,r⟩ := SimpleGraph.iSup_adj.mp u
  exact (t j).choose_spec r

include g in
/-- All openings share the very same assignment, even at their overlaps. -/
theorem common [Nonempty I] (H : I → SimpleGraph (Face D)) (b : I → Face D → F2)
    (fits : ∀ i, H i ≤ dual D sph) :
    (∃ c, ∀ i, Batch.Together (H i) (b i) c) ↔ EvenParts (⨅ i, available D (H i) (b i)) := by
  let f := fun i => Layer.graph (H i) (b i)
  have fits' : (⨆ i, f i) ≤ dual D sph := iSup_le fun i _ _ h => fits i h.1
  change _ ↔ EvenParts (⨅ i, free D (f i))
  rw [← union_free,← split_iff g fits']
  apply exists_congr
  intro c
  constructor
  · intro h x y adj
    obtain ⟨i,e⟩ := SimpleGraph.iSup_adj.mp adj
    exact (h i) e.1 e.2
  exact fun h i => split_graph.mp (fun _ _ e => h (SimpleGraph.iSup_adj.mpr ⟨i,e⟩))

end
end FourColor.Augment.Local.Port.Dual.Overlap
