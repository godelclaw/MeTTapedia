import MettapediaFourColor.LocalPortJunctionCounts
import MettapediaFourColor.LocalPortFloodSphere
import MettapediaFourColor.LocalPortBatchClass

/-!
# Edges left free by an arbitrary set of required face separations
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

def free (D : Data G) (H : SimpleGraph (Face D)) : SimpleGraph V where
  Adj i j := ∃ e : G.Adj i j, ¬H.Adj (left D ⟨(i,j),e⟩) (left D ⟨(j,i),e.symm⟩)
  symm := ⟨fun _ _ h => ⟨h.choose.symm,fun t => h.choose_spec t.symm⟩⟩
  loopless := ⟨fun _ h => h.choose.ne rfl⟩

theorem sub (D : Data G) (H : SimpleGraph (Face D)) : free D H ≤ G :=
  fun _ _ h => h.choose

theorem required (m : G.Dart) :
    ¬ (free D H).Adj m.fst m.snd ↔ H.Adj (left D m) (outer D m) := by
  constructor
  · intro no
    by_contra q
    exact no ⟨m.adj,q⟩
  rintro h ⟨_,r⟩
  exact r h

def Split (H : SimpleGraph (Face D)) (c : Face D → F2) :=
  ∀ ⦃x y⦄, H.Adj x y → c x ≠ c y

include g in
theorem split_iff (fits : H ≤ dual D sph) :
    (∃ c, Split H c) ↔ EvenParts (free D H) := by
  rw [← SideBit.Junction.counts,← Moment.Phase.completion g (sub D H) (triangle_sum G)]
  constructor
  · rintro ⟨c,ok⟩
    let p : Face D → Ink := fun i => (0,c i)
    refine ⟨_,Dual.conservation D sph g p,?_⟩
    intro i j e no
    let m : G.Dart := ⟨(i,j),e⟩
    have d := ok ((required m).mp no)
    rw [show s(i,j) = m.edge from rfl,Dual.diff_at]
    exact (show ∀ x y : F2, x ≠ y → (0,x) + (0,y) = unitBit by decide +kernel) _ _ d
  rintro ⟨l,h,ag⟩
  obtain ⟨p,readout⟩ := FaceCut.integrate D sph g h
  refine ⟨fun i => (p i).2,?_⟩
  intro i j e
  obtain ⟨m,rfl,rfl⟩ := fits e
  have eq := (readout m).trans (ag m.adj ((required m).mpr e))
  exact (show ∀ x y : Ink, x + y = unitBit → x.2 ≠ y.2 by decide +kernel) _ _ eq

end
end FourColor.Augment.Local.Port.Dual.Overlap
