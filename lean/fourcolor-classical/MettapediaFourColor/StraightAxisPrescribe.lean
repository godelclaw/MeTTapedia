import MettapediaFourColor.StraightAxisPlay
import MettapediaFourColor.LocalPortFloodDivide

/-!
# A prescribed axis from a conflict on the opposite spoke
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood

attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (geo : WheelGeometricDomain.Data (Port.Height.Flood.turn D sph uniq))

local notation "H" => (dual D sph)
local notation "R" => (Port.Height.Flood.turn D sph uniq)

variable {h x : Face D} {z : Fin 6 → Face D} {p : Face D → Ink}

include g geo


/-- For consecutive fives use the opening at 3 to select the
axis through 0. Here the orbit can use the whole triangle. -/
theorem prescribe (row : RimAt R h z) (six : (H).degree h = 6)
    (a : (H).degree (z 0) = 5) (b : (H).degree (z 1) = 5)
    (start : Defect H h (z 3) p) :
    ∃ q, Vertex.Route (erase H (Triangle.inside (z 0) (z 1) h)) p q ∧
      (Vertex.Proper H q ∨ (Vertex.Proper (erase H (· = h)) q ∧
        Selected R (z 0) h q ∧ Choice H h (z 0) (z 3) q)) := by
  obtain ⟨w,rows,_,_⟩ := Triangle.glue geo row a b
  have eq : Triangle.third (z 0) (z 1) w = z := Axes.order_eq rows.c row rfl
  have opp : w 5 = z 3 := congrFun eq 3
  rw [← opp] at start
  let J := erase H (Triangle.inside (z 0) (z 1) h)
  let P := Vertex.Route J p
  by_cases done : ∃ q, P q ∧ Vertex.Proper H q
  · obtain ⟨q,r,c⟩ := done
    exact ⟨q,r,.inl c⟩
  have no : ∀ q, P q → ¬ Vertex.Proper H q := fun q r c => done ⟨q,r,c⟩
  obtain ⟨q,r,t⟩ := Triangle.reflect geo rows (at_triangle D sph uniq g geo rows) start
  obtain ⟨ok,u,v⟩ := t.resolve_left (no q r)
  have st : Stable (erase H (· = h)) P := (Stable.orbit J p).larger
    (Triangle.alone (G := H) (show Triangle.inside (z 0) (z 1) h h from .inr (.inr rfl)))
  have axis : Axes.Axis (q ∘ z) 0 := by
    have read : Axes.Axis (q ∘ Triangle.third (z 0) (z 1) w) 0 := ⟨u,v⟩
    rwa [eq] at read
  have on := from_axis geo row six a ok axis
  exact ⟨q,r,.inr ⟨ok,on,choice row ok (row.full st no r ok) axis⟩⟩

end
end Sphere
end FourColor.Augment.Local.Straight
