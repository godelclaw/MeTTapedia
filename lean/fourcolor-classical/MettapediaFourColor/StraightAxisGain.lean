import MettapediaFourColor.StraightAxisPrescribe
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Entering a specified opening in the actual spherical geometry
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

include g


theorem open_edge {y : Face D} (edge : (H).Adj h y)
    (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) :
    ∃ p, Defect H h y p := by
  obtain ⟨d,rfl,rfl⟩ := edge
  obtain ⟨f,s⟩ := all _ _ d.adj
  obtain ⟨p,b⟩ := integrate D sph g (Port.entry s)
  have read : Moment.ReadsGraph D H := fun _ _ => Iff.rfl
  exact ⟨p,read.defect (m := d) sph g s b⟩

variable {r : V → F2} {U : Finset V}

theorem from_colour (state : Narrow G r U) (good : Vertex.Proper H p) :
    ∃ q, Better G r q := by
  have read : Moment.ReadsGraph D H := fun _ _ => Iff.rfl
  exact gain_of_tait g state (read.colour sph g good)

include geo

/-- Start at any spoke of the six. There is no assumption of
colourability after contracting the two pairs. -/
theorem enter (row : RimAt R h z) (six : (H).degree h = 6)
    (two : Axes.Two H z) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r U) (j : Fin 6) :
    (∃ q, Better G r q) ∨ ∃ p n q i, Defect H h (z j) p ∧ n ≤ 3 ∧
      Window.Travel (erase H (· = h)) p n q ∧ (H).degree (z i) = 5 ∧
      Choice H h (z i) (z (i+3)) q ∧ Reversed R (z i) h q := by
  obtain ⟨p,start⟩ := open_edge D sph g (row.spoke j) all
  have ok : Vertex.Proper (erase H (· = h)) p :=
    start.outside (I := (· = h)) rfl (fun _ _ => rfl)
  obtain ⟨n,q,b,path,_,e⟩ := three_then_five D sph uniq g geo row six two ok
  rcases e with ⟨_,good,_⟩|⟨i,five,c,t⟩
  · exact .inl (from_colour D sph g state good)
  rcases t with ⟨s,_,_,fill⟩|turn
  · exact .inl (gain_of_tait g state (of_finish D sph g fill))
  exact .inr ⟨p,n,q,i,start,b,path,five,c,turn⟩

/-- With consecutive fives, prescribe the first five. This time
the route before the five moves can use the triangle. -/
theorem aim (row : RimAt R h z) (six : (H).degree h = 6)
    (a : (H).degree (z 0) = 5) (b : (H).degree (z 1) = 5)
    (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) (state : Narrow G r U) :
    (∃ q, Better G r q) ∨ ∃ p q, Defect H h (z 3) p ∧
      Vertex.Route (erase H (Triangle.inside (z 0) (z 1) h)) p q ∧
      Choice H h (z 0) (z 3) q ∧ Reversed R (z 0) h q := by
  obtain ⟨p,start⟩ := open_edge D sph g (row.spoke 3) all
  obtain ⟨q,path,out⟩ := prescribe D sph uniq g geo row six a b start
  rcases out with good|⟨_,sel,c⟩
  · exact .inl (from_colour D sph g state good)
  rcases play D sph uniq g geo sel with ⟨s,_,_,fill⟩|turn
  · exact .inl (gain_of_tait g state (of_finish D sph g fill))
  exact .inr ⟨p,q,start,path,c,turn⟩

end
end Sphere
end FourColor.Augment.Local.Straight
