import MettapediaFourColor.LocalPortPersistExit
import MettapediaFourColor.StraightPoleOverlapGain

/-!
# Geometric supply with one shared exterior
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

open Surround Port.Wheel Surround.EndCount

open Chamber.Layer Chamber.Layer.Batch Port.Dual.Overlap

open Port.Dual.Persist
variable {x : Face D} {u v w : Face D → Ink} {n : ℕ} {f m : Ink}
variable {r : V → F2} {U : Finset V}

local notation "N" => SimpleGraph.neighborFinset (dual D sph) x

theorem neighbors (x : Face D) : Ring H x ((H).neighborFinset x) :=
  SimpleGraph.mem_neighborFinset _ _

def Coherent (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
    (x : Face D) (u : Face D → Ink) :=
  ∃ y : Fin 3 ↪ Face D, Entries (dual D sph) x y (fun i => put x u (u (y i)))

theorem common_field (five : (H).degree x = 5)
    (hp : Vertex.Proper (Hole H x) u) (h : Saturated N u) :
    Coherent D sph x u := by
  have count : (N).card = 5 := (SimpleGraph.card_neighborFinset_eq_degree _ _).trans five
  have enough : Fintype.card (Fin 3) ≤ Fintype.card (choices N u) := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact Persist.supply count h
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le enough
  let y : Fin 3 ↪ Face D := ⟨fun i => (a i).val,fun _ _ h => a.injective (Subtype.ext h)⟩
  have ring := neighbors D sph x
  exact ⟨y,fun i => ⟨(ring _).mp (Finset.mem_filter.mp (a i).property).1,
    mark ring hp (a i).property⟩⟩

include g in
theorem field_or_gain (state : Narrow G r U) (five : (H).degree x = 5)
    (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) :
    (∃ t, Better G r t) ∨ ∃ u, Vertex.Proper (Hole H x) u ∧ Saturated N u ∧
      Coherent D sph x u := by
  have count : (N).card = 5 := (SimpleGraph.card_neighborFinset_eq_degree _ _).trans five
  obtain ⟨y,l⟩ := Finset.card_pos.mp (show 0 < (N).card by omega)
  obtain ⟨p,hp⟩ := open_edge D sph g ((neighbors D sph x y).mp l) all
  have ok : Vertex.Proper (Hole H x) p := fun _ _ h => on_spoke hp (hole_le h)
  by_cases h : Saturated N p
  · exact .inr ⟨p,ok,h,common_field D sph five ok h⟩
  unfold Saturated at h
  push Not at h
  obtain ⟨a,b⟩ := h
  exact .inl (from_colour D sph g state (Persist.restore (m := a) ok
    (fun i e => b i ((neighbors D sph x i).mpr e))))

end
end Sphere
end FourColor.Augment.Local.Straight
