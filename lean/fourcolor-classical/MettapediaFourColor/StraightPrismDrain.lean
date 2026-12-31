import MettapediaFourColor.StraightPrismDisk
import MettapediaFourColor.StraightAxisGain

/-!
# Where an unsuccessful route must remain

A proper result yields the ordinary strict gain. Otherwise every
region with enough exits can be left by any starting field proper
away from the given centre. The final field is proper away from
the new centre and the complete itinerary is retained.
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

variable {h : Face D} {p : Face D → Ink} {r : V → F2} {U : Finset V}

include g geo

theorem prism_drain (state : Narrow G r U) (fail : ¬∃ t, Better G r t)
    {s : Finset (Face D)} (loose : Prism.Loose H s) (ok : Prism.At H h p) :
    ∃ k y q, k ≤ s.card ∧ Prism.Run H h p k y q ∧ Prism.At H y q ∧ y ∉ s := by
  obtain ⟨k,y,q,b,history,good,alt⟩ := prism_exit D sph uniq g geo loose ok
  exact ⟨k,y,q,b,history,good,alt.resolve_right (fun v => fail (from_colour D sph g state v))⟩

theorem prism_start (state : Narrow G r U) (fail : ¬∃ t, Better G r t)
    (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {s : Finset (Face D)} (loose : Prism.Loose H s) {v} (e : (H).Adj h v) :
    ∃ p k y q, Defect H h v p ∧ k ≤ s.card ∧ Prism.Run H h p k y q ∧
      Prism.At H y q ∧ y ∉ s := by
  obtain ⟨p,start⟩ := open_edge D sph g e all
  have ok : Prism.At H h p := start.outside (I := (· = h)) rfl (fun _ _ => rfl)
  obtain ⟨k,y,q,b,hist,good,out⟩ := prism_drain D sph uniq g geo state fail loose ok
  exact ⟨p,k,y,q,start,b,hist,good,out⟩

/-- A set closed under all reachable punctured fields has a nonempty
part which meets the local internal neighbour thresholds throughout. -/
theorem prism_core (state : Narrow G r U) (fail : ¬∃ t, Better G r t)
    (ok : Prism.At H h p) (s : Finset (Face D))
    (bounds : ∀ y ∈ s, 5 ≤ (H).degree y ∧ (H).degree y ≤ 8)
    (hold : ∀ k y q, k ≤ s.card → Prism.Run H h p k y q → Prism.At H y q → y ∈ s) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ y ∈ t, (H).degree y ≤
      (Prism.offers ((H).degree y)).card * (Prism.neighbours H t y).card := by
  have hard : ¬ Prism.Loose H s := by
    intro loose
    obtain ⟨k,y,q,b,hist,good,out⟩ := prism_drain D sph uniq g geo state fail loose ok
    exact out (hold _ _ _ b hist good)
  unfold Prism.Loose at hard
  push Not at hard
  obtain ⟨t,sub,ne,hard⟩ := hard
  exact ⟨t,sub,ne,fun y mem => hard _ mem (bounds y (sub mem)).1 (bounds y (sub mem)).2⟩

end
end Sphere
end FourColor.Augment.Local.Straight
