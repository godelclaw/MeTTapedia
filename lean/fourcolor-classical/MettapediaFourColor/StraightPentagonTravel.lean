import MettapediaFourColor.LocalPortFiveArea
import MettapediaFourColor.StraightPentagonCapacity

/-!
# Mobile vacancies on the facial dual

The initial set of pentagons may contain adjacent faces. Choose one
root in each connected group. Starting with any colouring of the
exterior, move the remaining holes to roots, then to arbitrary sites
of their own groups, with a prescribed diagonal at each site.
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

variable (six : CubicDualInternallySixConnected G)
include g six

open BareRim Pentads


theorem travel {s : Finset (Face D)} (five : ∀ x ∈ s, (H).degree x = 5)
    {p : Face D → Ink} (ok : Vertex.Proper (Moment.erase H (· ∈ s)) p)
    (roots : Finset (Face D))
    (cover : ∀ x ∈ s, ∃ y ∈ roots, (Pentads.links H s).Reachable x y) :
    ∃ t q, t ⊆ roots ∧ Best H s p t q ∧
      (6 * t.card ≤ (∑ x ∈ t, (footprint H s x).card) ∧
       2 * (∑ x ∈ t, (footprint H s x).card) + 12 + (evenSites H).card ≤
         3 * Fintype.card (Face D)) ∧
      (∀ h, 2 * (t.filter (fun x => sees H s x h)).card + 3 ≤ (H).degree h) ∧
      ∀ f : Face D → Face D, (∀ x ∈ t, (Pentads.links H s).Reachable x (f x)) →
      ∀ a : Face D → Face D, (∀ y ∈ t.image f, (H).Adj y (a y)) →
      Set.InjOn f (↑t : Set (Face D)) ∧
      ∃ z, Family (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) (t.image f) z ∧
        (∀ y ∈ t.image f, z y 0 = a y) ∧
      ∃ r, Vertex.Route (Moment.erase H (· ∈ s)) q r ∧ Best H s p (t.image f) r ∧
        (∀ y ∈ t.image f, r (z y 0) = r (z y 2)) ∧
        let E := Moment.erase H (· ∈ t.image f)
        let Z := slice E (Vertex.Route E r)
        5 ^ t.card * (hit Z z (t.image f)).card = Z.card := by
  let shared := unique_edges D sph g six.1
  have atlas := basic_atlas D sph shared g (geometry D sph shared g six)
  obtain ⟨t,q,sub,b⟩ := restore_to atlas five ok roots cover
  exact ⟨t,q,sub,b,b.area atlas five (dual_size D sph g six),
    b.range_limit atlas five,b.plan atlas five⟩

omit six in
theorem travel_start {s : Finset (Face D)} (five : ∀ x ∈ s, (H).degree x = 5)
    (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {x : Face D} (m : x ∈ s) :
    ∃ p, Vertex.Proper (Moment.erase H (· ∈ s)) p ∧
      Vertex.Proper (Moment.erase H (· ∈ ({x} : Finset (Face D)))) p := by
  have pos : 0 < ((H).neighborFinset x).card := by
    rw [card_neighborFinset_eq_degree,five x m]
    decide
  obtain ⟨y,e⟩ := Finset.card_pos.mp pos
  obtain ⟨p,h⟩ := open_edge D sph g ((mem_neighborFinset _ _ _).mp e) all
  have t : Vertex.Proper (Moment.erase H (· ∈ ({x} : Finset (Face D)))) p := by
    intro i j a eq
    exact (h.2 a.2.2 eq).elim (fun k => a.1 (Finset.mem_singleton.mpr k.1))
      (fun k => a.2.1 (Finset.mem_singleton.mpr k.2))
  exact ⟨p,reopen (Finset.singleton_subset_iff.mpr m) t,t⟩

end
end Sphere
end FourColor.Augment.Local.Straight
