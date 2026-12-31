import MettapediaFourColor.LocalPortConfluenceSpill
import MettapediaFourColor.StraightConfluenceTree
import MettapediaFourColor.StraightTriadMobile

/-!
# An order on pentagonal requests

On a map without improvement every nonempty set of pentagons
has a member that cannot feed another member of that set.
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

include g geo

open Port.Dual.Rolling.Confluence

open Surround.Pay.Singles Surround.Pay.Singles.Flower

omit g geo in
theorem count_max {C : Finset (Face D)} (nonempty : C.Nonempty) (low : Tested H C)
    (loads : Loads R (mass H)) :
    ∃ x ∈ C, ∀ y ∈ C, ∀ u v, (H).Adj x u → (H).Adj y v → mass H y v ≤ mass H x u := by
  have nbr (x : ↥C) : ∃ t, (H).Adj x.val t := by
    have := low x x.property
    exact ((H).degree_pos_iff_exists_adj _).mp (by omega)
  choose f hf using nbr
  obtain ⟨x, _, mx⟩ := Finset.exists_max_image (Finset.univ : Finset ↥C)
    (fun z => mass H z.val (f z)) (by
      obtain ⟨a,ma⟩ := nonempty
      exact ⟨⟨a,ma⟩,Finset.mem_univ _⟩)
  refine ⟨_,x.property,fun y my u v hu hv => ?_⟩
  rw [loads.five (low x x.property) hu (hf x),loads.five (low y my) hv (hf ⟨y,my⟩)]
  exact mx ⟨y,my⟩ (Finset.mem_univ _)

variable (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
  {r : V → F2} {U : Finset V} (state : Narrow G r U) (fail : ¬∃ q, Better G r q)

include all state fail

theorem feeding_increases {x y : Face D} (f : Feeds R x y) :
    ∃ i j, (H).Adj x i ∧ (H).Adj y j ∧ mass H x i < mass H y j := by
  obtain ⟨S,u,v,l,m,t,side⟩ := f
  let P := fun _ : Face D → Ink => True
  have no : ∀ w, P w → ¬ Vertex.Proper H w := fun _ _ z => fail (from_colour D sph g state z)
  have st : Stable (erase H S) P := .all _
  have ok : Triple.Blocked R S P := ⟨basic_atlas D sph uniq g geo,st,no⟩
  have pos := (opening_loads D sph uniq g geo all state fail).pos
  have pos' : ∀ ⦃i j⦄, (H).Adj i j → 0 < Moment.count P H i j := by
    intro i j a
    rw [count_all]
    exact pos a
  obtain ⟨e,grow⟩ := t.more ok (confluence_balance D sph uniq g geo st no) pos' side
  refine ⟨u,v,e,t.root_adj,?_⟩
  simpa only [atEdge,P,count_all] using grow

theorem confluence_sink {C : Finset (Face D)} (nonempty : C.Nonempty) (low : Tested H C) :
    ∃ x ∈ C, ∀ y ∈ C, ¬ Feeds R x y := by
  obtain ⟨x,mx,top⟩ := count_max D sph uniq nonempty low
    (opening_loads D sph uniq g geo all state fail)
  refine ⟨x,mx,fun y my f => ?_⟩
  obtain ⟨u,v,e,t,grow⟩ := feeding_increases D sph uniq g geo all state fail f
  exact grow.not_ge (top y my u v e t)

theorem pin_terminal {F : Face D → Face D} {T : Finset (Face D)}
    (net : Network H F T) :
    ∃ x ∈ claimants H F T, (∀ y ∈ claimants H F T, ¬ Feeds R x y) ∧ Packing H F T x := by
  have m := net.many
  obtain ⟨x,mem,top⟩ := confluence_sink D sph uniq g geo all state fail
    (C := claimants H F T) (Finset.card_pos.mp (by omega))
    (fun _ p => net.minimal.low _ (Finset.mem_filter.mp p).1)
  exact ⟨x,mem,top,net.start x mem⟩

end
end Sphere
end FourColor.Augment.Local.Straight
