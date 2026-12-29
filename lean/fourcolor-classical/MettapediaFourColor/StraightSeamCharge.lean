import MettapediaFourColor.LocalPortSeamSupply
import MettapediaFourColor.StraightRunGain
import MettapediaFourColor.StraightPoleLowStart

/-!
# No bound on degrees along a strip of fives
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
  (g : Geometry G)

local notation "H" => (dual D sph)

open Surround Port.Wheel Surround.EndCount
open BareRim Pentads
open Pentads.Curvature Port.Wheel.Parallel Port.Wheel.Parallel.Junction
open Surround.Hinge.Branch.Wide

variable (six : CubicDualInternallySixConnected G)
include g six

local notation "B" => (Port.Height.Flood.turn D sph (unique_edges D sph g (And.left six)))

open Curvature.Seam Port.Wheel.Parallel.Ternary.Window

variable {s : Finset (Face D)}
    (k : Curvature.Together (dual D sph) s) (sub : s ⊆ Fives (dual D sph))
    (few : (Curvature.remote (dual D sph) s).card < 6)
include k sub few

theorem seam_opening {x} (touch : (spokesIn H s x).Nonempty) :
    ∃ p, Vertex.Proper (Moment.erase H (· = x)) p := by
  obtain ⟨_,m⟩ := touch
  obtain ⟨a,e⟩ := mem_spokesIn.mp m
  exact basin_remove D sph g six (near_ready B k sub few a e)

theorem seam_large (strip : Curvature.Seam.Strip H s) (fail : ¬TaitColorable G) : Large H s := by
  intro x out touch pos
  let a := geometry D sph (unique_edges D sph g six.1) g six
  have min : 6 ≤ (H).degree x := by
    obtain ⟨_,m⟩ := touch
    obtain ⟨j,e⟩ := mem_spokesIn.mp m
    exact strip.border j e.symm out
  have : NeZero ((H).degree x) := ⟨by omega⟩
  obtain ⟨r,o,m⟩ := first_run a rfl touch pos
  have num := positive_boundary a touch pos
  have eq := valence (G := H) s x
  change (spokesIn H sᶜ x).card ≤ 3 at num
  change ∀ i, i.val < (spokesIn H s x).card → r i ∈ s at m
  by_contra ht
  obtain ⟨_,ok⟩ := seam_opening D sph g six k sub few touch
  obtain ⟨q,proper⟩ := run_field D sph g six rfl o min (by omega)
    (fun i l => strip.five (m i (by omega))) ok
  exact fail (Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩)))

theorem seam_shield (strip : Curvature.Seam.Strip H s) (fail : ¬TaitColorable G) : Shield H s := by
  intro v p y q high vp vy vq yp yq ne mp my mq
  let shared := unique_edges D sph g six.1
  let a := geometry D sph shared g six
  by_contra no
  have low (r) (e : (H).Adj y r) (vr : v ≠ r) : (H).degree r ≤ 6 :=
    le_of_not_gt fun h => no ⟨v,r,vr,vy.symm,high,e,h⟩
  obtain ⟨f,ok⟩ := basin_remove D sph g six (near_ready B k sub few mp yp)
  have openArc : Vertex.Proper (Arc.graph H y v) f := by
    intro x z e
    exact ok ⟨fun d => e.1 ⟨.inl d, d ▸ vy.ne.symm⟩,
      fun d => e.2.1 ⟨.inl d, d ▸ vy.ne.symm⟩,e.2.2⟩
  obtain ⟨z,_,proper⟩ := short_arc_route a (arc_disks D sph shared g a)
    vp vy vq yp yq ne (strip.five mp) (strip.five my) (strip.five mq) low openArc
  exact fail (Chamber.colour (D := D) (q := z) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩)))

omit k few in
theorem seam_split_of_open
    (opening : ∀ x, (spokesIn H s x).Nonempty →
      ∃ p, Vertex.Proper (Moment.erase H (· = x)) p)
    (hit : Split B s) : TaitColorable G := by
  have five : ∀ {p}, p ∈ s → (H).degree p = 5 := fun h => (Finset.mem_filter.mp (sub h)).2
  let shared := unique_edges D sph g six.1
  let a := geometry D sph shared g six
  obtain ⟨z,r,deg,o,h,m1,m2,m5,m6⟩ := hit
  obtain ⟨p,ok⟩ := opening z ⟨_,mem_spokesIn.mpr ⟨m1,o.spoke 1⟩⟩
  have win : Ternary.Window.Matches splitFan (fun i => (H).degree (r (i + 4))) := by
    intro i
    fin_cases i
    exacts [.inl rfl,.inr (five m5),.inr (five m6),.inr h,
      .inr (five m1),.inr (five m2),.inl rfl]
  obtain ⟨q,proper⟩ := opening_window a (multi_disks D sph shared g a) deg (o.add 4)
    splitFan_works win ok
  exact Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩))

omit k sub few in
theorem seam_tile_of_open
    (opening : ∀ x, (spokesIn H s x).Nonempty →
      ∃ p, Vertex.Proper (Moment.erase H (· = x)) p)
    (hit : Tile B s ∨ Tile (Plate.reflect B) s) : TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let a := geometry D sph shared g six
  suffices ∃ q, Vertex.Proper H q by
    obtain ⟨q,proper⟩ := this
    exact Chamber.colour (D := D) (q := q) sph g
      (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩))
  rcases hit with ⟨P,z,x,touch,law,c,⟨j,e⟩,_,cover,solve⟩|⟨P,z,x,touch,law,c,⟨j,e⟩,_,cover,solve⟩
  · obtain ⟨_,ok⟩ := opening x touch
    have d := plate_divides D sph shared g a c law.room law.joined
    exact opening_chart a law.room c d j e cover solve ok
  obtain ⟨_,ok⟩ := opening x touch
  have d := plate_divides D sph shared g a (c.backwards law.mirrored) law.reverse law.backward
  exact opening_chart (Plate.reflect_geo a) law.room c (Plate.back_disk d) j e cover solve ok

theorem seam_split (_strip : Curvature.Seam.Strip H s) (hit : Split B s) : TaitColorable G :=
  seam_split_of_open D sph g six sub (fun _ => seam_opening D sph g six k sub few) hit

theorem seam_tile (hit : Tile B s ∨ Tile (Plate.reflect B) s) : TaitColorable G :=
  seam_tile_of_open D sph g six (s := s) (fun _ => seam_opening D sph g six k sub few) hit

theorem seam_repair (n : s.Nonempty) (strip : Curvature.Seam.Strip H s) : TaitColorable G := by
  let a := geometry D sph (unique_edges D sph g six.1) g six
  have h := Curvature.Seam.supply a (Port.Height.Flood.connected D sph).preconnected
    (dual_euler D sph g six) k n strip few
  by_contra fail
  have u := h.resolve_left (not_not.mpr (seam_large D sph g six k sub few strip fail))
  have v := u.resolve_left (not_not.mpr (seam_shield D sph g six k sub few strip fail))
  exact fail (v.elim (seam_split D sph g six k sub few strip) (seam_tile D sph g six k sub few))

omit k sub few in
theorem seam_colour (linked : ((H).induce (s : Set _)).Preconnected)
    (n : s.Nonempty) (strip : Curvature.Seam.Strip H s) (other : (Fives H \ s).card < 6) :
    TaitColorable G := by
  refine seam_repair D sph g six (together_of_induce linked)
    (fun _ m => Finset.mem_filter.mpr ⟨Finset.mem_univ _,strip.five m⟩) ?_ n strip
  refine lt_of_le_of_lt (Finset.card_le_card ?_) other
  intro x m
  obtain ⟨a,b,c,_⟩ := Finset.mem_filter.mp m
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨a,c⟩,b⟩

omit k sub few in
theorem seam_gain (linked : ((H).induce (s : Set _)).Preconnected)
    (n : s.Nonempty) (strip : Curvature.Seam.Strip H s) (other : (Fives H \ s).card < 6)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) : ∃ q, Better G r q :=
  gain_of_tait g state (seam_colour D sph g six linked n strip other)
end
end Sphere
end FourColor.Augment.Local.Straight
