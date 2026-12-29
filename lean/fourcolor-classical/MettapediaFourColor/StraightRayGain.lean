import MettapediaFourColor.LocalPortRayTwos
import MettapediaFourColor.StraightSeamCharge

/-! # Repair selected by three consecutive neighbours -/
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

open Curvature Port.Wheel.Parallel.Ternary.Window

variable {s : Finset (Face D)}

def OpenNear (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
    (s : Finset (Face D)) :=
  ∀ x, (spokesIn (dual D sph) s x).Nonempty →
    ∃ p, Vertex.Proper (Moment.erase (dual D sph) (· = x)) p

variable (sub : s ⊆ Fives (dual D sph)) (outside : OpenNear D sph s)
include sub outside

theorem ray_finish (shape : Ray.Row B s) : TaitColorable G := by
  obtain ⟨x,d,deg,lo,hi,ne,r,o,places⟩ := shape
  have t : r 0 ∈ s := places 0 (by rw [Fin.val_zero]; omega)
  obtain ⟨p,ok⟩ := outside x ⟨r 0,mem_spokesIn.mpr ⟨t,o.spoke 0⟩⟩
  obtain ⟨q,proper⟩ := run_field D sph g six deg o lo hi
    (fun i l => (Finset.mem_filter.mp (sub (places i l))).2) ok
  exact Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩))

theorem ray_clear (fail : ¬TaitColorable G) : Ray.Clear B s := by
  intro x m w o t u v
  obtain ⟨p,ok⟩ := outside x ⟨w 0,mem_spokesIn.mpr ⟨t,o.spoke 0⟩⟩
  let shared := unique_edges D sph g (And.left six)
  let a := geometry D sph shared g six
  have b : Matches (n := 0) crownFive (fun i => (H).degree (w (i + 4))) := by
    intro i
    fin_cases i
    · exact .inl rfl
    · exact .inr (Finset.mem_filter.mp (sub t)).2
    · exact .inr (Finset.mem_filter.mp (sub u)).2
    · exact .inr (Finset.mem_filter.mp (sub v)).2
    exact .inl rfl
  obtain ⟨q,proper⟩ := opening_window a (multi_disks D sph shared g a)
    (Finset.mem_filter.mp (sub m)).2 (o.add 4) crownFive_works b ok
  exact fail (Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩)))

theorem ray_solve (low : Ray.deficit H s < 24 + Ray.excess H s) : TaitColorable G :=
  ray_finish D sph g six sub outside (Ray.supply
    (geometry D sph (unique_edges D sph g six.1) g six) (dual_euler D sph g six) sub low)

theorem ray_charged (closed : Ray.Closed H s) (low :
    (Fives H \ s).card + (Ray.stalled H s).card + (Ray.twos H s).card < 12) :
    TaitColorable G := by
  by_contra fail
  have z := ray_clear D sph g six sub outside fail
  exact fail (ray_finish D sph g six sub outside (Ray.forks
    (geometry D sph (unique_edges D sph g six.1) g six) sub closed z
    (dual_euler D sph g six) low))

omit outside in
theorem ray_colour (linked : ((H).induce (s : Set _)).Preconnected)
    (few : (Curvature.remote H s).card < 6)
    (low : Ray.deficit H s < 24 + Ray.excess H s) : TaitColorable G :=
  ray_solve D sph g six sub (fun _ => seam_opening D sph g six
    (together_of_induce linked) sub few) low

omit outside in
theorem junction_colour (linked : ((H).induce (s : Set _)).Preconnected)
    (closed : Ray.Closed H s) (few : (Fives H \ s).card < 6)
    (low : (Fives H \ s).card + (Ray.twos H s).card < 12) : TaitColorable G := by
  let k := together_of_induce linked
  have remote : (Curvature.remote H s).card < 6 := by
    refine lt_of_le_of_lt (Finset.card_le_card ?_) few
    intro x m
    obtain ⟨a,b,c,_⟩ := Finset.mem_filter.mp m
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨a,c⟩,b⟩
  have start : OpenNear D sph s := fun _ => seam_opening D sph g six k sub remote
  by_contra fail
  have z := ray_clear D sph g six sub start fail
  exact fail (ray_finish D sph g six sub start (Ray.component
    (geometry D sph (unique_edges D sph g six.1) g six) sub closed z
    (dual_euler D sph g six) k few low))

omit six sub outside in
theorem ray_open (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) :
    OpenNear D sph s := by
  rintro h ⟨y,m⟩
  obtain ⟨p,u⟩ := open_edge D sph g (mem_spokesIn.mp m).2 all
  refine ⟨p,?_⟩
  intro i j e eq
  exact (u.2 e.2.2 eq).elim (fun k => e.1 k.1) (fun k => e.2.1 k.2)

omit outside in
theorem ray_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (low : Ray.deficit H s < 24 + Ray.excess H s) : ∃ q, Better G r q :=
  gain_of_tait g state (ray_solve D sph g six sub (ray_open D sph g all) low)

end
end Sphere
end FourColor.Augment.Local.Straight
