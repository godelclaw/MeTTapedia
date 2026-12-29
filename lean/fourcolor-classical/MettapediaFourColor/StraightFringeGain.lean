import MettapediaFourColor.LocalPortFringeField
import MettapediaFourColor.StraightLevyResidual
import MettapediaFourColor.StraightCreditGain

/-! # A connected group of pentagons with up to nine pentagons elsewhere -/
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
open Curvature.Levy

theorem fringe_windows : Fringe.Windows B := by
  intro x k nz z big ring
  apply at_hub D sph (unique_edges D sph g six.1) g ring
  intro i eq
  have n := congrArg Fin.val eq
  rw [Fin.val_add,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < k)] at n
  by_cases b : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt b] at n
    by_cases v : i.val + 1 + 1 < k
    · rw [Nat.mod_eq_of_lt v] at n; omega
    rw [show i.val + 1 + 1 = k by omega,Nat.mod_self] at n
    omega
  rw [show i.val+1=k by omega,Nat.mod_self,zero_add,Nat.mod_eq_of_lt (by omega : 1 < k)] at n
  omega

theorem fringe_remove {x} (few : (Curvature.remote H (basin B x)).card < 10) :
    ∃ p, Vertex.Proper (Moment.erase H (· = x)) p := by
  let shared := unique_edges D sph g six.1
  let a := geometry D sph shared g six
  exact Fringe.arrive a (fringe_windows D sph g six)
    (Port.Height.Flood.connected D sph).preconnected (dual_euler D sph g six) few
    (basic_atlas D sph shared g a) (seven_cuts D sph shared g) (star_cuts D sph shared g a)

theorem fringe_open (k : Curvature.Together H s) (sub : s ⊆ Fives H)
    (few : (Curvature.remote H s).card < 10) : OpenNear D sph s := by
  rintro x ⟨y,e⟩
  obtain ⟨m,v⟩ := mem_spokesIn.mp e
  exact fringe_remove D sph g six (lt_of_le_of_lt (Finset.card_le_card
    (Fringe.monotone (Fringe.contains B k sub m v))) few)

/-- With no more than nine outside fives, the sphere supplies both
the repair and an actual field on its punctured exterior. -/
theorem fringe_colour (sub : s ⊆ Fives H) (linked : ((H).induce (s : Set _)).Preconnected)
    (closed : Ray.Closed H s) (few : (Fives H \ s).card < 10) : TaitColorable G := by
  let a := geometry D sph (unique_edges D sph g six.1) g six
  let k := together_of_induce linked
  by_cases large : 3 < s.card
  · have remote : (Curvature.remote H s).card < 10 := by
      refine lt_of_le_of_lt (Finset.card_le_card ?_) few
      intro x m
      obtain ⟨t,n,f,_⟩ := Finset.mem_filter.mp m
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨t,f⟩,n⟩
    exact levy_solve D sph g six sub (fringe_open D sph g six k sub remote) closed
      (Levy.ten a (Port.Height.Flood.connected D sph).preconnected (dual_euler D sph g six)
        k sub closed large few)
  have size := Finset.card_sdiff_add_card_eq_card sub
  have cap := Ray.capacity (G := H) a (dual_euler D sph g six)
  have low (x) : ¬7 ≤ (H).degree x := by
    have := Finset.single_le_sum (f := fun h => 2 * ((H).degree h - 6))
      (s := Finset.univ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    omega
  exact eleven_large_tait D sph g six (fun a _ big => (low a big).elim)
    (by simp [LargeFaces,low])

theorem fringe_gain (sub : s ⊆ Fives H) (linked : ((H).induce (s : Set _)).Preconnected)
    (closed : Ray.Closed H s) (few : (Fives H \ s).card < 10)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) : ∃ q, Better G r q :=
  gain_of_tait g state (fringe_colour D sph g six sub linked closed few)

end
end Sphere
end FourColor.Augment.Local.Straight
