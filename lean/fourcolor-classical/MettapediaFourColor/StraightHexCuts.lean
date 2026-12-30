import MettapediaFourColor.HexTurnAllTurns
import MettapediaFourColor.StraightHexHits

/-!
# Component cuts at the actual single-edge openings
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood Port.Wheel.Parallel
attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open Surround

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (g : Geometry G) (six : CubicDualInternallySixConnected G)
include g six
local notation "H" => (dual D sph)
local notation "B" => (Port.Height.Flood.turn D sph (unique_edges D sph g (And.left six)))

open Vertex.Exchange Vertex.Exchange.Star.Double
open GoertzelV24TwoDefectParity


open HexTurn

variable {x y i u v : Face D} {l r p : Face D → F2} {s : V → F2} {U : Finset V}
  (state : Narrow G s U) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)

include all in
/-- A split with one faulty edge is supplied independently at each contact. -/
theorem fault_at (xy : (H).Adj x y) : ∃ a b, Fault H a b x y := by
  obtain ⟨f,w⟩ := open_edge D sph g xy all
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  obtain ⟨b,k⟩ := companion_exists geo f xy
  exact ⟨_,_,conflict_cut xy w k⟩

theorem reroute_exact (no : ∀ i, ¬Plate.Twins H i) (d : Fault H l p x y) :
    Reroute H l p x y ↔ Reserved H (fun j => (H).degree j = 5) l :=
  d.reroute_iff (geometry D sph (unique_edges D sph g six.1) g six)
    (pentagon_cuts D sph g six) no

include state

theorem reroute_gain (d : Fault H l p x y) (a : Reroute H l p x y) :
    ∃ r, Better G s r := by
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  obtain ⟨f,h,_⟩ := d.restore geo (pentagon_cuts D sph g six) a
  exact from_colour D sph g state (fun _ _ e => h _ e)

theorem one_string_gain (d : Fault H l p x y) (w : Wires H l r)
    (b : OneString H l r i) (t : TestAt H l r i u v)
    (k : Needs (Links H l r p) x y u v p) : ∃ q, Better G s q := by
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  obtain ⟨f,h,_⟩ := (d.one_string geo w b (pentagon_cuts D sph g six) t).mpr (.inr k)
  exact from_colour D sph g state (fun _ _ e => h _ e)

theorem locked_cut (fail : ¬∃ r, Better G s r) (d : Fault H l p x y)
    (w : Wires H l r) {k : Face D → F2} (a : FixedOn (Links H l r p) k)
    (e : k x ≠ k y) :
    ∃ i j, Along H l r i j ∧ Rejects H l r l 1 (p+k) i ∧ Rejects H l r r 1 (p+k) j := by
  by_contra no
  apply fail
  apply reroute_gain D sph g six state d
  refine ⟨Mark l r,w.turning (geometry D sph (unique_edges D sph g six.1) g six),?_⟩
  rw [turn_marks]
  exact ⟨k,a,e,fun i j f b c => no ⟨i,j,f,b,c⟩⟩

end
end Sphere
end FourColor.Augment.Local.Straight
