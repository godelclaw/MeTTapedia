import MettapediaFourColor.LocalPortCubeNative
import MettapediaFourColor.StraightStarSupply

/-!
# Using the four-frame obstruction on a supplied contact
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

open Port.Vertex.Cube

variable {s : V → F2} {U : Finset V} (state : Narrow G s U)
  {x y : Face D} {z : Fin 8 → Face D} {p : Face D → Ink}

/-- A test on an arbitrary exterior colouring of the prescribed form.
The second branch constrains all solutions, in any component. -/
theorem cube_pair (h : disk.Chart B z) (ok : Vertex.Proper (disk.chartGraph H z) p)
    (e : p ∘ z ∘ disk.rim = doubleWord) : Immediate H z p ∨ Rigid H z p := by
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  have int := plate_integrates D sph (unique_edges D sph g six.1) g geo h room Star.Double.joined
  exact decide_pair geo h int.1 ok e

theorem phase_pair (h : disk.Chart B z) (ok : Vertex.Proper (disk.chartGraph H z) p)
    (e : p ∘ z ∘ disk.rim = doubleWord) : DoubleStep H z p ∨ (Rigid H z p ∧ Wide H z p) := by
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  have int := plate_integrates D sph (unique_edges D sph g six.1) g geo h room Star.Double.joined
  exact two_or_five geo h int.1 int.2 ok e

include state in
/-- A simple geometric failure of either link gives strict gain.
Both centres are assigned in the same complete colouring. -/
theorem cube_gain (h : disk.Chart B z) (ok : Vertex.Proper (disk.chartGraph H z) p)
    (e : p ∘ z ∘ disk.rim = doubleWord)
    (miss : ¬Vertex.Cube.Linked (disk.chartGraph H z) p (z ∘ disk.rim)) :
    ∃ t, Better G s t := by
  rcases cube_pair D sph g six h ok e with ⟨_,_,_,out,_⟩|must
  · have inc : ReadsGraph D H := fun _ _ => Iff.rfl
    exact gain_of_tait g state (inc.colour sph g out)
  exact (miss must.1).elim

/-- The opening and the staggered test field can both be found.
An already successful exchange is retained as a complete solution. -/
theorem cube_supply (d : (H).Adj x y) (l : (H).degree x = 5) (r : (H).degree y = 5) :
    ∃ z, disk.Chart B z ∧ z (0 : Fin 8) = x ∧ z (1 : Fin 8) = y ∧
      Function.Injective z ∧
      ∀ p, Vertex.Proper (disk.chartGraph H z) p →
        (∃ q, Vertex.Route (disk.chartGraph H z) p q ∧ Vertex.Proper H q) ∨
        (∃ q, Vertex.Route (disk.chartGraph H z) p q ∧ q ∘ z = Star.Double.sample ∧
          (Rigid H z q ∧ Wide H z q)) := by
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  obtain ⟨z,h,e,f⟩ := Star.Double.read geo d l r
  have sep := plate_divides D sph (unique_edges D sph g six.1) g geo h room Star.Double.joined
  refine ⟨z,h,e,f,Star.Double.distinct geo h,?_⟩
  intro p ok
  rcases prescribed geo h sep ok with done|⟨q,path,u⟩
  · exact .inl done
  have order : q ∘ z ∘ disk.rim = doubleWord := by
    change (q ∘ z) ∘ disk.rim = _
    rw [u]
    funext j
    fin_cases j <;> rfl
  rcases phase_pair D sph g six h (Vertex.route_proper ok path) order with
    ⟨v,t,a,good,k⟩|need
  · obtain ⟨_,_,_,a,b⟩ := a
    have r := (a.route (Vertex.route_proper ok path)).trans (b.route a.2.1)
    exact .inl ⟨t,(path.trans r).trans (fill_erased (G := H) (I := disk.support z) k),good⟩
  exact .inr ⟨q,path,u,need⟩

end
end Sphere
end FourColor.Augment.Local.Straight
