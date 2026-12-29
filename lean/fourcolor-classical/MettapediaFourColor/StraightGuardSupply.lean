import MettapediaFourColor.StraightTrailGain

/-!
# The guard obstruction holds on geometrically supplied contacts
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

open Port.Vertex.Pinned Port.Vertex.Trail

include state in
theorem guard_gain (h : disk.Chart B z) (ok : Vertex.Proper (disk.chartGraph H z) p)
    (w : p ∘ z ∘ disk.rim = doubleWord)
    (clear : ¬Joint (disk.chartGraph H z) p (z ∘ disk.rim)) :
    ∃ t, Better G s t := by
  have cut := plate_plane D sph g six h room Star.Double.joined
  have win : Vertex.Pinned.Escape (disk.chartGraph H z) p (z ∘ disk.rim) :=
    Classical.byContradiction fun no => clear (Vertex.Pinned.locked cut.divides ok w no)
  obtain ⟨q,t,f⟩ := win
  exact trail_gain D sph g six state h room Star.Double.joined ok
    ⟨_,Star.Double.possible f,(Vertex.Trail.two cut ok).mpr ⟨q,t,rfl⟩⟩

theorem guard_supply (d : (H).Adj x y) (l : (H).degree x = 5) (r : (H).degree y = 5) :
    ∃ z, disk.Chart B z ∧ z (0 : Fin 8) = x ∧ z (1 : Fin 8) = y ∧
      Function.Injective z ∧
      ∀ p, Vertex.Proper (disk.chartGraph H z) p →
        (∃ q, Vertex.Route (disk.chartGraph H z) p q ∧ Vertex.Proper H q) ∨
        (∃ q, Vertex.Route (disk.chartGraph H z) p q ∧ q ∘ z = Star.Double.sample ∧
          Rigid H z q ∧ Wide H z q ∧
          Joint (disk.chartGraph H z) q (z ∘ disk.rim) ∧ ¬Admits H disk z q) := by
  obtain ⟨z,h,e,f,inj,supply⟩ := cube_supply D sph g six d l r
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  have cut := plate_plane D sph g six h room Star.Double.joined
  refine ⟨z,h,e,f,inj,?_⟩
  intro p ok
  rcases supply p ok with done|⟨q,path,u,t,wide⟩
  · exact .inl done
  have good := Vertex.route_proper ok path
  have refute : ¬Admits H disk z q := by
    intro paths
    have repair := (trail_iff D sph g six h room Star.Double.joined good).mp paths
    obtain ⟨v,pv,gap⟩ := (short_iff geo h good).mp repair
    exact nine_iff.mp (wide v pv).1 gap
  have word : q ∘ z ∘ disk.rim = doubleWord := by
    change (q ∘ z) ∘ disk.rim = _
    rw [u]
    funext j
    fin_cases j <;> rfl
  refine .inr ⟨q,path,u,t,wide,Vertex.Pinned.locked cut.divides good word ?_,refute⟩
  rintro ⟨a,b,c⟩
  exact refute ⟨_,Star.Double.possible c,(Vertex.Trail.two cut good).mpr ⟨a,b,rfl⟩⟩

end
end Sphere
end FourColor.Augment.Local.Straight
