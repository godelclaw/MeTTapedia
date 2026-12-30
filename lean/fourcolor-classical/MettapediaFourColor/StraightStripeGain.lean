import MettapediaFourColor.StraightBlinkGain
import MettapediaFourColor.LocalPortBlinkThird

/-!
# Hexagon exits using single-centre disks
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


open Vertex.Binary.Restore
open Port.Vertex.Tally.Blink

variable {h : Face D} {r : Fin 6 → Face D}
  (row : RimAt (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) h r)
  (a : (dual D sph).degree (r 0) = 5) (b : (dual D sph).degree (r 1) = 5)
include row a b

theorem stripe_rows :
    ∃ z, Triangle.Rows B (r 0) (r 1) h z ∧ z 0 = r 5 ∧ z 4 = r 2 ∧ z 5 = r 3 ∧ z 6 = r 4 := by
  obtain ⟨z,f,l,j⟩ := Triangle.glue (geometry D sph (unique_edges D sph g six.1) g six) row a b
  have n : ExceptionalCoreOrientation.Corner B h (z 5) (z 4) := f.c.order 2
  rw [j] at n
  have k : z 5 = r 3 := ExceptionalCoreCollision.corner_left_unique n (row.order 2)
  have m : ExceptionalCoreOrientation.Corner B h (z 6) (z 5) := f.c.order 3
  rw [k] at m
  exact ⟨z,f,l,j,k,ExceptionalCoreCollision.corner_left_unique m (row.order 3)⟩

theorem stripe_repair (ok : Vertex.Proper (holeAt H h) p) (e : p (r 2) = p (r 4))
    (d : p (r 3) = p (r 5)) :
    ∃ q, Vertex.Route (erase H (Triangle.inside (r 0) (r 1) h)) p q ∧ Vertex.Proper H q := by
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  obtain ⟨z,f,u,j,k,l⟩ := stripe_rows D sph g six row a b
  apply Port.Vertex.Tally.Blink.alternating geo f
    (at_hub D sph (unique_edges D sph g six.1) g f.a (by decide))
    (at_hub D sph (unique_edges D sph g six.1) g f.b' (by decide)) ok
  · rw [j,l,e]
  rw [k,u,d]

include state in
theorem stripe_gain (ok : Vertex.Proper (holeAt H h) p) (e : p (r 2) = p (r 4))
    (d : p (r 3) = p (r 5)) : ∃ t, Better G s t := by
  obtain ⟨_,_,u⟩ := stripe_repair D sph g six row a b ok e d
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  exact gain_of_tait g state (inc.colour sph g u)

theorem stripe_exits (ok : Vertex.Proper (erase H (Triangle.inside (r 0) (r 1) h)) p) :
    let K := erase H (Triangle.inside (r 0) (r 1) h)
    (∃ q, Vertex.Route K p q ∧ Vertex.Proper H q) ∨
    (PortAt H K p (r 0) (r 1) ∧ PortAt H K p h (r 0) ∧ PortAt H K p h (r 1) ∧
      PortAt H K p h (r 2) ∧ PortAt H K p h (r 5) ∧
        (PortAt H K p h (r 3) ∨ PortAt H K p h (r 4))) := by
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  obtain ⟨z,f,u,j,k,l⟩ := stripe_rows D sph g six row a b
  rcases options geo f (at_hub D sph (unique_edges D sph g six.1) g f.a (by decide))
      (at_hub D sph (unique_edges D sph g six.1) g f.b' (by decide))
      (at_hub D sph (unique_edges D sph g six.1) g f.c (by decide)) ok with done|o
  · exact .inl done
  dsimp only
  rw [← u,← j,← k,← l]
  exact .inr ⟨o.middle,o.first,o.second,o.after,o.before,o.far⟩

include state in
theorem stripe_three_gain (c : (H).degree (r 2) = 5)
    (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) : ∃ t, Better G s t := by
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  obtain ⟨z,f,_,j,_,_⟩ := stripe_rows D sph g six row a b
  have ct : ExceptionalCoreOrientation.Corner B h (z 4) (r 1) := f.c.order 1
  have d : (H).degree (z 4) = 5 := j.symm ▸ c
  obtain ⟨w,endrow,a0,b1⟩ := RimAt.start geo d
    (ExceptionalCoreOrientation.Corner.rotate _ geo.triangular ct)
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  obtain ⟨m,hm,tm⟩ := (inc h (z 6)).mp (f.c.spoke 4)
  obtain ⟨q,one⟩ := all m.fst m.snd m.adj
  obtain ⟨p,read⟩ := integrate D sph g (entry one)
  have start := inc.defect (m := m) sph g one read
  rw [hm,tm] at start
  obtain ⟨_,_,ok⟩ := finish_third geo f
    (at_hub D sph (unique_edges D sph g six.1) g f.a (by decide))
    (at_hub D sph (unique_edges D sph g six.1) g f.b' (by decide))
    (at_hub D sph (unique_edges D sph g six.1) g f.c (by decide))
    endrow a0 b1 (at_hub D sph (unique_edges D sph g six.1) g endrow (by decide)) start
  exact gain_of_tait g state (inc.colour sph g ok)

end
end Sphere
end FourColor.Augment.Local.Straight
