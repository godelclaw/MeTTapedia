import MettapediaFourColor.StraightBinaryGain
import MettapediaFourColor.LocalPortBinaryDeck

/-!
# Joint sector obstructions and gains on an actual opened pair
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

open Vertex.Binary

variable {ι : Type} {X Y : Face D → F2}

theorem sector_switch (h : disk.Chart B z) (ok : Vertex.Proper (disk.chartGraph H z) p)
    (a : Has (disk.chartGraph H z) p X) (f : Vertex.Binary.Fits (disk.chartGraph H z) X Y)
    {t : Face D → Face D → F2}
    (law : Tracks.Coherent (disk.chartGraph H z) X t) :
    ∃ Z, Vertex.Route (disk.chartGraph H z) p (pair X Z) ∧
      Tracks.Realizes (disk.chartGraph H z) t Y Z := by
  let geo := geometry D sph (unique_edges D sph g six.1) g six
  have int := plate_integrates D sph (unique_edges D sph g six.1) g geo h room Star.Double.joined
  exact law.route int.1 ok a f

/-- At each opening, each hidden sector contributes an independent bit
of edge data, in addition to the forced copies at the other rim words. -/
theorem hidden_pair [Fintype ι] (h : disk.Chart B z)
    (ok : Vertex.Proper (disk.chartGraph H z) p) (a : Has (disk.chartGraph H z) p X)
    (f : Vertex.Binary.Fits (disk.chartGraph H z) X Y)
    (rim : pair X Y ∘ z ∘ disk.rim = pair west hinge)
    {w : ι → Face D} (hid : Hidden (disk.chartGraph H z) (z ∘ disk.rim) X w) :
    (∃ q, Vertex.Route (disk.chartGraph H z) p q ∧ Vertex.Proper H q) ∨
      2 ^ Fintype.card ι * 108 ≤ (sheets (disk.chartGraph H z) p).card := by
  let geo := geometry D sph (unique_edges D sph g six.1) g six
  by_cases win : ∃ q, Vertex.Route (disk.chartGraph H z) p q ∧
      Chamber.Fill (q ∘ z ∘ disk.rim)
  · obtain ⟨q,r,k⟩ := win
    obtain ⟨v,c,e⟩ := h.restore geo room (Vertex.route_proper ok r) (possible k)
    exact .inl ⟨v,r.trans (fill_erased (G := H) (I := disk.support z) e),c⟩
  have trap : Trapped (disk.chartGraph H z) (z ∘ disk.rim) p := fun q r k => win ⟨q,r,k⟩
  exact .inr (hid.many (plate_plane D sph g six h room Star.Double.joined) ok trap a f rim)

include state in
theorem hidden_gain [Fintype ι] (h : disk.Chart B z)
    (ok : Vertex.Proper (disk.chartGraph H z) p) (a : Has (disk.chartGraph H z) p X)
    (f : Vertex.Binary.Fits (disk.chartGraph H z) X Y)
    (rim : pair X Y ∘ z ∘ disk.rim = pair west hinge)
    {w : ι → Face D} (hid : Hidden (disk.chartGraph H z) (z ∘ disk.rim) X w)
    (small : (sheets (disk.chartGraph H z) p).card < 2 ^ Fintype.card ι * 108) :
    ∃ t, Better G s t := by
  rcases hidden_pair D sph g six h ok a f rim hid with ⟨_,_,u⟩ | size
  · have inc : ReadsGraph D H := fun _ _ => Iff.rfl
    exact gain_of_tait g state (inc.colour sph g u)
  exact (not_le_of_gt small size).elim

end
end Sphere
end FourColor.Augment.Local.Straight
