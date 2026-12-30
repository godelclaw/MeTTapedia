import MettapediaFourColor.HexTurnInitial
import MettapediaFourColor.StraightHexPaths

/-!
# One bipartite transversal per edge and two compatible transversals for gain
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

variable {I : Type} {t : I → Fin 8 → Face D}
  {l : Face D → F2} {s : V → F2} {U : Finset V} (state : Narrow G s U)


variable (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
include all

theorem transversal_at_edge {x y : Face D} (xy : (H).Adj x y) :
    MissEdge H x y := by
  obtain ⟨p,hp⟩ := open_edge D sph g xy all
  exact miss_edge (geometry D sph (unique_edges D sph g six.1) g six) hp xy

theorem hits_iff_colour : TwoHits H ↔ ∃ p, Vertex.Proper H p := by
  constructor
  · intro h
    obtain ⟨l,r,a,b,five⟩ := h.halves
    exact halves_colour D sph g six all a b five
  rintro ⟨p,hp⟩
  have h : HexTurn.Proper H p := fun _ _ e => hp e
  exact h.twoHits

include state in
theorem hits_gain (h : TwoHits H) : ∃ q, Better G s q := by
  obtain ⟨l,r,a,b,five⟩ := h.halves
  exact halves_gain D sph g six state all a b five

include state in
theorem obstruction_at_fives (fail : ¬∃ q, Better G s q) :
    (∀ ⦃x y⦄, (H).Adj x y → MissEdge H x y) ∧ (∀ x, ¬Plate.Twins H x) ∧
    ∀ S T, Transversal H S → Transversal H T →
      ∃ x, 6 ≤ (H).degree x ∧ (S x ↔ T x) := by
  refine ⟨fun _ _ => transversal_at_edge D sph g six all,?_,?_⟩
  · intro x a
    obtain ⟨_,h⟩ := four_twins D sph g six all a
    exact fail (from_colour D sph g state h)
  intro S T a b
  by_contra! no
  apply fail
  apply hits_gain D sph g six state all
  refine ⟨S,T,a,b,?_⟩
  intro x e
  have low : 5 ≤ (H).degree x :=
    (geometry D sph (unique_edges D sph g six.1) g six).minimum_degree x
  have n := no x (by omega)
  tauto

end
end Sphere
end FourColor.Augment.Local.Straight
