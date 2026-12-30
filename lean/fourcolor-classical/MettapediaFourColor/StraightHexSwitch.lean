import MettapediaFourColor.HexTurnMixed
import MettapediaFourColor.StraightHexTurn

/-!
# Joint component choices in the actual face dual
-/
open Mettapedia.GraphTheory.FourColor
namespace FourColor.HexTurn

theorem Layout.colour {V A I J : Type} [Finite V] [Fintype I] [Finite J] [DecidableEq A]
    {G : SimpleGraph V} {D : V → Prop} {l t : V → F2} {c : V → A}
    {a b : I → Fin 3 → V} {s : J → Fin 3 → V} {k : I → Shape}
    (h : Layout G D a b k) (alt : Alternates D l a b) (tiling : Tiling G D a b s)
    (e : Exterior G D l t c)
    (ra : Room Finset.univ (pool (labels c a))) (rb : Room Finset.univ (pool (labels c b))) :
    G.Colorable 4 := by
  obtain ⟨_,_,_,_,ok⟩ := h.realize alt tiling e ra rb
  exact ok.four

end FourColor.HexTurn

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
  (g : Geometry G)
include g
local notation "H" => (dual D sph)

variable {s : V → F2} {U : Finset V} (state : Narrow G s U)

open HexTurn

variable {T : Face D → Prop} {t : Face D → F2}

variable {A I J : Type} [Fintype I] [Finite J] [DecidableEq A]
  {l : Face D → F2} {c : Face D → A} {a b : I → Fin 3 → Face D}
  {j : J → Fin 3 → Face D} {k : I → Shape}

theorem mixed_pocket_tait (h : Layout H T a b k) (alt : Alternates T l a b)
    (tiling : Tiling H T a b j) (e : Exterior H T l t c)
    (ra : Room Finset.univ (pool (labels c a))) (rb : Room Finset.univ (pool (labels c b))) :
    TaitColorable G := by
  obtain ⟨_,_,p,_,ok⟩ := h.realize alt tiling e ra rb
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  exact inc.colour sph g (q := p) (fun _ _ h => ok _ h)

include state in
theorem mixed_pocket_gain (h : Layout H T a b k) (alt : Alternates T l a b)
    (tiling : Tiling H T a b j) (e : Exterior H T l t c)
    (ra : Room Finset.univ (pool (labels c a))) (rb : Room Finset.univ (pool (labels c b))) :
    ∃ r, Better G s r :=
  gain_of_tait g state (mixed_pocket_tait D sph g h alt tiling e ra rb)

end
end Sphere
end FourColor.Augment.Local.Straight
