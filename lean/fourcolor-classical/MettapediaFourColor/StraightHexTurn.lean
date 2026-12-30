import MettapediaFourColor.HexTurnChart
import MettapediaFourColor.LocalPortTriadFlow
import MettapediaFourColor.StraightCubeGain

/-!
# Simultaneous filling on the actual dual yields a strict improvement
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
  (g : Geometry G)
include g
local notation "H" => (dual D sph)

variable {s : V → F2} {U : Finset V} (state : Narrow G s U)

open HexTurn

variable {T : Face D → Prop} {t : Face D → F2}

theorem turn_level (packed : Packed H T) (cov : Covered H T) :
    ∃ l, Level H T l := by
  let f (i j : Face D) : Ink := (tick H T i j, 0)
  have sym : ∀ i j, f i j = f j i := by
    intro i j
    simp only [f,tick_symm _ _ i j]
  have ok : Vertex.Tally.Triad.Integrable H f := by
    intro i j k ij jk ki
    apply Prod.ext
    · change tick H T i j + (tick H T j k + tick H T k i) = 0
      rw [← add_assoc, tick_closed packed cov i j k ij jk ki]
    change (0 : F2) + (0 + 0) = 0
    simp
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  obtain ⟨p,hp⟩ := FaceCut.integrate D sph g (Vertex.Tally.Triad.closed sph g inc sym ok)
  refine ⟨fun i => (p i).1,?_⟩
  intro i j e
  obtain ⟨d,rfl,rfl⟩ := (inc _ _).mp e
  exact congrArg Prod.fst ((hp d).trans (Vertex.Tally.Triad.along f sym d))

theorem turn_tait (packed : Packed H T) (cov : Covered H T) (ok : Matches H T t) :
    TaitColorable G := by
  obtain ⟨l,u⟩ := turn_level D sph g packed cov
  obtain ⟨p,_,v⟩ := (extends_iff packed u).mpr ok
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  exact inc.colour sph g (q := p) (fun _ _ h => v _ h)

include state
theorem turn_gain (packed : Packed H T) (cov : Covered H T) (ok : Matches H T t) :
    ∃ r, Better G s r :=
  gain_of_tait g state (turn_tait D sph g packed cov ok)

theorem mixed_turn_gain (packed : Packed H T) (cov : Covered H T) (varied : Mixed H T) :
    ∃ r, Better G s r :=
  turn_gain D sph g state packed cov varied.matches

theorem triple_turn_gain (deg : ∀ x, T x → (H).degree x = 5)
    (link : ∀ x, T x → HexTurn.Link H x) (tr : Triples H T)
    (cov : Covered H T) (m : VariedTriples H T) :
    ∃ r, Better G s r :=
  mixed_turn_gain D sph g state (packed_of_triples deg link tr) cov m.mixed

theorem balanced_turn_gain {I A B : Type} [Fintype I] [Fintype B] [DecidableEq A]
    (packed : Packed H T) (cov : Covered H T) (h : Chart I A B (Face D))
    (inc : h.Includes H T) (pair : Paired h.first h.second)
    (room : Room Finset.univ (pool h.first)) (tie : Tied h.second)
    (card : Fintype.card B = Fintype.card I + 1) : ∃ r, Better G s r := by
  obtain ⟨_,m⟩ := inc.balanced pair.closed room tie card
  exact turn_gain D sph g state packed cov m

end
end Sphere
end FourColor.Augment.Local.Straight
