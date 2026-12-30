import MettapediaFourColor.StraightTriadGain
import MettapediaFourColor.LocalPortTriadObstruction

/-!
# Five fields at one pentagon or a sum over arbitrary openings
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
open Port.Vertex.Tally
open Port.Vertex.Tally.Triad
variable {k : Fin 5 → Face D} {A : Fin 5 → Face D → Ink}
  {I : Type} [Fintype I] {F : I → Face D → Face D → Trit} {c : I → Trit}

include state in
omit six in
theorem sum_gain (hf : ∀ t, Conserves H (F t)) (sym : ∀ t i j, F t i j = F t j i)
    (test : ∀ ⦃i j l⦄, (H).Adj i j → (H).Adj j l → (H).Adj l i →
      ∑ t, c t * orientation (F t) i j l ≠ 0) : ∃ w, Better G s w := by
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  have now : Regular H (combine F c) := by
    intro i j l a b d
    rw [weighted_spin]
    exact test a b d
  obtain ⟨_,ok,_⟩ := (realises sph g inc (weighted hf c) (Triad.reflect sym c)).mpr now
  exact gain_of_tait g state (inc.colour sph g ok)

theorem five_exact (row : RimAt B x k) (t : ∀ i, Input H x k i (A i)) :
    Realised H (fieldSum x A Triad.alternating) ↔ Margin (holeAt H x) A :=
  five_sum sph g (show ReadsGraph D H from fun _ _ => Iff.rfl)
    (triad_disk D sph g six row) t

include state in
theorem five_field_gain (row : RimAt B x k) (t : ∀ i, Input H x k i (A i))
    (m : Margin (holeAt H x) A) : ∃ w, Better G s w := by
  obtain ⟨_,ok,_⟩ := (five_exact D sph g six row t).mpr m
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  exact gain_of_tait g state (inc.colour sph g ok)

def CommonZeros (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
    (g : Geometry G) (six : CubicDualInternallySixConnected G) :=
  Triad.Across D (dual D sph) ∧
  ∀ x : Face D, (dual D sph).degree x = 5 → ∃ z,
    RimAt (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) x z ∧
      (∃ o, Vertex.Proper (holeAt (dual D sph) x) o) ∧
      (∀ o, Vertex.Proper (holeAt (dual D sph) x) o →
        ∃ A : Fin 5 → Face D → Ink, ∀ i, Vertex.Route (holeAt (dual D sph) x) o (A i) ∧
          Input (dual D sph) x z i (A i)) ∧
      Triad.Block D (dual D sph) x z ∧ Triad.Trapped D (dual D sph) x z

include state in
theorem sum_supply (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) :
    (∃ w, Better G s w) ∨ CommonZeros D sph g six := by
  refine or_iff_not_imp_left.mpr fun no => ?_
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  have none : ¬ ∃ b, Vertex.Proper H b := fun ⟨_,ok⟩ =>
    no (gain_of_tait g state (inc.colour sph g ok))
  refine ⟨Triad.across sph g inc none,fun x deg => ?_⟩
  obtain ⟨z,row,start,_,block⟩ :=
    (triad_supply D sph g six state all).resolve_left no x deg
  have disk := triad_disk D sph g six row
  refine ⟨z,row,start,fun p a => select_five disk a ?_,block, cannot_five sph g inc none disk⟩
  rintro ⟨_,_,ok⟩
  exact none ⟨_,ok⟩


end
end Sphere
end FourColor.Augment.Local.Straight
