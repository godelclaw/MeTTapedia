import MettapediaFourColor.StraightCoupledSum
import MettapediaFourColor.LocalPortTriadStrandRestore

/-!
# A blocked pentagon forces paired paths from every starting side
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
open Port.Vertex.Tally.Triad.Gram
open Port.Vertex.Tally.Triad.Strand
variable {k : Fin 5 → Face D} {A : Fin 5 → Face D → Ink}
  {a b c : Face D → Face D → Trit} {m : Fin 5}

include state in
omit six in
theorem strand_gain (ha : Conserves H a) (hb : Conserves H b)
    (hc : Conserves H c) (sa : ∀ i j, a i j = a j i)
    (sb : ∀ i j, b i j = b j i) (sc : ∀ i j, c i j = c j i)
    {r : Spot H} (h : Rooted a b c r) {d : Bool} (clean : ¬ Conflict a b c r d) :
    ∃ w, Better G s w := by
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  obtain ⟨_,ok,_⟩ := Strand.restore sph g inc ha hb hc sa sb sc h clean
  exact gain_of_tait g state (inc.colour sph g ok)

include state in
theorem strand_escape (row : RimAt B x k) (t : ∀ i, Input H x k i (A i))
    {d : Bool} (clean : ¬ Conflict (shifts x (A (m + 2))) (Triad.extend x (A m))
      (shifts x (A (m + 3))) (pivot (triad_disk D sph g six row) m) d) :
    ∃ w, Better G s w := by
  have disk := triad_disk D sph g six row
  have ok i := (t i).sums disk.toRing disk.cycle
  exact strand_gain D sph g state (offset_sum (ok _)) (ok _) (offset_sum (ok _))
    (offset_symm (mirrored _ _)) (mirrored _ _) (offset_symm (mirrored _ _))
    (standard disk (t _) (t _) (t _)) clean

include state in
theorem strand_supply (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) :
    (∃ w, Better G s w) ∨ ∀ x : Face D, (H).degree x = 5 → ∃ k, ∃ row : RimAt B x k,
      (∃ o, Vertex.Proper (holeAt H x) o) ∧
      (∀ o, Vertex.Proper (holeAt H x) o →
        ∃ A : Fin 5 → Face D → Ink, ∀ i, Vertex.Route (holeAt H x) o (A i) ∧
          Input H x k i (A i)) ∧
      ∀ A : Fin 5 → Face D → Ink, (∀ i, Input H x k i (A i)) →
      ∀ m d, Conflict (shifts x (A (m + 2))) (Triad.extend x (A m)) (shifts x (A (m + 3)))
        (pivot (triad_disk D sph g six row) m) d := by
  refine or_iff_not_imp_left.mpr fun no x dx => ?_
  obtain ⟨k,row,start,fields,_⟩ :=
    ((sum_supply D sph g six state all).resolve_left no).2 x dx
  refine ⟨k,row,start,fields,fun A t m d => ?_⟩
  exact Classical.byContradiction fun q => no (strand_escape D sph g six state row t q)

end
end Sphere
end FourColor.Augment.Local.Straight
