import MettapediaFourColor.StraightBlinkGain
import MettapediaFourColor.LocalPortTriadBlock

/-!
# Three exterior fields at every pentagon and their joint obstruction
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
open Port.Dual.Moment.Chamber.SideBit
variable {k : Fin 5 → Face D} {q r : Face D → Ink}

theorem triad_disk (row : RimAt B x k) : Blink.Disk H x k :=
  Blink.disk (geometry D sph (unique_edges D sph g six.1) g six) row
    (fun {_ _} a => at_hub D sph (unique_edges D sph g six.1) g a (by decide))

theorem triad_repair (row : RimAt B x k) (t : Triad.Triple H x k p q r)
    {a : Ink} (nz : a ≠ 0) (b : Junction.Balanced (Triad.Demands (holeAt H x) k p q r a)) :
    ∃ p' c, Vertex.Route (holeAt H x) p p' ∧ Triad.Triple H x k p' q r ∧
      Vertex.Proper H c ∧ ∀ ⦃i j⦄, (H).Adj i j → c i + c j = Triad.edge x p' q r i j :=
  Triad.repair sph g (show ReadsGraph D H from fun _ _ => Iff.rfl)
    (triad_disk D sph g six row) t nz b

include state in
theorem triad_gain (row : RimAt B x k) (t : Triad.Triple H x k p q r)
    {a : Ink} (nz : a ≠ 0) (b : Junction.Balanced (Triad.Demands (holeAt H x) k p q r a)) :
    ∃ w, Better G s w := by
  obtain ⟨_,_,_,_,ok,_⟩ := triad_repair D sph g six row t nz b
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  exact gain_of_tait g state (inc.colour sph g ok)

include state in
theorem triad_pair (row : RimAt B x k) (t : Triad.Triple H x k p q r)
    (atMostOne : ∀ i j, Unanimous D x p q r i → Unanimous D x p q r j → i = j) :
    ∃ w, Better G s w := by
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  rcases Triad.pair sph g inc (triad_disk D sph g six row) t with ⟨_,ok,_⟩|⟨i,j,e,b,c⟩
  · exact gain_of_tait g state (inc.colour sph g ok)
  exact (e (atMostOne i j b c)).elim

include state in
theorem triad_supply (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) :
    (∃ w, Better G s w) ∨ ∀ (x : Face D), (H).degree x = 5 →
      ∃ k, RimAt B x k ∧ (∃ o, Vertex.Proper (holeAt H x) o) ∧
      (∀ o, Vertex.Proper (holeAt H x) o → ∀ j, ∃ p, Triad.Choice H x k o j p) ∧
        Triad.Block D H x k := by
  refine or_iff_not_imp_left.mpr fun no x dx => ?_
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  have miss : ¬ ∃ c, Vertex.Proper H c := fun ⟨_,h⟩ =>
    no (gain_of_tait g state (inc.colour sph g h))
  have pos : 0 < ((H).neighborFinset x).card :=
    by rw [card_neighborFinset_eq_degree,dx]; decide
  obtain ⟨y,hy⟩ := Finset.card_pos.mp pos
  have link := ((H).mem_neighborFinset _ _).mp hy
  obtain ⟨k,row,_⟩ := RimAt.around (geometry D sph (unique_edges D sph g six.1) g six) dx link
  have a := triad_disk D sph g six row
  obtain ⟨m,hm,tm⟩ := (inc _ _).mp link
  obtain ⟨f,single⟩ := all m.fst m.snd m.adj
  obtain ⟨o,read⟩ := Port.Dual.integrate D sph g (entry single)
  have d := inc.defect (m := m) sph g single read
  rw [hm,tm] at d
  exact ⟨k,row,⟨o,(Blink.faulty d).1⟩,fun o ok =>
    ((Triad.blocked sph g inc a o ok).resolve_left miss).1,Triad.limit sph g inc a miss⟩


end
end Sphere
end FourColor.Augment.Local.Straight
