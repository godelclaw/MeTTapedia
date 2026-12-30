import MettapediaFourColor.LocalPortSwirlFork

/-!
# A complete joint colouring beyond all linear combinations of the orbit
-/
namespace FourColor.Augment.Local.Port.Vertex.Swirl
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Tally Tally.Triad

open Cube Loom
open Spin (wire Stable pull Solitary)
open Port.Dual Binary.Restore
variable {H : SimpleGraph Pt} {u v : Pt} {p q : Pt → Ink}

open Tally.Triad.Strand
namespace Fork

def seed : Gram.Spot source where
  i := 0
  j := site 3
  k := site 4
  ij := circle.center 3
  jk := circle.rim 3
  ki := (circle.center 4).symm

theorem clear (d : Bool) : ¬ Conflict (offset (field 0)) (field 1) (offset (field 2)) seed d := by
  apply (works.resolved (thin_shifts circle order (input 0))
    (thin_shifts circle order (input 2))).clear
  cases d <;> change Crosses _ seed <;> unfold Crosses <;> decide +kernel

/-- All three inputs come from the blocked orbit. Selecting components
produces a regular field where no global coefficients work. -/
theorem strict :
    (∀ t : Time, ReflTransGen (Solitary outside Rim) (before 0) (raw t)) ∧
    (∀ c, ¬ Regular source (combine field c)) ∧
    (∀ d, ¬ Conflict (offset (field 0)) (field 1) (offset (field 2)) seed d) ∧
    Vertex.Proper source paint ∧
    ∀ ⦃i j⦄, source.Adj i j → paint i + paint j =
      Triad.decode (Strand.splice (offset (field 0)) (field 1) (offset (field 2))
        west east) i j := by
  refine ⟨visit limits,?_,clear,works.complete⟩
  exact no_regular (F := field) (fun t => normalized_input (visit limits t))

end Fork

end
end FourColor.Augment.Local.Port.Vertex.Swirl
