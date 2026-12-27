import MettapediaFourColor.LocalPortFloodOnly
import MettapediaFourColor.LocalPortPartitionOpposite

/-!
# Each neighbour of an isolated pentagon has the opposite profile or gives a repair
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable
  [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (d : H.Dart)
  (deg : H.degree d.fst = 6)
  (iso : Isolated H d.snd)
  (unique : ¬Paired H d.snd)
local notation "ray" => fun i : Index 1 => petal R d (-i)


include geo deg iso unique in
theorem opposed_profile (low : ∀ i, H.degree i ≤ 6) (blocked : ¬Plain H d.snd d.fst) :
    ∀ i : Index 1, H.degree (ray i) = Partition.Rim566566.shell.width i + 4 := by
  obtain ⟨y,h,e⟩ := blocked_witness iso d.adj.symm blocked
  obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic deg e
  have five : H.degree (ray (-j)) = 5 := by
    change H.degree (petal R d (- -j)) = 5
    rw [neg_neg]
    exact h.1
  have hit : H.degree (ray 3) = 5 := by
    rcases only_opposite geo d deg iso unique five with z|z
    · obtain rfl := neg_eq_zero.mp z
      exact (h.2.2.1 rfl).elim
    exact z ▸ five
  intro i
  by_cases z : i = 0
  · subst i; exact iso.1
  by_cases b : i = 3
  · subst i; exact hit
  have wide : Partition.Rim566566.shell.width i = 2 := by
    fin_cases i <;> first | contradiction | rfl
  have off : H.degree (ray i) ≠ 5 := fun f =>
    b ((only_opposite geo d deg iso unique f).resolve_left z)
  have sm : 5 ≤ H.degree (ray i) := geo.minimum_degree _
  have hi := low (ray i)
  rw [wide]
  omega

end Flood

end
end FourColor.Augment.Local.Port.Height
