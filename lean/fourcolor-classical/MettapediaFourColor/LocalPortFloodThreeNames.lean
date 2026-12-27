import MettapediaFourColor.LocalPortFloodThreeTurns

/-!
# Choose the first of three alternating blocks before exchanging
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


abbrev AlternateChoice (w : Word 9) :=
  Partition.Options rim565656 w stops565656 stalls565656

def newStart (w : Word 9) (j : Fin 9) :=
  relabel (w j) (w (1+j)) (w (2+j)) ∘ (fun i => w (i+j))

theorem alternate_ready {w : Word 9} (j : Fin 9) (i : Index 1)
    (turn : Rebase rim565656 rim565656 i (-j))
    (ok : AlternateChoice (newStart w j)) : Reaches rim565656.Ready w := by
  intro V _ G z cuts p use agree
  let f := relabel (w j) (w (1+j)) (w (2+j))
  have step := naming use (w j) (w (1+j)) (w (2+j))
  obtain ⟨q,m,r⟩ := Partition.options _ ok turns565656 (shift_divides cuts j)
    _ (Vertex.route_proper use step)
    (congrArg (fun l : Word 9 => f ∘ (fun i => l (i+j))) agree)
  refine ⟨q,step.trans m,turn.ready (w := q ∘ z) ?_⟩
  rw [neg_neg]
  exact r

abbrev threeOptions (w : Word 9) :=
  AlternateChoice w ∨ AlternateChoice (newStart w 3) ∨ AlternateChoice (newStart w 6)

theorem alternate_solve {w : Word 9} (h : threeOptions w) : Reaches rim565656.Ready w := by
  rcases h with d|a|b
  · exact Partition.options _ d turns565656
  · exact alternate_ready 3 4 (by unfold Rebase Layout.Joined; decide +kernel) a
  exact alternate_ready 6 2 (by unfold Rebase Layout.Joined; decide +kernel) b

end Flood

end
end FourColor.Augment.Local.Port.Height
