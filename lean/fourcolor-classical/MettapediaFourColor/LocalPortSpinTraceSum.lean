import MettapediaFourColor.LocalPortSpinPotential

/-!
# The same equations on the finite cap and on every seam
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

open Port.Dual
open Binary.Restore
namespace Mix
open Tally.Triad
variable {n : ℕ} {H : SimpleGraph (Point n)} {p q : Point n → Ink}

def Matches (p q : Ink) (u v : Fin 5 → Ink) := p + q = sumDiff u v

/-- Check each listed edge once, irrespective of how many vertex pairs there are. -/
theorem listed {V : Type} (l : Edges V) (w : V → Ink) (u : Fin 5 → V → Ink)
    (ok : l.all (fun e => decide (w e.1 + w e.2 =
      sumDiff (fun s => u s e.1) (fun s => u s e.2))) = true) :
    ∀ e ∈ l, Matches (w e.1) (w e.2) (fun s => u s e.1) (fun s => u s e.2) :=
  by
    unfold Matches
    intro e h
    exact of_decide_eq_true (List.all_eq_true.mp ok e h)

theorem first_edges : ∀ e ∈ (core ++ chosen),
    Matches (headValue e.1) (headValue e.2) (fun s => first s e.1) (fun s => first s e.2) :=
  listed (core ++ chosen) headValue first (by decide +kernel)

theorem strip_edges : ∀ e ∈ strip,
    Matches (bandValue e.1) (bandValue e.2) (fun s => bandInput s e.1)
      (fun s => bandInput s e.2) :=
  listed strip bandValue bandInput (by decide +kernel)

theorem final_edges : ∀ i, Matches (headValue (baseEnd i)) topValue
    (fun s => first s (baseEnd i)) lastColour := by
  unfold Matches
  decide +kernel

theorem rim_edges : ∀ i, headValue 0 + headValue (lip i) =
    dye (subtotal fun s => spoke (first s (lip i))) := by decide +kernel

end Mix

end
end FourColor.Augment.Local.Port.Vertex.Spin
