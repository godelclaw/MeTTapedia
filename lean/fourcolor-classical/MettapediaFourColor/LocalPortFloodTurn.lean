import MettapediaFourColor.LocalPortFloodAllOpposite

/-!
# One turn with a direct filling or a continuation for every possible return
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
open FourColor.Augment.Local.Port.Wheel.Partition.Rim566566 (shell)
open Crown (ink)
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
variable {n k : ℕ} [NeZero k] (L : Layout n k)

/-- Each pair gives a new rim word and a filling (hub first).
The other words refer to independently proved strategies. -/
abbrev Replies (w d : ℕ) (i : Fin k) (fill : List (ℕ × ℕ)) (later : List ℕ) :=
  ink d ≠ 0 ∧ Turn (digits w) (ink d) i ∧
  (fill.all fun e => decide (L.Good (digits e.1) (ink (e.2 / 10^(n+5))) (digits e.2))) = true ∧
  ∀ j, GoodEnd (digits w) (ink d) i j →
    Give (digits w) (ink d) i j i j (((fill.map Prod.fst) ++ later).map digits)

theorem one_turn (w d : ℕ) (i : Fin k) (fill : List (ℕ × ℕ)) (later : List ℕ)
    (test : Replies L w d i fill later)
    (next : ∀ v ∈ later, Reaches L.Ready (digits v)) : Reaches L.Ready (digits w) := by
  obtain ⟨nz,first,all,plan⟩ := test
  refine singleCut nz first plan ?_
  intro v m
  obtain ⟨a,p,rfl⟩ := List.mem_map.mp m
  rcases List.mem_append.mp p with h|h
  · obtain ⟨e,q,rfl⟩ := List.mem_map.mp h
    exact stop ⟨_,_,of_decide_eq_true (List.all_eq_true.mp all _ q)⟩
  exact next a h

end Flood

end
end FourColor.Augment.Local.Port.Height
