import MettapediaFourColor.LocalPortArcOneSix
import MettapediaFourColor.LocalPortArcTwoSix
import MettapediaFourColor.LocalPortTileSeven

/-!
# A repair for each order of the tight arcs

Read position zero as the petal that remains in the exterior.
Going backwards round the other six positions gives the shortened
layouts. Only two repair proofs are needed.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
namespace Arc.Seven

theorem Run556555.solve : Repairs Run556555.pins Run556555.shell :=
  mirror firstMirror (by decide +kernel) Run555655.solve

theorem Run655655.solve : Repairs Run655655.pins Run655655.shell :=
  mirror secondMirror (by decide +kernel) Run556556.solve

def ArcAt {k : ℕ} [NeZero k] (p : Index 2 → ℕ) (O : Layout 2 k) :=
  ∀ i, i ≠ last 2 → p (-(i + 1)) = O.width i + 4

theorem order {k : ℕ} [NeZero k] {p : Index 2 → ℕ} {O : Layout 2 k}
    (a : p 1 = O.width 5 + 4) (b : p 2 = O.width 4 + 4)
    (c : p 3 = O.width 3 + 4) (d : p 4 = O.width 2 + 4)
    (e : p 5 = O.width 1 + 4) (f : p 6 = O.width 0 + 4) : ArcAt p O := by
  intro i
  fin_cases i
  · exact fun _ => f
  · exact fun _ => e
  · exact fun _ => d
  · exact fun _ => c
  · exact fun _ => b
  · exact fun _ => a
  · exact fun h => (h rfl).elim

theorem read {p : Index 2 → ℕ} (h : Tile.SingleSix p ∨ Tile.DoubleSix p) :
    ArcAt p Run555655.shell ∨ ArcAt p Run556555.shell ∨
    ArcAt p Run556556.shell ∨ ArcAt p Run655655.shell := by
  rcases h with ⟨a,b,⟨c,d⟩|⟨c,d⟩,e,f⟩|⟨a,b,c,d,e,f⟩|⟨a,b,c,d,e,f⟩
  · exact .inr (.inl (order a b c d e f))
  · exact .inl (order a b c d e f)
  · exact .inr (.inr (.inr (order a b c d e f)))
  · exact .inr (.inr (.inl (order a b c d e f)))

end Arc.Seven
end
end FourColor.Augment.Local.Port.Wheel
