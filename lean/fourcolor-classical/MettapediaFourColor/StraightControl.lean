import MettapediaFourColor.StraightRequestFit
import MettapediaFourColor.StraightUnlock

/-!
# Exact exterior response for any four requests around a rigid quotient
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

namespace Strip
variable (s : Strip G 1)

open Rigid Window

def CompleteControl (s : Strip G 1) (t : s.Seat) (p : V → Ink) :=
  ∀ d : Ink, d ≠ 0 → ∀ m : Fin 4 → Ink, (∀ i, m i = 0 ∨ m i = d) →
    let w := s.window t
    (w.Allowed p d m ↔
      ∃ moves : List V, moves.length ≤ 4 ∧
        ∀ i, perform s.opened d p moves (w.tip i) = p (w.tip i) + m i) ∧
    (w.Allowed p d m ↔ ∃ z, Window.Walk s.opened p z d ∧
      ∀ i, z (w.tip i) = p (w.tip i) + m i)

variable {s} (t : s.Seat) {q : s.Label → Ink}

/-- A colouring of one actual contracted map either fills unchanged,
or gives the entire relation on the reopened tips. -/
theorem control [Finite V] (ok : Vertex.Proper s.quotient q)
    (solid : Solid s.quotient q)
    (room : s.opened.edgeSet.ncard + 16 ≤ 3 * Nat.card V) :
    s.FixedOutside q ∨ s.CompleteControl t (q ∘ s.label) := by
  by_cases bad : s.FixedOutside q
  · exact .inl bad
  right
  intro d nz m pick
  let w := s.window t
  let p := q ∘ s.label
  obtain ⟨proper,pair⟩ := exposed t (s.read q ok)
  have disc := unlock t ok solid bad room
  have ub := (three_tints t ok bad).2.1
  have law : w.Allowed p d m ↔ Consistent s.opened p d w.tip m :=
    ⟨compatible proper pair ub nz (disc.1 d nz) disc.2,Window.necessary pair⟩
  have short := law.trans (prescribed proper pick [0,1,2,3] (by decide))
  refine ⟨short,?_,?_⟩
  · intro a
    obtain ⟨moves,_,answer⟩ := short.mp a
    exact ⟨_,perform_walk moves,answer⟩
  rintro ⟨z,e,h⟩
  exact law.mpr (consistent_of_walk proper e h)

theorem on_sphere [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [G.LocallyFinite]
    {R : Data G} (sphere : SphericalSixStarSupply.Sphere G R)
    (five : G.degree (s.c 0) = 5) (six : G.degree (s.c 1) = 6)
    (ok : Vertex.Proper s.quotient q) (solid : Solid s.quotient q) :
    s.FixedOutside q ∨ s.CompleteControl t (q ∘ s.label) :=
  control t ok solid (opening_count t five six (surface_count sphere).le)

end Strip

end
end FourColor.Augment.Local.Straight
