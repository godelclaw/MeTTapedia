import MettapediaFourColor.LocalPortThreeFivesWeights

/-!
# Sum the six connected graph inequalities for one order of the colours
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Ternary
namespace ThreeFives
open EvenWheelBoundaryReading

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k : Fin 6}

open Vertex


attribute [local instance] Classical.propDecidable
variable {S : Finset W}

def board (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) (a b : Ink)
    (x : W) := row a b (p x) (tags H p z a x)

def selected (S : Finset W) (w : W → Fin 6 → Bool) (t : Fin 6) :=
  S.filter fun x => w x t = true

theorem Rigid.paid (h : Rigid H z S p) (ring : ∀ i, H.Adj (z i) (z (i + 1)))
    (f : Free a) (g : Free b) (ne : a ≠ b) (t : Fin 6) :
    Paid H (selected S (board H p z a b) t) := by
  have fresh (l : Fin 3) : Paid H (S.filter fun x =>
      member a b (p x) (tags H p z a x) l = true) := by
    have eq : (S.filter fun x => member a b (p x) (tags H p z a x) l = true) =
        takePair S (Vertex.flip H p a (z (corner l))) 0 b :=
      Finset.filter_congr fun _ m => h.read m f g ne l
    rw [eq]
    exact h.new_pair f g ne (corner_tip l)
  have old (d : Ink) (hd : d ≠ one) :
      Paid H (S.filter fun x => decide (p x = one ∨ p x = d) = true) := by
    simpa [takePair] using h.odd_pair ring d hd
  fin_cases t
  · exact old 0 (by decide)
  · exact old a f.2
  · exact old b g.2
  · exact fresh 0
  · exact fresh 1
  · exact fresh 2

theorem rows_sum {α : Type} (s : Finset α) (w : α → Fin 6 → Bool) :
    (∑ i, (selected s w i).card) = ∑ x ∈ s, score (w x) := by
  simp only [score_eq]
  rw [Finset.sum_comm (s := s)]
  apply Finset.sum_congr rfl
  intro i _
  simp [wt,selected]

theorem arc_sum (H : SimpleGraph W) (S : Finset W) (w : W → Fin 6 → Bool) :
    (∑ i, (arcs H (selected S w i)).card) =
      ∑ e ∈ arcs H S, score (fun i => w e.1 i && w e.2 i) := by
  rw [← rows_sum]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext e
  simp [selected,arcs]
  tauto

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
