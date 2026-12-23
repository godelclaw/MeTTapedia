import MettapediaFourColor.LocalPortPartition
import MettapediaFourColor.LocalPortOptions
import MettapediaFourColor.LocalPortRow

/-!
# Reading a partition in a common palette

Name the colours of the first edge 0 and 1. A further specified
position then has colour 0, 1 or 2. This convention is realized by
legal exterior exchanges. A direct answer gives the centre followed
by all petal colours in order.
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
open Crown (ink)
namespace Partition

variable {n s : ℕ} {J : Type} {L : Layout n (s + 2)} {a : Partition n (s + 2) J}

theorem palette (j : Fin (s + 2)) (test : ∀ w, Proper w → a.Entry w →
    w 0 = 0 → w 1 = ink 1 → w j ≠ ink 3 → Reaches L.Ready w) : a.Solves L := by
  intro w ok entry W _ H z ring p good e
  let f := relabel (w 0) (w 1) (w j)
  have read : f (w 0) = 0 ∧ f (w 1) = ink 1 ∧ f (w j) ≠ ink 3 ∧
      ∀ x y, f x = f y ↔ x = y := by
    have ne : w 0 ≠ w 1 := by simpa only [zero_add] using ok 0
    exact (show ∀ x y t : Ink, x ≠ y →
      let g := relabel x y t
      g x = 0 ∧ g y = ink 1 ∧ g t ≠ ink 3 ∧ ∀ u v, g u = g v ↔ u = v
      by decide +kernel) _ _ _ ne
  have proper : Proper (f ∘ w) := fun i h => ok i ((read.2.2.2 _ _).mp h)
  have ports : a.Entry (f ∘ w) :=
    fun i l b u v => congrArg f (entry i l b u v)
  have path := naming good (w 0) (w 1) (w j)
  obtain ⟨q,r,h⟩ := test (f ∘ w) proper ports read.1 read.2.1 read.2.2.1 ring _
    (Vertex.route_proper good path) (congrArg (f ∘ ·) e)
  exact ⟨q,path.trans r,h⟩

variable {k : ℕ} [NeZero k] (O : Layout n k)

abbrev Options (w : Word k) (fillings exceptions : List ℕ) :=
  (fillings.any fun d => decide (O.Good w (ink (d / 10^(n+5))) (digits d))) = true ∨
    (exceptions.any fun d => decide (∀ i, w i = digits d i)) = true

theorem options {w : Word k} {fillings exceptions : List ℕ}
    (ok : Options O w fillings exceptions)
    (other : ∀ d ∈ exceptions, Reaches O.Ready (digits d)) : Reaches O.Ready w := by
  rcases ok with h | h
  · obtain ⟨d,_,a⟩ := List.any_eq_true.mp h
    exact stop ⟨_,_,of_decide_eq_true a⟩
  obtain ⟨d,mem,e⟩ := List.any_eq_true.mp h
  rw [funext (of_decide_eq_true e)]
  exact other d mem

end Partition
end
end FourColor.Augment.Local.Port.Wheel
