import MettapediaFourColor.LocalPortArcRestore
import MettapediaFourColor.LocalPortOptions

/-!
# Reading a short open wheel in a common palette

Name the two colours on the first boundary edge. The two remaining
names can be interchanged by actual exchanges on the current exterior.
This lets a single strategy cover both choices.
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
variable {n s : ℕ}
namespace Arc

open Crown (ink band name)

variable (O : Layout n (s + 2)) {T : Set (Index n)}

theorem normalized (test : ∀ w : Word (s + 2), Proper w → Entry O T w →
    w 0 = 0 → w 1 = ink 1 → Reaches (Ready O) w) : Solves O T := by
  intro w ok entry W _ H z ring p good e
  let f := fun y => name (w 1 + w 0 + (0,1)) (y + w 0)
  have read : f (w 0) = 0 ∧ f (w 1) = ink 1 ∧ ∀ x y, f x = f y ↔ x = y := by
    have ne : w 0 ≠ w 1 := by simpa only [zero_add] using ok 0
    exact (show ∀ a b : Ink, a ≠ b →
      let g := fun y => name (b+a+(0,1)) (y+a)
      g a = 0 ∧ g b = ink 1 ∧ ∀ x y, g x = g y ↔ x = y by decide +kernel) _ _ ne
  have proper : Proper (f ∘ w) := fun j h => ok j ((read.2.2 _ _).mp h)
  have ports : Entry O T (f ∘ w) := fun j => (read.2.2 _ _).trans (entry j)
  have path : Vertex.Route H p (f ∘ p) := Crown.paint good _ _
  obtain ⟨q,r,h⟩ := test (f ∘ w) proper ports read.1 read.2.1 ring _
    (Vertex.route_proper good path) (congrArg (f ∘ ·) e)
  exact ⟨q,path.trans r,h⟩

theorem flip {w} (h : Reaches (Ready O) (name (ink 1) ∘ w)) : Reaches (Ready O) w := by
  intro W _ H z ring p ok eq
  have path := Crown.paint ok (ink 1) 0
  simp only [add_zero] at path
  obtain ⟨q,r,b⟩ := h ring _ (Vertex.route_proper ok path) (congrArg (name (ink 1) ∘ ·) eq)
  exact ⟨q,path.trans r,b⟩

variable (E : Layout 0 (s + 2))

abbrev Options (w : Word (s + 2)) (fillings exceptions : List ℕ) :=
  (fillings.any fun d => decide (Good E w (ink (d/100000)) (band d))) = true ∨
    (exceptions.any fun d => decide (∀ i, w i = digits d i)) = true

theorem options {w : Word (s + 2)} {fillings exceptions : List ℕ}
    (ok : Options E w fillings exceptions)
    (other : ∀ d ∈ exceptions, Reaches (Ready E) (digits d)) : Reaches (Ready E) w := by
  rcases ok with h | h
  · obtain ⟨d,_,a⟩ := List.any_eq_true.mp h
    exact stop ⟨_,_,of_decide_eq_true a⟩
  obtain ⟨d,mem,e⟩ := List.any_eq_true.mp h
  rw [funext (of_decide_eq_true e)]
  exact other d mem

end Arc
end
end FourColor.Augment.Local.Port.Wheel
