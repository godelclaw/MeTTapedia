import MettapediaFourColor.LocalPortLayout

/-!
# Naming three boundary colours by legal exchanges

The two adjacent positions immediately following the first seam
are both unselected in the mixed cases. Their colours and the
colour chosen for the contraction are distinct. Hence they can
be named 1, 2 and 0, retaining a whole-component history.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k : ℕ} [NeZero k]
open Crown (ink name band)

def relabel (a b c : Ink) : Ink → Ink :=
  let f := fun y => name (b+a+(0,1)) (y+a)
  let t : Ink := if f c = (1,0) then 0 else (0,1)
  fun y => name t (f y)

theorem labels (a b c : Ink) (ab : b ≠ a) (ac : c ≠ a) (bc : b ≠ c) :
    relabel a b c a = 0 ∧ relabel a b c b = ink 1 ∧ relabel a b c c = ink 2 ∧
    ∀ x y, relabel a b c x = relabel a b c y ↔ x = y := by
  revert a b c
  decide +kernel

theorem naming {W : Type} [Finite W] {H : SimpleGraph W} {p : W → Ink}
    (ok : Vertex.Proper H p) (a b c : Ink) : Vertex.Route H p (relabel a b c ∘ p) := by
  let f := fun y => name (b+a+(0,1)) (y+a)
  let t : Ink := if f c = (1,0) then 0 else (0,1)
  have first := Crown.paint ok (b+a+(0,1)) a
  have second := Crown.paint (Vertex.route_proper ok first) t 0
  simp only [add_zero] at second
  exact first.trans second

namespace Layout
variable (L : Layout n k) (T : Set (Index n))

def Mark (j : Fin k) := ∃ i ∈ T, L.start i = j

theorem normalized (free : ¬ L.Mark T 1) (next : ¬ L.Mark T 2)
    (test : ∀ w : Word k, Proper w → L.Entry T w 0 →
      w 1 = ink 1 → w 2 = ink 2 → Reaches L.Ready w) : L.Solves T := by
  intro w ok a entry W _ H z ring p good e
  have ab : w 1 ≠ a := mt (entry 1).mp free
  have ac : w 2 ≠ a := mt (entry 2).mp next
  have bc : w 1 ≠ w 2 := by simpa only [one_add_one_eq_two] using ok 1
  let f := relabel a (w 1) (w 2)
  obtain ⟨zero,one,two,inj⟩ := labels a (w 1) (w 2) ab ac bc
  have proper : Proper (f ∘ w) := fun j h => ok j ((inj _ _).mp h)
  have ports : L.Entry T (f ∘ w) 0 :=
    fun j => (show f (w j) = 0 ↔ w j = a by rw [← zero]; exact inj _ _).trans (entry j)
  have path := naming good a (w 1) (w 2)
  obtain ⟨q,r,h⟩ := test (f ∘ w) proper ports one two ring _ (Vertex.route_proper good path)
    (congrArg (f ∘ ·) e)
  exact ⟨q,path.trans r,h⟩

end Layout
end
end FourColor.Augment.Local.Port.Wheel
