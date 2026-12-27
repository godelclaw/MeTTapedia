import MettapediaFourColor.LocalPortFloodReflectTie

/-!
# A word test allowing other positions of the same colour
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


variable {n k : ℕ} [NeZero k] {L M : Layout n k} {A B : Set (Fin k)}

def rim55666 : Layout 0 8 := ⟨![1,1,2,2,2], ![0,1,2,4,6]⟩

theorem Rebase.play {t : Index n} {s : Fin k} (f : Rebase L M t s)
    (marks : ∀ i ∈ A, i + -s ∈ B) (play : Accepts M A) : Accepts L B := by
  intro w ok a tie
  have prop : Proper (fun i => w (i + -s)) := by
    intro i
    change w (i + -s) ≠ w (i + 1 + -s)
    rw [add_right_comm i 1]
    exact ok _
  intro V _ G z cuts p use agree
  obtain ⟨q,m,r⟩ := play _ prop a (fun i m => tie _ (marks i m)) (shift_divides cuts (-s))
    p use (congrArg (fun l : Word k => fun i => l (i + -s)) agree)
  exact ⟨q,m,f.ready (w := q ∘ z) r⟩

abbrev Choice (L : Layout n k) (w : Word k) (fills words : List ℕ) :=
  Partition.Options L w fills words ∨
    Partition.Options L (relabel 0 (ink 1) (ink 3) ∘ w) fills words

theorem Choice.apply {fills words : List ℕ} {w : Word k}
    (c : Choice L w fills words) (done : Covers L words) : Reaches L.Ready w := by
  rcases c with a|a
  · exact Partition.options _ a done
  intro V _ G z ring p good e
  have path := naming good 0 (ink 1) (ink 3)
  obtain ⟨q,r,h⟩ := Partition.options _ a done ring _ (Vertex.route_proper good path)
    (congrArg (relabel 0 (ink 1) (ink 3) ∘ ·) e)
  exact ⟨q,path.trans r,h⟩

theorem name_edge (m : 0 ∈ A)
    (test : ∀ w : Word k, Proper w → (∀ i ∈ A, w i = 0) →
      w 1 = ink 1 → Reaches L.Ready w) : Accepts L A := by
  intro w ok a entry W _ H z ring p good e
  have ab : w 1 ≠ a := by
    rw [← entry _ m]
    simpa only [zero_add] using (ok 0).symm
  let f := relabel a (w 1) a
  have read : f a = 0 ∧ f (w 1) = ink 1 ∧ ∀ x y, f x = f y ↔ x = y :=
    (show ∀ x y : Ink, y ≠ x → let g := relabel x y x
      g x = 0 ∧ g y = ink 1 ∧ ∀ u v, g u = g v ↔ u = v by decide +kernel) _ _ ab
  have prop : Proper (f ∘ w) := fun j h => ok j ((read.2.2 _ _).mp h)
  have anchor (i) (t : i ∈ A) : (f ∘ w) i = 0 := (congrArg f (entry i t)).trans read.1
  have path := naming good a (w 1) a
  obtain ⟨q,r,h⟩ := test (f ∘ w) prop anchor read.2.1 ring _ (Vertex.route_proper good path)
    (congrArg (f ∘ ·) e)
  exact ⟨q,path.trans r,h⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
