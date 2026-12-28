import MettapediaFourColor.LocalPortDiameterSteps

/-!
# Changing the linkage while returning to the same named colours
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

namespace Diameter
open Vertex
attribute [local instance] Classical.propDecidable

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k l : Fin 6}

abbrev Moves := List (Ink × Fin 6)
def play (H : SimpleGraph W) (z : Fin 6 → W) (q : W → Ink) : Moves → W → Ink
  | [] => q
  | (a,i)::moves => play H z (Vertex.flip H q a (z i)) moves

abbrev six : Moves :=
  [(ink 3,0),(ink 1,0),(ink 2,0),(ink 3,1),(ink 1,5),(ink 3,1)]

theorem unplay (ok : Vertex.Proper H q) (z : Fin 6 → W) (moves : Moves) :
    play H z (play H z q moves) moves.reverse = q := by
  induction moves generalizing q with
  | nil => rfl
  | cons s moves ih =>
    obtain ⟨a,i⟩ := s
    have app (xs : Moves) (r : W → Ink) :
        play H z r (xs ++ [(a,i)]) = Vertex.flip H (play H z r xs) a (z i) := by
      induction xs generalizing r with
      | nil => rfl
      | cons s xs he => exact he _
    rw [List.reverse_cons,play,app,ih (flip_proper ok),undo ok]

abbrev Axis (H : SimpleGraph W) (z : Fin 6 → W) (q : W → Ink) :=
  Through H q z (ink 3) 0 3

theorem tick {q : W → Ink} (nz : a ≠ 0) (v : W) :
    Vertex.Step H q (Vertex.flip H q a v) := ⟨a,nz,v,rfl⟩

theorem travel (s : Arena H z p) (path : Vertex.Route H p q) (eq : q ∘ z = w0)
    (miss : ¬Axis H z q) :
    let r := play H z q six
    Vertex.Route H p r ∧ r ∘ z = w0 ∧ Axis H z r := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := checks
  have r1 := path.tail (show Vertex.Step H q (Vertex.flip H q (ink 3) (z 0)) from
    ⟨ink 3,by decide +kernel,z 0,rfl⟩)
  have w := (read_change s.ring eq g miss).trans (funext h)
  have v := reply s r1 w a
  have r2 := r1.tail (tick a.1.1 (z 0))
  have u := reply s r2 v b
  have r3 := r2.tail (tick b.1.1 (z 0))
  have t := reply s r3 u c
  have r4 := r3.tail (tick c.1.1 (z 1))
  have y := reply s r4 t d
  have r5 := r4.tail (tick d.1.1 (z 5))
  have r6 := r5.tail (tick e.1.1 (z 1))
  refine ⟨r6,reply s r5 y e,?_⟩
  have last := force s r5 y f
  simp only [Axis,Through,play]
  rwa [Moment.chains_eq (route_proper s.proper r5)]

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
