import MettapediaFourColor.LocalPortFloodOrigin
import MettapediaFourColor.LocalPortDiameterToggle

/-!
# Turning the rim and turning the three names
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

def rot (z : Fin 6 → W) (i : Fin 6) := z (i+2)
def cycle (x : Ink) := if x = 0 then ink 1 else if x = ink 1 then ink 2 else
  if x = ink 2 then 0 else ink 3
def spin (q : W → Ink) := cycle ∘ q

theorem arena_rot (s : Arena H z p) : Arena H (rot z) p := by
  refine ⟨Port.Height.Flood.shift_divides s.disk 2,fun i => ?_,s.proper,?_⟩
  · rw [rot,rot,add_right_comm]
    exact s.ring _
  intro q h
  obtain ⟨r,t⟩ := s.read q h
  constructor
  · intro j
    simp only [Function.comp_apply,rot,add_right_comm j 1 2]
    exact r _
  change Pattern (q (z 2)) (q (z 3)) (q (z 4)) (q (z 5)) (q (z 0)) (q (z 1))
  simp only [Function.comp_apply] at t
  unfold Pattern at *
  split_ifs at * <;> grind

theorem spin_three (q : W → Ink) : spin (spin (spin q)) = q := by
  funext v
  exact (show ∀ x : Ink, cycle (cycle (cycle x)) = x by decide +kernel) _

theorem spin_route [Finite W] (hp : Vertex.Proper H q) : Vertex.Route H q (spin q) := by
  let f (x : Ink) := if x = ink 1 then ink 2 else if x = ink 2 then ink 1 else x
  have one : Vertex.Route H q (f ∘ q) := by
    refine translate hp (show ink 3 ≠ 0 by decide +kernel) (fun v => ?_) (fun i j _ => ?_)
    · exact (show ∀ x, x = f x ∨ x + ink 3 = f x by decide +kernel) _
    exact (show ∀ x y, x+y = ink 3 ↔ f x + f y = ink 3 by decide +kernel) _ _
  refine one.trans (translate (route_proper hp one) (show ink 1 ≠ 0 by decide +kernel)
    (fun v => ?_) (fun i j _ => ?_))
  · exact (show ∀ x, f x = cycle x ∨ f x + ink 1 = cycle x by decide +kernel) _
  exact (show ∀ x y, f x + f y = ink 1 ↔ cycle x + cycle y = ink 1 by decide +kernel) _ _

theorem spin_home [Finite W] (s : Arena H z p) (e : Home H z p q) :
    Home H (rot z) p (spin q) := by
  refine ⟨e.1.trans (spin_route (route_proper s.proper e.1)),?_⟩
  funext i
  change cycle ((q ∘ z) (i+2)) = w0 i
  rw [e.2]
  exact (show ∀ i, cycle (w0 (i+2)) = w0 i by decide +kernel) _

theorem spin_back [Finite W] (s : Arena H z p) (e : Home H (rot z) p q) :
    Home H z p (spin (spin q)) := by
  have t := spin_home (arena_rot (arena_rot s)) (spin_home (arena_rot s) e)
  have h : rot (rot (rot z)) = z := by
    funext j
    exact congrArg z ((show ∀ j : Fin 6, j+2+2+2 = j by decide +kernel) j)
  rwa [h] at t

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
