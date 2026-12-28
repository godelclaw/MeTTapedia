import MettapediaFourColor.LocalPortDiameterSpin

/-!
# Three reversible tests on the same set of exterior fields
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

abbrev Middle (H : SimpleGraph W) (z : Fin 6 → W) (q : W → Ink) :=
  Through H q z (ink 2) 1 4

abbrev Last (H : SimpleGraph W) (z : Fin 6 → W) (q : W → Ink) :=
  Through H q z (ink 1) 2 5

theorem spin_chains (H : SimpleGraph W) (q : W → Ink) :
    chains H (spin q) (ink 3) = chains H q (ink 1) ∧
    chains H (spin q) (ink 1) = chains H q (ink 2) := by
  constructor
  · ext i j
    exact and_congr_right (fun _ => (show ∀ x y, cycle x + cycle y = ink 3 ↔
      x+y = ink 1 by decide +kernel) _ _)
  ext i j
  exact and_congr_right (fun _ => (show ∀ x y, cycle x + cycle y = ink 1 ↔
    x+y = ink 2 by decide +kernel) _ _)

def warp (f : (W → Ink) → W → Ink) := (spin ∘ spin) ∘ f ∘ spin

variable [Finite W]

theorem third_axis (s : Arena H z p) :
    Toggle (Home H z p) (Last H z) (warp (motion H (rot z))) := by
  refine (main_axis (arena_rot s)).pull spin (spin ∘ spin) spin_three spin_three
    (fun _ => spin_home s) (fun _ => spin_back s) ?_
  intro x
  rw [Axis,Through,(spin_chains H x).1]
  rfl

theorem second_axis (s : Arena H z p) :
    Toggle (Home H z p) (Middle H z) (warp (warp (motion H (rot (rot z))))) := by
  have t := third_axis (arena_rot s)
  refine t.pull spin (spin ∘ spin) spin_three spin_three
    (fun _ => spin_home s) (fun _ => spin_back s) ?_
  intro x
  rw [Last,Through,(spin_chains H x).2]
  exact ⟨fun h => h.symm,fun h => h.symm⟩

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
