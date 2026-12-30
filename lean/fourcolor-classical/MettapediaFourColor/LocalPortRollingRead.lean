import MettapediaFourColor.LocalPortRollingGrow

/-!
# The same embedded triple is the exit of one step and the entry of the next
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {a b c d e : W}

variable {H : SimpleGraph W} {n : ℕ}

def remove {k : ℕ} (G : SimpleGraph W) (p : Fin k → W) :=
  erase G (fun x => ∃ j, p j = x)

omit [Finite W] [G.LocallyFinite] in
theorem le_remove {k : ℕ} {S : W → Prop} {p : Fin k → W}
    (inside : ∀ i, S (p i)) : erase G S ≤ remove G p := by
  intro i j h
  exact ⟨fun ⟨l, e⟩ => h.1 (e ▸ inside l), fun ⟨l, e⟩ => h.2.1 (e ▸ inside l), h.2.2⟩

theorem read_seed (geo : WheelGeometricDomain.Data R) (plane : Plane R)
    (native : Native R seed ![a, b, c, d, e]) (shared : H ≤ remove G ![a, b, c, d, e]) :
    ribbon.Trace H G 0 (window G ![c, d, e]) := by
  obtain ⟨z, ch, fixed⟩ := native
  have drawn := seed_ready.draw geo plane ch
  have join := Frame.attached geo start_checks ch drawn
  rw [fixed, show ![a, b, c, d, e] ∘ start.leave = ![c, d, e] by
    funext i; fin_cases i <;> rfl] at join
  rw [← fixed] at shared
  exact .first (Frame.located drawn shared) join

theorem read_move (geo : WheelGeometricDomain.Data R) (plane : Plane R)
    (native : Native R move ![a, b, c, d]) (shared : H ≤ remove G ![a, b, c, d])
    (t : ribbon.Trace H G n (window G ![a, b, c])) :
    ribbon.Trace H G (n+1) (window G ![b, c, d]) := by
  obtain ⟨z, ch, fixed⟩ := native
  have drawn := move_ready.draw geo plane ch
  have back := Frame.attached geo before_checks ch drawn
  have forward := Frame.attached geo after_checks ch drawn
  rw [fixed, show ![a, b, c, d] ∘ before.leave = ![a, b, c] by
    funext i; fin_cases i <;> rfl] at back
  rw [fixed, show ![a, b, c, d] ∘ after.leave = ![b, c, d] by
    funext i; fin_cases i <;> rfl] at forward
  rw [← fixed] at shared
  exact .next t (Frame.located drawn shared) back forward

theorem read_stop (geo : WheelGeometricDomain.Data R) (plane : Plane R)
    (native : Native R stop ![a, b, c, d]) (shared : H ≤ remove G ![a, b, c, d]) :
    ∃ Z : Window W 9, ribbon.Finish H G (window G ![a, b, c]) Z ∧
      Z.graph = remove G ![a, b, c, d] := by
  obtain ⟨z, ch, fixed⟩ := native
  have drawn := stop_ready.draw geo plane ch
  have join := Frame.attached geo finish_checks ch drawn
  rw [fixed, show ![a, b, c, d] ∘ finish.leave = ![a, b, c] by
    funext i; fin_cases i <;> rfl] at join
  rw [← fixed] at shared
  exact ⟨openWindow G z, ⟨Frame.located drawn shared, join⟩, congrArg (remove G) fixed⟩

end
end FourColor.Augment.Local.Port.Dual.Rolling
