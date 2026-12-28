import MettapediaFourColor.LocalPortDiameterRows

/-!
# A single component suffices in the second round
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

namespace Barrier
open Moment.Chamber.Layer Moment.Chamber.Layer.Batch

/-- The mask may use both colour pairs in the necessary direction.
For sufficiency it is enough to use the component at one terminal. -/
abbrev Check (w : Word 6) (m : Fin 6 → Bool) :=
  Proper (changed w m) →
    let hit := Cases (bits w) (fun i j => m i ≠ m j)
    (Direct (changed w m) → hit) ∧ (Uniform w m → hit → Direct (changed w m))

set_option maxHeartbeats 2500000 in
-- Check the two implications over all initial pair choices and six switch bits.
set_option maxRecDepth 8192 in
private theorem check : ∀ a b c d : F2, ∀ e f g h k l : Bool,
    Check (template a b c d) ![e,f,g,h,k,l] := by
  unfold Check Cases Uniform
  decide +kernel

theorem row_check {w : Word 6} (ok : Proper w)
    (fixed : ∀ i, w0 i = w i ∨ w0 i + ink 3 = w i)
    (m : Fin 6 → Bool) : Check w m := by
  have t := check (bits w 0) (bits w 1) (bits w 3) (bits w 4)
    (m 0) (m 1) (m 2) (m 3) (m 4) (m 5)
  have read : ![m 0,m 1,m 2,m 3,m 4,m 5] = m := by funext i; fin_cases i <;> rfl
  rwa [← template_of w ok fixed,read] at t

end Barrier

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
