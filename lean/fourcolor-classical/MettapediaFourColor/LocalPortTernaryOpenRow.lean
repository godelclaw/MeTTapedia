import MettapediaFourColor.LocalPortTernaryExposed

/-!
# Reading an exposed wheel by the degrees before its last position
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Ternary

open EvenWheelBoundaryReading
variable {n : ℕ}

/-- The final position stays in the exterior. Nothing about its degree
is required for the exchange. -/
def OpenRow (d : Index n → ℕ) :=
  ∃ (s : ℕ) (O : Layout n (s + 2)), 0 < s ∧ Arc.Span O ∧
    (∀ i, i ≠ Arc.last n → d i = O.width i + 4) ∧
    ∀ w, Proper w → Reaches (Arc.Ready O) w

def arcLayout (s : ℕ) (f : Index n → ℕ) : Layout n (s+2) :=
  ⟨f,fun i => Arc.atSlot (Row.count f i.val)⟩

theorem open_by_width {d : Index n → ℕ} (s : ℕ) (f : Index n → ℕ) (pos : 0 < s)
    (ok : ∀ i, i ≠ Arc.last n → 0 < f i) (length : Row.count f (n+4) = s)
    (lengths : ∀ i, i ≠ Arc.last n → d i = f i + 4)
    (test : check (s+1) (sweep (s+1) (exposed (arcLayout s f)) (rounds (s+1) 3)) = 0) :
    OpenRow d :=
  ⟨s,arcLayout s f,pos,⟨ok,length,fun _ => rfl⟩,lengths,exposed_repair _ _ test⟩

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
