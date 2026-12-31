import MettapediaFourColor.LocalPortGapRequest

/-!
# Closing whole groups of component returns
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

namespace Band

namespace Returning

variable {s : Axis} {P : Word (k + 1) → Prop} {m : ℕ}

/-- Each group of requests may be handled independently. -/
def batch (k : ℕ) [NeZero k] (s : Axis) (m : ℕ) (is : List (Fin (k + 1))) :=
  someOf is (request s m)

theorem batch_sound (prior : Sound P m) (hs : s ∈ axes) (is : List (Fin (k + 1))) :
    Sound P (batch k s m is) := by
  intro w hw ok seen
  obtain ⟨i,_,hit⟩ := (seen_some _ _ _).mp seen
  exact request_sound prior hw ok hs hit

theorem more {r : ℕ} (a : Sound P m) (b : Sound P r) : Sound P (m ||| r) := by
  intro w hw ok seen
  rcases (seen_or _ _ _).mp seen with x|x
  · exact a w hw ok x
  exact b w hw ok x

def update (k : ℕ) [NeZero k] (m : ℕ) (s : Axis) :=
  m ||| batch k s m (List.finRange (k + 1))

theorem update_sound (a : Sound P m) (hs : s ∈ axes) : Sound P (update k m s) :=
  more a (batch_sound a hs _)

def cycle (k : ℕ) [NeZero k] (m : ℕ) := axes.foldl (update k) m

theorem cycle_sound (prior : Sound P m) : Sound P (cycle k m) := by
  unfold cycle
  suffices ∀ xs : List Axis, (∀ a ∈ xs, a ∈ axes) → Sound P (xs.foldl (update k) m) from
    this axes (fun _ a => a)
  intro xs
  induction xs generalizing m with
  | nil => simp [prior]
  | cons s xs ih =>
    intro sub
    exact ih (update_sound prior (sub _ (.head _))) (fun _ h => sub _ (.tail _ h))

end Returning

end Band
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
