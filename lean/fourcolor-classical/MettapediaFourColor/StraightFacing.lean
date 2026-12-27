import MettapediaFourColor.StraightBalance
import MettapediaFourColor.StraightContact
import MettapediaFourColor.LocalPortMomentDisk

/-!
# The two links trace a single ordered seven-site boundary
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

namespace Strip
variable (s : Strip G 1)

open Dual.Moment ExceptionalCoreOrientation

def Inside (s : Strip G 1) (x : V) := x = s.c 0 ∨ x = s.c 1

structure Facing (s : Strip G 1) (R : Data G) : Prop where
  five : RimAt R (s.c 0) ![s.l 0,s.c 1,s.r 0,s.z,s.w]
  six : RimAt R (s.c 1) ![s.c 0,s.l 0,s.l 1,s.last,s.r 1,s.r 0]

theorem outside : s.opened = erase G s.Inside := by
  have same (i) : s.Off i ↔ ¬s.Inside i := by
    constructor
    · exact fun o h => h.elim (fun a => o 0 (by decide) a.symm) (fun a => o 1 le_rfl a.symm)
    intro h k a b
    interval_cases k
    · exact h (.inl b.symm)
    exact h (.inr b.symm)
  ext i j
  change _ ∧ s.Off i ∧ s.Off j ↔ ¬s.Inside i ∧ ¬s.Inside j ∧ G.Adj i j
  rw [same,same]
  tauto

namespace Facing
variable {s} {R : Data G} (t : s.Seat) (f : s.Facing R)
local notation "r" => Window.rim (window s t)

theorem outer (i) : ¬s.Inside (r i) := by
  have free {x} (a : s.Off x) : ¬s.Inside x := fun h =>
    h.elim (fun v => a 0 (by decide) v.symm) (fun v => a 1 le_rfl v.symm)
  fin_cases i
  exacts [free s.back_off.2.2,free (s.side 1 le_rfl).2,free (s.side 0 (by decide)).2,
    free s.back_off.1,free s.back_off.2.1,free (s.side 0 (by decide)).1,free (s.side 1 le_rfl).1]

include f in
theorem sector (i : Fin 7) : ∃ v, s.Inside v ∧ Corner R v (r (i+1)) (r i) := by
  have a : s.Inside (s.c 0) := .inl rfl
  have b : s.Inside (s.c 1) := .inr rfl
  fin_cases i
  exacts [⟨_,b,f.six.order 3⟩,⟨_,b,f.six.order 4⟩,⟨_,a,f.five.order 2⟩,
    ⟨_,a,f.five.order 3⟩,⟨_,a,f.five.order 4⟩,⟨_,b,f.six.order 1⟩,⟨_,b,f.six.order 2⟩]

include f in
theorem account {v x y} (e : s.Inside v) (a : ¬s.Inside x) (b : ¬s.Inside y)
    (turn : Corner R v y x) : ∃ i, r i = x ∧ r (i+1) = y := by
  rcases e with rfl|rfl
  · obtain ⟨i,u,l⟩ := f.five.account turn
    fin_cases i
    exacts [(b (.inr l.symm)).elim,(a (.inr u.symm)).elim,⟨2,u,l⟩,⟨3,u,l⟩,⟨4,u,l⟩]
  obtain ⟨i,u,l⟩ := f.six.account turn
  fin_cases i
  exacts [(a (.inl u.symm)).elim,⟨5,u,l⟩,⟨6,u,l⟩,⟨0,u,l⟩,⟨1,u,l⟩,(b (.inl l.symm)).elim]

end Facing

end Strip

end
end FourColor.Augment.Local.Straight
