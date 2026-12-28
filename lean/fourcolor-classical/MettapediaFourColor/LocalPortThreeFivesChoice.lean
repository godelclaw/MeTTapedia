import MettapediaFourColor.LocalPortThreeFives

/-!
# Every surviving boundary can be requested in every class

Hold sites 0 and 5 fixed to distinct names. If a target is missed
by the first sweep, including just that one target among the
stopping words makes a single sweep exhaustive.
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

set_option maxRecDepth 8192
set_option Elab.async false

abbrev Test (t : Word 6) := Proper t → ¬Seen first t →
    check 5 (sweep 5 (base ||| target t) (rounds 5 1)) = 0

set_option maxHeartbeats 1500000 in
-- Check one sweep over the requests for every anchored six-site target.
private theorem choices : ∀ a b c d : Ink, Test ![0,a,b,c,d,ink 1] := by
  unfold Test Seen Read
  decide +kernel

theorem any_live (t : Word 6) (h : Live t) :
    ∀ w, Proper w → Reaches (Can t) w := by
  obtain ⟨⟨start,stop⟩,ok,no⟩ := h
  have e : ![0,t 1,t 2,t 3,t 4,ink 1] = t := by
    funext j
    fin_cases j <;> first | rfl | exact start.symm | exact stop.symm
  have test := choices (t 1) (t 2) (t 3) (t 4)
  rw [e] at test
  exact force t (test ok no)

theorem alternating : Live ![0,ink 1,0,ink 1,0,ink 1] := by
  unfold Live Fixed.Anchored Proper Seen Read
  decide +kernel

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
