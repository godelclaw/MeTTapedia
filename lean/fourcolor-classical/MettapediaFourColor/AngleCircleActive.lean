import MettapediaFourColor.AngleCircleSave
import MettapediaFourColor.AngleCircleRoot

/-!
# Closed walks in the first surviving relation
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

theorem surrounds {x y : Word} (e : (Stage.start.cut 1).pairs x y) :
    Around x ∧ Around y := by
  constructor
  · intro i
    obtain ⟨_,h⟩ := e.2.1 i
    exact h.1.1.1
  · intro i
    obtain ⟨_,h⟩ := e.2.2 i
    exact h.1.1.1

theorem first_rep : Represents rootMoves starts (Stage.start.cut 1) encode :=
  ⟨fun h => initial (surrounds h).1 (surrounds h).2 h.1.1,
    fun h => ⟨next_code (regular (surrounds h).1.here) |>.symm,
      prev_code (regular (surrounds h).1.here) |>.symm⟩,
    fun h => ⟨next_code (regular (surrounds h).2.here) |>.symm,
      prev_code (regular (surrounds h).2.here) |>.symm⟩⟩

/-- Cut one round to obtain all rotations, then use the tested rounds. -/
abbrev base : Stage := (Stage.start.cut 1).cut 9

def kept (B : Book) (i : ℕ) := (B.get i).filterMap fun p =>
  if p.2 = 0 then some p.1 else none

theorem both_sides {x y : Word} (h : base.pairs x y) :
    Around x ∧ Around y := surrounds (prior (S := Stage.start.cut 1) h)

variable {D : Book} (ok : certified rootMoves D 9 starts)
include ok in
theorem keep_pair {x y : Word} (h : base.pairs x y) :
    encode y ∈ kept D (encode x) := by
  exact List.mem_filterMap.mpr ⟨(encode y,0),lasting first_rep ok h,rfl⟩

abbrev Halo := Fan Word

def Good (x : Halo) := fitsAround turnWord base.pairs x ∧ base.closes x

theorem centre {x : Halo} (u : Good x) : Around x.1 := by
  have b := (both_sides (u.1 0).1).1
  simpa only [zpow_zero,Equiv.Perm.one_apply] using b

theorem entry {x : Halo} (u : Good x) (i : ℤ) : Around (x.2 i) :=
  (both_sides (u.1 i).1).2

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
