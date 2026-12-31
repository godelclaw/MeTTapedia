import MettapediaFourColor.StraightExcessCheck

/-!
# Export the transitions of the two rim accounts

The two ends of each row are read together. At a high neighbour
the flat cost is zero and the phase changes.
-/

open FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Excess

private def fields (x : Slot) : String :=
  s!"{gap x} {nonfive x} {peak x false} {peak x true} {level x}"

#eval do
  for x in slots do
    for y in slots do
      if legal x y then
        IO.println s!"rim {fields x} {fields y} {weight x y}"
