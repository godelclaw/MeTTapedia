import MettapediaFourColor.StraightPoleWheelRow

/-!
# Component returns at degree 10

Read clockwise or counterclockwise. Fives are required. Sixes may
also denote fives, by the upper degree interpretation of a template.
-/
namespace FourColor.Augment.Local.Straight.Surround.Incidence
noncomputable section
set_option maxRecDepth 32768
set_option Elab.async false

wheelRow 5565566666 in 13 as row5565566666
wheelRow 5565656666 in 15 as row5565656666
wheelRow 5565665666 in 16 as row5565665666
wheelRow 5566556666 in 13 as row5566556666
wheelRow 5566565666 in 16 as row5566565666
wheelRow 5566655666 in 13 as row5566655666
wheelRow 5656565666 in 20 as row5656565666

def book10 : List (Template 5 16) :=
  [row5565566666, row5565656666, row5565665666,
   row5566556666, row5566565666, row5566655666,
   row5656565666]

end
end FourColor.Augment.Local.Straight.Surround.Incidence
