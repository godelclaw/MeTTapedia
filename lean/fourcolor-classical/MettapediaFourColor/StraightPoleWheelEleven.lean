import MettapediaFourColor.StraightPoleWheelRow

/-!
# Component returns at degree 11

Read clockwise or counterclockwise. Fives are required. Sixes may
also denote fives, by the upper degree interpretation of a template.
-/
namespace FourColor.Augment.Local.Straight.Surround.Incidence
noncomputable section
set_option maxRecDepth 32768
set_option Elab.async false

wheelRow 55555566666 in 9 as row55555566666
wheelRow 55556565666 in 10 as row55556565666
wheelRow 55556655666 in 9 as row55556655666
wheelRow 55556656566 in 10 as row55556656566
wheelRow 55565655666 in 10 as row55565655666
wheelRow 55565656566 in 11 as row55565656566
wheelRow 55565665566 in 10 as row55565665566
wheelRow 55655655666 in 9 as row55655655666
wheelRow 55655656566 in 10 as row55655656566
wheelRow 55655665566 in 9 as row55655665566
wheelRow 55656565566 in 10 as row55656565566
wheelRow 55656565656 in 12 as row55656565656

def book11 : List (Template 6 16) :=
  [row55555566666, row55556565666, row55556655666,
   row55556656566, row55565655666, row55565656566,
   row55565665566, row55655655666, row55655656566,
   row55655665566, row55656565566, row55656565656]

end
end FourColor.Augment.Local.Straight.Surround.Incidence
