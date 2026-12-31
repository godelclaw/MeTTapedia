import MettapediaFourColor.StraightPoleWheelRow

/-!
# Component returns at degree 12

Read clockwise or counterclockwise. Fives are required. Sixes may
also denote fives, by the upper degree interpretation of a template.
-/
namespace FourColor.Augment.Local.Straight.Surround.Incidence
noncomputable section
set_option maxRecDepth 32768
set_option Elab.async false

wheelRow 555555665566 in 7 as row555555665566
wheelRow 555565565566 in 7 as row555565565566
wheelRow 555565566556 in 7 as row555565566556
wheelRow 555566555566 in 7 as row555566555566
wheelRow 556556556556 in 7 as row556556556556

def book12 : List (Template 7 16) :=
  [row555555665566, row555565565566, row555565566556,
   row555566555566, row556556556556]

end
end FourColor.Augment.Local.Straight.Surround.Incidence
