import MettapediaFourColor.StraightPoleWheelRow

/-!
# Component returns at degree eight

Read clockwise or counterclockwise. Fives are required. Sixes may
also denote fives, by the upper degree interpretation of a template.
-/
namespace FourColor.Augment.Local.Straight.Surround.Incidence
noncomputable section
set_option maxRecDepth 32768
set_option Elab.async false

wheelRow 56666666 in 18 as row56666666

def book8 : List (Template 3 15) := [row56666666]

end
end FourColor.Augment.Local.Straight.Surround.Incidence
