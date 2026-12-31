import MettapediaFourColor.StraightPoleTemplates
import MettapediaFourColor.LocalPortBand006
import MettapediaFourColor.LocalPortBand015
import MettapediaFourColor.LocalPortBand024
import MettapediaFourColor.LocalPortBand033
import MettapediaFourColor.LocalPortBand114
import MettapediaFourColor.LocalPortBand123
import MettapediaFourColor.LocalPortBand222

/-!
# Three arbitrary pentagons force a repair at a nonagon
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open Port.Dual.Moment Fin.NatCast

namespace Incidence

/-- Record the numbers of intervening hexagons in increasing order.
The three gaps sum to six. Reversal and rotation give every permutation. -/
def triples : List (Template 4 15) :=
  [⟨at006,at006_order,at006_repair⟩,
   ⟨at015,at015_order,at015_repair⟩,
   ⟨at024,at024_order,at024_repair⟩,
   ⟨at033,at033_order,at033_repair⟩,
   ⟨at114,at114_order,at114_repair⟩,
   ⟨at123,at123_order,at123_repair⟩,
   ⟨at222,at222_order,at222_repair⟩]

theorem all_triples : Template.complete triples 3 := by decide +kernel

include geo
omit [Fintype W] in
theorem three_at_nine [Finite W] (d : G.Dart) (num : G.degree d.fst = 9)
    (lone : ¬Touch G d.fst) (many : 3 ≤ (rim_fives G d.fst).card) : FitsRim R d.fst :=
  Template.recognise geo all_triples d num lone many

theorem small_lone (h : LastRules R) (high : 7 ≤ G.degree a) (small : G.degree a ≤ 9)
    (lone : ¬Touch G a) : (rim_fives G a).card + 7 ≤ G.degree a := by
  by_cases eight : G.degree a ≤ 8
  · exact sparse_small geo h high eight lone
  have := Template.limit geo all_triples h high (by omega) lone
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
