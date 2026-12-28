import MettapediaFourColor.StraightPoleCentreFlanks

/-!
# The three links with two large flanks at degree seven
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

namespace Centre
open Fin.NatCast
set_option maxRecDepth 16384 in
theorem triple_link : ∀ a b c d e : Fin 3,
    let g : Index 2 → ℕ := ![degreeTag a,7,degreeTag b,degreeTag c,degreeTag d,degreeTag e,7]
    ¬ quadSeven g → (if degreeTag a = 5 then 240 else 251) ≤ sharpQuote g := by
  decide +kernel

include geo in
theorem seven_flanks (h : Guards R) (noTurn : ¬SoleTurn G)
    (d : G.Dart) (num : G.degree d.fst = 2+5)
    (l : 7 ≤ G.degree (places R d (1 : Index 2)))
    (r : 7 ≤ G.degree (places R d (-1 : Index 2))) :
    (if G.degree d.snd = 5 then 240 else 251) ≤ valueAt G d.fst := by
  let f : Index 2 → ℕ := rowTier R d
  let c (i : Index 2) := tag (station G (places R d i))
  have read (i : Index 2) : degreeTag (c i) = f i := tag_tier _
  have mid : f 0 = 5 ↔ G.degree d.snd = 5 := (tier_of (geo.minimum_degree _)).1
  have left : f 1 = 7 := (tier_of (geo.minimum_degree _)).2.2.mpr l
  have right : f 6 = 7 := (tier_of (geo.minimum_degree _)).2.2.mpr r
  have shape :
      ![degreeTag (c 0),7,degreeTag (c 2),degreeTag (c 3),degreeTag (c 4),degreeTag (c 5),7] = f := by
    funext i
    fin_cases i <;> first | exact read _ | exact left.symm | exact right.symm
  have test := triple_link (c 0) (c 2) (c 3) (c 4) (c 5)
  dsimp only at test
  rw [shape,read] at test
  simp only [mid] at test
  refine (test ?_).trans (sharp_quote geo d num h noTurn)
  rintro ⟨j,w⟩
  simp only [f,rowTier,(tier_of (geo.minimum_degree _)).1] at w
  exact h.shut (four_window geo d num j w)


end Centre

end
end FourColor.Augment.Local.Straight.Surround
