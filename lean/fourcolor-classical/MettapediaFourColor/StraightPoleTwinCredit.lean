import MettapediaFourColor.StraightPoleFiveSparse
import MettapediaFourColor.StraightPoleCentreFlanks

/-!
# Reserve when a rim site lies between two large vertices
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

namespace Balance
open Station
open scoped Classical
variable {n : ℕ}

open EndCount
set_option maxRecDepth 32768
set_option Elab.async false

theorem between_seven : ∀ a b c d e : Fin 3,
    let g : Index 2 → ℕ := ![degreeTag a,7,degreeTag b,degreeTag c,degreeTag d,degreeTag e,7]
    ¬ quadSeven g → sevenBill g ≤ 155 := by
  decide +kernel

theorem between_eight : ∀ a b c d e f : Fin 3,
    let g : Index 3 → ℕ :=
      ![degreeTag a,7,degreeTag b,degreeTag c,degreeTag d,degreeTag e,degreeTag f,7]
    facing g ≤ 240 := by
  decide +kernel

variable (h : Guards R) (noTurn : ¬SoleTurn G) (quiet : QuietWings G)
include geo h noTurn quiet

theorem seven_between (d : G.Dart) (num : G.degree d.fst = 2+5)
    (l : 7 ≤ G.degree (places R d (1 : Index 2)))
    (r : 7 ≤ G.degree (places R d (-1 : Index 2))) : credit G d.fst ≤ 67 := by
  let f : Index 2 → ℕ := rowTier R d
  let c (i : Index 2) := tag (station G (places R d i))
  have read (i : Index 2) : degreeTag (c i) = f i := tag_tier _
  have left : f 1 = 7 := (tier_of (geo.minimum_degree _)).2.2.mpr l
  have right : f 6 = 7 := (tier_of (geo.minimum_degree _)).2.2.mpr r
  have shape :
      ![degreeTag (c 0),7,degreeTag (c 2),degreeTag (c 3),degreeTag (c 4),degreeTag (c 5),7] = f := by
    funext i
    fin_cases i <;> first | exact read _ | exact left.symm | exact right.symm
  have test := between_seven (c 0) (c 2) (c 3) (c 4) (c 5)
  dsimp only at test
  rw [shape] at test
  have avoid : ¬quadSeven f := by
    rintro ⟨j,w⟩
    simp only [f,rowTier,(tier_of (geo.minimum_degree _)).1] at w
    exact h.shut (four_window geo d num j w)
  have := (seven_bound geo h noTurn quiet d num).trans (test avoid)
  unfold credit
  omega

omit noTurn quiet in
theorem eight_between (d : G.Dart) (num : G.degree d.fst = 3+5)
    (l : 7 ≤ G.degree (places R d (1 : Index 3)))
    (r : 7 ≤ G.degree (places R d (-1 : Index 3))) : credit G d.fst ≤ 64 := by
  let f : Index 3 → ℕ := rowTier R d
  let c (i : Index 3) := tag (station G (places R d i))
  have read (i : Index 3) : degreeTag (c i) = f i := tag_tier _
  have left : f 1 = 7 := (tier_of (geo.minimum_degree _)).2.2.mpr l
  have right : f 7 = 7 := (tier_of (geo.minimum_degree _)).2.2.mpr r
  have shape :
      ![degreeTag (c 0),7,degreeTag (c 2),degreeTag (c 3),degreeTag (c 4),
        degreeTag (c 5),degreeTag (c 6),7] = f := by
    funext i
    fin_cases i <;> first | exact read _ | exact left.symm | exact right.symm
  have test := between_eight (c 0) (c 2) (c 3) (c 4) (c 5) (c 6)
  dsimp only at test
  rw [shape] at test
  have := (facing_bound geo h d num (by omega)).trans test
  unfold credit
  omega

theorem two_sides (ax : G.Adj a x) (high : 7 ≤ G.degree x)
    (left : G.Adj x y) (right : G.Adj x z) (ay : G.Adj a y) (az : G.Adj a z)
    (ne : y ≠ z) (l : 7 ≤ G.degree y) (r : 7 ≤ G.degree z) :
    credit G x ≤ 67 := by
  let d : G.Dart := ⟨(x,a),ax.symm⟩
  have flank {n : ℕ} (num : G.degree x = n + 5) :=
    Centre.high_both geo d num left right ay az ne l r
  by_cases seven : G.degree x = 7
  · obtain ⟨s,t⟩ := flank (n := 2) seven
    exact seven_between geo h noTurn quiet d seven s t
  by_cases eight : G.degree x = 8
  · obtain ⟨s,t⟩ := flank (n := 3) eight
    exact (eight_between geo h d eight s t).trans (by decide)
  have many : 2 ≤ largeDegree G x :=
    Finset.one_lt_card_iff.mpr ⟨y,z,
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr left,l⟩,
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr right,r⟩,ne⟩
  have := cluster_paid geo h high
  unfold credit
  omega

end Balance

end
end FourColor.Augment.Local.Straight.Surround
