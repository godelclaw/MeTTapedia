import MettapediaFourColor.StraightPoleShortFees
import MettapediaFourColor.StraightPoleFacingFee

/-!
# Every heptagon stays within the new allowance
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

include geo in
theorem seven_net (h : Guards R) (noTurn : ¬SoleTurn G) (quiet : QuietWings G)
    (seven : G.degree a = 7) : bill G a ≤ 204 := by
  have high : 7 ≤ G.degree a := seven.ge
  by_contra! breach
  by_cases touch : Touch G a
  case neg =>
    have lone := touch
    obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
    let d : G.Dart := ⟨(a,x),e⟩
    have shape : rowTier (n := 2) R d = fun _ => 6 := by
      funext i
      have ax : G.Adj a (places R d i) := petal_adjacent R d _
      have lb := geo.minimum_degree (places R d i)
      have no : G.degree (places R d i) ≠ 5 :=
        fun q => h.bad a high lone (single_seven seven lone ax q)
      have ub : ¬7 ≤ G.degree (places R d i) := fun q => lone ⟨_,ax,q⟩
      exact (tier_of lb).2.1.mpr (by omega)
    have bd := seven_bound geo h noTurn quiet d seven
    rw [shape] at bd
    exact breach.not_ge (bd.trans (by decide +kernel))
  obtain ⟨x,e,big⟩ := touch
  obtain ⟨d,hd,last⟩ := expose (n := 2) (R := R) e.symm
  subst a
  let f : Index 2 → ℕ := rowTier R d
  let c (i : Index 2) := tag (station G (places R d i))
  have read (i : Index 2) : degreeTag (c i) = f i := tag_tier _
  have shape : ![degreeTag (c 0),degreeTag (c 1),degreeTag (c 2),degreeTag (c 3),
      degreeTag (c 4),degreeTag (c 5),7] = f := by
    funext i
    fin_cases i <;> try exact read _
    exact ((tier_of (geo.minimum_degree (places R d (6 : Index 2)))).2.2.mpr
      (show 7 ≤ G.degree (petal R d (-Arc.last 2)) by rwa [last])).symm
  have test := seven_check (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)
  dsimp only at test
  rw [shape] at test
  have bd := seven_bound geo h noTurn quiet d seven
  rcases test (breach.trans_le bd) with ⟨j,w⟩|⟨low,m⟩
  · simp only [f,rowTier,(tier_of (geo.minimum_degree _)).1] at w
    exact (h.shut (four_window geo d seven j w))
  · have small : G.degree d.snd ≤ 6 := by
      have u : ¬7 ≤ G.degree (places R d (0 : Index 2)) :=
        fun high => low ((tier_of (geo.minimum_degree _)).2.2.mpr high)
      change ¬7 ≤ G.degree ((R.vertexRotation ^ (0 : ℕ)) d).snd at u
      rw [pow_zero] at u
      exact Nat.le_of_not_gt u
    simp only [cornerSeven,twoGaps,f,rowTier,(tier_of (geo.minimum_degree _)).1,
      (tier_of (geo.minimum_degree _)).2.1] at m
    rcases m with l|r
    · exact (h.closed d seven small (cornerSeven_open l))
    exact (h.closed d seven small (twoGaps_open r))

end Balance

end
end FourColor.Augment.Local.Straight.Surround
