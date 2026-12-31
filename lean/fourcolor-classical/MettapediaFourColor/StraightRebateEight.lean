import MettapediaFourColor.StraightRebateSeven
import MettapediaFourColor.StraightRebateLonger
import MettapediaFourColor.StraightRebateEightTest

/-!
# Using consecutive low sectors on an eight touching another high vertex
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction hiding none
open Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

open View

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}


include geo

omit [Fintype W] in
theorem blocked_fan [Finite W] {r : Fin 8 → W} (num : G.degree v = 8) (row : RimAt R v r)
    (no : ClosedFree R) : ¬fan (rimTag G r) := by
  simp only [fan,rimTag,(tier_of (geo.minimum_degree _)).1,
    (tier_of (geo.minimum_degree _)).2.1]
  rintro ⟨a,b,c,⟨d,e⟩|⟨d,e,f⟩|⟨d,e,f⟩|⟨d,e,f⟩⟩
  · exact fiveEight geo num row no a b c d e
  · exact fiveHook geo num row no a b c d e f
  · exact fiveBend geo num row no a b c d e f
  exact fourTurn geo num row no a b c d e f

open EndCount
variable {a : W}

theorem eight (h : Guards R) (no : ¬Supplies R) (eight : G.degree a = 8)
    (touch : Touch G a) : net R a ≤ 10968 := by
  have high : 7 ≤ G.degree a := by omega
  by_contra! breach
  obtain ⟨x,e,big⟩ := touch
  obtain ⟨d,hd,last⟩ := expose (n := 3) (R := R) e.symm
  subst a
  let f : Index 3 → ℕ := rowTier R d
  let c (i : Index 3) := tag (station G (places R d i))
  have read (i : Index 3) : degreeTag (c i) = f i := tag_tier _
  have shape : ![degreeTag (c 0),degreeTag (c 1),degreeTag (c 2),degreeTag (c 3),
      degreeTag (c 4),degreeTag (c 5),
      degreeTag (c 6),7] = f := by
    funext i
    fin_cases i <;> try exact read _
    exact ((tier_of (geo.minimum_degree (places R d (7 : Index 3)))).2.2.mpr
      (show 7 ≤ G.degree (petal R d (-Arc.last 3)) by rwa [last])).symm
  have test := check_eight (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)
  dsimp only at test
  rw [shape] at test
  have row := ordered geo d (n := 3) eight
  have pr := (upper geo (h.checks geo).paired d (n := 3) eight high).1
  rcases test (breach.trans_le pr) with ⟨j,w⟩|⟨low,m⟩|⟨i,u|u⟩
  · simp only [f,rowTier,(tier_of (geo.minimum_degree _)).1] at w
    exact h.shut (two_runs_window geo d eight j w)
  · have small : G.degree d.snd ≤ 6 := by
      have u : ¬7 ≤ G.degree (places R d (0 : Index 3)) :=
        fun high => low ((tier_of (geo.minimum_degree _)).2.2.mpr high)
      change ¬7 ≤ G.degree ((R.vertexRotation ^ (0 : ℕ)) d).snd at u
      rw [pow_zero] at u
      exact Nat.le_of_not_gt u
    simp only [eightGaps,longPass,splitPass,f,rowTier,(tier_of (geo.minimum_degree _)).1,
      (tier_of (geo.minimum_degree _)).2.1] at m
    rcases m with l|r|s
    · exact h.closed d eight small (eightGaps_open l)
    · exact h.closed d eight small (longPass_open r)
    exact h.closed d eight small (splitPass_open s)
  · exact blocked_fan geo eight (row.add i) (closedFree_of_no no).1 u
  exact blocked_fan (reflect_geo geo) eight (backRow row i) (closedFree_of_no no).2 u

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
