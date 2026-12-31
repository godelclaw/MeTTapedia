import MettapediaFourColor.StraightRebatePrivate
import MettapediaFourColor.StraightRebateSectors

/-!
# Using both prices at a seven touching another high vertex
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
theorem blocked_twin [Finite W] {r : Fin 7 → W} (num : G.degree v = 7) (row : RimAt R v r)
    (no : ClosedFree R) : ¬twin (rimTag G r) := by
  simp only [twin,rimTag,(tier_of (geo.minimum_degree _)).1,
    (tier_of (geo.minimum_degree _)).2.1]
  rintro ⟨a,b,c,d,e⟩
  exact twinLowTurn geo num row no a b c d e

open EndCount
variable {a : W}

theorem seven (h : Guards R) (noTurn : ¬SoleTurn G) (quiet : QuietWings G)
    (no : ¬Supplies R) (uniq : Singles.Unique G) (seven : G.degree a = 7)
    (touch : Touch G a) : net R a ≤ 7128 := by
  have high : 7 ≤ G.degree a := seven.ge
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
  have test := check_seven (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)
  dsimp only at test
  rw [shape] at test
  have row := ordered geo d (n := 2) seven
  have final : f 6 = 7 := (tier_of (geo.minimum_degree (places R d (6 : Index 2)))).2.2.mpr
    (show 7 ≤ G.degree (petal R d (-Arc.last 2)) by rwa [last])
  rcases test with hit|bd
  case inr =>
    obtain ⟨j,p,q,eq⟩ := private_slot geo seven row noTurn no uniq final
    have pr := (upper geo (h.checks geo).paired d (n := 2) seven high).2
    change net R d.fst ≤ tagged f (fun i : Index 2 => label (station G (places R d i))) at pr
    rw [eq] at pr
    exact pr.trans (bd j p q)
  exfalso
  rcases hit with ⟨j,w⟩|six|⟨low,m⟩|t|t|⟨i,u|u⟩
  · simp only [f,rowTier,(tier_of (geo.minimum_degree _)).1] at w
    exact (h.shut (four_window geo d seven j w))
  · exact cannot_land geo quiet d seven six
  · have small : G.degree d.snd ≤ 6 := by
      have u : ¬7 ≤ G.degree (places R d (0 : Index 2)) :=
        fun high => low ((tier_of (geo.minimum_degree _)).2.2.mpr high)
      change ¬7 ≤ G.degree ((R.vertexRotation ^ (0 : ℕ)) d).snd at u
      rw [pow_zero] at u
      exact Nat.le_of_not_gt u
    simp only [cornerSeven,twoGaps,shortPass,f,rowTier,(tier_of (geo.minimum_degree _)).1,
      (tier_of (geo.minimum_degree _)).2.1] at m
    rcases m with l|r|s
    · exact (h.closed d seven small (cornerSeven_open l))
    · exact (h.closed d seven small (twoGaps_open r))
    exact h.closed d seven small (shortPass_open s)
  · exact no_toll geo no seven (ordered geo d (n := 2) seven) t
  · have back : ¬Supplies (reflect R) := by
      rintro ⟨P,hP,z,u|u⟩
      · exact no ⟨P,hP,z,.inr u⟩
      exact no ⟨P,hP,z,.inl u⟩
    exact no_toll (reflect_geo geo) back seven (backRow row 5) t
  · exact blocked_twin geo seven (row.add i) (closedFree_of_no no).1 u
  exact blocked_twin (reflect_geo geo) seven (backRow row i) (closedFree_of_no no).2 u

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
