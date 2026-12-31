import MettapediaFourColor.StraightRebateLone
import MettapediaFourColor.StraightRebateEight

/-!
# A uniform upper bound for every degree above six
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


open EndCount
include geo

theorem nine (safe : PairChecks R) (nine : G.degree v = 9) (touch : Touch G v)
    (unique : ¬JointAt G v) : net R v ≤ 14808 := by
  obtain ⟨x,e,big⟩ := touch
  obtain ⟨d,hd,last⟩ := expose (n := 4) (R := R) e.symm
  subst v
  let f : Index 4 → ℕ := rowTier R d
  let c (i) := decide (f i = 5)
  have small (i : Index 4) (ne : i ≠ 8) :
      G.degree (places R d i) = 5 ∨ G.degree (places R d i) = 6 := by
    have b : ¬7 ≤ G.degree (places R d i) := by
      intro q
      refine unique ⟨_,_,?_,petal_adjacent R d _,q,e,big⟩
      intro eq
      exact ne (neg_injective (petal_injective R d geo.cyclic (n := 4) nine
        (show petal R d (-i) = petal R d (-(8 : Index 4)) from eq.trans last.symm)))
    have := geo.minimum_degree (places R d i)
    omega
  have read (i : Index 4) (ne : i ≠ 8) : readFlag (c i) = f i := by
    have t := tier_of (geo.minimum_degree (places R d i))
    have low : f i = 5 ∨ f i = 6 := (small i ne).imp t.1.mpr t.2.1.mpr
    rcases low with u|u <;> simp [readFlag,c,u]
  have shape : ![readFlag (c 0),readFlag (c 1),readFlag (c 2),readFlag (c 3),
      readFlag (c 4),readFlag (c 5),readFlag (c 6),readFlag (c 7),7] = f := by
    funext i
    fin_cases i <;> try exact read _ (by decide)
    exact ((tier_of (geo.minimum_degree (places R d (8 : Index 4)))).2.2.mpr
      (show 7 ≤ G.degree (petal R d (-Arc.last 4)) by rwa [last])).symm
  have test := last9 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)
  dsimp only at test
  rw [shape] at test
  exact (upper geo safe d (n := 4) nine (by omega)).1.trans test

theorem limit (h : Guards R) (last : LastRules R) (nt : ¬SoleTurn G) (quiet : QuietWings G)
    (no : ¬Supplies R) (uniq : Singles.Unique G) (high : 7 ≤ G.degree v) :
    net R v ≤ 3840 * ((G.degree v : ℤ) - 6) + 3288 := by
  have safe := (h.checks geo).paired
  have b := bulk geo safe high
  by_cases small : G.degree v ≤ 10
  case neg => omega
  by_cases touch : Touch G v
  case neg =>
    obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
    let d : G.Dart := ⟨(v,x),e⟩
    have num : G.degree d.fst = G.degree v - 5 + 5 :=
      (Nat.sub_add_cancel (by omega : 5 ≤ G.degree v)).symm
    exact (upper geo safe d num high).1.trans (lone_bound geo last d num high touch small)
  by_cases deg : G.degree v = 7
  · have := seven geo h nt quiet no uniq deg touch
    omega
  by_cases e : G.degree v = 8
  · have := eight geo h no e touch
    omega
  have t := large_iff.mpr touch
  by_cases k : 2 ≤ largeDegree G v
  · omega
  by_cases m : G.degree v = 9
  case neg => omega
  have := nine geo safe m touch (mt joint_iff.mpr k)
  omega

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
