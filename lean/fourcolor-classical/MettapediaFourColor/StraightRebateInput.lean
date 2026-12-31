import MettapediaFourColor.StraightRebateBalance
import MettapediaFourColor.StraightRebatePeak
import MettapediaFourColor.StraightAngleHigh

/-!
# The two prices at a high spoke with its actual neighbours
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

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}


def label (s : Station) := if s = soleFive then 3 else tier s

include geo
theorem private_mark (d : G.Dart) (num : G.degree d.fst = 5)
    (high : 7 ≤ G.degree d.snd) :
    7 ∈ [farL R d,nearL R d,nearR R d,farR R d] ↔ station G d.fst ≠ soleFive := by
  constructor
  · intro h eq
    have row := ordered geo d (n := 0) num
    have away (j : Index 0) (ne : j ≠ 0) (l : 7 = rowTier R d j) : False :=
      (sole_iff.mp eq).2.2 ⟨_,_, row.dist.ne ne.symm,row.spoke 0,
        by rw [direct]; exact high,row.spoke j,(tier_of (geo.minimum_degree _)).2.2.mp l.symm⟩
    obtain ⟨l,r,a,b⟩ := window_zero geo d (n := 0) num
    rw [l,r,a,b] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with p|p|p|p
    · exact away 3 (by decide) p
    · exact away 4 (by decide) p
    · exact away 1 (by decide) p
    exact away 2 (by decide) p
  intro ne
  apply second geo d num
  by_contra h
  exact ne (sole_iff.mpr ⟨num,⟨d.snd,d.adj,high⟩,h⟩)

theorem read_mark (d : G.Dart) (small : G.degree d.fst ≤ 6) (high : 7 ≤ G.degree d.snd) :
    mark (look R d) = label (station G d.fst) := by
  have min := geo.minimum_degree d.fst
  rw [mark,Isolated.size d small min]
  by_cases a : G.degree d.fst = 5
  · rw [ite_eq_left a]
    change (if 7 ∈ [farL R d,nearL R d,nearR R d,farR R d] then 5 else 3) = _
    simp only [private_mark geo d a high,label,(tier_of min).1.mpr a]
    split_ifs <;> simp_all
  have b : station G d.fst ≠ soleFive := fun e => a (sole_iff.mp e).1
  simp only [ite_eq_right a,label,ite_eq_right b,(tier_of min).2.1.mpr (by omega)]

def quoteAt (R : Data G) (d : G.Dart) (b : ℕ) :=
  price (farL R d) (nearL R d) b (nearR R d) (farR R d)

variable (safe : PairChecks R)
include safe
theorem receive (d : G.Dart) (high : 7 ≤ G.degree d.fst) :
    entry R d ≤ quoteAt R d (label (station G d.snd)) ∧
    entry R d ≤ quoteAt R d (anyLow (code d)) := by
  have z : code d.symm = 7 := (tier_of (geo.minimum_degree _)).2.2.mpr high
  have q := tier_of (geo.minimum_degree d.snd)
  rw [entry,ite_eq_right (by omega : ¬G.degree d.fst ≤ 6)]
  split
  next low =>
    have t := upper_view (Excess.reading geo safe d.symm low).1 z
      (isTag (R.vertexRotation (R.vertexRotation d)))
      (isTag (R.vertexRotation.symm (R.vertexRotation.symm d)))
    have eq : (look R d.symm).size = code d := size_code geo d.symm low
    have left : (look R d.symm).c = nearL R d := back geo d
    have right : (look R d.symm).a = nearR R d := other geo d
    rw [left,right,read_mark geo d.symm low high,eq] at t
    rw [load,Dart.symm_symm]
    exact t
  next large =>
    have a : station G d.snd = topSite := (top_iff (geo.minimum_degree _)).mpr (by omega)
    simp [label,code,a,tier,anyLow,quoteAt,price]

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
