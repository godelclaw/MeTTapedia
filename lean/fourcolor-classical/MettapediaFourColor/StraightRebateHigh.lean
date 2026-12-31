import MettapediaFourColor.StraightRebateInput

/-!
# Summing the high prices with and without marked pentagons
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


def site (f : Index n → ℕ) (i : Index n) (b : ℕ) :=
  price (f (i-1-1)) (f (i-1)) b (f (i+1)) (f (i+1+1))

def plain (f : Index n → ℕ) := ∑ i, site f i (anyLow (f i))

def tagged (f b : Index n → ℕ) :=
  ∑ i, min (site f i (b i)) (site f i (anyLow (f i)))

def billed (R : Data G) (d : G.Dart) (i : Index n) :=
  label (station G (places R d i))

include geo
variable (safe : PairChecks R)
include safe

theorem upper (d : G.Dart) (num : G.degree d.fst = n + 5) (hi : 7 ≤ G.degree d.fst) :
    net R d.fst ≤ plain (n := n) (rowTier R d) ∧
    net R d.fst ≤ tagged (n := n) (rowTier R d) (billed R d) := by
  rw [net,scan geo _ d num]
  have h (i : Index n) := receive geo safe (spoke R d i) (by rwa [spoke_centre])
  constructor
  · refine Finset.sum_le_sum fun i _ => (h i).2.trans_eq ?_
    obtain ⟨l,r,a,b⟩ := window geo d num i
    rw [quoteAt,l,r,a,b,spoke_code,site]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨l,r,a,b⟩ := window geo d num i
  have j := h i
  rw [quoteAt,quoteAt,l,r,a,b,spoke_code] at j
  exact le_min j.1 j.2

theorem bulk (hi : 7 ≤ G.degree v) :
    net R v ≤ 2040 * ((G.degree v : ℤ) - largeDegree G v) := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
  let d : G.Dart := ⟨(v,x),e⟩
  let j := G.degree v - 5
  have num : G.degree d.fst = j + 5 := (Nat.sub_add_cancel (show 5 ≤ G.degree v by omega)).symm
  change net R d.fst ≤ 2040 * ((G.degree d.fst : ℤ) - largeDegree G d.fst)
  refine (upper geo safe d num hi).1.trans ?_
  rw [← read_tops geo d num,mul_sub]
  have e1 : ∑ _ : Index j, (2040:ℤ) = 2040 * (G.degree d.fst : ℤ) := by
    simp [num,Index,mul_comm]
  rw [← e1]
  simp only [plain,tops,Nat.cast_sum,Finset.mul_sum,mul_ite,mul_one,mul_zero,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => (price_max _ _ _ _ _).trans ?_
  unfold anyLow
  split_ifs <;> first | decide | omega

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
