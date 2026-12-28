import MettapediaFourColor.StraightPoleRimQuote

/-!
# Reading the weighted balance at a large vertex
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

open Station
variable {n : ℕ}

def posted (G : SimpleGraph W) [G.LocallyFinite] (a : W) : ℤ :=
  ∑ x ∈ G.neighborFinset a, nominal (station G x)

def valueAt (G : SimpleGraph W) [G.LocallyFinite] (a : W) : ℤ :=
  5 * posted G a + 4 * proceeds G a

theorem pent_price (high : 7 ≤ G.degree a) (ax : G.Adj a x) (five : G.degree x = 5) :
    nominal (station G x) = (save G x : ℤ) := by
  have t : Touch G x := ⟨_,ax.symm,high⟩
  rw [at_five five t]
  by_cases sh : JointAt G x <;> simp [station,five,t,sh,nominal]

include geo in
theorem posted_least (high : 7 ≤ G.degree a) : (saved G a : ℤ) ≤ posted G a := by
  rw [saved,Nat.cast_sum]
  apply Finset.sum_le_sum
  intro x m
  rcases (geo.minimum_degree x).eq_or_lt with k|k
  · exact (pent_price high ((G.mem_neighborFinset _ _).mp m) k.symm).ge
  have b : save G x ≤ 10 := Nat.sub_le _ _
  rw [show nominal (station G x) = 10 by unfold station; split_ifs <;> first | rfl | omega]
  omega

variable (d : G.Dart) (deg : G.degree d.fst = n + 5)
  (h : Guards R) (high : 7 ≤ G.degree d.fst)
include geo deg high

theorem read_large :
    posted G d.fst = (∑ i : Index n, nominal (rimStations R d (i+1))) ∧
    proceeds G d.fst = payAround topSite (n := n) (rimStations R d) := by
  refine ⟨around_sum d deg geo.cyclic (fun x => nominal (station G x)),?_⟩
  rw [receipt_rim geo d deg,(top_iff (geo.minimum_degree _)).mpr high]
  rfl

include h

theorem value_floor :
    20 * (G.degree d.fst + (largeDegree G d.fst : ℤ)) + posted G d.fst ≤
      valueAt G d.fst := by
  let f : Index n → Station := rimStations R d
  have pos : 0 ≤ ∑ i, adjusted (f i) (f (i+1)) (f (i+1+1)) :=
    Finset.sum_nonneg fun i _ => (adjust _ _ _ (private_flanks geo d deg h high i)).1
  obtain ⟨eq,w⟩ := read_large geo d deg high
  unfold f at pos
  rw [adjusted_total,← w,← eq,weights geo d deg] at pos
  unfold valueAt
  omega

theorem value_quote :
    rimQuote (n := n) (rowTier R d) ≤ valueAt G d.fst := by
  obtain ⟨eq,w⟩ := read_large geo d deg high
  rw [valueAt,w,eq,payAround,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  refine quote_le _ _ _ ?_ (private_flanks geo d deg h high i)
  intro one
  have single := (sole_iff.mp one).2.2
  have low {x} (ax : G.Adj d.fst x) (e : G.Adj (places R d (i+1)) x) :
      tier (station G x) ≠ 7 :=
    fun u => single ⟨_,_,ax.ne,(petal_adjacent R d _).symm,high,e,
      (tier_of (geo.minimum_degree _)).2.2.mp u⟩
  exact ⟨low (petal_adjacent R d _) (places_adj geo d deg i).symm,
    low (petal_adjacent R d _) (places_adj geo d deg (i+1))⟩

end
end FourColor.Augment.Local.Straight.Surround
