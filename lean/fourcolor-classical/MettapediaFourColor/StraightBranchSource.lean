import MettapediaFourColor.StraightBranchReserve

/-!
# Only the centre of a branching triangle can shortchange its neighbours
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

open Port.Wheel Parallel Ternary EvenWheelBoundaryReading
open Port.Height.Flood

def paid (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  ∑ h ∈ G.neighborFinset p, bill G p h

def debt (G : SimpleGraph W) [G.LocallyFinite] (p : W) := 10 - paid G p

variable [Fintype W] (d : G.Dart) (num : G.degree d.fst = 0 + 5)
local notation "Z" => (fun i : Index 0 => places R d i)
local notation "F" => (fun i : Index 0 => decide (G.degree (Z i) = 5))

include geo num
omit [Fintype W] in
theorem source_row [Finite W] (good : Clean G d.fst) :
    paid G d.fst = gains F (decide (Tag G d.fst)) := by
  let _ := Fintype.ofFinite W
  rw [paid, around_sum d num geo.cyclic]
  apply Finset.sum_congr rfl
  intro i _
  have s (j : Index 0) : G.Adj d.fst (Z j) := petal_adjacent R d _
  have m := s (i + 1)
  have five : G.degree d.fst = 5 := num
  rcases good _ m with dp | dp
  · simp [contribution, bill, dp]
  have z := price geo m (s i) (places_adj geo d num i).symm (s (i + 1 + 1))
    (places_adj geo d num (i + 1)) (places_ne geo d num i) five dp
  rw [z]
  by_cases a : G.degree (Z i) = 5 <;> by_cases b : G.degree (Z (i + 1 + 1)) = 5 <;>
    by_cases c : Tag G d.fst <;> simp [contribution, arm, bonus, dp, a, b, c]

omit [Fintype W] in
theorem wing_row [Finite W] (b : Tag G d.fst) : paired F := by
  let _ := Fintype.ofFinite W
  intro i
  simp only [decide_eq_true_eq]
  have s (j : Index 0) : G.Adj d.fst (Z j) := petal_adjacent R d _
  have both := (flaps geo (s (i + 1)) (s i) (places_adj geo d num i).symm (s (i + 1 + 1))
    (places_adj geo d num (i + 1)) (places_ne geo d num i)).1
  exact fun dx => both.mp (tag_bump b (s (i + 1)) dx)

omit num in
theorem clean_debt (guard : Guards R) (dp : G.degree p = 5) (clean : Clean G p) :
    debt G p ≤ (band G p).card ∧ (Tag G p → debt G p = 0) := by
  obtain ⟨x, e⟩ := (degree_pos_iff_exists_adj (G := G) (v := p)).mp (by omega)
  let t : G.Dart := ⟨(p, x), e⟩
  have n : G.degree t.fst = 0 + 5 := dp
  change debt G t.fst ≤ (band G t.fst).card ∧ (Tag G t.fst → debt G t.fst = 0)
  rw [debt, band_row geo t n, source_row geo t n clean]
  obtain ⟨_, unmarked, marked⟩ := neighbours _ (valid geo t n guard)
  dsimp only at unmarked marked
  by_cases b : Tag G t.fst
  · have := marked (wing_row geo t n b)
    simp only [b, decide_true]
    omega
  simp only [b, decide_false, false_implies, and_true]
  omega

omit num in
theorem due (guard : Guards R) (dp : G.degree p = 5) (clean : Clean G p) :
    10 ≤ paid G p + if p ∈ owing G then 2 else 0 := by
  obtain ⟨de, clear⟩ := clean_debt geo guard dp clean
  have two := band_small geo guard dp
  unfold debt at de clear
  split
  · omega
  rename_i off
  by_cases free : (band G p).card = 0
  · omega
  obtain ⟨x, hit⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero free)
  obtain ⟨px, dx, y, py, xy, dy⟩ := in_band.mp hit
  have bound : (atFives G p).card ≤ 2 := by
    by_contra! h
    exact off (Finset.mem_filter.mpr ⟨mem_centre.mpr ⟨dp, h⟩, x, hit⟩)
  have := clear ⟨⟨x, y, px, py, xy, dx, dy⟩, bound, clean⟩
  omega

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
