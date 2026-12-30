import MettapediaFourColor.StraightAngleTight

/-!
# Degree words forced by equality
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

open EndCount (QuietWings)

/-- Read from an arbitrary first spoke. Equality forces all of the
listed conditions simultaneously, including the prices on each edge. -/
def Allowed : {n : ℕ} → (Index n → ℕ) → Prop
  | 0, f => Five f ∧ total f = 40
  | 1, f => Six f ∧ total f = 0
  | 2, f => tops f ≤ 2 ∧ ¬quadSeven f ∧ ¬lands f ∧ 80 ≤ sevenCost f
  | m+3, f => m+8 + tops f ≤ 10 ∧ row f = 40 * ((m:ℤ)+3)

variable (d : G.Dart) (num : G.degree d.fst = n + 5)
    (t : Tight R) (safe : Guards R) (noTurn : ¬SoleTurn G)
    (quiet : QuietWings G) (no : ¬Supplies R)

include geo num t safe noTurn quiet no in
theorem allowed : Allowed (n := n) (rowTier R d) := by
  match n with
  | 0 =>
    have small : G.degree d.fst ≤ 6 := by omega
    refine ⟨⟨small_rules geo safe d num small,across geo safe d num⟩,?_⟩
    have := t.low d.fst small
    rw [read_low geo d (n := 0) num small] at this
    split_ifs at this <;> omega
  | 1 =>
    have small : G.degree d.fst ≤ 6 := by omega
    refine ⟨⟨small_rules geo safe d num small,no_bends geo safe d num,
      opposed geo safe d num⟩,?_⟩
    have := t.low d.fst small
    rw [read_low geo d (n := 1) num small] at this
    split_ifs at this <;> omega
  | 2 =>
    have eq := t.high d.fst num.ge
    refine ⟨?_,?_,cannot_land geo quiet d num,?_⟩
    · have a := seven_net geo safe noTurn quiet no num
      rw [read_tops geo d num]
      unfold sevenCap at a
      split_ifs at a <;> omega
    · rintro ⟨j,w⟩
      simp only [rowTier,(tier_of (geo.minimum_degree _)).1] at w
      exact safe.shut (four_window geo d num j w)
    have := seven_price geo noTurn d num
    omega
  | m+3 =>
    have high : 7 ≤ G.degree d.fst := by omega
    have eq := t.high d.fst high
    have lo := net_offer geo high
    have hi := full_offer geo safe high (by omega)
    have bd := Tight.limit geo t _ high
    refine ⟨?_,?_⟩
    · rw [read_tops geo d num]
      omega
    rw [← offer_row geo d num]
    omega

include t in
theorem flat_edge (a : G.degree d.fst ≤ 6) (b : G.degree d.snd ≤ 6) :
    ask R d + ask R d.symm = 0 := by
  have eq := t.edge d
  rw [entry,entry,ite_eq_left a,ite_eq_left (show G.degree d.symm.fst ≤ 6 from b)] at eq
  omega

include geo t safe num in
theorem high_spoke (a : 8 ≤ G.degree d.fst) (i : Index n) :
    entry R (spoke R d i) = unitAt (rowTier R d) i false := by
  have high : 7 ≤ G.degree d.fst := by omega
  have cmp (i : Index n) (_ : i ∈ Finset.univ) :=
    upper_at geo d num high i false (by simp)
  have f := (net_offer geo high).antisymm
    ((full_offer geo safe high a).trans_eq (t.high _ high).symm)
  rw [read geo d num, offer_row geo d num] at f
  exact (Finset.sum_eq_sum_iff_of_le cmp).mp f i (Finset.mem_univ _)

include geo t noTurn in
theorem seven_spoke (seven : G.degree d.fst = 7)
    (exactPrice : sevenCost (rowTier R d) = 80) (i : Index 2) :
    entry R (spoke R d i) = unitAt (rowTier R d) i (forced (rowTier R d) i) := by
  have cmp (j : Index 2) (_ : j ∈ Finset.univ) :
      entry R (spoke R d j) ≤ unitAt (rowTier R d) j (forced (rowTier R d) j) := by
    refine upper_at geo d seven seven.ge j _ ?_
    intro shared five
    simp only [forced,decide_eq_true_eq,rowTier,(tier_of (geo.minimum_degree _)).1] at shared five
    have a := not_private geo noTurn d seven (j-1)
    rw [sub_add_cancel] at a
    exact a five shared
  have eq : net R d.fst = sevenCost (rowTier R d) := by
    rw [t.high d.fst seven.ge,exactPrice,seven]
    decide
  rw [read geo d (n := 2) seven] at eq
  exact (Finset.sum_eq_sum_iff_of_le cmp).mp eq i (Finset.mem_univ _)

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
