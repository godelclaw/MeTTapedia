import MettapediaFourColor.StraightPoleHingeBudget
import MettapediaFourColor.StraightPoleBranchShape

/-!
# A pentagon pays in full unless it meets a branch

For a pentagon surrounded by fives and sevens, each adjacent pair
of fives costs two units. No three are consecutive, so there is
at most one such pair. The bonus restores those two units unless
some vertex of the corresponding triangle branches.
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t : W}

open Port.Wheel Parallel Ternary EvenWheelBoundaryReading

def band (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  (atFives G p).filter (Bump G p)

theorem in_band : x ∈ band G p ↔ G.Adj p x ∧ G.degree x = 5 ∧ Bump G p x := by
  simp [band, mem_atFives, and_assoc]

theorem reverse {x p : W} (m : x ∈ band G p) (dp : G.degree p = 5) : p ∈ band G x := by
  obtain ⟨px, _, y, py, xy, dy⟩ := in_band.mp m
  exact in_band.mpr ⟨px.symm, dp, y, xy, py, dy⟩

def contribution (t a b c : Bool) : ℕ :=
  if b then 0 else if a && c then 4 else if a || c then 3 else if t then 4 else 2

def touched (a b c : Bool) : ℕ := if b && (a || c) then 1 else 0
def gains (s : Fin 5 → Bool) (t : Bool) :=
  ∑ i, contribution t (s i) (s (i + 1)) (s (i + 1 + 1))
def pairs (s : Fin 5 → Bool) :=
  ∑ i, touched (s i) (s (i + 1)) (s (i + 1 + 1))
def admissible (s : Fin 5 → Bool) : Prop :=
  ∀ j, ¬ (s (j + 1) = true ∧ s (j + 2) = true ∧ s (j + 3) = true)

instance (s : Fin 5 → Bool) : Decidable (admissible s) := by
  unfold admissible
  infer_instance

def paired (s : Fin 5 → Bool) : Prop :=
  ∀ i, s (i + 1) = true → s i = true ∨ s (i + 1 + 1) = true

instance (s : Fin 5 → Bool) : Decidable (paired s) := by
  unfold paired
  infer_instance

theorem neighbours (s : Fin 5 → Bool) (valid : admissible s) :
    pairs s ≤ 2 ∧ gains s false + pairs s = 10 ∧ (paired s → 10 ≤ gains s true) := by
  have check : ∀ a b c d e : Bool, let t : Fin 5 → Bool := ![a, b, c, d, e]
      admissible t → pairs t ≤ 2 ∧ gains t false + pairs t = 10 ∧
        (paired t → 10 ≤ gains t true) := by
    decide +kernel
  have eq : ![s 0, s 1, s 2, s 3, s 4] = s := by funext i; fin_cases i <;> rfl
  have read := check (s 0) (s 1) (s 2) (s 3) (s 4)
  dsimp only at read
  rw [eq] at read
  exact read valid

variable [Fintype W] (d : G.Dart) (num : G.degree d.fst = 0 + 5)
local notation "Z" => (fun i : Index 0 => places R d i)
local notation "F" => (fun i : Index 0 => decide (G.degree (Z i) = 5))

include geo num
theorem valid (guard : Guards R) : admissible F := by
  have ok := (small_rules geo guard d num (by omega)).2.2
  have eq (i : Index 0) : G.degree (Z i) = 5 ↔ rowTier R d i = 5 :=
    (tier_of (geo.minimum_degree (Z i))).1.symm
  simpa only [admissible, decide_eq_true_eq, eq] using ok

omit [Fintype W] in
theorem paid_row [Finite W] (good : Clean G d.fst) :
    paidAt G d.fst = gains F (decide (Badge G d.fst)) := by
  let _ := Fintype.ofFinite W
  rw [paidAt, around_sum d num geo.cyclic]
  apply Finset.sum_congr rfl
  intro i _
  have s (j : Index 0) : G.Adj d.fst (Z j) := petal_adjacent R d _
  have m := s (i + 1)
  have five : G.degree d.fst = 5 := num
  rcases good _ m with dp | dp
  · simp [contribution, invoice, premium, dp]
  have z := fee geo m (s i) (places_adj geo d num i).symm (s (i + 1 + 1))
    (places_adj geo d num (i + 1)) (places_ne geo d num i) five dp
  rw [z]
  by_cases a : G.degree (Z i) = 5 <;> by_cases b : G.degree (Z (i + 1 + 1)) = 5 <;>
    by_cases c : Badge G d.fst <;> simp [contribution, premium, arm, extra, dp, a, b, c]

omit [Fintype W] in
theorem band_row [Finite W] : (band G d.fst).card = pairs F := by
  let _ := Fintype.ofFinite W
  let c (x) : ℕ := if G.degree x = 5 ∧ Bump G d.fst x then 1 else 0
  have eq : (band G d.fst).card = ∑ x ∈ G.neighborFinset d.fst, c x := by
    unfold c band atFives
    rw [Finset.filter_filter, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [eq, around_sum d num geo.cyclic]
  apply Finset.sum_congr rfl
  intro i _
  have s (j : Index 0) : G.Adj d.fst (Z j) := petal_adjacent R d _
  have both := (flaps geo (s (i + 1)) (s i) (places_adj geo d num i).symm (s (i + 1 + 1))
    (places_adj geo d num (i + 1)) (places_ne geo d num i)).1
  simp [touched, c, both]


omit [Fintype W] in
theorem paired_row [Finite W] (b : Badge G d.fst) : paired F := by
  let _ := Fintype.ofFinite W
  intro i
  simp only [decide_eq_true_eq]
  have s (j : Index 0) : G.Adj d.fst (Z j) := petal_adjacent R d _
  have both := (flaps geo (s (i + 1)) (s i) (places_adj geo d num i).symm (s (i + 1 + 1))
    (places_adj geo d num (i + 1)) (places_ne geo d num i)).1
  exact fun dx => both.mp (b.pair (s (i + 1)) dx).1

omit num in
theorem band_small (guard : Guards R) (dp : G.degree p = 5) : (band G p).card ≤ 2 := by
  obtain ⟨x, e⟩ := (degree_pos_iff_exists_adj (G := G) (v := p)).mp (by omega)
  let t : G.Dart := ⟨(p, x), e⟩
  have n : G.degree t.fst = 0 + 5 := dp
  exact (band_row geo t n).le.trans (neighbours _ (valid geo t n guard)).1

omit num in
theorem clean_loss (guard : Guards R) (dp : G.degree p = 5) (clean : Clean G p) :
    loss G p ≤ (band G p).card ∧ (Badge G p → loss G p = 0) := by
  obtain ⟨x, e⟩ := (degree_pos_iff_exists_adj (G := G) (v := p)).mp (by omega)
  let t : G.Dart := ⟨(p, x), e⟩
  have n : G.degree t.fst = 0 + 5 := dp
  change loss G t.fst ≤ (band G t.fst).card ∧ (Badge G t.fst → loss G t.fst = 0)
  rw [loss, band_row geo t n, paid_row geo t n clean]
  obtain ⟨_, unmarked, marked⟩ := neighbours _ (valid geo t n guard)
  dsimp only at unmarked marked
  by_cases b : Badge G t.fst
  · have := marked (paired_row geo t n b)
    simp only [b, decide_true]
    omega
  simp only [b, decide_false, false_implies, and_true]
  omega

end
end FourColor.Augment.Local.Straight.Surround.Hinge
