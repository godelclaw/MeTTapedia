import MettapediaFourColor.StraightBranchReliefAcross

/-!
# Paying for a pentagon according to its two flanks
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

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

namespace Relief
open Wide Port.Height.Flood

/-- Two, three or four units off a pentagon triangle.
On a triangle a singleton pays four and a middle pays five. -/
def price (t a b : Bool) : ℕ :=
  if a && b then if t then 5 else 4
  else if a || b then 3
  else if t then 4 else 2

def invoiceAt (G : SimpleGraph W) [G.LocallyFinite] (p h : W) : ℕ :=
  if G.degree p = 5 ∧ G.degree h ≠ 5 then
    if Double G p h then if Triangle G p then 5 else 4
    else if Bump G p h then 3 else if Triangle G p then 4 else 2
  else 0

def paidBy (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  ∑ h ∈ G.neighborFinset p, invoiceAt G p h

def receiptAt (R : Data G) (h p : W) : ℤ :=
  (invoiceAt G p h : ℤ) + (if Passage R p h then 1 else 0)

def charge (R : Data G) (h : W) : ℤ :=
  (∑ p ∈ G.neighborFinset h, receiptAt R h p) -
    ∑ p ∈ G.neighborFinset h, (if Passage R h p then 1 else 0 : ℤ)

def base (s : Fin 5 → Bool) (t : Bool) :=
  ∑ i, if s (i+1) then 0 else price t (s i) (s (i+1+1))

theorem pentagonal (s : Fin 5 → Bool) (t : Bool)
    (ok : admissible s) (active : ∀ i, s i → s (i + 1) → t) : 10 ≤ base s t := by
  have check : ∀ a b c d e t : Bool, let s : Fin 5 → Bool := ![a,b,c,d,e]
      admissible s → (∀ i, s i → s (i + 1) → t) → 10 ≤ base s t := by decide +kernel
  have eq : ![s 0, s 1, s 2, s 3, s 4] = s := by funext i; fin_cases i <;> rfl
  have read := check (s 0) (s 1) (s 2) (s 3) (s 4) t
  dsimp only at read
  rw [eq] at read
  exact read ok active

include geo
omit [Fintype W] in
theorem fee [Finite W] (dp : G.degree p = 5)
    (ph : G.Adj p h) (px : G.Adj p x) (hx : G.Adj h x)
    (py : G.Adj p y) (hy : G.Adj h y) (ne : x ≠ y) :
    invoiceAt G p h =
      if G.degree h = 5 then 0 else
        price (decide (Triangle G p)) (decide (G.degree x = 5)) (decide (G.degree y = 5)) := by
  obtain ⟨one, two⟩ := flaps geo ph px hx py hy ne
  simp only [invoiceAt, dp, one, two, true_and, price, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]
  by_cases e : G.degree h = 5 <;> simp [e]

open Port.Wheel Parallel Ternary EvenWheelBoundaryReading Window
variable (d : G.Dart) (num : G.degree d.fst = 0 + 5)
local notation "Z" => (fun i : Index 0 => places R d i)
local notation "F" => (fun i : Index 0 => decide (G.degree (Z i) = 5))

include num in
omit [Fintype W] in
theorem crown [Finite W] (shut : ¬ HasWindow R) : admissible F := by
  let _ := Fintype.ofFinite W
  intro i
  simp only [decide_eq_true_eq]
  rintro ⟨x, y, w⟩
  apply shut
  apply rotate_window geo d num crownFive crownFive_works i
  intro j
  fin_cases j <;> first | exact .inl rfl | exact .inr x | exact .inr y | exact .inr w

include num in
omit [Fintype W] in
theorem source [Finite W] (shut : ¬ HasWindow R) : 10 ≤ paidBy G d.fst := by
  let _ := Fintype.ofFinite W
  have s (j : Index 0) : G.Adj d.fst (Z j) := petal_adjacent R d _
  have tri (i : Index 0) : F i → F (i+1) → decide (Triangle G d.fst) := by
    simp only [decide_eq_true_eq]
    exact fun a b => ⟨_, _, s i, s _, places_adj geo d num i, a, b⟩
  apply (pentagonal _ _ (crown geo d num shut) tri).trans_eq
  rw [paidBy, around_sum d num geo.cyclic, base]
  apply Finset.sum_congr rfl
  intro i _
  rw [fee geo num (s (i+1)) (s i) (places_adj geo d num i).symm (s (i+1+1))
    (places_adj geo d num (i+1)) (places_ne geo d num i)]
  simp only [decide_eq_true_eq]

theorem supply (shut : ¬ HasWindow R) :
    10 * ((Fives G).card : ℤ) ≤ ∑ h, charge R h := by
  have send (p) (hp : p ∈ Fives G) : 10 ≤ paidBy G p := by
    have dp := (Finset.mem_filter.mp hp).2
    obtain ⟨x, e⟩ := (degree_pos_iff_exists_adj (G := G) (v := p)).mp (by omega)
    exact source geo (⟨(p,x),e⟩ : G.Dart) dp shut
  have a := Finset.sum_le_sum send
  have eq : (∑ p ∈ Fives G, paidBy G p) = ∑ p, paidBy G p := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro p _ off
    have d : G.degree p ≠ 5 := by simpa [Fives] using off
    simp [paidBy, invoiceAt, d]
  rw [eq, Finset.sum_const, smul_eq_mul, mul_comm] at a
  apply le_trans (b := ((∑ p, paidBy G p : ℕ) : ℤ)) (by exact_mod_cast a)
  unfold paidBy charge receiptAt
  push_cast
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Hinge.flip G (fun p h => (invoiceAt G p h : ℤ)),
    Hinge.flip G (fun p h => if Passage R p h then (1 : ℤ) else 0)]
  omega

end Relief

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
