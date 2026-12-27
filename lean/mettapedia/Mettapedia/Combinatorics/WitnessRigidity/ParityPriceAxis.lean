import Mettapedia.Combinatorics.WitnessRigidity.ParityPriceArea

/-!
# How many labels can one direction save?

Costs are doubled throughout to keep the arithmetic integral. The
finite assumptions distinguish only the 3 by 3 and 3 by 4 counts.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
open Finset MirrorPrice
open scoped Classical

variable {I X : Type*}

noncomputable section

structure Axis where
  rows : Bool → Side
  price : ℕ
  high : ℕ
  base : 4 * ((rows true).area + (rows false).area) ≤ price
  choose : ∀ b, 8 * (rows b).area ≤ high
  three : (rows true).n = 3 → (rows false).n = 3 → 752 ≤ price
  mixed : ∀ b, (rows b).n = 3 → (rows (!b)).n = 4 → 648 ≤ price ∧ 720 ≤ high

namespace Axis

variable (d : Axis)

def count := (d.rows true).n + (d.rows false).n
def area := (d.rows true).area + (d.rows false).area
def low := d.area + 22*d.count - 304
def changed := 2 * max (d.rows true).area (d.rows false).area + 22*d.count - 304

theorem floor : 304 ≤ d.area + 22*d.count := by
  have := (d.rows true).floor
  have := (d.rows false).floor
  unfold count area
  omega

theorem comparison : d.low ≤ d.changed := by
  unfold low changed area
  omega

theorem uneven (h : (d.rows true).n ≠ (d.rows false).n) : 22 ≤ d.changed := by
  have := (d.rows true).floor
  have := (d.rows false).floor
  unfold changed count
  omega

theorem few (h : d.changed ≤ 58) (b : Bool) (e : (d.rows b).n < 3) :
    (d.rows true).n = 2 ∧ (d.rows false).n = 2 ∧ 40 ≤ d.low := by
  have := (d.rows true).pos
  have := (d.rows false).pos
  have := (d.rows true).small.1
  have := (d.rows false).small.1
  have := (d.rows true).small.2.1
  have := (d.rows false).small.2.1
  unfold changed count at h
  unfold low area count
  cases b <;> omega

def regular := d.count = 6

def excess := if d.regular then d.price - 752 else 0
def extra := d.count - 6

theorem three_each (h : ∀ b, 3 ≤ (d.rows b).n) (g : d.regular) :
    (d.rows true).n = 3 ∧ (d.rows false).n = 3 := by
  have := h true
  have := h false
  unfold regular count at g
  omega

theorem one_more (h : ∀ b, 3 ≤ (d.rows b).n) (e : d.extra = 1) :
    648 ≤ d.price ∧ 720 ≤ d.high := by
  have := h true
  have := h false
  unfold extra count at e
  have a := d.mixed true
  have b := d.mixed false
  simp only [Bool.not_true,Bool.not_false] at a b
  omega

theorem ordinary (h : ∀ b, 3 ≤ (d.rows b).n) (u : d.extra ≤ 3) :
    752 + d.excess ≤ d.price + 120*d.extra := by
  by_cases e : d.regular
  · have ⟨a,b⟩ := d.three_each h e
    have := d.three a b
    rw [excess,ite_eq_left e]
    omega
  rw [excess,ite_eq_right e]
  by_cases j : d.extra = 1
  · have := d.one_more h j
    omega
  have := d.base
  have := h true
  have := h false
  have := (d.rows true).floor
  have := (d.rows false).floor
  unfold regular count at e
  unfold extra count at j u ⊢
  omega

theorem elevated (h : ∀ b, 3 ≤ (d.rows b).n) (u : d.extra ≤ 3) : 512 ≤ d.high := by
  have := h true
  have := h false
  have := d.choose true
  have := d.choose false
  have := (d.rows true).floor
  have := (d.rows false).floor
  unfold extra count at u
  omega

end Axis

end

end Mettapedia.Combinatorics.WitnessRigidity.ParityPrice
