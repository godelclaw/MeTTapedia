import MettapediaFourColor.LocalPortPriceCheck

/-!
# The seven spokes and a nine-position window

Five outside sites are followed by four neighbours of the
centre. The other three neighbours X, Y, Z have degrees five,
six, five. A legal assignment with the sole defect at HX
costs 36. A sole defect at HU or HV earns 16. An assignment
with no defect is used only on words outside the theorem.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Nine
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord Moment
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

def word (x y : ℕ) : Rim := fun i => (read x i, read y i)

def change (x : ℕ) := x ^^^ (x <<< 1)

def four (f : Ink → ℤ) := f (0,0) + f (1,0) + f (0,1) + f (1,1)

abbrev allowX (w : Rim) (x : Ink) :=
  x ≠ w 8 ∧ x ≠ w 0 ∧ x ≠ w 1

abbrev allowY (w : Rim) (x y : Ink) :=
  y ≠ x ∧ y ≠ w 1 ∧ y ≠ w 2 ∧ y ≠ w 3

abbrev allowZ (w : Rim) (y z : Ink) :=
  z ≠ y ∧ z ≠ w 3 ∧ z ≠ w 4 ∧ z ≠ w 5

abbrev clear (w : Rim) (y z h : Ink) :=
  h ≠ y ∧ h ≠ z ∧ h ≠ w 7 ∧ h ≠ w 8

def earn (w : Rim) (x y z h : Ink) : ℤ :=
  if clear w y z h then
    if h = x then
      if h ≠ w 5 ∧ h ≠ w 6 then -36 else 0
    else if h = w 5 then
      if h ≠ w 6 then 16 else 0
    else if h = w 6 then 16 else 16384
  else 0

def income (w : Rim) :=
  four fun x => if allowX w x then
    four fun y => if allowY w x y then
      four fun z => if allowZ w y z then
        four fun h => earn w x y z h
      else 0
    else 0
  else 0

def balance (x y : ℕ) :=
  if (change x ||| change y) == 511 then
    decide (fee y x + fee x y + fee (x ^^^ y) x ≤ income (word x y))
  else true

def checkBalance (x : ℕ) := (List.range 256).all (balance x)

-- Each kernel computation covers sixteen choices of the first column.
set_option Elab.async false
def columns (j : ℕ) := (List.range 16).all fun i => checkBalance (i + 16 * j)

private theorem columns_0 : columns 0 = true := by decide +kernel
private theorem columns_1 : columns 1 = true := by decide +kernel
private theorem columns_2 : columns 2 = true := by decide +kernel
private theorem columns_3 : columns 3 = true := by decide +kernel
private theorem columns_4 : columns 4 = true := by decide +kernel
private theorem columns_5 : columns 5 = true := by decide +kernel
private theorem columns_6 : columns 6 = true := by decide +kernel
private theorem columns_7 : columns 7 = true := by decide +kernel
private theorem columns_8 : columns 8 = true := by decide +kernel
private theorem columns_9 : columns 9 = true := by decide +kernel
private theorem columns_10 : columns 10 = true := by decide +kernel
private theorem columns_11 : columns 11 = true := by decide +kernel
private theorem columns_12 : columns 12 = true := by decide +kernel
private theorem columns_13 : columns 13 = true := by decide +kernel
private theorem columns_14 : columns 14 = true := by decide +kernel
private theorem columns_15 : columns 15 = true := by decide +kernel

theorem columnsOK {b : ℕ} (hb : b < 256) : checkBalance b = true := by
  have h : columns (b / 16) = true := by
    have j : b / 16 < 16 := by omega
    generalize b / 16 = t at *
    interval_cases t
    · exact columns_0
    · exact columns_1
    · exact columns_2
    · exact columns_3
    · exact columns_4
    · exact columns_5
    · exact columns_6
    · exact columns_7
    · exact columns_8
    · exact columns_9
    · exact columns_10
    · exact columns_11
    · exact columns_12
    · exact columns_13
    · exact columns_14
    · exact columns_15
  have y := List.all_eq_true.mp h (b % 16) (List.mem_range.mpr (by omega))
  simpa only [Nat.mod_add_div] using y

end FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Nine
