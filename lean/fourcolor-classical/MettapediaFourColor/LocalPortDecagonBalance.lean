import MettapediaFourColor.LocalPortDecagonData

/-!
# The two ends and middle edge together pay for the opposite spoke

Use the cyclic order P A B Q U V T at the hub H. The rim starts
with seven sites along the outside of P A B Q, followed by U V T.
Compare the three possible defects HP, AB, HQ with HV. A proper
filling gets a marker in both directions. The geometric comparison
uses the resulting inequality only on words with no proper filling.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Decagon
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord Moment
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

def change (x : ℕ) := x ^^^ (x <<< 1)

def four (f : Ink → ℤ) := f (0,0) + f (1,0) + f (0,1) + f (1,1)

abbrev allowsP (w : Rim) (p : Ink) :=
  p ≠ w 9 ∧ p ≠ w 0 ∧ p ≠ w 1

abbrev allowsA (w : Rim) (p a : Ink) :=
  a ≠ p ∧ a ≠ w 1 ∧ a ≠ w 2 ∧ a ≠ w 3

abbrev allowsB (w : Rim) (b : Ink) :=
  b ≠ w 3 ∧ b ≠ w 4 ∧ b ≠ w 5

abbrev allowsQ (w : Rim) (b q : Ink) :=
  q ≠ b ∧ q ≠ w 5 ∧ q ≠ w 6 ∧ q ≠ w 7

abbrev clear (w : Rim) (a b h : Ink) :=
  h ≠ a ∧ h ≠ b ∧ h ≠ w 7 ∧ h ≠ w 9

def price (d : Bool) : ℤ := if d then -2 else 2

def earn (d : Bool) (w : Rim) (p a b q h : Ink) : ℤ :=
  if clear w a b h then
    if h = p then
      if a ≠ b ∧ h ≠ q ∧ h ≠ w 8 then -price d else 0
    else if a = b then
      if h ≠ q ∧ h ≠ w 8 then -price d else 0
    else if h = q then
      if h ≠ w 8 then -price d else 0
    else if h = w 8 then price d else 4194304
  else 0

def income (d : Bool) (w : Rim) :=
  four fun p => if allowsP w p then
    four fun a => if allowsA w p a then
      four fun b => if allowsB w b then
        four fun q => if allowsQ w b q then
          four fun h => earn d w p a b q h
        else 0
      else 0
    else 0
  else 0

def bound (d : Bool) (x y : ℕ) :=
  decide (fee d y x + fee d x y + fee d (x ^^^ y) x ≤ income d (word x y))

def balance (x y : ℕ) :=
  if (change x ||| change y) == 1023 then bound false x y && bound true x y
  else true

def checkBalance (x : ℕ) := (List.range 512).all (balance x)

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
private theorem columns_16 : columns 16 = true := by decide +kernel
private theorem columns_17 : columns 17 = true := by decide +kernel
private theorem columns_18 : columns 18 = true := by decide +kernel
private theorem columns_19 : columns 19 = true := by decide +kernel
private theorem columns_20 : columns 20 = true := by decide +kernel
private theorem columns_21 : columns 21 = true := by decide +kernel
private theorem columns_22 : columns 22 = true := by decide +kernel
private theorem columns_23 : columns 23 = true := by decide +kernel
private theorem columns_24 : columns 24 = true := by decide +kernel
private theorem columns_25 : columns 25 = true := by decide +kernel
private theorem columns_26 : columns 26 = true := by decide +kernel
private theorem columns_27 : columns 27 = true := by decide +kernel
private theorem columns_28 : columns 28 = true := by decide +kernel
private theorem columns_29 : columns 29 = true := by decide +kernel
private theorem columns_30 : columns 30 = true := by decide +kernel
private theorem columns_31 : columns 31 = true := by decide +kernel

theorem columnsOK {b : ℕ} (hb : b < 512) : checkBalance b = true := by
  have h : columns (b / 16) = true := by
    have j : b / 16 < 32 := by omega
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
    · exact columns_16
    · exact columns_17
    · exact columns_18
    · exact columns_19
    · exact columns_20
    · exact columns_21
    · exact columns_22
    · exact columns_23
    · exact columns_24
    · exact columns_25
    · exact columns_26
    · exact columns_27
    · exact columns_28
    · exact columns_29
    · exact columns_30
    · exact columns_31
  have y := List.all_eq_true.mp h (b % 16) (List.mem_range.mpr (by omega))
  simpa only [Nat.mod_add_div] using y

end FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Decagon
