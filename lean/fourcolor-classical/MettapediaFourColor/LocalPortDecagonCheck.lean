import MettapediaFourColor.LocalPortDecagonData

/-!
# Verifying both signs of a price

The two coordinates of each normalised rim are at most 511.
The returned interval toggles exactly its positions on the second
coordinate. This proves the orbit part of the price test.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Decagon
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord Moment
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

def signs (b : ℕ) := if b = 341 then true else checkRow false b && checkRow true b

set_option Elab.async false
def part (j : ℕ) := (List.range 16).all fun i => signs (i + 16 * j)

private theorem part_0 : part 0 = true := by decide +kernel
private theorem part_1 : part 1 = true := by decide +kernel
private theorem part_2 : part 2 = true := by decide +kernel
private theorem part_3 : part 3 = true := by decide +kernel
private theorem part_4 : part 4 = true := by decide +kernel
private theorem part_5 : part 5 = true := by decide +kernel
private theorem part_6 : part 6 = true := by decide +kernel
private theorem part_7 : part 7 = true := by decide +kernel
private theorem part_8 : part 8 = true := by decide +kernel
private theorem part_9 : part 9 = true := by decide +kernel
private theorem part_10 : part 10 = true := by decide +kernel
private theorem part_11 : part 11 = true := by decide +kernel
private theorem part_12 : part 12 = true := by decide +kernel
private theorem part_13 : part 13 = true := by decide +kernel
private theorem part_14 : part 14 = true := by decide +kernel
private theorem part_15 : part 15 = true := by decide +kernel
private theorem part_16 : part 16 = true := by decide +kernel
private theorem part_17 : part 17 = true := by decide +kernel
private theorem part_18 : part 18 = true := by decide +kernel
private theorem part_19 : part 19 = true := by decide +kernel
private theorem part_20 : part 20 = true := by decide +kernel
private theorem part_21 : part 21 = true := by decide +kernel
private theorem part_22 : part 22 = true := by decide +kernel
private theorem part_23 : part 23 = true := by decide +kernel
private theorem part_24 : part 24 = true := by decide +kernel
private theorem part_25 : part 25 = true := by decide +kernel
private theorem part_26 : part 26 = true := by decide +kernel
private theorem part_27 : part 27 = true := by decide +kernel
private theorem part_28 : part 28 = true := by decide +kernel
private theorem part_29 : part 29 = true := by decide +kernel
private theorem part_30 : part 30 = true := by decide +kernel
private theorem part_31 : part 31 = true := by decide +kernel

theorem rowOK {b : ℕ} (hb : b < 512) : signs b = true := by
  have h : part (b / 16) = true := by
    have j : b / 16 < 32 := by omega
    generalize b / 16 = t at *
    interval_cases t
    · exact part_0
    · exact part_1
    · exact part_2
    · exact part_3
    · exact part_4
    · exact part_5
    · exact part_6
    · exact part_7
    · exact part_8
    · exact part_9
    · exact part_10
    · exact part_11
    · exact part_12
    · exact part_13
    · exact part_14
    · exact part_15
    · exact part_16
    · exact part_17
    · exact part_18
    · exact part_19
    · exact part_20
    · exact part_21
    · exact part_22
    · exact part_23
    · exact part_24
    · exact part_25
    · exact part_26
    · exact part_27
    · exact part_28
    · exact part_29
    · exact part_30
    · exact part_31
  have y := List.all_eq_true.mp h (b % 16) (List.mem_range.mpr (by omega))
  simpa only [Nat.mod_add_div] using y

def item (d : Bool) (b i : ℕ) :=
  let k := keyAt (row b) i
  audit d b k && audit d b (k ^^^ b)

def pair341 (i : ℕ) := item false 341 i && item true 341 i

def heavy (j : ℕ) := (List.range 8).all fun i => pair341 (i + 8 * j)

private theorem heavy_0 : heavy 0 = true := by decide +kernel
private theorem heavy_1 : heavy 1 = true := by decide +kernel
private theorem heavy_2 : heavy 2 = true := by decide +kernel
private theorem heavy_3 : heavy 3 = true := by decide +kernel
private theorem heavy_4 : heavy 4 = true := by decide +kernel
private theorem heavy_5 : heavy 5 = true := by decide +kernel
private theorem heavy_6 : heavy 6 = true := by decide +kernel
private theorem heavy_7 : heavy 7 = true := by decide +kernel
private theorem heavy_8 : heavy 8 = true := by decide +kernel
private theorem heavy_9 : heavy 9 = true := by decide +kernel
private theorem heavy_10 : heavy 10 = true := by decide +kernel
private theorem heavy_11 : heavy 11 = true := by decide +kernel
private theorem heavy_12 : heavy 12 = true := by decide +kernel
private theorem heavy_13 : heavy 13 = true := by decide +kernel
private theorem heavy_14 : heavy 14 = true := by decide +kernel
private theorem heavy_15 : heavy 15 = true := by decide +kernel
private theorem heavy_16 : heavy 16 = true := by decide +kernel
private theorem heavy_17 : heavy 17 = true := by decide +kernel
private theorem heavy_18 : heavy 18 = true := by decide +kernel
private theorem heavy_19 : heavy 19 = true := by decide +kernel
private theorem heavy_20 : heavy 20 = true := by decide +kernel
private theorem heavy_21 : heavy 21 = true := by decide +kernel
private theorem heavy_22 : heavy 22 = true := by decide +kernel
private theorem heavy_23 : heavy 23 = true := by decide +kernel
private theorem heavy_24 : heavy 24 = true := by decide +kernel
private theorem heavy_25 : heavy 25 = true := by decide +kernel
private theorem heavy_26 : heavy 26 = true := by decide +kernel
private theorem heavy_27 : heavy 27 = true := by decide +kernel
private theorem heavy_28 : heavy 28 = true := by decide +kernel
private theorem heavy_29 : heavy 29 = true := by decide +kernel
private theorem heavy_30 : heavy 30 = true := by decide +kernel
private theorem heavy_31 : heavy 31 = true := by decide +kernel

theorem pair341_ok {b : ℕ} (hb : b < 256) : pair341 b = true := by
  have h : heavy (b / 8) = true := by
    have j : b / 8 < 32 := by omega
    generalize b / 8 = t at *
    interval_cases t
    · exact heavy_0
    · exact heavy_1
    · exact heavy_2
    · exact heavy_3
    · exact heavy_4
    · exact heavy_5
    · exact heavy_6
    · exact heavy_7
    · exact heavy_8
    · exact heavy_9
    · exact heavy_10
    · exact heavy_11
    · exact heavy_12
    · exact heavy_13
    · exact heavy_14
    · exact heavy_15
    · exact heavy_16
    · exact heavy_17
    · exact heavy_18
    · exact heavy_19
    · exact heavy_20
    · exact heavy_21
    · exact heavy_22
    · exact heavy_23
    · exact heavy_24
    · exact heavy_25
    · exact heavy_26
    · exact heavy_27
    · exact heavy_28
    · exact heavy_29
    · exact heavy_30
    · exact heavy_31
  have y := List.all_eq_true.mp h (b % 8) (List.mem_range.mpr (by omega))
  simpa only [Nat.mod_add_div] using y

theorem valid (d : Bool) : Schedule.Valid row d := by
  refine ⟨widths, ?_⟩
  intro b lt
  by_cases e : b = 341
  · subst b
    change checkRow d 341 = true
    unfold checkRow Schedule.checkRow
    apply List.all_eq_true.mpr
    intro i mi
    have hi := List.mem_range.mp mi
    have span : row 341 % 1024 = 256 := by decide +kernel
    rw [span] at hi
    have pair := Bool.and_eq_true_iff.mp (pair341_ok hi)
    cases d
    · exact pair.1
    · exact pair.2
  · have yes := rowOK lt
    rw [signs, ite_eq_right e] at yes
    have h := Bool.and_eq_true_iff.mp yes
    cases d
    · exact h.1
    · exact h.2

noncomputable abbrev quotePrice := Schedule.quotePrice row

theorem check_price (d : Bool) (w : Rim) (zero : w 0 = 0) (a : Ink) (nz : a ≠ 0)
    (neg : quotePrice d a w < 0) (ps : Arcs 10)
    (hp : ps ∈ lists (bit a ∘ w) 5 (turns (bit a ∘ w))) :
    0 ≤ roll (quotePrice d a) a ps w :=
  Schedule.check_price row d (valid d) w zero a nz neg ps hp

end FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Decagon
