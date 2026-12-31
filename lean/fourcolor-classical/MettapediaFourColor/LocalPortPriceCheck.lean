import MettapediaFourColor.LocalPortPriceData

/-!
# Verifying all negative prices

The two coordinates of each normalised rim are at most 255.
The returned interval toggles exactly its positions on the second
coordinate. This proves the orbit part of the price test.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Nine
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord Moment
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

-- Keep kernel evaluation local to one block of sixteen split words.
set_option Elab.async false
def part (j : ℕ) := (List.range 16).all fun i => checkRow (i + 16 * j)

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

theorem rowOK {b : ℕ} (hb : b < 256) : checkRow b = true := by
  have h : part (b / 16) = true := by
    have j : b / 16 < 16 := by omega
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
  have y := List.all_eq_true.mp h (b % 16) (List.mem_range.mpr (by omega))
  simpa only [Nat.mod_add_div] using y

theorem assignment {b x : ℕ} (hb : b < 256) (neg : fee b x < 0)
    (ps : Arcs 9) (hp : ps ∈ lists (read b) 4 (turns (read b))) :
    0 ≤ sumCode b ps x := by
  have yes := at_key hb (rowOK hb) neg
  rw [audit, ite_eq_left neg] at yes
  exact of_decide_eq_true (List.all_eq_true.mp yes ps hp)

noncomputable def quotePrice (a : Ink) (v : Rim) :=
  fee (pack (bit a ∘ v)) (pack (track a ∘ v))

theorem sum_eq (a : Ink) (nz : a ≠ 0) (v : Rim) (ps : Arcs 9) :
    roll (quotePrice a) a ps v =
      sumCode (pack (bit a ∘ v)) ps (pack (track a ∘ v)) := by
  induction ps generalizing v with
  | nil => rfl
  | cons ij ps ih =>
    obtain ⟨i,j⟩ := ij
    have same : bit a ∘ paint v a (arcBit i j) = bit a ∘ v := funext fun _ => paint_bit _
    rw [roll, sumCode, ih, ih, same, pack_arc v a nz]

theorem check_price (w : Rim) (zero : w 0 = 0) (a : Ink) (nz : a ≠ 0)
    (neg : quotePrice a w < 0) (ps : Arcs 9)
    (hp : ps ∈ lists (bit a ∘ w) 4 (turns (bit a ∘ w))) :
    0 ≤ roll (quotePrice a) a ps w := by
  rw [sum_eq _ nz]
  apply assignment (pack_lt _) neg
  have z : (bit a ∘ w) 0 = 0 := by simp [zero,bit]
  rwa [read_pack z]

end FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Nine
