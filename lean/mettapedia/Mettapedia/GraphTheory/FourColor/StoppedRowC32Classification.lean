import Mettapedia.GraphTheory.FourColor.StoppedRowChordedRepair
import Mettapedia.GraphTheory.FourColor.StoppedRowColourTransport

/-!
# Exact smaller-map colouring inputs for the six-port stopped row

The local star equations classify every proper smaller colouring after fixing
its three colours at one vertex. The ten representatives occupy a 300-byte
flat word. The proof branches only on nonzero colours not already excluded
by neighbouring edges; no colouring enumeration is assumed as an axiom.
This classification does not itself provide a repair selector.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedRowC32Classification

open StoppedRowCommandCheck StoppedRowCommandConsumers.ChordedC32

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def canonicalData : ByteArray := ByteArray.mk #[
  1, 2, 3, 1, 2, 3, 1, 2, 3, 2, 3, 3, 1, 2, 3, 3, 1, 1, 2, 1, 1, 1, 3, 2, 1, 2, 3, 3, 2, 2, 1, 2,
  3, 1, 2, 3, 1, 3, 2, 2, 3, 3, 1, 2, 3, 1, 2, 1, 1, 2, 2, 1, 3, 2, 3, 3, 1, 1, 3, 2, 1, 2, 3, 1,
  3, 2, 1, 3, 2, 3, 2, 1, 3, 2, 2, 2, 1, 1, 3, 1, 2, 3, 1, 1, 3, 3, 2, 1, 3, 2, 1, 2, 3, 1, 3, 2,
  2, 1, 3, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 1, 2, 3, 1, 2, 1, 2, 3, 3, 1, 2, 1, 2, 3, 2, 1, 3, 3, 1,
  2, 2, 3, 1, 3, 1, 2, 2, 3, 1, 2, 1, 3, 3, 2, 1, 3, 3, 2, 2, 1, 1, 1, 2, 3, 2, 1, 3, 3, 1, 2, 2,
  3, 3, 1, 1, 2, 3, 2, 1, 1, 2, 2, 3, 2, 1, 2, 3, 1, 1, 3, 3, 1, 2, 3, 2, 3, 1, 1, 2, 3, 3, 2, 3,
  1, 1, 2, 3, 1, 2, 1, 3, 2, 3, 2, 1, 2, 1, 2, 1, 3, 3, 1, 2, 3, 2, 3, 1, 2, 1, 3, 3, 2, 3, 1, 1,
  1, 2, 3, 2, 1, 3, 2, 2, 3, 3, 1, 1, 2, 3, 1, 2, 1, 2, 3, 2, 3, 1, 2, 3, 1, 2, 3, 1, 3, 1, 1, 1,
  2, 3, 2, 1, 3, 3, 2, 2, 3, 2, 3, 2, 1, 1, 1, 2, 3, 2, 3, 1, 2, 3, 1, 2, 3, 3, 1, 1, 1, 2, 1, 3,
  2, 1, 1, 2, 3, 3, 1, 2, 3, 3, 2, 2
]

def canonical (j : Fin 10) (e : Fin 30) : Color := colour canonicalData (30 * j.val + e.val)

private theorem force_red {x : Color} (hx : x ≠ 0) (hb : x ≠ blue) (hp : x ≠ purple) : x = red := by
  rcases eq_red_or_eq_blue_or_eq_purple_of_ne_zero x hx with h | h | h
  · exact h
  · exact (hb h).elim
  · exact (hp h).elim

private theorem force_blue {x : Color} (hx : x ≠ 0) (hr : x ≠ red) (hp : x ≠ purple) : x = blue := by
  rcases eq_red_or_eq_blue_or_eq_purple_of_ne_zero x hx with h | h | h
  · exact (hr h).elim
  · exact h
  · exact (hp h).elim

private theorem force_purple {x : Color} (hx : x ≠ 0) (hr : x ≠ red) (hb : x ≠ blue) : x = purple := by
  rcases eq_red_or_eq_blue_or_eq_purple_of_ne_zero x hx with h | h | h
  · exact (hr h).elim
  · exact (hb h).elim
  · exact h

private theorem avoid_red {x : Color} (hx : x ≠ 0) (hr : x ≠ red) : x = blue ∨ x = purple := by
  rcases eq_red_or_eq_blue_or_eq_purple_of_ne_zero x hx with h | h | h
  · exact (hr h).elim
  · exact Or.inl h
  · exact Or.inr h

private theorem avoid_blue {x : Color} (hx : x ≠ 0) (hb : x ≠ blue) : x = red ∨ x = purple := by
  rcases eq_red_or_eq_blue_or_eq_purple_of_ne_zero x hx with h | h | h
  · exact Or.inl h
  · exact (hb h).elim
  · exact Or.inr h

private theorem avoid_purple {x : Color} (hx : x ≠ 0) (hp : x ≠ purple) : x = red ∨ x = blue := by
  rcases eq_red_or_eq_blue_or_eq_purple_of_ne_zero x hx with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (hp h).elim

private theorem no_nonzero {x : Color} (hx : x ≠ 0) (hr : x ≠ red)
    (hb : x ≠ blue) (hp : x ≠ purple) : False := by
  rcases eq_red_or_eq_blue_or_eq_purple_of_ne_zero x hx with h | h | h
  · exact hr h
  · exact hb h
  · exact hp h

theorem normalized_complete (f : Fin 30 → Color)
    (proper : StarProper small (fun _ => True) f)
    (h0 : f 0 = red) (h1 : f 1 = blue) (h2 : f 2 = purple) :
    ∃ j : Fin 10, f = canonical j := by
  have z0 : f 0 ≠ 0 := (proper 0 trivial).1 1
  have z1 : f 1 ≠ 0 := (proper 0 trivial).1 2
  have z2 : f 2 ≠ 0 := (proper 0 trivial).1 0
  have z3 : f 3 ≠ 0 := (proper 1 trivial).1 1
  have z4 : f 4 ≠ 0 := (proper 1 trivial).1 2
  have z5 : f 5 ≠ 0 := (proper 1 trivial).1 0
  have z6 : f 6 ≠ 0 := (proper 2 trivial).1 1
  have z7 : f 7 ≠ 0 := (proper 2 trivial).1 2
  have z8 : f 8 ≠ 0 := (proper 2 trivial).1 0
  have z9 : f 9 ≠ 0 := (proper 3 trivial).1 1
  have z10 : f 10 ≠ 0 := (proper 3 trivial).1 2
  have z11 : f 11 ≠ 0 := (proper 4 trivial).1 1
  have z12 : f 12 ≠ 0 := (proper 4 trivial).1 2
  have z13 : f 13 ≠ 0 := (proper 5 trivial).1 2
  have z14 : f 14 ≠ 0 := (proper 6 trivial).1 1
  have z15 : f 15 ≠ 0 := (proper 7 trivial).1 1
  have z16 : f 16 ≠ 0 := (proper 7 trivial).1 2
  have z17 : f 17 ≠ 0 := (proper 8 trivial).1 1
  have z18 : f 18 ≠ 0 := (proper 9 trivial).1 2
  have z19 : f 19 ≠ 0 := (proper 9 trivial).1 1
  have z20 : f 20 ≠ 0 := (proper 10 trivial).1 2
  have z21 : f 21 ≠ 0 := (proper 11 trivial).1 2
  have z22 : f 22 ≠ 0 := (proper 11 trivial).1 1
  have z23 : f 23 ≠ 0 := (proper 12 trivial).1 2
  have z24 : f 24 ≠ 0 := (proper 13 trivial).1 2
  have z25 : f 25 ≠ 0 := (proper 14 trivial).1 2
  have z26 : f 26 ≠ 0 := (proper 15 trivial).1 2
  have z27 : f 27 ≠ 0 := (proper 16 trivial).1 2
  have z28 : f 28 ≠ 0 := (proper 16 trivial).1 1
  have z29 : f 29 ≠ 0 := (proper 17 trivial).1 2
  have n0_1 : f 0 ≠ f 1 := (proper 0 trivial).2 1 2 (by decide)
  have n0_2 : f 0 ≠ f 2 := (proper 0 trivial).2 1 0 (by decide)
  have n0_9 : f 0 ≠ f 9 := (proper 3 trivial).2 0 1 (by decide)
  have n0_10 : f 0 ≠ f 10 := (proper 3 trivial).2 0 2 (by decide)
  have n1_0 : f 1 ≠ f 0 := (proper 0 trivial).2 2 1 (by decide)
  have n1_2 : f 1 ≠ f 2 := (proper 0 trivial).2 2 0 (by decide)
  have n1_11 : f 1 ≠ f 11 := (proper 4 trivial).2 0 1 (by decide)
  have n1_12 : f 1 ≠ f 12 := (proper 4 trivial).2 0 2 (by decide)
  have n2_0 : f 2 ≠ f 0 := (proper 0 trivial).2 0 1 (by decide)
  have n2_1 : f 2 ≠ f 1 := (proper 0 trivial).2 0 2 (by decide)
  have n2_3 : f 2 ≠ f 3 := (proper 5 trivial).2 1 0 (by decide)
  have n2_13 : f 2 ≠ f 13 := (proper 5 trivial).2 1 2 (by decide)
  have n3_2 : f 3 ≠ f 2 := (proper 5 trivial).2 0 1 (by decide)
  have n3_4 : f 3 ≠ f 4 := (proper 1 trivial).2 1 2 (by decide)
  have n3_5 : f 3 ≠ f 5 := (proper 1 trivial).2 1 0 (by decide)
  have n3_13 : f 3 ≠ f 13 := (proper 5 trivial).2 0 2 (by decide)
  have n4_3 : f 4 ≠ f 3 := (proper 1 trivial).2 2 1 (by decide)
  have n4_5 : f 4 ≠ f 5 := (proper 1 trivial).2 2 0 (by decide)
  have n4_6 : f 4 ≠ f 6 := (proper 6 trivial).2 0 2 (by decide)
  have n4_14 : f 4 ≠ f 14 := (proper 6 trivial).2 0 1 (by decide)
  have n5_3 : f 5 ≠ f 3 := (proper 1 trivial).2 0 1 (by decide)
  have n5_4 : f 5 ≠ f 4 := (proper 1 trivial).2 0 2 (by decide)
  have n5_9 : f 5 ≠ f 9 := (proper 8 trivial).2 0 2 (by decide)
  have n5_17 : f 5 ≠ f 17 := (proper 8 trivial).2 0 1 (by decide)
  have n6_4 : f 6 ≠ f 4 := (proper 6 trivial).2 2 0 (by decide)
  have n6_7 : f 6 ≠ f 7 := (proper 2 trivial).2 1 2 (by decide)
  have n6_8 : f 6 ≠ f 8 := (proper 2 trivial).2 1 0 (by decide)
  have n6_14 : f 6 ≠ f 14 := (proper 6 trivial).2 2 1 (by decide)
  have n7_6 : f 7 ≠ f 6 := (proper 2 trivial).2 2 1 (by decide)
  have n7_8 : f 7 ≠ f 8 := (proper 2 trivial).2 2 0 (by decide)
  have n7_15 : f 7 ≠ f 15 := (proper 7 trivial).2 0 1 (by decide)
  have n7_16 : f 7 ≠ f 16 := (proper 7 trivial).2 0 2 (by decide)
  have n8_6 : f 8 ≠ f 6 := (proper 2 trivial).2 0 1 (by decide)
  have n8_7 : f 8 ≠ f 7 := (proper 2 trivial).2 0 2 (by decide)
  have n8_17 : f 8 ≠ f 17 := (proper 14 trivial).2 1 0 (by decide)
  have n8_25 : f 8 ≠ f 25 := (proper 14 trivial).2 1 2 (by decide)
  have n9_0 : f 9 ≠ f 0 := (proper 3 trivial).2 1 0 (by decide)
  have n9_5 : f 9 ≠ f 5 := (proper 8 trivial).2 2 0 (by decide)
  have n9_10 : f 9 ≠ f 10 := (proper 3 trivial).2 1 2 (by decide)
  have n9_17 : f 9 ≠ f 17 := (proper 8 trivial).2 2 1 (by decide)
  have n10_0 : f 10 ≠ f 0 := (proper 3 trivial).2 2 0 (by decide)
  have n10_9 : f 10 ≠ f 9 := (proper 3 trivial).2 2 1 (by decide)
  have n10_18 : f 10 ≠ f 18 := (proper 9 trivial).2 0 2 (by decide)
  have n10_19 : f 10 ≠ f 19 := (proper 9 trivial).2 0 1 (by decide)
  have n11_1 : f 11 ≠ f 1 := (proper 4 trivial).2 1 0 (by decide)
  have n11_12 : f 11 ≠ f 12 := (proper 4 trivial).2 1 2 (by decide)
  have n11_18 : f 11 ≠ f 18 := (proper 10 trivial).2 0 1 (by decide)
  have n11_20 : f 11 ≠ f 20 := (proper 10 trivial).2 0 2 (by decide)
  have n12_1 : f 12 ≠ f 1 := (proper 4 trivial).2 2 0 (by decide)
  have n12_11 : f 12 ≠ f 11 := (proper 4 trivial).2 2 1 (by decide)
  have n12_22 : f 12 ≠ f 22 := (proper 17 trivial).2 1 0 (by decide)
  have n12_29 : f 12 ≠ f 29 := (proper 17 trivial).2 1 2 (by decide)
  have n13_2 : f 13 ≠ f 2 := (proper 5 trivial).2 2 1 (by decide)
  have n13_3 : f 13 ≠ f 3 := (proper 5 trivial).2 2 0 (by decide)
  have n13_21 : f 13 ≠ f 21 := (proper 11 trivial).2 0 2 (by decide)
  have n13_22 : f 13 ≠ f 22 := (proper 11 trivial).2 0 1 (by decide)
  have n14_4 : f 14 ≠ f 4 := (proper 6 trivial).2 1 0 (by decide)
  have n14_6 : f 14 ≠ f 6 := (proper 6 trivial).2 1 2 (by decide)
  have n14_21 : f 14 ≠ f 21 := (proper 12 trivial).2 0 1 (by decide)
  have n14_23 : f 14 ≠ f 23 := (proper 12 trivial).2 0 2 (by decide)
  have n15_7 : f 15 ≠ f 7 := (proper 7 trivial).2 1 0 (by decide)
  have n15_16 : f 15 ≠ f 16 := (proper 7 trivial).2 1 2 (by decide)
  have n15_23 : f 15 ≠ f 23 := (proper 13 trivial).2 0 1 (by decide)
  have n15_24 : f 15 ≠ f 24 := (proper 13 trivial).2 0 2 (by decide)
  have n16_7 : f 16 ≠ f 7 := (proper 7 trivial).2 2 0 (by decide)
  have n16_15 : f 16 ≠ f 15 := (proper 7 trivial).2 2 1 (by decide)
  have n16_26 : f 16 ≠ f 26 := (proper 19 trivial).2 1 0 (by decide)
  have n16_28 : f 16 ≠ f 28 := (proper 19 trivial).2 1 2 (by decide)
  have n17_5 : f 17 ≠ f 5 := (proper 8 trivial).2 1 0 (by decide)
  have n17_8 : f 17 ≠ f 8 := (proper 14 trivial).2 0 1 (by decide)
  have n17_9 : f 17 ≠ f 9 := (proper 8 trivial).2 1 2 (by decide)
  have n17_25 : f 17 ≠ f 25 := (proper 14 trivial).2 0 2 (by decide)
  have n18_10 : f 18 ≠ f 10 := (proper 9 trivial).2 2 0 (by decide)
  have n18_11 : f 18 ≠ f 11 := (proper 10 trivial).2 1 0 (by decide)
  have n18_19 : f 18 ≠ f 19 := (proper 9 trivial).2 2 1 (by decide)
  have n18_20 : f 18 ≠ f 20 := (proper 10 trivial).2 1 2 (by decide)
  have n19_10 : f 19 ≠ f 10 := (proper 9 trivial).2 1 0 (by decide)
  have n19_18 : f 19 ≠ f 18 := (proper 9 trivial).2 1 2 (by decide)
  have n19_25 : f 19 ≠ f 25 := (proper 15 trivial).2 0 1 (by decide)
  have n19_26 : f 19 ≠ f 26 := (proper 15 trivial).2 0 2 (by decide)
  have n20_11 : f 20 ≠ f 11 := (proper 10 trivial).2 2 0 (by decide)
  have n20_18 : f 20 ≠ f 18 := (proper 10 trivial).2 2 1 (by decide)
  have n20_27 : f 20 ≠ f 27 := (proper 16 trivial).2 0 2 (by decide)
  have n20_28 : f 20 ≠ f 28 := (proper 16 trivial).2 0 1 (by decide)
  have n21_13 : f 21 ≠ f 13 := (proper 11 trivial).2 2 0 (by decide)
  have n21_14 : f 21 ≠ f 14 := (proper 12 trivial).2 1 0 (by decide)
  have n21_22 : f 21 ≠ f 22 := (proper 11 trivial).2 2 1 (by decide)
  have n21_23 : f 21 ≠ f 23 := (proper 12 trivial).2 1 2 (by decide)
  have n22_12 : f 22 ≠ f 12 := (proper 17 trivial).2 0 1 (by decide)
  have n22_13 : f 22 ≠ f 13 := (proper 11 trivial).2 1 0 (by decide)
  have n22_21 : f 22 ≠ f 21 := (proper 11 trivial).2 1 2 (by decide)
  have n22_29 : f 22 ≠ f 29 := (proper 17 trivial).2 0 2 (by decide)
  have n23_14 : f 23 ≠ f 14 := (proper 12 trivial).2 2 0 (by decide)
  have n23_15 : f 23 ≠ f 15 := (proper 13 trivial).2 1 0 (by decide)
  have n23_21 : f 23 ≠ f 21 := (proper 12 trivial).2 2 1 (by decide)
  have n23_24 : f 23 ≠ f 24 := (proper 13 trivial).2 1 2 (by decide)
  have n24_15 : f 24 ≠ f 15 := (proper 13 trivial).2 2 0 (by decide)
  have n24_23 : f 24 ≠ f 23 := (proper 13 trivial).2 2 1 (by decide)
  have n24_27 : f 24 ≠ f 27 := (proper 18 trivial).2 0 2 (by decide)
  have n24_29 : f 24 ≠ f 29 := (proper 18 trivial).2 0 1 (by decide)
  have n25_8 : f 25 ≠ f 8 := (proper 14 trivial).2 2 1 (by decide)
  have n25_17 : f 25 ≠ f 17 := (proper 14 trivial).2 2 0 (by decide)
  have n25_19 : f 25 ≠ f 19 := (proper 15 trivial).2 1 0 (by decide)
  have n25_26 : f 25 ≠ f 26 := (proper 15 trivial).2 1 2 (by decide)
  have n26_16 : f 26 ≠ f 16 := (proper 19 trivial).2 0 1 (by decide)
  have n26_19 : f 26 ≠ f 19 := (proper 15 trivial).2 2 0 (by decide)
  have n26_25 : f 26 ≠ f 25 := (proper 15 trivial).2 2 1 (by decide)
  have n26_28 : f 26 ≠ f 28 := (proper 19 trivial).2 0 2 (by decide)
  have n27_20 : f 27 ≠ f 20 := (proper 16 trivial).2 2 0 (by decide)
  have n27_24 : f 27 ≠ f 24 := (proper 18 trivial).2 2 0 (by decide)
  have n27_28 : f 27 ≠ f 28 := (proper 16 trivial).2 2 1 (by decide)
  have n27_29 : f 27 ≠ f 29 := (proper 18 trivial).2 2 1 (by decide)
  have n28_16 : f 28 ≠ f 16 := (proper 19 trivial).2 2 1 (by decide)
  have n28_20 : f 28 ≠ f 20 := (proper 16 trivial).2 1 0 (by decide)
  have n28_26 : f 28 ≠ f 26 := (proper 19 trivial).2 2 0 (by decide)
  have n28_27 : f 28 ≠ f 27 := (proper 16 trivial).2 1 2 (by decide)
  have n29_12 : f 29 ≠ f 12 := (proper 17 trivial).2 2 1 (by decide)
  have n29_22 : f 29 ≠ f 22 := (proper 17 trivial).2 2 0 (by decide)
  have n29_24 : f 29 ≠ f 24 := (proper 18 trivial).2 1 0 (by decide)
  have n29_27 : f 29 ≠ f 27 := (proper 18 trivial).2 1 2 (by decide)
  rcases avoid_purple z3 (by simpa only [h2] using n3_2) with h3 | h3
  ·
    have h13 : f 13 = blue := force_blue z13 (by simpa only [h3] using n13_3) (by simpa only [h2] using n13_2)
    rcases avoid_red z4 (by simpa only [h3] using n4_3) with h4 | h4
    ·
      have h5 : f 5 = purple := force_purple z5 (by simpa only [h3] using n5_3) (by simpa only [h4] using n5_4)
      have h9 : f 9 = blue := force_blue z9 (by simpa only [h0] using n9_0) (by simpa only [h5] using n9_5)
      have h10 : f 10 = purple := force_purple z10 (by simpa only [h0] using n10_0) (by simpa only [h9] using n10_9)
      have h17 : f 17 = red := force_red z17 (by simpa only [h9] using n17_9) (by simpa only [h5] using n17_5)
      rcases avoid_blue z6 (by simpa only [h4] using n6_4) with h6 | h6
      ·
        have h14 : f 14 = purple := force_purple z14 (by simpa only [h6] using n14_6) (by simpa only [h4] using n14_4)
        have h21 : f 21 = red := force_red z21 (by simpa only [h13] using n21_13) (by simpa only [h14] using n21_14)
        have h22 : f 22 = purple := force_purple z22 (by simpa only [h21] using n22_21) (by simpa only [h13] using n22_13)
        have h12 : f 12 = red := force_red z12 (by simpa only [h1] using n12_1) (by simpa only [h22] using n12_22)
        have h11 : f 11 = purple := force_purple z11 (by simpa only [h12] using n11_12) (by simpa only [h1] using n11_1)
        have h23 : f 23 = blue := force_blue z23 (by simpa only [h21] using n23_21) (by simpa only [h14] using n23_14)
        have h29 : f 29 = blue := force_blue z29 (by simpa only [h12] using n29_12) (by simpa only [h22] using n29_22)
        rcases avoid_red z7 (by simpa only [h6] using n7_6) with h7 | h7
        ·
          have h8 : f 8 = purple := force_purple z8 (by simpa only [h6] using n8_6) (by simpa only [h7] using n8_7)
          have h25 : f 25 = blue := force_blue z25 (by simpa only [h17] using n25_17) (by simpa only [h8] using n25_8)
          have h19 : f 19 = red := force_red z19 (by simpa only [h25] using n19_25) (by simpa only [h10] using n19_10)
          have h18 : f 18 = blue := force_blue z18 (by simpa only [h19] using n18_19) (by simpa only [h10] using n18_10)
          have h20 : f 20 = red := force_red z20 (by simpa only [h18] using n20_18) (by simpa only [h11] using n20_11)
          have h26 : f 26 = purple := force_purple z26 (by simpa only [h19] using n26_19) (by simpa only [h25] using n26_25)
          have h16 : f 16 = red := force_red z16 (by simpa only [h7] using n16_7) (by simpa only [h26] using n16_26)
          have h15 : f 15 = purple := force_purple z15 (by simpa only [h16] using n15_16) (by simpa only [h7] using n15_7)
          have h24 : f 24 = red := force_red z24 (by simpa only [h23] using n24_23) (by simpa only [h15] using n24_15)
          have h27 : f 27 = purple := force_purple z27 (by simpa only [h20] using n27_20) (by simpa only [h29] using n27_29)
          have h28 : f 28 = blue := force_blue z28 (by simpa only [h16] using n28_16) (by simpa only [h26] using n28_26)
          refine ⟨0, ?_⟩
          funext e
          fin_cases e
          · exact h0
          · exact h1
          · exact h2
          · exact h3
          · exact h4
          · exact h5
          · exact h6
          · exact h7
          · exact h8
          · exact h9
          · exact h10
          · exact h11
          · exact h12
          · exact h13
          · exact h14
          · exact h15
          · exact h16
          · exact h17
          · exact h18
          · exact h19
          · exact h20
          · exact h21
          · exact h22
          · exact h23
          · exact h24
          · exact h25
          · exact h26
          · exact h27
          · exact h28
          · exact h29
        ·
          have h8 : f 8 = blue := force_blue z8 (by simpa only [h6] using n8_6) (by simpa only [h7] using n8_7)
          have h15 : f 15 = red := force_red z15 (by simpa only [h23] using n15_23) (by simpa only [h7] using n15_7)
          have h16 : f 16 = blue := force_blue z16 (by simpa only [h15] using n16_15) (by simpa only [h7] using n16_7)
          have h24 : f 24 = purple := force_purple z24 (by simpa only [h15] using n24_15) (by simpa only [h23] using n24_23)
          have h25 : f 25 = purple := force_purple z25 (by simpa only [h17] using n25_17) (by simpa only [h8] using n25_8)
          have h26 : f 26 = red := force_red z26 (by simpa only [h16] using n26_16) (by simpa only [h25] using n26_25)
          have h19 : f 19 = blue := force_blue z19 (by simpa only [h26] using n19_26) (by simpa only [h10] using n19_10)
          have h18 : f 18 = red := force_red z18 (by simpa only [h19] using n18_19) (by simpa only [h10] using n18_10)
          have h20 : f 20 = blue := force_blue z20 (by simpa only [h18] using n20_18) (by simpa only [h11] using n20_11)
          have h27 : f 27 = red := force_red z27 (by simpa only [h20] using n27_20) (by simpa only [h24] using n27_24)
          have h28 : f 28 = purple := force_purple z28 (by simpa only [h26] using n28_26) (by simpa only [h16] using n28_16)
          refine ⟨1, ?_⟩
          funext e
          fin_cases e
          · exact h0
          · exact h1
          · exact h2
          · exact h3
          · exact h4
          · exact h5
          · exact h6
          · exact h7
          · exact h8
          · exact h9
          · exact h10
          · exact h11
          · exact h12
          · exact h13
          · exact h14
          · exact h15
          · exact h16
          · exact h17
          · exact h18
          · exact h19
          · exact h20
          · exact h21
          · exact h22
          · exact h23
          · exact h24
          · exact h25
          · exact h26
          · exact h27
          · exact h28
          · exact h29
      ·
        have h8 : f 8 = blue := force_blue z8 (by simpa only [h17] using n8_17) (by simpa only [h6] using n8_6)
        have h7 : f 7 = red := force_red z7 (by simpa only [h8] using n7_8) (by simpa only [h6] using n7_6)
        have h14 : f 14 = red := force_red z14 (by simpa only [h4] using n14_4) (by simpa only [h6] using n14_6)
        have h21 : f 21 = purple := force_purple z21 (by simpa only [h14] using n21_14) (by simpa only [h13] using n21_13)
        have h22 : f 22 = red := force_red z22 (by simpa only [h13] using n22_13) (by simpa only [h21] using n22_21)
        have h12 : f 12 = purple := force_purple z12 (by simpa only [h22] using n12_22) (by simpa only [h1] using n12_1)
        have h11 : f 11 = red := force_red z11 (by simpa only [h1] using n11_1) (by simpa only [h12] using n11_12)
        have h18 : f 18 = blue := force_blue z18 (by simpa only [h11] using n18_11) (by simpa only [h10] using n18_10)
        have h19 : f 19 = red := force_red z19 (by simpa only [h18] using n19_18) (by simpa only [h10] using n19_10)
        have h20 : f 20 = purple := force_purple z20 (by simpa only [h11] using n20_11) (by simpa only [h18] using n20_18)
        have h23 : f 23 = blue := force_blue z23 (by simpa only [h14] using n23_14) (by simpa only [h21] using n23_21)
        have h15 : f 15 = purple := force_purple z15 (by simpa only [h7] using n15_7) (by simpa only [h23] using n15_23)
        have h16 : f 16 = blue := force_blue z16 (by simpa only [h7] using n16_7) (by simpa only [h15] using n16_15)
        have h24 : f 24 = red := force_red z24 (by simpa only [h23] using n24_23) (by simpa only [h15] using n24_15)
        have h25 : f 25 = purple := force_purple z25 (by simpa only [h17] using n25_17) (by simpa only [h8] using n25_8)
        exact (no_nonzero z26 (by simpa only [h19] using n26_19) (by simpa only [h16] using n26_16) (by simpa only [h25] using n26_25)).elim
    ·
      have h5 : f 5 = blue := force_blue z5 (by simpa only [h3] using n5_3) (by simpa only [h4] using n5_4)
      have h9 : f 9 = purple := force_purple z9 (by simpa only [h0] using n9_0) (by simpa only [h5] using n9_5)
      have h10 : f 10 = blue := force_blue z10 (by simpa only [h0] using n10_0) (by simpa only [h9] using n10_9)
      have h17 : f 17 = red := force_red z17 (by simpa only [h5] using n17_5) (by simpa only [h9] using n17_9)
      rcases avoid_purple z6 (by simpa only [h4] using n6_4) with h6 | h6
      ·
        have h14 : f 14 = blue := force_blue z14 (by simpa only [h6] using n14_6) (by simpa only [h4] using n14_4)
        rcases avoid_red z7 (by simpa only [h6] using n7_6) with h7 | h7
        ·
          have h8 : f 8 = purple := force_purple z8 (by simpa only [h6] using n8_6) (by simpa only [h7] using n8_7)
          have h25 : f 25 = blue := force_blue z25 (by simpa only [h17] using n25_17) (by simpa only [h8] using n25_8)
          rcases avoid_blue z11 (by simpa only [h1] using n11_1) with h11 | h11
          ·
            have h12 : f 12 = purple := force_purple z12 (by simpa only [h11] using n12_11) (by simpa only [h1] using n12_1)
            have h18 : f 18 = purple := force_purple z18 (by simpa only [h11] using n18_11) (by simpa only [h10] using n18_10)
            have h19 : f 19 = red := force_red z19 (by simpa only [h10] using n19_10) (by simpa only [h18] using n19_18)
            have h20 : f 20 = blue := force_blue z20 (by simpa only [h11] using n20_11) (by simpa only [h18] using n20_18)
            have h22 : f 22 = red := force_red z22 (by simpa only [h13] using n22_13) (by simpa only [h12] using n22_12)
            have h21 : f 21 = purple := force_purple z21 (by simpa only [h22] using n21_22) (by simpa only [h13] using n21_13)
            have h23 : f 23 = red := force_red z23 (by simpa only [h14] using n23_14) (by simpa only [h21] using n23_21)
            have h15 : f 15 = purple := force_purple z15 (by simpa only [h23] using n15_23) (by simpa only [h7] using n15_7)
            have h16 : f 16 = red := force_red z16 (by simpa only [h7] using n16_7) (by simpa only [h15] using n16_15)
            have h24 : f 24 = blue := force_blue z24 (by simpa only [h23] using n24_23) (by simpa only [h15] using n24_15)
            exact (no_nonzero z29 (by simpa only [h22] using n29_22) (by simpa only [h24] using n29_24) (by simpa only [h12] using n29_12)).elim
          ·
            have h12 : f 12 = red := force_red z12 (by simpa only [h1] using n12_1) (by simpa only [h11] using n12_11)
            have h18 : f 18 = red := force_red z18 (by simpa only [h10] using n18_10) (by simpa only [h11] using n18_11)
            have h19 : f 19 = purple := force_purple z19 (by simpa only [h18] using n19_18) (by simpa only [h10] using n19_10)
            have h20 : f 20 = blue := force_blue z20 (by simpa only [h18] using n20_18) (by simpa only [h11] using n20_11)
            have h22 : f 22 = purple := force_purple z22 (by simpa only [h12] using n22_12) (by simpa only [h13] using n22_13)
            have h21 : f 21 = red := force_red z21 (by simpa only [h13] using n21_13) (by simpa only [h22] using n21_22)
            have h23 : f 23 = purple := force_purple z23 (by simpa only [h21] using n23_21) (by simpa only [h14] using n23_14)
            have h15 : f 15 = red := force_red z15 (by simpa only [h7] using n15_7) (by simpa only [h23] using n15_23)
            have h16 : f 16 = purple := force_purple z16 (by simpa only [h15] using n16_15) (by simpa only [h7] using n16_7)
            have h24 : f 24 = blue := force_blue z24 (by simpa only [h15] using n24_15) (by simpa only [h23] using n24_23)
            exact (no_nonzero z29 (by simpa only [h12] using n29_12) (by simpa only [h24] using n29_24) (by simpa only [h22] using n29_22)).elim
        ·
          have h8 : f 8 = blue := force_blue z8 (by simpa only [h6] using n8_6) (by simpa only [h7] using n8_7)
          have h25 : f 25 = purple := force_purple z25 (by simpa only [h17] using n25_17) (by simpa only [h8] using n25_8)
          have h19 : f 19 = red := force_red z19 (by simpa only [h10] using n19_10) (by simpa only [h25] using n19_25)
          have h18 : f 18 = purple := force_purple z18 (by simpa only [h19] using n18_19) (by simpa only [h10] using n18_10)
          have h11 : f 11 = red := force_red z11 (by simpa only [h1] using n11_1) (by simpa only [h18] using n11_18)
          have h12 : f 12 = purple := force_purple z12 (by simpa only [h11] using n12_11) (by simpa only [h1] using n12_1)
          have h20 : f 20 = blue := force_blue z20 (by simpa only [h11] using n20_11) (by simpa only [h18] using n20_18)
          have h22 : f 22 = red := force_red z22 (by simpa only [h13] using n22_13) (by simpa only [h12] using n22_12)
          have h21 : f 21 = purple := force_purple z21 (by simpa only [h22] using n21_22) (by simpa only [h13] using n21_13)
          have h23 : f 23 = red := force_red z23 (by simpa only [h14] using n23_14) (by simpa only [h21] using n23_21)
          have h15 : f 15 = blue := force_blue z15 (by simpa only [h23] using n15_23) (by simpa only [h7] using n15_7)
          have h16 : f 16 = red := force_red z16 (by simpa only [h15] using n16_15) (by simpa only [h7] using n16_7)
          have h24 : f 24 = purple := force_purple z24 (by simpa only [h23] using n24_23) (by simpa only [h15] using n24_15)
          have h26 : f 26 = blue := force_blue z26 (by simpa only [h16] using n26_16) (by simpa only [h25] using n26_25)
          have h27 : f 27 = red := force_red z27 (by simpa only [h20] using n27_20) (by simpa only [h24] using n27_24)
          have h28 : f 28 = purple := force_purple z28 (by simpa only [h16] using n28_16) (by simpa only [h20] using n28_20)
          have h29 : f 29 = blue := force_blue z29 (by simpa only [h22] using n29_22) (by simpa only [h12] using n29_12)
          refine ⟨2, ?_⟩
          funext e
          fin_cases e
          · exact h0
          · exact h1
          · exact h2
          · exact h3
          · exact h4
          · exact h5
          · exact h6
          · exact h7
          · exact h8
          · exact h9
          · exact h10
          · exact h11
          · exact h12
          · exact h13
          · exact h14
          · exact h15
          · exact h16
          · exact h17
          · exact h18
          · exact h19
          · exact h20
          · exact h21
          · exact h22
          · exact h23
          · exact h24
          · exact h25
          · exact h26
          · exact h27
          · exact h28
          · exact h29
      ·
        have h8 : f 8 = purple := force_purple z8 (by simpa only [h17] using n8_17) (by simpa only [h6] using n8_6)
        have h7 : f 7 = red := force_red z7 (by simpa only [h6] using n7_6) (by simpa only [h8] using n7_8)
        have h14 : f 14 = red := force_red z14 (by simpa only [h6] using n14_6) (by simpa only [h4] using n14_4)
        have h21 : f 21 = purple := force_purple z21 (by simpa only [h14] using n21_14) (by simpa only [h13] using n21_13)
        have h22 : f 22 = red := force_red z22 (by simpa only [h13] using n22_13) (by simpa only [h21] using n22_21)
        have h12 : f 12 = purple := force_purple z12 (by simpa only [h22] using n12_22) (by simpa only [h1] using n12_1)
        have h11 : f 11 = red := force_red z11 (by simpa only [h1] using n11_1) (by simpa only [h12] using n11_12)
        have h18 : f 18 = purple := force_purple z18 (by simpa only [h11] using n18_11) (by simpa only [h10] using n18_10)
        have h19 : f 19 = red := force_red z19 (by simpa only [h10] using n19_10) (by simpa only [h18] using n19_18)
        have h20 : f 20 = blue := force_blue z20 (by simpa only [h11] using n20_11) (by simpa only [h18] using n20_18)
        have h23 : f 23 = blue := force_blue z23 (by simpa only [h14] using n23_14) (by simpa only [h21] using n23_21)
        have h15 : f 15 = purple := force_purple z15 (by simpa only [h7] using n15_7) (by simpa only [h23] using n15_23)
        have h16 : f 16 = blue := force_blue z16 (by simpa only [h7] using n16_7) (by simpa only [h15] using n16_15)
        have h24 : f 24 = red := force_red z24 (by simpa only [h23] using n24_23) (by simpa only [h15] using n24_15)
        have h25 : f 25 = blue := force_blue z25 (by simpa only [h17] using n25_17) (by simpa only [h8] using n25_8)
        have h26 : f 26 = purple := force_purple z26 (by simpa only [h19] using n26_19) (by simpa only [h16] using n26_16)
        have h27 : f 27 = purple := force_purple z27 (by simpa only [h24] using n27_24) (by simpa only [h20] using n27_20)
        have h28 : f 28 = red := force_red z28 (by simpa only [h16] using n28_16) (by simpa only [h26] using n28_26)
        have h29 : f 29 = blue := force_blue z29 (by simpa only [h22] using n29_22) (by simpa only [h12] using n29_12)
        refine ⟨3, ?_⟩
        funext e
        fin_cases e
        · exact h0
        · exact h1
        · exact h2
        · exact h3
        · exact h4
        · exact h5
        · exact h6
        · exact h7
        · exact h8
        · exact h9
        · exact h10
        · exact h11
        · exact h12
        · exact h13
        · exact h14
        · exact h15
        · exact h16
        · exact h17
        · exact h18
        · exact h19
        · exact h20
        · exact h21
        · exact h22
        · exact h23
        · exact h24
        · exact h25
        · exact h26
        · exact h27
        · exact h28
        · exact h29
  ·
    have h13 : f 13 = red := force_red z13 (by simpa only [h3] using n13_3) (by simpa only [h2] using n13_2)
    rcases avoid_blue z4 (by simpa only [h3] using n4_3) with h4 | h4
    ·
      have h5 : f 5 = purple := force_purple z5 (by simpa only [h4] using n5_4) (by simpa only [h3] using n5_3)
      have h9 : f 9 = blue := force_blue z9 (by simpa only [h0] using n9_0) (by simpa only [h5] using n9_5)
      have h10 : f 10 = purple := force_purple z10 (by simpa only [h0] using n10_0) (by simpa only [h9] using n10_9)
      have h17 : f 17 = red := force_red z17 (by simpa only [h9] using n17_9) (by simpa only [h5] using n17_5)
      rcases avoid_red z6 (by simpa only [h4] using n6_4) with h6 | h6
      ·
        have h8 : f 8 = purple := force_purple z8 (by simpa only [h17] using n8_17) (by simpa only [h6] using n8_6)
        have h7 : f 7 = red := force_red z7 (by simpa only [h6] using n7_6) (by simpa only [h8] using n7_8)
        have h14 : f 14 = purple := force_purple z14 (by simpa only [h4] using n14_4) (by simpa only [h6] using n14_6)
        have h21 : f 21 = blue := force_blue z21 (by simpa only [h13] using n21_13) (by simpa only [h14] using n21_14)
        have h22 : f 22 = purple := force_purple z22 (by simpa only [h13] using n22_13) (by simpa only [h21] using n22_21)
        have h12 : f 12 = red := force_red z12 (by simpa only [h1] using n12_1) (by simpa only [h22] using n12_22)
        have h11 : f 11 = purple := force_purple z11 (by simpa only [h12] using n11_12) (by simpa only [h1] using n11_1)
        have h23 : f 23 = red := force_red z23 (by simpa only [h21] using n23_21) (by simpa only [h14] using n23_14)
        have h25 : f 25 = blue := force_blue z25 (by simpa only [h17] using n25_17) (by simpa only [h8] using n25_8)
        have h19 : f 19 = red := force_red z19 (by simpa only [h25] using n19_25) (by simpa only [h10] using n19_10)
        have h18 : f 18 = blue := force_blue z18 (by simpa only [h19] using n18_19) (by simpa only [h10] using n18_10)
        have h20 : f 20 = red := force_red z20 (by simpa only [h18] using n20_18) (by simpa only [h11] using n20_11)
        have h26 : f 26 = purple := force_purple z26 (by simpa only [h19] using n26_19) (by simpa only [h25] using n26_25)
        have h16 : f 16 = blue := force_blue z16 (by simpa only [h7] using n16_7) (by simpa only [h26] using n16_26)
        exact (no_nonzero z28 (by simpa only [h20] using n28_20) (by simpa only [h16] using n28_16) (by simpa only [h26] using n28_26)).elim
      ·
        have h8 : f 8 = blue := force_blue z8 (by simpa only [h17] using n8_17) (by simpa only [h6] using n8_6)
        have h7 : f 7 = red := force_red z7 (by simpa only [h8] using n7_8) (by simpa only [h6] using n7_6)
        have h14 : f 14 = blue := force_blue z14 (by simpa only [h4] using n14_4) (by simpa only [h6] using n14_6)
        have h21 : f 21 = purple := force_purple z21 (by simpa only [h13] using n21_13) (by simpa only [h14] using n21_14)
        have h22 : f 22 = blue := force_blue z22 (by simpa only [h13] using n22_13) (by simpa only [h21] using n22_21)
        have h23 : f 23 = red := force_red z23 (by simpa only [h14] using n23_14) (by simpa only [h21] using n23_21)
        have h25 : f 25 = purple := force_purple z25 (by simpa only [h17] using n25_17) (by simpa only [h8] using n25_8)
        rcases avoid_blue z11 (by simpa only [h1] using n11_1) with h11 | h11
        ·
          have h12 : f 12 = purple := force_purple z12 (by simpa only [h11] using n12_11) (by simpa only [h1] using n12_1)
          have h18 : f 18 = blue := force_blue z18 (by simpa only [h11] using n18_11) (by simpa only [h10] using n18_10)
          have h19 : f 19 = red := force_red z19 (by simpa only [h18] using n19_18) (by simpa only [h10] using n19_10)
          have h20 : f 20 = purple := force_purple z20 (by simpa only [h11] using n20_11) (by simpa only [h18] using n20_18)
          have h26 : f 26 = blue := force_blue z26 (by simpa only [h19] using n26_19) (by simpa only [h25] using n26_25)
          have h16 : f 16 = purple := force_purple z16 (by simpa only [h7] using n16_7) (by simpa only [h26] using n16_26)
          have h15 : f 15 = blue := force_blue z15 (by simpa only [h7] using n15_7) (by simpa only [h16] using n15_16)
          have h24 : f 24 = purple := force_purple z24 (by simpa only [h23] using n24_23) (by simpa only [h15] using n24_15)
          have h28 : f 28 = red := force_red z28 (by simpa only [h26] using n28_26) (by simpa only [h16] using n28_16)
          have h27 : f 27 = blue := force_blue z27 (by simpa only [h28] using n27_28) (by simpa only [h20] using n27_20)
          have h29 : f 29 = red := force_red z29 (by simpa only [h22] using n29_22) (by simpa only [h12] using n29_12)
          refine ⟨4, ?_⟩
          funext e
          fin_cases e
          · exact h0
          · exact h1
          · exact h2
          · exact h3
          · exact h4
          · exact h5
          · exact h6
          · exact h7
          · exact h8
          · exact h9
          · exact h10
          · exact h11
          · exact h12
          · exact h13
          · exact h14
          · exact h15
          · exact h16
          · exact h17
          · exact h18
          · exact h19
          · exact h20
          · exact h21
          · exact h22
          · exact h23
          · exact h24
          · exact h25
          · exact h26
          · exact h27
          · exact h28
          · exact h29
        ·
          have h12 : f 12 = red := force_red z12 (by simpa only [h1] using n12_1) (by simpa only [h11] using n12_11)
          have h29 : f 29 = purple := force_purple z29 (by simpa only [h12] using n29_12) (by simpa only [h22] using n29_22)
          have h24 : f 24 = blue := force_blue z24 (by simpa only [h23] using n24_23) (by simpa only [h29] using n24_29)
          have h15 : f 15 = purple := force_purple z15 (by simpa only [h7] using n15_7) (by simpa only [h24] using n15_24)
          have h16 : f 16 = blue := force_blue z16 (by simpa only [h7] using n16_7) (by simpa only [h15] using n16_15)
          have h26 : f 26 = red := force_red z26 (by simpa only [h16] using n26_16) (by simpa only [h25] using n26_25)
          have h19 : f 19 = blue := force_blue z19 (by simpa only [h26] using n19_26) (by simpa only [h10] using n19_10)
          have h18 : f 18 = red := force_red z18 (by simpa only [h19] using n18_19) (by simpa only [h10] using n18_10)
          have h20 : f 20 = blue := force_blue z20 (by simpa only [h18] using n20_18) (by simpa only [h11] using n20_11)
          have h27 : f 27 = red := force_red z27 (by simpa only [h20] using n27_20) (by simpa only [h29] using n27_29)
          have h28 : f 28 = purple := force_purple z28 (by simpa only [h26] using n28_26) (by simpa only [h16] using n28_16)
          refine ⟨5, ?_⟩
          funext e
          fin_cases e
          · exact h0
          · exact h1
          · exact h2
          · exact h3
          · exact h4
          · exact h5
          · exact h6
          · exact h7
          · exact h8
          · exact h9
          · exact h10
          · exact h11
          · exact h12
          · exact h13
          · exact h14
          · exact h15
          · exact h16
          · exact h17
          · exact h18
          · exact h19
          · exact h20
          · exact h21
          · exact h22
          · exact h23
          · exact h24
          · exact h25
          · exact h26
          · exact h27
          · exact h28
          · exact h29
    ·
      have h5 : f 5 = red := force_red z5 (by simpa only [h3] using n5_3) (by simpa only [h4] using n5_4)
      rcases avoid_purple z6 (by simpa only [h4] using n6_4) with h6 | h6
      ·
        have h14 : f 14 = blue := force_blue z14 (by simpa only [h6] using n14_6) (by simpa only [h4] using n14_4)
        have h21 : f 21 = purple := force_purple z21 (by simpa only [h13] using n21_13) (by simpa only [h14] using n21_14)
        have h22 : f 22 = blue := force_blue z22 (by simpa only [h13] using n22_13) (by simpa only [h21] using n22_21)
        have h23 : f 23 = red := force_red z23 (by simpa only [h14] using n23_14) (by simpa only [h21] using n23_21)
        rcases avoid_red z7 (by simpa only [h6] using n7_6) with h7 | h7
        ·
          have h8 : f 8 = purple := force_purple z8 (by simpa only [h6] using n8_6) (by simpa only [h7] using n8_7)
          have h15 : f 15 = purple := force_purple z15 (by simpa only [h23] using n15_23) (by simpa only [h7] using n15_7)
          have h16 : f 16 = red := force_red z16 (by simpa only [h7] using n16_7) (by simpa only [h15] using n16_15)
          have h17 : f 17 = blue := force_blue z17 (by simpa only [h5] using n17_5) (by simpa only [h8] using n17_8)
          have h9 : f 9 = purple := force_purple z9 (by simpa only [h0] using n9_0) (by simpa only [h17] using n9_17)
          have h10 : f 10 = blue := force_blue z10 (by simpa only [h0] using n10_0) (by simpa only [h9] using n10_9)
          have h24 : f 24 = blue := force_blue z24 (by simpa only [h23] using n24_23) (by simpa only [h15] using n24_15)
          have h25 : f 25 = red := force_red z25 (by simpa only [h17] using n25_17) (by simpa only [h8] using n25_8)
          have h19 : f 19 = purple := force_purple z19 (by simpa only [h25] using n19_25) (by simpa only [h10] using n19_10)
          have h18 : f 18 = red := force_red z18 (by simpa only [h10] using n18_10) (by simpa only [h19] using n18_19)
          have h11 : f 11 = purple := force_purple z11 (by simpa only [h18] using n11_18) (by simpa only [h1] using n11_1)
          have h12 : f 12 = red := force_red z12 (by simpa only [h1] using n12_1) (by simpa only [h11] using n12_11)
          have h20 : f 20 = blue := force_blue z20 (by simpa only [h18] using n20_18) (by simpa only [h11] using n20_11)
          have h26 : f 26 = blue := force_blue z26 (by simpa only [h16] using n26_16) (by simpa only [h19] using n26_19)
          have h28 : f 28 = purple := force_purple z28 (by simpa only [h16] using n28_16) (by simpa only [h20] using n28_20)
          have h27 : f 27 = red := force_red z27 (by simpa only [h20] using n27_20) (by simpa only [h28] using n27_28)
          have h29 : f 29 = purple := force_purple z29 (by simpa only [h12] using n29_12) (by simpa only [h22] using n29_22)
          refine ⟨6, ?_⟩
          funext e
          fin_cases e
          · exact h0
          · exact h1
          · exact h2
          · exact h3
          · exact h4
          · exact h5
          · exact h6
          · exact h7
          · exact h8
          · exact h9
          · exact h10
          · exact h11
          · exact h12
          · exact h13
          · exact h14
          · exact h15
          · exact h16
          · exact h17
          · exact h18
          · exact h19
          · exact h20
          · exact h21
          · exact h22
          · exact h23
          · exact h24
          · exact h25
          · exact h26
          · exact h27
          · exact h28
          · exact h29
        ·
          have h8 : f 8 = blue := force_blue z8 (by simpa only [h6] using n8_6) (by simpa only [h7] using n8_7)
          have h15 : f 15 = blue := force_blue z15 (by simpa only [h23] using n15_23) (by simpa only [h7] using n15_7)
          have h16 : f 16 = red := force_red z16 (by simpa only [h15] using n16_15) (by simpa only [h7] using n16_7)
          have h17 : f 17 = purple := force_purple z17 (by simpa only [h5] using n17_5) (by simpa only [h8] using n17_8)
          have h9 : f 9 = blue := force_blue z9 (by simpa only [h0] using n9_0) (by simpa only [h17] using n9_17)
          have h10 : f 10 = purple := force_purple z10 (by simpa only [h0] using n10_0) (by simpa only [h9] using n10_9)
          have h24 : f 24 = purple := force_purple z24 (by simpa only [h23] using n24_23) (by simpa only [h15] using n24_15)
          have h25 : f 25 = red := force_red z25 (by simpa only [h8] using n25_8) (by simpa only [h17] using n25_17)
          have h19 : f 19 = blue := force_blue z19 (by simpa only [h25] using n19_25) (by simpa only [h10] using n19_10)
          have h18 : f 18 = red := force_red z18 (by simpa only [h19] using n18_19) (by simpa only [h10] using n18_10)
          have h11 : f 11 = purple := force_purple z11 (by simpa only [h18] using n11_18) (by simpa only [h1] using n11_1)
          have h12 : f 12 = red := force_red z12 (by simpa only [h1] using n12_1) (by simpa only [h11] using n12_11)
          exact (no_nonzero z29 (by simpa only [h12] using n29_12) (by simpa only [h22] using n29_22) (by simpa only [h24] using n29_24)).elim
      ·
        have h14 : f 14 = red := force_red z14 (by simpa only [h6] using n14_6) (by simpa only [h4] using n14_4)
        rcases avoid_blue z7 (by simpa only [h6] using n7_6) with h7 | h7
        ·
          have h8 : f 8 = purple := force_purple z8 (by simpa only [h7] using n8_7) (by simpa only [h6] using n8_6)
          have h17 : f 17 = blue := force_blue z17 (by simpa only [h5] using n17_5) (by simpa only [h8] using n17_8)
          have h9 : f 9 = purple := force_purple z9 (by simpa only [h0] using n9_0) (by simpa only [h17] using n9_17)
          have h10 : f 10 = blue := force_blue z10 (by simpa only [h0] using n10_0) (by simpa only [h9] using n10_9)
          have h25 : f 25 = red := force_red z25 (by simpa only [h17] using n25_17) (by simpa only [h8] using n25_8)
          have h19 : f 19 = purple := force_purple z19 (by simpa only [h25] using n19_25) (by simpa only [h10] using n19_10)
          have h18 : f 18 = red := force_red z18 (by simpa only [h10] using n18_10) (by simpa only [h19] using n18_19)
          have h11 : f 11 = purple := force_purple z11 (by simpa only [h18] using n11_18) (by simpa only [h1] using n11_1)
          have h12 : f 12 = red := force_red z12 (by simpa only [h1] using n12_1) (by simpa only [h11] using n12_11)
          have h20 : f 20 = blue := force_blue z20 (by simpa only [h18] using n20_18) (by simpa only [h11] using n20_11)
          have h26 : f 26 = blue := force_blue z26 (by simpa only [h25] using n26_25) (by simpa only [h19] using n26_19)
          have h16 : f 16 = purple := force_purple z16 (by simpa only [h7] using n16_7) (by simpa only [h26] using n16_26)
          have h15 : f 15 = blue := force_blue z15 (by simpa only [h7] using n15_7) (by simpa only [h16] using n15_16)
          have h23 : f 23 = purple := force_purple z23 (by simpa only [h14] using n23_14) (by simpa only [h15] using n23_15)
          have h21 : f 21 = blue := force_blue z21 (by simpa only [h13] using n21_13) (by simpa only [h23] using n21_23)
          have h22 : f 22 = purple := force_purple z22 (by simpa only [h12] using n22_12) (by simpa only [h21] using n22_21)
          have h24 : f 24 = red := force_red z24 (by simpa only [h15] using n24_15) (by simpa only [h23] using n24_23)
          have h27 : f 27 = purple := force_purple z27 (by simpa only [h24] using n27_24) (by simpa only [h20] using n27_20)
          have h28 : f 28 = red := force_red z28 (by simpa only [h20] using n28_20) (by simpa only [h16] using n28_16)
          have h29 : f 29 = blue := force_blue z29 (by simpa only [h12] using n29_12) (by simpa only [h22] using n29_22)
          refine ⟨7, ?_⟩
          funext e
          fin_cases e
          · exact h0
          · exact h1
          · exact h2
          · exact h3
          · exact h4
          · exact h5
          · exact h6
          · exact h7
          · exact h8
          · exact h9
          · exact h10
          · exact h11
          · exact h12
          · exact h13
          · exact h14
          · exact h15
          · exact h16
          · exact h17
          · exact h18
          · exact h19
          · exact h20
          · exact h21
          · exact h22
          · exact h23
          · exact h24
          · exact h25
          · exact h26
          · exact h27
          · exact h28
          · exact h29
        ·
          have h8 : f 8 = red := force_red z8 (by simpa only [h6] using n8_6) (by simpa only [h7] using n8_7)
          rcases avoid_red z9 (by simpa only [h0] using n9_0) with h9 | h9
          ·
            have h10 : f 10 = purple := force_purple z10 (by simpa only [h0] using n10_0) (by simpa only [h9] using n10_9)
            have h17 : f 17 = purple := force_purple z17 (by simpa only [h5] using n17_5) (by simpa only [h9] using n17_9)
            have h25 : f 25 = blue := force_blue z25 (by simpa only [h8] using n25_8) (by simpa only [h17] using n25_17)
            have h19 : f 19 = red := force_red z19 (by simpa only [h25] using n19_25) (by simpa only [h10] using n19_10)
            have h18 : f 18 = blue := force_blue z18 (by simpa only [h19] using n18_19) (by simpa only [h10] using n18_10)
            have h26 : f 26 = purple := force_purple z26 (by simpa only [h19] using n26_19) (by simpa only [h25] using n26_25)
            rcases avoid_blue z11 (by simpa only [h1] using n11_1) with h11 | h11
            ·
              have h12 : f 12 = purple := force_purple z12 (by simpa only [h11] using n12_11) (by simpa only [h1] using n12_1)
              have h20 : f 20 = purple := force_purple z20 (by simpa only [h11] using n20_11) (by simpa only [h18] using n20_18)
              have h22 : f 22 = blue := force_blue z22 (by simpa only [h13] using n22_13) (by simpa only [h12] using n22_12)
              have h21 : f 21 = purple := force_purple z21 (by simpa only [h13] using n21_13) (by simpa only [h22] using n21_22)
              have h23 : f 23 = blue := force_blue z23 (by simpa only [h14] using n23_14) (by simpa only [h21] using n23_21)
              have h15 : f 15 = red := force_red z15 (by simpa only [h23] using n15_23) (by simpa only [h7] using n15_7)
              have h16 : f 16 = blue := force_blue z16 (by simpa only [h15] using n16_15) (by simpa only [h7] using n16_7)
              have h24 : f 24 = purple := force_purple z24 (by simpa only [h15] using n24_15) (by simpa only [h23] using n24_23)
              have h28 : f 28 = red := force_red z28 (by simpa only [h16] using n28_16) (by simpa only [h20] using n28_20)
              have h27 : f 27 = blue := force_blue z27 (by simpa only [h28] using n27_28) (by simpa only [h20] using n27_20)
              have h29 : f 29 = red := force_red z29 (by simpa only [h22] using n29_22) (by simpa only [h12] using n29_12)
              refine ⟨8, ?_⟩
              funext e
              fin_cases e
              · exact h0
              · exact h1
              · exact h2
              · exact h3
              · exact h4
              · exact h5
              · exact h6
              · exact h7
              · exact h8
              · exact h9
              · exact h10
              · exact h11
              · exact h12
              · exact h13
              · exact h14
              · exact h15
              · exact h16
              · exact h17
              · exact h18
              · exact h19
              · exact h20
              · exact h21
              · exact h22
              · exact h23
              · exact h24
              · exact h25
              · exact h26
              · exact h27
              · exact h28
              · exact h29
            ·
              have h12 : f 12 = red := force_red z12 (by simpa only [h1] using n12_1) (by simpa only [h11] using n12_11)
              have h20 : f 20 = red := force_red z20 (by simpa only [h18] using n20_18) (by simpa only [h11] using n20_11)
              have h28 : f 28 = blue := force_blue z28 (by simpa only [h20] using n28_20) (by simpa only [h26] using n28_26)
              have h16 : f 16 = red := force_red z16 (by simpa only [h28] using n16_28) (by simpa only [h7] using n16_7)
              have h15 : f 15 = blue := force_blue z15 (by simpa only [h16] using n15_16) (by simpa only [h7] using n15_7)
              have h23 : f 23 = purple := force_purple z23 (by simpa only [h14] using n23_14) (by simpa only [h15] using n23_15)
              have h21 : f 21 = blue := force_blue z21 (by simpa only [h13] using n21_13) (by simpa only [h23] using n21_23)
              have h22 : f 22 = purple := force_purple z22 (by simpa only [h12] using n22_12) (by simpa only [h21] using n22_21)
              have h24 : f 24 = red := force_red z24 (by simpa only [h15] using n24_15) (by simpa only [h23] using n24_23)
              have h27 : f 27 = purple := force_purple z27 (by simpa only [h20] using n27_20) (by simpa only [h28] using n27_28)
              have h29 : f 29 = blue := force_blue z29 (by simpa only [h12] using n29_12) (by simpa only [h22] using n29_22)
              refine ⟨9, ?_⟩
              funext e
              fin_cases e
              · exact h0
              · exact h1
              · exact h2
              · exact h3
              · exact h4
              · exact h5
              · exact h6
              · exact h7
              · exact h8
              · exact h9
              · exact h10
              · exact h11
              · exact h12
              · exact h13
              · exact h14
              · exact h15
              · exact h16
              · exact h17
              · exact h18
              · exact h19
              · exact h20
              · exact h21
              · exact h22
              · exact h23
              · exact h24
              · exact h25
              · exact h26
              · exact h27
              · exact h28
              · exact h29
          ·
            have h10 : f 10 = blue := force_blue z10 (by simpa only [h0] using n10_0) (by simpa only [h9] using n10_9)
            have h17 : f 17 = blue := force_blue z17 (by simpa only [h5] using n17_5) (by simpa only [h9] using n17_9)
            have h25 : f 25 = purple := force_purple z25 (by simpa only [h8] using n25_8) (by simpa only [h17] using n25_17)
            have h19 : f 19 = red := force_red z19 (by simpa only [h10] using n19_10) (by simpa only [h25] using n19_25)
            have h18 : f 18 = purple := force_purple z18 (by simpa only [h19] using n18_19) (by simpa only [h10] using n18_10)
            have h11 : f 11 = red := force_red z11 (by simpa only [h1] using n11_1) (by simpa only [h18] using n11_18)
            have h12 : f 12 = purple := force_purple z12 (by simpa only [h11] using n12_11) (by simpa only [h1] using n12_1)
            have h20 : f 20 = blue := force_blue z20 (by simpa only [h11] using n20_11) (by simpa only [h18] using n20_18)
            have h22 : f 22 = blue := force_blue z22 (by simpa only [h13] using n22_13) (by simpa only [h12] using n22_12)
            have h21 : f 21 = purple := force_purple z21 (by simpa only [h13] using n21_13) (by simpa only [h22] using n21_22)
            have h23 : f 23 = blue := force_blue z23 (by simpa only [h14] using n23_14) (by simpa only [h21] using n23_21)
            have h15 : f 15 = red := force_red z15 (by simpa only [h23] using n15_23) (by simpa only [h7] using n15_7)
            have h16 : f 16 = blue := force_blue z16 (by simpa only [h15] using n16_15) (by simpa only [h7] using n16_7)
            exact (no_nonzero z26 (by simpa only [h19] using n26_19) (by simpa only [h16] using n26_16) (by simpa only [h25] using n26_25)).elim

theorem canonical_proper : ∀ j : Fin 10,
    StarProper small (fun _ => True) (canonical j) := by decide +kernel

/-- The classification covers arbitrary colour names and every proper input. -/
theorem complete (f : Fin 30 → Color)
    (proper : StarProper small (fun _ => True) f) :
    ∃ σ : Equiv.Perm Color, σ 0 = 0 ∧ ∃ j : Fin 10, f = σ ∘ canonical j := by
  have h0 : f 0 ≠ 0 := (proper 0 trivial).1 1
  have h1 : f 1 ≠ 0 := (proper 0 trivial).1 2
  have h2 : f 2 ≠ 0 := (proper 0 trivial).1 0
  have h01 : f 0 ≠ f 1 := (proper 0 trivial).2 1 2 (by decide)
  have h02 : f 0 ≠ f 2 := (proper 0 trivial).2 1 0 (by decide)
  have h12 : f 1 ≠ f 2 := (proper 0 trivial).2 2 0 (by decide)
  obtain ⟨σ, hσ, hr, hb, hp⟩ := StoppedRowColourTransport.normalizer_exists
    (f 0) (f 1) (f 2) h0 h1 h2 h01 h02 h12
  obtain ⟨j, hj⟩ := normalized_complete (σ ∘ f)
    (StoppedRowColourTransport.starProper_relabel small (fun _ => True) σ hσ proper)
    hr hb hp
  refine ⟨σ.symm, StoppedRowColourTransport.inverse_zero σ hσ, j, ?_⟩
  funext e
  exact (σ.symm_apply_apply (f e)).symm.trans (congrArg σ.symm (congrFun hj e))

end Mettapedia.GraphTheory.FourColor.StoppedRowC32Classification
