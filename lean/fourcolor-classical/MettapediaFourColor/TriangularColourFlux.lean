import Mathlib.Tactic

/-!
# Integer displacement of a hued four-colouring

The signed displacement is the triangular-grid lift of Dvořák, Moore,
Seifrtová and Šámal, *Precoloring extension in planar near-Eulerian-
triangulations*, arXiv:2312.13061, Theorem 7. Its cancellation on each
triangle yields an exact boundary balance for a strip of any width.
No extension theorem is assumed: balance is a necessary constraint.
-/
namespace FourColor.TriangularColourFlux
open scoped BigOperators

abbrev Hue := Fin 3
abbrev Colour := Fin 4
abbrev Displacement := ℤ × ℤ

/-- The colour difference is read as a nonzero vector over two bits;
the hue difference selects one of its two integer orientations. -/
def delta (ha hb : Hue) (ca cb : Colour) : Displacement :=
  let bits := Nat.xor ca.val cb.val
  let a := bits / 2
  let b := bits % 2
  let sign : ℤ := if (hb.val + 3 - ha.val) % 3 = (a + b) % 3 then 1 else -1
  (sign * a, sign * b)

theorem reversed : ∀ (ha hb : Hue) (ca cb : Colour), ha ≠ hb → ca ≠ cb →
    delta hb ha cb ca = -delta ha hb ca cb := by decide +kernel

theorem triangle : ∀ (ha hb hc : Hue) (ca cb cc : Colour),
    ha ≠ hb → hb ≠ hc → hc ≠ ha →
    ca ≠ cb → cb ≠ cc → cc ≠ ca →
    delta ha hb ca cb + delta hb hc cb cc + delta hc ha cc ca = 0 := by
  decide +kernel

def along (h : ℕ → Hue) (c : ℕ → Colour) (n : ℕ) : Displacement :=
  ∑ i ∈ Finset.range n, delta (h i) (h (i+1)) (c i) (c (i+1))

/-- Each column cell has the two literal triangles of the triangular
grid. Their common diagonal cancels, leaving its four boundary edges. -/
theorem cell (ha hb hc hd : Hue) (ca cb cc cd : Colour)
    (hab : ha ≠ hb) (hbc : hb ≠ hc) (hca : hc ≠ ha)
    (hbd : hb ≠ hd) (hdc : hd ≠ hc)
    (cab : ca ≠ cb) (cbc : cb ≠ cc) (cca : cc ≠ ca)
    (cbd : cb ≠ cd) (cdc : cd ≠ cc) :
    delta ha hb ca cb + delta hb hd cb cd =
      delta ha hc ca cc + delta hc hd cc cd := by
  have first := triangle ha hb hc ca cb cc hab hbc hca cab cbc cca
  have second := triangle hb hd hc cb cd cc hbd hdc hbc.symm cbd cdc cbc.symm
  rw [reversed ha hc ca cc hca.symm cca.symm] at first
  rw [reversed hc hd cc cd hdc.symm cdc.symm, reversed hb hc cb cc hbc cbc] at second
  linear_combination first + second

/-- Exact joint boundary balance, with arbitrary length. A column cannot
be replaced just because its two endpoint colours agree. -/
theorem columns (leftH rightH : ℕ → Hue) (leftC rightC : ℕ → Colour)
    (n : ℕ)
    (cells : ∀ i < n,
      delta (leftH i) (leftH (i+1)) (leftC i) (leftC (i+1)) +
        delta (leftH (i+1)) (rightH (i+1)) (leftC (i+1)) (rightC (i+1)) =
      delta (leftH i) (rightH i) (leftC i) (rightC i) +
        delta (rightH i) (rightH (i+1)) (rightC i) (rightC (i+1))) :
    along leftH leftC n + delta (leftH n) (rightH n) (leftC n) (rightC n) =
      delta (leftH 0) (rightH 0) (leftC 0) (rightC 0) + along rightH rightC n := by
  induction n with
  | zero => simp [along]
  | succ n ih =>
    have previous := ih (fun i hi => cells i (by omega))
    have last := cells n (by omega)
    simp only [along,Finset.sum_range_succ] at previous ⊢
    linear_combination previous + last

end FourColor.TriangularColourFlux
