import MettapediaFourColor.LocalPortPivotData

/-!
# Five contexts of a forced pivot

The pivot is U at site five. Its signed charge is negative for
one colour and positive for every alternative. The magnitude
and selected colour depend only on the other sites. The paired
equalities a = c and e = v are necessary for a nonzero charge.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Nine
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord Moment
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Pivot

def rate (a b c d e v s t : Ink) : ℕ × Ink :=
  if a = c ∧ e = v then
    if d = b then
      if e ≠ a ∧ e ≠ b then
        if s = b ∧ t ≠ e then (6,a)
        else if t = b ∧ s ≠ a then (12,a) else (0,a)
      else (0,a)
    else if d ≠ a then
      if e = a ∧ s = d ∧ t ≠ b then (12,b)
      else if e ≠ a ∧ e ≠ b ∧ e ≠ d then
        if s = b ∧ t = e then (66,a)
        else if s = d ∧ t = b then (12,b) else (0,a)
      else (0,a)
    else (0,a)
  else (0,a)

def ask (w : Rim) := rate (w 0) (w 1) (w 2) (w 3) (w 4) (w 6) (w 7) (w 8)

def charge (w : Rim) : ℤ :=
  if w 5 = (ask w).2 then -((ask w).1 : ℤ) else (ask w).1

def score (w : Rim) (x y z h : Ink) : ℤ :=
  if h ≠ x ∧ h ≠ y ∧ h ≠ w 5 ∧ h ≠ w 6 ∧ h ≠ w 7 ∧ h ≠ w 8 then
    if h = z then -1 else 16384
  else 0

def earned (w : Rim) :=
  four fun x => if allowX w x then
    four fun y => if allowY w x y then
      four fun z => if allowZ w y z then
        four fun h => score w x y z h
      else 0
    else 0
  else 0

def limit (x y : ℕ) :=
  if (change x ||| change y) == 511 then
    decide (Schedule.fee row y x + Schedule.fee row x y + Schedule.fee row (x ^^^ y) x +
      charge (word x y) ≤ earned (word x y))
  else true

def check (x : ℕ) := (List.range 256).all (limit x)

set_option Elab.async false
def block (j : ℕ) := (List.range 16).all fun i => check (i + 16 * j)

private theorem block_0 : block 0 = true := by decide +kernel
private theorem block_1 : block 1 = true := by decide +kernel
private theorem block_2 : block 2 = true := by decide +kernel
private theorem block_3 : block 3 = true := by decide +kernel
private theorem block_4 : block 4 = true := by decide +kernel
private theorem block_5 : block 5 = true := by decide +kernel
private theorem block_6 : block 6 = true := by decide +kernel
private theorem block_7 : block 7 = true := by decide +kernel
private theorem block_8 : block 8 = true := by decide +kernel
private theorem block_9 : block 9 = true := by decide +kernel
private theorem block_10 : block 10 = true := by decide +kernel
private theorem block_11 : block 11 = true := by decide +kernel
private theorem block_12 : block 12 = true := by decide +kernel
private theorem block_13 : block 13 = true := by decide +kernel
private theorem block_14 : block 14 = true := by decide +kernel
private theorem block_15 : block 15 = true := by decide +kernel

theorem balanceOK {b : ℕ} (hb : b < 256) : check b = true := by
  have h : block (b / 16) = true := by
    have j : b / 16 < 16 := by omega
    generalize b / 16 = t at *
    interval_cases t
    · exact block_0
    · exact block_1
    · exact block_2
    · exact block_3
    · exact block_4
    · exact block_5
    · exact block_6
    · exact block_7
    · exact block_8
    · exact block_9
    · exact block_10
    · exact block_11
    · exact block_12
    · exact block_13
    · exact block_14
    · exact block_15
  have y := List.all_eq_true.mp h (b % 16) (List.mem_range.mpr (by omega))
  simpa only [Nat.mod_add_div] using y

theorem balance (w : Rim) (zero : w 0 = 0) (ok : RimWord.Proper w) :
    (∑ a ∈ splits, Schedule.quotePrice row a w) + charge w ≤ earned w := by
  let x := pack fun i => (w i).1
  let y := pack fun i => (w i).2
  have hx : x < 256 := pack_lt _
  have hy : y < 256 := pack_lt _
  have eq : word x y = w := by
    have a : read x = fun i => (w i).1 := read_pack (by simp [zero])
    have b : read y = fun i => (w i).2 := read_pack (by simp [zero])
    funext i
    exact Prod.ext (congrFun a i) (congrFun b i)
  rw [← eq] at ok ⊢
  rw [Schedule.quote_sum row hx hy]
  have yes := List.all_eq_true.mp (balanceOK hx) y (List.mem_range.mpr hy)
  rw [limit, ite_eq_left (beq_iff_eq.mpr (word_mask hx hy ok))] at yes
  exact of_decide_eq_true yes

end Pivot
end FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Nine
