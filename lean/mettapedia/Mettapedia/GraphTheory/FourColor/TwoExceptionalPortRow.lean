import Mettapedia.GraphTheory.FourColor.ZigzagRingCursor

/-! # Joint row colourings with two exceptional ports

A cap path exposes two controlled ports; every other port uses one colour.
The same two-colour word crosses a row unchanged. Two differently coloured
exceptional ports exchange colours through one actual row. These explicit
witnesses retain the whole cyclic cursor and permit cyclic attachment shifts.
-/

namespace Mettapedia.GraphTheory.FourColor.TwoExceptionalPortRow

open GoertzelV24OpenTangleComposition ZigzagRing

private theorem blue_ne_red : blue ≠ red := red_ne_blue.symm
private theorem purple_ne_red : purple ≠ red := red_ne_purple.symm
private theorem purple_ne_blue : purple ≠ blue := blue_ne_purple.symm
attribute [local simp] blue_ne_red purple_ne_red purple_ne_blue

variable (w : ℕ) [NeZero w]

def spikes (d : ℕ) (first second : Color) (i : Fin w) : Color :=
  if i.val = 0 then first else if i.val = d then second else red

def cursor (d : ℕ) (i : Fin w) : Color :=
  if i.val = 0 ∨ i.val = d then red else if i.val < d then purple else blue

private theorem successor (hw : 1 < w) (i : Fin w) :
    (i+1).val = if i.val+1 = w then 0 else i.val+1 := by
  change (i.val+(1%w))%w = _
  rw [Nat.mod_eq_of_lt hw]
  split_ifs with h
  · rw [h,Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]

/-- Every word using only red and blue has an explicit diagonal witness. -/
theorem two_colour_diagonal (x : Fin w → Color) (hx : ∀ i, x i = red ∨ x i = blue) :
    Step w x x := by
  let a : Fin w → Color := fun i => purple+x i
  have valid : Valid w x a := by
    constructor
    · intro i; rcases hx i with h | h <;> simp [h]
    · intro i; rcases hx i with h | h <;> simp [a,h]
    · intro i; rcases hx i with h | h <;> simp [a,h]
    · intro i
      rcases hx i with h | h <;> rcases hx (i+1) with hn | hn <;> simp [a,bColor,h,hn]
  apply (accepts_iff w x x).mpr
  refine ⟨a,valid,?_⟩
  funext i
  rcases hx i with h | h <;> rcases hx (i+1) with hn | hn <;> simp [outWord,bColor,a,h,hn]

private theorem next_sum (w d n : ℕ) (hd : 0 < d) (hdw : d < w) (_hn : n < w) :
    let m := if n+1 = w then 0 else n+1
    (if m = 0 then blue else if m = d then purple else red) +
      (if m = 0 ∨ m = d then red else if m < d then purple else blue) =
      if n < d then blue else purple := by
  dsimp
  split_ifs <;> simp_all only [false_or,not_or,not_false_eq_true] <;>
    first | decide | (exfalso; omega)

private theorem b_readback (d : ℕ) (hd : 0 < d) (hdw : d < w) (i : Fin w) :
    bColor w (spikes w d blue purple) (cursor w d) i =
      if i.val < d then blue else purple := by
  have hw : 1 < w := by omega
  simpa only [bColor,spikes,cursor,successor w hw i] using
    next_sum w d i.val hd hdw i.isLt

/-- The two exceptional colours are exchanged without changing any other
port; both words arise from the same actual row colouring. -/
theorem exchange_valid (d : ℕ) (hd : 0 < d) (hdw : d < w) :
    Valid w (spikes w d blue purple) (cursor w d) := by
  constructor
  · intro i; simp only [spikes]; split_ifs <;> simp
  · intro i; simp only [cursor]; split_ifs <;> simp
  · intro i
    simp only [spikes,cursor]
    split_ifs <;> simp_all
  · intro i
    simp only [cursor,b_readback w d hd hdw]
    split_ifs <;> decide

theorem exchange_output (d : ℕ) (hd : 0 < d) (hdw : d < w) :
    outWord w (spikes w d blue purple) (cursor w d) = spikes w d purple blue := by
  funext i
  simp only [outWord,b_readback w d hd hdw,cursor,spikes]
  split_ifs <;> first | decide | omega

theorem exchange (d : ℕ) (hd : 0 < d) (hdw : d < w) :
    Step w (spikes w d blue purple) (spikes w d purple blue) :=
  (accepts_iff w _ _).mpr ⟨cursor w d,exchange_valid w d hd hdw,
    (exchange_output w d hd hdw).symm⟩

/-- The same physical witness survives any cyclic boundary origin. -/
theorem exchange_rotated (d : ℕ) (hd : 0 < d) (hdw : d < w) (p : Fin w) :
    Step w (rotate w (spikes w d blue purple) p)
      (rotate w (spikes w d purple blue) p) :=
  (exchange w d hd hdw).rotate_step w p

end Mettapedia.GraphTheory.FourColor.TwoExceptionalPortRow
