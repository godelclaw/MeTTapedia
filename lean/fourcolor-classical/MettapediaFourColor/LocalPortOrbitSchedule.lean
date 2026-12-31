import MettapediaFourColor.LocalPortPriceBits

/-!
# One orbit check for different price schedules

The geometric use of a price may change from patch to patch.
Its orbit inequality only needs the nine-site binary coordinates,
the noncrossing diagrams and the specified schedule.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Nine
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord Moment
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

def word (x y : ℕ) : Rim := fun i => (read x i, read y i)

namespace Schedule

variable (row : ℕ → ℕ)

/-- Each slot holds an eight-bit key and a nine-bit price. The
multiplier and the number of slots occupy the first 18 bits.
An absent key costs zero. Neither successful hits nor good hashing
are proof assumptions. -/
def fee (b x : ℕ) : ℤ :=
  let w := row b
  let k := min x (x ^^^ b)
  let i := (k * ((w >>> 9) % 512) % 257) % (w % 512)
  let e := (w >>> (18 + 17 * i)) % 131072
  let p := e >>> 8
  if e % 256 != k then 0
  else if p == 255 then 4096
  else if p < 256 then (p : ℤ) else 256 - (p : ℤ)

def sumCode (b : ℕ) : Arcs 9 → ℕ → ℤ
  | [], x => fee row b x
  | (i,j) :: ps, x => sumCode b ps x + sumCode b ps (x ^^^ xorArc i j)

def audit (b x : ℕ) : Bool :=
  if fee row b x < 0 then
    (lists (read b) 4 (turns (read b))).all fun ps => decide (0 ≤ sumCode row b ps x)
  else true

def keyAt (w j : ℕ) := (w >>> (18 + 17 * j)) % 256

def checkRow (b : ℕ) :=
  let w := row b
  (List.range (w % 512)).all fun i =>
    let k := keyAt w i
    audit row b k && audit row b (k ^^^ b)

structure Valid : Prop where
  width : ∀ b < 256, 0 < row b % 512
  checked : ∀ {b : ℕ}, b < 256 → checkRow row b = true

theorem at_key (width : ∀ b < 256, 0 < row b % 512)
    {b x : ℕ} (hb : b < 256) (ok : checkRow row b = true) (neg : fee row b x < 0) :
    audit row b x = true := by
  let w := row b
  let k := min x (x ^^^ b)
  let i := (k * ((w >>> 9) % 512) % 257) % (w % 512)
  have size : 0 < w % 512 := width b hb
  have ih : i < w % 512 := Nat.mod_lt _ size
  have H := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i (List.mem_range.mpr ih))
  have agree : keyAt w i = k := by
    by_contra bad
    have z : ((w >>> (18 + 17*i)) % 131072) % 256 ≠ k := by
      rwa [Nat.mod_mod_of_dvd _ (show 256 ∣ 131072 by decide)]
    have eq : fee row b x = 0 := ite_eq_left (bne_iff_ne.mpr z)
    omega
  rw [agree] at H
  rcases min_choice x (x ^^^ b) with h|h
  · rw [← h]
    exact H.1
  · have done : k ^^^ b = x := by rw [show k = _ from h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [done] at H
    exact H.2

variable (valid : Valid row)
include valid in
theorem assignment {b x : ℕ} (hb : b < 256) (neg : fee row b x < 0)
    (ps : Arcs 9) (hp : ps ∈ lists (read b) 4 (turns (read b))) :
    0 ≤ sumCode row b ps x := by
  have yes := at_key row valid.width hb (valid.checked hb) neg
  rw [audit, ite_eq_left neg] at yes
  exact of_decide_eq_true (List.all_eq_true.mp yes ps hp)

noncomputable def quotePrice (a : Ink) (v : Rim) :=
  fee row (pack (bit a ∘ v)) (pack (track a ∘ v))

theorem sum_eq (a : Ink) (nz : a ≠ 0) (v : Rim) (ps : Arcs 9) :
    roll (quotePrice row a) a ps v =
      sumCode row (pack (bit a ∘ v)) ps (pack (track a ∘ v)) := by
  induction ps generalizing v with
  | nil => rfl
  | cons ij ps ih =>
    obtain ⟨i,j⟩ := ij
    have same : bit a ∘ paint v a (arcBit i j) = bit a ∘ v := funext fun _ => paint_bit _
    rw [roll, sumCode, ih, ih, same, pack_arc v a nz]

include valid in
theorem check_price (w : Rim) (zero : w 0 = 0) (a : Ink) (nz : a ≠ 0)
    (neg : quotePrice row a w < 0) (ps : Arcs 9)
    (hp : ps ∈ lists (bit a ∘ w) 4 (turns (bit a ∘ w))) :
    0 ≤ roll (quotePrice row a) a ps w := by
  rw [sum_eq row _ nz]
  apply assignment row valid (pack_lt _) neg
  have z : (bit a ∘ w) 0 = 0 := by simp [zero,bit]
  rwa [read_pack z]

theorem quote_sum {x y : ℕ} (hx : x < 256) (hy : y < 256) :
    (∑ a ∈ splits, quotePrice row a (word x y)) =
      fee row y x + fee row x y + fee row (x ^^^ y) x := by
  have sp : splits = {((1,0) : Ink), (0,1), (1,1)} := by decide +kernel
  have p : bit (1,0) ∘ word x y = read y := by
    exact funext fun _ => (show ∀ u v, bit (1,0) (u,v) = v by decide +kernel) _ _
  have q : bit (0,1) ∘ word x y = read x := by
    exact funext fun _ => (show ∀ u v, bit (0,1) (u,v) = u by decide +kernel) _ _
  have r : bit (1,1) ∘ word x y = read (x ^^^ y) := by
    rw [xor_read]
    exact funext fun _ => (show ∀ u v, bit (1,1) (u,v) = u + v by decide +kernel) _ _
  have t : track (1,0) ∘ word x y = read x := rfl
  have u : track (0,1) ∘ word x y = read y := rfl
  have v : track (1,1) ∘ word x y = read x := rfl
  rw [sp, Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_singleton]
  simp only [quotePrice,p,q,r,t,u,v,pack_read hx,pack_read hy,pack_read (xor_lt hx hy), add_assoc]

end Schedule
end FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Nine
