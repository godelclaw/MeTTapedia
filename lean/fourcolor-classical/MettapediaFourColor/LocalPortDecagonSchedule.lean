import MettapediaFourColor.LocalPortDecagonBits

/-!
# Signed orbit checks for a ten-site boundary

The same row of integers proves both directions. A positive marker
pays for a diagram containing a fillable word. Its sign never changes.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Decagon
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord Moment
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

def word (x y : ℕ) : Rim := fun i => (read x i, read y i)

namespace Schedule

variable (row : ℕ → ℕ) (reverse : Bool)

/-- Each slot holds a nine-bit key and a fourteen-bit price.
The first twenty bits store the multiplier and the slot count.
A missing key has price zero. -/
def fee (b x : ℕ) : ℤ :=
  let w := row b
  let k := min x (x ^^^ b)
  let i := (k * ((w >>> 10) % 1024) % 521) % (w % 1024)
  let e := (w >>> (20 + 23 * i)) % 8388608
  let p := e >>> 9
  if e % 512 != k then 0
  else if p == 8191 then 1048576
  else
    let v := if p < 8192 then (p : ℤ) else 8192 - (p : ℤ)
    if reverse then -v else v

def sumCode (b : ℕ) : Arcs 10 → ℕ → ℤ
  | [], x => fee row reverse b x
  | (i,j) :: ps, x => sumCode b ps x + sumCode b ps (x ^^^ xorArc i j)

def audit (b x : ℕ) : Bool :=
  if fee row reverse b x < 0 then
    (lists (read b) 5 (turns (read b))).all fun ps => decide (0 ≤ sumCode row reverse b ps x)
  else true

def keyAt (w j : ℕ) := (w >>> (20 + 23 * j)) % 512

def checkRow (b : ℕ) :=
  let w := row b
  (List.range (w % 1024)).all fun i =>
    let k := keyAt w i
    audit row reverse b k && audit row reverse b (k ^^^ b)

structure Valid : Prop where
  width : ∀ b < 512, 0 < row b % 1024
  checked : ∀ {b : ℕ}, b < 512 → checkRow row reverse b = true

theorem at_key (width : ∀ b < 512, 0 < row b % 1024)
    {b x : ℕ} (hb : b < 512) (ok : checkRow row reverse b = true) (neg : fee row reverse b x < 0) :
    audit row reverse b x = true := by
  let w := row b
  let k := min x (x ^^^ b)
  let i := (k * ((w >>> 10) % 1024) % 521) % (w % 1024)
  have size : 0 < w % 1024 := width b hb
  have ih : i < w % 1024 := Nat.mod_lt _ size
  have H := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i (List.mem_range.mpr ih))
  have agree : keyAt w i = k := by
    by_contra bad
    have z : ((w >>> (20 + 23*i)) % 8388608) % 512 ≠ k := by
      rwa [Nat.mod_mod_of_dvd _ (show 512 ∣ 8388608 by decide)]
    have eq : fee row reverse b x = 0 := ite_eq_left (bne_iff_ne.mpr z)
    omega
  rw [agree] at H
  rcases min_choice x (x ^^^ b) with h|h
  · rw [← h]
    exact H.1
  · have done : k ^^^ b = x := by rw [show k = _ from h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [done] at H
    exact H.2

variable (valid : Valid row reverse)
include valid in
theorem assignment {b x : ℕ} (hb : b < 512) (neg : fee row reverse b x < 0)
    (ps : Arcs 10) (hp : ps ∈ lists (read b) 5 (turns (read b))) :
    0 ≤ sumCode row reverse b ps x := by
  have yes := at_key row reverse valid.width hb (valid.checked hb) neg
  rw [audit, ite_eq_left neg] at yes
  exact of_decide_eq_true (List.all_eq_true.mp yes ps hp)

noncomputable def quotePrice (a : Ink) (v : Rim) :=
  fee row reverse (pack (bit a ∘ v)) (pack (track a ∘ v))

theorem sum_eq (a : Ink) (nz : a ≠ 0) (v : Rim) (ps : Arcs 10) :
    roll (quotePrice row reverse a) a ps v =
      sumCode row reverse (pack (bit a ∘ v)) ps (pack (track a ∘ v)) := by
  induction ps generalizing v with
  | nil => rfl
  | cons ij ps ih =>
    obtain ⟨i,j⟩ := ij
    have same : bit a ∘ paint v a (arcBit i j) = bit a ∘ v := funext fun _ => paint_bit _
    rw [roll, sumCode, ih, ih, same, pack_arc v a nz]

include valid in
theorem check_price (w : Rim) (zero : w 0 = 0) (a : Ink) (nz : a ≠ 0)
    (neg : quotePrice row reverse a w < 0) (ps : Arcs 10)
    (hp : ps ∈ lists (bit a ∘ w) 5 (turns (bit a ∘ w))) :
    0 ≤ roll (quotePrice row reverse a) a ps w := by
  rw [sum_eq row reverse _ nz]
  apply assignment row reverse valid (pack_lt _) neg
  have z : (bit a ∘ w) 0 = 0 := by simp [zero,bit]
  rwa [read_pack z]

theorem quote_sum {x y : ℕ} (hx : x < 512) (hy : y < 512) :
    (∑ a ∈ splits, quotePrice row reverse a (word x y)) =
      fee row reverse y x + fee row reverse x y + fee row reverse (x ^^^ y) x := by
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
end FourColor.Augment.Local.Port.Dual.PlanarCuts.Measure.Decagon
