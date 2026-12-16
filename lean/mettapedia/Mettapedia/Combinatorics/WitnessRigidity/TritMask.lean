import Mettapedia.Combinatorics.WitnessRigidity.ThroughEight

/-!
# Ternary truth tables in parallel

Use two binary masks for the positive and negative entries. A slot
is nine bits wide, so reduction modulo 511 counts up to 256 occupied
slots exactly. All computations use natural numbers. The semantics
inspects only the designated bits, so masking before counting matters.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Spin
open scoped symmDiff

namespace Packed



structure Mask where
  pos : ℕ
  neg : ℕ

def blank : Mask := ⟨0, 0⟩

def Mask.opposite (x : Mask) : Mask := ⟨x.neg, x.pos⟩

def Mask.plus (x y : Mask) : Mask :=
  let both := (x.pos ||| x.neg) &&& (y.pos ||| y.neg)
  let p := x.pos ^^^ y.pos
  let m := x.neg ^^^ y.neg
  ⟨(p ^^^ (p &&& both)) ||| (x.neg &&& y.neg),
    (m ^^^ (m &&& both)) ||| (x.pos &&& y.pos)⟩

def Mask.times (x y : Mask) : Mask :=
  ⟨(x.pos &&& y.pos) ||| (x.neg &&& y.neg),
    (x.pos &&& y.neg) ||| (x.neg &&& y.pos)⟩

def Mask.same (x y : Mask) : Bool := x.pos == y.pos && x.neg == y.neg

def At (x : Mask) (k : ℕ) (a : F) : Prop :=
  x.pos.testBit (9*k) = decide (a = 1) ∧ x.neg.testBit (9*k) = decide (a = -1)

variable {x y : Mask} {i j k n : ℕ} {a b : F}

theorem blank_at (k : ℕ) : At blank k 0 := by
  simp [At,blank]

theorem At.unique (ha : At x k a) (hb : At x k b) : a = b :=
  (show ∀ a b : F, decide (a = 1) = decide (b = 1) →
    decide (a = -1) = decide (b = -1) → a = b by decide) a b
      (ha.1.symm.trans hb.1) (ha.2.symm.trans hb.2)

theorem At.opposite (h : At x k a) : At x.opposite k (-a) := by
  simp only [At,Mask.opposite,h.1,h.2]
  clear h
  revert a
  decide

theorem At.plus (ha : At x k a) (hb : At y k b) : At (x.plus y) k (a+b) := by
  simp only [At,Mask.plus,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,ha.1,ha.2,hb.1,hb.2]
  clear ha hb
  revert a b
  decide

theorem At.times (ha : At x k a) (hb : At y k b) : At (x.times y) k (a*b) := by
  simp only [At,Mask.times,Nat.testBit_and,Nat.testBit_or,ha.1,ha.2,hb.1,hb.2]
  clear ha hb
  revert a b
  decide

theorem Mask.eq_of_same (h : x.same y = true) : x = y := by
  cases x
  cases y
  simpa [same] using h

def stripe : ℕ → ℕ
  | 0 => 0
  | r+1 => 2^(9*r) ||| stripe r

theorem stripe_lt (n : ℕ) : stripe n < 2^(9*n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [stripe,Nat.mul_succ,pow_add]
    have h := Nat.two_pow_add_eq_or_of_lt ih 1
    rw [mul_one] at h
    rw [← h]
    omega

def full : ℕ := ((1 <<< 2304) - 1) / 511

theorem full_stripe : full = stripe 256 := by decide +kernel

theorem and_lane (u k : ℕ) :
    u &&& (2^k) = 2^k * (u.testBit k).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_two_pow]
  cases h : u.testBit k <;> by_cases he : k = i <;> simp_all

def tally (u n : ℕ) : ℕ := ∑ k ∈ range n, (u.testBit (9*k)).toNat

theorem tally_le (u n : ℕ) : tally u n ≤ n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    simp only [tally,sum_range_succ] at *
    cases h : u.testBit (9*n) <;> simp <;> omega

theorem stripe_mod (u n : ℕ) : (u &&& stripe n) % 511 = tally u n % 511 := by
  induction n with
  | zero => simp [stripe,tally]
  | succ n ih =>
    rw [stripe,Nat.and_or_distrib_left,and_lane,← Nat.two_pow_add_eq_or_of_lt
      (lt_of_le_of_lt (Nat.and_le_right (n := u)) (stripe_lt n))]
    have e : 2^(9*n) % 511 = 1 := by
      rw [pow_mul,Nat.pow_mod,show 2^9 % 511 = 1 by decide,one_pow]
      decide
    rw [Nat.add_mod,ih,Nat.mul_mod,e,one_mul,Nat.mod_mod,← Nat.add_mod,add_comm]
    simp only [tally,sum_range_succ]

def Mask.score (x : Mask) : ℕ := ((x.pos ||| x.neg) &&& full) % 511

def Mask.used (x : Mask) (k : ℕ) : ℕ := ((x.pos ||| x.neg).testBit (9*k)).toNat

theorem Mask.score_eq (x : Mask) : x.score = ∑ k ∈ range (2^8), x.used k := by
  rw [score,full_stripe,stripe_mod,Nat.mod_eq_of_lt ((tally_le _ 256).trans_lt (by decide))]
  rfl

theorem At.used (h : At x k a) : x.used k = present a := by
  simp only [Mask.used,Nat.testBit_or,h.1,h.2]
  clear h
  revert a
  decide

def axis (i : ℕ) : Mask :=
  let step := 1 <<< (9*(1 <<< i))
  let p := full / (step+1)
  ⟨p, p * step⟩

def signAt (k i : ℕ) : F := if k.testBit i then -1 else 1

theorem axis_at (hi : i < 8) (hk : k < 2^8) : At (axis i) k (signAt k i) := by
  have h : ∀ i : Fin 8, ∀ k : Fin 256,
      (axis i.val).pos.testBit (9*k.val) = !k.val.testBit i.val ∧
      (axis i.val).neg.testBit (9*k.val) = k.val.testBit i.val := by decide +kernel
  obtain ⟨a,b⟩ := h ⟨i,hi⟩ ⟨k,hk⟩
  change (axis i).pos.testBit (9*k) = !k.testBit i at a
  change (axis i).neg.testBit (9*k) = k.testBit i at b
  cases z : k.testBit i <;> simp only [At,a,b,signAt,z] <;> decide

end Packed

end Spin
end Mettapedia.Combinatorics.WitnessRigidity
