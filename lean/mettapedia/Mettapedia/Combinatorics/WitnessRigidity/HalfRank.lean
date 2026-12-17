import Mettapedia.Combinatorics.WitnessRigidity.CommonWeight

/-!
# Dimension at twice the minimum support

If order n words jointly occupy at most twice their minimum
weight, their dimension is at most n+2. At equality in dimension
at least four, every varying coordinate bisects the support.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Filtration

open Module

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  {f g : Finset ι → K} {Y y x : Finset ι} {i : ι} {b : Bool} {m r : ℕ}
  {U V : Submodule K (Finset ι → K)} {S : Finset (Finset ι)}
variable {n q t s w : ℕ}

theorem Estimate.short (e : Estimate q n s) (h : s < 2 * 2^n) : q ≤ n+1 := by
  have t := Nat.mul_le_mul_left (2^q) (show s+1 ≤ 2 * 2^n by omega)
  unfold Estimate at e
  rw [mul_add,mul_one] at t
  exact le_of_not_gt fun a => by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) a
    rw [pow_succ] at this
    omega

theorem Estimate.positive (e : Estimate q n s) (h : 0 < q) : 2^n ≤ s := by
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have a := Nat.mul_le_mul_right (2^n) p
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^q by positivity)
  unfold Estimate at e
  linarith

theorem Estimate.one (e : Estimate q n s) (h : s ≤ 2^n) : q ≤ 1 := by
  by_contra! no
  have a := Nat.mul_le_mul_right (2^n)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ q by omega))
  have b := Nat.mul_le_mul_left (2^q) h
  have p : 0 < 2^n := by positivity
  unfold Estimate at e
  linarith

theorem Estimate.bisect (e : Estimate q n s) (v : Estimate t (n+1) w)
    (size : s + w ≤ 2^(n+2)) (dim : n+3 ≤ q+t) (many : 3 < q+t) (pos : 0 < s) : 2^(n+1) ≤ s := by
  by_contra! h
  rw [pow_succ,mul_comm] at h
  have u := e.short h
  unfold Estimate at v
  have p := Nat.mul_le_mul_left (2^t) size
  rw [show 2^(n+2) = 2*2^(n+1) by ring,mul_add] at p
  have cap : 2^t * s ≤ 2*2^(n+1) := by omega
  by_cases z : q = 0
  · have a := Nat.pow_lt_pow_right (by decide : 1 < 2) (show n+2 < t by omega)
    rw [pow_succ] at a
    have b := Nat.mul_le_mul_left (2^t) (show 1 ≤ s from pos)
    rw [mul_one] at b
    omega
  have a := (Nat.mul_le_mul_left (2^t) (e.positive (by omega))).trans cap
  rw [← pow_add,pow_succ] at a
  by_cases b : t ≤ 2
  · have t' : t = 2 := by omega
    rw [t',pow_succ] at cap
    have := e.one (by omega)
    omega
  have a' := Nat.pow_lt_pow_right (by decide : 1 < 2) (show n+2 < t+n by omega)
  rw [pow_succ,pow_succ] at a'
  omega

theorem Carries.half (h : Carries S V) (ord : V ≤ vanishing ι K (n+1))
    (size : S.card ≤ 2^(n+2)) (dim : n+3 ≤ finrank K V) (many : 3 < finrank K V)
    (lt : ∀ b, S.filter (onSide i b) ⊂ S) (b : Bool) :
    (S.filter (onSide i b)).card = 2^(n+1) := by
  have large (b : Bool) : 2^(n+1) ≤ (S.filter (onSide i b)).card := by
    have a := (h.branch i b).generalized (lower ord i b)
    have c := (h.opposite i b).generalized (inf_le_left.trans ord)
    exact a.bisect c (by rwa [sides]) (by rwa [rank_nullity]) (by rwa [rank_nullity])
      (by have := card_lt_card (lt (!b)); have := sides S i b; omega)
  have := large b
  have := large (!b)
  have := sides S i b
  rw [show 2^(n+2) = 2^(n+1)*2 by ring] at size
  omega

theorem Carries.twice (h : Carries S V) (ord : V ≤ vanishing ι K n)
    (size : S.card ≤ 2^(n+1)) : finrank K V ≤ n+2 := by
  induction n generalizing S V with
  | zero => exact h.rank.trans size
  | succ n ih =>
    by_contra! no
    obtain ⟨i,lt⟩ := separates (S := S) (by have := h.rank; omega)
    have eq := h.half ord size (by omega) (by omega) lt
    have a := ih (h.branch i false) (lower ord i false) (eq false).le
    have b := ((h.opposite i false).generalized (inf_le_left.trans ord)).one (eq _).le
    have := rank_nullity V (cut K i false)
    omega

/-- With the maximum dimension (at least four), each side is
itself the exact support of a minimum word of V. -/
theorem Carries.half_word (h : Carries S V) (ord : V ≤ vanishing ι K (n+1))
    (size : S.card ≤ 2^(n+2)) (dim : n+3 ≤ finrank K V) (many : 3 < finrank K V)
    (lt : ∀ b, S.filter (onSide i b) ⊂ S) (b : Bool) :
    ∃ u ∈ V, ∀ x, u x ≠ 0 ↔ x ∈ S.filter (onSide i b) := by
  classical
  have eq := h.half ord size dim many lt
  have a := (h.branch i (!b)).twice (lower ord i (!b)) (eq _).le
  have d := rank_nullity V (cut K i (!b))
  have pos : 0 < finrank K (V ⊓ LinearMap.ker (cut K i (!b)) : Submodule K (Finset ι → K)) :=
    by omega
  obtain ⟨u,hu,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.finrank_eq_zero.mpr pos.ne')
  have sub : (univ.filter fun x => u x ≠ 0) ⊆ S.filter (onSide i b) := by
    have hc := h.opposite i (!b)
    rw [Bool.not_not] at hc
    exact fun x hx => hc u hu x (mem_filter.mp hx).2
  have ex : ∃ x, u x ≠ 0 := by
    by_contra! no
    exact nz (funext no)
  have e := eq_of_subset_of_card_le sub ((eq b).le.trans
    (Vanishes.minimum (m := n+1) (ord hu.1) (weight_pos.mpr ex)))
  exact ⟨u,hu.1,fun x => by rw [← e]; simp⟩

end Filtration

end Mettapedia.Combinatorics.WitnessRigidity
