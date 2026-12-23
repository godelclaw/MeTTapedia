import Mettapedia.Combinatorics.WitnessRigidity.ControllerValue

/-!
# A phase-sensitive law for meeting the optimal deadline

For a clock of period p and r internal states per phase, a fastest
blind countdown exists exactly when 2^m is at most p*r plus the
product of the lowest nonzero bit of p and the highest bit of r.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
open Finset Controller Controller.Clock Function

variable {M : Type*} {m n p r : ℕ} (f : M → M) (act : M → Fin m)
  {x : M} {s : Finset (Fin m)}

theorem steps_needed (h : run f act univ s x n = ∅) : value s ≤ n := by
  induction n generalizing s x with
  | zero => rw [run] at h; simp [h]
  | succ n ih =>
    rw [run] at h
    have le := ih h
    by_cases ne : s.Nonempty
    · by_cases eq : act x = s.min' ne
      · rw [eq] at le
        rw [← value_drop ne]
        exact Nat.succ_le_succ le
      exact ((value_mono (wrong_action ne eq)).trans le).trans (Nat.le_succ _)
    simp [not_nonempty_iff_eq_empty.mp ne,value]

theorem fastest (eq : value s = n) (x : M) :
    run f act univ s x n = ∅ ↔ ∀ i < n, (act (f^[i] x)).val = orderTwo (n-i) := by
  induction n generalizing s x with
  | zero => simp [run,value_zero.mp eq]
  | succ n ih =>
    have ne : s.Nonempty := nonempty_iff_ne_empty.mpr fun e => by simp [e,value] at eq
    have val := value_drop ne
    have head : orderTwo (n+1) = (s.min' ne).val := eq ▸ value_order ne
    have tail := ih (s := advance univ s (s.min' ne)) (by omega) (f x)
    rw [run]
    constructor
    · intro ok
      have right : act x = s.min' ne := by
        by_contra bad
        have := (value_mono (wrong_action ne bad)).trans (steps_needed f act ok)
        omega
      rw [right] at ok
      rintro (_|i) lt
      · simpa [right] using head.symm
      simpa only [iterate_succ_apply,Nat.succ_sub_succ_eq_sub] using
        (tail.mp ok i (Nat.lt_of_succ_lt_succ lt))
    · intro word
      have right : act x = s.min' ne := Fin.ext (by simpa [head] using word 0 (Nat.zero_lt_succ n))
      rw [right]
      apply tail.mpr
      intro i lt
      simpa only [iterate_succ_apply,Nat.succ_sub_succ_eq_sub] using word (i+1) (Nat.succ_lt_succ lt)

def timed (K : Clock p r (Fin m)) (n : ℕ) :=
  run K.next K.out univ univ K.start n = ∅

theorem at_value (hm : 0 < m) (hp : 0 < p) (hr : 0 < r) (full : value s = n) :
    (∃ K : Clock p r (Fin m), run K.next K.out univ s K.start n = ∅) ↔
      n < p*r + low p * high r := by
  have limit := value_mono (subset_univ s)
  have := value_full m
  constructor
  · rintro ⟨K,h⟩
    let B : Clock p r ℕ := ⟨K.start,K.phase,K.next,K.tick,fun x => (K.out x).val⟩
    have eq : ∀ i < n, B.emit i = orderTwo (n-i) :=
      (fastest K.next K.out full _).mp h
    exact (ruler hp hr _).mp ⟨B,eq⟩
  · intro le
    obtain ⟨B,h⟩ := (ruler hp hr n).mpr le
    let cut (i : ℕ) : Fin m := ⟨i % m,Nat.mod_lt _ hm⟩
    let K : Clock p r (Fin m) := ⟨B.start,B.phase,B.next,B.tick,fun x => cut (B.out x)⟩
    refine ⟨K,(fastest K.next K.out full _).mpr ?_⟩
    intro i lt
    change B.emit i % m = _
    rw [h _ lt]
    have small : orderTwo (n-i) < m :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        ((low_le (show 0 < n-i by omega)).trans_lt (by omega))
    exact Nat.mod_eq_of_lt small

theorem deadline (hm : 0 < m) (hp : 0 < p) (hr : 0 < r) :
    (∃ K : Clock p r (Fin m), timed K (2^m-1)) ↔ 2^m ≤ p*r + low p * high r := by
  have full : value (univ : Finset (Fin m)) = 2^m-1 := by have := value_full m; omega
  unfold timed
  rw [at_value hm hp hr full]
  have := Nat.two_pow_pos m
  omega

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
