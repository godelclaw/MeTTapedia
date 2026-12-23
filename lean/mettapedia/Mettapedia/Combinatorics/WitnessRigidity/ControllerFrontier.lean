import Mettapedia.Combinatorics.WitnessRigidity.ControllerPause

/-!
# An exact time and memory law with a cyclic clock

N is the initial binary value, b the time budget, and p*r the number
of phase and memory pairs. If the fastest word does not fit in the
table, P is a return period and Q is the part of it spent on progress.
The excess P − Q can always be concentrated in a single pause.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
open Finset Controller Controller.Clock

variable {m p r N b : ℕ} {s : Finset (Fin m)}

def feasible (p r N b : ℕ) : Prop :=
  N ≤ b ∧ (N ≤ p*r ∨ ∃ P Q : ℕ, 0 < Q ∧ Q ≤ P ∧ P ≤ p*r ∧ p ∣ P ∧
    N + (P-Q) ≤ b ∧ N + (P-Q) < p*r + low Q)

theorem frontier (hm : 0 < m) (hp : 0 < p) (hr : 0 < r) (val : value s = N) :
    (∃ (K : Clock p r (Fin m)) (n : ℕ), n ≤ b ∧ run K.next K.out univ s K.start n = ∅) ↔
      feasible p r N b := by
  classical
  constructor
  · rintro ⟨K,n,le,ok⟩
    have ends : ∃ t, run K.next K.out univ s K.start t = ∅ := ⟨n,ok⟩
    have done := Nat.find_spec ends
    have min := Nat.find_min' ends ok
    have need := steps_needed K.next K.out done
    refine ⟨by omega,?_⟩
    by_cases small : N ≤ p*r
    · exact .inl small
    obtain ⟨P,pos,fits,div,same⟩ := K.repeats
    obtain ⟨Q,hq,sub,delay,room⟩ := cut K (by omega) pos fits same
      (fun i lt => nonempty_iff_ne_empty.mpr (Nat.find_min ends lt)) done
    exact .inr ⟨P,Q,hq,sub,fits,div,by omega,by omega⟩
  · rintro ⟨cost,possible⟩
    by_cases small : N ≤ p*r
    · have extra : 0 < low p * high r := Nat.mul_pos (low_pos _) (Nat.two_pow_pos _)
      obtain ⟨K,ok⟩ := (at_value hm hp hr val).mpr (by omega)
      exact ⟨K,N,cost,ok⟩
    obtain ⟨P,Q,hq,sub,fits,div,delay,room⟩ := possible.resolve_left small
    obtain ⟨K,ok⟩ := pause hm val (by omega) hq sub fits div room
    exact ⟨K,_,delay,ok⟩

theorem timed_iff (hm : 0 < m) (hp : 0 < p) (hr : 0 < r) :
    (∃ (K : Clock p r (Fin m)) (n : ℕ), n ≤ b ∧ timed K n) ↔
      feasible p r (2^m-1) b :=
  frontier hm hp hr (by have := value_full m; omega)

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
