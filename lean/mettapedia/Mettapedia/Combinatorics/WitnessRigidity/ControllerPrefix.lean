import Mettapedia.Combinatorics.WitnessRigidity.ControllerDeadline

/-!
# Blind control as ordinary play and the cost of a prefix
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
open Finset Controller Controller.Clock Function

variable {M : Type*} {m n p r : ℕ} (f : M → M) (act : M → Fin m)
  {x : M} {s : Finset (Fin m)}

theorem blind (s : Finset (Fin m)) (x : M) (n : ℕ) :
    clears (fun _ => ()) ⟨act,fun y _ => f y⟩ s x n ↔ run f act univ s x n = ∅ := by
  induction n generalizing s x with
  | zero => rw [clears_zero,run]
  | succ n ih =>
    rw [clears_succ,run]
    simp [fibre,ih]

theorem prefix_value (eq : value s = n) {k : ℕ} (le : k ≤ n)
    (word : ∀ i < k, (act (f^[i] x)).val = orderTwo (n-i)) :
    value (run f act univ s x k) + k = n := by
  induction k with
  | zero => simpa [run]
  | succ k ih =>
    have prev := ih (by omega) (fun i lt => word i (by omega))
    let t := run f act univ s x k
    have e : value t = n-k := by unfold t; omega
    have ne : t.Nonempty := nonempty_iff_ne_empty.mpr fun h => by
      have zero := value_zero.mpr h
      omega
    have right : act (f^[k] x) = t.min' ne := Fin.ext (by
      rw [word k (by omega),← e,value_order ne])
    rw [run_last,right]
    have := value_drop ne
    change value (advance univ t (t.min' ne)) + _ = n
    omega

theorem pad_zero {k : ℕ} (le : k ≤ n)
    (zeros : ∀ i, k ≤ i → i < n → (act (f^[i] x)).val = 0) :
    run f act univ s x n ⊆ run f act univ s x k := by
  induction n,le using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j hj ih =>
    rw [run_last]
    apply Subset.trans _ (ih (fun i hi lt => zeros i hi (by omega)))
    have := zeros j hj (by omega)
    intro y hy
    obtain ⟨_,i,hi,⟨_,rfl⟩ | ⟨lt,_⟩ | ⟨_,lt⟩⟩ := mem_advance.mp hy
    · exact hi
    · omega
    · omega

theorem clock_lower (hm : 0 < m) (K : Clock p r (Fin m)) (ok : timed K n) :
    2^(m-1) ≤ p*r := by
  have ne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  simpa using cell_bound K.next K.out ne (m := K.start) ⟨n,ok⟩

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
