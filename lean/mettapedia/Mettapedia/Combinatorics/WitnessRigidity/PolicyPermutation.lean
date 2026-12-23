import Mettapedia.Combinatorics.WitnessRigidity.PolicyStar
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Factorial loss from dropping the association of outcomes with prices

Every permutation of distinct prices has the same scalar test behavior.
Their joint test behaviors form an antichain, already at one move.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Policy.Star
open Equiv Finset

variable {m n : ℕ}

def price (e : Perm (Fin m)) (i : Fin m) := (e i).val

theorem scalar_shared (e f : Perm (Fin m)) :
    Monitor.bounds (monitor (scalar (price e))) {none}
      (monitor (scalar (price f))) {none} (n+1) := by
  apply (at_one ..).mpr
  refine ⟨le_rfl,fun i => ⟨e.symm (f i),?_⟩⟩
  change (f i).val ≤ (e (e.symm (f i))).val
  simp

theorem distinct (e f : Perm (Fin m)) :
    Monitor.bounds (monitor (joint (price e))) {none}
      (monitor (joint (price f))) {none} (n+1) ↔ e = f := by
  rw [joint_iff]
  refine ⟨fun le => ?_,by rintro rfl; exact fun _ => le_rfl⟩
  ext i
  by_contra diff
  have ne : price f i ≠ price e i := by
    intro eq
    exact diff (by simpa [price] using eq.symm)
  have lt : ∑ i, price f i < ∑ i, price e i :=
    sum_lt_sum (fun j _ => le j) ⟨i,mem_univ _,lt_of_le_of_ne (le i) ne⟩
  have total (g : Perm (Fin m)) : ∑ i, price g i = ∑ i : Fin m, i.val :=
    Fintype.sum_equiv g _ _ (fun _ => rfl)
  rw [total,total] at lt
  exact lt_irrefl _ lt

theorem alphabet {C : Type*} [Fintype C] (encode : Perm (Fin m) → C)
    (faithful : ∀ e f, encode e = encode f →
      Monitor.bounds (monitor (joint (price e))) {none}
        (monitor (joint (price f))) {none} (n+1)) :
    Nat.factorial m ≤ Fintype.card C := by
  have inj : Function.Injective encode := fun {e f} eq => (distinct ..).mp (faithful e f eq)
  simpa [Fintype.card_perm] using Fintype.card_le_of_injective encode inj

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Policy.Star
