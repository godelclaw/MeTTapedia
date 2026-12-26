import Mettapedia.Combinatorics.WitnessRigidity.PowerElementaryCoeff

/-!
# Attainable degrees of each local shape

On a nonempty interval, a high word has degree between max(r,2)
and r plus the length. Every intermediate degree occurs.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
open Finset PrefixRank
open scoped Classical

variable {n m q k r : ℕ}

def Shape (r : ℕ) (e : Fin n → ℕ) (b : Bool) : Prop :=
  if b then High r e else Plain e

def Feasible (n r : ℕ) (b : Bool) (d : ℕ) : Prop :=
  if b then max r 2 ≤ d ∧ d ≤ n+r else d ≤ n

theorem plain_degree {e : Fin n → ℕ} (p : Plain e) : mass e ≤ n := by
  simpa [mass] using (sum_le_sum (s := univ) (g := fun _ => 1) (fun i _ => p i))

theorem high_degree {e : Fin n → ℕ} (h : High r e) :
    max r 2 ≤ mass e ∧ mass e ≤ n+r := by
  obtain ⟨j,hj,big⟩ := h
  have lm : e j ≤ mass e := single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (mem_univ j)
  constructor
  · have := hj.1
    omega
  · calc
      mass e ≤ ∑ i, ((1 : ℕ) + if i = j then r else 0) := by
        apply sum_le_sum
        intro i _
        by_cases he : i = j
        · rw [ite_eq_left he, add_comm]
          exact hj.bound i
        · rw [ite_eq_right he]
          exact hj.2 i he
      _ = n+r := by simp [sum_add_distrib]

theorem Shape.feasible {e : Fin n → ℕ} {b : Bool} (h : Shape r e b) :
    Feasible n r b (mass e) := by
  cases b
  · exact plain_degree h
  · exact high_degree h

theorem Shape.bound {e : Fin n → ℕ} {b : Bool} (h : Shape r e b) (i : Fin n) :
    e i ≤ r+1 := by
  cases b
  · have := (show Plain e from h) i
    omega
  · obtain ⟨j,hj,_⟩ := (show High r e from h)
    exact hj.bound i

theorem plain_word (d : ℕ) (hd : d ≤ n) :
    ∃ e : Fin n → ℕ, Plain e ∧ mass e = d := by
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq (show d ≤ #(univ : Finset (Fin n)) by simpa)
  refine ⟨fun i => if i ∈ S then 1 else 0,fun i => ?_,by simp [mass,hs]⟩
  by_cases hi : i ∈ S <;> simp [hi]

theorem high_word (hn : 0 < n) (hr : 0 < r) (d : ℕ)
    (hd : max r 2 ≤ d ∧ d ≤ n+r) :
    ∃ e : Fin n → ℕ, High r e ∧ mass e = d := by
  have le : d-r ≤ #(univ : Finset (Fin n)) := by simp; omega
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq le
  have hj : ∃ j : Fin n, 1 < mark r j S j := by
    by_cases h : d = r
    · let j : Fin n := ⟨0,hn⟩
      exact ⟨j,by rw [mark_apply,ite_eq_left rfl]; omega⟩
    · obtain ⟨j,hj⟩ := card_pos.mp (show 0 < S.card by omega)
      exact ⟨j,by rw [mark_apply,ite_eq_left rfl,ite_eq_left hj]; omega⟩
  obtain ⟨j,hj⟩ := hj
  exact ⟨mark r j S,⟨j,fits_mark _ _,hj⟩,by rw [mass_mark]; omega⟩

theorem realizable (hn : 0 < n) (hr : 0 < r) {b : Bool} {d : ℕ}
    (h : Feasible n r b d) :
    ∃ x : Word (Powers (r+1)) n, Shape r (exponent x) b ∧ mass (exponent x) = d := by
  have he : ∃ e : Fin n → ℕ, Shape r e b ∧ mass e = d := by
    cases b
    · exact plain_word d h
    · exact high_word hn hr d h
  obtain ⟨e,he,me⟩ := he
  exact ⟨fun i => ⟨e i,Nat.lt_succ_of_le (he.bound i)⟩,he,me⟩

end Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
