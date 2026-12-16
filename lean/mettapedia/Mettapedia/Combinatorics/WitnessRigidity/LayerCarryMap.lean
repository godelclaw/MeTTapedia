import Mettapedia.Combinatorics.WitnessRigidity.LayerAdding

/-!
# A surjective projection to the compressed grid

Maintain a count r of capacity p−1 and read a new group of p bits
of sum t. Keep (r+t) mod p and output the high digit as one heavier
bit. Reuse the same count in the next group. This avoids any
averaging on the way back from grid polynomials.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LayerClosure

variable {K : Type*} [Field K] {p a b n w : ℕ}

theorem Factor.cross {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (A : Table K X) (B : Table K Y) (C : Table K Z) :
    Factor ((A ×ᵂ B) ×ᵂ C) ((A ×ᵂ C) ×ᵂ B) :=
  (assoc A B C).trans (((refl A).prod (comm B C)).trans (unassoc A C B))

theorem Factor.digit (K : Type*) [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (w : ℕ) (e : n = p-1 + p*b) :
    Factor (interval K w n) (interval K w (p-1) ×ᵂ interval K (w*p) b) := by
  apply reindex (digits hp.out.pos e)
  · intro j
    change w * (j.val%p) + w*p*(j.val/p) = w*j.val
    rw [Nat.mul_assoc,← Nat.mul_add,Nat.mod_add_div]
  intro j t
  exact (Observation.lucas p j.val t.val).symm

theorem Factor.carry (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ) :
    Factor (interval K w (p-1) ×ᵂ cube K w p)
      (interval K w (p-1) ×ᵂ cube K (w*p) 1) := by
  have a := (refl (interval K w (p-1))).prod (cube_count K w p)
  exact (a.trans (interval_sum K w (p-1) p)).trans
    ((digit K p w (b := 1) (by rw [Nat.mul_one])).trans
      ((refl _).prod (one_count K _)))

theorem Factor.reweight_empty (K : Type*) [Field K] (w v : ℕ) :
    Factor (cube K w 0) (cube K v 0) := by
  apply reindex (Equiv.refl _)
  · intro x
    rw [Subsingleton.elim x ∅]
    simp [cube,boolean]
  exact fun _ _ => rfl

theorem Factor.carry_run (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (w m : ℕ) :
    Factor (interval K w (p-1) ×ᵂ cube K w (p*m))
      (interval K w (p-1) ×ᵂ cube K (w*p) m) := by
  induction m with
  | zero =>
    rw [Nat.mul_zero]
    exact (refl _).prod (reweight_empty _ _ _)
  | succ m ih =>
    rw [Nat.mul_succ]
    have split := (refl (interval K w (p-1))).prod (split_cube K w (a := p*m) (b := p) rfl)
    have first := (split.trans (unassoc _ _ _)).trans (ih.prod (refl (cube K w p)))
    have last := (first.trans (cross _ _ _)).trans ((carry K p w).prod (refl _))
    exact ((last.trans (cross _ _ _)).trans (assoc _ _ _)).trans
      ((refl _).prod (join_cube _ _ _ _))

theorem Factor.carry_low (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (w b m : ℕ) (e : n = p-1+b+p*m) :
    Factor (cube K w n) ((interval K w (p-1) ×ᵂ interval K w b) ×ᵂ cube K (w*p) m) := by
  have split := split_cube K w (show n = (p-1+p*m)+b by omega)
  have counts := (split_cube K w (show p-1+p*m = (p-1)+p*m from rfl)).trans
    ((cube_count K w (p-1)).prod (refl _))
  exact (split.trans ((counts.trans (carry_run K p w m)).prod (cube_count K w b))).trans
    (cross _ _ _)

theorem Grid.low_factor (K : Type*) [Field K] (p w n : ℕ) :
    Factor (cube K w n) ((low p w n).table K) :=
  (Factor.split_cube K w (show n = min n (p-1) + (n-(p-1)) by omega)).trans
    ((cube_count K w _).prod (cube_count K w _))

theorem Grid.factor (K : Type*) [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (w n : ℕ) : Factor (cube K w n) ((compress p w n).table K) := by
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    rw [compress]
    by_cases h : 1 < p ∧ p-1+p ≤ n
    · rw [dite_eq_left h]
      have a := Factor.carry_low K p w ((n+1)%p) (high p n) (decomposition hp.out.pos h.2)
      have e : low p w (p-1+(n+1)%p) = pair (slot w (p-1)) (slot w ((n+1)%p)) := by
        rw [low,min_eq_right (by omega),Nat.add_sub_cancel_left]
      rw [e]
      exact a.trans ((Factor.refl _).prod (ih _ (high_lt h.1 h.2) _))
    rw [dite_eq_right h]
    exact low_factor _ _ _ _

theorem Grid.realized (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {j : ℕ} (hj : j ≤ n) : ∃ x, (box K p n).wt x = j := by
  obtain ⟨π,_,_,w,_⟩ := factor K p 1 n
  obtain ⟨x,_,e⟩ := exists_subset_card_eq
    (show j ≤ (univ : Finset (Fin n)).card by simpa using hj)
  exact ⟨π x,(w x).trans ((one_mul _).trans e)⟩

end LayerClosure

end Mettapedia.Combinatorics.WitnessRigidity
