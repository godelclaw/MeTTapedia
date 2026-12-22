import Mathlib.GroupTheory.Perm.Cycle.Basic
import MettapediaFourColor.LocalWeave

/-!
The geometric condition is that the two sets of rungs together form
one circuit. Going around it two sockets at a time visits every socket
of the first bank. Reversing the direction gives the same bound.
-/
namespace FourColor.Augment.Local.Rails
variable {I : Type} {P Q : Equiv.Perm I} {w u : Word I} {n m : ℕ}

def turn (P Q : Equiv.Perm I) : Equiv.Perm I := P.trans Q.symm

theorem turn_back (P Q : Equiv.Perm I) :
    Function.LeftInverse (turn Q P) (turn P Q) :=
  (turn P Q).left_inv

theorem encounter (P Q : Equiv.Perm I) (i j : I) (k : ℕ) (h : k < m)
    (e : (turn P Q)^[k] i = j) : meet m P Q i (P j) := by
  induction k generalizing m P Q i j with
  | zero =>
    cases m
    · omega
    exact .inl (congrArg P e)
  | succ k ih =>
    cases m
    · omega
    rw [meet,P.symm_apply_apply]
    right
    have r := (turn_back P Q).iterate k (turn P Q i)
    rw [Function.iterate_succ_apply] at e
    rw [e] at r
    have step := ih Q P j (turn P Q i) (Nat.lt_of_succ_lt_succ h) r
    simpa [turn] using step

theorem crosses_of_orbit (P Q : Equiv.Perm I)
    (h : ∀ i j, ∃ k < m, (turn P Q)^[k] i = j) : Crosses P Q m := by
  constructor
  · intro i r
    obtain ⟨j,rfl⟩ := P.surjective r
    obtain ⟨k,b,e⟩ := h i j
    exact encounter _ _ _ _ _ b e
  intro i r
  obtain ⟨j,rfl⟩ := Q.surjective r
  obtain ⟨k,b,e⟩ := h j i
  exact encounter _ _ _ _ _ b (by rw [← e]; exact (turn_back P Q).iterate k _)

variable [Fintype I]

structure Circuit (P Q : Equiv.Perm I) : Prop where
  cycle : (turn P Q).IsCycle
  full : ∀ i, turn P Q i ≠ i

theorem Circuit.crosses (r : Circuit P Q) : Crosses P Q (Fintype.card I) := by
  classical
  apply crosses_of_orbit
  intro i j
  let f := turn P Q
  obtain ⟨k,h⟩ := r.cycle.exists_pow_eq (r.full i) (r.full j)
  have bound : orderOf f ≤ Fintype.card I := r.cycle.orderOf.trans_le (Finset.card_le_univ _)
  refine ⟨k % orderOf f,(Nat.mod_lt _ (orderOf_pos f)).trans_le bound,?_⟩
  rw [← Equiv.Perm.coe_pow,pow_mod_orderOf]
  exact h

theorem Circuit.mix (r : Circuit P Q) (b : Balanced w) (e : Balanced u)
    (h : 4 * (Fintype.card I * (Fintype.card I + 2)) ≤ n) : Weave P Q n w u :=
  r.crosses.mix b e h

end FourColor.Augment.Local.Rails
