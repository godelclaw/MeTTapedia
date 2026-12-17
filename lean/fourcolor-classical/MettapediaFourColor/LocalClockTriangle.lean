import MettapediaFourColor.LocalClockParity

/-! The finite check implies conservation on any returning triangle. -/
namespace FourColor.Augment.Local.Clock
open Mettapedia.GraphTheory.FourColor

theorem descend (l t : List Bool) (a : explore l.length t = true) :
    explore 0 (l ++ t) = true := by
  induction l using List.reverseRecOn generalizing t with
  | nil => exact a
  | append_singleton l c ih =>
    rw [List.length_append,List.length_singleton,explore,Bool.and_eq_true] at a
    rw [List.append_assoc,List.singleton_append]
    exact ih _ (by cases c <;> simp [a.1,a.2])

theorem even_aux (x y z : ℕ) (g : test 5 y z = (test 5 x y ^^ test 5 x z)) :
    mark y z = mark x y + mark x z := by
  simp only [mark,g]
  cases test 5 x y <;> cases test 5 x z <;> rfl

theorem triangle (l : List Bool) (len : l.length = 10) (a b c : ℕ)
    (u : a < 4) (v : b < 4) (w : c < 4) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (A : (run l a).1 = a) (B : (run l b).1 = b) (C : (run l c).1 = c) :
    mark (run l a).2 (run l b).2 +
      (mark (run l b).2 (run l c).2 + mark (run l c).2 (run l a).2) = 0 := by
  have E := descend l [] (by rw [len]; exact ten)
  rw [List.append_nil,explore] at E
  let z := fun x => (run l x).2
  have q : ∀ i j, i < j → j < 4 →
      mark (z i) (z j) = mark (z 0) (z i) + mark (z 0) (z j) := by
    intro i j ij h
    have low (n : ℕ) : n = a ∨ n = b ∨ n = c → (run l n).1 = n := by
      rintro (rfl|rfl|rfl) <;> assumption
    have alt :
        ((run l 0).1 = 0 ∧ (run l 1).1 = 1 ∧ (run l 2).1 = 2) ∨
        ((run l 0).1 = 0 ∧ (run l 1).1 = 1 ∧ (run l 3).1 = 3) ∨
        ((run l 0).1 = 0 ∧ (run l 2).1 = 2 ∧ (run l 3).1 = 3) ∨
        ((run l 1).1 = 1 ∧ (run l 2).1 = 2 ∧ (run l 3).1 = 3) := by
      have all : (a+b+c = 3 ∨ a+b+c = 4 ∨ a+b+c = 5 ∨ a+b+c = 6) := by omega
      rcases all with d|d|d|d
      · left; exact ⟨low _ (by omega),low _ (by omega),low _ (by omega)⟩
      · right; left; exact ⟨low _ (by omega),low _ (by omega),low _ (by omega)⟩
      · right; right; left; exact ⟨low _ (by omega),low _ (by omega),low _ (by omega)⟩
      right; right; right; exact ⟨low _ (by omega),low _ (by omega),low _ (by omega)⟩
    dsimp only at E
    rw [ite_eq_right (by
      rcases alt with ⟨r,s,t⟩|⟨r,s,t⟩|⟨r,s,t⟩|⟨r,s,t⟩ <;> simp only [r,s,t,ite_true] <;>
        split <;> omega)] at E
    rw [Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,beq_iff_eq] at E
    have h₀ : mark (z 0) (z 0) = 0 := by
      have a (k n : ℕ) : test k n n = false := by
        induction k generalizing n with
        | zero => rfl
        | succ k ih =>
          rw [test,min_self,max_self,ih,Bool.or_false]
          simp [marks]
          omega
      simp [mark,a]
    rcases (show i = 0 ∨ i = 1 ∧ j = 2 ∨ i = 1 ∧ j = 3 ∨ i = 2 ∧ j = 3 by omega)
      with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [h₀,zero_add]
    · exact even_aux _ _ _ E.1.1
    · exact even_aux _ _ _ E.1.2
    exact even_aux _ _ _ E.2
  have pair (i j : ℕ) (p : i < 4) (r : j < 4) (s : i ≠ j) :
      mark (z i) (z j) = mark (z 0) (z i) + mark (z 0) (z j) := by
    rcases lt_or_gt_of_ne s with h|h
    · exact q _ _ h r
    rw [mark_symm,q _ _ h p,add_comm]
  change mark (z a) (z b) + (mark (z b) (z c) + mark (z c) (z a)) = 0
  rw [pair _ _ u v ab,pair _ _ v w bc,pair _ _ w u ac.symm]
  exact (show ∀ x y z : F2, x+y+(y+z+(z+x)) = 0 by decide +kernel) _ _ _

end FourColor.Augment.Local.Clock
