import MettapediaFourColor.LocalThread

/-!
# The exact obstruction to restoring a straight row
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The two sides have the same colours `x 0, …, x n`. The middle
starts at `a`, then takes one new site for each consecutive pair. -/
def Row (x : ℕ → Ink) (a : Ink) (n : ℕ) (p : ℕ → Ink) :=
  p 0 = a ∧ ∀ i < n, p (i + 1) ≠ p i ∧ p (i + 1) ≠ x i ∧ p (i + 1) ≠ x (i + 1)

def Proper (x : ℕ → Ink) (a : Ink) (n : ℕ) :=
  a ≠ x 0 ∧ ∀ i < n, x i ≠ x (i + 1)

/-- The initial edge difference occurs again on the side. -/
def Repeat (x : ℕ → Ink) (a : Ink) (n : ℕ) :=
  ∃ i < n, x i + x (i + 1) = a + x 0

variable {x : ℕ → Ink} {a b : Ink} {n : ℕ} {p : ℕ → Ink}

theorem extend (s : Row x a n p) (z : Ink)
    (u : z ≠ p n) (v : z ≠ x n) (w : z ≠ x (n + 1)) :
    ∃ q, Row x a (n + 1) q ∧ q (n + 1) = z := by
  let q := fun i => if i = n + 1 then z else p i
  have h (i) (l : i ≤ n) : q i = p i := by simp [q,show i ≠ n + 1 by omega]
  have last : q (n + 1) = z := by simp [q]
  refine ⟨q,⟨(h 0 (Nat.zero_le n)).trans s.1,?_⟩,last⟩
  intro i l
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|e
  · rw [last,h i le_rfl]
    exact ⟨u,v,w⟩
  rw [h _ e,h _ e.le]
  exact s.2 i e

theorem Row.drop (r : Row x a (n + 1) p) : Row x a n p :=
  ⟨r.1,fun i l => r.2 i (by omega)⟩

theorem Proper.drop (r : Proper x a (n + 1)) : Proper x a n :=
  ⟨r.1,fun i l => r.2 i (by omega)⟩

theorem forced (ok : Proper x a n) (r : Row x a n p) (h : ¬Repeat x a n) :
    p n + x n = a + x 0 := by
  induction n with
  | zero => rw [r.1]
  | succ n ih =>
    have prev := ih ok.drop r.drop (fun ⟨i,l,e⟩ => h ⟨i,by omega,e⟩)
    have diff : x n + x (n + 1) ≠ p n + x n :=
      fun w => h ⟨n,by omega,w.trans prev⟩
    have ne : p n ≠ x n := by
      intro eq
      exact ok.1 ((ink_zero _ _).mp (prev.symm.trans ((ink_zero _ _).mpr eq)))
    obtain ⟨j,k,l⟩ := r.2 n (by omega)
    rw [← prev]
    exact (show ∀ s t u v : Ink, s ≠ t → t ≠ u → t + u ≠ s + t →
      v ≠ s → v ≠ t → v ≠ u → v + u = s + t by decide +kernel)
      _ _ _ _ ne (ok.2 n (by omega)) diff j k l

/-- A second possibility survives every subsequent site. Without
a repeated difference the final colour is forced. -/
theorem fill_iff (ok : Proper x a n) :
    (∃ p, Row x a n p ∧ p n ≠ b) ↔ Repeat x a n ∨ b + x n ≠ a + x 0 := by
  constructor
  · rintro ⟨p,r,u⟩
    by_cases h : Repeat x a n
    · exact .inl h
    exact .inr fun eq => u (add_right_cancel ((forced ok r h).trans eq.symm))
  induction n generalizing b with
  | zero =>
    rintro (⟨i,l,_⟩ | h)
    · omega
    exact ⟨fun _ => a,⟨rfl,by intro i e; omega⟩,fun eq => h (congrArg (· + x 0) eq.symm)⟩
  | succ n ih =>
    intro free
    by_cases prev : Repeat x a n
    · obtain ⟨z,u,v,w⟩ := (show ∀ s t q : Ink, ∃ z : Ink, z ≠ s ∧ z ≠ t ∧ z ≠ q
        by decide +kernel) (x n) (x (n + 1)) b
      obtain ⟨p,r,e⟩ := ih ok.drop (b := z) (.inl prev)
      obtain ⟨q,t,h⟩ := extend r z e.symm u v
      exact ⟨q,t,by rw [h]; exact w⟩
    have nz : x n + x n ≠ a + x 0 := fun h =>
      ok.1 ((ink_zero _ _).mp (h.symm.trans (ink_twice _)))
    obtain ⟨p,r,_⟩ := ih ok.drop (.inr nz)
    have atEnd := forced ok.drop r prev
    have free' : x n + x (n + 1) = p n + x n ∨ b + x (n + 1) ≠ p n + x n := by
      rw [atEnd]
      rcases free with ⟨i,l,e⟩|u
      · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|k
        · exact .inl e
        exact (prev ⟨i,k,e⟩).elim
      exact .inr u
    obtain ⟨z,u,v,w,d⟩ := (show ∀ s t j f : Ink, t ≠ j →
      (t+j = s+t ∨ f+j ≠ s+t) → ∃ z : Ink, z ≠ s ∧ z ≠ t ∧ z ≠ j ∧ z ≠ f
      by decide +kernel) _ _ _ _ (ok.2 n (by omega)) free'
    obtain ⟨q,t,h⟩ := extend r z u v w
    exact ⟨q,t,by rw [h]; exact d⟩

end
end FourColor.Augment.Local.Straight
