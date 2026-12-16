import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.SplitIfs

/-!
# Why one intermediate row stops working at width six

Keep the registration of the strip. A length-five alternating run on one
rim forces a repeated colour two positions apart on the other rim. The
five positions can avoid the first fan root precisely from width six on.
The second fan can violate the repetition regardless of its root.
At width n at least n - 4 intermediate rows are necessary in the worst case.
-/
namespace FourColor.FiveRingReturn.Wide

abbrev Paint := Nat → Fin 4

/-- Only indices below n are read. The last edge goes back to index zero. -/
def Rim (n : Nat) (a : Paint) : Prop :=
  (∀ i, i + 1 < n → a i ≠ a (i + 1)) ∧ a (n - 1) ≠ a 0

def FanRim (n r : Nat) (a : Paint) : Prop :=
  Rim n a ∧ r < n ∧ ∀ i, i < n → i ≠ r → a r ≠ a i

def Step (n : Nat) (a b : Paint) : Prop :=
  Rim n a ∧ Rim n b ∧ ∀ i, i < n → b i ≠ a i ∧ b i ≠ a ((i + 1) % n)

private theorem repeat_two {x y u v w : Fin 4}
    (d : x ≠ y) (a : u ≠ x ∧ u ≠ y) (b : v ≠ x ∧ v ≠ y)
    (c : w ≠ x ∧ w ≠ y) (e : u ≠ v) (f : v ≠ w) : u = w := by
  omega

/-- The two triangles facing the next vertex already preclude two colours. -/
theorem propagate {n i : Nat} {a b : Paint} (s : Step n a b) (hi : i + 3 < n)
    (p : a i = a (i + 2)) (q : a (i + 1) = a (i + 3)) : b i = b (i + 2) := by
  have u := s.2.2 i (by omega)
  have v := s.2.2 (i + 1) (by omega)
  have w := s.2.2 (i + 2) (by omega)
  rw [Nat.mod_eq_of_lt (by omega : i + 1 < n)] at u
  rw [Nat.mod_eq_of_lt (by omega : i + 2 < n), ← p] at v
  rw [Nat.mod_eq_of_lt hi, ← p, ← q] at w
  exact repeat_two (s.1.1 i (by omega)) u v.symm w
    (s.2.1.1 i (by omega)) (s.2.1.1 (i + 1) (by omega))

/-- A chain of bands sharing every intermediate word, in fixed registration. -/
inductive Across (n : Nat) : Nat → Paint → Paint → Prop where
  | start (a : Paint) : Across n 0 a a
  | add {t a m b} : Across n t a m → Step n m b → Across n (t + 1) a b

/-- Each band can shorten a forced alternating interval by at most one. -/
theorem carries {n t : Nat} {a b : Paint} (path : Across n t a b)
    (alt : ∀ i, 1 ≤ i → i + 2 < n → a i = a (i + 2)) :
    ∀ i, 1 ≤ i → i + 2 + t < n → b i = b (i + 2) := by
  induction path with
  | start => exact alt
  | @add t a m b prev step ih =>
    intro i hi fit
    exact propagate step (by omega) (ih alt i hi (by omega))
      (ih alt (i + 1) (by omega) (by omega))

def alternating (i : Nat) : Fin 4 :=
  if i = 0 then 0 else if i % 2 = 0 then 1 else 2

def broken (n r i : Nat) : Fin 4 :=
  if i = r then 0 else if i = 3 then 3
  else if (if i < 3 then i else n - i) % 2 = 0 then 1 else 2

theorem near {n : Nat} (h : 5 ≤ n) : FanRim n 0 alternating := by
  refine ⟨⟨?_,?_⟩,by omega,?_⟩
  · intro i hi
    unfold alternating
    split_ifs <;> first | contradiction | omega
  · unfold alternating
    split_ifs <;> omega
  · intro i hi ne
    unfold alternating
    split_ifs <;> omega

theorem far {n r : Nat} (h : 5 ≤ n) (hr : r < n) :
    FanRim n r (broken n r) ∧ broken n r 1 ≠ broken n r 3 := by
  refine ⟨⟨⟨?_,?_⟩,hr,?_⟩,?_⟩
  · intro i hi
    unfold broken
    split_ifs <;> omega
  · unfold broken
    split_ifs <;> omega
  · intro i hi ne
    unfold broken
    split_ifs <;> omega
  · unfold broken
    split_ifs <;> omega

/-- Independent global palette changes on the two disks cannot restore the strip.
The obstruction concerns arbitrary input colours of the two fan caps. -/
theorem obstruct {n : Nat} (h : 5 ≤ n) :
    ∃ a, FanRim n 0 a ∧ ∀ r, r < n → ∃ b, FanRim n r b ∧
      ∀ (p q : Equiv.Perm (Fin 4)) (t : Nat),
        Across n t (p ∘ a) (q ∘ b) → n ≤ t + 3 := by
  refine ⟨alternating,near h,?_⟩
  intro r hr
  obtain ⟨valid,ne⟩ := far h hr
  refine ⟨broken n r,valid,?_⟩
  intro p q t path
  apply Nat.le_of_not_gt
  intro ht
  apply ne
  apply q.injective
  apply carries path _ 1 (by omega) (by omega)
  intro i hi _
  apply congrArg p
  unfold alternating
  split_ifs <;> first | contradiction | omega

theorem one_row_fails {n : Nat} (h : 6 ≤ n) :
    ∃ a, FanRim n 0 a ∧ ∀ r, r < n → ∃ b, FanRim n r b ∧
      ∀ p q : Equiv.Perm (Fin 4), ¬ ∃ m, Step n (p ∘ a) m ∧ Step n m (q ∘ b) := by
  obtain ⟨a, ha, bad⟩ := obstruct (n := n) (by omega)
  refine ⟨a, ha, ?_⟩
  intro r hr
  obtain ⟨b, hb, fail⟩ := bad r hr
  refine ⟨b, hb, ?_⟩
  rintro p q ⟨m, u, v⟩
  have bound := fail p q 2 (.add (.add (.start _) u) v)
  omega

end FourColor.FiveRingReturn.Wide
