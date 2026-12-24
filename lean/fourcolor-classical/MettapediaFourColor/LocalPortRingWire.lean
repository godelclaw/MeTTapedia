import MettapediaFourColor.LocalPortRingNames

/-!
# Exact endpoint relation for a path of anchored vertices

The anchor name at a vertex is forbidden there. Zero is reserved
outside the path. Store zero in the *message* to say both legal
end colours can be realised, never as the colour of a vertex.
-/
namespace FourColor.Augment.Local.Port.Ring.Wire
open Mettapedia.GraphTheory.FourColor
variable {a : ℕ → Ink} {n i : ℕ} {s t u v : Ink}

def Legal (b x : Ink) : Prop := x ≠ 0 ∧ x ≠ b

instance (b x : Ink) : Decidable (Legal b x) := by unfold Legal; infer_instance

def Open (a : ℕ → Ink) (n : ℕ) (q : ℕ → Ink) : Prop :=
  (∀ i ≤ n, Legal (a i) (q i)) ∧ ∀ i < n, q i ≠ q (i+1)

def Joins (a : ℕ → Ink) (n : ℕ) (s t : Ink) : Prop :=
  ∃ q, Open a n q ∧ q 0 = s ∧ q n = t

theorem start : Joins a 0 s t ↔ Legal (a 0) s ∧ s = t := by
  constructor
  · rintro ⟨q,h,rfl,rfl⟩
    exact ⟨h.1 0 le_rfl,rfl⟩
  rintro ⟨l,rfl⟩
  exact ⟨fun _ => s,⟨fun i hi => by simpa [Nat.eq_zero_of_le_zero hi] using l,by simp⟩,rfl,rfl⟩

theorem extend : Joins a (n+1) s t ↔
    Legal (a (n+1)) t ∧ ∃ x, Joins a n s x ∧ x ≠ t := by
  constructor
  · rintro ⟨q,⟨h,k⟩,rfl,rfl⟩
    exact ⟨h _ le_rfl,q n,⟨q,⟨fun i hi => h i (by omega),
      fun i hi => k i (by omega)⟩,rfl,rfl⟩,k n (Nat.lt_succ_self n)⟩
  rintro ⟨l,x,⟨q,⟨h,k⟩,rfl,rfl⟩,ne⟩
  let r (i : ℕ) := if i ≤ n then q i else t
  refine ⟨r,⟨?_,?_⟩,by simp [r],by simp [r]⟩
  · intro i hi
    by_cases small : i ≤ n
    · simpa [r,small] using h i small
    have eq : i = n+1 := by omega
    simpa [eq,r] using l
  intro i hi
  by_cases small : i < n
  · simpa [r,small.le,small] using k i small
  have eq : i = n := by omega
  simpa [eq,r] using ne

/-- Adding the next forbidden name sends a forced colour to the
third colour, or to the free state when the names coincide. -/
def step (b p : Ink) : Ink := if p = 0 then 0 else b + p

def send (a : ℕ → Ink) (s : Ink) : ℕ → Ink
  | 0 => s
  | k+1 => step (a (k+1)) (send a s k)

def Accepts (b p x : Ink) := Legal b x ∧ (p = 0 ∨ p = x)

instance (b p x : Ink) : Decidable (Accepts b p x) := by unfold Accepts; infer_instance

theorem next : ∀ b p : Ink, b ≠ 0 →
    (step b p = 0 ∨ Legal b (step b p)) ∧
    (∀ x : Ink, Legal b x → ((p = 0 ∨ p ≠ x) ↔ (step b p = 0 ∨ step b p = x))) := by
  decide +kernel

theorem other_end : ∀ b t : Ink, ∃ x : Ink, Legal b x ∧ x ≠ t := by
  decide +kernel

theorem valid (nz : ∀ i ≤ n, a i ≠ 0) (first : Legal (a 0) s) :
    send a s n = 0 ∨ Legal (a n) (send a s n) := by
  cases n with
  | zero => exact Or.inr first
  | succ k => exact (next _ _ (nz (k+1) le_rfl)).1

theorem different {b p : Ink} (ok : p = 0 ∨ Legal b p) :
    (∃ x, Accepts b p x ∧ x ≠ t) ↔ p = 0 ∨ p ≠ t := by
  constructor
  · rintro ⟨x,⟨_,free|rfl⟩,ne⟩
    · exact .inl free
    exact .inr ne
  rintro (free|ne)
  · obtain ⟨x,l,d⟩ := other_end b t
    exact ⟨x,⟨l,.inl free⟩,d⟩
  rcases ok with free|l
  · obtain ⟨x,k,d⟩ := other_end b t
    exact ⟨x,⟨k,.inl free⟩,d⟩
  exact ⟨p,⟨l,.inr rfl⟩,ne⟩

theorem exact_end (nz : ∀ i ≤ n, a i ≠ 0) (first : Legal (a 0) s) :
    Joins a n s t ↔ Accepts (a n) (send a s n) t := by
  induction n generalizing t with
  | zero =>
    rw [start]
    simp only [Accepts,send,first.1,false_or]
    exact and_congr_left (fun h => by rw [h])
  | succ k ih =>
    have short : ∀ i ≤ k, a i ≠ 0 := fun i hi => nz i (by omega)
    rw [extend]
    simp only [ih short]
    rw [different (valid short first)]
    unfold Accepts
    rw [send]
    exact and_congr_right (fun l => (next _ _ (nz _ le_rfl)).2 t l)

end FourColor.Augment.Local.Port.Ring.Wire
