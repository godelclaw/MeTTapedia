import Mettapedia.Combinatorics.WitnessRigidity.ProfileImplication
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Fintype.Perm

/-!
# Three involutions with no short reduced relation

Use the action on the ball of reduced words with a reflecting boundary.
Each generator cancels or prepends its letter. The induced permutations
act on a finite set of permutations by postcomposition. The absence of
a short relation at the empty word then gives a uniform statement at
every vertex of the resulting graph.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Profile
open DynamicCover

abbrev Reduced (l : List Colour) := l.IsChain (· ≠ ·)

def Starts (i : Colour) : List Colour → Prop
  | [] => False
  | j :: _ => i = j

theorem reduced_cons {i : Colour} {l : List Colour} :
    Reduced (i :: l) ↔ ¬Starts i l ∧ Reduced l := by
  cases l <;> simp [Starts, Reduced, Ne]

/-- Words are read from left to right. -/
def follow {R : Type*} (gen : Colour → R → R) (x : R) : List Colour → R
  | [] => x
  | i :: l => follow gen (gen i x) l

structure Tree (R : Type*) (n : ℕ) where
  gen : Colour → R → R
  inv : ∀ i, Function.Involutive (gen i)
  free : ∀ (x : R) (l : List Colour), Reduced l → l.length ≤ n → follow gen x l = x → l = []

namespace Truncation

def Ball (n : ℕ) := {l : List Colour // Reduced l ∧ l.length ≤ n}

noncomputable instance (n : ℕ) : Fintype (Ball n) :=
  ((List.finite_length_le Colour n).subset
    (show {l : List Colour | Reduced l ∧ l.length ≤ n} ⊆ _ from fun _ h => h.2)).fintype

variable {n : ℕ}
open scoped Classical

noncomputable def act (i : Colour) (l : Ball n) : Ball n :=
  if h : Starts i l.val then
    ⟨l.val.tail, l.property.1.tail, by rw [List.length_tail]; exact (Nat.sub_le _ _).trans l.property.2⟩
  else if m : l.val.length < n then
    ⟨i :: l.val, reduced_cons.mpr ⟨h, l.property.1⟩, by rw [List.length_cons]; exact m⟩
  else l

theorem push (i : Colour) (l : Ball n) (h : ¬Starts i l.val) (m : l.val.length < n) :
    (act i l).val = i :: l.val := by simp [act, h, m]

theorem pop (i : Colour) (l : Ball n) (h : Starts i l.val) :
    (act i l).val = l.val.tail := by simp [act, h]

theorem twice (i : Colour) : Function.Involutive (act (n := n) i) := by
  intro l
  apply Subtype.ext
  by_cases h : Starts i l.val
  · have e : l.val = i :: l.val.tail := by
      cases eq : l.val with
      | nil => simp [eq, Starts] at h
      | cons j t => simp [eq, Starts] at h; simp [h]
    have red := l.property.1
    have le := l.property.2
    rw [e, reduced_cons] at red
    rw [e, List.length_cons] at le
    rw [push, pop _ _ h, ← e]
    · rw [pop _ _ h]
      exact red.1
    · rw [pop _ _ h]
      exact le
  by_cases m : l.val.length < n
  · rw [pop, push _ _ h m, List.tail_cons]
    rw [push _ _ h m]
    exact rfl
  · simp [act, h, m]

noncomputable def perm (n : ℕ) (i : Colour) : Equiv.Perm (Ball n) :=
  ⟨act i, act i, twice i, twice i⟩

noncomputable def move (n : ℕ) (i : Colour) (g : Equiv.Perm (Ball n)) :=
  g.trans (perm n i)

theorem read (w : List Colour) (g : Equiv.Perm (Ball n)) (a : Ball n)
    (red : Reduced (w.reverse ++ (g a).val)) (le : w.length + (g a).val.length ≤ n) :
    (follow (move n) g w a).val = w.reverse ++ (g a).val := by
  induction w generalizing g with
  | nil => simp [follow]
  | cons i w ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at red ⊢
    rw [List.length_cons] at le
    have suf : Reduced (i :: (g a).val) := by
      simpa using red.drop w.reverse.length
    have eq : (move n i g a).val = i :: (g a).val :=
      push _ _ (reduced_cons.mp suf).1 (by omega)
    rw [follow, ih, eq]
    · rwa [eq]
    · rw [eq, List.length_cons]
      omega

noncomputable def tree (n : ℕ) : Tree (Equiv.Perm (Ball n)) n where
  gen := move n
  inv i g := Equiv.ext (fun a => twice i (g a))
  free g w red le same := by
    let a : Ball n := ⟨[], .nil, Nat.zero_le _⟩
    have e : (g (g.symm a)).val = [] := by rw [Equiv.apply_symm_apply]
    have rev : Reduced w.reverse := by
      exact List.isChain_reverse.mpr (red.imp fun _ _ h => Ne.symm h)
    have h := read w g (g.symm a) (by rw [e, List.append_nil]; exact rev) (by rw [e]; simpa)
    simpa [same, e] using h.symm

end Truncation
end Mettapedia.Combinatorics.WitnessRigidity.Profile
