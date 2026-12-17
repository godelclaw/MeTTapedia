import MettapediaFourColor.LocalCrownEdit

/-!
# Lifting a repair history

The low-water mark on the sheet is translated by the rank of the
unchanged exterior. At the end of one tour the current rank is a
new minimum, so a sequence of tours shares one buffer.
-/
namespace FourColor.Augment.Local.Crown
open SimpleGraph Mettapedia.GraphTheory.FourColor
set_option backward.isDefEq.respectTransparency false

def advance (p : Policy) (u v : Tile × ℕ) :=
  (∃ c E, edit p u.1.val v.1.val c E) ∧ v.2 = min u.2 (cost v.1.val) ∧
  cost v.1.val ≤ u.2 + 2 * p.spare ∧ (p.strict = true → cost v.1.val < cost u.1.val)

def tour (p : Policy) (a b : Tile) :=
  Relation.ReflTransGen (advance p) (a,cost a.val) (b,cost b.val)

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {a b d : Actual G} {p : Policy}

def track (p : Policy) (u v : HState G) :=
  Paid (p.region G) p.spare u v ∧ (p.strict = true → value v.1 < value u.1)

def Travels (p : Policy) (a b : Actual G) :=
  Relation.ReflTransGen (track p) (a,value a) (b,value b)

theorem Travels.strict (t : Travels p a b) (h : p.strict = true) :
    StrictPath (p.region G) a b := by
  suffices ∀ z, Relation.ReflTransGen (track p) (a,value a) z →
      StrictPath (p.region G) a z.1 from this _ t
  intro z q
  induction q with
  | refl => exact .refl
  | tail _ l ih => exact .tail ih ⟨l.1.1,l.2 h⟩

theorem Travels.paid (t : Travels p a b) : Buffered (p.region G) p.spare a b := by
  refine ⟨value b,?_⟩
  unfold Travels at t
  generalize (a,value a) = x at t ⊢
  generalize (b,value b) = y at t ⊢
  induction t with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih h.1

theorem Travels.append (t : Travels p a b) (s : Travels p b d) : Travels p a d :=
  Relation.ReflTransGen.trans t s

end

variable {I : Type} [Fintype I] [DecidableEq I] (σ : Equiv.Perm I) {p : Policy} {a b : Tile}

theorem one_sheet (A : I → Tile) (i : I) (t : tour p a b) :
    Travels p (select σ (Function.update A i a)) (select σ (Function.update A i b)) := by
  let f (z : Tile × ℕ) : HState (graph σ) :=
    (select σ (Function.update A i z.1),z.2 + others A i)
  have step (u v : Tile × ℕ) (h : advance p u v) : track p (f u) (f v) := by
    obtain ⟨⟨c,E,e⟩,s,d,l⟩ := h
    refine ⟨⟨lift_edit σ A i e,?_,?_⟩,?_⟩
    · dsimp only [f]
      rw [updated,s,min_add_add_right]
    · dsimp only [f]
      rw [updated]
      omega
    · dsimp only [f]
      rw [updated,updated]
      exact fun q => Nat.add_lt_add_right (l q) _
  have whole : ∀ v, Relation.ReflTransGen (advance p) (a,cost a.val) v →
      Relation.ReflTransGen (track p) (f (a,cost a.val)) (f v) := by
    intro v h
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact .tail ih (step _ _ e)
  unfold Travels
  rw [updated,updated]
  exact whole _ t

omit [DecidableEq I] in
theorem around (t : tour p a b) :
    Travels p (select σ (fun _ => a)) (select σ (fun _ => b)) := by
  classical
  let partials (S : Finset I) := fun j => if j ∈ S then b else a
  have claim (S : Finset I) :
      Travels p (select σ (fun _ => a)) (select σ (partials S)) := by
    induction S using Finset.induction_on with
    | empty => simp only [partials,Finset.notMem_empty,↓reduceIte]; exact .refl
    | @insert i S n ih =>
      have x := one_sheet σ (partials S) i t
      have l : Function.update (partials S) i a = partials S := by
        funext j
        by_cases h : j = i
        · subst j
          simp [partials,n]
        rw [Function.update_of_ne h]
      have r : Function.update (partials S) i b = partials (insert i S) := by
        funext j
        by_cases h : j = i
        · subst j
          simp [partials]
        rw [Function.update_of_ne h]
        simp [partials,h]
      rw [l,r] at x
      exact ih.append x
  simpa only [partials,Finset.mem_univ,↓reduceIte] using claim Finset.univ

end FourColor.Augment.Local.Crown
