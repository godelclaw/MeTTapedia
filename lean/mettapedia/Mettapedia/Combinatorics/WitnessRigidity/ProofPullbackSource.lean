import Mettapedia.Combinatorics.WitnessRigidity.ProofPullbackGraph

/-!
# Checking all source clauses and composing owners
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open Finset Mettapedia.Combinatorics.WitnessRigidity.Comparison
open scoped Classical

variable {X Y I : Type*}

noncomputable section

variable {A B : Type*}

theorem single_any [Fintype X] {z : X → Y → A → Bool}
    (h : ∀ i, oneParty (fun x y => z x y i)) :
    single (fun x y => ∃ i, z x y i = true) := by
  apply ferrers.single
  rintro x u y v ⟨i,p⟩ _
  obtain ⟨b,e⟩ := h i
  cases b
  · have eq : z x y i = z u y i := e y x u
    exact Or.inr ⟨i,eq.symm.trans p⟩
  have eq : z x y i = z x v i := e x y v
  exact Or.inl ⟨i,eq.symm.trans p⟩

theorem single_not [Fintype X] {F : Test X Y} (h : single F) :
    single (fun x y => ¬F x y) := by
  apply ferrers.single
  intro x z y w a b
  by_contra! e
  exact (h.nested x z w y e.1 e.2).elim a b

theorem complement_rectangle (L : X → Prop) (R : Y → Prop) :
    single (fun x y => ¬(L x ∧ R y)) := by
  refine ⟨fun x => if L x then 0 else 1,fun y => if R y then 1 else 0,?_⟩
  intro x y
  by_cases a : L x <;> by_cases b : R y <;> simp [a,b]

theorem fixed (a : A) : oneParty (fun _ : X => fun _ : Y => a) :=
  ⟨true,fun _ _ _ => rfl⟩

theorem substitute {Z : X → Y → A → Bool} {o : A → Bool}
    (obs : ∀ i, localTo (o i) (fun x y => Z x y i)) {f : (A → Bool) → B}
    (h : ∃ b, ∀ z w, (∀ i, o i = b → z i = w i) → f z = f w) :
    oneParty (fun x y => f (Z x y)) := by
  obtain ⟨b,e⟩ := h
  refine ⟨b,?_⟩
  cases b
  · change ∀ y x t, f (Z x y) = f (Z t y)
    intro y x t
    apply e
    intro i hi
    have h := obs i
    rw [hi] at h
    exact h y x t
  change ∀ x y t, f (Z x y) = f (Z x t)
  intro x y t
  apply e
  intro i hi
  have h := obs i
  rw [hi] at h
  exact h x y t

end

end Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
