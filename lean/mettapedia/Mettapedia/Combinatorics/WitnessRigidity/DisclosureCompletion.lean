import Mettapedia.Combinatorics.WitnessRigidity.DisclosureLate

/-!
# Choosing a compatible maximal completion

Any common future join intersects every row with the same set. A label
that suffices to select a maximal completion under arbitrary two-element
menus still works after every common join and under every finite menu.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Disclosure

open Choice
variable {X A : Type*} [SemilatticeSup A] [Finite A] {r : ℕ}

noncomputable def completions (ok : A → Prop) (x : A) :=
  (Set.toFinite (extensions ok x)).toFinset

@[simp] theorem mem_completions {ok : A → Prop} {x w : A} :
    w ∈ completions ok x ↔ w ∈ extensions ok x := by simp [completions]

def Refines (ok : A → Prop) (x y : A) := ∀ c, ok (x ⊔ c) → ok (y ⊔ c)

theorem completion_order {ok : A → Prop}
    (down : ∀ ⦃x y⦄, x ≤ y → ok y → ok x) (x y : A) :
    completions ok x ≤ completions ok y ↔ Refines ok x y := by
  rw [← show extensions ok x ⊆ extensions ok y ↔ Refines ok x y from Choice.subset_iff down]
  simp only [Finset.subset_iff,mem_completions,Set.subset_def]

/-- Comparison of all future feasibility tests, with the direction allowed
to vary between pairs of inputs sharing the same summary. -/
theorem robust [Finite X] [OrderBot A] {ok : A → Prop}
    (down : ∀ ⦃x y⦄, x ≤ y → ok y → ok x) (state : X → A) (e : X → Fin r) :
    (∀ c, Serves (fun x => completions ok (state x ⊔ c)) (fun _ => True) e) ↔
      ∀ x y, e x = e y → Refines ok (state x) (state y) ∨ Refines ok (state y) (state x) := by
  classical
  have move {x y : A} (h : Refines ok x y) (c : A) : Refines ok (x ⊔ c) (y ⊔ c) := by
    intro z
    rw [sup_assoc,sup_assoc]
    exact h _
  constructor
  · intro h x y he
    have chain := (serves_iff e (fun _ _ => trivial)).mp (h ⊥) x y he
    simpa only [sup_bot_eq,completion_order down] using chain
  · intro h c
    apply (serves_iff e (fun _ _ => trivial)).mpr
    intro x y he
    rw [completion_order down,completion_order down]
    exact (h x y he).imp (fun a => move a c) (fun a => move a c)

end Mettapedia.Combinatorics.WitnessRigidity.Disclosure
