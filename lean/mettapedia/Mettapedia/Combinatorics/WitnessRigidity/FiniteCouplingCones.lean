import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingSharp

/-!
# When principal observations determine every monotone test
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset
open scoped Classical BigOperators

noncomputable section


universe u

variable {Y : Type u} [SemilatticeInf Y] [OrderBot Y]

omit [OrderBot Y] in
theorem cone_iff (A : Y → Prop) :
    (∀ y, WidthBelow A y 1) ↔
      ∀ a b y, A a → A b → a ≤ y → b ≤ y → a ≤ b ∨ b ≤ a := by
  constructor
  · intro h a b y ha hb hay hby
    by_contra! hne
    have hu : IsAntichain (· ≤ ·) (↑({a,b} : Finset Y) : Set Y) := by
      intro c hc d hd hne'
      simp only [mem_coe,mem_insert,mem_singleton] at hc hd
      rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> tauto
    have ht := h y {a,b} (by simp [ha,hb]) (by simp [hay,hby]) hu
    exact (one_lt_card.mpr ⟨a,by simp,b,by simp,ne_of_not_le hne.1⟩).not_ge ht
  intro h y b ha hy hb
  by_contra! ht
  obtain ⟨a,h₁,c,h₂,hne⟩ := one_lt_card.mp ht
  exact (h a c y (ha _ h₁) (ha _ h₂) (hy _ h₁) (hy _ h₂)).elim (hb h₁ h₂ hne) (hb h₂ h₁ hne.symm)

theorem principal_exact {A : Y → Prop} (hA : A ⊥) :
    (∀ a b y, A a → A b → a ≤ y → b ≤ y → a ≤ b ∨ b ≤ a) ↔
      ∀ (X : Type u) [Fintype X] [Nonempty X] (d s : X → Y),
        (∀ x, A (d x)) → Thresholds d s → Dominated d s := by
  rw [← cone_iff, width_exact hA (fun _ => 1)]
  constructor
  · intro h X _ _ d s hd ht
    exact routes_one.mp (h X d s hd ht)
  intro h X _ d s hd ht
  cases isEmpty_or_nonempty X with
  | inl he =>
    rw [routes_iff]
    intro u
    simp [Subsingleton.elim u (∅ : Finset X)]
  | inr he => exact routes_one.mpr (h X d s hd ht)

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
