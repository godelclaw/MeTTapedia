import Mettapedia.Combinatorics.WitnessRigidity.MassNil

/-!
# Conditional weights are independent of the choice of coordinates
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset
open scoped Classical
open Jet

variable {Y Z : Type*} {n k : ℕ}

def Plan (g : Point k → Z) (c : ℚ) : Prop :=
  ∃ ν : Point k → ℚ, (∀ t, 0 ≤ ν t) ∧ Budget g ν ∧ Returns ν c

theorem Plan.shares {g : Point k → Z} {c : ℚ} (h : Returns (share g) c) : Plan g c :=
  ⟨_,fun _ => (share_pos _ _).le,exhaust g,h⟩

theorem Plan.refine {g : Point k → Z} {f : Point k → Y} {c : ℚ} (h : Plan f c)
    (e : ∀ t v, g t = g v → f t = f v) : Plan g c := by
  obtain ⟨ν,u,b,t⟩ := h
  refine ⟨ν,u,?_,t⟩
  intro z
  by_cases q : ∃ v, g v = z
  · obtain ⟨v,rfl⟩ := q
    refine le_trans ?_ (b (f v))
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => u _)
    intro w i
    exact mem_filter.mpr ⟨mem_univ _,e _ _ (mem_filter.mp i).2⟩
  push Not at q
  simp [q]

theorem Plan.transport {g : Point k → Z} {c : ℚ} (e : Point k ≃ Point k)
    (h : Plan (g ∘ e) c) : Plan g c := by
  obtain ⟨ν,u,b,t⟩ := h
  refine ⟨ν ∘ e.symm,fun _ => u _,?_,?_⟩
  · intro z
    specialize b z
    rw [sum_filter] at b ⊢
    rw [← Equiv.sum_comp e]
    simpa using b
  intro s a p
  have l := t s (a ∘ e) (by simp only [Function.comp_apply, Equiv.sum_comp]; exact p)
  rw [← Equiv.sum_comp e (fun x => (ν ∘ e.symm) x * pay (a x))]
  simpa using l

theorem Shared.step {f : Point n → Y} (h : Shared f)
    (g : Point (n+k) → Z) (read : Z → Y)
    (old : ∀ x t, read (g (join x t)) = f x)
    (c : Point n → ℚ) (loc : ∀ x, Plan (g ∘ join x) (c x))
    (next : ∀ μ, (∀ x, 0 ≤ μ x) → Funds μ (2^n) →
      Funds (fun x => μ x * c x) (2^(n+k))) : Shared g := by
  unfold Plan at loc
  choose ν p b v using loc
  exact h.lift g read old ν p b c v next

theorem Shared.steady {f : Point n → Y} (h : Shared f)
    (g : Point (n+k) → Z) (read : Z → Y)
    (old : ∀ x t, read (g (join x t)) = f x)
    (loc : ∀ x, Plan (g ∘ join x) (2^k)) : Shared g := by
  refine h.step g read old (fun _ => 2^k) loc ?_
  intro μ _ a
  rw [pow_add]
  exact a.scale (by positivity)

end Mettapedia.Combinatorics.WitnessRigidity.Mass
