import Mettapedia.Combinatorics.WitnessRigidity.RandomChoiceLocal
import Mathlib.Data.Fintype.EquivFin

/-!
# Small restrictions are feasible and every counterrule visits many request pairs
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
open Finset
open scoped Classical
open HierarchicalChoice
variable {A B W : Type*}


def Tests [Fintype B] [Fintype W] (k : ℕ) (T : Table A B W) :=
  ∀ s : Finset A, s.card ≤ k →
    Wins (two 1) (two 2) (accept T) {x | x.1 ∈ s} univ

theorem restrictions [Nonempty A] [Nonempty W] [Fintype B] [Fintype W]
    {T : Table A B W} {k : ℕ} (h : Local k T) : Tests k T := by
  intro s hs
  obtain ⟨i⟩ := ‹Nonempty A›
  obtain ⟨w⟩ := ‹Nonempty W›
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card s ≤ Fintype.card (Fin k) by simpa using hs)
  let v : Fin k → A := Function.extend u (fun a : s => a.val) (fun _ => i)
  obtain ⟨j,hj⟩ := h v
  have good (x : A) (hx : x ∈ s) : Good (T j x) := by
    have hh := hj (u ⟨x,hx⟩)
    rwa [show v (u ⟨x,hx⟩) = x from u.injective.extend_apply _ _ _] at hh
  let f (x : A) := if h : x ∈ s then (good x h).choose else w
  refine ⟨fun x => (j,f x.1),?_,?_⟩
  · intro x hx
    refine ⟨mem_univ _,?_⟩
    change T j x.1 (f x.1) x.2 = true
    rw [show f x.1 = (good x.1 hx).choose from dite_eq_left hx]
    exact (good x.1 hx).choose_spec _
  intro x _ y _
  by_cases he : x.1 = y.1
  · exact Or.inl (by simp [he])
  exact Or.inr (by simp [two,he])

theorem many_pairs [DecidableEq A] [Fintype B] [Fintype W] [Nonempty B] [Nonempty W] {k : ℕ} {T : Table A B W}
    (h : Tests k T) {g : B × W → A × Bool}
    (hg : Counter (two 1) (two 2) (accept T) g) :
    k < (univ.image (fun y => (g y).1)).card := by
  by_contra! hle
  apply (no_counter (two_hierarchy 1).sym (two_hierarchy 2).sym
    (cuts (two_hierarchy 1) (two_hierarchy 2))).mp (h _ hle)
  refine ⟨g,hg,?_⟩
  rintro _ ⟨y,rfl⟩
  exact mem_image_of_mem (fun z => (g z).1) (mem_univ y)

end Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
