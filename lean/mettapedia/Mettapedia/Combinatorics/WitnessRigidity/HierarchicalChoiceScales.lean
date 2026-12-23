import Mathlib.Data.Fintype.Prod
import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceCrossing

/-!
# All scales separately, and even all proper subproblems, can succeed
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Finset
open scoped Classical


variable {V W : Type*}

def two (k : ℕ) (x u : V × W) : ℕ := if x.1 = u.1 then k else k+1

theorem two_hierarchy (k : ℕ) : Hierarchy (two (V := V) (W := W) k) := by
  constructor
  · intro x u
    simp [two,eq_comm]
  intro x u z _
  by_cases h : x.1 = u.1
  · simpa only [two,h,ite_true] using le_max_right k (if u.1 = z.1 then k else k+1)
  exact le_trans (show two k x z ≤ k+1 by unfold two; split <;> omega)
    (le_trans (show k+1 ≤ two k x u by simp [two,h]) (le_max_left _ _))

/-- The diagonal is forbidden. -/
def other (x y : V × W) := x ≠ y

theorem subproblem [Fintype V] [Fintype W] {s : Set (V × W)} {x : V × W} (hx : x ∉ s) :
    Wins (two 1) (two 2) other s univ := by
  refine ⟨fun _ => x,fun z hz => ⟨mem_univ _,?_⟩,fun _ _ _ _ => Or.inl rfl⟩
  change z ≠ x
  exact fun he => hx (he ▸ hz)

theorem one_scale [Nonempty V] [Nonempty W] (p : V → V) (q : W → W)
    (hp : ∀ i, i ≠ p i) (hq : ∀ j, j ≠ q j) (a : ℕ) :
    ∃ f : V × W → V × W, (∀ x, other x (f x)) ∧
      ∀ x u, two 1 x u ≤ a → f x = f u ∨ two 2 (f x) (f u) ≤ a := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w⟩ := ‹Nonempty W›
  by_cases h : 2 ≤ a
  · refine ⟨fun x => (v,q x.2),fun x he => hq _ (congrArg Prod.snd he),?_⟩
    exact fun _ _ _ => Or.inr (by simpa [two] using h)
  refine ⟨fun x => (p x.1,w),fun x he => hp _ (congrArg Prod.fst he),?_⟩
  intro x u hu
  by_cases hh : x.1 = u.1
  · exact Or.inl (by simp [hh])
  exact (h (by simpa [two,hh] using hu)).elim

theorem no_joint [Fintype V] [Fintype W] [Nonempty V] [Nonempty W] :
    ¬ ∃ f : V × W → V × W, Rule (two 1) (two 2) other f := by
  rintro ⟨f,hf⟩
  apply excluded hf (g := id)
  exact ⟨fun _ h => h rfl,fun x y => Or.inr (by simp only [id_eq,two]; split <;> decide)⟩

end Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
