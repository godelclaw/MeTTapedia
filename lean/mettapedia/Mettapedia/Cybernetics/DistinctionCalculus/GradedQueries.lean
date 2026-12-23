import Mettapedia.Cybernetics.DistinctionCalculus.GradedOptimal
import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoicePrice

/-!
# Exact cost of finding an observer at a prescribed grade
-/

noncomputable section
namespace Mettapedia.Cybernetics.DistinctionCalculus.Tolerance

open Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Finset
open scoped Classical
variable {X Y : Type*} {a : Tolerance X} {b : Tolerance Y} {δ : ℚ}
  {R : X → Y → Prop} {f : X → Y} {g : Y → X}


open Mettapedia.Combinatorics.WitnessRigidity.Disclosure (Strategy)
open Mettapedia.Combinatorics.WitnessRigidity.Disclosure.Strategy

/-- Only probes of the Boolean acceptance table are charged. -/
def Finds (a : Tolerance X) (b : Tolerance Y) (δ : ℚ)
    (p : Strategy (X × Y) (X → Y)) :=
  ∀ c : X × Y → Bool, a.Selectable b (fun x y => c (x,y) = true) δ →
    (∀ x, c (x,(run c p).2 x) = true) ∧ a.ExpandsAtMost b (run c p).2 δ

theorem finds_iff (hδ : 0 ≤ δ) (p : Strategy (X × Y) (X → Y)) :
    a.Finds b δ p ↔ Selects (a.allowance δ) b.distance p := by
  simp only [Finds,Selectable,Selects,feasible,Solves,rule_grade hδ]

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem graded_price (hδ : 0 ≤ δ) (hc : Cuts (a.allowance δ) b.distance)
    (allowed : List (X × Y) → Prop) :
    (∃ p, a.Finds b δ p ∧ ∀ c : X × Y → Bool,
      a.Selectable b (fun x y => c (x,y) = true) δ → allowed (run c p).1) ↔
      ∃ (f : X → Y) (l : List (X × Y)), a.ExpandsAtMost b f δ ∧ allowed l ∧
        ∀ x y, f x ≠ y → (x,y) ∈ l := by
  have hh (f : X → Y) : Legal (a.allowance δ) b.distance f ↔ a.ExpandsAtMost b f δ := by
    simpa [Rule,Legal] using
      (rule_grade (a := a) (b := b) (R := fun _ _ => True) (f := f) hδ)
  simpa only [hh,← finds_iff hδ,feasible,rule_grade hδ,Selectable] using
    (price (a.allowance_sym δ) b.distance_symm hc allowed)

theorem graded_reads (hδ : 0 ≤ δ) (hc : Cuts (a.allowance δ) b.distance) (r : ℕ) :
    (∃ p, a.Finds b δ p ∧ ∀ c : X × Y → Bool,
      a.Selectable b (fun x y => c (x,y) = true) δ → (run c p).1.length ≤ r) ↔
      Fintype.card X * (Fintype.card Y - 1) ≤ r := by
  simpa only [← finds_iff hδ,feasible,rule_grade hδ,Selectable] using
    (exact_price (a.allowance_sym δ) b.distance_symm hc r)

end Mettapedia.Cybernetics.DistinctionCalculus.Tolerance
