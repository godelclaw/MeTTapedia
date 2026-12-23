import Mettapedia.Cybernetics.DistinctionCalculus.GroupTransfer
import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceCrossing

/-!
# When one observer works at every tolerance
-/

noncomputable section
namespace Mettapedia.Cybernetics.DistinctionCalculus.Tolerance

open Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Finset
open scoped Classical
variable {X Y : Type*} {a : Tolerance X} {b : Tolerance Y} {δ : ℚ}
  {R : X → Y → Prop} {f : X → Y} {g : Y → X}


def allowance (a : Tolerance X) (δ : ℚ) (x u : X) := a.distance x u + δ

def Selectable (a : Tolerance X) (b : Tolerance Y) (R : X → Y → Prop) (δ : ℚ) :=
  ∃ f, (∀ x, R x (f x)) ∧ a.ExpandsAtMost b f δ

theorem allowance_sym (a : Tolerance X) (δ : ℚ) : Sym (a.allowance δ) := by
  intro x u
  rw [allowance,allowance,a.distance_symm x u]

theorem allowance_hierarchy (ha : Hierarchy a.distance) (δ : ℚ) :
    Hierarchy (a.allowance δ) := by
  refine ⟨allowance_sym a δ,?_⟩
  intro x u z hn
  unfold allowance
  rw [max_add_add_right]
  exact add_le_add_left (ha.strong x u z hn) _

theorem rule_grade (hδ : 0 ≤ δ) :
    Rule (a.allowance δ) b.distance R f ↔ (∀ x, R x (f x)) ∧ a.ExpandsAtMost b f δ := by
  refine and_congr_right (fun _ => ⟨?_,fun h x u => Or.inr (h x u)⟩)
  intro h x u
  rcases h x u with he|hl
  · rw [he,b.distance_self]
    exact add_nonneg (a.distance_nonnegative _ _) hδ
  exact hl

theorem grade_alternative [Finite Y] [Nonempty Y] (hδ : 0 ≤ δ)
    (hc : Cuts (a.allowance δ) b.distance) :
    a.Selectable b R δ ↔ ¬ ∃ g, Counter (a.allowance δ) b.distance R g := by
  constructor
  · rintro ⟨f,hf⟩ ⟨g,hg⟩
    exact excluded ((rule_grade hδ).mpr hf) hg
  intro h
  obtain ⟨f,hf⟩ := (dichotomy (allowance_sym _ _) b.distance_symm hc R).resolve_right h
  exact ⟨f,(rule_grade hδ).mp hf⟩

theorem grade_complete [Finite Y] [Nonempty Y] (hδ : 0 ≤ δ) :
    (∀ R, a.Selectable b R δ ∨ ∃ g, Counter (a.allowance δ) b.distance R g) ↔
      Cuts (a.allowance δ) b.distance := by
  rw [← complete_iff (allowance_sym _ _) b.distance_symm]
  simp only [Complete,Selectable,rule_grade hδ]

theorem whole_history [Finite Y] [Nonempty Y] (A : Type) [Fintype A] [Nonempty A] (n : ℕ)
    (enough : 2 ≤ Fintype.card A ^ n) (hδ : 0 ≤ δ) (hc : Cuts (a.allowance δ) b.distance) :
    (∃ f, (∀ x, R x (f x)) ∧
      ∀ t : ℚ, 0 ≤ t → ∀ {V O W : Type} [Nonempty W] (M : System V A O W)
        (o : V → O), M.Visible o → ∀ (k : V → X) (p : Set V), System.uniform o p →
        M.observed k ((b.pullback f).diameter.sensor (t+δ)) p n →
        M.observed k (a.diameter.sensor t) p n) ↔
      ¬ ∃ g, Counter (a.allowance δ) b.distance R g := by
  rw [← grade_alternative hδ hc]
  simp only [Selectable,expands_iff_transfer A n enough hδ]

end Mettapedia.Cybernetics.DistinctionCalculus.Tolerance
