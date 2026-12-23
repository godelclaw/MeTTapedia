import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceBase

/-!
# Read-once formulas on independent bits
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Finset
open scoped Classical
variable {Z I : Type*} {S : Set Z} {F : (Z → Bool) → Prop}


def gate (all : Bool) (a b : Prop) := if all then a ∧ b else a ∨ b

/-- Each variable in the indicated set occurs once and no others occur. -/
inductive Once {Z : Type*} : Set Z → ((Z → Bool) → Prop) → Prop
  | atom (z : Z) : Once {z} (fun x => x z = true)
  | join {S T : Set Z} {F G : (Z → Bool) → Prop} (all : Bool)
      (hd : ∀ z ∈ S, z ∈ T → False)
      (hl : Once S F) (hr : Once T G) :
      Once (S ∪ T) (fun x => gate all (F x) (G x))

theorem Once.change {U : Set Z} {G : (Z → Bool) → Prop}
    (h : Once S F) (he : ∀ z, z ∈ S ↔ z ∈ U) (hf : ∀ x, F x ↔ G x) :
    Once U G := by
  rwa [← Set.ext he,← funext (fun x => propext (hf x))]

def foldGate (all : Bool) (s : Finset I) (f : I → Prop) :=
  if all then ∀ i ∈ s, f i else ∃ i ∈ s, f i

theorem pack (all : Bool) (s : Finset I) (u : I → Set Z) (f : I → (Z → Bool) → Prop)
    (hs : s.Nonempty)
    (hd : ∀ i ∈ s, ∀ j ∈ s, ∀ z ∈ u i, z ∈ u j → i = j)
    (h : ∀ i ∈ s, Once (u i) (f i)) :
    Once {z | ∃ i ∈ s, z ∈ u i} (fun x => foldGate all s (fun i => f i x)) := by
  induction s using Finset.induction_on with
  | empty => exact (not_nonempty_empty hs).elim
  | @insert a s ha ih =>
    have hl := h a (mem_insert_self _ _)
    by_cases hn : s.Nonempty
    · have hsub : s ⊆ insert a s := subset_insert _ _
      have hr := ih hn (fun i hi j hj => hd i (hsub hi) j (hsub hj)) (fun i hi => h i (hsub hi))
      refine (Once.join all ?_ hl hr).change ?_ ?_
      · rintro z hz ⟨i,hi,hu⟩
        exact ha ((hd i (hsub hi) a (mem_insert_self _ _) z hu hz) ▸ hi)
      · intro z
        simp
      · intro x
        cases all <;> simp [gate,foldGate]
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact hl.change (by simp) (by cases all <;> simp [foldGate])

end Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
