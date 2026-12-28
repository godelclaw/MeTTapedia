import Mettapedia.Combinatorics.WitnessRigidity.GateBudgetModel

/-!
# Varying signals before and after a restriction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GateBudget
open Finset InversionBatches SharedNot
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U D E : Pool X} {p q r f : X → Bool} {e : Y → X}
    {a b k n m i j : ℕ}

def Varies (p : X → Bool) := ∃ x y, p x ≠ p y
def frozen (e : Y → X) (p : X → Bool) := Varies p ∧ ¬ Varies (p ∘ e)
def loss (e : Y → X) (U : Pool X) := U.filter (frozen e)
def live (e : Y → X) (U : Pool X) := U.filter fun p => Varies (p ∘ e)
def pull (e : Y → X) (S : Pool X) := start (S.image fun p => p ∘ e)

@[simp] theorem varies_id : Varies (p ∘ id) ↔ Varies p := Iff.rfl

theorem Varies.of_comp (h : Varies (p ∘ e)) : Varies p := by
  obtain ⟨x,y,h⟩ := h
  exact ⟨e x,e y,h⟩

theorem constant_iff : ¬ Varies p ↔ p ∈ constants X := by
  constructor
  · intro hn
    by_cases h : ∃ x, p x = true
    · obtain ⟨x,hx⟩ := h
      have hh : p = fun _ => true :=
        funext fun y => (not_ne_iff.mp fun he => hn ⟨y,x,he⟩).trans hx
      rw [hh]; simp [constants]
    · have hh : p = fun _ => false :=
        funext fun y => Bool.eq_false_iff.mpr (fun he => h ⟨y,he⟩)
      rw [hh]; simp [constants]
  · simp only [constants,mem_insert,mem_singleton]
    rintro (rfl|rfl) ⟨x,y,hh⟩ <;> exact hh rfl

theorem split_count (e : Y → X) (S : Pool X) :
    (loss e S).card + (live e S).card = (live id S).card := by
  have hd : Disjoint (loss e S) (live e S) :=
    disjoint_left.mpr fun _ hl hr => (mem_filter.mp hl).2.2 (mem_filter.mp hr).2
  have he : loss e S ∪ live e S = live id S := by
    ext p
    have hh : Varies (p ∘ e) → Varies p := Varies.of_comp
    simp only [loss,live,mem_union,mem_filter,frozen,varies_id]
    tauto
  rw [← card_union_of_disjoint hd,he]

theorem pull_wire (e : Y → X) (hp : p ∈ S) : p ∘ e ∈ pull e S :=
  mem_union_left _ (mem_image.mpr ⟨p,hp,rfl⟩)

theorem pull_insert (e : Y → X) (p : X → Bool) (S : Pool X) :
    pull e (insert p S) = insert (p ∘ e) (pull e S) := by
  simp [pull,start]

theorem pull_known (h : p ∘ e ∈ pull e S) : pull e (insert p S) = pull e S := by
  rw [pull_insert,insert_eq_of_mem h]

theorem pull_fixed (h : ¬ Varies (p ∘ e)) : p ∘ e ∈ pull e S :=
  mem_union_right _ (constant_iff.mp h)

end

end Mettapedia.Combinatorics.WitnessRigidity.GateBudget
