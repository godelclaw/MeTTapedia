import Mettapedia.Combinatorics.WitnessRigidity.TriggerRow

/-!
# When no lifts are lost in a column comparison
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

def original (a d u p : Prop) := mark (a ∧ u) + mark (a ∧ p) + mark (d ∧ u)
def projected (a d u f c : Prop) := mark ((a ∨ d) ∧ u) + mark (a ∧ f) + mark ((a ∧ d) ∧ c)

theorem scalar (a d u p f c : Prop) (hu : u → f) (hp : p → f) (hd : d → p → c) :
    original a d u p ≤ projected a d u f c ∧
    (original a d u p = projected a d u f c →
       a → d → (f → u) ∧ (c → p)) := by
  by_cases ha : a <;> by_cases he : d <;> simp only [original,projected,mark] <;> split_ifs <;> grind

def Clean (S : Finset I) (F : Finset (Finset I)) (H : Finset I → Prop) (i : I) :=
  ∀ x ∈ cube S, line (Good F H) i x = allowance F H i x

theorem row_control (hh : Antitone H) (F : Finset (Finset I)) (hx : x i = none) :
    line (Good F H) i x ≤ allowance F H i x ∧
      (line (Good F H) i x = allowance F H i x →
        passive x ∈ front F i → passive x ∈ back F i →
        (H (hits (front F i) (active x)) → H (hits (front F i ∪ back F i) (active x))) ∧
        (nextTest H i (hits (front F i ∩ back F i) (active x)) →
          H (hits F (insert i (active x))))) := by
  rw [row F H hx]
  simp only [allowance,Good,mem_union,mem_inter]
  exact scalar _ _ _ _ _ _ (hh (hits_mono subset_union_left _))
    (hh (insert_front F _ _)) (fun hd => narrowing hh (apart_of_passive hd))

theorem Clean.both (hc : Clean S F H i) (hh : Antitone H)
    (hi : i ∉ S) (h₁ : ∅ ∈ front F i) (h₂ : ∅ ∈ back F i) (he : E ⊆ S) :
    (H (hits (front F i) E) → H (hits (front F i ∪ back F i) E)) ∧
    (nextTest H i (hits (front F i ∩ back F i) E) → H (hits F (insert i E))) := by
  have hx := pure_in he true
  have hu := row_control hh F (mem_cube.mp hx _ hi)
  have ht := hu.2 (hc _ hx)
  rw [(pure_pos E).1,(pure_pos E).2] at ht
  exact ht h₁ h₂

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
