import Mettapedia.Combinatorics.WitnessRigidity.TriggerTight

/-!
# Deletion, contraction and the exact local deficit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
open Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E F : Finset I} {i j : I}
variable {x y : Pair I} {X Y : Finset (Pair I)} {a b : Option Bool}
variable {Γ Δ : Finset I → Prop} {σ τ : Finset I → Bool} {b₁ b₂ : Bool}

def cut (S : Finset I) (X : Finset (Pair I)) (i : I) (b : Bool) :=
  (cube S).filter fun x => put i (some b) x ∈ X ∨ put i none x ∈ X

def both (S : Finset I) (X : Finset (Pair I)) (i : I) :=
  (cube S).filter fun x => put i (some true) x ∈ X ∧ put i (some false) x ∈ X

def contract (Γ : Finset I → Prop) (i : I) (T : Finset I) := Γ T ∨ Γ (insert i T)

def Regular (X : Finset (Pair I)) (i : I) (x : Pair I) :=
  (put i (some true) x ∈ X ∧ put i (some false) x ∈ X → put i none x ∈ X) ∧
  (put i none x ∈ X → put i (some true) x ∈ X ∨ put i (some false) x ∈ X)

theorem mem_cut : x ∈ cut S X i b₁ ↔ x ∈ cube S ∧
    (put i (some b₁) x ∈ X ∨ put i none x ∈ X) := mem_filter

theorem mem_both : x ∈ both S X i ↔ x ∈ cube S ∧
    put i (some true) x ∈ X ∧ put i (some false) x ∈ X := mem_filter

omit [Fintype I] in
theorem line_identity (X : Finset (Pair I)) (i : I) (x : Pair I) :
    line (· ∈ X) i x + mark (¬ Regular X i x) =
    mark (put i (some true) x ∈ X ∨ put i none x ∈ X) +
    mark (put i (some false) x ∈ X ∨ put i none x ∈ X) +
    mark (put i (some true) x ∈ X ∧ put i (some false) x ∈ X) := by
  by_cases a : put i (some true) x ∈ X <;> by_cases b : put i (some false) x ∈ X <;>
    by_cases c : put i none x ∈ X <;> simp [line,Regular,mark,a,b,c]

theorem census (hi : i ∉ S) (hx : X ⊆ cube (insert i S)) :
    X.card + tally S (fun x => ¬ Regular X i x) =
      (cut S X i true).card + (cut S X i false).card + (both S X i).card := by
  have he : tally (insert i S) (· ∈ X) = X.card := by
    unfold tally
    congr 1
    ext x
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨hx h,h⟩⟩
  have hu := sum_congr (s₁ := cube S) rfl fun x _ => line_identity X i x
  simp only [sum_add_distrib] at hu
  rw [← he,count_lines hi,as_sum,hu]
  unfold cut both
  simp only [← as_sum,tally]
  congr 5

theorem regular_iff :
    tally S (fun x => ¬ Regular X i x) = 0 ↔ ∀ x ∈ cube S, Regular X i x := by
  simp [tally,filter_eq_empty_iff]

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
