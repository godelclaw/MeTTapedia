import Mettapedia.Combinatorics.WitnessRigidity.TriggerPivotal

/-!
# Equality in the correlation comparison for the two signs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
open Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E F : Finset I} {i j : I}
variable {x y : Pair I} {X Y : Finset (Pair I)} {a b : Option Bool}
variable {P Q : Finset I → Prop}

def Independent (S : Finset I) (P Q : Finset I → Prop) :=
  ∀ i ∈ S, Uses S P i → ¬ Uses S Q i

theorem strict (hp : Antitone P) (hq : Antitone Q) (hi : i ∈ S)
    (hu : Uses S P i) (hv : Uses S Q i) : score S P Q ∅ < score S P Q S := by
  obtain ⟨E,he,h₁,h₁'⟩ := hu
  obtain ⟨F,hf,h₂,h₂'⟩ := hv
  have ht : E ∩ F ⊆ S := inter_subset_left.trans he
  refine lt_of_le_of_lt (increase hp hq (empty_subset _) ht) ?_
  refine lt_of_lt_of_le ?_ (increase hp hq (insert_subset hi ht) (Subset.refl _))
  rw [gain hp hq hi (show i ∉ E ∩ F by simp [h₁])]
  apply Nat.lt_add_of_pos_right
  have hE : E ⊆ S.erase i := subset_erase.mpr ⟨he,h₁⟩
  have hF : F ⊆ S.erase i := subset_erase.mpr ⟨hf,h₂⟩
  have hx := paint_in hE ((sdiff_subset (t := E)).trans hF)
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun x =>
    mark (Pivot P i (active x) ∧ Pivot Q i (other (E ∩ F) x)))
      (fun _ _ => Nat.zero_le _) hx)
  simp [mark,painted,realize,h₁',h₂']

theorem independent_iff (hp : Antitone P) (hq : Antitone Q) :
    score S P Q ∅ = score S P Q S ↔ Independent S P Q := by
  refine ⟨fun h i hi hu hv => (strict hp hq hi hu hv).ne h,fun h => ?_⟩
  refine spread (R := fun U => score S P Q ∅ = score S P Q U) (empty_subset S) rfl ?_
  intro i hi U hu he
  rw [gain hp hq hi hu]
  have hz (x) (hx : x ∈ cube (S.erase i)) :
      mark (Pivot P i (active x) ∧ Pivot Q i (other U x)) = 0 := by
    have h₁ := active_in hx
    have h₂ := other_in hx U
    apply ite_eq_right
    rintro ⟨hP,hQ⟩
    exact h i hi ⟨_,h₁.trans (erase_subset _ _),fun hm => notMem_erase i S (h₁ hm),hP⟩
      ⟨_,h₂.trans (erase_subset _ _),fun hm => notMem_erase i S (h₂ hm),hQ⟩
  rw [sum_eq_zero hz,add_zero]
  exact he

theorem first (S : Finset I) (P Q : Finset I → Prop) :
    score S P Q ∅ = tally S (fun x => P (active x) ∧ Q (passive x)) := by
  rw [score,as_sum,as_sum]
  simp [joint,opposite]

theorem last (S : Finset I) (P Q : Finset I → Prop) :
    score S P Q S = tally S (fun x => P (active x) ∧ Q (active x)) := by
  rw [score,as_sum,as_sum]
  apply sum_congr rfl
  intro x hx
  simp [joint,coupled hx]

theorem comparison (hp : Antitone P) (hq : Antitone Q) (S : Finset I) :
    tally S (fun x => P (active x) ∧ Q (passive x)) ≤
      tally S (fun x => P (active x) ∧ Q (active x)) := by
  rw [← first,← last]
  exact increase hp hq (empty_subset _) (Subset.refl _)

theorem comparison_eq (hp : Antitone P) (hq : Antitone Q) :
    tally S (fun x => P (active x) ∧ Q (passive x)) =
      tally S (fun x => P (active x) ∧ Q (active x)) ↔ Independent S P Q := by
  rw [← first,← last,independent_iff hp hq]

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
