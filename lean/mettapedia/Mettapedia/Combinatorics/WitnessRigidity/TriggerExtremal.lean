import Mettapedia.Combinatorics.WitnessRigidity.TriggerVolume

/-!
# Exact extrema for hereditary profile tests and increasing scores
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead
open scoped Classical

noncomputable section

variable {I : Type} {S T : Finset I} {i j : I} {x y : Pair I}
variable {X : Finset (Pair I)} {b : Option Bool}

variable [Fintype I] {f : Pair I → Pair I}

variable {P : Finset (Finset I) → Prop}

/-- Count only the qualifying words, even inside a family with other words. -/
theorem threshold (hp : Antitone P) (X : Finset (Pair I)) :
    (X.filter fun x => P (profile X x)).card ≤ volume P := by
  obtain ⟨f,h⟩ := embed univ X
  rw [← allowed_card]
  refine card_le_card_of_injOn f ?_ (h.inj.mono (filter_subset _ _))
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_univ _,hp (h.exact hx) he⟩

theorem greatest (hp : Antitone P) :
    IsGreatest {m : ℕ | ∃ Y : Finset (Pair I), Y.card = m ∧ ∀ x ∈ Y, P (profile Y x)}
      (volume P) := by
  constructor
  · exact ⟨allowed P,allowed_card _,fun x hx => hp (profiles _ _) (mem_filter.mp hx).2⟩
  rintro _ ⟨Y,rfl,hy⟩
  have he := threshold hp Y
  rwa [filter_true_of_mem hy] at he

/-- At fixed cardinality the optimal lower bound for the sum of any
increasing score is the sum of the cheapest full power sets, counted
with multiplicity. Any minimizing set of rows for the latter works. -/
theorem minimum {c : Finset (Finset I) → ℝ} (hc : Monotone c)
    (Y : Finset (Pair I))
    (hY : ∀ X : Finset (Pair I), X.card = Y.card →
      ∑ y ∈ Y, c (active y).powerset ≤ ∑ x ∈ X, c (active x).powerset) :
    IsLeast {s : ℝ | ∃ X : Finset (Pair I), X.card = Y.card ∧
                        (∑ x ∈ X, c (profile X x)) = s}
      (∑ y ∈ Y, c (active y).powerset) := by
  have hh (X : Finset (Pair I)) (hx : X.card = Y.card) :
      ∑ y ∈ Y, c (active y).powerset ≤ ∑ x ∈ X, c (profile X x) := by
    obtain ⟨f,h⟩ := embed univ X
    apply (hY (X.image f) ((card_image_iff.mpr h.inj).trans hx)).trans
    rw [sum_image h.inj]
    exact sum_le_sum fun _ he => hc (h.exact he)
  constructor
  · exact ⟨Y,rfl,le_antisymm (sum_le_sum fun _ _ => hc (profiles _ _)) (hh _ rfl)⟩
  rintro _ ⟨X,hx,rfl⟩
  exact hh _ hx

/-- Exclude an arbitrary collection of exact patterns only in the
direction with empty reverse cross. -/
theorem forbidden (bad : Finset I → Prop) :
    IsGreatest {m : ℕ | ∃ Y : Finset (Pair I), Y.card = m ∧
      ∀ x ∈ Y, ∀ y ∈ Y, cross y x = ∅ → ¬ bad (cross x y)}
      (∑ S ∈ (univ : Finset (Finset I)).filter (fun S => ∀ T ⊆ S, ¬ bad T),
        2^(Fintype.card I - S.card)) := by
  let test (U : Finset (Finset I)) := ∀ T ∈ U, ¬ bad T
  have hp : Antitone test := fun _ _ h hk T ht => hk T (h ht)
  have hi (Y : Finset (Pair I)) (x : Pair I) :
      test (profile Y x) ↔ ∀ y ∈ Y, cross y x = ∅ → ¬ bad (cross x y) := by
    refine ⟨fun h y hy he => h _ (mem_profile.mpr ⟨y,hy,he,rfl⟩),?_⟩
    intro h T ht
    obtain ⟨y,hy,he,rfl⟩ := mem_profile.mp ht
    exact h _ hy he
  have he (S : Finset I) : test S.powerset ↔ ∀ T ⊆ S, ¬ bad T := by
    simp only [test,mem_powerset]
  simpa only [hi,volume,he] using greatest hp

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
