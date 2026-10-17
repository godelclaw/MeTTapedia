import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic

/-! # Even selection in a two-active-incidence star

An even subset of a set of at most two incidences is empty or the whole
set. Proper cubic colourings supply the cardinality bound for a colour
pair. This local saturation argument is independent of any patch table.
-/
namespace Mettapedia.GraphTheory.FourColor.CubicStarKempeParity

set_option autoImplicit false

def EvenSelection (selected : Fin 3 → Bool) : Prop :=
  Bool.xor (Bool.xor (selected 0) (selected 1)) (selected 2) = false
  deriving Decidable

theorem even_subset_empty_or_eq {α : Type*} [DecidableEq α]
    (selected active : Finset α) (contained : selected ⊆ active)
    (small : active.card ≤ 2) (even : Even selected.card) :
    selected = ∅ ∨ selected = active := by
  by_cases empty : selected.card = 0
  · exact Or.inl (Finset.card_eq_zero.mp empty)
  · right
    have bound := Finset.card_le_card contained
    obtain ⟨k,hk⟩ := even
    apply Finset.eq_of_subset_of_card_le contained
    omega

private theorem scalar_even_count : ∀ a b c : Bool,
    EvenSelection ![a,b,c] →
      Even ((Finset.univ : Finset (Fin 3)).filter (fun i => (![a,b,c] i) = true)).card := by
  decide +kernel

private theorem even_count (selected : Fin 3 → Bool) (even : EvenSelection selected) :
    Even ((Finset.univ : Finset (Fin 3)).filter (fun i => selected i = true)).card := by
  have table : selected = ![selected 0,selected 1,selected 2] := by
    funext i
    fin_cases i <;> rfl
  rw [table]
  apply scalar_even_count
  rwa [← table]

/-- The statement holds for every palette and every pair, including the
case where the two named colours coincide. -/
theorem colour_star_closed {α : Type*} (first second : α)
    (colours : Fin 3 → α) (proper : Function.Injective colours)
    (selected : Fin 3 → Bool)
    (contained : ∀ i, selected i = true → colours i = first ∨ colours i = second)
    (even : EvenSelection selected) :
    ∀ i j, (colours i = first ∨ colours i = second) →
      (colours j = first ∨ colours j = second) → selected i = selected j := by
  classical
  let S : Finset (Fin 3) := Finset.univ.filter fun i => selected i = true
  let A : Finset (Fin 3) := Finset.univ.filter fun i => colours i = first ∨ colours i = second
  have subset : S ⊆ A := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,contained i (Finset.mem_filter.mp hi).2⟩
  have image_subset : A.image colours ⊆ {first,second} := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    simpa using (Finset.mem_filter.mp hi).2
  have small : A.card ≤ 2 := by
    calc
      A.card = (A.image colours).card := (Finset.card_image_of_injective A proper).symm
      _ ≤ ({first,second} : Finset α).card := Finset.card_le_card image_subset
      _ ≤ 2 := by
        have h := Finset.card_insert_le first ({second} : Finset α)
        simpa using h
  obtain empty | full := even_subset_empty_or_eq S A subset small (even_count selected even)
  · have all_false (i : Fin 3) : selected i = false := by
      cases h : selected i
      · rfl
      · have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
        simp [empty] at hi
    intro i j _ _
    rw [all_false i,all_false j]
  · have all_true (i : Fin 3) (active : colours i = first ∨ colours i = second) :
        selected i = true := by
      have hi : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,active⟩
      rw [← full] at hi
      exact (Finset.mem_filter.mp hi).2
    intro i j hi hj
    rw [all_true i hi,all_true j hj]

end Mettapedia.GraphTheory.FourColor.CubicStarKempeParity
