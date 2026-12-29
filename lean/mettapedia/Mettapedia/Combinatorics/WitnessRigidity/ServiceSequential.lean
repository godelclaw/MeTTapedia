import Mettapedia.Combinatorics.WitnessRigidity.ServiceTwoExample

/-!
# Sequential choice with adaptive site order and arbitrary history dependence
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset SpliceMasks
open scoped Classical BigOperators

noncomputable section


variable {I C Z : Type*} {M : (I → Z) → I → C} {S : Finset I} {a x y : I → Z}

def Outside (S : Finset I) (a x : I → Z) := ∀ j ∉ S, x j = a j

/-- S contains the remaining sites. Fixing a symbol at i can change
both the next site and the chosen option. -/
inductive Sequential (M : (I → Z) → I → C) : Finset I → (I → Z) → Prop
  | done (a : I → Z) : Sequential M ∅ a
  | step {S : Finset I} {i : I} (hi : i ∉ S) {a : I → Z} (c : C)
      (choice : ∀ x, Outside (insert i S) a x → M x i = c)
      (rest : ∀ z, Sequential M S (Function.update a i z)) :
      Sequential M (insert i S) a

theorem outside_update {i : I} {z : Z} (hi : i ∉ S) :
    Outside S (Function.update a i z) x ↔ Outside (insert i S) a x ∧ x i = z := by
  constructor
  · intro h
    refine ⟨?_,by simpa using h i hi⟩
    intro j hj
    have hh := not_or.mp (mt mem_insert.mpr hj)
    simpa [hh.1] using h j hh.2
  rintro ⟨h,he⟩ j hj
  by_cases hh : j = i
  · simpa [hh] using he
  simpa [hh] using h j (by simp [hh,hj])

theorem Sequential.separates (h : Sequential M S a) (hx : Outside S a x)
    (hy : Outside S a y) (hne : x ≠ y) : ∃ i ∈ S, x i ≠ y i ∧ M x i = M y i := by
  induction h with
  | done a =>
    exact (hne (funext fun j => (hx j (notMem_empty _)).trans (hy j (notMem_empty _)).symm)).elim
  | @step s i hi a c hc _ ih =>
    by_cases he : x i = y i
    · obtain ⟨j,hj,h⟩ := ih (x i) ((outside_update hi).mpr ⟨hx,rfl⟩)
        ((outside_update hi).mpr ⟨hy,he.symm⟩)
      exact ⟨j,mem_insert_of_mem hj,h⟩
    exact ⟨i,mem_insert_self _ _,he,(hc x hx).trans (hc y hy).symm⟩

theorem Sequential.separated [Fintype I] (h : Sequential M univ a) : Separated M := by
  intro x y he
  obtain ⟨i,_,hh⟩ := h.separates (x := x) (y := y) (by simp [Outside]) (by simp [Outside]) he
  exact ⟨i,hh⟩

variable [Fintype I] [Fintype Z]

def subbill (w : C → Z → ℚ) (M : (I → Z) → I → C)
    (k p : ℚ) (S : Finset I) (a : I → Z) :=
  ∑ x ∈ univ.filter (Outside S a), max (p * ∏ j ∈ S, w (M x j) (x j) - k) 0

theorem subbill_zero (w : C → Z → ℚ) (M : (I → Z) → I → C) (k p : ℚ) (a : I → Z) :
    subbill w M k p ∅ a = max (p-k) 0 := by
  have he : univ.filter (Outside ∅ a) = {a} := by
    ext x
    simp [Outside,funext_iff]
  simp [subbill,he]

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
