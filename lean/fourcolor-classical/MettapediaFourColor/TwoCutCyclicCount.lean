import MettapediaFourColor.GraphFaceSideSpokes

/-!
# Counting cyclic stars split by two marked spokes

The side flags are constant between the cut spokes. These small cyclic
incidence arguments count retained darts; they do not enumerate graphs,
colourings or boundary repair states.
-/
namespace FourColor.TwoCutCyclicCount

noncomputable section
attribute [local instance] Classical.propDecidable

theorem six_four (flag : Fin 6 → Prop)
    (changes : ∀ i : Fin 6,
      ((flag i ∧ ¬ flag (i+1)) ∨ (flag (i+1) ∧ ¬ flag i)) ↔ i = 1 ∨ i = 4) :
    (Finset.univ.filter (fun i : Fin 6 => flag i ∨ flag (i+1))).card = 4 := by
  have same (i : Fin 6) (first : i ≠ 1) (second : i ≠ 4) : flag i ↔ flag (i+1) := by
    have missing : ¬ ((flag i ∧ ¬ flag (i+1)) ∨ (flag (i+1) ∧ ¬ flag i)) := by
      rw [changes i]
      exact not_or.mpr ⟨first,second⟩
    tauto
  have a : flag 0 ↔ flag 1 := same 0 (by decide) (by decide)
  have b : flag 2 ↔ flag 3 := same 2 (by decide) (by decide)
  have c : flag 3 ↔ flag 4 := same 3 (by decide) (by decide)
  have e : flag 5 ↔ flag 0 := same 5 (by decide) (by decide)
  have mixed : (flag 1 ∧ ¬ flag 2) ∨ (flag 2 ∧ ¬ flag 1) :=
    (changes 1).mpr (Or.inl rfl)
  clear same changes
  rcases mixed with selected | opposite
  · have equality : Finset.univ.filter (fun i : Fin 6 => flag i ∨ flag (i+1)) =
        {0,1,4,5} := by
      ext i
      fin_cases i <;> simp_all
    rw [equality]
    decide +kernel
  · have equality : Finset.univ.filter (fun i : Fin 6 => flag i ∨ flag (i+1)) =
        {1,2,3,4} := by
      ext i
      fin_cases i <;> simp_all
    rw [equality]
    decide +kernel

theorem ten_arcs (flag : Fin 10 → Prop) (q : Fin 10)
    (places : q = 3 ∨ q = 5 ∨ q = 7)
    (changes : ∀ i : Fin 10,
      ((flag i ∧ ¬ flag (i+1)) ∨ (flag (i+1) ∧ ¬ flag i)) ↔ i = 0 ∨ i = q) :
    let count := (Finset.univ.filter (fun i : Fin 10 => flag i ∨ flag (i+1))).card
    count = 4 ∨ count = 6 ∨ count = 8 := by
  have same (i : Fin 10) (first : i ≠ 0) (second : i ≠ q) : flag i ↔ flag (i+1) := by
    have missing : ¬ ((flag i ∧ ¬ flag (i+1)) ∨ (flag (i+1) ∧ ¬ flag i)) := by
      rw [changes i]
      exact not_or.mpr ⟨first,second⟩
    tauto
  have mixed : (flag 0 ∧ ¬ flag 1) ∨ (flag 1 ∧ ¬ flag 0) :=
    (changes 0).mpr (Or.inl rfl)
  clear changes
  rcases places with rfl | rfl | rfl
  · have a : flag 1 ↔ flag 2 := same 1 (by decide) (by decide)
    have b : flag 2 ↔ flag 3 := same 2 (by decide) (by decide)
    have c : flag 4 ↔ flag 5 := same 4 (by decide) (by decide)
    have d : flag 5 ↔ flag 6 := same 5 (by decide) (by decide)
    have e : flag 6 ↔ flag 7 := same 6 (by decide) (by decide)
    have f : flag 7 ↔ flag 8 := same 7 (by decide) (by decide)
    have g : flag 8 ↔ flag 9 := same 8 (by decide) (by decide)
    have h : flag 9 ↔ flag 0 := same 9 (by decide) (by decide)
    clear same
    rcases mixed with selected | opposite
    · have equality : Finset.univ.filter (fun i : Fin 10 => flag i ∨ flag (i+1)) =
          {0,3,4,5,6,7,8,9} := by
        ext i
        fin_cases i <;> simp_all
      exact Or.inr (Or.inr (by rw [equality]; decide +kernel))
    · have equality : Finset.univ.filter (fun i : Fin 10 => flag i ∨ flag (i+1)) =
          {0,1,2,3} := by
        ext i
        fin_cases i <;> simp_all
      exact Or.inl (by rw [equality]; decide +kernel)
  · have a : flag 1 ↔ flag 2 := same 1 (by decide) (by decide)
    have b : flag 2 ↔ flag 3 := same 2 (by decide) (by decide)
    have c : flag 3 ↔ flag 4 := same 3 (by decide) (by decide)
    have d : flag 4 ↔ flag 5 := same 4 (by decide) (by decide)
    have e : flag 6 ↔ flag 7 := same 6 (by decide) (by decide)
    have f : flag 7 ↔ flag 8 := same 7 (by decide) (by decide)
    have g : flag 8 ↔ flag 9 := same 8 (by decide) (by decide)
    have h : flag 9 ↔ flag 0 := same 9 (by decide) (by decide)
    clear same
    rcases mixed with selected | opposite
    · have equality : Finset.univ.filter (fun i : Fin 10 => flag i ∨ flag (i+1)) =
          {0,5,6,7,8,9} := by
        ext i
        fin_cases i <;> simp_all
      exact Or.inr (Or.inl (by rw [equality]; decide +kernel))
    · have equality : Finset.univ.filter (fun i : Fin 10 => flag i ∨ flag (i+1)) =
          {0,1,2,3,4,5} := by
        ext i
        fin_cases i <;> simp_all
      exact Or.inr (Or.inl (by rw [equality]; decide +kernel))
  · have a : flag 1 ↔ flag 2 := same 1 (by decide) (by decide)
    have b : flag 2 ↔ flag 3 := same 2 (by decide) (by decide)
    have c : flag 3 ↔ flag 4 := same 3 (by decide) (by decide)
    have d : flag 4 ↔ flag 5 := same 4 (by decide) (by decide)
    have e : flag 5 ↔ flag 6 := same 5 (by decide) (by decide)
    have f : flag 6 ↔ flag 7 := same 6 (by decide) (by decide)
    have g : flag 8 ↔ flag 9 := same 8 (by decide) (by decide)
    have h : flag 9 ↔ flag 0 := same 9 (by decide) (by decide)
    clear same
    rcases mixed with selected | opposite
    · have equality : Finset.univ.filter (fun i : Fin 10 => flag i ∨ flag (i+1)) =
          {0,7,8,9} := by
        ext i
        fin_cases i <;> simp_all
      exact Or.inl (by rw [equality]; decide +kernel)
    · have equality : Finset.univ.filter (fun i : Fin 10 => flag i ∨ flag (i+1)) =
          {0,1,2,3,4,5,6,7} := by
        ext i
        fin_cases i <;> simp_all
      exact Or.inr (Or.inr (by rw [equality]; decide +kernel))

end
end FourColor.TwoCutCyclicCount
