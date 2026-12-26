import Mettapedia.Combinatorics.WitnessRigidity.MonicRank

/-!
# An exponent-only criterion for the rank-two threshold

Changing the base field can alter ranks. For coefficient-one
monomial matrices it cannot move a rank through the threshold two.
Everything needed to test this threshold consists of rectangular
equalities of exponent sums.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Monic
open Matrix Laurent Submodule

variable {F I R J : Type*} [Field F] [Fintype J]

theorem directions {M : Matrix R J F} {n : ℕ} (size : n ≤ M.rank) :
    ∃ f : Fin n → J, Distinct M f := by
  classical
  obtain ⟨T, a, inj, sp, li⟩ := exists_linearIndependent' F M.col
  let _ := Fintype.ofInjective a inj
  rw [rank_eq_finrank_span_cols, ← sp, finrank_span_eq_card li] at size
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card T by simpa)
  refine ⟨a ∘ b, ?_⟩
  intro i j ne q eq
  apply li.notMem_span (b i)
  have e : (M.col ∘ a) (b i) = q • (M.col ∘ a) (b j) := funext eq
  rw [e]
  exact smul_mem _ _ (subset_span ⟨b j, b.injective.ne ne.symm, rfl⟩)

variable {Γ : Type*} [AddCommGroup Γ] (K : Type*) [Field K]

def Different (u : R → J → Γ) (s : I → J) :=
  ∀ i j, i ≠ j → ∃ x y, u x (s i) + u y (s j) ≠ u x (s j) + u y (s i)

theorem entry_injective : Function.Injective (entry K : Γ → Frac K Γ) := by
  classical
  intro a b eq
  have e : X K a = X K b := IsFractionRing.injective _ _ eq
  by_contra ne
  have z := congrArg (fun p : AddMonoidAlgebra K Γ => p.coeff b) e
  simp [X, ne] at z

variable [UniqueSums Γ] {u : R → J → Γ}

omit [Fintype J] in
theorem distinct_iff {s : I → J} :
    Distinct (matrix K u) s ↔ Different u s := by
  constructor
  · intro h i j ne
    by_contra! e
    by_cases hr : Nonempty R
    · obtain ⟨y⟩ := hr
      apply h i j ne (entry K (u y (s i)) / entry K (u y (s j)))
      intro x
      simp only [matrix, of_apply, div_mul_eq_mul_div, eq_div_iff (entry_ne K (u y (s j)))]
      rw [mul_comm (entry K (u y (s i))), ← entry_add, ← entry_add, e]
    · exact h i j ne 0 (fun x => (hr ⟨x⟩).elim)
  · intro h i j ne q eq
    obtain ⟨x,y,diff⟩ := h i j ne
    apply diff
    apply entry_injective K
    simp only [matrix, of_apply] at eq
    rw [entry_add, entry_add, eq x, eq y]
    ring

variable [IsAddTorsionFree Γ] [Finite R]

theorem criterion :
    (matrix K u).rank ≤ 2 ↔
      (¬ ∃ r : Fin 3 → R, Different (fun j v => u v j) r) ∨
      (¬ ∃ s : Fin 3 → J, Different u s) := by
  constructor
  · intro h
    rcases rank_two K h with rows | cols
    · exact .inl fun ⟨r, hr⟩ => rows ⟨r,(distinct_iff K).mpr hr⟩
    · exact .inr fun ⟨s, hs⟩ => cols ⟨s,(distinct_iff K).mpr hs⟩
  · intro h
    by_contra! big
    let _ := Fintype.ofFinite R
    rcases h with rows | cols
    · rw [← rank_transpose] at big
      obtain ⟨r,hr⟩ := directions (n := 3) big
      exact rows ⟨r,(distinct_iff K (u := fun j v => u v j)).mp hr⟩
    · obtain ⟨s,hs⟩ := directions (n := 3) big
      exact cols ⟨s,(distinct_iff K).mp hs⟩

theorem field_independence (L : Type*) [Field L] (u : R → J → Γ) :
    (matrix K u).rank ≤ 2 ↔ (matrix L u).rank ≤ 2 :=
  (criterion K).trans (criterion L).symm

end Mettapedia.Combinatorics.WitnessRigidity.Monic
