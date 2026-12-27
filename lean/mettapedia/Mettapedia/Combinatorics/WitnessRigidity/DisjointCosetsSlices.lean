import Mettapedia.Combinatorics.WitnessRigidity.DisjointCosetsNecessary

/-!
# Slicing a Boolean configuration

No row other than the all-ones row can be constant on as many columns
as the dimension. The same restriction applies to pairwise agreement
and disagreement.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DisjointCosets
open Finset Matrix MvPolynomial PrimitiveRows WideMinors TightWeights ReachableRows
open scoped Classical

variable {r : ℕ} {σ K H I J : Type*}

variable [Field K] {a : ℕ} {D : Table a (Fin r) K} {i j h : Fin a}

def IndependentColumns (D : Table a (Fin r) K) :=
  ∀ c : Fin a → Fin r, Function.Injective c → minors D c ≠ 0

theorem few (full : IndependentColumns D) (s : Finset (Fin r))
    (bad : ∀ c : Fin a → Fin r, (∀ l, c l ∈ s) → minors D c = 0) : s.card < a := by
  by_contra! le
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin a) ≤ Fintype.card s from by simpa using le)
  exact full (fun i => (f i).val) (Subtype.val_injective.comp f.injective)
    (bad _ fun i => (f i).property)

theorem slice (full : IndependentColumns D) (one : D h = 1) (ih : i ≠ h)
    (bits : binary (D i)) :
    let s := univ.filter (fun l => D i l = 0)
    s.card < a ∧ sᶜ.card < a := by
  intro s
  constructor
  · apply few full
    intro c sub
    exact det_eq_zero_of_row_eq_zero i (fun l => (mem_filter.mp (sub l)).2)
  apply few full
  intro c sub
  apply det_zero_of_row_eq ih
  funext l
  have ne : D i (c l) ≠ 0 := by simpa [s] using sub l
  simp [one,(bits _).resolve_left ne]

theorem Cube.bound (cube : Cube K a r) (ha : 2 ≤ a) : r ≤ 2*(a-1) := by
  obtain ⟨B,⟨h,one⟩,bits,full⟩ := cube
  have : Nontrivial (Fin a) := Fin.nontrivial_iff_two_le.mpr ha
  obtain ⟨i,ih⟩ := exists_ne h
  obtain ⟨le,ge⟩ := slice full one ih (bits i)
  rw [card_compl,Fintype.card_fin] at ge
  omega

theorem pair_slice (full : IndependentColumns D) (one : D h = 1)
    (ih : i ≠ h) (jh : j ≠ h) (ij : i ≠ j)
    (bits : ∀ k, binary (D k)) :
    let s := univ.filter (fun l => D i l = D j l)
    s.card < a ∧ sᶜ.card < a := by
  intro s
  constructor
  · apply few full
    intro c sub
    exact det_zero_of_row_eq ij (funext fun l => (mem_filter.mp (sub l)).2)
  apply few full
  intro c sub
  let M := D.submatrix id c
  have eq : M h = M i + M j := by
    funext l
    have ne : D i (c l) ≠ D j (c l) := by simpa [s] using sub l
    rcases bits i (c l) with hi | hi <;> rcases bits j (c l) with hj | hj <;>
      simp [M,one,hi,hj] at ne ⊢
  change M.det = 0
  rw [← updateRow_eq_self M h,eq,det_updateRow_add,det_updateRow_eq_zero ih,
    det_updateRow_eq_zero jh,add_zero]

end Mettapedia.Combinatorics.WitnessRigidity.DisjointCosets
