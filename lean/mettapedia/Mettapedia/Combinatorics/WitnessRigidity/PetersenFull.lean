import Mettapedia.Combinatorics.WitnessRigidity.PetersenRank
import Mettapedia.Combinatorics.WitnessRigidity.PetersenLower
import Mathlib.Data.Fintype.Pi

/-!
# Restoring the improper assignments

Removing zero rows and columns preserves both the ordinary matrix rank
and all ordered price obstructions. We give general extension lemmas
and use them to handle the full 243 by 243 spoke matrix.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Petersen
open Matrix Finset Priced

variable {A B I J K : Type*}

/-- Any matrix that is zero outside a given rectangle has the rank of
its restriction. Repetition in the list of rows or columns is harmless. -/
theorem rank_restrict [Field K] [Fintype B] [Fintype I] [Fintype J]
    (M : Matrix A B K) (r : I → A) (c : J → B)
    (support : ∀ a b, M a b ≠ 0 → a ∈ Set.range r ∧ b ∈ Set.range c) :
    (M.submatrix r c).rank = M.rank := by
  classical
  refine le_antisymm (rank_submatrix_le M r c) ?_
  let U : Matrix A I K := of fun a i =>
    if h : a ∈ Set.range r then if h.choose = i then 1 else 0 else 0
  let V : Matrix J B K := of fun j b =>
    if h : b ∈ Set.range c then if h.choose = j then 1 else 0 else 0
  have eq : U * M.submatrix r c * V = M := by
    ext a b
    by_cases hr : a ∈ Set.range r
    · by_cases hc : b ∈ Set.range c
      · simp [-Set.mem_range, Matrix.mul_apply, U, V, hr, hc, ite_mul, mul_ite, hr.choose_spec, hc.choose_spec]
      · have z : M a b = 0 := Classical.byContradiction fun h => hc (support a b h).2
        simp [-Set.mem_range, Matrix.mul_apply, V, hc, z]
    · have z : M a b = 0 := Classical.byContradiction fun h => hr (support a b h).1
      simp [-Set.mem_range, Matrix.mul_apply, U, hr, z]
  calc
    M.rank = (U * M.submatrix r c * V).rank := congrArg Matrix.rank eq.symm
    _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem blocks_restrict [Fintype A] [Fintype I] {n k : ℕ}
    (R : A → B → Prop) (r : I → A) (c : J → B)
    (support : ∀ a b, R a b → a ∈ Set.range r ∧ b ∈ Set.range c) :
    Blocks (fun i j => R (r i) (c j)) univ n k ↔ Blocks R univ n k := by
  constructor
  · rintro ⟨p, w, x, mono, h⟩
    exact certify p (r ∘ w) (c ∘ x) ⟨fun _ _ e => mono e, h.2.2⟩
  · rintro ⟨p, w, x, mono, h⟩
    choose w' ew using fun i => (support (w i) (x i) (h.2.2.1 i)).1
    choose x' ex using fun i => (support (w i) (x i) (h.2.2.1 i)).2
    refine certify p w' x' ⟨fun _ _ e => mono e, fun i => ?_, fun i j he e => ?_⟩
    · dsimp only
      rw [ew, ex]
      exact h.2.2.1 i
    · dsimp only at e
      rw [ew, ex] at e
      exact h.2.2.2 i j he e

instance (x y : Side) : Decidable (Proper x y) := by unfold Proper; infer_instance

def full (K : Type*) [Zero K] [One K] : Matrix Side Side K :=
  of (fun x y => if Proper x y then 1 else 0)

theorem supported (a b : Side) (h : Proper a b) :
    a ∈ Set.range outer ∧ b ∈ Set.range inner :=
  ⟨⟨_, outer_complete _ h.1⟩, ⟨_, inner_complete _ h.2.1⟩⟩

theorem full_blocks {n k : ℕ} : Blocks edge univ n k ↔ Blocks Proper univ n k := by
  have e : edge = fun i j => Proper (outer i) (inner j) :=
    funext fun i => funext fun j => propext (edge_iff i j)
  rw [e]
  exact blocks_restrict Proper outer inner supported

theorem full_rank_eq (K : Type*) [Field K] : (full K).rank = (incidence K).rank := by
  have e : incidence K = (full K).submatrix outer inner := by
    ext i j
    simp [incidence, full, edge_iff]
  rw [e]
  exact (rank_restrict _ _ _ (fun a b ne => supported a b (by
    by_contra h
    exact ne (by simp [full, h])))).symm

theorem full_rank (K : Type*) [Field K] [DecidableEq K] :
    (full K).rank = if (5 : K) = 0 then 24 else if (2 : K) = 0 then 26 else 27 :=
  (full_rank_eq K).trans (field_rank K)

end Mettapedia.Combinatorics.WitnessRigidity.Petersen
