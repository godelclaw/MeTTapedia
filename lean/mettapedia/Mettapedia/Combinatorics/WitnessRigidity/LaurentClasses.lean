import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Row partitions and projective observations

A class is measured by the rank of the full rows on it. Selecting
spanning columns preserves this rank simultaneously on all classes.
A constant quotient on two globally nonparallel columns always gives
strict rank decrease, even for a nonspanning selection.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Laurent
open Matrix Submodule

variable {K I R J : Type*} [Field K] [Fintype J] {d k : ℕ}

noncomputable def height (M : Matrix R J K) (S : Set R) :=
  (M.submatrix (fun r : S => r.val) id).rank

def Partition (M : Matrix R J K) (d k : ℕ) :=
  ∃ tag : R → Fin k, ∀ i, height M {r | tag r = i} ≤ d

def Distinct (M : Matrix R J K) (s : I → J) :=
  ∀ i j, i ≠ j → ∀ q : K, ¬ ∀ r, M r (s i) = q * M r (s j)

theorem height_mono {M : Matrix R J K} {S T : Set R} (h : S ⊆ T) :
    height M S ≤ height M T :=
  rank_submatrix_le (M.submatrix (fun r : T => r.val) id)
    (fun r : S => (⟨r.val,h r.property⟩ : T)) id

theorem partition_of_cover [Fintype I] {M : Matrix R J K} (S : I → Set R)
    (cover : ∀ r, ∃ i, r ∈ S i) (bound : ∀ i, height M (S i) ≤ d)
    (room : Fintype.card I ≤ k) : Partition M d k := by
  classical
  choose t ht using cover
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin k) by simpa)
  refine ⟨fun r => e (t r), fun j => ?_⟩
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := hj
    refine le_trans (height_mono ?_) (bound i)
    intro r hr
    exact e.injective (show e (t r) = e i from hr) ▸ ht r
  · let U := {r | e (t r) = j}
    have : IsEmpty U := ⟨fun r => hj ⟨t r, r.property⟩⟩
    let _ : Fintype U := Fintype.ofIsEmpty
    exact (rank_le_card_height (M.submatrix (fun r : U => r.val) id)).trans (by simp)

theorem spanning [Finite R] [Fintype I] {M : Matrix R J K} {s : I → J}
    (h : (M.submatrix id s).rank = M.rank) (S : Set R) :
    height M S = height (M.submatrix id s) S := by
  rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols] at h
  have eq : span K (Set.range (M.submatrix id s).col) = span K (Set.range M.col) := by
    refine eq_of_le_of_finrank_le (span_mono ?_) h.ge
    rintro _ ⟨i,rfl⟩
    exact ⟨s i, rfl⟩
  let f := LinearMap.funLeft K K (fun r : S => r.val)
  have pick (x : Matrix R J K) :
      height x S = Module.finrank K (Submodule.map f (span K (Set.range x.col))) := by
    rw [height, rank_eq_finrank_span_cols, map_span, ← Set.range_comp]
    rfl
  rw [pick, ← eq, height, rank_eq_finrank_span_cols, map_span, ← Set.range_comp]
  rfl

variable [Finite R] {M : Matrix R J K}

theorem Distinct.drop {s : I → J} (apart : Distinct M s)
    {i j : I} (ne : i ≠ j) (q : K) {S : Set R}
    (eq : ∀ r ∈ S, M r (s i) = q * M r (s j)) : height M S < M.rank := by
  rw [height, rank_eq_finrank_span_row, rank_eq_finrank_span_row]
  apply finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (span_mono ?_) ?_
  · rintro _ ⟨r,rfl⟩
    exact ⟨r.val, rfl⟩
  · let f : (J → K) →ₗ[K] K := LinearMap.proj (s i) - q • LinearMap.proj (s j)
    have inside : span K (Set.range (M.submatrix (fun r : S => r.val) id).row) ≤
        LinearMap.ker f := by
      apply span_le.mpr
      rintro _ ⟨r,rfl⟩
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (eq r r.property))
    intro full
    apply apart i j ne q
    intro r
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (inside (full
      (subset_span (Set.mem_range_self (f := M.row) r)))))

/-- Every part of a union of rays contributes at most one dimension. -/
theorem ray_bound [Fintype I] (S : Set R) (t : S → I)
    (h : ∀ x y : S, t x = t y → ∃ q : K, M.row x = q • M.row y) :
    height M S ≤ Fintype.card I := by
  classical
  let v (i : I) := if hi : ∃ x, t x = i then M.row hi.choose else 0
  rw [height, rank_eq_finrank_span_row]
  refine le_trans (Submodule.finrank_mono ?_) (finrank_range_le_card v)
  apply span_le.mpr
  rintro _ ⟨r,rfl⟩
  have hit : ∃ x, t x = t r := ⟨r,rfl⟩
  obtain ⟨q,eq⟩ := h r hit.choose hit.choose_spec.symm
  have mem : v (t r) ∈ span K (Set.range v) := subset_span (Set.mem_range_self _)
  rw [show v (t r) = M.row hit.choose by simp only [v, dite_eq_left hit]] at mem
  change M.row r.val ∈ span K (Set.range v)
  rw [eq]
  exact smul_mem _ _ mem

end Mettapedia.Combinatorics.WitnessRigidity.Laurent
