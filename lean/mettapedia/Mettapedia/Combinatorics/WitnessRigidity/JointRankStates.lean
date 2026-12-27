import Mettapedia.Combinatorics.WitnessRigidity.JointRankUnion

/-!
# Rank transfer through shared states with arbitrary local processing
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.JointRank
open Matrix Finset
open scoped Classical

variable {I X Y K : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
  {F : Finset (Finset I)}

noncomputable def table (K : Type*) [Field K] (R : X → Y → Prop) : Matrix X Y K :=
  Matrix.of fun x y => if R x y then 1 else 0

def Covers (F : Finset (Finset I)) (S : I → X → Y → Prop) :=
  ∀ x y, ∀ s : Finset I, (∀ i ∈ s, S i x y) → s ∈ F

def accepts (S : I → X → Y → Prop) (x : X) (y : Y) := ∃ i, S i x y

omit [Fintype X] [Fintype Y] in
theorem indicator (K : Type*) [Field K] {S : I → X → Y → Prop} (h : Covers F S) :
    table K (accepts S) = combine F (sign K) (fun i => table K (S i)) := by
  ext x y
  let v := fun i => table K (S i) x y
  have hh : Allowed F v := by
    intro s e
    apply h x y
    intro i hi
    simpa [v,table] using e i hi
  have bin (i : I) : v i = 0 ∨ v i = 1 := by
    by_cases h : S i x y <;> simp [v,table,h]
  change (if accepts S x y then (1:K) else 0) = observe F (sign K) v
  rw [exists_test hh bin]
  have e : (∃ i, v i = 1) ↔ accepts S x y := by simp [v,table,accepts]
  by_cases q : accepts S x y
  · rw [ite_eq_left q,ite_eq_left (e.mpr q)]
  rw [ite_eq_right q,ite_eq_right (mt e.mp q)]

theorem transfer (K : Type*) [Field K] {S : I → X → Y → Prop} (h : Covers F S) :
    (table K (accepts S)).rank ≤ weight F (fun i => (table K (S i)).rank) := by
  rw [indicator K h,← sign_volume K]
  apply bound

theorem transfer_le (K : Type*) [Field K] {S : I → X → Y → Prop} (h : Covers F S)
    {r : I → ℕ} (rank : ∀ i, (table K (S i)).rank ≤ r i) :
    (table K (accepts S)).rank ≤ weight F r := by
  apply (transfer K h).trans
  rw [← sign_volume K,← sign_volume K]
  exact monotone _ _ rank

theorem through (K : Type*) [Field K] {S : I → X → Y → Prop} (h : Covers F S)
    {U V : I → Type*} [∀ i, Fintype (V i)] (R : ∀ i, U i → V i → Prop)
    (left : ∀ i, X → U i) (right : ∀ i, Y → V i)
    (localize : ∀ i x y, S i x y ↔ R i (left i x) (right i y)) :
    (table K (accepts S)).rank ≤ weight F (fun i => (table K (R i)).rank) := by
  apply transfer_le K h
  intro i
  have eq : table K (S i) = (table K (R i)).submatrix (left i) (right i) := by
    ext x y
    simp [table,localize]
  rw [eq]
  apply rank_submatrix_le

end Mettapedia.Combinatorics.WitnessRigidity.JointRank
