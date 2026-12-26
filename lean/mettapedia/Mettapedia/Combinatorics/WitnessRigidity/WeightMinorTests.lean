import Mettapedia.Combinatorics.WitnessRigidity.WeightMinorBoard

/-!
# What the selected minors observe

Over an arbitrary field, provided the point values are nonzero and
the common factor is admissible, keeping all the selected nontrivial
minors nonsingular is equivalent to injectivity of subset products.
The converse assertion concerns these selected minors only.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WeightMinor
open Matrix Equiv Equiv.Perm Finset

variable {k : ℕ} {K L : Type*} [Field K] [Field L]

def sideSet (s : Fin k → Choice) (b : Bool) : Finset (Fin k) :=
  univ.filter fun i => s i = some b

def product (x : Var k → K) (S : Finset (Fin k)) := ∏ i ∈ S, x (some i)

def Faithful (x : Var k → K) := Function.Injective (product x)

def Regular (x : Var k → K) := x none ≠ 1 ∧ (dense k (x none)).det ≠ 0

def Tests (x : Var k → K) : Prop :=
  ∀ s : Fin k → Choice, sideSet s true ≠ sideSet s false →
    ((evaluate x).submatrix (select s) id).rank = Fintype.card (Col k)

def Keeps (x : Var k → K) (y : Var k → L) : Prop :=
  ∀ f : Col k → Row k, Function.Injective f →
    ((evaluate x).submatrix f id).rank ≤ ((evaluate y).submatrix f id).rank

theorem picked_prod (x : Var k → K) (s : Fin k → Choice) (b : Bool) :
    (∏ i, picked x s b i) = product x (sideSet s b) := by
  simp only [product, picked, sideSet, prod_filter]

theorem passes (size : 2 ≤ k) (even : Even k) {x : Var k → K}
    (reg : Regular x) (inj : Faithful x) : Tests x := by
  intro s ne
  apply rank_of_det_ne_zero
  rw [selected_det size even, picked_prod, picked_prod]
  exact mul_ne_zero reg.2 (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr reg.1))
    (sub_ne_zero.mpr (inj.ne ne)))

theorem Keeps.tests {x : Var k → K} {y : Var k → L} (h : Keeps x y)
    (source : Tests x) : Tests y := by
  intro s ne
  apply Nat.le_antisymm (rank_le_card_width _)
  rw [← source s ne]
  exact h _ (selected_injective s)

def compareSets (S T : Finset (Fin k)) (i : Fin k) : Choice :=
  if i ∈ S \ T then some true else if i ∈ T \ S then some false else none

theorem compare_left (S T : Finset (Fin k)) :
    sideSet (compareSets S T) true = S \ T := by
  ext i
  simp [sideSet, compareSets]

theorem compare_right (S T : Finset (Fin k)) :
    sideSet (compareSets S T) false = T \ S := by
  ext i
  simp [sideSet, compareSets]
  split_ifs <;> simp_all

theorem product_difference {x : Var k → K} (nz : ∀ i, x (some i) ≠ 0)
    {S T : Finset (Fin k)} (eq : product x S = product x T) :
    product x (S \ T) = product x (T \ S) := by
  unfold product at *
  apply mul_right_cancel₀
    (show (∏ i ∈ T, x (some i)) ≠ 0 from prod_ne_zero_iff.mpr fun i _ => nz i)
  conv_rhs => rw [eq.symm]
  rw [← prod_union disjoint_sdiff_self_left, ← prod_union disjoint_sdiff_self_left,
    sdiff_union_self_eq_union, sdiff_union_self_eq_union, union_comm]

theorem Tests.faithful {x : Var k → K} (h : Tests x) (size : 2 ≤ k) (even : Even k)
    (nz : ∀ i, x (some i) ≠ 0) : Faithful x := by
  intro S T eq
  by_contra diff
  have ne : sideSet (compareSets S T) true ≠ sideSet (compareSets S T) false := by
    rw [compare_left, compare_right]
    intro same
    apply diff
    ext i
    have e : i ∈ S \ T ↔ i ∈ T \ S := by rw [same]
    simp only [mem_sdiff] at e
    tauto
  have nonzero := det_ne_of_rank (h _ ne)
  rw [selected_det size even, picked_prod, picked_prod, compare_left, compare_right,
    product_difference nz eq, sub_self, mul_zero, mul_zero] at nonzero
  exact nonzero rfl

theorem tests_iff {x : Var k → K} (size : 2 ≤ k) (even : Even k)
    (reg : Regular x) (nz : ∀ i, x (some i) ≠ 0) :
    Tests x ↔ Faithful x :=
  ⟨fun h => h.faithful size even nz, passes size even reg⟩

end Mettapedia.Combinatorics.WitnessRigidity.WeightMinor
