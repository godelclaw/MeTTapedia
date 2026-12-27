import Mettapedia.Combinatorics.WitnessRigidity.MarkedTableGroups

/-!
# The rank ceiling and its simultaneous interpolation criterion
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedTable
open Finset DynamicCover Profile MarkedLists TableRestriction
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {A : Finset V}
variable {P : (V → Colour) → Prop} {y : V → Colour}
open TaggedWitness Priced
variable [Fintype V] {K : Type*} [Field K]

def capacity (A : Finset V) := 3^A.card * 2^(Fintype.card V - A.card)

theorem rest_size (A : Finset V) : Fintype.card (Rest A) = Fintype.card V - A.card := by
  simp [Rest]

theorem capacity_eq (A : Finset V) :
    capacity A = ∑ _ : Tag A, 2^Fintype.card (Rest A) := by
  simp [capacity,Tag,Colour]

theorem grid_bound [DecidableEq V] (zero : (2:K) = 0) (P : (V → Colour) → Prop) :
    (table K (BinaryGrid.accept P)).rank ≤ 2^Fintype.card V := by
  convert BinaryGrid.upper zero P using 2

theorem grid_full [DecidableEq V] (zero : (2:K) = 0) (P : (V → Colour) → Prop) :
    (table K (BinaryGrid.accept P)).rank = 2^Fintype.card V ↔ BinaryGrid.Determines K P := by
  convert BinaryGrid.determined zero P using 3

theorem rank_cap (zero : (2:K) = 0) (A : Finset V) (P : (V → Colour) → Prop) :
    (table K (test A P)).rank ≤ capacity A := by
  rw [split_rank,capacity_eq]
  apply sum_le_sum
  intro c _
  exact grid_bound zero (group P c)

theorem rank_iff (zero : (2:K) = 0) :
    (table K (test A P)).rank = capacity A ↔
      ∀ c : Tag A, BinaryGrid.Determines K (group P c) := by
  have bound (c : Tag A) (_ : c ∈ univ) :
      (table K (BinaryGrid.accept (group P c))).rank ≤ 2^Fintype.card (Rest A) :=
    grid_bound zero (group P c)
  rw [split_rank,capacity_eq,sum_eq_sum_iff_of_le bound]
  simp only [mem_univ,forall_const,grid_full zero]

theorem price_cap {L : Type*} [LinearOrder L] (p : Menu A → L) :
    width (test A P) (fixed p) univ ≤ capacity A :=
  (SpokeFit.ordered_bound (fits_table (ZMod 2) _) p).trans (rank_cap (by decide) _ _)

theorem mask_extension (zero : (2:K) = 0) (full : BinaryGrid.Determines K P)
    (x : V → Colour) : ∃ y, BinaryGrid.accept P x y := by
  by_contra! no
  have off (y) (hy : P y) : (∏ i, MenuForce.neq K (x i) (y i)) = 0 := by
    rw [MenuForce.product]
    exact ite_eq_right (fun test => no y ⟨hy,test⟩)
  have impossible := full _ (BinaryGrid.mask zero x univ) off (fun i => shade (x i) true)
  have diff (i) : shade (x i) true ≠ x i := (shade_range _ _).mpr ⟨_,rfl⟩
  simp [MenuForce.neq,diff] at impossible

theorem extend_of_rank (zero : (2:K) = 0)
    (full : (table K (test A (Proper E))).rank = capacity A) : Extend E A := by
  intro x
  have yes := (rank_iff zero).mp full (tag A x)
  obtain ⟨z,hz,diff⟩ := mask_extension zero yes (tail A x)
  refine ⟨put (tag A x) z,hz,?_,?_⟩
  · intro i hi
    simp [put,tag,hi]
  intro i hi
  simpa [put,tail,hi] using diff ⟨i,hi⟩

end Mettapedia.Combinatorics.WitnessRigidity.MarkedTable
