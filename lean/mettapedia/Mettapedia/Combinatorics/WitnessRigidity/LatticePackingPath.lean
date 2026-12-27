import Mettapedia.Combinatorics.WitnessRigidity.LatticePackingStability
import Mathlib.Algebra.Order.Group.Int

/-!
# Sharpness on adjacent pairs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LatticePacking
open Finset
open scoped Classical

noncomputable section

namespace Path

def edge (i : ℕ) : Finset ℕ := {i, i+1}

def capacity (r : Bool) (v : ℕ) : ℤ := if v = 0 ∧ r = false then 0 else 1

def pulse (r : Bool) : ℕ → ℤ
  | 0 => capacity r 0
  | i+1 => 1 - pulse r i

theorem order_compatible {A B : Type*} [LinearOrder A] (d : A → Finset B)
    (h : ∀ {i j k}, i ≤ j → j ≤ k → ∀ {v}, v ∈ d i → v ∈ d k → v ∈ d j) :
    Compatible d := by
  refine ⟨?_,?_,h⟩
  · intro i j
    rcases le_total i j with g|g
    · rw [inf_eq_left.mpr g]; exact subset_union_left
    · rw [inf_eq_right.mpr g]; exact subset_union_right
  · intro i j
    rcases le_total i j with g|g
    · rw [sup_eq_right.mpr g]; exact subset_union_right
    · rw [sup_eq_left.mpr g]; exact subset_union_left

theorem compatible : Compatible edge := by
  apply order_compatible
  · intro i j k h h' v hi hk
    simp [edge] at hi hk ⊢
    omega

theorem closed (n : ℕ) : Closed (range n) := by
  constructor <;> intro i hi j hj <;> rcases le_total i j with h|h
  · rwa [inf_eq_left.mpr h]
  · rwa [inf_eq_right.mpr h]
  · rwa [sup_eq_right.mpr h]
  · rwa [sup_eq_left.mpr h]

theorem binary (r : Bool) (i : ℕ) : pulse r i = 0 ∨ pulse r i = 1 := by
  induction i with
  | zero => cases r <;> simp [pulse,capacity]
  | succ i ih => rw [pulse]; omega

theorem pack (r : Bool) (n : ℕ) : Packing (range n) edge (capacity r) (range n) (pulse r) := by
  have hn : ∀ i, 0 ≤ pulse r i := fun i => by have := binary r i; omega
  refine ⟨Subset.rfl,fun x _ => hn x,?_⟩
  intro v
  cases v with
  | zero =>
    unfold usage
    refine le_trans (b := ∑ i ∈ ({0} : Finset ℕ), pulse r i)
      (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hn i)) ?_
    · intro i hi
      simp [edge] at hi ⊢
      exact hi.2.symm
    · rw [sum_singleton,pulse]
  | succ v =>
    unfold usage
    refine le_trans (b := ∑ i ∈ ({v,v+1} : Finset ℕ), pulse r i)
      (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hn i)) ?_
    · intro i hi
      simp [edge] at hi ⊢
      omega
    · simp [pulse,capacity]

theorem cover (r : Bool) (n : ℕ) :
    ∃ c : Finset ℕ, c ⊆ range n ∧ Hits (range n) edge c ∧
      ∑ i ∈ range n, pulse r i = ∑ v ∈ c, capacity r v := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact ⟨∅,by simp,by simp [Hits],by simp⟩
    | 1 => exact ⟨{0},by simp,by simp [Hits,edge],by simp [pulse]⟩
    | k+2 =>
      obtain ⟨c,hc,hit,cost⟩ := ih k (by omega)
      have ne : k+1 ∉ c := fun h => by have := mem_range.mp (hc h); omega
      refine ⟨insert (k+1) c,?_,?_,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|h
        · simp
        · exact mem_range.mpr (by have := mem_range.mp (hc h); omega)
      · intro i hi
        by_cases h : i < k
        · obtain ⟨v,hv,hvi⟩ := hit i (mem_range.mpr h)
          exact ⟨v,mem_insert_of_mem hv,hvi⟩
        · refine ⟨k+1,mem_insert_self _ _,?_⟩
          simp [edge] at hi ⊢
          omega
      · rw [sum_range_succ,sum_range_succ,sum_insert ne,cost,pulse]
        have hh : capacity r (k+1) = 1 := by simp [capacity]
        omega

theorem extremal (r : Bool) (n : ℕ) :
    Canonical (range n) edge (capacity r) (range n) (pulse r) := by
  refine ⟨pack r n,fun x _ y _ => le_total x y,fun x => ?_⟩
  let k := min n (x+1)
  have he : @Finset.filter ℕ (· ≤ x) (fun _ => Classical.propDecidable _) (range n) = range k := by
    ext y
    simp [k]
    omega
  obtain ⟨c,_,hit,cost⟩ := cover r k
  exact ⟨c,by rw [he]; exact hit,by rw [cdf,he]; exact cost⟩

theorem flip (i : ℕ) : pulse true i + pulse false i = 1 := by
  induction i with
  | zero => simp [pulse,capacity]
  | succ i ih => rw [pulse,pulse]; omega

/-- Only capacity zero changes. Every atom in the range moves by one unit. -/
theorem sharp (n : ℕ) :
    (∀ v ≠ 0, capacity true v = capacity false v) ∧
    capacity true 0 - capacity false 0 = 1 ∧
    ∀ t w t' w', Canonical (range n) edge (capacity true) t w →
      Canonical (range n) edge (capacity false) t' w' →
      ∀ i < n, atom t w i - atom t' w' i = 1 ∨ atom t' w' i - atom t w i = 1 := by
  refine ⟨fun v hv => by simp [capacity,hv],by simp [capacity],?_⟩
  intro t w t' w' h h' i hi
  rw [h.unique (extremal true n),h'.unique (extremal false n)]
  simp only [atom,mem_range,ite_eq_left hi]
  have := flip i
  have := binary true i
  omega

end Path

end

end Mettapedia.Combinatorics.WitnessRigidity.LatticePacking
