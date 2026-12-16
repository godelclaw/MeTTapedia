import Mettapedia.Combinatorics.WitnessRigidity.LayerCube

/-!
# Exact averaging on a block of equal weights

When a whole row of Pascal's triangle is nonzero in the field,
replace a block by a single count. Only the layer cardinalities
are divided out. The block size may exceed the characteristic.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LayerClosure

variable {K : Type*} [Field K] {n w : ℕ}

/-- The nonvanishing needed for this particular projection. -/
def Regular (K : Type*) [Field K] (n : ℕ) := ∀ j ≤ n, (n.choose j : K) ≠ 0

def count (x : Finset (Fin n)) : Fin (n+1) :=
  ⟨x.card,Nat.lt_succ_iff.mpr (by simpa using card_le_univ x)⟩

def expand (K : Type*) [Field K] (x : Finset (Fin n)) (j : Fin (n+1)) : K :=
  if count x = j then 1 else 0

def average (K : Type*) [Field K] (j : Fin (n+1)) (x : Finset (Fin n)) : K :=
  if count x = j then (n.choose j.val : K)⁻¹ else 0

theorem layer_eq (j : Fin (n+1)) :
    (univ.filter fun x : Finset (Fin n) => count x = j) = univ.powersetCard j.val := by
  ext x
  simp [count,mem_powersetCard,Fin.ext_iff]

theorem averaged_sum (j : Fin (n+1)) (f : Finset (Fin n) → K) :
    (∑ x, average K j x * f x) =
      (n.choose j.val : K)⁻¹ * ∑ x ∈ univ.powersetCard j.val, f x := by
  simp only [average,ite_mul,zero_mul,← sum_filter,layer_eq,mul_sum]

theorem Regular.unit (h : Regular K n) (j : Fin (n+1)) : ∑ x, average K j x = 1 := by
  have b := averaged_sum j (fun _ => (1:K))
  simpa [card_powersetCard,h j.val (Nat.le_of_lt_succ j.isLt)] using b

theorem layer_count_monomial (K : Type*) [Field K] (t : Finset (Fin n)) (j : ℕ) :
    ((∑ x ∈ (univ : Finset (Fin n)).powersetCard j, monomial K t x) * n.choose t.card) =
      (n.choose j : K) * j.choose t.card := by
  unfold monomial
  rw [sum_boole]
  by_cases h : t.card ≤ j
  · rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) h,card_univ,
      Fintype.card_fin,← Nat.cast_mul,← Nat.cast_mul, Nat.choose_mul h,mul_comm]
  have e : ((univ.powersetCard j).filter (t ⊆ ·)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨b,c⟩ := mem_filter.mp hx
    exact h ((card_le_card c).trans (mem_powersetCard.mp b).2.le)
  rw [e,Nat.choose_eq_zero_of_lt (not_le.mp h)]
  simp

theorem Regular.average_eval (h : Regular K n) (j : Fin (n+1)) (t : Finset (Fin n)) :
    ∑ x, average K j x * monomial K t x =
      (j.val.choose t.card : K) * (n.choose t.card : K)⁻¹ := by
  rw [averaged_sum]
  have a := h j.val (Nat.le_of_lt_succ j.isLt)
  have b := h t.card (by simpa using card_le_univ t)
  apply mul_left_cancel₀ a
  apply mul_right_cancel₀ b
  rw [mul_inv_cancel_left₀ a,layer_count_monomial,mul_assoc,mul_assoc,
    inv_mul_cancel₀ b,mul_one]

theorem Regular.compress (h : Regular K n) (w : ℕ) :
    Transfer (cube K w n) (interval K w n) := by
  have hw : Preserves (cube K w n) (interval K w n) (average K) := by
    intro y x ne
    have e : count x = y := by by_contra nf; simp [average,nf] at ne
    subst y
    rfl
  refine ⟨_,_,hw,hw,h.unit,?_⟩
  intro y t
  change (∑ x, average K y x * monomial K t x) =
    ∑ s, (y.val.choose s.val : K) * average K s t
  rw [h.average_eval]
  rw [sum_eq_single (count t)]
  · simp [average,count]
  · intro j _ ne
    rw [average,ite_eq_right ne.symm,mul_zero]
  · simp

theorem expand_eval (K : Type*) [Field K] (x : Finset (Fin n)) (t : Fin (n+1)) :
    ∑ s, monomial K s x * expand K s t = (x.card.choose t.val : K) := by
  simp only [expand,mul_ite,mul_one,mul_zero,← sum_filter,layer_eq]
  unfold monomial
  rw [sum_boole]
  have e : ((univ.powersetCard t.val).filter fun s => s ⊆ x) = x.powersetCard t.val := by
    ext s
    simp [mem_powersetCard,and_comm]
  rw [e,card_powersetCard]

theorem expand_transfer (K : Type*) [Field K] (w n : ℕ) :
    Transfer (interval K w n) (cube K w n) := by
  have hw : Preserves (interval K w n) (cube K w n) (expand K) := by
    intro x j ne
    obtain rfl : count x = j := by simpa [expand] using ne
    rfl
  refine ⟨_,_,hw,hw,fun x => by simp [expand],?_⟩
  intro x t
  change (∑ j, expand K x j * (j.val.choose t.val : K)) =
    ∑ s, monomial K s x * expand K s t
  rw [expand_eval]
  rw [sum_eq_single (count x)]
  · simp [expand,count]
  · intro j _ ne
    rw [expand,ite_eq_right ne.symm,zero_mul]
  · simp

theorem Regular.cube_interval (h : Regular K n) (w : ℕ) :
    Equivalent (cube K w n) (interval K w n) :=
  ⟨h.compress w,expand_transfer _ _ _⟩

end LayerClosure

end Mettapedia.Combinatorics.WitnessRigidity
