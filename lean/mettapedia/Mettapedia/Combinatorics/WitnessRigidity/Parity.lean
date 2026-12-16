import Mettapedia.Combinatorics.WitnessRigidity.Presentation
import Mettapedia.Combinatorics.WitnessRigidity.Factors

/-!
# The Boolean-value constraint forces odd blocks

For a twisted indicator every nonzero weight is prescribed by parity.
The two extensions of a double have equal signs. At a singleton the
two auxiliary bits agree, so their combined sign is trivial. More than
half the cells are singletons, which tests the parity of every observed
block along an edge. Returning to a double then tests each auxiliary
block separately.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y y x z : Finset ι}
variable {f g h : Finset ι → F} {i j : ι}
variable {C : Layout ι}

/-- Exactly the signed tables obtained by twisting a Boolean indicator. -/
def Alternating (f : Finset ι → F) : Prop :=
  ∀ x, f x ≠ 0 → f x = (-1:F)^x.card

def Layout.OddInputs (C : Layout ι) (Y : Finset ι) : Prop :=
  ∀ i ∈ Y, Odd (C.mult (.inl (some i)))

def Layout.OddBlocks (C : Layout ι) (Y : Finset ι) : Prop :=
  C.OddInputs Y ∧ ∀ b, Odd (C.mult (.inr b))

/-- The factor left after accounting for the observed bits' alternating sign. -/
def Layout.balance (C : Layout ι) (y : Finset ι) : F :=
  (-1:F)^y.card * (C.baseSign * C.inputSign y)

theorem Layout.balance_ne (C : Layout ι) (y : Finset ι) : C.balance y ≠ 0 := by
  have hn : (-1:F) ≠ 0 := by decide
  refine mul_ne_zero (pow_ne_zero _ hn) (mul_ne_zero ?_ ?_)
  · apply prod_ne_zero_iff.mpr
    intro i _
    unfold sign
    split <;> decide
  · apply prod_ne_zero_iff.mpr
    intro i _
    exact pow_ne_zero _ hn

theorem Layout.balance_eq (h : C.OddInputs Y) (hy : y ⊆ Y) :
    C.balance y = C.baseSign := by
  have he : C.inputSign y = (-1:F)^y.card := by
    unfold inputSign
    rw [← prod_const]
    apply prod_congr rfl
    intro i hi
    exact (h i (hy hi)).neg_one_pow
  rw [balance, he, mul_left_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one]

theorem Layout.balance_step (C : Layout ι) (hi : i ∉ y) :
    C.balance (insert i y) = C.balance y * (-1) * (-1) ^ C.mult (.inl (some i)) := by
  unfold balance inputSign
  rw [card_insert_of_notMem hi, pow_succ, prod_insert hi]
  ring

theorem sign_odd {n : ℕ} (h : (-1:F)^n = -1) : Odd n := by
  apply Nat.not_even_iff_odd.mp
  intro he
  rw [he.neg_one_pow] at h
  exact (by decide : (1:F) ≠ -1) h

omit [Fintype ι] in
theorem good_edge (few : 2 * misses Y g < 2 ^ Y.card) (hi : i ∈ Y) :
    ∃ y ⊆ Y.erase i, g y ≠ 2 ∧ g (insert i y) ≠ 2 := by
  by_contra! h
  have he : (∑ _y ∈ Y.powerset, 1) ≤ ∑ y ∈ Y.powerset, 2 * miss (g y) := by
    apply edge_sum hi
    intro y hy
    by_cases hn : g y = 2
    · simp [hn,miss]
    · simp [miss,h y hy hn]
  rw [sum_const_nat (m := 1) (fun _ _ => rfl), mul_one, card_powerset, ← mul_sum] at he
  exact few.not_ge he

theorem odd_inputs_of_balance (few : 2 * misses Y g < 2^Y.card) {c : F}
    (h : ∀ y ⊆ Y, g y ≠ 2 → C.balance y = c) : C.OddInputs Y := by
  intro i hi
  obtain ⟨z,hz,h₁,h₂⟩ := good_edge few hi
  obtain ⟨hz',hn⟩ := subset_erase.mp hz
  have he := (h _ (insert_subset_iff.mpr ⟨hi,hz'⟩) h₂).trans (h _ hz' h₁).symm
  rw [C.balance_step hn, mul_assoc] at he
  have ht := mul_left_cancel₀ (C.balance_ne z) (he.trans (mul_one _).symm)
  rw [neg_mul, one_mul] at ht
  exact sign_odd (neg_eq_iff_eq_neg.mp ht)

theorem Pivot.single_phase (p : Pivot f Y) (a : Alternating f)
    (hy : y ⊆ Y) (e : cell f Y y = {x}) :
    (-1:F)^y.card * (-1:F)^x.card = face f Y ∅ := by
  have hx : f x ≠ 0 := (mem_cell.mp (show x ∈ cell f Y y by simp [e])).1
  rw [← p.lower.constant le_rfl hy, signed, face_eq_sum, e, sum_singleton, a x hx]

theorem Pivot.double_phase (p : Pivot f Y) (a : Alternating f)
    (hy : y ⊆ Y) (e : cell f Y y = {x,z}) (ne : x ≠ z) :
    (-1:F)^y.card * (-1:F)^x.card = -face f Y ∅ := by
  have hx : f x ≠ 0 := (mem_cell.mp (show x ∈ cell f Y y by simp [e])).1
  rw [← p.lower.constant le_rfl hy, signed, face_eq_sum, e, sum_pair ne,
    ← p.double_sign hy e ne, a x hx, (show ∀ u : F, u+u = -u by decide) _, mul_neg, neg_neg]

theorem Presents.double_orientation (h : Presents f Y C g)
    (p : Pivot f Y) (a : Alternating f) (hy : y ⊆ Y)
    (hg : g y = 2) (hc : (cell f Y y).card = 2) (b : Bool) :
    C.balance y * (-1:F) ^ C.mult (.inr b) = -face f Y ∅ := by
  have he := h.cells y hy
  rw [hg, Layout.fibre_two] at he
  have ne : C.encode y 0 1 ≠ C.encode y 1 0 := by
    intro eq
    rw [he,eq] at hc
    simp at hc
  have e₁ := p.double_phase a hy he ne
  have e₂ := p.double_phase a hy (he.trans (pair_comm _ _)) ne.symm
  have hn : (0:F) ≠ 2 := by decide
  have ho : (1:F) ≠ 2 := by decide
  rw [C.phase y hn ho] at e₁
  rw [C.phase y ho hn] at e₂
  have s₀ : sign 0 = 1 := by decide
  have s₁ : sign 1 = -1 := by decide
  cases b
  · simpa only [s₀, s₁, one_pow, one_mul, Layout.balance, mul_assoc] using e₂
  · simpa only [s₀, s₁, one_pow, mul_one, Layout.balance, mul_assoc] using e₁

theorem Presents.single_balance (h : Presents f Y C g)
    (p : Pivot f Y) (a : Alternating f)
    (hs : (-1:F)^C.mult (.inr true) = (-1:F)^C.mult (.inr false))
    (y) (hy : y ⊆ Y) (hg : g y ≠ 2) : C.balance y = face f Y ∅ := by
  have he := h.cells y hy
  rw [Layout.fibre_bit C y hg] at he
  have eq := p.single_phase a hy he
  have sign_pair :
      sign (g y) ^ C.mult (.inr true) * sign (g y) ^ C.mult (.inr false) = 1 := by
    unfold sign
    split
    · rw [hs, ← mul_pow, neg_mul_neg, one_mul, one_pow]
    · simp
  rw [C.phase y hg hg, sign_pair, mul_one] at eq
  exact eq

omit [Fintype ι] [DecidableEq ι] in
theorem exists_good (few : 2 * misses Y g < 2 ^ Y.card) : ∃ y ⊆ Y, g y ≠ 2 := by
  by_contra! h
  have he : misses Y g = 2^Y.card := by
    unfold misses
    rw [sum_const_nat (m := 1) (fun u hu => by simp [miss,h u (mem_powerset.mp hu)]),
      card_powerset,mul_one]
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem exists_bad (some : 0 < misses Y g) : ∃ y ⊆ Y, g y = 2 := by
  by_contra! h
  have he : misses Y g = 0 := by
    exact sum_eq_zero fun u hu => ite_eq_right (h u (mem_powerset.mp hu))
  omega

/-- All copy counts including both auxiliary counts are odd. In
particular, neither auxiliary coordinate can disappear. -/
theorem Presents.odd (h : Presents f Y C g) (p : Pivot f Y) (a : Alternating f)
    (hc : ∀ y ⊆ Y, (cell f Y y).card = 1 + miss (g y))
    (some : 0 < misses Y g) (few : 2 * misses Y g < 2^Y.card) : C.OddBlocks Y := by
  obtain ⟨z,hz,hb⟩ := exists_bad some
  have h₂ : (cell f Y z).card = 2 := by simp [hc z hz, hb, miss]
  have atDouble := h.double_orientation p a hz hb h₂
  have he := mul_left_cancel₀ (C.balance_ne z) ((atDouble true).trans (atDouble false).symm)
  have he' := h.single_balance p a he
  have odd := odd_inputs_of_balance few he'
  obtain ⟨u,hu,hg⟩ := exists_good few
  have base := he' u hu hg
  rw [Layout.balance_eq odd hu] at base
  refine ⟨odd, ?_⟩
  intro b
  apply sign_odd
  apply mul_left_cancel₀ (C.balance_ne z)
  rw [atDouble b, Layout.balance_eq odd hz,base, mul_neg_one]

/-- At minimum weight the observed blocks remain odd. -/
theorem Presents.odd_min (h : Presents f Y C (fun _ => 0))
    (p : Pivot f Y) (a : Alternating f) : C.OddInputs Y := by
  have few : 2 * misses Y (fun _ => 0) < 2^Y.card := by
    simp [misses,miss,show (0:F) ≠ 2 from by decide]
  apply odd_inputs_of_balance few (c := face f Y ∅)
  intro y hy hg
  have he := h.cells y hy
  rw [Layout.fibre_bit C y hg] at he
  have eq := p.single_phase a hy he
  have hn : (0:F) ≠ 2 := by decide
  rw [C.phase y hn hn, show sign 0 = 1 from by decide, one_pow, one_pow,
    one_mul, mul_one] at eq
  exact eq

end Mettapedia.Combinatorics.WitnessRigidity
