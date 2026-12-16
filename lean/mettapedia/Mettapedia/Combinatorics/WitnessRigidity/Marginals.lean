import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Signed tables on the Boolean cube

Represent a string by the set of its one bits. An order bound says that all
projections on fewer coordinates vanish. Testing only the all-zero cells
suffices. The first nonvanishing projection is a checkerboard, and the next
one becomes affine after the same change of signs. No division by two is
used. For multilinear degree the table will be the function times parity.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
variable {f : Finset ι → K} {Y y : Finset ι} {m : ℕ}

/-- Total mass of the extensions of a partial assignment. -/
def face (f : Finset ι → K) (Y y : Finset ι) : K :=
  ∑ x : Finset ι with x ∩ Y = y, f x

/-- Sign the cells so that first nonvanishing marginals are constant. -/
def signed (f : Finset ι → K) (Y y : Finset ι) : K :=
  (-1 : K) ^ y.card * face f Y y

/-- Vanishing of moments of orders strictly below `m`. -/
def Vanishes (f : Finset ι → K) (m : ℕ) : Prop :=
  ∀ S : Finset ι, S.card < m → face f S ∅ = 0

/-- The projection on `Y` witnesses the exact order. -/
structure Pivot (f : Finset ι → K) (Y : Finset ι) : Prop where
  lower : Vanishes f Y.card
  detects : face f Y ∅ ≠ 0

@[simp] theorem signed_empty (f : Finset ι → K) (Y : Finset ι) :
    signed f Y ∅ = face f Y ∅ := by simp [signed]

@[simp] theorem face_univ (f : Finset ι → K) (y : Finset ι) :
    face f univ y = f y := by simp [face, sum_filter]

theorem signed_insert (f : Finset ι → K) {i : ι} (hy : i ∉ y) :
    signed f Y (insert i y) = signed f Y y - signed f (Y.erase i) y := by
  have split : face f (Y.erase i) y = face f Y y + face f Y (insert i y) := by
    unfold face
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [inter_erase]
    set s := x ∩ Y
    by_cases h : i ∈ s
    · have h₀ : s ≠ y := by rintro rfl; exact hy h
      have h₁ : s.erase i = y ↔ s = insert i y := by
        constructor
        · intro e; rw [← e, insert_erase h]
        · intro e; rw [e, erase_insert hy]
      simp only [h₁, ite_eq_right h₀, zero_add]
    · have h₁ : s ≠ insert i y := by
        intro e; apply h; rw [e]; exact mem_insert_self _ _
      rw [erase_eq_of_notMem h, ite_eq_right h₁, add_zero]
  unfold signed
  rw [card_insert_of_notMem hy, pow_succ, split]
  ring

theorem Vanishes.mono (h : Vanishes f m) {k : ℕ} (hk : k ≤ m) : Vanishes f k :=
  fun S hs => h S (lt_of_lt_of_le hs hk)

theorem Vanishes.constant (h : Vanishes f m) (hY : Y.card ≤ m) (hy : y ⊆ Y) :
    signed f Y y = face f Y ∅ := by
  induction y using Finset.induction_on generalizing Y with
  | empty => exact signed_empty _ _
  | @insert i y hi ih =>
    obtain ⟨hiY, hyY⟩ := insert_subset_iff.mp hy
    have hl := lt_of_lt_of_le (card_erase_lt_of_mem hiY) hY
    rw [signed_insert f hi, ih hY hyY, ih hl.le (subset_erase.mpr ⟨hyY, hi⟩),
      h _ hl, sub_zero]

theorem Vanishes.affine (h : Vanishes f m) (hY : Y.card ≤ m + 1) (hy : y ⊆ Y) :
    signed f Y y = face f Y ∅ - ∑ i ∈ y, face f (Y.erase i) ∅ := by
  induction y using Finset.induction_on with
  | empty => simp
  | @insert i y hi ih =>
    obtain ⟨hiY, hyY⟩ := insert_subset_iff.mp hy
    have hl := lt_of_lt_of_le (card_erase_lt_of_mem hiY) hY
    rw [signed_insert f hi, ih hyY,
      h.constant (Nat.le_of_lt_succ hl) (subset_erase.mpr ⟨hyY, hi⟩), sum_insert hi]
    ring

theorem exists_pivot (hf : ∃ x, f x ≠ 0) : ∃ Y, Pivot f Y := by
  classical
  have e : (univ.filter fun Y => face f Y ∅ ≠ 0).Nonempty := by
    by_contra he
    have h : Vanishes f (Fintype.card ι) := by
      intro S _
      by_contra hs
      exact he ⟨S, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
    obtain ⟨x, hx⟩ := hf
    apply he
    refine ⟨univ, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [← h.constant (le_of_eq (card_univ)) (subset_univ x), signed, face_univ]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hx
  obtain ⟨Y, hY, hmin⟩ := exists_min_image _ Finset.card e
  refine ⟨Y, ⟨?_, (mem_filter.mp hY).2⟩⟩
  intro S hs
  by_contra hn
  exact hs.not_ge (hmin S (mem_filter.mpr ⟨mem_univ _, hn⟩))

theorem Pivot.le (p : Pivot f Y) (h : Vanishes f m) : m ≤ Y.card :=
  le_of_not_gt (fun hl => p.detects (h _ hl))

theorem Pivot.face_ne (p : Pivot f Y) (hy : y ⊆ Y) : face f Y y ≠ 0 := by
  intro e
  apply p.detects
  rw [← p.lower.constant le_rfl hy, signed, e, mul_zero]

/-- The indicator of a one at the indicated coordinate. -/
def bit (K : Type*) [Field K] (i : ι) (x : Finset ι) : K :=
  if i ∈ x then 1 else 0

section Forms
omit [Fintype ι]

theorem bit_eq_zero_or_one (K : Type*) [Field K] (i : ι) (x : Finset ι) :
    bit K i x = 0 ∨ bit K i x = 1 := by
  unfold bit
  split <;> simp

theorem ext_bit {x z : Finset ι} (h : ∀ i, bit K i x = bit K i z) : x = z := by
  ext i
  specialize h i
  by_cases hx : i ∈ x <;> by_cases hz : i ∈ z <;> simp_all [bit]

/-- An affine function, in the coordinates given by membership. -/
def LinearForm (g : Finset ι → K) : Prop :=
  ∃ (a : K) (b : ι → K), ∀ x, g x = a + ∑ i ∈ x, b i

theorem LinearForm.bit (K : Type*) [Field K] (i : ι) :
    LinearForm (WitnessRigidity.bit K i) := by
  refine ⟨0, fun j => if j = i then 1 else 0, ?_⟩
  intro x
  simp [WitnessRigidity.bit]

omit [DecidableEq ι] in
theorem LinearForm.sub {g k : Finset ι → K} (hg : LinearForm g) (hk : LinearForm k) :
    LinearForm (fun x => g x - k x) := by
  obtain ⟨a, b, h⟩ := hg
  obtain ⟨c, d, h'⟩ := hk
  exact ⟨a-c, fun i => b i-d i, by intro x; dsimp; rw [h, h', sum_sub_distrib]; ring⟩

end Forms

theorem Vanishes.sub {g : Finset ι → K} (h : Vanishes f m) (k : Vanishes g m) :
    Vanishes (fun x => f x - g x) m := by
  intro S hs
  unfold face
  rw [sum_sub_distrib, show (∑ x : Finset ι with x ∩ S = ∅, f x) = 0 from h S hs,
      show (∑ x : Finset ι with x ∩ S = ∅, g x) = 0 from k S hs, sub_zero]

theorem Vanishes.mul_bit (h : Vanishes f m) (i : ι) :
    Vanishes (fun x => f x * bit K i x) (m-1) := by
  intro S hs
  have hc : (insert i S).card < m := by have := card_insert_le i S; omega
  have eq : face (fun x => f x * bit K i x) S ∅ =
      face f S ∅ - face f (insert i S) ∅ := by
    unfold face
    rw [sum_filter, sum_filter, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hx : i ∈ x
    · simp [bit, hx, inter_insert_of_mem]
    · simp [bit, hx, inter_insert_of_notMem]
  rw [eq, h _ (by omega), h _ hc, sub_zero]

theorem Vanishes.mul_linear {g : Finset ι → K} (h : Vanishes f m) (hg : LinearForm g) :
    Vanishes (fun x => f x * g x) (m-1) := by
  obtain ⟨a, b, e⟩ := hg
  have eq (x : Finset ι) : f x * g x = f x * a + ∑ i, f x * bit K i x * b i := by
    rw [e, mul_add, mul_sum]
    congr 1
    rw [← sum_subset (subset_univ x) (f := fun i => f x * bit K i x * b i)
      (by intros i _ hi; simp [bit, hi])]
    exact sum_congr rfl (fun i hi => by simp [bit, hi])
  intro S hs
  unfold face
  simp_rw [eq]
  rw [sum_add_distrib, ← sum_mul, sum_comm (s := univ.filter fun x : Finset ι => x ∩ S = ∅)]
  change face f S ∅ * a + _ = 0
  rw [h S (by omega), zero_mul, zero_add]
  apply sum_eq_zero
  intro i _
  rw [← sum_mul]
  change face (fun x => f x * bit K i x) S ∅ * b i = 0
  rw [h.mul_bit i S hs, zero_mul]

end Mettapedia.Combinatorics.WitnessRigidity
