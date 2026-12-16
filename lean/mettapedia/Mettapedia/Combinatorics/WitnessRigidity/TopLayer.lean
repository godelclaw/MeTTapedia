import Mettapedia.Combinatorics.WitnessRigidity.Projective

/-!
# Recovering affine constraints from the leading homogeneous part

Write the degree-d monomials by their complements, of size m = n−d.
Their coefficients up to a common sign are the order-m zero faces of
the parity-twisted table. The first partial derivatives of this reversed
homogeneous polynomial give a matrix. Its kernel is exactly the space
of directions of affine equations holding on the support.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}
variable {S : Finset ι} {m d : ℕ}

/-- A row of the first derivative matrix, indexed by a set of size m−1.
In that case the entry vanishes at i ∈ S by the order bound. -/
def entry (f : Finset ι → K) (S : Finset ι) (i : ι) := face f (insert i S) ∅

def kernel (f : Finset ι → K) (m : ℕ) (b : ι → K) : Prop :=
  ∀ S : Finset ι, S.card + 1 = m → ∑ i, entry f S i * b i = 0

def ConstantOnHits (f : Finset ι → K) (b : ι → K) : Prop :=
  ∃ c, ∀ x, f x ≠ 0 → ∑ i ∈ x, b i = c

omit [DecidableEq K] in
theorem entry_of_mem (h : Vanishes f m) (hs : S.card < m) (hi : i ∈ S) :
    entry f S i = 0 := by rw [entry, insert_eq_of_mem hi, h _ hs]

omit [DecidableEq K] in
theorem face_mul_bit (f : Finset ι → K) (S : Finset ι) (i : ι) :
    face (fun x => f x * bit K i x) S ∅ = face f S ∅ - entry f S i := by
  unfold entry face
  rw [sum_filter,sum_filter,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : i ∈ x
  · simp [bit,hx,inter_insert_of_mem]
  · simp [bit,hx,inter_insert_of_notMem]

omit [DecidableEq K] in
theorem Vanishes.contract (h : Vanishes f m) (hs : S.card < m) (a : K) (b : ι → K) :
    face (fun x => f x * (a + ∑ i ∈ x, b i)) S ∅ =
      -∑ i, entry f S i * b i := by
  have he (x : Finset ι) :
      f x * (a + ∑ i ∈ x, b i) = f x * a + ∑ i, f x * bit K i x * b i := by
    rw [mul_add,mul_sum]
    congr 1
    rw [← sum_subset (subset_univ x) (f := fun i => f x * bit K i x * b i)
      (by intros i _ hi; simp [bit,hi])]
    exact sum_congr rfl fun i hi => by simp [bit,hi]
  unfold face
  simp_rw [he]
  rw [sum_add_distrib,← sum_mul, sum_comm (s := univ.filter fun x : Finset ι => x ∩ S = ∅)]
  change face f S ∅ * a + _ = _
  rw [h S hs,zero_mul,zero_add,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul]
  change face (fun x => f x * bit K i x) S ∅ * b i = _
  rw [face_mul_bit,h S hs,zero_sub,neg_mul]

omit [DecidableEq K] in
theorem Vanishes.kernel_iff (h : Vanishes f m) (b : ι → K) :
    kernel f m b ↔ Vanishes (fun x => f x * ∑ i ∈ x, b i) m := by
  have ht (T : Finset ι) (hs : T.card < m) :
      face (fun x => f x * ∑ i ∈ x, b i) T ∅ = -∑ i, entry f T i * b i := by
    simpa only [zero_add] using h.contract hs 0 b
  constructor
  · intro hn T hs
    rw [ht T hs]
    rcases (show T.card + 1 ≤ m by omega).eq_or_lt with he|hl
    · rw [hn _ he, neg_zero]
    · have h₀ (i : ι) : entry f T i = 0 := h _ (lt_of_le_of_lt (card_insert_le i T) hl)
      simp [h₀]
  · intro hg T hs
    have := hg T (by omega)
    rwa [ht T (by omega),neg_eq_zero] at this

omit [DecidableEq K] in
theorem ConstantOnHits.kernel {b : ι → K} (hc : ConstantOnHits f b) (h : Vanishes f m) :
    kernel f m b := by
  obtain ⟨c,hc⟩ := hc
  apply (h.kernel_iff b).mpr
  have he : (fun x => f x * ∑ i ∈ x, b i) = fun x => c * f x := by
    funext x
    by_cases hn : f x = 0
    · simp [hn]
    · rw [hc _ hn,mul_comm]
  rw [he]
  exact h.scale _

theorem Vanishes.leading_kernel (h : Vanishes f m) (hs : 2 * weight f < 3 * 2^m) (b : ι → K) :
    kernel f m b ↔ ConstantOnHits f b := by
  refine ⟨?_,fun hc => hc.kernel h⟩
  intro hk
  by_cases hz : 0 < weight f
  · obtain ⟨Y,p,rfl⟩ := h.small_pivot hz hs
    exact p.constant_factor ((h.kernel_iff _).mp hk)
  · exact ⟨0,fun x hx => (hz (weight_pos.mpr ⟨x,hx⟩)).elim⟩

omit [DecidableEq K] in
theorem leading_entry (f : Finset ι → K) (S : Finset ι) (i : ι) :
    entry (twist f) S i =
      ∑ x ∈ (insert i S)ᶜ.powerset, (-1 : K)^x.card * f x :=
  face_empty (twist f) _

end Mettapedia.Combinatorics.WitnessRigidity
