import Mettapedia.Combinatorics.WitnessRigidity.SubsetTestCount

/-!
# Disjointness measurements separate functions on a uniform layer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
open Matrix Finset EdgeRank Equiv
open scoped Classical

variable {K V : Type*} [Field K] [Fintype V] [DecidableEq V] {t d : ℕ}

/-- The diagonal is included when the layer consists of the empty set. -/
def apart (K V : Type*) [Field K] [DecidableEq V] (t : ℕ) :
    Matrix (Slice V t) (Slice V t) K :=
  of (fun I J => if Disjoint I.val J.val then 1 else 0)

def mass (x : Slice V t → K) (S U : Finset V) :=
  ∑ J, if Disjoint S J.val ∧ U ⊆ J.val then x J else 0

theorem measure (x : Slice V t → K) (S : Finset V) (hs : S.card ≤ t) :
    (∑ I : Slice V t, if S ⊆ I.val then (apart K V t *ᵥ x) I else 0) =
      (((Fintype.card V - t - S.card).choose (t-S.card) : ℕ) : K) * mass x S ∅ := by
  simp only [apart,mulVec,dotProduct,of_apply]
  let a := fun (I J : Slice V t) => (if S ⊆ I.val ∧ Disjoint I.val J.val then (1:K) else 0) * x J
  have one (I : Slice V t) :
      (if S ⊆ I.val then ∑ J, (if Disjoint I.val J.val then (1:K) else 0) * x J else 0) =
        ∑ J, a I J := by
    by_cases h : S ⊆ I.val <;> simp [h,a]
  simp_rw [one]
  rw [Finset.sum_comm,mass,Finset.mul_sum]
  refine sum_congr rfl fun J _ => ?_
  unfold a
  rw [← Finset.sum_mul,Finset.sum_boole]
  by_cases h : Disjoint S J.val
  · simp [count S hs J h,h]
  have no (I : Slice V t) : ¬(S ⊆ I.val ∧ Disjoint I.val J.val) :=
    fun z => h (z.2.mono_left z.1)
  simp [no,h]

theorem difference (x : Slice V t → K) (S U : Finset V) (i : V) :
    mass x S (insert i U) = mass x S U - mass x (insert i S) U := by
  unfold mass
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl fun J _ => ?_
  by_cases h : i ∈ J.val <;> simp [insert_subset_iff,disjoint_insert_left,h]

theorem vanish (x : Slice V t → K)
    (base : ∀ S : Finset V, S.card ≤ t → mass x S ∅ = 0)
    (U S : Finset V) (small : U.card + S.card ≤ t) : mass x S U = 0 := by
  induction U using Finset.induction_on generalizing S with
  | empty => exact base _ (by simpa using small)
  | @insert i U hi ih =>
    rw [card_insert_of_notMem hi] at small
    have le := card_insert_le i S
    rw [difference,ih S (by omega),ih (insert i S) (by omega),sub_zero]

theorem single (x : Slice V t → K) (J : Slice V t) : mass x ∅ J.val = x J := by
  unfold mass
  rw [sum_eq_single_of_mem J (mem_univ _)]
  · simp
  intro I _ h
  have no : ¬ J.val ⊆ I.val := fun sub =>
    h (Subtype.ext (eq_of_subset_of_card_le sub (by rw [I.property,J.property])).symm)
  simp [no]

theorem rank_apart
    (valid : ∀ j ≤ t, (((Fintype.card V - t - j).choose (t-j) : ℕ) : K) ≠ 0) :
    (apart K V t).rank = (Fintype.card V).choose t := by
  rw [← size]
  apply rank_of_isUnit
  apply mulVec_injective_iff_isUnit.mp
  change Function.Injective (apart K V t).mulVecLin
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  rw [mulVecLin_apply] at hx
  have base (S : Finset V) (hs : S.card ≤ t) : mass x S ∅ = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (valid _ hs)
    rw [← measure x S hs,hx]
    simp
  funext J
  exact (single x J).symm.trans (vanish x base J.val ∅ (by simp [J.property]))

theorem rank_apart_zero [CharZero K] (h : 2*t ≤ Fintype.card V) :
    (apart K V t).rank = (Fintype.card V).choose t := by
  apply rank_apart
  intro j hj
  exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'

end Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
