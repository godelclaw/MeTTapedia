import Mettapedia.Combinatorics.WitnessRigidity.CommonItemTensor

/-!
# Signed box expansions with exactly the ranks of the two sections
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonItem
open Finset
open scoped Classical

variable {I U K : Type*} [Fintype I] [Fintype U] [DecidableEq U] [Field K]

open JointRank

omit [Fintype U] [DecidableEq U] in
theorem realize {B : Type*} [Fintype B] (R : Input I U → Prop)
    (w : B → K) (f : B → I → Letter U → K)
    (ok : ∀ x, (if R x then (1:K) else 0) = ∑ j, w j * ∏ i, f j i (x i)) :
    Decomposes K R (Fintype.card B) := by
  let e := (Fintype.equivFin B).symm
  refine ⟨w ∘ e,f ∘ e,fun x => ?_⟩
  rw [ok]
  exact (Equiv.sum_comp e (fun j => w j * ∏ i, f j i (x i))).symm

def bit (K : Type*) [Field K] (x : Letter U) (b : U) : K := if x b then 1 else 0

def allBit (K : Type*) [Field K] (x : Input I U) (b : U) : K := ∏ i, bit K (x i) b

omit [Fintype U] [DecidableEq U] in
theorem bits (K : Type*) [Field K] (x : Input I U) (b : U) :
    allBit K x b = if ∀ i, x i b = true then 1 else 0 := by
  unfold allBit
  split
  next h => simp [bit,h]
  next h =>
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [bit,hi])

theorem union_indicator (K : Type*) [Field K] (x : Input I U) :
    (if hit x then (1:K) else 0) =
    ∑ s ∈ sets U, sign K s * ∏ b ∈ s, allBit K x b := by
  have allow : Allowed (sets U) (allBit K x) := fun _ _ => mem_powerset.mpr (subset_univ _)
  have bin : ∀ b, allBit K x b = 0 ∨ allBit K x b = 1 := by
    intro b
    rw [bits]
    split <;> simp
  have a := exists_test allow bin
  rw [observe,sum_coe_sort _ (fun s => sign K s * ∏ b ∈ s, allBit K x b)] at a
  have e : (∃ i, allBit K x i = 1) ↔ hit x := by simp [bits,hit]
  rw [a]
  by_cases h : hit x
  · rw [ite_eq_left h,ite_eq_left (e.mpr h)]
  rw [ite_eq_right h,ite_eq_right (mt e.mp h)]

theorem hit_rank_upper (K : Type*) [Field K] :
    Decomposes K (hit (I := I) (U := U)) (2^Fintype.card U - 1) := by
  let F := (sets U).erase ∅
  have card : 2^Fintype.card U - 1 = Fintype.card ↥F := by simp [F,sets]
  rw [card]
  apply realize _ (fun s : ↥F => sign K s.val)
    (fun s _ x => ∏ b ∈ s.val, bit K x b)
  intro x
  rw [union_indicator,← sum_erase_add _ _ (show ∅ ∈ sets U by simp [sets]),
    sum_coe_sort F (fun s => sign K s * ∏ i, ∏ b ∈ s, bit K (x i) b)]
  have z : sign K (∅ : Finset U) = 0 := by simp [sign]
  rw [z,zero_mul,add_zero]
  exact sum_congr rfl fun s _ => congrArg (sign K s * ·) prod_comm

theorem miss_rank_upper (K : Type*) [Field K] :
    Decomposes K (miss (I := I) (U := U)) (2^Fintype.card U) := by
  have card : 2^Fintype.card U = Fintype.card ↥(sets U) := by simp [sets]
  rw [card]
  apply realize _ (fun s : ↥(sets U) => (-1:K)^s.val.card)
    (fun s _ x => ∏ b ∈ s.val, bit K x b)
  intro x
  have e : (if miss x then (1:K) else 0) = 1 - (if hit x then 1 else 0) := by
    by_cases h : hit x <;> simp [miss,h]
  rw [e,union_indicator,sum_coe_sort _ (fun s => (-1:K)^s.card * ∏ i, ∏ b ∈ s, bit K (x i) b)]
  simp only [sign,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,
    sum_ite_eq',sets,mem_powerset,empty_subset,ite_true,prod_empty,sub_sub_cancel]
  exact sum_congr rfl fun s _ => congrArg ((-1:K)^s.card * ·) prod_comm

end Mettapedia.Combinatorics.WitnessRigidity.CommonItem
