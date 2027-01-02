import Mettapedia.Combinatorics.WitnessRigidity.LabelCoverLower

/-!
# Counting labelings with a prescribed set of defective rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {A B L : Type*} [Fintype B] [Fintype L]

theorem restricted_product (S : Finset B) (U : B → Finset A) {u v : ℕ}
    (hu : ∀ i ∈ S, (U i).card ≤ u) (hv : ∀ i ∉ S, (U i).card ≤ v) :
    (Fintype.piFinset U).card ≤ u^S.card * v^(Fintype.card B - S.card) := by
  rw [Fintype.card_piFinset]
  have h (i : B) (_ : i ∈ univ) : (U i).card ≤ if i ∈ S then u else v := by
    split
    · exact hu i ‹_›
    · exact hv i ‹_›
  apply (prod_le_prod₀ (fun _ _ => Nat.zero_le _) h).trans
  rw [prod_ite,prod_const,prod_const]
  have h₁ : univ.filter (fun i => i ∈ S) = S := by ext; simp
  have h₂ : univ.filter (fun i => i ∉ S) = univ \ S := by ext; simp
  rw [h₁,h₂,card_sdiff_of_subset (subset_univ _),card_univ]

def miss (S : Finset B) (a : L) : Finset (B → L) :=
  Fintype.piFinset (fun i => if i ∈ S then univ.erase a else univ)

theorem mem_miss {S : Finset B} {a : L} {f : B → L} :
    f ∈ miss S a ↔ ∀ i ∈ S, f i ≠ a := by
  rw [miss,Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  by_cases h : i ∈ S <;> simp [h]

theorem miss_count (S : Finset B) (a : L) :
    (miss S a).card ≤
      (Fintype.card L-1)^S.card * Fintype.card L^(Fintype.card B-S.card) := by
  apply restricted_product S
  · intro i hi
    simp [hi]
  · intro i hi
    simp [hi]

def deficient (S : Finset B) : Finset (B → L) := univ.biUnion (miss S)

theorem deficient_count (S : Finset B) :
    (deficient S : Finset (B → L)).card * Fintype.card L^S.card ≤
      (Fintype.card L * (Fintype.card L-1)^S.card) * Fintype.card (B → L) := by
  have he := (card_biUnion_le (s := univ) (t := miss S)).trans
    (sum_le_sum (fun a (_ : a ∈ univ) => miss_count S (a : L)))
  apply (Nat.mul_le_mul_right _ he).trans
  rw [sum_const,card_univ,smul_eq_mul,Fintype.card_fun,← mul_assoc,mul_assoc,
    ← pow_add,Nat.sub_add_cancel (card_le_univ _)]

def badMatrix (S : Finset B) : Finset (B → B → L) :=
  Fintype.piFinset (fun i => if i ∈ S then deficient (S.erase i) else univ)

theorem matrix_count {S : Finset B} {n : ℕ} (hs : S.card = n+1) :
    (badMatrix S : Finset (B → B → L)).card * (Fintype.card L^n)^S.card ≤
      (Fintype.card L * (Fintype.card L-1)^n)^S.card * Fintype.card (B → B → L) := by
  let U (i : B) : Finset (B → L) := if i ∈ S then deficient (S.erase i) else univ
  let q := Fintype.card L
  let w := Fintype.card (B → L)
  let a := q * (q-1)^n
  have hu (i : B) (_ : i ∈ univ) :
      (U i).card * (if i ∈ S then q^n else 1) ≤ (if i ∈ S then a else 1) * w := by
    by_cases h : i ∈ S
    · simpa only [U,h,ite_true,card_erase_of_mem h,hs,Nat.add_sub_cancel] using
        (deficient_count (L := L) (S.erase i))
    · simp [U,h,w]
  have hp := prod_le_prod₀ (fun _ _ => Nat.zero_le _) hu
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,← prod_filter,← prod_filter,
    prod_const,prod_const] at hp
  have he : univ.filter (fun i => i ∈ S) = S := by ext; simp
  rw [he] at hp
  rw [badMatrix,Fintype.card_piFinset,Fintype.card_fun (α := B) (β := B → L)]
  exact hp

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
