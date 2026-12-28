import Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCostCopies

/-!
# Comparison with the shared-negation phase criterion
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCost
open Finset InversionBatches SharedNot GateBudget
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U D E : Pool X} {p q r f : X → Bool} {e : Y → X}
    {a b k n m i j : ℕ}

theorem start_insert (p : X → Bool) (S : Pool X) :
    start (insert p S) = insert p (start S) := by
  simp [start]

theorem start_fixed (b : Bool) (S : Pool X) :
    start (insert (fun _ => b) S) = start S := by
  rw [start_insert]
  apply insert_eq_of_mem
  cases b <;> simp [start,constants]

theorem count_binary {out : X → Y → Bool} (h : Computes out S k) (y : Y) :
    ∃ i n, i ≤ k ∧ Cost S (fun x => out x y) i n := by
  induction h with
  | finish h => exact ⟨0,0,Nat.zero_le _,_,.stop _,mem_union_left _ (h _)⟩
  | fixed b _ ih =>
    obtain ⟨i,n,hi,T,ht,ho⟩ := ih
    rw [start_fixed] at ht
    exact ⟨i,n,hi,T,ht,ho⟩
  | conj hp hq _ ih =>
    obtain ⟨i,n,hi,T,ht,ho⟩ := ih
    rw [start_insert] at ht
    exact ⟨i,n+1,hi,T,.bin true (mem_union_left _ hp) (mem_union_left _ hq) ht,ho⟩
  | disj hp hq _ ih =>
    obtain ⟨i,n,hi,T,ht,ho⟩ := ih
    rw [start_insert] at ht
    exact ⟨i,n+1,hi,T,.bin false (mem_union_left _ hp) (mem_union_left _ hq) ht,ho⟩
  | neg hp _ ih =>
    obtain ⟨i,n,hi,T,ht,ho⟩ := ih
    rw [start_insert] at ht
    exact ⟨i+1,n,Nat.succ_le_succ hi,T,.inv (mem_union_left _ hp) ht,ho⟩

theorem ignore_binary (h : Builds S T i n) (hi : i ≤ k) (hf : f ∈ T) :
    Computes (fun x (_ : Unit) => f x) S k := by
  induction h generalizing k with
  | stop => exact .finish fun _ => hf
  | bin op hp hq _ ih =>
    cases op
    · exact .disj hp hq (ih hi hf)
    · exact .conj hp hq (ih hi hf)
  | inv hp _ ih =>
    cases k with
    | zero => omega
    | succ k => exact .neg hp (ih (Nat.le_of_succ_le_succ hi) hf)

attribute [-instance] Fintype.decidablePiFintype in
theorem phases_iff [Fintype X] : Phases (Seen S) (fun x (_ : Unit) => f x) (2^k) ↔
    ∃ i n, i ≤ k ∧ Cost S f i n := by
  rw [← computes_iff]
  constructor
  · intro h
    exact count_binary h ()
  · rintro ⟨_,_,hi,_,ht,hf⟩
    have hh := ignore_binary ht hi hf
    have he : start S = insert (fun _ => false) (insert (fun _ => true) S) := by
      simp [start,constants]
    rw [he] at hh
    exact .fixed true (.fixed false hh)

end

end Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCost
