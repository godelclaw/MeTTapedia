import Mettapedia.Combinatorics.WitnessRigidity.SquarePairTest

/-!
# An executable expansion of a small complementary permanent
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CoreMinor
open Finset Matrix SubsetTest ResidualKernel SquarePair
open scoped Classical

variable {K V A : Type*} [Field K] [Fintype V] [DecidableEq V]
  [CommRing A] [Algebra K A] {n t h r : ℕ}

abbrev Row (n : ℕ) := Fin n → ℤ

def expand : List (Row n) → List (Fin n) → ℤ
  | [], _ => 1
  | a :: l, s => (List.ofFn fun i : Fin n =>
      if a i = 0 ∨ i ∈ s then 0 else a i * expand l (i :: s)).sum

def multiply (K : Type*) [Field K] [Algebra K A] (x : Fin n → A) (l : List (Row n)) :=
  (l.map (fun a => form x (fun i => (a i : K)))).prod

theorem recur {x : Fin n → A} (hz : ∀ i, x i ^ 2 = 0)
    (l : List (Row n)) (s : List (Fin n)) (size : s.toFinset.card + l.length = n) :
    word x s.toFinset * multiply K x l = (expand l s : K) • ∏ v, x v := by
  induction l generalizing s with
  | nil =>
    have eq : s.toFinset = univ :=
      (card_eq_iff_eq_univ _).mp (by simpa using size)
    simp [eq,expand,multiply,word]
  | cons a l ih =>
    rw [show multiply K x (a :: l) =
          form x (fun i => (a i : K)) * multiply K x l by simp [multiply],
      form,← mul_assoc,Finset.mul_sum,Finset.sum_mul,expand,List.sum_ofFn,Int.cast_sum,
      Finset.sum_smul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm,smul_mul_assoc]
    by_cases zero : a i = 0
    · simp [zero]
    by_cases seen : i ∈ s
    · have h : ¬ Disjoint s.toFinset {i} :=
        Finset.not_disjoint_iff.mpr ⟨i,List.mem_toFinset.mpr seen,mem_singleton_self _⟩
      have van : word x s.toFinset * x i = 0 := by
        simpa [word] using overlap hz h
      simp [van,seen]
    have new : i ∉ s.toFinset := by simpa using seen
    have e : word x s.toFinset * x i = word x (i :: s).toFinset := by
      rw [mul_comm,List.toFinset_cons,word,word,prod_insert new]
    rw [e,ih (i :: s) (by simp only [List.toFinset_cons,card_insert_of_notMem new]
                          simp only [List.length_cons] at size
                          omega)]
    simp [zero,seen,mul_smul]

end Mettapedia.Combinatorics.WitnessRigidity.CoreMinor
