import Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosureFactorial
import Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosureExpectation
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The cost of receiving numeric or order information
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
open Finset DecisionObserver ObserverDensity
open scoped Classical

variable {I : Type*} [Fintype I]

noncomputable section

open JointTest

variable {X : Type*} [Fintype X] {q : X → ℝ} {D : X → Tree I}
  {R : (I → ℝ) → Prop} {α β : ℝ} {ε : I → ℝ} {s : Finset I}

theorem whole (I : Type*) [Fintype I] :
    shapes (fun _ : I → ℝ => True) = sets ends unitWeight := by
  ext s
  rw [shape_iff]
  simp only [sets,mem_filter,mem_univ,true_and,pairs_linked]
  refine ⟨fun h => h.1,fun hs => ⟨hs,splitAt s 0 1,trivial,?_,1,?_⟩⟩
  · intro i
    unfold splitAt
    split <;> simp
  ext i
  simp only [below,mem_filter,mem_univ,true_and]
  by_cases hi : i ∈ s <;> simp [splitAt,hi]

theorem unknown (hq : Law q) (ha : Accurate q D (fun _ => True) α β)
    (hp : ∀ i, 0 ≤ ε i) (hy : Allowed ε) :
    ((2 ^ Fintype.card I - Fintype.card I - 1 : ℕ) : ℝ) * (1 - α - β) ≤ expected q D ε := by
  have hh := expected_lower hq ha (by intro; simp) trivial hp hy
  rwa [whole,pairs_size] at hh

theorem single_order {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (shapes (ranked p)).card = n-1 := by
  rw [(ranked_levels p).size,Nat.card_Icc]
  omega

theorem rank_sort {n : ℕ} (b : Fin n → ℝ) : ranked (Tuple.sort b).symm b := by
  intro i j h
  have hh := Tuple.monotone_sort b h
  simpa using hh

theorem given_order {n : ℕ} (p : Equiv.Perm (Fin n)) :
    ∃ T : Tree (Fin n), (∀ b, Tree.reads b T ≤ n-1) ∧
      ∀ b, ranked p b → (∀ i, 0 ≤ b i) → (Tree.run b T = true ↔ Allowed b) := by
  obtain ⟨T,ht⟩ := Tree.compile (menu (ranked p)) (upper _).1
  refine ⟨T,fun b => ?_,fun b hb hp => (ht b).1.trans ((upper _).2 b hb hp)⟩
  exact (ht b).2.trans_eq ((exact_size _ (stable _)).trans (single_order p))

theorem after_sort (n : ℕ) :
    ∃ T : Equiv.Perm (Fin n) → Tree (Fin n), ∀ b : Fin n → ℝ,
      (∀ i, 0 ≤ b i) → Tree.reads b (T (Tuple.sort b).symm) ≤ n-1 ∧
        (Tree.run b (T (Tuple.sort b).symm) = true ↔ Allowed b) := by
  choose T h using (given_order (n := n))
  exact ⟨T,fun b hb => ⟨(h _).1 b,(h _).2 b (rank_sort b) hb⟩⟩

theorem coordinate (ε : I → ℝ) (i : I) :
    cost univ (cut {i} (fun _ => 1)) ε = ε i := by
  rw [cost_of_cut]
  simp [cost]

end

end Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
