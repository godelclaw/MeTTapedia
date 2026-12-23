import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Iterate

/-!
# A memory bound from a single visit

Fix a deterministic update and count only visits to a designated part
of memory. At a given time the prefix through that state is injective,
or the state has a return whose intervening orbit is injective. Thus
either the prefix charge or a return charge fits in the designated part.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Controller
open Finset Function
variable {M : Type*} (f : M → M) (P : M → Prop) [DecidablePred P]

def visits (x : M) (n : ℕ) := ∑ i ∈ range n, if P (f^[i] x) then 1 else 0

@[simp] theorem visits_zero (x : M) : visits f P x 0 = 0 := by simp [visits]

theorem visits_succ (x : M) (n : ℕ) :
    visits f P x (n+1) = visits f P x n + if P (f^[n] x) then 1 else 0 := by
  simp only [visits,sum_range_succ]

theorem visits_cons (x : M) (n : ℕ) :
    visits f P x (n+1) = visits f P (f x) n + if P x then 1 else 0 := by
  simp only [visits,sum_range_succ',iterate_succ_apply,iterate_zero_apply]
  rfl

theorem visits_mono (x : M) : Monotone (visits f P x) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [visits_succ]
  exact Nat.le_add_right _ _

omit [DecidablePred P] in
theorem repeat_later {x : M} {i j k : ℕ} (same : f^[i] x = f^[j] x)
    (le : i ≤ k) : f^[k] x = f^[k-i+j] x := by
  calc
    _ = f^[k-i] (f^[i] x) := by rw [← iterate_add_apply,Nat.sub_add_cancel le]
    _ = _ := by rw [same,iterate_add_apply]

omit [DecidablePred P] in
theorem period_of_collision (x : M) (n : ℕ)
    (collision : ¬ Set.InjOn (fun i => f^[i] x) ↑(range (n+1))) :
    ∃ k : ℕ, 0 < k ∧ f^[k] (f^[n] x) = f^[n] x := by
  have pair : ∃ i j : ℕ, i < j ∧ j ≤ n ∧ f^[i] x = f^[j] x := by
    by_contra! no
    apply collision
    intro i hi j hj eq
    have := mem_range.mp hi
    have := mem_range.mp hj
    rcases lt_trichotomy i j with lt | e | lt
    · exact (no i j lt (by omega) eq).elim
    · exact e
    exact (no j i lt (by omega) eq.symm).elim
  obtain ⟨i,j,lt,le,e⟩ := pair
  refine ⟨j-i,by omega,?_⟩
  rw [← iterate_add_apply,show j-i+n = n-i+j by omega]
  exact (repeat_later f e (by omega)).symm

omit [DecidablePred P] in
theorem simple_return {x : M} (h : ∃ k : ℕ, 0 < k ∧ f^[k] x = x) :
    ∃ k : ℕ, 0 < k ∧ f^[k] x = x ∧ Set.InjOn (fun i => f^[i] x) ↑(range k) := by
  classical
  let k := Nat.find h
  obtain ⟨pos,eq⟩ := Nat.find_spec h
  have last : ∀ i j, i < j → j < k → f^[i] x ≠ f^[j] x := by
    intro i j ij jk same
    have ret : f^[k-j+i] x = x := by
      rw [← repeat_later f same.symm jk.le]
      exact eq
    exact Nat.find_min h (show k-j+i < k by omega) ⟨by omega,ret⟩
  refine ⟨k,pos,eq,?_⟩
  intro i hi j hj same
  rcases lt_trichotomy i j with lt | e | lt
  · exact (last i j lt (mem_range.mp hj) same).elim
  · exact e
  exact (last j i lt (mem_range.mp hi) same.symm).elim

variable [Fintype M]

theorem visits_le {x : M} {n : ℕ} (inj : Set.InjOn (fun i => f^[i] x) ↑(range n)) :
    visits f P x n ≤ (univ.filter P).card := by
  simp only [visits,sum_boole,Nat.cast_id]
  refine card_le_card_of_injOn (fun i => f^[i] x) ?_ (inj.mono (filter_subset _ _))
  exact fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩

theorem memory_bound (x : M) (n : ℕ) {h : ℕ}
    (before : h ≤ visits f P x (n+1))
    (returns : ∀ k : ℕ, 0 < k → f^[k] (f^[n] x) = f^[n] x → h ≤ visits f P (f^[n] x) k) :
    h ≤ (univ.filter P).card := by
  by_cases inj : Set.InjOn (fun i => f^[i] x) ↑(range (n+1))
  · exact before.trans (visits_le f P inj)
  obtain ⟨k,pos,eq,hk⟩ := simple_return f (period_of_collision f x n inj)
  exact (returns k pos eq).trans (visits_le f P hk)

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Controller
