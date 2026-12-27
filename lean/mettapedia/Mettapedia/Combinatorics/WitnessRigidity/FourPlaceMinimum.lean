import Mettapedia.Combinatorics.WitnessRigidity.FourPlaceBank
import Mettapedia.Combinatorics.WitnessRigidity.FourPlaceUpper

/-!
# Eleven squares always admit an anchored table with no complete face
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FourPlace
open Finset Equiv EdgeRank PlaceArc
open scoped Classical

variable {K : Type*} [Field K]

theorem left_over (p : Index → Bool) (l : List Index) (k mask : ℕ)
    (bound : (l.filter p).length ≤ k) (ok : cover l k mask = true) :
    ∃ i, mask.testBit i = true ∧ ∀ a ∈ l, p a = true → (bank a).testBit i = true := by
  induction l generalizing k mask with
  | nil =>
    obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero (show mask ≠ 0 by simpa [cover] using ok)
    exact ⟨i,hi,by simp⟩
  | cons a l ih =>
    cases k with
    | zero =>
      obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero (show mask ≠ 0 by simpa [cover] using ok)
      have none := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound))
      exact ⟨i,hi,fun b hb e => (none b hb e).elim⟩
    | succ k =>
      rw [cover,Bool.and_eq_true] at ok
      rw [List.filter_cons] at bound
      split at bound
      next h =>
        obtain ⟨i,z,H⟩ := ih k (mask &&& bank a) (by simpa using bound) ok.1
        rw [Nat.testBit_and,Bool.and_eq_true] at z
        refine ⟨i,z.1,fun b hb he => ?_⟩
        rcases List.mem_cons.mp hb with rfl|e
        · exact z.2
        exact H _ e he
      next h =>
        obtain ⟨i,z,H⟩ := ih _ _ bound ok.2
        refine ⟨i,z,fun b hb he => ?_⟩
        rcases List.mem_cons.mp hb with rfl|e
        · exact (h he).elim
        exact H _ e he

theorem lower (s : Finset Index) (force : Suffices s) : 12 ≤ s.card := by
  by_contra! h
  let p := fun i => decide (i ∈ s)
  have size : ((List.finRange 18).filter p).length ≤ 11 := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter p),List.toFinset_filter,
      List.toFinset_finRange,show univ.filter (fun i => p i = true) = s by ext; simp [p]]
    exact Nat.le_of_lt_succ h
  obtain ⟨i,hi,sat⟩ := left_over p _ _ _ size checked
  rw [Nat.testBit_two_pow_sub_one] at hi
  let j : Fin 59 := ⟨i,of_decide_eq_true hi⟩
  obtain ⟨a,ha⟩ := force _ (anchored j) (fun u hu => agrees u j (sat u (by simp) (by simp [p,hu])))
  exact misses j a ha

theorem minimum : IsLeast {k : ℕ | ∃ s : Finset Index, Suffices s ∧ s.card = k} 12 := by
  refine ⟨⟨chosen,upper,size⟩,?_⟩
  rintro _ ⟨s,h,rfl⟩
  exact lower s h

end Mettapedia.Combinatorics.WitnessRigidity.FourPlace
