import MettapediaFourColor.StraightPoleNoFourCosts

/-!
# Outside an expensive triple there is no second expensive pair
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Port.Wheel Parallel Ternary

variable {n : ℕ}


variable {f : Index n → ℕ}

theorem cost_next (i : Index n) : i ≠ i+1 := by
  intro eq
  have hh := add_left_cancel (show i + 0 = i + 1 by rw [add_zero]; exact eq)
  have := congrArg Fin.val hh
  simp at this

theorem ExactRim.high_tail (h : ExactRim f) {i j : Index n}
    (a : 8 ≤ f i) (b : 8 ≤ f (i+1)) (c : 8 ≤ f (i+1+1))
    (out : j ∉ ({i,i+1,i+1+1} : Finset _)) (big : 8 ≤ f j) :
    j+1 ∉ ({i,i+1,i+1+1} : Finset _) ∧ j-1 ∉ ({i,i+1,i+1+1} : Finset _) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at out ⊢
  constructor
  · rintro (eq | eq | eq)
    · apply h.not_four j big <;> rwa [eq]
    · exact out (.inl (add_right_cancel eq))
    exact out (.inr (.inl (add_right_cancel eq)))
  rintro (eq | eq | eq) <;> rw [sub_eq_iff_eq_add] at eq
  · exact out (.inr (.inl eq))
  · exact out (.inr (.inr eq))
  exact h.not_four i a b c (eq ▸ big)

theorem ExactRim.tail_multiple (h : ExactRim f) {i : Index n}
    (a : 8 ≤ f i) (b : 8 ≤ f (i+1)) (c : 8 ≤ f (i+1+1))
    (few : (∑ j ∈ Finset.univ \ {i,i+1,i+1+1}, f j) < 16) :
    5 ∣ ∑ j ∈ Finset.univ \ {i,i+1,i+1+1}, f j := by
  let s := Finset.univ \ ({i,i+1,i+1+1} : Finset (Index n))
  apply Finset.dvd_sum
  intro j hj
  have y := h.arc (j-1)
  rw [sub_add_cancel] at y
  by_contra miss
  have big : 8 ≤ f j := by have := y.1; omega
  have pair : 8 ≤ f (j-1) ∨ 8 ≤ f (j+1) := by
    rcases (show f j = 8 ∨ f j = 9 by have := y.1; omega) with u|u
    · exact .inl (y.2.2.1 u).1
    exact (y.2.2.2 u).2.2
  obtain ⟨left,right⟩ := h.high_tail a b c (Finset.mem_sdiff.mp hj).2 big
  have forbid (k) (m : k ∈ s) (ne : j ≠ k) (v : 8 ≤ f k) : False := by
    have sub : ({j,k} : Finset _) ⊆ s := Finset.insert_subset hj (Finset.singleton_subset_iff.mpr m)
    have z := (Finset.sum_le_sum_of_subset (f := f) sub).trans_lt few
    rw [Finset.sum_pair ne] at z
    omega
  rcases pair with u|u
  · exact forbid _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,right⟩)
      (fun e => cost_next (j-1) (e.symm.trans (sub_add_cancel j 1).symm)) u
  exact forbid _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,left⟩) (cost_next j) u

end
end FourColor.Augment.Local.Straight.Surround
