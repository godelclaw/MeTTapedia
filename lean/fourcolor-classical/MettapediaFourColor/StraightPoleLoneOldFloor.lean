import MettapediaFourColor.StraightPoleFortyLone

/-!
# Either the old floor was a multiple of five or it gains four units
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Port.Wheel Parallel Ternary

variable {n : ℕ}

theorem hex_step {p y q : ℕ}
    (l : p = 5 ∨ p = 6) (m : y = 5 ∨ y = 6) (r : q = 5 ∨ q = 6) :
    floorPay p y q ≤ flankPay true p y q ∧
    ((y = 6 ∧ (p = 6 ∨ q = 6)) → floorPay p y q + 2 ≤ flankPay true p y q) ∧
    ((y = 6 → p ≠ 6 ∧ q ≠ 6) → 5 ∣ floorPay p y q) := by
  rcases l with rfl|rfl <;> rcases m with rfl|rfl <;> rcases r with rfl|rfl <;> decide

theorem lone_old_floor (f : Index n → ℕ) (low : ∀ i, f i = 5 ∨ f i = 6)
    (cheap : flankSum true f < 40) : floorSum f ≤ 35 := by
  let L (i) := floorPay (f i) (f (i+1)) (f (i+1+1))
  let M (i) := flankPay true (f i) (f (i+1)) (f (i+1+1))
  have b (i) := hex_step (low i) (low (i+1)) (low (i+1+1))
  have base (i) : L i ≤ M i := (b i).1
  change (∑ i, M i) < 40 at cheap
  change (∑ i, L i) ≤ 35
  by_cases meet : ∃ i, f (i+1) = 6 ∧ f (i+1+1) = 6
  · obtain ⟨i,h,k⟩ := meet
    have ne : i ≠ i+1 := by
      intro eq
      have hh := add_left_cancel (show i + 0 = i + 1 by rw [add_zero]; exact eq)
      have := congrArg Fin.val hh
      simp at this
    have aa : L i + 2 ≤ M i := (b i).2.1 ⟨h,.inr k⟩
    have bb : L (i+1) + 2 ≤ M (i+1) := (b (i+1)).2.1 ⟨k,.inl h⟩
    let T := Finset.univ.erase i
    have mem : i+1 ∈ T := Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩
    have tail := Finset.sum_le_sum (s := T.erase (i+1)) fun j _ => base j
    rw [← Finset.add_sum_erase _ M (Finset.mem_univ i),
      ← Finset.add_sum_erase T M mem] at cheap
    rw [← Finset.add_sum_erase _ L (Finset.mem_univ i),
      ← Finset.add_sum_erase T L mem]
    omega
  have div : 5 ∣ ∑ i, L i := by
    apply Finset.dvd_sum
    intro i _
    refine (b i).2.2 (fun h => ⟨?_,fun k => meet ⟨i,h,k⟩⟩)
    intro k
    exact meet ⟨i-1,by rwa [sub_add_cancel],by rwa [sub_add_cancel]⟩
  have := Finset.sum_le_sum (s := Finset.univ) fun i _ => base i
  omega

end
end FourColor.Augment.Local.Straight.Surround
