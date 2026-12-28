import MettapediaFourColor.StraightPoleHighTail

/-!
# Equality permits neither eight nor nine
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

theorem ExactRim.no_eight (h : ExactRim f) (j : Index n) : f j ≠ 8 := by
  intro eq
  let i := j-1
  have b : f (i+1) = 8 := by rwa [show i+1 = j from sub_add_cancel _ _]
  obtain ⟨a,c⟩ := (h.arc i).2.2.1 b
  have lo : f (i-1) < 8 := by
    by_contra! hh
    apply h.not_four (i-1) hh <;> rw [sub_add_cancel] <;> omega
  have hi : f (i+1+1+1) < 8 := lt_of_not_ge (h.not_four _ a b.ge c)
  have l := h.arc (i-1)
  rw [sub_add_cancel] at l
  have x := (l.outer lo a).1
  have y := ((h.arc (i+1)).inner hi c).1
  have small := l.1
  have other := (h.arc (i+1)).1
  have sk := steps (i+1)
  rw [add_sub_cancel_right] at sk
  have part := Finset.sum_sdiff (f := f)
    (Finset.subset_univ ({i,i+1,i+1+1} : Finset _))
  rw [h.total,Finset.sum_insert (by simp only [Finset.mem_insert,Finset.mem_singleton,
    cost_next,sk,or_self,not_false_eq_true]),Finset.sum_pair (cost_next _)] at part
  have k := h.tail_multiple a b.ge c (by omega)
  omega

theorem ExactRim.fives (h : ExactRim f) (i : Index n) : 5 ∣ f i := by
  let extra (j : Index n) := if f j = 9 then 1 else 0
  have forms (j) : f j = 0 ∨ f j = 5 ∨ f j = 9 ∨ f j = 10 := by
    have := (h.arc (j-1)).1
    rw [sub_add_cancel] at this
    have := h.no_eight j
    omega
  have cap := Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
    show 9 * extra j ≤ f j by unfold extra; split <;> omega)
  rw [h.total,← Finset.mul_sum] at cap
  have mult : 5 ∣ ∑ j, (f j + extra j) := by
    apply Finset.dvd_sum
    intro j _
    have := forms j
    unfold extra
    split <;> omega
  rw [Finset.sum_add_distrib,h.total] at mult
  have near := Finset.single_le_sum (f := extra) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have := forms i
  change (if f i = 9 then 1 else 0) ≤ _ at near
  split at near <;> omega

end
end FourColor.Augment.Local.Straight.Surround
