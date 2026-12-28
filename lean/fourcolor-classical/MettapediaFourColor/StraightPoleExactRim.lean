import MettapediaFourColor.StraightPoleTightSix

/-!
# Seven positions suffice to exclude a block of four large savings
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Port.Wheel Parallel Ternary

variable {n : ℕ}


/-- Local constraints on three consecutive savings. -/
def AroundCost (l z r : ℕ) : Prop :=
  (z = 0 ∨ z = 5 ∨ z = 8 ∨ z = 9 ∨ z = 10) ∧
  (z = 0 → 8 ≤ l ∨ 8 ≤ r) ∧
  (z = 8 → 8 ≤ l ∧ 8 ≤ r) ∧
  (z = 9 → 5 ≤ l ∧ 5 ≤ r ∧ (8 ≤ l ∨ 8 ≤ r))

structure ExactRim (f : Index n → ℕ) : Prop where
  room : 7 ≤ n + 5
  total : ∑ i, f i = 40
  arc : ∀ i, AroundCost (f i) (f (i+1)) (f (i+1+1))

variable {f : Index n → ℕ}

theorem ExactRim.seven (h : ExactRim f) (i : Index n) :
    f i + f (i+1) + f (i+1+1) + f (i+1+1+1) + f (i+1+1+1+1) +
      f (i+1+1+1+1+1) + f (i+1+1+1+1+1+1) ≤ 40 := by
  let e : Fin 7 ↪ Index n :=
    ⟨fun j => i + Fin.castLE h.room j,by
      intro j k eq
      have c : Fin.castLE h.room j = Fin.castLE h.room k := add_left_cancel (a := i) eq
      exact Fin.ext (congrArg (fun x : Index n => x.val) c)⟩
  have b := Finset.sum_le_sum_of_subset (f := f)
    (Finset.subset_univ (Finset.univ.map e))
  rw [h.total,Finset.sum_map,Fin.sum_univ_succ] at b
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at b
  have e0 : e 0 = i := add_zero i
  have es (j : Fin 6) : e j.succ = e j.castSucc + 1 := by
    change i + _ = i + Fin.castLE h.room j.castSucc + 1
    rw [add_assoc]
    apply congrArg (i + ·)
    ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by have := h.room; omega :
      (j.val + 1) < n + 5)]
  change f (e 0) + (f (e 1) + (f (e 2) + (f (e 3) +
    (f (e 4) + (f (e 5) + f (e 6)))))) ≤ 40 at b
  have e1 : e 1 = i+1 := (es 0).trans (congrArg (· + 1) e0)
  have e2 : e 2 = i+1+1 := (es 1).trans (congrArg (· + 1) e1)
  have e3 : e 3 = i+1+1+1 := (es 2).trans (congrArg (· + 1) e2)
  have e4 : e 4 = i+1+1+1+1 := (es 3).trans (congrArg (· + 1) e3)
  have e5 : e 5 = i+1+1+1+1+1 := (es 4).trans (congrArg (· + 1) e4)
  have e6 : e 6 = i+1+1+1+1+1+1 := (es 5).trans (congrArg (· + 1) e5)
  rw [e0,e1,e2,e3,e4,e5,e6] at b
  simpa only [add_assoc] using b

end
end FourColor.Augment.Local.Straight.Surround
