import Mettapedia.Combinatorics.WitnessRigidity.TriggerLines

/-!
# Coupling the signs seen by two decreasing tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
open Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E F : Finset I} {i j : I}
variable {x y : Pair I} {X Y : Finset (Pair I)} {a b : Option Bool}
variable {P Q : Finset I → Prop}

/-- The second test sees the positive sign on U and the negative sign elsewhere. -/
def other (U : Finset I) (x : Pair I) := univ.filter fun i =>
  x i = some (decide (i ∈ U))

theorem mem_other : i ∈ other U x ↔ x i = some (decide (i ∈ U)) := by simp [other]

theorem other_in (hx : x ∈ cube S) (U : Finset I) : other U x ⊆ S := by
  intro j hj
  by_contra hn
  simpa [mem_cube.mp hx j hn] using mem_other.mp hj

theorem opposite (x : Pair I) : other ∅ x = passive x := by
  ext j
  simp [mem_other,mem_passive]

theorem coupled (hx : x ∈ cube S) : other S x = active x := by
  ext j
  by_cases hj : j ∈ S
  · simp [mem_other,mem_active,hj]
  exact iff_of_false (mt (@other_in _ _ _ _ hx S j) hj) (mt (@active_in _ _ _ _ hx j) hj)

theorem realize (E F : Finset I) : other (E ∩ F) (paint E (F \ E)) = F := by
  ext j
  by_cases he : j ∈ E <;> by_cases hf : j ∈ F <;> simp [mem_other,he,hf,paint]

theorem active_put (hi : x i = none) (a : Option Bool) :
    active (put i a x) = if a = some true then insert i (active x) else active x := by
  split_ifs with h
  · ext j
    by_cases hj : j = i
    · simp [hj,mem_active,h]
    simp [hj,mem_active,put_other hj]
  ext j
  by_cases hj : j = i
  · simp [hj,mem_active,h,hi]
  simp [mem_active,put_other hj]

theorem other_put (hi : x i = none) (U : Finset I) (a : Option Bool) :
    other U (put i a x) =
      if a = some (decide (i ∈ U)) then insert i (other U x) else other U x := by
  split_ifs with h
  · ext j
    by_cases hj : j = i
    · simp [hj,mem_other,h]
    simp [hj,mem_other,put_other hj]
  ext j
  by_cases hj : j = i
  · simp [hj,mem_other,h,hi]
  simp [mem_other,put_other hj]

theorem other_insert (hi : x i = none) (U : Finset I) :
    other (insert i U) x = other U x := by
  ext j
  by_cases hj : j = i
  · simp [hj,mem_other,hi]
  simp [mem_other,hj]

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
