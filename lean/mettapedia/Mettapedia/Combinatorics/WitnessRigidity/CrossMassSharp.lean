import Mettapedia.Combinatorics.WitnessRigidity.CrossMassPlane

/-!
# An exact partner mass for every prime-power order
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossMass
open Finset
open scoped Classical

variable {A B : Type*}

noncomputable section

namespace Plane
variable {K : Type*} [Field K] [Fintype K]

theorem exact_count {l x : K × K} (h : meets l x) :
    partner meets incidence l x = 2 * freq K ^ 3 - freq K ^ 4 := by
  let f (m y : K × K) := if meets l y ∧ meets m x then incidence m y else 0
  have he (m : K × K) : ∑ y, f m y =
      if m = l then freq K ^ 3 else incidence m x := by
    by_cases hm : m = l
    · subst m
      rw [ite_eq_left rfl,← row l]
      apply sum_congr rfl
      intro y _
      by_cases hy : meets l y <;> simp [f,h,hy,incidence]
    rw [ite_eq_right hm]
    rw [sum_eq_single x]
    · by_cases hx : meets m x <;> simp [f,h,hx,incidence]
    · intro y _ hy
      unfold f
      split
      · next hh =>
        have ho : ¬meets m y := fun hu => hy ((thin h hh.1 hh.2 hu).resolve_left (Ne.symm hm)).symm
        simp [incidence,ho]
      · rfl
    · simp
  change (∑ m, ∑ y, f m y) = _
  have hh (m : K × K) : (if m = l then freq K ^ 3 else incidence m x) =
      incidence m x + if m = l then (freq K ^ 3 - freq K ^ 4) else 0 := by
    by_cases hm : m = l
    · subst m; simp [incidence,h]
    · simp [hm]
  simp_rw [he,hh]
  rw [sum_add_distrib,column]
  simp
  ring

theorem sharp (K : Type*) [Field K] [Fintype K] :
    let P := incidence (K := K)
    Law meets P ∧ Distribution (prob (K := K)) ∧ (∀ l x, P l x ≤ prob l * prob x) ∧
    mass P = freq K ∧ Bounded meets P ((2 - freq K) * mass P ^ 3) := by
  refine ⟨(relation K).1,probability K,(relation K).2,counts K,fun l x hx => ?_⟩
  rw [exact_count ((relation K).1.supported l x hx),counts]
  exact le_of_eq (by ring)

end Plane

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossMass
