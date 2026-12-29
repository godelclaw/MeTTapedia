import Mettapedia.Combinatorics.WitnessRigidity.PackingSum

/-!
# Covering a target by weighted incidences and orthogonal residuals
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PackingBound
open Finset
open scoped Classical BigOperators

noncomputable section


variable {T : Type*} {R : T → T → Prop}

theorem incidence {F : Type} [Fintype F] (w : F → ℚ) (a : T → F → Prop)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ s t, R s t → ∀ i, a s i → ¬a t i) :
    Covers R (fun t => ∑ i, if a t i then w i else 0) (∑ i, w i) := by
  let v (t i) : ℚ := if a t i then 1 else 0
  refine ⟨F,inferInstance,w,fun _ => 1,v,⟨hw,?_,?_⟩,?_,?_⟩
  · intro t
    apply sum_le_sum
    intro i _
    by_cases h : a t i <;> simp [v,h]
  · intro s t e
    apply sum_eq_zero
    intro i _
    by_cases h : a s i
    · simp [v,hd s t e i h]
    simp [v,h]
  · intro t
    apply sum_le_sum
    intro i _
    by_cases h : a t i <;> simp [v,h]
  simp [dot]

end

end Mettapedia.Combinatorics.WitnessRigidity.PackingBound
