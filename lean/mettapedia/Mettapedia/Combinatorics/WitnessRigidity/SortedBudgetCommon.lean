import Mettapedia.Combinatorics.WitnessRigidity.SortedBudgetProject

/-!
# Gluing at fixed thresholds, with no numerical comparison required
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SortedBudget
open Finset JointTest LinearBudget
open scoped Classical

variable {I : Type*}
noncomputable section

universe u
variable {X Y : Type u} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π ρ : X × Y → ℝ}
variable {f : X × Y → ℝ} {T : X × Y → Prop}

open Quantile

variable [LinearOrder X] [LinearOrder Y]

theorem exists_ordered (hp : Law p) (hq : Law q) : ∃ ρ, Joint p q ρ ∧ Ordered ρ := by
  let A : Bool → Type u := Bool.rec X Y
  let ft : ∀ i, Fintype (A i) := fun i =>
    Bool.rec (motive := fun i => Fintype (A i)) (inferInstance : Fintype X)
      (inferInstance : Fintype Y) i
  let lo : ∀ i, LinearOrder (A i) := fun i =>
    Bool.rec (motive := fun i => LinearOrder (A i)) (inferInstance : LinearOrder X)
      (inferInstance : LinearOrder Y) i
  let μ : ∀ i, A i → ℝ := Bool.rec (motive := fun i => A i → ℝ) p q
  have hh : @Rows Bool ℝ A inferInstance inferInstance ft μ 1 := by
    refine @Rows.mk Bool ℝ A inferInstance inferInstance ft μ 1 ?_ ?_
    · rintro (_|_)
      · exact hp.nn
      · exact hq.nn
    · rintro (_|_)
      · exact hp.total
      · exact hq.total
  obtain ⟨_,_,h⟩ := @exists_sorted Bool ℝ A inferInstance inferInstance inferInstance μ 1 lo inferInstance ft hh zero_le_one
  exact @project Bool A ft lo _ _ μ 1 h false true

theorem common (hp : Law p) (hq : Law q) {F : I → X × Y → ℝ}
    (hf : ∀ i, Fits Chain (F i)) :
    (∀ i, ∃ π, Joint p q π ∧ mean π (F i) ≤ 0) ↔
      ∃ ρ, Joint p q ρ ∧ Ordered ρ ∧ ∀ i, mean ρ (F i) ≤ 0 := by
  constructor
  · intro h
    obtain ⟨ρ,hρ,ho⟩ := exists_ordered hp hq
    exact ⟨ρ,hρ,ho,(simultaneous hρ ho.meets hf).mp h⟩
  · rintro ⟨ρ,hρ,_,hh⟩ i
    exact ⟨ρ,hρ,hh i⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SortedBudget
