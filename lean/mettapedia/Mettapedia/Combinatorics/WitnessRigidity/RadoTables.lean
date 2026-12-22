import Mettapedia.Combinatorics.WitnessRigidity.RadoFunctions

/-!
# Exact cost of label-dependent interpolation
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Rado
open scoped Classical
open Finset Module
variable {X J K : Type*} [Field K] [Fintype X]

variable [Fintype J] [DecidableEq J] {W : J → Tests K X}

def Interpolates (W : J → Tests K X) (c : X → J) :=
  ∀ j, ∀ f : Fiber c j → K, ∃ g ∈ W j, ∀ i : Fiber c j, g i.val = f i

omit [Fintype J] in
theorem interpolate_iff {c : X → J} :
    Interpolates W c ↔ Assign K (fun j => samples (W j)) c := by
  constructor
  · intro h j
    exact ⟨_,fun _ => rfl,independent (p := fun i : Fiber c j => i.val) (h j)⟩
  intro h j
  obtain ⟨f,t,r⟩ := h j
  have eq : f = row (W j) ∘ (fun i : Fiber c j => i.val) := funext t
  rw [eq] at r
  exact interpolate r

theorem quota_iff (h : ∀ j, Homogeneous (W j)) (q : J → ℕ) :
    (∃ c : X → J, Interpolates W c ∧ ∀ j, Fintype.card (Fiber c j) ≤ q j) ↔
      Fintype.card X ≤ ∑ j, min (q j) (finrank K (W j)) := by
  simp_rw [interpolate_iff,← dimension]
  exact symmetric_iff fun j => (h j).symmetric

theorem capacity_iff (h : ∀ j, Homogeneous (W j)) :
    (∃ c : X → J, Interpolates W c) ↔ Fintype.card X ≤ ∑ j, finrank K (W j) := by
  constructor
  · rintro ⟨c,a⟩
    have le (j) : Fintype.card (Fiber c j) ≤ Fintype.card X :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    exact ((quota_iff h (fun _ => Fintype.card X)).mp ⟨c,a,le⟩).trans
      (sum_le_sum fun _ _ => min_le_right _ _)
  intro t
  obtain ⟨c,a,_⟩ := (quota_iff h (fun j => finrank K (W j))).mpr (by simpa using t)
  exact ⟨c,a⟩

theorem prescribed_tables (h : ∀ j, Homogeneous (W j)) {q : J → ℕ}
    (cap : ∀ j, q j ≤ finrank K (W j)) (total : ∑ j, q j = Fintype.card X) :
    ∃ c : X → J, Interpolates W c ∧ ∀ j, Fintype.card (Fiber c j) = q j := by
  simp_rw [interpolate_iff]
  exact prescribed (fun j => (h j).symmetric) (fun j => by rw [dimension]; exact cap j) total

end Mettapedia.Combinatorics.WitnessRigidity.Rado
