import Mettapedia.Combinatorics.WitnessRigidity.TriggerWidth

/-!
# Counting survivors separately inside every block
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Y I : Type} {W : I → Finset Y} {U S : Finset Y}
variable {t k d q : ℕ}

def LocalCap (W : I → Finset Y) (t : ℕ) (U : Finset Y) :=
  ∀ i, (W i ∩ U).card ≤ t

theorem local_anti (W : I → Finset Y) (t : ℕ) : Antitone (LocalCap W t) :=
  fun _ _ h hu i => (card_le_card (inter_subset_inter (Subset.refl _) h)).trans (hu i)

theorem local_capacity (h : ∀ i, q*t < (W i).card) (i : I) :
    ResistantSet (LocalCap W t) q (W i) := by
  apply (count_capacity (h i)).localize _ (local_anti _ _)
  intro U hu he
  simpa only [inter_eq_right.mpr hu] using he i

/-- On each block the observer can be chosen after the surviving set is known.
Only its collisions on those very survivors are charged. -/
def Reports (k d : ℕ) (S : Finset Y) :=
  ∃ (O : Type) (p : Y → O), (S.image p).card ≤ k ∧
    ∀ o ∈ S.image p, (S.filter fun y => p y = o).card ≤ d

theorem report_size (h : Reports k d S) : S.card ≤ k*d := by
  obtain ⟨O,p,hk,hd⟩ := h
  have he := sum_le_sum hd
  rw [← card_eq_sum_card_fiberwise (f := p) (fun y hy => mem_image_of_mem p hy),
    sum_const,smul_eq_mul] at he
  exact he.trans (Nat.mul_le_mul_right _ hk)

theorem reports_iff : Reports k d S ↔ S.card ≤ k*d := by
  refine ⟨report_size,fun h => ?_⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card (Fin k × Fin d) by simpa)
  let p (y : Y) := if hy : y ∈ S then some (e ⟨y,hy⟩).1 else none
  let _ : DecidableEq (Option (Fin k)) := fun a b => Classical.propDecidable (a = b)
  refine ⟨Option (Fin k),p,?_,?_⟩
  · have hs : S.image p ⊆ univ.image some := by
      exact image_subset_iff.mpr fun y hy =>
        mem_image.mpr ⟨(e ⟨y,hy⟩).1,mem_univ _,by simp [p,hy]⟩
    exact (card_le_card hs).trans (card_image_le.trans (card_univ.trans_le (Fintype.card_fin _).le))
  intro o _
  let F := S.filter fun y => p y = o
  let a (y : F) : S := ⟨y,(mem_filter.mp y.property).1⟩
  have he (y : F) : some (e (a y)).1 = o := by
    simpa [p,a,(mem_filter.mp y.property).1] using (mem_filter.mp y.property).2
  have hi : Function.Injective (fun y : F => (e (a y)).2) := by
    intro x y hxy
    have hu := e.injective (Prod.ext (Option.some.inj ((he x).trans (he y).symm)) hxy)
    exact Subtype.ext (congrArg (fun u : S => u.val) hu)
  simpa [F] using Fintype.card_le_of_injective _ hi

theorem local_reports :
    LocalCap W (k*d) U ↔ ∀ i, Reports k d (W i ∩ U) := by
  simp only [LocalCap,reports_iff]

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
