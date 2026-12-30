import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveLower

/-!
# The leading coefficient is necessary even for a single hereditary test
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open Filter
open scoped Real
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {a b : ℝ}


def silent (D : Finset I) : Prop := D = ∅

theorem silent_down (I : Type) : Antitone (@silent I) := by
  intro X Y hh hy
  change Y = ∅ at hy
  exact subset_empty.mp (hy ▸ (show X ⊆ Y from hh))

theorem silent_prohibits (S : Finset I) : prohibited S silent = S := by
  ext
  simp [prohibited,silent]

variable [Fintype I]

theorem silent_loss (hf : F ⊆ S.powerset) :
    best S silent - total S F silent = defect S F := by
  rw [by_active hf,maximum_by_active]
  have he : S.powerset.filter silent = {∅} := by
    ext D
    simp [silent]
    grind
  rw [he,sum_singleton,sdiff_empty,defect,blind,silentSets]
  congr 1
  exact sum_congr (filter_congr fun _ _ => Iff.rfl) (fun _ _ => rfl)

theorem hereditary_lower (ha : a < leading) :
    ∀ᶠ n : ℕ in atTop, ∀ {I : Type} [Fintype I] (S : Finset I), S.card = n →
      ∃ (H : Finset I → Prop), Antitone H ∧ H ∅ ∧ (prohibited S H).card = n ∧
        ∃ F ⊆ S.powerset, ∀ R, Supports S H R →
          a * Real.sqrt n * ((best S H - total S F H : ℕ) : ℝ) <
            (distance F R.powerset : ℝ) := by
  filter_upwards [uniform_lower ha] with n hn I _ S hs
  obtain ⟨F,hf,he,_,hd⟩ := hn S hs
  refine ⟨silent,silent_down I,rfl,by rw [silent_prohibits,hs],F,hf,fun R hr => ?_⟩
  rw [silent_loss hf,he]
  exact hd R hr.1

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
