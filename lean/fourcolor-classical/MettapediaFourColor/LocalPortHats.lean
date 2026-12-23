import MettapediaFourColor.LocalPortCrownGain
import MettapediaFourColor.CycleBoundaryRepair
import MettapediaFourColor.ReferencePalette

/-!
# Releasing the five identified hats

The identified positions are 1, 3, 5, 7 and 9. Use their common colour
for the centre. If the remaining five forbidden colours vary, Franklin's
greedy cut fills the rim even though its length is odd. The constant case
is precisely the alternating boundary, where exterior exchanges are needed.
-/
namespace FourColor.Augment.Local.Port.Dual.Crown
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PhysicalKempeBoundary

abbrev Hats (w : Word 10) (c : Ink) := ∀ i, w (middle i + 1) = c

theorem hats {w : Word 10} {c : Ink} (ok : Proper w) (same : Hats w c) :
    Reaches Filled w := by
  have before (i) : w (middle i - 1) = c := by
    rw [show middle i - 1 = middle (i-1) + 1 from
      (show ∀ j, middle j - 1 = middle (j-1) + 1 by decide +kernel) i, same]
  have ne (i) : w (middle i) ≠ c := (ok _).trans_eq (same i)
  intro W _ H z dv p hp hw
  by_cases flat : ∀ i, w (middle i) = w (middle 0)
  · refine equal_cut (w := w) (a := w (middle 0) + c) (mt (ink_zero _ _).mp (ne 0)) ?_ dv p hp hw
    intro j
    obtain ⟨i,rfl|rfl⟩ :=
      (show ∀ j : Fin 10, ∃ i, j = middle i ∨ j = middle i - 1 by decide +kernel) j
    · rw [same,flat i]
    rw [before,sub_add_cancel,flat i,add_comm]
  let b (i : Fin 5) := palette.symm (w (middle i))
  have change : ¬∀ i, b i = b 0 := fun h => flat (fun i => palette.symm.injective (h i))
  obtain ⟨C,h⟩ := CycleBoundaryRepair.nonconstant (n := 3) (palette.symm c) b
    (fun i eq => ne i (palette.symm.injective eq)) change
  refine stop (P := Filled) (w := w) ?_ dv p hp hw
  refine ⟨c,fun i => palette (C i),fun i => ?_⟩
  have a : palette (C i) ≠ c := fun eq => (h i).1 (palette.eq_symm_apply.mpr eq)
  have f : palette (C i) ≠ w (middle i) := fun eq => (h i).2 (palette.eq_symm_apply.mpr eq)
  have e : (cycleGraph 5).Adj i (i+1) :=
    cycleGraph_adj.mpr (.inr (by abel))
  exact ⟨a,palette.injective.ne (C.valid e),by rw [before]; exact a,f,by rw [same]; exact a⟩

end FourColor.Augment.Local.Port.Dual.Crown
