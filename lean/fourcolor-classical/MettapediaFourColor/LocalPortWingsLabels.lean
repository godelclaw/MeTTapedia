import MettapediaFourColor.LocalPortWingsShort

/-!
# Separate all labels using two distant vertices
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
namespace Wings
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}

instance (c : Cell) (i j : Label) : Decidable (Bend c i j) := by
  unfold Bend
  infer_instance

instance (i j : Label) : Decidable (Short i j) := by
  unfold Short
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem classify : ∀ i j : Label, i < j →
    (i = 11 ∧ j = 15) ∨ (i = 13 ∧ j = 17) ∨ Short i j := by
  decide +kernel

variable [Finite W] {z : Label → W} (geo : WheelGeometricDomain.Data R)
    (h : Chart R z)
include geo h

omit [Finite W] in
theorem Chart.link {c : Cell} {i j : Label} (s : Step c i j) : G.Adj (z i) (z j) :=
  (Corner.rotate R geo.triangular (h.corner s)).1

theorem Chart.inj (far : ∀ t : G.Walk (z 9) (z 14), 4 ≤ t.length) :
    Function.Injective z := by
  have sep (i j : Label) (lt : i < j) : z i ≠ z j := by
    rcases classify i j lt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|p
    · intro eq
      have u := h.link geo (show Step 2 10 9 from by decide +kernel)
      have v := h.link geo (show Step 4 11 10 from by decide +kernel)
      have w := h.link geo (show Step 7 15 14 from by decide +kernel)
      rw [← eq] at w
      exact (by decide : ¬ 4 ≤ 3) (far (.cons u.symm (.cons v.symm (.cons w .nil))))
    · intro eq
      have u := h.link geo (show Step 2 9 8 from by decide +kernel)
      have v := h.link geo (show Step 6 8 17 from by decide +kernel)
      have w := h.link geo (show Step 5 14 13 from by decide +kernel)
      rw [eq] at w
      exact (by decide : ¬ 4 ≤ 3) (far (.cons u (.cons v (.cons w.symm .nil))))
    · exact h.short geo lt.ne p
  intro i j e
  by_contra ne
  exact (lt_or_gt_of_ne ne).elim (fun l => sep i j l e) (fun l => sep j i l e.symm)

end Wings
end
end FourColor.Augment.Local.Port.Wheel.Parallel
