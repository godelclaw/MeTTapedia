import MettapediaFourColor.StraightPoleSevenFlank

/-!
# With a large neighbour, an eight saves at least forty
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Port.Wheel Parallel Ternary

set_option maxRecDepth 8192 in
theorem eight_flank_check : ∀ a b c d e f h : Fin 3,
    let g : Index 3 → ℕ := ![a.val+5,b.val+5,c.val+5,d.val+5,e.val+5,f.val+5,h.val+5,7]
    40 ≤ flankSum false g := by
  decide +kernel

theorem eight_flank (f : Index 3 → ℕ) (lo : ∀ i, 5 ≤ f i) (last : 7 ≤ f 7) :
    40 ≤ flankSum false f := by
  let g (i) := min 7 (f i)
  let c (i) : Fin 3 := ⟨g i - 5,by unfold g; omega⟩
  have shape : ![(c 0).val+5,(c 1).val+5,(c 2).val+5,(c 3).val+5,(c 4).val+5,
      (c 5).val+5,(c 6).val+5,7] = g := by
    have read (i) : (c i).val+5 = g i := Nat.sub_add_cancel (le_min (by decide) (lo _))
    simp only [read]
    funext i
    fin_cases i <;> first | rfl | exact (min_eq_left last).symm
  have test := eight_flank_check (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)
  dsimp only at test
  rw [shape] at test
  simpa only [flankSum,g,flank_cap] using test

end
end FourColor.Augment.Local.Straight.Surround
