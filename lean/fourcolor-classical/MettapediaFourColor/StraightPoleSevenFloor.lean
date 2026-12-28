import MettapediaFourColor.StraightPoleFloorSum

/-!
# The exposed seven needs only the classification five, six, or large
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Port.Wheel Parallel Ternary

theorem floor_cap (p y q : ℕ) :
    floorPay (min 7 p) (min 7 y) (min 7 q) = floorPay p y q := by
  simp only [floorPay,show ∀ x : ℕ, min 7 x = 5 ↔ x = 5 by omega,
    show ∀ x : ℕ, 7 ≤ min 7 x ↔ 7 ≤ x by omega]

set_option maxRecDepth 8192 in
theorem seven_check : ∀ a b c d e f : Fin 3,
    let g : Index 2 → ℕ := ![a.val+5,b.val+5,c.val+5,d.val+5,e.val+5,f.val+5,7]
    floorSum g ≤ 36 → cornerSeven g := by
  decide +kernel

theorem seven_floor (f : Index 2 → ℕ) (lo : ∀ i, 5 ≤ f i) (last : 7 ≤ f 6)
    (cheap : floorSum f ≤ 36) : cornerSeven f := by
  let g (i) := min 7 (f i)
  let c (i) : Fin 3 := ⟨g i - 5,by unfold g; omega⟩
  have shape : ![(c 0).val+5,(c 1).val+5,(c 2).val+5,(c 3).val+5,(c 4).val+5,
      (c 5).val+5,7] = g := by
    have read (i) : (c i).val+5 = g i := Nat.sub_add_cancel (le_min (by decide) (lo _))
    simp only [read]
    funext i
    fin_cases i <;> first | rfl | exact (min_eq_left last).symm
  have test := seven_check (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)
  dsimp only at test
  rw [shape] at test
  have pass : cornerSeven g := test (by simpa only [floorSum,g,floor_cap] using cheap)
  simpa only [cornerSeven,g,show ∀ x : ℕ, min 7 x = 5 ↔ x = 5 by omega,
    show ∀ x : ℕ, min 7 x = 6 ↔ x = 6 by omega] using pass

end
end FourColor.Augment.Local.Straight.Surround
