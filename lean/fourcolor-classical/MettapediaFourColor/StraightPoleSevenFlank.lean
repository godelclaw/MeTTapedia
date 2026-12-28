import MettapediaFourColor.StraightPoleFlankSum

/-!
# With a large neighbour, a seven below forty has an exposed repair
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Port.Wheel Parallel Ternary

theorem flank_cap (p y q : ℕ) :
    flankPay false (min 7 p) (min 7 y) (min 7 q) = flankPay false p y q := by
  simp only [flankPay,floor_cap,ne_eq,
    show ∀ x : ℕ, min 7 x = 6 ↔ x = 6 by omega,show ∀ x : ℕ, min 7 x = 5 ↔ x = 5 by omega]

set_option maxRecDepth 8192 in
theorem seven_flank_check : ∀ a b c d e f : Fin 3,
    let g : Index 2 → ℕ := ![a.val+5,b.val+5,c.val+5,d.val+5,e.val+5,f.val+5,7]
    flankSum false g < 40 → cornerSeven g := by
  decide +kernel

theorem seven_flank (f : Index 2 → ℕ) (lo : ∀ i, 5 ≤ f i) (last : 7 ≤ f 6)
    (cheap : flankSum false f < 40) : cornerSeven f := by
  let g (i) := min 7 (f i)
  let c (i) : Fin 3 := ⟨g i - 5,by unfold g; omega⟩
  have shape : ![(c 0).val+5,(c 1).val+5,(c 2).val+5,(c 3).val+5,(c 4).val+5,
      (c 5).val+5,7] = g := by
    have read (i) : (c i).val+5 = g i := Nat.sub_add_cancel (le_min (by decide) (lo _))
    simp only [read]
    funext i
    fin_cases i <;> first | rfl | exact (min_eq_left last).symm
  have test := seven_flank_check (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)
  dsimp only at test
  rw [shape] at test
  have pass : cornerSeven g := test (by simpa only [flankSum,g,flank_cap] using cheap)
  simpa only [cornerSeven,g,show ∀ x : ℕ, min 7 x = 5 ↔ x = 5 by omega,
    show ∀ x : ℕ, min 7 x = 6 ↔ x = 6 by omega] using pass

end
end FourColor.Augment.Local.Straight.Surround
