import MettapediaFourColor.StraightPoleEightWindow
import MettapediaFourColor.LocalPortTernaryTripleNine

/-!
# Equality on a nine-position rim forces three equal blocks
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c d u : W}

open Port.Wheel Parallel Ternary

theorem nine_window (f : Index 4 → ℕ) (one : ∀ i, f i ≤ 1)
    (tight : ∀ i, f i + f (i + 1) + f (i + 1 + 1) = 2) :
    ∃ i, ∀ j, tripleNine.width j = 1 → f (i-j) = 1 := by
  have shift (i) : f (i+1+1+1) = f i := by
    have := tight i
    have := tight (i+1)
    omega
  obtain ⟨i,a,b⟩ : ∃ i, f i = 1 ∧ f (i+1) = 1 := by
    have h := tight 0
    have e := shift 0
    have a := one 0
    have b := one (0+1)
    have c := one (0+1+1)
    by_contra! no
    have x := no 0
    have y := no (0+1)
    have z := no (0+1+1)
    omega
  refine ⟨i+1,?_⟩
  have marks : ∀ j : Index 4, tripleNine.width j = 1 →
      j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 4 ∨ j = 6 ∨ j = 7 := by decide +kernel
  have move (t) : f (t-3) = f t := by
    rw [← shift (t-3),show t-3+1+1+1 = t by abel]
  intro j hj
  rcases marks j hj with rfl|rfl|rfl|rfl|rfl|rfl
  · simpa only [sub_zero] using b
  · simpa only [add_sub_cancel_right] using a
  · exact (move _).trans b
  · rw [show i+1-4 = i-3 by abel,move,a]
  · rw [show i+1-6 = i+1-3-3 by abel,move,move,b]
  rw [show i+1-7 = i-3-3 by abel,move,move,a]

include geo in
theorem nine_fit (d : G.Dart) (deg : G.degree d.fst = 4 + 5)
    (low : ∀ i : Index 4, G.degree (petal R d i) = 5 ∨ G.degree (petal R d i) = 6)
    (w : Windows (n := 4) (fun i => pent G (petal R d i)) (fun i => save G (petal R d i)))
    (cheap : saved G d.fst ≤ 30) : FitsRim R d.fst := by
  have bound : 3 * (∑ i : Index 4, save G (petal R d i)) ≤ 10 * (4 + 5) := by
    have read : saved G d.fst = ∑ i : Index 4, save G (petal R d i) :=
      sum_petals (R := R) d deg geo.cyclic _
    omega
  obtain ⟨i,good⟩ := nine_window _ (fun _ => pent_le _) (w.tight bound)
  apply fit_rim geo tripleNine_order tripleNine_repair d deg low i
  intro j h
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have m := good j h
  unfold pent at m
  split at m <;> first | assumption | contradiction

end
end FourColor.Augment.Local.Straight.Surround
