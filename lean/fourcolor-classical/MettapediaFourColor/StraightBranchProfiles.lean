import MettapediaFourColor.StraightBranchGap

/-!
# Five cases remain after the heptagon bound
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

def cap7 (b : Fin 7 → Bool) : ℤ :=
  if b 0 then
    if b 6 then (if b 1 then 4 else 3)
    else if b 1 then 3
    else if (b 2 && b 3 || b 5 && b 4) then 2 else 4
  else if (b 6 && b 1) then
    if (b 5 && b 2 || b 5 && b 4 || b 2 && b 3) then -2
    else if (b 5 || b 2) then -1 else 4
  else 0

def bound7 (b : Fin 7 → Bool) :=
  ∑ j : Fin 7, cap7 (fun i => b (i + j))

theorem either_row (b : Fin 7 → Bool) (large : 10 < bound7 b) :
    ∃ j, crowded (fun i => b (i + j)) := by
  have check : ∀ a b c d e f g : Bool, 10 < bound7 ![a, b, c, d, e, f, g] →
      ∃ j, crowded (fun i => (![a, b, c, d, e, f, g] : Fin 7 → Bool) (i + j)) := by
    decide +kernel
  have eq : ![b 0, b 1, b 2, b 3, b 4, b 5, b 6] = b := by funext i; fin_cases i <;> rfl
  have t := check (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6)
  rw [eq] at t
  exact t large

theorem indexed7 {n : ℕ} [NeZero n] {r : Fin n → W} (row : RimAt R h r) :
    ∑ x ∈ G.neighborFinset h, net G h x = ∑ i, net G h (r i) := by
  symm
  apply Finset.sum_bij (fun i _ => r i)
  · exact fun i _ => (G.mem_neighborFinset _ _).mpr (row.spoke i)
  · exact fun _ _ _ _ e => row.dist e
  · intro y hy
    obtain ⟨i, e⟩ := row.covers ((G.mem_neighborFinset _ _).mp hy)
    exact ⟨i, Finset.mem_univ _, e⟩
  exact fun _ _ => rfl

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
