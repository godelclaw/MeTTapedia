import MettapediaFourColor.StraightAnglePair

/-!
# The most a large vertex receives through one spoke
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

/-- The window l a b c r is read at the large end of the edge.
When b is five, shared means it has a second large neighbour. -/
def peak (l a b c r : ℕ) (shared : Bool) : ℤ :=
  if b = 7 then 0
  else if b = 6 then
    if a = 5 ∧ c = 5 then 20
    else if a = 5 ∨ c = 5 then (if a = 7 ∨ c = 7 then 5 else 15)
    else 10
  else if a = 7 ∧ c = 7 then 10
  else if a = 7 ∨ c = 7 then 15
  else if !shared || (a == 5 && c == 5) ||
    (a == 6 && l == 7 && c == 5) || (c == 6 && r == 7 && a == 5) then 20
  else 10

set_option maxRecDepth 32768
set_option Elab.async false
private theorem check5 : ∀ i j k m n s : Fin 3,
    let l := i.val+5
    let a := j.val+5
    let c := k.val+5
    let r := m.val+5
    let p := n.val+5
    let q := s.val+5
    send 5 l a 7 c r q p ≤ peak p c 5 a q false ∧
    (7 ∈ [l, a, c, r] → send 5 l a 7 c r q p ≤ peak p c 5 a q true) := by
  decide +kernel

theorem send5 {l a c r p q : ℕ}
    (l' : Tag l) (a' : Tag a) (c' : Tag c) (r' : Tag r) (p' : Tag p) (q' : Tag q)
    {s : Bool} (one : s → 7 ∈ [l, a, c, r]) :
    send 5 l a 7 c r q p ≤ peak p c 5 a q s := by
  obtain ⟨i,rfl⟩ := l'.realize
  obtain ⟨j,rfl⟩ := a'.realize
  obtain ⟨k,rfl⟩ := c'.realize
  obtain ⟨m,rfl⟩ := r'.realize
  obtain ⟨n,rfl⟩ := p'.realize
  obtain ⟨o,rfl⟩ := q'.realize
  cases s
  · exact (check5 i j k m n o).1
  · exact (check5 i j k m n o).2 (one rfl)

theorem send6 (l a c r p q : ℕ) (s : Bool) :
    send 6 l a 7 c r q p ≤ peak p c 6 a q s := by
  simp [send,rate,delta,peak,or_comm,and_comm]

theorem cap (l a b c r : ℕ) (s : Bool) :
    peak l a b c r s ≤ if b = 7 then 0 else 20 := by
  unfold peak
  split_ifs <;> decide

theorem antitone (l a b c r : ℕ) : peak l a b c r true ≤ peak l a b c r false := by
  unfold peak
  simp only [Bool.not_false,Bool.true_or]
  split_ifs <;> decide

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
