import MettapediaFourColor.StraightAngleRate

/-!
# Opposite readings of an edge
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

/-- Sufficient local tests at the two ends of a five-six edge.
The five has word l a 6 c r and the six has word p c 5 a q. -/
abbrev Join56 (l a c r p q : ℕ) :=
  ¬ (a = 5 ∧ c = 5) ∧
  (7 ∉ [l,a,c,r] → a = 6 ∧ c = 6 ∧ p ≠ 5 ∧ q ≠ 5) ∧
  ¬ (p = 5 ∧ c = 6 ∧ a = 5) ∧ ¬ (c = 5 ∧ a = 6 ∧ q = 5)

abbrev Side66 (l a c r : ℕ) :=
  ¬ (l = 5 ∧ a = 6 ∧ c = 5) ∧ ¬ (a = 5 ∧ c = 6 ∧ r = 5)

def Tag (v : ℕ) := v = 5 ∨ v = 6 ∨ v = 7

theorem range : ∀ i : Fin 3, Tag (i.val+5) := by unfold Tag; decide

theorem Tag.realize {v : ℕ} (a : Tag v) : ∃ i : Fin 3, i.val+5 = v := by
  rcases a with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

set_option maxRecDepth 32768
set_option Elab.async false

private theorem check56 : ∀ i j k m n s : Fin 3,
    let l := i.val+5
    let a := j.val+5
    let c := k.val+5
    let r := m.val+5
    let p := n.val+5
    let q := s.val+5
    Join56 l a c r p q → send 5 l a 6 c r q p + send 6 p c 5 a q r l ≤ 0 := by
  decide +kernel

private theorem check66 : ∀ i j k m n s : Fin 3,
    let l := i.val+5
    let a := j.val+5
    let c := k.val+5
    let r := m.val+5
    let p := n.val+5
    let q := s.val+5
    Side66 l a c r → Side66 p c a q →
      send 6 l a 6 c r q p + send 6 p c 6 a q r l ≤ 0 := by
  decide +kernel

theorem send55 (l a c r p q : ℕ) : send 5 l a 5 c r q p = 0 := by
  simp [send,rate,delta]

theorem send56 {l a c r p q : ℕ}
    (l' : Tag l) (a' : Tag a) (c' : Tag c) (r' : Tag r) (p' : Tag p) (q' : Tag q)
    (test : Join56 l a c r p q) : send 5 l a 6 c r q p + send 6 p c 5 a q r l ≤ 0 := by
  obtain ⟨i,rfl⟩ := l'.realize
  obtain ⟨j,rfl⟩ := a'.realize
  obtain ⟨k,rfl⟩ := c'.realize
  obtain ⟨m,rfl⟩ := r'.realize
  obtain ⟨n,rfl⟩ := p'.realize
  obtain ⟨s,rfl⟩ := q'.realize
  exact check56 i j k m n s test

theorem send66 {l a c r p q : ℕ}
    (l' : Tag l) (a' : Tag a) (c' : Tag c) (r' : Tag r) (p' : Tag p) (q' : Tag q)
    (left : Side66 l a c r) (right : Side66 p c a q) :
    send 6 l a 6 c r q p + send 6 p c 6 a q r l ≤ 0 := by
  obtain ⟨i,rfl⟩ := l'.realize
  obtain ⟨j,rfl⟩ := a'.realize
  obtain ⟨k,rfl⟩ := c'.realize
  obtain ⟨m,rfl⟩ := r'.realize
  obtain ⟨n,rfl⟩ := p'.realize
  obtain ⟨s,rfl⟩ := q'.realize
  exact check66 i j k m n s left right

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
