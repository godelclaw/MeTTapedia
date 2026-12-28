import MettapediaFourColor.LocalPortJunctionThreeRuns

/-!
# Three runs around a seven

At a pentagon count one for each end of its run. This counts
changes of bit on a seven-cycle. There are evenly many changes.
More than four means exactly six, leaving one equal pair. Reading
from that pair gives either a double pentagon or a double gap.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

def endsAt (l p r : Bool) : ℕ :=
  if p then (if l then 0 else 1) + (if r then 0 else 1) else 0

def ends (b : Fin 7 → Bool) : ℕ :=
  ∑ i : Fin 7, endsAt (b (i - 1)) (b i) (b (i + 1))

def Three (b : Fin 7 → Bool) : Prop :=
  b 0 = false ∧ b 1 = true ∧ b 2 = false ∧ b 4 = true ∧ b 5 = false ∧ b 6 = true

instance (b : Fin 7 → Bool) : Decidable (Three b) := by unfold Three; infer_instance

/-- Only the equal pair can be chosen freely up to rotation. -/
theorem runs (b : Fin 7 → Bool) (many : 4 < ends b) :
    ∃ j, Three (fun i => b (i + j)) := by
  have check : ∀ a b c d e f g : Bool, 4 < ends ![a, b, c, d, e, f, g] →
      ∃ j, Three (fun i => (![a, b, c, d, e, f, g] : Fin 7 → Bool) (i + j)) := by
    decide +kernel
  have eq : ![b 0, b 1, b 2, b 3, b 4, b 5, b 6] = b := by funext i; fin_cases i <;> rfl
  have t := check (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6)
  rw [eq] at t
  exact t many

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a d h : W}
attribute [local instance] Classical.propDecidable

def pay (R : Data G) (h p : W) : ℕ :=
  if Middle R h p then (if Sevens R h p then 2 else 1) else if Flank R h p then 1 else 0

def five (G : SimpleGraph W) [G.LocallyFinite] (p : W) : Bool := decide (G.degree p = 5)

variable [Finite W]
include geo

theorem middle_near (m : Middle R h p) (left : Corner R h p a) (right : Corner R h d p) :
    five G a = false ∧ five G p = true ∧ five G d = false := by
  obtain ⟨_, _, _, da, _, _, dd⟩ := middleRow geo m left right
  simp [five, da, dd, m.1]

theorem flank_near (f : Flank R h p) (left : Corner R h p a) (right : Corner R h d p) :
    (five G a = true ∧ five G p = true ∧ five G d = false) ∨
    (five G d = true ∧ five G p = true ∧ five G a = false) := by
  obtain ⟨_, _, _, ⟨da, _, dd⟩ | ⟨dd, _, da⟩⟩ := flankRow geo f left right <;>
    simp [five, da, dd, f.1]

theorem point (left : Corner R h p a) (right : Corner R h d p) :
    pay R h p ≤ endsAt (five G a) (five G p) (five G d) := by
  unfold pay
  split
  · obtain ⟨l, x, r⟩ := middle_near geo ‹_› left right
    simp [endsAt, l, x, r]
    split <;> omega
  split
  · rcases flank_near geo ‹_› left right with ⟨l, x, r⟩ | ⟨r, x, l⟩ <;>
      simp [endsAt, l, x, r]
  exact Nat.zero_le _

theorem isolated (left : Corner R h p a) (right : Corner R h d p)
    (l : five G a = false) (r : five G d = false) :
    pay R h p = if Middle R h p then (if Sevens R h p then 2 else 1) else 0 := by
  have no : ¬Flank R h p := by
    intro e
    simpa [l, r] using flank_near geo e left right
  simp only [pay, no, ite_false]

theorem beside (left : Corner R h p a) (right : Corner R h d p)
    (e : five G a = true ∨ five G d = true) :
    pay R h p = if Flank R h p then 1 else 0 := by
  have no : ¬Middle R h p := by
    intro m
    obtain ⟨l, _, r⟩ := middle_near geo m left right
    simp [l, r] at e
  simp only [pay, no, ite_false]

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
